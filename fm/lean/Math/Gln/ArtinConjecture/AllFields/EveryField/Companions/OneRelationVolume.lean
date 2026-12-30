import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Wedge.Evaluation
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFields.EF.Companions₂.OneRelationVolume
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter IsLocalRing MC
open scoped An
variable {p : ℕ} [Fact p.Prime] {Γ G Λ A k : Type} [Group Γ] [TopologicalSpace Γ] [CommRing Λ] [IsCNL Λ] [CommRing A] [IsCNL A] [Fintype k] [DecidableEq k]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {χ : Γ →* Λ} {I : Ideal Λ}

def modMap (P : CharacterCase.CocycleWedge.Mod k χ I) (f : Λ →+* A) [IsLocalHom f] : CharacterCase.CocycleWedge.Mod k (f.toMonoidHom.comp χ) (I.map f) where
  x := P.x
  r := f ∘ P.r
  u g := f ∘ P.u g
  one i := by ext; simp [P.one, Pi.single_apply]
  span := by rw [Set.range_comp, ← Ideal.map_span, P.span]
  iff M _ _ t := let _ := Module.compHom M f; P.iff M fun m a h => (t m _ (map_nonunit f a h)).imp fun j e => by rw [← map_pow] at e; exact e

theorem row (P : CharacterCase.CocycleWedge.Mod (Unit ⊕ Option k) χ I) {ψ : Γ →* Λˣ} (e : ∀ g, ψ g = χ g) {d} (hd : C.Gal.IsLocDet Λ (.ofChar ψ) d) (f : Λ →+* A) [IsLocalHom f] :
    ∃ (r : Unit ⊕ Option k → A) (w : Γ → Unit ⊕ Option k → A), (∀ g, f (d g) = (Matrix.fromRows (.of fun _ : Unit => r) (.of fun i => w (g i))).det) ∧
      (∀ n, ∃ g a, r n = a * f (d g)) ∧ (∀ z : Γ → A, (∀ a b, z (a * b) = z a + f (ψ a) * z b) → IsCont A z → ∃ Y, r ⬝ᵥ Y = 0 ∧ ∀ g, w g ⬝ᵥ Y = z g) ∧
      ∀ x ∈ I, ∃ a, r ⬝ᵥ a = f x := by
  obtain ⟨P, h⟩ := P.exists_det e hd
  refine ⟨(modMap P f).r, (modMap P f).u, fun g => ?_, fun n => ?_, fun z mul ct => ?_, fun x m => ?_⟩
  · rw [h, f.map_det]; congr 1; ext (i | i) j <;> rfl
  · obtain ⟨g, a, k⟩ := P.exists_minor n
    exact ⟨g, f a, by rw [← map_mul, h, ← k]; rfl⟩
  · have := (modMap P f).pr.sol (h := z) ⟨fun a b => by rw [mul, e]; rfl, ct⟩
    exact ⟨z ∘ P.x, this.1, fun g => (this.2 g).symm⟩
  · exact (Ideal.mem_span_range_iff_exists_fun.1 ((modMap P f).span.ge (Ideal.mem_map_of_mem f m))).imp fun _ => (dotProduct_comm ..).trans

theorem cont_map (f : Λ →+* A) [IsLocalHom f] {z : Γ → Λ} (h : IsCont Λ z) : IsCont A fun g => f (z g) :=
  let _ := f.toAlgebra; (h.map (Algebra.linearMap Λ A)).extend (IsCont.jacobson_le f)

variable (Λ) in
theorem cont_of [PComplete p Λ] (π : Γ →ₜ* G) : IsCont (Iwasawa Λ G) fun g => Iwasawa.of Λ (π g) := by
  refine ((isCont_char_iff (χ := Iwasawa.univChar Λ G)).2 fun j => ?_).comp π.continuous
  obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar G _ (PComplete.mem_maximalIdeal p Λ) j
  rw [Iwasawa.maximalIdeal_eq]; exact eventually_of_mem U.mem_nhds_one hU

variable {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K}

open scoped CharacterCase.CocycleWedge in
variable (Λ) in
theorem exists_mod [PComplete p Λ] (π : u.K.fixingSubgroup →ₜ* G) : ∃ (χ : _ →* Iwasawa Λ G) (I : _), (∀ g, Iwasawa.of Λ (π g) = χ g) ∧
    (∀ g, Iwasawa.of Λ (π g) - algebraMap Λ _ (padicIntHom p Λ (fixingCyclotomicCharacter g)) ∈ (I : Ideal _)) ∧ Nonempty (CharacterCase.CocycleWedge.Mod (Unit ⊕ Option (Emb p u.K)) χ I) := by
  have : CompactSpace u.K.fixingSubgroup := isCompact_iff_compactSpace.1 u.K.fixingSubgroup_isClosed.isCompact
  have mu (g : u.K.fixingSubgroup) : (Iwasawa.of ℤ_[p]).comp π.toMonoidHom g - C.FamDual.cyc _ _ g ∈ maximalIdeal (Iwasawa ℤ_[p] G) := fun h => by
    have d := F.mu (B.dec u.emb g) (B.loc F.K u.emb g).2
    rw [B.eps_dec, dvd_sub_comm] at d
    exact PadicInt.p_nonunit (isUnit_of_dvd_unit d (by simpa [C.FamDual.cyc_apply] using h.map (Iwasawa.aug ℤ_[p] G)))
  obtain ⟨x, r, w, h1, h2, h3⟩ := Demushkin.exists_pres (LocEuler.euler_char (PComplete.mem_maximalIdeal p _) u.K.fixingSubgroup_isOpen ((Iwasawa.of ℤ_[p]).comp π.toMonoidHom)
    fun j => by simpa using isCont_self_iff.1 (cont_of ℤ_[p] π) j 1) (ε := C.FamDual.cyc _ _) mu
  have : IsLocalHom (padicIntHom p Λ) := ⟨fun a h => by_contra fun n => PComplete.mem_maximalIdeal p Λ <| isUnit_of_dvd_unit
    (by simpa using map_dvd (padicIntHom p Λ) (Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p.le n))) h⟩
  have P := modMap (CharacterCase.CocycleWedge.Mod.move (k' := Unit ⊕ Option (Emb p u.K)) ⟨x, r, w, h1, h2, h3⟩
    (Fintype.equivFinOfCardEq (by simp [u.K.finrank_eq_fixingSubgroup_index]; omega)) 1) (Iwasawa.mapCoeff G (padicIntHom p Λ))
  refine ⟨_, _, ?_, fun g => ?_, ⟨P⟩⟩
  · simp
  · rw [← Iwasawa.mapCoeff_algebraMap, ← Iwasawa.mapCoeff_of (padicIntHom p Λ), ← map_sub]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨g, rfl⟩)

variable [Fact (7 ≤ p)] {𝒯 : Torus u.K} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] [PComplete p Λ]

variable (𝒯) in
def taut (χ : F.G →* Rˣ) (g : u.K.fixingSubgroup) : Iwasawa (𝕆 R) 𝒯.G := atU (.id _) (locTw 𝒯.π (cpt (.ofChar χ) u) g () ())

theorem taut_eq (χ : F.G →* Rˣ) (g) : taut 𝒯 χ g = algebraMap (𝕆 R) _ (algebraMap R _ (χ (B.loc F.K u.emb g))) * Iwasawa.of _ (𝒯.π g) := by
  have : locTw 𝒯.π (cpt (.ofChar χ) u) g () () = algebraMap R _ (χ (B.loc F.K u.emb g)) * Iwasawa.of _ (𝒯.π g) := by
    rw [mul_comm, ← MatRep.ofChar_apply χ _ () ()]; rfl
  rw [taut, this, RingHom.map_mul]
  exact congrArg₂ _ (Iwasawa.mapCoeff_algebraMap ..) (Iwasawa.mapCoeff_of ..)

theorem exists_tw [PComplete p A] (E : Edge p G) (j : Λ →+* A) [IsLocalHom j] {δ : G →* Aˣ} (sm : ∀ g, (δ g : A) - 1 ∈ maximalIdeal A) :
    ∃ f : Iwasawa Λ G →+* Iwasawa A G, IsLocalHom f ∧ (∀ g, f (Iwasawa.of Λ g) = algebraMap A _ (δ g) * Iwasawa.of A g) ∧
      (∀ a, f (algebraMap Λ _ a) = algebraMap _ _ (j a)) ∧ ∀ x, (E.twist δ sm).comp (E.spec j) (algebraMap _ _ x) = algebraMap _ _ (f x) := by
  have hp := PComplete.mem_maximalIdeal p A
  let t := Iwasawa.twist _ hp δ (.of_sub_one_mem hp sm)
  have : IsLocalHom t.toRingHom := .of_surjective _ t.surjective
  refine ⟨t.toRingHom.comp (Iwasawa.mapCoeff _ j), inferInstance, by simp [t], by simp, fun x => ?_⟩
  rw [RingHom.comp_apply, (E.extends_spec j).eq, Edge.twist_algebraMap]; rfl

set_option maxHeartbeats 600000 in
theorem det_row {χ : F.G →* Rˣ} {δ : 𝒯.G →* (𝕆 R)ˣ} (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) (j : Λ →+* 𝕆 R) [IsLocalHom j]
    (sm : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) {Fr : Blk.Frame u.K} {D : Blk.Bd Fr} {i : Blk.Unr p →+* Λ} (H : CharacterCase.Halves D 𝒯.E 𝒯.π i) :
    ∃ (d : (Option (Emb p u.K) → u.K.fixingSubgroup) → Iwasawa (𝕆 R) 𝒯.G) (r : Unit ⊕ Option (Emb p u.K) → Iwasawa (𝕆 R) 𝒯.G)
      (w : u.K.fixingSubgroup → Unit ⊕ Option (Emb p u.K) → Iwasawa (𝕆 R) 𝒯.G) (e : Iwasawa (𝕆 R) 𝒯.G), IsUnit e ∧
      (∀ g, d g = (Matrix.fromRows (.of fun _ : Unit => r) (.of fun i => w (g i))).det) ∧ (∀ n, ∃ g a, r n = a * d g) ∧
      (∃ Y, r ⬝ᵥ Y = 0 ∧ ∀ g, w g ⬝ᵥ Y = taut 𝒯 χ g - 1) ∧
      (∀ z : contCocycles (Iwasawa R 𝒯.G) (locTw 𝒯.π (cpt (.ofChar χ) u)).lin ∅, ∃ Y, r ⬝ᵥ Y = 0 ∧ ∀ g, w g ⬝ᵥ Y = atU (.id _) (z.1 g ())) ∧
      (∀ g, ∃ a, r ⬝ᵥ a = taut 𝒯 χ g - algebraMap (𝕆 R) _ (padicIntHom p (𝕆 R) (fixingCyclotomicCharacter g))) ∧
      ∀ g, C.Gal.app (algebraMap _ (𝒯.E.𝔸 (𝕆 R)) ∘ d) (Option.elim' (.single g 1) fun σ => (H.c σ).mapRange ((𝒯.E.twist δ sm).comp (𝒯.E.spec j)) (RingHom.map_zero _)) =
        algebraMap _ _ (e * (taut 𝒯 χ g - 1)) := by
  obtain ⟨f, _, of, alg, sq⟩ := exists_tw 𝒯.E j sm
  replace of (g) : taut 𝒯 χ g = f (Iwasawa.of Λ (𝒯.π g)) := by rw [of, hδ, taut_eq]
  generalize (𝒯.E.twist δ sm).comp (𝒯.E.spec j) = Φ at sq ⊢
  obtain ⟨d, hd, e, app⟩ := H.det
  obtain ⟨ψ, I, eq, mem, ⟨P⟩⟩ := exists_mod Λ 𝒯.π
  obtain ⟨r, w, det, minor, coc, span⟩ := row P (ψ := (Iwasawa.univChar Λ 𝒯.G).comp 𝒯.π.toMonoidHom) eq hd f
  refine ⟨f ∘ d, r, w, f e, e.isUnit.map f, det, minor, ?_, fun z => coc _ (fun a b => ?_) ?_, fun g => ?_, fun g => ?_⟩
  · simp only [of]
    exact coc _ (fun a b => by simp; ring) ((cont_map f (cont_of Λ 𝒯.π)).sub (.const 1))
  · have : z.1 (a * b) () = z.1 a () + locTw 𝒯.π (cpt (.ofChar χ) u) a () () * z.1 b () :=
      (congrFun (z.2.mul a b) ()).trans (congrArg (z.1 a () + ·) (Fintype.sum_unique fun i : Unit => locTw 𝒯.π (cpt (.ofChar χ) u) a () i * z.1 b i))
    rw [this, RingHom.map_add, RingHom.map_mul, ← taut, of]; rfl
  · exact cont_map (Iwasawa.mapCoeff 𝒯.G (algebraMap R (𝕆 R))) (z.2.cont.map (LinearMap.proj ()))
  · rw [of, ← padicIntHom_unique (f := j.comp (padicIntHom p Λ)), RingHom.comp_apply, ← alg, ← map_sub]; exact span _ (mem g)
  · rw [of, ← f.map_one, ← f.map_sub, ← f.map_mul, ← sq, ← app, C.Gal.map_app]
    exact congrArg₂ _ (funext fun _ => (sq _).symm) (funext fun i => by cases i <;> simp)

end ArtinAllFields.EF.Companions₂.OneRelationVolume
