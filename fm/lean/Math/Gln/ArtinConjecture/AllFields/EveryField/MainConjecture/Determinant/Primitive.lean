import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Forms
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
noncomputable section
namespace ArtinAllFields.EF.MC.Det
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open Gal
open scoped PowerSeries Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {ι R R' Γ G H : Type} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R'] [Group Γ]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {X S₀ S T : F.Lev}
  {x : MatRep F.G ι R} (h : Small S x)
include h

theorem small_mono (l : S ≤ T) : Small T x := ⟨h.1.mono l, h.2, h.3.mono fun _ m => ⟨l m.1, m.2⟩⟩

theorem primitive_det (π : F.G →* G) {g} (k : F.ε g = 1 → ¬ IsOfFinOrder (π g)) : IsPrimitive (inc R G (1 - universalTwist F.ε π x g).det) := by
  have : CharP (ResidueField (𝕆 R)) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 <|
    map_natCast (residue (𝕆 R)) p ▸ (residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p _)
  by_cases e : F.ε g = 1
  · convert isPrimitive_aeval (k e) (P := ((x g).map fun r => 𝕆.of R ((onePow R (unitLog₂ (F.ε g))).1 * .C r)).charpolyRev) fun z => by
      simpa [Polynomial.eval_zero_map] using congrArg (Polynomial.eval 0) z using 1
    rw [Matrix.charpolyRev, AlgHom.map_det, RingHom.map_det, map_sub, map_sub, map_one, map_one]
    refine congrArg (fun M => Matrix.det (1 - M)) (Matrix.ext fun i k => ?_)
    simp only [RingHom.mapMatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    simp [universalTwist_apply, taut, inc, e]
  refine .of_isUnit (isUnit_inc.2 ?_)
  rw [RingHom.map_det, show (red R G).mapMatrix (1 - universalTwist F.ε π x g) = .diagonal fun _ => 1 - red R G (taut R F.ε π g) from Matrix.ext fun i k => by
    by_cases e : i = k <;> simp [universalTwist_apply, red, residue_one h, e], Matrix.det_diagonal, red_taut]
  exact Finset.prod_ne_zero_iff.2 fun _ _ z => e (eps_eq_one_of_ulog_eq_one (eq_one_of_onePow (sub_eq_zero.1 z).symm))

variable (B) [B.Over F.G] (t : Bool) (j : Blk.Unr p →+* R)

omit h in
theorem desc_spec {χ : F.G →* Rˣ} (h : Small S (.ofChar χ)) : (∀ g, S.desc χ (S.toCl g) = χ g) ∧ ∀ g, (S.desc χ g).1 - 1 ∈ maximalIdeal R := by
  have e (g) : MatRep.ofChar χ g () () = χ g := by simp [MatRep.ofChar]
  have one (g) : (χ g).1 - 1 ∈ maximalIdeal R := e g ▸ h.2 g () ()
  have has : S.Has χ := S.has_of_adic (maximalIdeal R) h.1.1 one (isCont_char_iff.1 ((h.1.cont () ()).congr e))
    fun w n g m => Units.ext (by rw [← e, h.1.unr g ⟨w, n, m⟩]; rfl)
  exact ⟨S.desc_toCl has, fun c => by rw [← S.toCl_out c, S.desc_toCl has]; exact one _⟩

omit h in
theorem tw_spec {χ : G →* Rˣ} (h : ∀ g, (χ g).1 - 1 ∈ maximalIdeal R) : (∀ r, tw χ (algebraMap (𝕆 R) _ r) = algebraMap _ _ r) ∧
    (∀ g, tw χ (of _ g) = algebraMap (𝕆 R) _ (algebraMap R _ (χ g)) * of _ g) ∧ ∀ g, tw χ (of _ g) - 1 ∈ maximalIdeal _ := by
  have m (g) : algebraMap (𝕆 R) (𝔸 R G) (algebraMap R _ (χ g)) * of _ g - 1 ∈ maximalIdeal _ := fun u =>
    (𝕆.maximalIdeal_eq (R := R)).ge (Ideal.mem_map_of_mem _ (h g)) (by simpa using u.map (aug (𝕆 R) G))
  have e (g) : tw χ (of _ g) = algebraMap (𝕆 R) _ (algebraMap R _ (χ g)) * of _ g := by
    have e (g) : (((Units.map (algebraMap R (𝔸 R G)).toMonoidHom).comp χ * univChar (𝕆 R) G) g).1 = algebraMap (𝕆 R) _ (algebraMap R _ (χ g)) * of _ g := by
      simp [← IsScalarTower.algebraMap_apply]
    rw [tw, Pt.ofChr_of _ (small p fun g => by rw [e]; exact m g), e]
  exact ⟨fun r => by rw [tw, Pt.ofChr_algebraMap], e, fun g => by rw [e]; exact m g⟩

omit h in
theorem tw_one : tw (1 : G →* Rˣ) = .id _ :=
  have k := tw_spec (χ := (1 : G →* Rˣ)) (by simp)
  hom_ext k.2.2 k.1 (by simp [k.2.1])

omit h in
theorem tw_Xi {χ : F.G →* Rˣ} (h : Small S (.ofChar χ)) (triv : ∀ w ∈ pPlaces p, ∀ g : F.G, ↑g ∈ w.D → χ g = 1) :
    ∃ u, IsUnit u ∧ tw (S.desc χ) (Xi B t j (1 : MatRep F.G Unit R) S) = inc R _ u * xi (inc R S.LevelClassGroup) (universalTwist F.ε S.toCl.toMonoidHom (.ofChar χ)) S
      (Conds.map (B := B) (glob (wildLev F) S) fun v => forms B t j v (cpt (1 : MatRep F.G Unit R) v)) := by
  obtain ⟨d, m⟩ := desc_spec h
  generalize S.desc χ = ψ at d m
  obtain ⟨a₁, a₂, a₃⟩ := tw_spec m
  obtain ⟨φ, _, f₁, (f₂ : ∀ g, _ = algebraMap R⟦X⟧ (𝕀 R S.LevelClassGroup) (.C (ψ g).1) * of _ g)⟩ := exists_hom (algebraMap R⟦X⟧ (𝕀 R S.LevelClassGroup)) (by simp)
    ((Units.map ((algebraMap R⟦X⟧ (𝕀 R S.LevelClassGroup)).comp PowerSeries.C).toMonoidHom).comp ψ * univChar _ S.LevelClassGroup)
    fun g u => m g (by simpa using (u.map (aug R⟦X⟧ S.LevelClassGroup)).map PowerSeries.constantCoeff)
  have := xi_hom (ρ := universalTwist F.ε S.toCl.toMonoidHom 1) (isRep_universalTwist (small_one h).1 (.id _)) h.3 (fun v => ((good B t j (small_one h)).glob (small_one h) v).1) φ
    (a := tw ψ) (f' := inc R S.LevelClassGroup) (hom_ext (by simpa [inc] using a₃) (by simp [inc, a₁, f₁]) (by simp [inc, a₂, f₂]))
    (ρ' := universalTwist F.ε S.toCl.toMonoidHom (.ofChar χ)) (MonoidHom.ext fun g => Matrix.ext fun i k => by simp [universalTwist_apply, taut, f₁, f₂, d, MatRep.ofChar]; ring)
  have one (a) : ψ (S.art ((wildLev F).mapH S le_rfl a)) = 1 := DFunLike.congr_fun ((wildLev F).hom_ext (f := ψ.comp (toS (wildLev F) S).toMonoidHom) (f' := 1)
    fun w m g k => (congrArg ψ (toS_loc (wildLev_le S) m k)).trans ((d _).trans (triv w m _ k.1))) a
  rwa [conds_map, show (tw ψ).comp (glob (wildLev F) S) = glob (wildLev F) S from
    hom_ext (fun g => by simpa [glob] using a₃ _) (by simp [glob, a₁]) (by simp [glob, a₂, one])] at this

omit h in
theorem primitive_one (h : Small S (1 : MatRep F.G Unit R)) {Q} (l : X ⊔ Q ≤ S) (hX : ∀ w ∈ X, w.IsFixed) : ∃ T, IsVisibleExtension X.set Q.set S T ∧ S ≤ T ∧
    ∃ γ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p], Tame X.set Q.set γ ∧ IsPrimitive (push _ γ (Xi B t j (1 : MatRep F.G Unit R) T)) := by
  have k := good B t j h
  obtain ⟨Λ, A, _, _, _, _, _, _, f, i, a, li, sq, la, ρ, eρ, rep, reg, cond⟩ : ∃ (Λ A : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (_ : PComplete p Λ) (_ : CommRing A)
      (_ : IsCNL A) (_ : PComplete p A) (f : Λ →+* A) (i : R⟦X⟧ →+* Λ) (a : 𝕆 R →+* A), IsLocalHom i ∧ (∀ s, f (i s) = a (𝕆.of R s)) ∧ IsLocalHom a ∧
      ∃ ρ : MatRep F.G Unit Λ, (∀ g u v, ρ g u v = i (onePow R (unitLog₂ (F.ε g)))) ∧ ρ.IsRep Λ S.set ∧ IsReg B f ρ ∧ ∃ b : 𝔸 R (wildLev F).H →+* A,
      (∀ v : B.PrimesAboveP F.K, IsCond f (cpt ρ v) fun i => (forms B t j v (cpt (1 : MatRep F.G Unit R) v) i).map b) ∧ (∀ r, b (algebraMap _ _ r) = a r) ∧ ∀ g, b (of _ g) = 1 :=
    ⟨𝕀 R S.LevelClassGroup, 𝔸 R S.LevelClassGroup, _, inferInstance, inferInstance, _, inferInstance, inferInstance, inc R _, algebraMap _ _, algebraMap _ _, inferInstance, by simp [inc],
      inferInstance, _, by simp [universalTwist_apply, taut], isRep_universalTwist h.1 1, fun v => (edge h _ v).regular, _, fun v => (k.push h 1 v).1, by simp, by simp⟩
  obtain ⟨b, cond, b₁, b₂⟩ := cond
  obtain ⟨T, vis, ne, H⟩ := exists_xi_ne_zero (B := B) (f := (residue A).comp f) rep l
    (top_unique fun M _ => (show M () () • ρ.map ((residue A).comp f) 1 = M by ext; simp) ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    (fun v => by
      have nu {a} : residue A a ∈ nonunits _ ↔ a ∈ nonunits A := map_mem_nonunits_iff ..
      constructor <;> refine (residue_surjective (R := A)).comp_left.forall.2 fun y H i => nu.2 ?_
      · exact (reg v).zero y (fun g i => nu.1 (by simp only [Pi.sub_apply, map_sub, RingHom.map_mulVec]; exact H g i)) i
      · exact (reg v).two y (fun g i => nu.1 (by simp only [Pi.sub_apply, map_sub, RingHom.map_vecMul]; exact H g i)) i)
    (fun w m => bot_unique fun y inv => funext fun _ => by
      by_contra ne
      obtain ⟨g, fr⟩ := w.exists_isFrob F.K
      have := congrFun (inv ⟨g, fr.1⟩ fr.mem_D) ()
      rw [MatRep.lin_apply, Matrix.mulVec, dotProduct, Fintype.sum_unique] at this
      have : residue A (f (ρ _ () ())) = 1 := (mul_eq_right₀ ne).1 this
      refine ((fr.isDeep_iff m.2).2 (eps_eq_one_of_ulog_eq_one (F := F) (g := ⟨g, fr.1⟩) (eq_one_of_onePow (R := R) (not_not.1 fun n => ?_)))).1 (hX w m.1)
      rw [← sub_eq_zero, ← (PowerSeries.map (residue R)).map_one, ← map_sub] at n
      exact (((𝕆.isUnit_of.2 n).map a).map (residue A)).ne_zero (by simpa only [eρ, sq, map_sub, map_one, sub_eq_zero] using this))
    fun v => cond_map (cond v) (residue A)
  obtain ⟨γ, tame, nz⟩ := H T .refl
  have le : S ≤ T := Relation.ReflTransGen.rec le_rfl (fun _ s l => l.trans s.1.1) vis
  replace h := small_mono h le
  obtain ⟨φ, _, f₁, f₂⟩ := exists_hom (PowerSeries.C.comp i) (fun r u => by simpa using u.map PowerSeries.constantCoeff) ((onePow Λ).comp γ.toMonoidHom) fun _ => onePow_sub _
  obtain ⟨e, -, e₁, e₂⟩ := exists_hom (PowerSeries.C.comp a) (fun r u => by simpa using u.map PowerSeries.constantCoeff) (onePow (p := p) A) onePow_sub
  obtain ⟨u, hu, eq⟩ := xi_hom (ρ := universalTwist F.ε T.toCl.toMonoidHom 1) (isRep_universalTwist h.1 (.id _)) ne (fun v => (k.glob h v).1) φ (a := e.comp (pu (𝕆 R) γ)) (f' := PowerSeries.map f)
    (hom_ext (fun g => by simpa [inc, e₂] using onePow_sub (R := A) (γ g)) (by simp [inc, e₁, f₁, sq]) (by simp [inc, e₂, f₂, map_onePow]))
    (ρ' := (ρ.base Λ⟦X⟧).twist ((onePow Λ).comp (γ.comp T.toCl).toMonoidHom)) (MonoidHom.ext fun g => Matrix.ext fun i k => by simp [universalTwist_apply, taut, f₁, f₂, eρ])
  have one (a) : γ (T.art ((wildLev F).mapH T le_rfl a)) = 1 := (wildLev F).eq_of_loc (γ.comp (toS (wildLev F) T)) 1
    (fun w m g k => (congrArg γ (toS_loc (wildLev_le T) m k)).trans (tame.triv w (wildLev_le X m) _ k.1)) a
  rw [conds_map, show (e.comp (pu (𝕆 R) γ)).comp (glob (wildLev F) T) = PowerSeries.C.comp b from hom_ext (by simp [glob, one]) (by simp [glob, e₁, b₁]) (by simp [glob, one, b₂])] at eq
  refine ⟨T, vis, le, γ, tame, .of_map_ne_zero ((PowerSeries.map (residue A)).comp e) (fun r m => ?_) ((congrArg (PowerSeries.map (residue A)) eq).trans_ne ?_)⟩
  · rw [RingHom.comp_apply, e₁, RingHom.comp_apply, PowerSeries.map_C, (residue_eq_zero_iff _).2 (map_nonunit a r m), map_zero]
  rw [map_mul, map_xi, ← PowerSeries.map_comp]
  exact mul_ne_zero ((hu.map _).map _).ne_zero (ne_of_eq_of_ne (congrArg _ (funext₂ fun v i => Finsupp.ext fun a => by simp [Conds.map, Form.map])) nz)

end ArtinAllFields.EF.MC.Det
