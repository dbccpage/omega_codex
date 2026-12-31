import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.SaturatedLattice
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Local
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Lines
noncomputable section
namespace ArtinSoluble.C.Mix.ValuationRingPoints
open Lines MatRep Function

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {S T U : Set (Place p)} {w z : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {R R' σ : Type} [CommRing R] [CommRing R'] [Fintype σ] [DecidableEq σ] {Q : σ → Marked p}
  {𝔽 Λ G : Type} [Field 𝔽] [CommRing Λ] [CA.IsCNL Λ] [Algebra Λ 𝔽] {ρ : MatRep K.toSubgroup Unit 𝔽}

theorem map_mem_localCocycles [Algebra Λ R] [Algebra Λ R'] (f : R →ₐ[Λ] R') {ρ : MatRep K.toSubgroup Unit R} {h} (hh : h ∈ ρ.localOneCocycles Λ w) :
    (fun g i => f (h g i)) ∈ (ρ.map f.toRingHom).localOneCocycles Λ w :=
  IsContCocycle.map hh (f.toLinearMap.compLeft Unit) fun g x => funext fun i => f.toRingHom.map_mulVec (ρ.loc w g) x i

variable (Λ ρ w) in
def localCocycleFunctions : Submodule 𝔽 (𝔾 p → 𝔽) := (ρ.localOneCocycles Λ w).map (LinearMap.pi fun g => LinearMap.proj () ∘ₗ LinearMap.proj (R := 𝔽) (φ := fun _ => Unit → 𝔽) (inK _ g))

variable (K w) in
abbrev dec : Set (𝔾 p) := (w.D ⊓ K.toSubgroup : Subgroup _)

theorem bounded (A : ValuationSubring 𝔽) (hA : ∀ a, algebraMap Λ 𝔽 a ∈ A) (hρ : ρ.IsRep Λ S) (w) : Bounded A (dec K w) (localCocycleFunctions w Λ ρ) := by
  have : FiniteDimensional 𝔽 (ρ.localOneCocycles Λ w) := (hρ.isTate w).finrank_contCocycles.1
  refine ⟨Module.Finite.map _ _, ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩ g hg
    exact congrFun ((congrArg h (dif_neg hg)).trans (by simpa using hh.mul 1 1) : h (inK _ g) = 0) ()
  rintro k ⟨h, hh, e⟩ ne
  replace e : ∀ g, h (inK _ g) () = k g := congrFun e
  obtain ⟨s, sub, sp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp (hh.cont.apply ()).fg_span
  have mem : ∀ g, k g ∈ Submodule.span Λ (s : Set 𝔽) := fun g => sp ▸ Submodule.subset_span ⟨_, e g⟩
  obtain ⟨x, hx, mx⟩ := s.exists_max_image A.valuation (Finset.nonempty_iff_ne_empty.mpr fun z => ne (funext (by simpa [z] using mem)))
  have le : ∀ g, A.valuation (k g) ≤ A.valuation x := fun g =>
    Submodule.span_induction (p := fun y _ => A.valuation y ≤ A.valuation x) mx (by simp) (fun _ _ _ _ => A.valuation.map_add_le)
      (fun a y _ l => by rw [Algebra.smul_def, map_mul]; exact mul_le_of_le_one_of_le (A.valuation_le_one ⟨_, hA a⟩) l) (mem g)
  have x0 : x ≠ 0 := fun z => ne (funext (by simpa [z] using le))
  obtain ⟨g, hg⟩ := sub hx
  obtain rfl : k g = x := by rw [← e, inK_coe]; exact hg
  refine ⟨g, x0, fun y => ?_⟩
  obtain ⟨a, ha⟩ := (A.valuation_le_iff _ _).mp (le y)
  rw [← ha, mul_comm, mul_inv_cancel_right₀ x0]; exact a.2

theorem multi_zero {M : Type} [AddCommGroup M] [Module 𝔽 M] (f : MultilinearMap 𝔽 (fun _ : σ => M) 𝔽) (X : σ → Set M)
    (h : ∀ d : σ → M, (∀ i, d i ∈ X i) → f d = 0) {c : σ → M} (hc : ∀ i, c i ∈ Submodule.span 𝔽 (X i)) : f c = 0 := by
  choose n a d e using fun i => Submodule.mem_span_set'.mp (hc i)
  rw [← funext e, f.map_sum]
  exact Finset.sum_eq_zero fun r _ => by rw [f.map_smul_univ, h _ fun i => (d i _).2, smul_zero]

theorem alt_of (h2 : (2 : 𝔽) ≠ 0) {v : σ → Place p} {F : (σ → 𝔾 p) → 𝔽}
    (coc : ∀ x : σ → _, (∀ i, x i ∈ dec K (v i)) → ∀ i, (fun g _ => F (update x i g.1)) ∈ ρ.localOneCocycles Λ (v i))
    (alt : ∀ x : σ → _, (∀ i, x i ∈ dec K (v i)) → ∀ i j, i ≠ j → v i = v j → F (x ∘ Equiv.swap i j) = -F x) : Alt v (dec K) (localCocycleFunctions · Λ ρ) F := by
  obtain ⟨f, hf, e⟩ := Gal.exists_multilinear F
  refine ⟨fun c hc i z => ?_, fun c hc i j n ev ec => ?_⟩ <;> rw [hf]
  · refine multi_zero f (fun j => (fun g => if j = i then c i else .single g 1) '' dec K (v j)) (fun d hd => ?_) fun j => ?_
    · choose x hx ed using hd
      have : f.toLinearMap (fun j => .single (x j) 1) i = Finsupp.linearCombination 𝔽 fun g => F (update x i g) :=
        Finsupp.lhom_ext' fun g => LinearMap.ext_ring (by simp [← e, apply_update fun _ (g : 𝔾 p) => Finsupp.single g (1 : 𝔽)])
      rw [show d = update (fun j => .single (x j) 1) i (c i) from funext fun j => by rw [← ed, update_apply], ← f.toLinearMap_apply, this,
        ← z _ ⟨_, coc x hx i, rfl⟩]
      exact val_congr fun g hg => by simp [inK_of_mem (hc i hg)]
    · split_ifs with h
      exacts [Submodule.subset_span ⟨1, Subgroup.one_mem _, h ▸ rfl⟩, Finsupp.supported_eq_span_single 𝔽 (dec K (v j)) ▸ hc j]
  · have := multi_zero (f + f.domDomCongr (Equiv.swap i j)) (fun j => (Finsupp.single · 1) '' dec K (v j)) (fun d hd => by
      choose x hx ed using hd
      obtain rfl := funext ed
      exact (congrArg₂ (· + ·) (e x) ((e (x ∘ Equiv.swap i j)).trans (alt x hx i j n ev))).trans (add_neg_cancel _))
      (c := c) fun j => Finsupp.supported_eq_span_single 𝔽 (dec K (v j)) ▸ hc j
    simpa [Equiv.apply_swap_eq_self ec, ← two_mul, h2] using this

theorem alt_part {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Place p) {Δ : (ι ⊕ σ → 𝔾 p) → 𝔽} (h : Gal.IsGal Λ ρ T U z Δ) (hU : IsStable K U) (hz : z ∈ U) (Q J) :
    Alt v (dec K) (localCocycleFunctions · Λ ρ) (part Δ Q J) := by
  obtain ⟨f, hf⟩ := h.alternating
  refine ⟨fun c hc i e => ?_, fun c _ i j n _ e => ?_⟩ <;> rw [← num_eq, Gal.num]
  · generalize (fun w : σ => Finsupp.single _ (1 : 𝔽)) = d
    rw [← f.map_update_zero (Sum.elim c d) (.inl i), ← hf]
    refine h.congr (Field.toIsField _) fun j b hb => ?_
    rcases eq_or_ne j (.inl i) with rfl | n
    · rw [update_self, Gal.val, Gal.val, map_zero, ← e _ ⟨_, Tate.loc_mem (IsSymbol.cocycle hb (fun g => hU g g.2) hz) _, rfl⟩]
      exact val_congr fun g hg => by simp [inK_of_mem (hc i hg), inK_of_mem (hc i hg).2]; rfl
    · rw [update_of_ne n]
  · rw [hf]; exact f.map_eq_zero_of_eq _ (i := .inl i) (j := .inl j) e (by simpa)

theorem base_eq {i j} (h : fr.place j = fr.place i) : fr.base j = fr.base i := fr.same i j ⟨1, one_mem _, (one_smul _ _).trans h.symm⟩

theorem point_of (ht : t.Good) (hK : t.Over K) (hS : IsLevel K S) (hz : z ∈ etale t S) (hρ : ρ.IsRep Λ S) {c : fr.Vec 𝔽}
    (r1 : ∀ w ∈ S, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ρ g () () ≠ 1) (r2 : ∀ w ∈ pPlaces p, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ρ.tate Λ g () () ≠ 1)
    (cyc : ∀ i, Gal.IsCycle ρ (fr.place i).D (c i))
    (dual : ∀ i, ∃ h ∈ ρ.localOneCocycles Λ (fr.place i), ∀ j, fr.place j = fr.place i → Gal.evalChainOnCocycle (c j) h = if j = i then 1 else 0) :
    Gal.Point Λ ρ S (etale t S) z c Empty.elim :=
  have m := fun i => mixed_subset (Frame.place_mem (fr := fr) ht hK i)
  ⟨fr.defect ht hK hS hz, hρ, ⟨fr.place, fun i => ⟨hS.2 (conn_subset (m i)), (·.2 (m i))⟩, fun i j h => congrArg (·⁻¹ • B.place 1) (fr.same i j h), cyc,
    fun i => (dual i).imp fun h e => ⟨e.1, fun j k => by simp [e.2 j k]⟩⟩, fun w h => localInv_eq_bot (r1 w h.1),
    fun w h => localInv_eq_bot (r2 w (conn_subset (t := t) (by_contra fun n => h.2 ⟨h.1, n⟩))), ⟨nofun, nofun, nofun⟩, nofun⟩

open IsLocalRing in
theorem exists_lattice (A : ValuationSubring 𝔽) [Algebra Λ A] (tower : ∀ a, A.subtype (algebraMap Λ A a) = algebraMap Λ 𝔽 a) {ρ : MatRep K.toSubgroup Unit A}
    (hρ : ρ.IsRep Λ S) {v : σ → Place p} {b : σ → _} (hb : ∀ i, Gal.IsCycle (ρ.map A.subtype) (v i).D (b i)) {F}
    (hF : Alt v (dec K) (localCocycleFunctions · Λ (ρ.map A.subtype)) F) (ne : Gal.app F b ≠ 0) :
    ∃ (r : 𝔽) (c : σ → 𝔾 p →₀ A), (∀ F, Alt v (dec K) (localCocycleFunctions · Λ (ρ.map A.subtype)) (A.subtype ∘ F) → Gal.app (A.subtype ∘ F) b = r * A.subtype (Gal.app F c)) ∧
      (∀ i, Gal.IsCycle (ρ.map (residue A)) (v i).D ((c i).mapRange (residue A) (map_zero _))) ∧
      ∀ i, ∃ h ∈ (ρ.map (residue A)).localOneCocycles Λ (v i), ∀ j, v j = v i → Gal.evalChainOnCocycle ((c j).mapRange (residue A) (map_zero _)) h = if j = i then 1 else 0 := by
  let j : A →ₐ[Λ] 𝔽 := ⟨A.subtype, tower⟩
  have r𝔽 : (ρ.map A.subtype).IsRep Λ S := hρ.map j
  have ex : ∀ w, ∃ o ∈ localCocycleFunctions w Λ (ρ.map A.subtype), ∀ c ∈ Finsupp.supported 𝔽 𝔽 (dec K w), Gal.val c o = Gal.evalChainOnCocycle c (cobd (ρ.map A.subtype).lin 1) := fun w =>
    ⟨_, ⟨_, Tate.loc_mem (show IsContCocycle Λ (ρ.map A.subtype).lin ∅ (cobd (ρ.map A.subtype).lin 1) from
      ⟨fun a b => by simp only [show ∀ g, cobd (ρ.map A.subtype).lin 1 g = (ρ.map A.subtype).lin g 1 - 1 from fun _ => rfl, map_mul, map_sub, Module.End.mul_apply]; abel,
        .pi fun _ => ((r𝔽.cont () ()).sub (.const 1)).congr fun g => (cobd_eq _ g).symm, nofun⟩) w, rfl⟩, fun c hc => val_congr fun g hg => by simp only [LinearMap.pi_apply, inK_of_mem (hc hg), inK_of_mem (hc hg).2]; rfl⟩
  choose o ho eo using ex
  obtain ⟨r, c', eq, cyc, h⟩ := exists_saturated (bounded A (fun a => tower a ▸ (algebraMap Λ A a).2) r𝔽) ho
    (fun i => ⟨(hb i).mem, (eo _ _ (hb i).mem).trans (hb i).zero⟩) hF ne .univ
  have ex : ∀ i, ∃ c : 𝔾 p →₀ A, c.mapRange A.subtype (map_zero _) = c' i := fun i =>
    (Submodule.span_le (p := LinearMap.range (Finsupp.mapRange.linearMap (Algebra.linearMap A 𝔽)))).mpr
      (Set.image_subset_iff.mpr fun g _ => ⟨.single g 1, by simp⟩) (h i (by simp)).1
  choose c e using ex
  obtain rfl := funext e
  refine ⟨r, c, fun F h => by rw [eq _ h, Gal.map_app], fun i => ⟨fun g hg => (cyc i).1 (by simpa using Finsupp.support_mapRange hg), ?_⟩, fun i => ?_⟩
  · have : Gal.evalChainOnCocycle (c i) (cobd ρ.lin 1) = 0 := A.subtype_injective (by
      rw [Gal.evalChainOnCocycle, map_val, map_zero, ← (eo _ _ (cyc i).1).symm.trans (cyc i).2]
      exact val_congr fun g _ => by rw [cobd_eq, cobd_eq]; rfl)
    replace this := congrArg (residue A) this
    rw [Gal.evalChainOnCocycle, map_val, map_zero] at this
    refine Eq.trans ?_ this
    exact val_congr fun g _ => by rw [cobd_eq, cobd_eq]; rfl
  obtain ⟨_, ⟨k, hk, rfl⟩, kA, dual⟩ := (h i (by simp)).2
  obtain ⟨k, rfl⟩ : ∃ k' : _ → Unit → A, (fun g i => A.subtype (k' g i)) = k := ⟨fun g _ => ⟨k g (), by simpa using kA g⟩, rfl⟩
  refine ⟨_, map_mem_localCocycles (IsScalarTower.toAlgHom Λ A (ResidueField A)) (h := k) ⟨fun a b => funext fun u => A.subtype_injective ?_,
    .of_injective (j.toLinearMap.compLeft Unit) A.subtype_injective.comp_left hk.cont, nofun⟩, fun l e => ?_⟩
  · exact (congrFun (hk.mul a b) u).trans (congrArg (_ + ·) (A.subtype.map_mulVec (ρ.loc (v i) a) (k b) u).symm)
  · have : Gal.evalChainOnCocycle (c l) k = if l = i then 1 else 0 := A.subtype_injective (by rw [Gal.evalChainOnCocycle, map_val]; exact (dual l e).trans (by split_ifs <;> rfl))
    replace this := congrArg (residue A) this
    rw [Gal.evalChainOnCocycle, map_val] at this
    exact this.trans (by simp)

end ArtinSoluble.C.Mix.ValuationRingPoints
