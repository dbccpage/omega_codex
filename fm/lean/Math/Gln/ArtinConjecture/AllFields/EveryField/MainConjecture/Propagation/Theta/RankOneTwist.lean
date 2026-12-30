import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Primitive
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Measure
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {R C G : Type} [CommRing R] [IsCNL R] [PComplete p R] [CommRing C] [IsCNL C] [CommGroup G] [TopologicalSpace G] [hG : IsFiniteZpModule p G]
  {χ : G →* Rˣ} (h : ∀ g, (χ g).1 - 1 ∈ maximalIdeal R) (f : R →+* C) [IsLocalHom f]
include h hG

theorem co_tw {U : OpenSubgroup G} (one : ∀ g ∈ U, f (χ g) = 1) (θ : 𝔸 R G) (g k) : f (co (tw χ θ) U g k) = f (χ g) * f (co θ U g k) := by
  obtain ⟨ta, tg, -⟩ := Det.tw_spec h
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : 𝔸 R G →+* Level (𝕆 C) U, ∀ θ, proj U (measureRingMap f (tw χ θ)) = Φ θ := ⟨(RingHomClass.toRingHom (proj (A := 𝕆 C) U)).comp ((measureRingMap f).comp (tw χ)), fun _ => rfl⟩
  have ma (r) : 𝕆.map f (algebraMap R _ r) = algebraMap C _ (f r) := by rw [← 𝕆.of_C, 𝕆.map_of, PowerSeries.map_C, 𝕆.of_C]
  have a (r) : Φ (algebraMap (𝕆 R) _ r) = .single 1 (𝕆.map f r) := by simp [← hΦ, ta, measureRingMap]
  have b (x : G) : Φ (of _ x) = .single x (algebraMap C _ (f (χ x))) := by simp [← hΦ, tg, measureRingMap, ma]
  have le : RingHom.ker (proj (A := 𝕆 R) U) ≤ RingHom.ker Φ := by
    rw [ker_proj]
    refine augIdeal_le.2 fun x m => ?_
    rw [RingHom.mem_ker, Φ.map_sub, b, one x m, (QuotientGroup.eq_one_iff x).2 m, Φ.map_one, map_one]; exact sub_self _
  have all (y : Level (𝕆 R) U) : ∃ θ : 𝔸 R G, proj U θ = y ∧ (Φ θ).coeff g = f (χ g) • 𝕆.map f (y.coeff g) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add _ _ a b => obtain ⟨x, rfl, a⟩ := a; obtain ⟨y, rfl, b⟩ := b; exact ⟨x + y, by simp [a, b]⟩
    | single x r =>
      obtain ⟨x, rfl, e⟩ : ∃ x' : G, ↑x' = x ∧ (x' = g ∨ x ≠ g) := by by_cases e : x = g; exacts [⟨g, e.symm, .inl rfl⟩, ⟨_, x.out_eq, .inr e⟩]
      refine ⟨of _ x * algebraMap _ _ r, by simp, ?_⟩
      rw [Φ.map_mul, a, b]
      obtain rfl | e := e <;> simp [Algebra.smul_def, *]
  obtain ⟨θ', e, c⟩ := all (proj U θ)
  rw [← Th.coeff_measureRingMap_eq_map, co, hΦ, ← (RingHom.sub_mem_ker_iff Φ).1 (le ((RingHom.sub_mem_ker_iff _).2 e)), c, (𝕆.isLinear_coeff k).map_smul, 𝕆.coeff_map]; rfl

theorem exists_split (st : Sh.IsSt p C) (U : OpenSubgroup G) (g : G ⧸ U.toSubgroup) (n : ℕ) : ∃ (V : OpenSubgroup G) (s : Finset (G ⧸ V.toSubgroup)), (∀ x ∈ V, ∃ y, y ^ p ^ n = x) ∧
    (∀ x y : G, (x : G ⧸ V.toSubgroup) = y → f (χ x) = f (χ y)) ∧ (∀ x : G, ↑x = g ↔ ↑x ∈ s) ∧
    ∀ (θ : 𝔸 R G) (x : G) k, ↑x = g → f (co (tw χ θ) U x k) = ∑ y ∈ s, f (χ y.out) * f (co θ V y.out k) := by
  obtain ⟨e, o⟩ := Sh.FixedFieldPlaces.exists_exponent st
  obtain ⟨V, le, pw, one⟩ : ∃ V ≤ U, (∀ x ∈ V, ∃ y, y ^ p ^ n = x) ∧ ∀ g ∈ V, f (χ g) = 1 := by
    refine ⟨U ⊓ (⟨_, IsFiniteZpModule.isOpen_range_pow (p := p) G n⟩ ⊓ ⟨_, IsFiniteZpModule.isOpen_range_pow (p := p) G e⟩), inf_le_left, fun _ m => m.2.1, ?_⟩
    rintro _ ⟨-, -, x, rfl⟩
    simpa using o (f (χ x)) ((Sh.FixedFieldPlaces.nil_iff st _).2 fun u => h x (.of_map f _ (by simpa using u)))
  have := Fintype.ofFinite (G ⧸ V.toSubgroup)
  refine ⟨V, Finset.univ.filter (QuotientGroup.map V.toSubgroup U.toSubgroup (.id G) le · = g), pw, fun x y e => ?_, fun _ => by simp; rfl, fun θ x k e => ?_⟩
  · rw [← mul_inv_cancel_left x y, χ.map_mul, Units.val_mul, f.map_mul, one _ (QuotientGroup.eq.1 e), mul_one]
  simp only [← co_tw h f one, ← map_sum]
  simp only [co, e, QuotientGroup.out_eq', ← transition_proj le]
  refine congrArg f (.trans (congrArg (𝕆.coeff k) ?_) (map_sum ((𝕆.isLinear_coeff k).mk' _) _ _))
  induction proj V (tw χ θ) using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp [a, b, Finset.sum_add_distrib]
  | single x r => obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x; simp [Finsupp.single_apply]; rfl

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta
