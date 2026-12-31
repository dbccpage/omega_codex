import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.ValueAtPoint
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem exists_eq_red_div_red₂ {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C) (j : Fin (r + 1))
    (y : M.Fb (X.w j).1) : ∃ x1 ∈ DiscRegularFunctions X j, ∃ x2 ∈ DiscRegularFunctions X j, M.red (X.w j).1 x2 ≠ 0 ∧ y = M.red (X.w j).1 x1 / M.red (X.w j).1 x2 := by
  have hVb : ∀ y ∈ M.V (X.w j).1, ∀ n, ‖S.C.co (X.ex y) j n‖ ≤ 1 := fun y hy n => ((X.xp.2.2 y).2.2.2 j).1.1 hy n
  have hVi : ∀ y, (∀ n, ‖S.C.co (X.ex y) j n‖ ≤ 1) → y ∈ M.V (X.w j).1 := fun y hy => ((X.xp.2.2 y).2.2.2 j).1.2 hy
  have reduction_mul₂ : ∀ y ∈ M.V (X.w j).1, ∀ y' ∈ M.V (X.w j).1, M.red (X.w j).1 (y * y') = M.red (X.w j).1 y * M.red (X.w j).1 y' :=
    fun y hy y' hy' => by
      unfold GaussModel.red; rw [dif_pos hy, dif_pos hy', dif_pos ((M.V (X.w j).1).mul_mem _ _ hy hy'), ← map_mul]; rfl
  have redone : M.red (X.w j).1 1 = 1 := by unfold GaussModel.red; rw [dif_pos (M.V (X.w j).1).one_mem]; exact map_one _
  have hta : S.C.co (X.ex (X.ta j)) j = Pi.single 1 1 := (X.pl.2.2.2.2 j).2.2.2
  have htaV : X.ta j ∈ M.V (X.w j).1 := hVi _ fun m => by
    rw [hta, Pi.single_apply]; split_ifs <;> simp
  have hshift : ∀ (y : F) (N : ℕ) (m : ℤ), S.C.co (X.ex (y * X.ta j ^ N)) j m = S.C.co (X.ex y) j (m - N) := by
    intro y N m; rw [map_mul, map_pow]; exact coeff_mul_parameter_pow S.C.toLr j hta _ N m
  have hp : ∀ N : ℕ, M.red (X.w j).1 (X.ta j ^ N) = M.red (X.w j).1 (X.ta j) ^ N := by
    intro N
    induction N with
    | zero => simp [redone]
    | succ N ih => rw [pow_succ, reduction_mul₂ _ ((M.V (X.w j).1).pow_mem htaV N) _ htaV, ih, pow_succ]
  have h0 : M.red (X.w j).1 (X.ta j) ≠ 0 := by
    have hu := Voc_unif_ne_zero _ (X.pl.2.2.2.2 j).2.2.1
    exact fun h => hu (by rw [h, map_zero])
  obtain ⟨⟨x, hx⟩, rfl⟩ := (M.rd (X.w j).1).2.2.1 y
  have ht := ((S.C.rg (S.C.co (X.ex x))).1 ⟨_, rfl⟩).2 j
  obtain ⟨N0, hN0⟩ := Filter.eventually_atBot.1 ((Metric.tendsto_nhds.1 ht) 1 one_pos)
  set N : ℕ := (-N0).toNat
  have hxN : x * X.ta j ^ N ∈ DiscRegularFunctions X j := by
    refine ⟨(M.V (X.w j).1).mul_mem _ _ hx ((M.V (X.w j).1).pow_mem htaV N), fun m hm => ?_⟩
    rw [hshift]
    have := hN0 (m - N) (by omega)
    simpa [dist_zero_right] using this
  have hpN : X.ta j ^ N ∈ DiscRegularFunctions X j := by
    refine ⟨(M.V (X.w j).1).pow_mem htaV N, fun m hm => ?_⟩
    have := hshift 1 N m
    rw [one_mul] at this
    rw [this, map_one, UnitCoefficientShift.co_one, if_neg (by omega)]; simp
  refine ⟨_, hxN, _, hpN, by rw [hp]; exact pow_ne_zero _ h0, ?_⟩
  rw [reduction_mul₂ _ hx _ ((M.V (X.w j).1).pow_mem htaV N), mul_div_assoc, div_self (by rw [hp]; exact pow_ne_zero _ h0), mul_one]
  unfold GaussModel.red; rw [dif_pos hx]

theorem exists_eq_div_mem_regular_span {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C) (j : Fin (r + 1))
    (B : Type) [Field B] [Algebra κ B] (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)]
    (hX : IsConstantFieldExtension₄ l κ (M.Fb (X.w j).1) B (L (X.w j).1)) (h1 : (1 : L (X.w j).1) ∈ DiscRegularSpan X B L j)
    (hmul : ∀ h ∈ DiscRegularSpan X B L j, ∀ h' ∈ DiscRegularSpan X B L j, h * h' ∈ DiscRegularSpan X B L j) (a : L (X.w j).1) :
    ∃ h ∈ DiscRegularSpan X B L j, ∃ h' ∈ DiscRegularSpan X B L j, h' ≠ 0 ∧ a = h / h' := by
  let W := DiscRegularSpan X B L j
  let Rs : IntermediateField B (L (X.w j).1) :=
    { carrier := {a | ∃ h ∈ W, ∃ h' ∈ W, h' ≠ 0 ∧ a = h / h'}
      mul_mem' := by
        rintro _ _ ⟨h, hh, h', hh', h0, rfl⟩ ⟨g, hg, g', hg', g0, rfl⟩
        exact ⟨h * g, hmul _ hh _ hg, h' * g', hmul _ hh' _ hg', mul_ne_zero h0 g0, by rw [div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨h, hh, h', hh', h0, rfl⟩ ⟨g, hg, g', hg', g0, rfl⟩
        exact ⟨h * g' + h' * g, W.add_mem (hmul _ hh _ hg') (hmul _ hh' _ hg), h' * g', hmul _ hh' _ hg', mul_ne_zero h0 g0,
          by rw [div_add_div _ _ h0 g0]⟩
      algebraMap_mem' := fun c => ⟨c • 1, W.smul_mem c h1, 1, h1, one_ne_zero, by rw [div_one, Algebra.algebraMap_eq_smul_one]⟩
      inv_mem' := by
        rintro _ ⟨h, hh, h', hh', h0, rfl⟩
        by_cases hz : h = 0
        · exact ⟨0, W.zero_mem, 1, h1, one_ne_zero, by simp [hz]⟩
        · exact ⟨h', hh', h, hh, hz, by rw [inv_div]⟩ }
  have hle : IntermediateField.adjoin B (Set.range (algebraMap (M.Fb (X.w j).1) (L (X.w j).1))) ≤ Rs := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    obtain ⟨x1, hx1, x2, hx2, hne, rfl⟩ := exists_eq_red_div_red₂ X j y
    refine ⟨_, Submodule.subset_span ⟨x1, hx1, rfl⟩, _, Submodule.subset_span ⟨x2, hx2, rfl⟩, ?_, map_div₀ _ _ _⟩
    exact (map_ne_zero _).2 hne
  have htop := hX.2.2.2.2.2.2.2.1.1
  have ha : a ∈ Rs := hle (by rw [htop]; trivial)
  exact ha
end PadicSections.G.LocalCurveModels
