import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.QuadraticFormVanishing.FunctionalFamilies

namespace AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient Bas cj)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ : H0 →* MulAut F} {V : Subgroup F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {ψ : F → ℂ_[p]} {Φ : ℕ → F → ℂ_[p]} {l κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}

def kl_S (ρ : H0 →* MulAut F) (V : Subgroup F) : Submodule ℂ_[p] (F → ℂ_[p]) where
  carrier := QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 4 1)
  add_mem' := by
    rintro f g ⟨⟨f1, f2, f3⟩, f4⟩ ⟨⟨g1, g2, g3⟩, g4⟩
    refine ⟨⟨f1.add g1, by simp [f2, g2], fun y => ?_⟩, fun y r hr => by simp [f4 y r hr, g4 y r hr]⟩
    convert Submodule.add_mem _ (f3 y) (g3 y) using 1
    funext v
    simp only [dy, Pi.add_apply]
    ring
  zero_mem' := ⟨⟨continuous_const, rfl, fun y => by
    convert Submodule.zero_mem _ using 1
    funext v
    simp [dy]⟩, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro a f ⟨⟨f1, f2, f3⟩, f4⟩
    refine ⟨⟨f1.const_smul a, by simp [f2], fun y => ?_⟩, fun y r hr => by simp [f4 y r hr]⟩
    convert Submodule.smul_mem _ a (f3 y) using 1
    funext v
    simp only [dy, Pi.smul_apply, smul_eq_mul]
    ring

theorem kl_mem (h : kl_Fam ρ V ψ Φ) {n : ℕ} (hn : n ≤ 4) : Φ n ∈ kl_S ρ V :=
  quotientBidegreeFunctionals_mono p ρ V (D := TotalAndWeightOneDegreeBelow n 1) (D' := TotalAndWeightOneDegreeBelow 4 1) (fun _ hd => ⟨lt_of_lt_of_le hd.1 hn, hd.2⟩) (h.sk n)

theorem kl_T (hA : TlA p ρ T V) {f : F → ℂ_[p]} (hf : f ∈ kl_S ρ V) : T f ∈ kl_S ρ V := (hA.st 4 1 f hf).1

theorem kl_L (hA : TlA p ρ T V) (hl : Sup V l) {f : F → ℂ_[p]} (hf : f ∈ kl_S ρ V) : DifferenceContractionEnd l f ∈ kl_S ρ V :=
  ((hA.st 4 1 f hf).2.2.2 0 l ⟨hl, fun _ hd => absurd (Nat.zero_le _) hd⟩).1

theorem operator_congr_on_subgroup (hV : IsOpenNormalOverN V) (hA : TlA p ρ T V) {f g : F → ℂ_[p]} (hf : f ∈ kl_S ρ V) (hg : g ∈ kl_S ρ V)
    (e : ∀ z ∈ V, f z = g z) : ∀ z ∈ V, T f z = T g z := fun z hz => by
  have := (hA.loc 5 _ (hA.st 4 1 _ (Submodule.sub_mem _ hf hg)).2.1 V hV.2.1 hV.2.2).1
    (fun y hy => by simp [e y hy]) z hz
  rwa [map_sub, Pi.sub_apply, sub_eq_zero] at this

theorem operator_congr_on_abelianisationKernel (hV : IsOpenNormalOverN V) (hA : TlA p ρ T V) {f g : F → ℂ_[p]} (hf : f ∈ kl_S ρ V) (hg : g ∈ kl_S ρ V)
    (e : ∀ z ∈ AbelianisationKernel p V, f z = g z) : ∀ z ∈ AbelianisationKernel p V, T f z = T g z := fun z hz => by
  have := (hA.loc 5 _ (hA.st 4 1 _ (Submodule.sub_mem _ hf hg)).2.1 V hV.2.1 hV.2.2).2
    (fun y hy => by simp [e y hy]) z hz
  rwa [map_sub, Pi.sub_apply, sub_eq_zero] at this

omit [IsTopologicalGroup F] in
theorem kl_L1 (h : kl_Fam ρ V ψ Φ) (hl : SupportedInBidegrees p ρ V {(1, 0)} l) (n : ℕ) {y : F} (hy : y ∈ V) :
    DifferenceContractionEnd l (Φ (n + 1)) y = (n + 1) * l ψ * Φ n y := by
  simpa using contraction_family_eq_choose_mul h hl (a := 1) (fun i hi => by simpa using hi) (n + 1) hy

theorem operator_contraction_family_succ (hV : IsOpenNormalOverN V) (hA : TlA p ρ T V) (h : kl_Fam ρ V ψ Φ) (hl : SupportedInBidegrees p ρ V {(1, 0)} l) {n : ℕ} (hn : n ≤ 3)
    {y : F} (hy : y ∈ V) : T (DifferenceContractionEnd l (Φ (n + 1))) y = (n + 1) * l ψ * T (Φ n) y ∧
      DifferenceContractionEnd l (T (Φ (n + 1))) y = (n + 1) * l ψ * T (Φ n) y := by
  have m1 := kl_mem h (n := n + 1) (by omega)
  have e1 := operator_congr_on_subgroup hV hA (kl_L hA hl.1 m1) (Submodule.smul_mem _ ((n + 1) * l ψ) (kl_mem h (n := n) (by omega)))
    (fun z hz => kl_L1 h hl n hz) y hy
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at e1
  have e2 := (hA.functionalCondition 4 _ (quotientBidegreeFunctionals_mono p ρ V (fun _ hd => hd.1) m1).1 l hl.1).2 0
    (supportedInBidegrees_mono p ρ hl (by rintro _ rfl; rfl))
  exact ⟨e1, by rw [e2]; simpa using e1⟩

theorem kl_O (hV : IsOpenNormalOverN V) (hA : TlA p ρ T V) (h : kl_Fam ρ V ψ Φ) (hl : SupportedInBidegrees p ρ V {(1, 0)} l) {n : ℕ} (hn : n ≤ 2)
    {z : F} (hz : z ∈ V) : PP (T - DifferenceContractionEnd l) 2 (Φ (n + 2)) z = T (T (Φ (n + 2))) z - T (Φ (n + 2)) z -
      (n + 2) * l ψ * (2 * T (Φ (n + 1)) z - Φ (n + 1) z) + (n + 2) * (n + 1) * l ψ ^ 2 * Φ n z := by
  obtain ⟨e1, e2⟩ := operator_contraction_family_succ hV hA h hl (n := n + 1) (by omega) hz
  have e3 : DifferenceContractionEnd l (DifferenceContractionEnd l (Φ (n + 2))) z = DifferenceContractionEnd l ((((n + 1 : ℕ) + 1 : ℂ_[p]) * l ψ) • Φ (n + 1)) z :=
    kl_sup hl.1 fun w hw => by
      rw [kl_L1 h hl (n + 1) hw, kl_L1 h hl (n + 1) (V.mul_mem hw hz)]
      rfl
  rw [map_smul, Pi.smul_apply, smul_eq_mul, kl_L1 h hl n hz] at e3
  have e4 := kl_L1 h hl (n + 1) hz
  simp only [PP, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, Nat.cast_zero, Nat.cast_one,
    sub_zero, map_sub, Pi.sub_apply]
  rw [e1, e2, e3, e4]
  push_cast
  ring

def kl_E (T : Module.End ℂ_[p] (F → ℂ_[p])) (V : Subgroup F) (Φ : ℕ → F → ℂ_[p]) (x k : ℂ_[p]) : Prop :=
  ∀ z ∈ AbelianisationKernel p V, T (T (Φ 2)) z = T (Φ 2) z ∧ T (T (Φ 3)) z - T (Φ 3) z = 3 * x * (2 * T (Φ 2) z - Φ 2 z) ∧
    T (T (Φ 4)) z - T (Φ 4) z - 4 * x * (2 * T (Φ 3) z - Φ 3 z) + 12 * x ^ 2 * Φ 2 z = 6 * k * Φ 2 z

theorem kl_z1 (hV : IsOpenNormalOverN V) (hA : TlA p ρ T V) (h : kl_Fam ρ V ψ Φ) {z : F} (hz : z ∈ AbelianisationKernel p V) :
    Φ 1 z = 0 ∧ T (Φ 1) z = 0 ∧ T (Φ 0) z = 0 := by
  have a : ∀ y ∈ AbelianisationKernel p V, Φ 1 y = 0 := fun y hy => hy.2 _ (kl_hm1 h)
  refine ⟨a z hz, ?_, ?_⟩
  · simpa using operator_congr_on_abelianisationKernel hV hA (kl_mem h (n := 1) (by omega)) (Submodule.zero_mem _) a z hz
  · simpa using operator_congr_on_subgroup hV hA (kl_mem h (n := 0) (by omega)) (Submodule.zero_mem _) h.z0 z hz.1

theorem kl_eq (hV : IsOpenNormalOverN V) (hA : TlA p ρ T V) (h : kl_Fam ρ V ψ Φ) (hl : SupportedInBidegrees p ρ V {(1, 0)} l)
    (hκ : SupportedInBidegrees p ρ V {d | d.1 + d.2 = 2} κ)
    (hO : ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 4 1), ∀ z ∈ AbelianisationKernel p V, PP (T - DifferenceContractionEnd l) 2 f z = DifferenceContractionEnd κ f z) : kl_E T V Φ (l ψ) (κ (ψ ^ 2)) := by
  intro z hz
  obtain ⟨a1, a2, -⟩ := kl_z1 hV hA h hz
  have a0 := h.z0 z hz.1
  have b := fun (n : ℕ) (hn : n ≤ 2) => ((kl_O hV hA h hl hn hz.1).symm.trans
    (hO _ (kl_mem h (n := n + 2) (by omega)) z hz)).trans
      (contraction_family_eq_choose_mul h hκ (a := 2) (fun i hi => by simpa using hi) (n + 2) hz.1)
  have b0 := b 0 (by omega)
  have b1 := b 1 (by omega)
  have b2 := b 2 (by omega)
  simp only [zero_add, a0, a1, a2, Nat.reduceAdd, Nat.choose, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero] at b0 b1 b2
  exact ⟨by linear_combination b0, by linear_combination b1, by linear_combination b2⟩

theorem kl_uniq (hV : IsOpenNormalOverN V) (hA : TlA p ρ T V) (h : kl_Fam ρ V ψ Φ) {x k x' k' : ℂ_[p]} (e : kl_E T V Φ x k)
    (e' : kl_E T V Φ x' k') {z : F} (hz : z ∈ AbelianisationKernel p V) (h0 : Φ 2 z ≠ 0) : k = k' := by
  have m := kl_mem h (n := 2) (by omega)
  have hx : x = x' := by
    by_contra hne
    have a : ∀ y ∈ AbelianisationKernel p V, ((2 : ℂ_[p]) • T (Φ 2)) y = Φ 2 y := fun y hy => by
      have : 3 * (x - x') * (2 * T (Φ 2) y - Φ 2 y) = 0 := by linear_combination (e' y hy).2.1 - (e y hy).2.1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero three_ne_zero (sub_ne_zero.2 hne)))
    have b := operator_congr_on_abelianisationKernel hV hA (Submodule.smul_mem _ 2 (kl_T hA m)) m a z hz
    have a' := a z hz
    rw [map_smul, Pi.smul_apply, smul_eq_mul, (e z hz).1] at b
    rw [Pi.smul_apply, smul_eq_mul] at a'
    exact h0 (by linear_combination 2 * b - a')
  subst hx
  have : 6 * (k - k') * Φ 2 z = 0 := by linear_combination (e' z hz).2.2 - (e z hz).2.2
  exact sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h0)).resolve_left (by norm_num))
end
end AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
