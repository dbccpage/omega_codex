import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Conjugation

namespace AbsoluteGrothendieck.DepthThreeToAllJets.ConjugationDerivative
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan cj)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

theorem weightZero_mul_mem_bidegree_succ_left {φ h : V → ℂ_[p]} {a b : ℕ} (hφ : φ ∈ WeightHomSpan p ρ V 0) (hh : h ∈ BidegreeSpan p ρ V {(a, b)}) :
    φ * h ∈ BidegreeSpan p ρ V {(a + 1, b)} := by
  have h1 : WeightHomSpan p ρ V 0 ≤ (BidegreeSpan p ρ V {(a + 1, b)}).comap (LinearMap.mulRight ℂ_[p] h) := Submodule.span_le.2 fun ψ hψ => by
    have h2 : BidegreeSpan p ρ V {(a, b)} ≤ (BidegreeSpan p ρ V {(a + 1, b)}).comap (LinearMap.mulLeft ℂ_[p] ψ) := Submodule.span_le.2 (by
      rintro _ ⟨_, rfl, l0, l1, e0, e1, m0, m1, rfl⟩
      exact Submodule.subset_span ⟨_, rfl, ψ :: l0, l1, by simpa using e0, e1,
        List.forall_mem_cons.2 ⟨hψ, m0⟩, m1, by simp [mul_assoc]⟩)
    exact h2 hh
  exact h1 hφ

theorem weightOne_mul_mem_bidegree_succ_right {φ h : V → ℂ_[p]} {a b : ℕ} (hφ : φ ∈ WeightHomSpan p ρ V 1) (hh : h ∈ BidegreeSpan p ρ V {(a, b)}) :
    φ * h ∈ BidegreeSpan p ρ V {(a, b + 1)} := by
  have h1 : WeightHomSpan p ρ V 1 ≤ (BidegreeSpan p ρ V {(a, b + 1)}).comap (LinearMap.mulRight ℂ_[p] h) := Submodule.span_le.2 fun ψ hψ => by
    have h2 : BidegreeSpan p ρ V {(a, b)} ≤ (BidegreeSpan p ρ V {(a, b + 1)}).comap (LinearMap.mulLeft ℂ_[p] ψ) := Submodule.span_le.2 (by
      rintro _ ⟨_, rfl, l0, l1, e0, e1, m0, m1, rfl⟩
      exact Submodule.subset_span ⟨_, rfl, l0, ψ :: l1, e0, by simpa using e1, m0,
        List.forall_mem_cons.2 ⟨hψ, m1⟩, by simp [mul_left_comm]⟩)
    exact h2 hh
  exact h1 hφ

theorem bidegree_polynomials_mono {D D' : Set (ℕ × ℕ)} (h : D ⊆ D') : BidegreeSpan p ρ V D ≤ BidegreeSpan p ρ V D' :=
  Submodule.span_mono fun _ ⟨d, hd, hm⟩ => ⟨d, h hd, hm⟩

theorem cj_mem_QQ (hC : Ctx p ρ) (hT : IsSen p (ac p ρ) T) (hV : V.Normal) (hVo : IsOpen (V : Set F)) (q : F)
    {D : Set (ℕ × ℕ)} {h : V → ℂ_[p]} (hh : h ∈ BidegreeSpan p ρ V D) : cj p hV q h ∈ BidegreeSpan p ρ V D := by
  have h1 : ∀ l : List (V → ℂ_[p]), (∀ φ ∈ l, φ ∈ WeightHomsKillingCusps p ρ V 1) → cj p hV q l.prod ∈ BidegreeSpan p ρ V {(0, l.length)} := by
    intro l
    induction l with
    | nil => exact fun _ => Submodule.subset_span ⟨_, rfl, [], [], rfl, rfl, by simp, by simp, by funext v; simp [cj]⟩
    | cons φ l ih =>
      intro hl
      rw [List.prod_cons]
      exact weightOne_mul_mem_bidegree_succ_right (cj_mem_ew hC hT hV hVo q (Submodule.subset_span (hl φ (by simp))))
        (ih fun ψ hψ => hl ψ (by simp [hψ]))
  have h0 : ∀ (b : ℕ) (m : V → ℂ_[p]), cj p hV q m ∈ BidegreeSpan p ρ V {(0, b)} → ∀ l : List (V → ℂ_[p]),
      (∀ φ ∈ l, φ ∈ WeightHomsKillingCusps p ρ V 0) → cj p hV q (l.prod * m) ∈ BidegreeSpan p ρ V {(l.length, b)} := by
    intro b m hm l
    induction l with
    | nil => intro _; simpa using hm
    | cons φ l ih =>
      intro hl
      rw [List.prod_cons, mul_assoc]
      exact weightZero_mul_mem_bidegree_succ_left (cj_mem_ew hC hT hV hVo q (Submodule.subset_span (hl φ (by simp))))
        (ih fun ψ hψ => hl ψ (by simp [hψ]))
  induction hh using Submodule.span_induction with
  | mem h hm =>
    obtain ⟨d, hd, l0, l1, e0, e1, m0, m1, rfl⟩ := hm
    refine bidegree_polynomials_mono ?_ (h0 _ _ (h1 l1 m1) l0 m0)
    rintro _ rfl
    rwa [e0, e1]
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha

theorem conj_mem_abelianisationKernel_of_normal (hV : V.Normal) {z : F} (hz : z ∈ AbelianisationKernel p V) (y : F) : y * z * y⁻¹ ∈ AbelianisationKernel p V := by
  obtain ⟨h, h0⟩ := hz
  refine ⟨hV.conj_mem z h y, fun φ hφ => ?_⟩
  simpa [cj] using h0 _ (cj_mem_hm hV y⁻¹ hφ)

theorem exists_open_ac_stable_abelianisationKernel (hC : Ctx p ρ) (hV : V.Normal) (hVo : IsOpen (V : Set F)) : ∃ H : Subgroup (padicInertiaSubgroup p),
    IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ σ ∈ H, ∀ z ∈ AbelianisationKernel p V, ac p ρ σ z ∈ AbelianisationKernel p V := by
  obtain ⟨H, R, x, w, hHo, hH0, hK, hx, ⟨hx0, hsp⟩, -⟩ := FirstOrderJetsCompleteCurves.U.frameExists_holds p H0 F ρ hC V hV hVo
  refine ⟨H, hHo, fun σ hσ z hz => ?_⟩
  obtain ⟨h, h0⟩ := hz
  rw [ac, dif_pos (hH0 hσ)]
  have h1 := (hK ⟨σ, hH0 hσ⟩ hσ z).2 h
  refine ⟨h1, fun φ hφ => ?_⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (hsp φ hφ.1 hφ.2)
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Pi.smul_apply, (hx i).2.2 ⟨σ, hH0 hσ⟩ hσ ⟨z, h⟩ h1, h0 _ ⟨(hx i).2.1, hx0 i⟩,
    show ∀ τ : padicInertiaSubgroup p, τ • (0 : ℂ_[p]) = 0 from fun τ => smul_zero τ, mul_zero, smul_zero]

def extendByZeroToCoset (p : ℕ) [Fact p.Prime] (V : Subgroup F) (q : F) : (V → ℂ_[p]) →ₗ[ℂ_[p]] (F → ℂ_[p]) where
  toFun := xt p V q
  map_add' f g := by funext y; simp only [xt, Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by funext y; simp only [xt, Pi.smul_apply]; split_ifs <;> simp

theorem xt_apply_of_mul_inv_mem (q : F) (m : V → ℂ_[p]) (y : F) (h : y * q⁻¹ ∈ V) : xt p V q m y = m ⟨y * q⁻¹, h⟩ := dif_pos h

theorem xt_apply_self (q : F) (m : V → ℂ_[p]) : xt p V q m q = m 1 :=
  (xt_apply_of_mul_inv_mem q m q (by simp)).trans (congrArg m (Subtype.ext (by simp)))

theorem extend_list_prod_mem_and_apply_eq_zero (hC : Ctx p ρ) (hT : IsSen p (ac p ρ) T) (hV : V.Normal) (hVo : IsOpen (V : Set F)) (q : F)
    (l : List (V → ℂ_[p])) (hl : ∀ φ ∈ l, φ ∈ HomsKillingCusps p V) :
    xt p V q l.prod ∈ Fn p (ac p ρ) ∧ (l.length ≠ 1 → T (xt p V q l.prod) q = 0) := by
  obtain ⟨⟨A, hA⟩, -, hL⟩ := SenOperatorOnFunctions.Top.senFunctions_innerNilpotentAlgebraStep_holds p hC.1.1 F (ac p ρ) T hT
  have hm : ∀ g, g ∈ A ↔ g ∈ Fn p (ac p ρ) := fun g => by rw [← hA]; rfl
  induction l with
  | nil =>
    have h1 := SenOperatorOnFunctions.OrderOneCase.extendByZero_one_mul_left p V q
    exact ⟨finiteFunction_of_mem_polynomial hC hT hV hVo (SenOperatorOnFunctions.OrderOneCase.mem_Pol_one_of_left_invariant p V _ h1 (SenOperatorOnFunctions.OrderOneCase.tgt_cont p V hVo _ h1)), fun _ => by
      rw [List.prod_nil, FirstOrderJetsCompleteCurves.U.killsQuotientFunctions_holds p H0 F ρ hC T hT V hV hVo _ h1]; rfl⟩
  | cons φ l ih =>
    have hφ := hl φ (by simp)
    have hF : xt p V q φ ∈ Fn p (ac p ρ) := by
      convert finiteFunction_of_mem_polynomial hC hT hV hVo (comp_mul_right_mem_pol (SenOperatorOnFunctions.WeightFrameBasis.extendByZero_hom_mem_Pol_two p hVo φ hφ.1) q⁻¹) using 1
      funext y
      rw [SenOperatorOnFunctions.WeightFrameBasis.extendByZero_one_apply, xt]
    have hl' : ∀ ψ ∈ l, ψ ∈ HomsKillingCusps p V := fun ψ hψ => hl ψ (by simp [hψ])
    obtain ⟨i1, -⟩ := ih hl'
    rw [List.prod_cons, SenOperatorOnFunctions.OrderOneCase.extendByZero_mul]
    refine ⟨(hm _).1 (A.mul_mem ((hm _).2 hF) ((hm _).2 i1)), fun hn => ?_⟩
    rw [hL _ hF _ i1, Pi.add_apply, Pi.mul_apply, Pi.mul_apply, xt_apply_self, xt_apply_self, hφ.2 1 (one_mem _)]
    cases l with
    | nil => simp at hn
    | cons ψ l => rw [List.prod_cons, Pi.mul_apply, (hl' ψ (by simp)).2 1 (one_mem _)]; ring

end
end AbsoluteGrothendieck.DepthThreeToAllJets.ConjugationDerivative
