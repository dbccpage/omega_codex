import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Basic

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FunctionalWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

theorem weight_zero_hom_mul_mem_monomials {φ m : V → ℂ_[p]} {d : ℕ × ℕ} (hφ : φ ∈ WeightHomsKillingCusps p ρ V 0) (hm : m ∈ Mon p ρ V d) :
    φ * m ∈ Mon p ρ V (d.1 + 1, d.2) := by
  obtain ⟨l0, l1, e0, e1, m0, m1, rfl⟩ := hm
  exact ⟨φ :: l0, l1, by simpa using e0, e1, List.forall_mem_cons.2 ⟨hφ, m0⟩, m1, by simp [mul_assoc]⟩

theorem weight_one_hom_mul_mem_monomials {φ m : V → ℂ_[p]} {d : ℕ × ℕ} (hφ : φ ∈ WeightHomsKillingCusps p ρ V 1) (hm : m ∈ Mon p ρ V d) :
    φ * m ∈ Mon p ρ V (d.1, d.2 + 1) := by
  obtain ⟨l0, l1, e0, e1, m0, m1, rfl⟩ := hm
  exact ⟨l0, φ :: l1, e0, by simpa using e1, m0, List.forall_mem_cons.2 ⟨hφ, m1⟩, by simp [mul_left_comm]⟩

theorem one_mem_monomials_zero_zero : (1 : V → ℂ_[p]) ∈ Mon p ρ V (0, 0) := ⟨[], [], rfl, rfl, by simp, by simp, by simp⟩

theorem monomials_bidegree_induction {P : ℕ × ℕ → (V → ℂ_[p]) → Prop} (h0 : P (0, 0) 1)
    (h1 : ∀ (d : ℕ × ℕ) (g φ : V → ℂ_[p]), φ ∈ WeightHomsKillingCusps p ρ V 0 → P d g → P (d.1 + 1, d.2) (φ * g))
    (h2 : ∀ (d : ℕ × ℕ) (g φ : V → ℂ_[p]), φ ∈ WeightHomsKillingCusps p ρ V 1 → P d g → P (d.1, d.2 + 1) (φ * g)) :
    ∀ d : ℕ × ℕ, ∀ m ∈ Mon p ρ V d, P d m := by
  rintro ⟨a, b⟩ _ ⟨l0, l1, e0, e1, m0, m1, rfl⟩
  simp only at e0 e1
  subst e0 e1
  induction l0 with
  | nil =>
    rw [List.prod_nil, one_mul]
    induction l1 with
    | nil => exact h0
    | cons φ l ih =>
      rw [List.prod_cons]
      exact h2 _ _ φ (m1 φ (by simp)) (ih fun ψ hψ => m1 ψ (by simp [hψ]))
  | cons φ l ih =>
    rw [List.prod_cons, mul_assoc]
    exact h1 _ _ φ (m0 φ (by simp)) (ih fun ψ hψ => m0 ψ (by simp [hψ]))

theorem form_translate_hom_mul {φ g : V → ℂ_[p]} (hφ : ∀ a b : V, φ (a * b) = φ a + φ b) (κ : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) :
    (fun v : V => κ fun u : V => (φ * g) (u * v)) =
      (fun v : V => (κ.comp (LinearMap.mulLeft ℂ_[p] φ)) fun u : V => g (u * v)) +
        φ * fun v : V => κ fun u : V => g (u * v) := by
  funext v
  rw [Pi.add_apply, Pi.mul_apply, LinearMap.comp_apply, ← smul_eq_mul (φ v), ← map_smul, ← map_add]
  congr 1
  funext u
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, LinearMap.mulLeft_apply, hφ]
  ring

theorem form_translate_monomial_mem_monomialSpan (d : ℕ × ℕ) (m : V → ℂ_[p]) (hm : m ∈ Mon p ρ V d) : ∀ κ : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
    (fun v : V => κ fun u : V => m (u * v)) ∈
      BidegreeSpan p ρ V {d2 | ∃ d1 : ℕ × ℕ, d1 + d2 = d ∧ ∃ m' ∈ Mon p ρ V d1, κ m' ≠ 0} := by
  revert d m
  refine monomials_bidegree_induction (fun κ => ?_) (fun d g φ hφ ih κ => ?_) (fun d g φ hφ ih κ => ?_)
  · by_cases h : κ 1 = 0
    · have e : (fun v : V => κ fun u : V => (1 : V → ℂ_[p]) (u * v)) = 0 := funext fun v => h
      rw [e]; exact zero_mem _
    · have e : (fun v : V => κ fun u : V => (1 : V → ℂ_[p]) (u * v)) = κ 1 • (1 : V → ℂ_[p]) := funext fun v => by
        rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; rfl
      rw [e]
      refine Submodule.smul_mem _ _ (monomial_mem_bidegreeSpan p ρ V (d := (0, 0)) ?_ one_mem_monomials_zero_zero)
      exact ⟨(0, 0), rfl, 1, one_mem_monomials_zero_zero, h⟩
  · rw [form_translate_hom_mul (isHom_of_mem_weightHomsKillingCusps p ρ V hφ).2]
    refine add_mem (bidegreeSpan_mono p ρ V ?_ (ih _)) (bidegreeSpan_mono p ρ V ?_ (weightZero_mul_mem_bidegreeSpan p ρ V _ hφ (ih κ)))
    · rintro d2 ⟨d1, rfl, m', hm', h⟩
      exact ⟨_, by ext <;> simp <;> ring, _, weight_zero_hom_mul_mem_monomials hφ hm', h⟩
    · rintro _ ⟨d2, ⟨d1, rfl, h⟩, rfl⟩
      exact ⟨d1, by ext <;> simp <;> ring, h⟩
  · rw [form_translate_hom_mul (isHom_of_mem_weightHomsKillingCusps p ρ V hφ).2]
    refine add_mem (bidegreeSpan_mono p ρ V ?_ (ih _)) (bidegreeSpan_mono p ρ V ?_ (weightOne_mul_mem_bidegreeSpan p ρ V _ hφ (ih κ)))
    · rintro d2 ⟨d1, rfl, m', hm', h⟩
      exact ⟨_, by ext <;> simp <;> ring, _, weight_one_hom_mul_mem_monomials hφ hm', h⟩
    · rintro _ ⟨d2, ⟨d1, rfl, h⟩, rfl⟩
      exact ⟨d1, by ext <;> simp <;> ring, h⟩

theorem form_translate_mem_monomialSpan {S D D' : Set (ℕ × ℕ)} (κ : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
    (hκ : ∀ d : ℕ × ℕ, d ∉ S → ∀ m ∈ Mon p ρ V d, κ m = 0)
    (hD : ∀ d1 ∈ S, ∀ d2 : ℕ × ℕ, d1 + d2 ∈ D → d2 ∈ D') {h : V → ℂ_[p]} (hh : h ∈ BidegreeSpan p ρ V D) :
    (fun v : V => κ fun u : V => h (u * v)) ∈ BidegreeSpan p ρ V D' := by
  induction hh using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, hm⟩ := hm
    refine bidegreeSpan_mono p ρ V ?_ (form_translate_monomial_mem_monomialSpan d m hm κ)
    rintro d2 ⟨d1, rfl, m', hm', h⟩
    by_contra hn
    exact h (hκ d1 (fun h1 => hn (hD d1 h1 d2 hd)) m' hm')
  | zero =>
    have e : (fun v : V => κ fun u : V => (0 : V → ℂ_[p]) (u * v)) = 0 := funext fun v => map_zero κ
    rw [e]; exact zero_mem _
  | add a b _ _ ha hb =>
    convert add_mem ha hb using 1
    funext v
    rw [Pi.add_apply, ← map_add]; rfl
  | smul c a _ ha =>
    convert Submodule.smul_mem _ c ha using 1
    funext v
    rw [Pi.smul_apply, ← map_smul]; rfl

theorem supported_form_congr {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : Sup V κ) {m m' : F → ℂ_[p]} (h : ∀ v : V, m v = m' v) :
    κ m = κ m' := by
  rw [← sub_eq_zero, ← map_sub]
  exact hκ _ fun v hv => sub_eq_zero.2 (h ⟨v, hv⟩)

theorem supported_form_eq_comp_extend {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : Sup V κ) {m : F → ℂ_[p]} {g : V → ℂ_[p]}
    (h : ∀ v : V, m v = g v) : κ m = κ.comp (extendByZeroLinear p V) g :=
  supported_form_congr hκ fun v => (h v).trans (xt_one_apply_coe g v).symm

theorem form_comp_extend_monomial_eq_zero_of_not_mem {S : Set (ℕ × ℕ)} {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : SupportedInBidegrees p ρ V S κ) (d : ℕ × ℕ) (hd : d ∉ S)
    (m : V → ℂ_[p]) (hm : m ∈ Mon p ρ V d) : κ.comp (extendByZeroLinear p V) m = 0 :=
  hκ.2 d hd _ (by
    have e : (fun v : V => extendByZeroLinear p V m v) = m := funext fun v => xt_one_apply_coe m v
    rw [e]; exact hm)

theorem dy_lf_mem_QQ {S D D' : Set (ℕ × ℕ)} {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : SupportedInBidegrees p ρ V S κ)
    (hD : ∀ d1 ∈ S, ∀ d2 : ℕ × ℕ, d1 + d2 ∈ D → d2 ∈ D') {f : F → ℂ_[p]} (hf : f ∈ CuspQuotientBidegreeFunctionals p ρ V D) (y : F) :
    dy p V (DifferenceContractionEnd κ f) y ∈ BidegreeSpan p ρ V D' := by
  convert form_translate_mem_monomialSpan _ (form_comp_extend_monomial_eq_zero_of_not_mem hκ) hD (hf.2.2 y) using 1
  funext v
  show κ _ - κ _ = _
  rw [← map_sub]
  refine supported_form_eq_comp_extend hκ.1 fun u => ?_
  simp only [Pi.sub_apply, dy, Subgroup.coe_mul, mul_assoc]
  ring

end
end AbsoluteGrothendieck.DepthThreeToAllJets.FunctionalWeights
