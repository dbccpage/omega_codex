import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.AbelianisationKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Generators.PrescribedDifferences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.Differences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DepthFour.WeightOne

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorTraceBound (dif)
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient Bas HasBilinearPart om)
open AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} 

def quotientFunctionsDegreeLT (p : ℕ) [Fact p.Prime] (V : Subgroup F) (j : ℕ) : Submodule ℂ_[p] (F → ℂ_[p]) where
  carrier := {f | f ∈ Pol p V j ∧ FactorsThroughCuspQuotient f}
  add_mem' {f g} hf hg := ⟨(polynomialFunctionSubmodule p V j).add_mem hf.1 hg.1, fun y r hr => by
    simp only [Pi.add_apply, hf.2 y r hr, hg.2 y r hr]⟩
  zero_mem' := ⟨(polynomialFunctionSubmodule p V j).zero_mem, fun _ _ _ => rfl⟩
  smul_mem' c f hf := ⟨(polynomialFunctionSubmodule p V j).smul_mem c hf.1, fun y r hr => by simp only [Pi.smul_apply, hf.2 y r hr]⟩

theorem of_mono (hV : IsOpenNormalOverN V) {j j' : ℕ} (h : j ≤ j') {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V j) : f ∈ quotientFunctionsDegreeLT p V j' := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ⟨polynomial_subset_polynomial_succ hV.1 _ ih.1, ih.2⟩

theorem left_translate_mem_boundedDegree (hV : IsOpenNormalOverN V) {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V j) (u : F) :
    (fun y => f (u * y)) ∈ quotientFunctionsDegreeLT p V j :=
  ⟨mul_left_mem_polynomial hV.1 hf.1 u, fun y r hr => by simpa only [mul_assoc] using hf.2 (u * y) r hr⟩

theorem right_translate_mem_boundedDegree {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V j) (u : F) : (fun y => f (y * u)) ∈ quotientFunctionsDegreeLT p V j :=
  ⟨comp_mul_right_mem_pol hf.1 u, fun y r hr => by
    have := hf.2 (y * u) _ (ClosedNormalSubgroupData.nrm.conj_mem r hr u⁻¹)
    simpa [mul_assoc] using this⟩

theorem leftDifference_mem_quotientFunctionsDegreeLT (hV : IsOpenNormalOverN V) {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V (j + 1)) {u : F} (hu : u ∈ V) :
    (fun y => f (u * y) - f y) ∈ quotientFunctionsDegreeLT p V j :=
  ⟨⟨(left_translate_mem_boundedDegree hV hf u).1.1.sub hf.1.1, fun l hl hn y => by
    have := hf.1.2 (u :: l) (by simpa using ⟨hu, hl⟩) (by simpa using hn) y
    simpa only [dif, mul_assoc] using this⟩, ((quotientFunctionsDegreeLT p V _).sub_mem (left_translate_mem_boundedDegree hV hf u) hf).2⟩

theorem rightDifference_mem_quotientFunctionsDegreeLT (hV : IsOpenNormalOverN V) {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V (j + 1)) {u : F} (hu : u ∈ V) :
    (fun y => f (y * u) - f y) ∈ quotientFunctionsDegreeLT p V j :=
  ⟨⟨(right_translate_mem_boundedDegree hf u).1.1.sub hf.1.1, fun l hl hn y => by
    have := hf.1.2 (l ++ [y * u * y⁻¹]) (fun v hv => by
      rcases List.mem_append.1 hv with h | h
      exacts [hl v h, List.mem_singleton.1 h ▸ hV.1.conj_mem u hu y]) (by simpa using hn) y
    rw [SenOperatorOnFunctions.PolynomialFunctionDifferences.poly_dif_concat] at this
    rw [SenOperatorOnFunctions.Top.top_dif_sub l (fun z => f (z * y * u)) fun z => f (z * y)]
    simpa [mul_assoc] using this⟩, ((quotientFunctionsDegreeLT p V _).sub_mem (right_translate_mem_boundedDegree hf u) hf).2⟩

theorem of_cst (hV : IsOpenNormalOverN V) (a : ℂ_[p]) (j : ℕ) : (fun _ : F => a) ∈ quotientFunctionsDegreeLT p V (j + 1) :=
  of_mono hV (Nat.le_add_left 1 j) ⟨mem_polynomial_succ_of_differences continuous_const fun v _ => by
    simp only [sub_self]; exact (polynomialFunctionSubmodule p V 0).zero_mem, fun _ _ _ => rfl⟩

theorem of_zero {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V 0) : f = 0 := by
  funext y
  simpa [dif] using hf.1.2 [] (by simp) rfl y

theorem of_mul (hV : IsOpenNormalOverN V) {e : F → ℂ_[p]} (he : e ∈ quotientFunctionsDegreeLT p V 2) (ha : ∀ u ∈ V, ∀ y, e (u * y) = e u + e y) (j : ℕ) :
    ∀ f ∈ quotientFunctionsDegreeLT p V j, e * f ∈ quotientFunctionsDegreeLT p V (j + 1) := by
  induction j with
  | zero => intro f hf; rw [of_zero hf, mul_zero]; exact Submodule.zero_mem _
  | succ j ih =>
    intro f hf
    refine ⟨mem_polynomial_succ_of_differences (he.1.1.mul hf.1.1) fun u hu => ?_, fun y r hr => by simp only [Pi.mul_apply, he.2 y r hr, hf.2 y r hr]⟩
    convert ((quotientFunctionsDegreeLT p V _).add_mem (Submodule.smul_mem _ (e u) (left_translate_mem_boundedDegree hV hf u)) (ih _ (leftDifference_mem_quotientFunctionsDegreeLT hV hf hu))).1 using 1
    funext y
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha u hu]
    ring

theorem of_two {f : F → ℂ_[p]} (hc : Continuous f) (hk : FactorsThroughCuspQuotient f)
    (h : ∀ u ∈ V, ∀ v ∈ V, dif [u, v] f = 0) : (fun v : V => f v - f 1) ∈ HomsKillingCusps p V := by
  refine ⟨⟨(hc.comp continuous_subtype_val).sub continuous_const, fun u v => ?_⟩, fun r hr => ?_⟩
  · have := h u u.2 v v.2
    simp only [dif, mul_one] at this
    simp only [Subgroup.coe_mul]
    linear_combination this
  · have := hk 1 r hr
    rw [one_mul] at this
    simp [this]

theorem iteratedDifference_eq_zero_of_quotientFunctionsDegreeLT {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V j) {l : List F} (hl : ∀ v ∈ l, v ∈ V) (hn : l.length = j) :
    dif l f = 0 := by simpa using hf.1.2 l hl hn 1

theorem of_hom2 {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V 2) : (fun v : V => f v - f 1) ∈ HomsKillingCusps p V :=
  of_two hf.1.1 hf.2 fun u hu v hv => iteratedDifference_eq_zero_of_quotientFunctionsDegreeLT hf (by simpa using ⟨hu, hv⟩) rfl

theorem of_lift (hV : IsOpenNormalOverN V) {φ : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V) :
    ∃ e ∈ quotientFunctionsDegreeLT p V 2, (∀ v : V, e v = φ v) ∧ ∀ u ∈ V, ∀ y, e (u * y) = e u + e y := by
  obtain ⟨e, h1, h2, h3, h4⟩ := GeneratorDifferences.exists_continuous_extension_over_cosets hV φ hφ.1.1 fun v n hn => by rw [hφ.1.2, hφ.2 n hn, add_zero]
  have ha : ∀ u ∈ V, ∀ y, e (u * y) = e u + e y := fun u hu y => by
    obtain ⟨v0, h⟩ := h4 y
    have h' := h 1
    simp only [OneMemClass.coe_one, one_mul] at h'
    rw [h ⟨u, hu⟩, h', hφ.1.2, h3 ⟨u, hu⟩]
  refine ⟨e, ⟨mem_polynomial_succ_of_differences h1 fun u hu => ?_, h2⟩, h3, ha⟩
  simpa only [ha u hu, add_sub_cancel_right] using (of_cst hV (e u) 0).1

theorem of_ext (hV : IsOpenNormalOverN V) {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V j) :
    ∃ e : F → ℂ_[p], Continuous e ∧ FactorsThroughCuspQuotient e ∧ (∀ v ∈ V, e v = f v) ∧ ∀ y : F, ∃ v0 ∈ V, ∀ v ∈ V, e (v * y) = f (v * v0) := by
  obtain ⟨e, h1, h2, h3, h4⟩ := GeneratorDifferences.exists_continuous_extension_over_cosets hV (fun v : V => f v) (hf.1.1.comp continuous_subtype_val)
    fun v n hn => hf.2 v n hn
  exact ⟨e, h1, h2, fun v hv => h3 ⟨v, hv⟩, fun y => (h4 y).elim fun v0 h => ⟨v0, v0.2, fun v hv => h ⟨v, hv⟩⟩⟩

omit [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] in
theorem of_rel {g : ℕ} (α β : Fin g → V) (f : F → ℂ_[p]) (B : F → F → ℂ_[p])
    (hB : ∀ u ∈ V, ∀ v ∈ V, f (u * v) = f u + f v - f 1 + B u v)
    (ha : ∀ u ∈ V, ∀ u' ∈ V, ∀ v ∈ V, B (u * u') v = B u v + B u' v) (h0 : f (pf α β g) = f 1) :
    of_con (fun r s => B (gn α β r) (gn α β s)) = 0 := by
  have hc : ∀ a ∈ V, ∀ b ∈ V, cm a b ∈ V ∧ (∀ v ∈ V, B (cm a b) v = 0) ∧ f (cm a b) - f 1 = B a b - B b a := by
    intro a ha' b hb
    have hm : cm a b ∈ V := V.mul_mem (V.mul_mem (V.mul_mem ha' hb) (V.inv_mem ha')) (V.inv_mem hb)
    have e : cm a b * (b * a) = a * b := by simp [cm, mul_assoc]
    have h1 : ∀ v ∈ V, B (cm a b) v = 0 := fun v hv => by
      have := ha _ hm _ (V.mul_mem hb ha') v hv
      rw [e, ha a ha' b hb v hv, ha b hb a ha' v hv] at this
      linear_combination -this
    have := hB _ hm _ (V.mul_mem hb ha')
    rw [e, h1 _ (V.mul_mem hb ha'), hB a ha' b hb, hB b hb a ha'] at this
    exact ⟨hm, h1, by linear_combination -this⟩
  have hl : ∀ L : List F, (∀ c ∈ L, c ∈ V ∧ ∀ v ∈ V, B c v = 0) →
      L.prod ∈ V ∧ f L.prod - f 1 = (L.map fun c => f c - f 1).sum := by
    intro L
    induction L with
    | nil => simp
    | cons c L ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
      obtain ⟨c1, c2⟩ := h c (by simp)
      refine ⟨V.mul_mem c1 i1, ?_⟩
      rw [List.prod_cons, hB c c1 _ i1, c2 _ i1, List.map_cons, List.sum_cons, ← i2]
      ring
  have := (hl (List.ofFn fun i : Fin g => cm (α i : F) (β i)) fun c h => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    exact ⟨(hc _ (α i).2 _ (β i).2).1, (hc _ (α i).2 _ (β i).2).2.1⟩).2
  rw [pf, List.take_of_length_le (by simp)] at h0
  rw [h0, sub_self, List.map_ofFn, List.sum_ofFn] at this
  rw [this]
  exact Finset.sum_congr rfl fun i _ => (hc _ (α i).2 _ (β i).2).2.2.symm

end
end AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
