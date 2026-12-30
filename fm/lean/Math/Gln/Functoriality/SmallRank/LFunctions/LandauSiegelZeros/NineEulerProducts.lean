import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GlobalStatement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.WeightZero
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.ParameterWeights
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.Analysis
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.SizeInequalities
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace AnalyticConductorInequalities
variable {k : Fld} [NumberField k]
theorem card_res (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Multiset.card (restrictRealParameterToComplex φ) = Multiset.card (ArtinSatoTate.wtP φ) := by
  induction φ using Multiset.induction_on with
  | empty => simp [restrictRealParameterToComplex, ArtinSatoTate.wtP]
  | cons a φ ih =>
    obtain ⟨a | a, x⟩ := a <;> simp_all [restrictRealParameterToComplex, ArtinSatoTate.wtP]
theorem card_inf (π : CF k) (un : π.f.Unitary) (τ : k →+* ℂ) : Multiset.card (π.f.inf τ) = π.rk := by
  simp only [Cusp.inf]
  split_ifs with hr hc
  · rw [pz, Multiset.card_map, card_res]; exact ArtinSatoTate.Wt.card_par (⟨π.1, π.2, un⟩ : UC k) _
  · rw [pz, Multiset.card_map]; exact CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalCoefficients.locInf _ _
  · rw [antiholomorphicExponents, Multiset.card_map]; exact CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalCoefficients.locInf _ _
theorem sat_card (I : AutomorphicTensorProduct.In) (a : CF k) {v : AutomorphicTensorProduct.Pl k} (s : (a.f.loc v).Sph) : Multiset.card (satI {a} v) = a.rk := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -⟩ := I.glob k a.rk a.f v a.2
  obtain ⟨⟨α, ha, -⟩, -⟩ := hs s
  rw [TraceIntegralityDifferent.isobaricSatake_singleton₆, AutomorphicTensorProduct.sat_of_hecke ha]
  simp
theorem isEntirePartialLFunction_congr₂ {S : Finset (AutomorphicTensorProduct.Pl k)} {t t' : AutomorphicTensorProduct.Pl k → Multiset ℂ} {e : ℕ} {f : ℂ → ℂ} (ht : ∀ v ∉ S, t v = t' v)
    (h : IsEntirePartialLFunction₂ S t e f) : IsEntirePartialLFunction₂ S t' e f := by
  refine ⟨h.1, h.2.1, fun s hs => ?_⟩
  obtain ⟨L, hL, e⟩ := h.2.2 s hs
  refine ⟨L, ?_, e⟩
  have : (fun v : {v // v ∉ S} => (dF (t' v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) =
      fun v : {v // v ∉ S} => (dF (t v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹ := funext fun v => by rw [ht v.1 v.2]
  rw [this]
  exact hL
theorem isCompletedEulerProduct_of_isEntirePartialLFunction {S : Finset (AutomorphicTensorProduct.Pl k)} {t : AutomorphicTensorProduct.Pl k → Multiset ℂ} {e : ℕ} {f : ℂ → ℂ} (h : IsEntirePartialLFunction₂ S t e f) :
    IsCompletedEulerProduct (fun v : {v // v ∉ S} => (SymplecticTransfer.qv v.1 : ℝ)) (fun v => t v.1) e f := fun s hs => by
  obtain ⟨L, hL, e⟩ := h.2.2 s hs
  refine ⟨L, ?_, e⟩
  exact hL
theorem eulerPolynomial_ne_zero (t : Multiset ℂ) (h : ∀ a ∈ t, ‖a‖ = 1) (X : ℂ) (hX : ‖X‖ < 1) : dF t X ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨a, ha, e⟩ := Multiset.mem_map.1 h0
  have e1 : a * X = 1 := (sub_eq_zero.1 e).symm
  have : ‖a * X‖ = ‖X‖ := by rw [norm_mul, h a ha, one_mul]
  rw [e1, norm_one] at this
  linarith
theorem differentiable_eulerPolynomial_cpow (t : Multiset ℂ) (q : ℝ) (hq : 0 < q) : Differentiable ℂ fun s : ℂ => dF t ((q : ℂ) ^ (-s)) := by
  have c : Differentiable ℂ fun s : ℂ => (q : ℂ) ^ (-s) :=
    differentiable_neg.const_cpow (Or.inl (by exact_mod_cast hq.ne'))
  induction t using Multiset.induction_on with
  | empty => simp [dF]
  | cons a t ih =>
    simp only [dF, Multiset.map_cons, Multiset.prod_cons]
    exact ((differentiable_const _).sub ((differentiable_const _).mul c)).mul ih
theorem norm_qv_cpow_neg_lt_one {v : AutomorphicTensorProduct.Pl k} {s : ℂ} (hs : 1 < s.re) : ‖(SymplecticTransfer.qv v : ℂ) ^ (-s)‖ < 1 := by
  have q2 : (2 : ℝ) ≤ SymplecticTransfer.qv v := SymplecticTransfer.two_le_residueCard₃ v
  have q0 : 0 < SymplecticTransfer.qv v := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos q0]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by simp; linarith)
theorem lift {S S' : Finset (AutomorphicTensorProduct.Pl k)} {t : AutomorphicTensorProduct.Pl k → Multiset ℂ} {L L' : ℂ → ℂ} (hS : S ⊆ S') (a : IsEntirePartialLFunction₂ S t 0 L)
    (b : IsEntirePartialLFunction₂ S' t 0 L') (hn : ∀ v ∉ S, ∀ z ∈ t v, ‖z‖ = 1) {β : ℂ} (hz : L β = 0) : L' β = 0 := by
  set P : ℂ → ℂ := fun s => ∏ v ∈ S' \ S, dF (t v) ((SymplecticTransfer.qv v : ℂ) ^ (-s)) with hP
  have dP : Differentiable ℂ P := Differentiable.fun_finsetProd fun v _ => differentiable_eulerPolynomial_cpow _ _ (by
    have q2 : (2 : ℝ) ≤ SymplecticTransfer.qv v := SymplecticTransfer.two_le_residueCard₃ v
    linarith)
  have e : L' = fun s => L s * P s := ent_ext b.1 (a.1.mul dP) fun s hs => by
    obtain ⟨L1, h1, e1⟩ := a.2.2 s hs
    obtain ⟨L2, h2, e2⟩ := b.2.2 s hs
    simp only [pow_zero, one_mul] at e1 e2
    rw [e1, e2]
    set x : AutomorphicTensorProduct.Pl k → ℂ := fun v => (dF (t v) ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹ with hx
    have h1' : HasProd (Set.mulIndicator {v | v ∉ S} x) L1 := hasProd_subtype_iff_mulIndicator.1 h1
    have h2' : HasProd (Set.mulIndicator {v | v ∉ S'} x) L2 := hasProd_subtype_iff_mulIndicator.1 h2
    have h3 : HasProd (Set.mulIndicator (↑(S' \ S) : Set (AutomorphicTensorProduct.Pl k)) x) (∏ v ∈ S' \ S, x v) := by
      have : HasProd (Set.mulIndicator (↑(S' \ S) : Set (AutomorphicTensorProduct.Pl k)) x) (∏ b ∈ S' \ S, Set.mulIndicator (↑(S' \ S) : Set (AutomorphicTensorProduct.Pl k)) x b) :=
        hasProd_prod_of_ne_finset_one (fun v hv => Set.mulIndicator_of_notMem (by simpa using hv) _)
      rwa [Finset.prod_congr rfl (fun v hv => Set.mulIndicator_of_mem (by simpa using hv) _)] at this
    have h4 := h2'.mul h3
    have e4 : (fun v => Set.mulIndicator {v | v ∉ S'} x v * Set.mulIndicator (↑(S' \ S) : Set (AutomorphicTensorProduct.Pl k)) x v) =
        Set.mulIndicator {v | v ∉ S} x := funext fun v => by
      by_cases a1 : v ∈ S
      · have a2 : v ∈ S' := hS a1
        simp [Set.mulIndicator, a1, a2]
      · by_cases a2 : v ∈ S' <;> simp [Set.mulIndicator, a1, a2]
    rw [e4] at h4
    rw [h1'.unique h4, mul_assoc]
    simp only [hP, hx]
    rw [← Finset.prod_mul_distrib, Finset.prod_eq_one, mul_one]
    intro v hv
    exact inv_mul_cancel₀ (eulerPolynomial_ne_zero _ (hn v (Finset.mem_sdiff.1 hv).2) _ (norm_qv_cpow_neg_lt_one hs))
  rw [e]
  simp [hz]
def mu (π : CF k) (τ : k →+* ℂ) : ℝ := ((π.f.inf τ).map fun z => ‖z‖).sum
theorem mu_nonneg (π : CF k) (τ : k →+* ℂ) : 0 ≤ mu π τ := Multiset.sum_nonneg fun x hx => by
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx
  exact norm_nonneg _
theorem le_mu (π : CF k) (τ : k →+* ℂ) {z : ℂ} (hz : z ∈ π.f.inf τ) : ‖z‖ ≤ mu π τ :=
  Multiset.single_le_sum (fun x hx => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx
    exact norm_nonneg _) _ (Multiset.mem_map_of_mem _ hz)
theorem inf_facts (π : CF k) (un : π.f.Unitary) (τ : k →+* ℂ) :
    3 + 2 * mu π τ ≤ ((π.f.inf τ).map fun z => 3 + ‖z‖).prod ^ 2 ∧ 3 ≤ ((π.f.inf τ).map fun z => 3 + ‖z‖).prod := by
  have c := card_inf π un τ
  have ne : (π.f.inf τ).map (fun z => ‖z‖) ≠ 0 := fun h => by
    have := congrArg Multiset.card h
    rw [Multiset.card_map, c] at this
    exact (π.2).ne' (by simpa using this)
  have nn : ∀ x ∈ (π.f.inf τ).map (fun z => ‖z‖), 0 ≤ x := fun x hx => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx
    exact norm_nonneg _
  have e : (((π.f.inf τ).map fun z => ‖z‖).map fun x => 3 + x) = (π.f.inf τ).map fun z => 3 + ‖z‖ := by
    rw [Multiset.map_map]; rfl
  have a := mu_le _ nn ne
  have b := three_add_sum_le _ nn ne
  rw [e] at a b
  have := mu_nonneg π τ
  exact ⟨a, by unfold mu at this; linarith⟩
theorem sz_le (S T : Finset (AutomorphicTensorProduct.Pl k)) (l L : AutomorphicTensorProduct.Pl k → ℕ) (E : ℕ) (π : CF k) (un : π.f.Unitary)
    (hT : ∀ v ∈ T, 0 < cψ (ψv v)) (hout : ∀ v ∉ T, cψ (ψv v) = 0)
    (hΔ : ∏ v ∈ T, (SymplecticTransfer.qv v : ℝ) ^ cψ (ψv v) ≤ |(discr k : ℝ)|)
    (hL : ∀ v ∈ S ∪ T, L v + cψ (ψv v) + 1 ≤ E * ((if v ∈ S then l v else 0) + cψ (ψv v) + 1)) :
    3 ≤ |(discr k : ℝ)| * (∏ v ∈ S, SymplecticTransfer.qv v ^ (l v + 1)) * ∏ τ, ((π.f.inf τ).map fun z => 3 + ‖z‖).prod ∧
    sz (S ∪ T) L (fun τ => 2 * mu π τ) ≤ (|(discr k : ℝ)| * (∏ v ∈ S, SymplecticTransfer.qv v ^ (l v + 1)) * ∏ τ, ((π.f.inf τ).map fun z => 3 + ‖z‖).prod) ^ (2 * E + 2) ∧
    (3 : ℝ) ^ Module.finrank ℚ k ≤ sz (S ∪ T) L (fun τ => 2 * mu π τ) := by
  have q2 : ∀ v : AutomorphicTensorProduct.Pl k, (2 : ℝ) ≤ SymplecticTransfer.qv v := fun v => SymplecticTransfer.two_le_residueCard₃ v
  have q1 : ∀ v : AutomorphicTensorProduct.Pl k, 1 ≤ SymplecticTransfer.qv v := fun v => by linarith [q2 v]
  have hd : (Finset.univ : Finset (k →+* ℂ)).card = Module.finrank ℚ k := by
    rw [Finset.card_univ]; exact NumberField.Embeddings.card k ℂ
  have d1 : 0 < Module.finrank ℚ k := Module.finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr k : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero k)
    exact_mod_cast this
  have Q1 : (1 : ℝ) ≤ ∏ v ∈ S, (SymplecticTransfer.qv v : ℝ) ^ (l v + 1) := one_le_prod_real₂ fun v _ => one_le_pow₀ (by linarith [q2 v])
  have I3 : (3 : ℝ) ^ Module.finrank ℚ k ≤ ∏ τ, ((π.f.inf τ).map fun z => 3 + ‖z‖).prod := by
    rw [← hd, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun τ _ => (inf_facts π un τ).2
  have p3 : (3 : ℝ) ≤ (3 : ℝ) ^ Module.finrank ℚ k := by
    calc (3 : ℝ) = 3 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) d1
  have I1 : (1 : ℝ) ≤ ∏ τ, ((π.f.inf τ).map fun z => 3 + ‖z‖).prod := by linarith
  have A1 : ∏ v ∈ S ∪ T, (SymplecticTransfer.qv v : ℝ) ^ (L v + cψ (ψv v) + 1) ≤ ((∏ v ∈ S, (SymplecticTransfer.qv v : ℝ) ^ (l v + 1)) * |(discr k : ℝ)| ^ 2) ^ E :=
    prod_pow_union_le S T SymplecticTransfer.qv q1 l (fun v => cψ (ψv v)) (fun v => L v + cψ (ψv v) + 1) E _ hT hout hΔ hL
  have A1' : (1 : ℝ) ≤ ∏ v ∈ S ∪ T, (SymplecticTransfer.qv v : ℝ) ^ (L v + cψ (ψv v) + 1) := one_le_prod_real₂ fun v _ => one_le_pow₀ (by linarith [q2 v])
  have A2 : ∏ τ, (3 + 2 * mu π τ) ≤ (∏ τ, ((π.f.inf τ).map fun z => 3 + ‖z‖).prod) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun τ _ => by have := mu_nonneg π τ; positivity) fun τ _ => (inf_facts π un τ).1
  have A2' : (3 : ℝ) ^ Module.finrank ℚ k ≤ ∏ τ, (3 + 2 * mu π τ) := by
    rw [← hd, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun τ _ => by have := mu_nonneg π τ; linarith
  have A20 : (0 : ℝ) ≤ ∏ τ, (3 + 2 * mu π τ) := by
    exact Finset.prod_nonneg fun τ _ => by have := mu_nonneg π τ; positivity
  simp only [sz]
  refine ⟨?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ |(discr k : ℝ)| * ∏ v ∈ S, (SymplecticTransfer.qv v : ℝ) ^ (l v + 1) := one_le_mul_of_one_le_of_one_le D1 Q1
    nlinarith
  · refine (mul_le_mul A1 A2 A20 (by positivity)).trans ?_
    exact mul_sq_pow_mul_sq_le_pow _ _ _ D1 Q1 I1 E
  · calc _ ≤ ∏ τ, (3 + 2 * mu π τ) := A2'
      _ ≤ _ := le_mul_of_one_le_left A20 A1'
end AnalyticConductorInequalities
end CyclicBaseChange.L
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace AnalyticConductorInequalities
variable {k : Fld} [NumberField k]
theorem forall3 {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption
theorem level_linear_bound_le (C1 C2 l c : ℕ) : C1 * (l + c + 1) + C2 * (C1 * (l + c + 1) + c + 1) + c + 1 ≤
    (C1 + C2 * (C1 + 1) + 1) * (l + c + 1) := by
  have h : C2 * (C1 * (l + c + 1) + c + 1) ≤ C2 * ((C1 + 1) * (l + c + 1)) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have e : (C1 + C2 * (C1 + 1) + 1) * (l + c + 1) = C1 * (l + c + 1) + C2 * ((C1 + 1) * (l + c + 1)) + (l + c + 1) := by ring
  rw [e]
  omega
abbrev Phi (o π π' : CF k) : Fin 3 → CF k := ![o, π, π']
abbrev qS (W : Finset (AutomorphicTensorProduct.Pl k)) : {v // v ∉ W} → ℝ := fun v => SymplecticTransfer.qv v.1
abbrev uS (W : Finset (AutomorphicTensorProduct.Pl k)) (Φ : Fin 3 → CF k) : Fin 3 → {v // v ∉ W} → Multiset ℂ := fun i v => satI {Φ i} v.1
structure Tri (W : Finset (AutomorphicTensorProduct.Pl k)) (lv : AutomorphicTensorProduct.Pl k → ℕ) (μ : (k →+* ℂ) → ℝ) (n N : ℕ) (o π π' : CF k) : Prop where
  c0 : HasControlledRamification W lv μ o
  c1 : HasControlledRamification W lv μ π
  c2 : HasControlledRamification W lv μ π'
  d : ∀ a, HasControlledRamification W lv μ a → HasControlledRamification W lv μ (du a)
  sat_o : ∀ v, satI {o} v = {1}
  r0 : o.rk = 1
  r1 : π.rk = n
  r2 : π'.rk ≤ n ^ 2
  hn : 2 ≤ n
  hN : N = 1 + n + n ^ 2
  t1 : TpO W π
  t2 : TpO W π'
  n1 : o ≠ π
  n2 : o ≠ π'
  n3 : π ≠ π'
  nd : ∀ a ∈ [o, π, π'], ∀ b ∈ [o, π, π'], a ≠ b → ∀ t, ¬ RankinSelbergTheory.Du a.f b.f.dual t
  hcase : π' = du π ∨ du π = π ∧ ∃ E E' : ℂ → ℂ, ∃ Y Y' : AutomorphicTensorProduct.Pl k → Multiset ℂ, IsEntirePartialLFunction₂ W Y 0 E ∧ IsEntirePartialLFunction₂ W Y' 0 E' ∧
      ∀ v ∉ W, pt2 π (du π') v = satI {π} v + Y v ∧ pt2 π' (du π) v = satI {π} v + Y' v
theorem Tri.inj {W : Finset (AutomorphicTensorProduct.Pl k)} {lv μ n N} {o π π' : CF k} (h : Tri W lv μ n N o π π') : Function.Injective (Phi o π π') := by
  have inj' : ∀ i j, Phi o π π' i = Phi o π π' j → i = j := forall3 (P := fun i => ∀ j, Phi o π π' i = Phi o π π' j → i = j)
    (forall3 (P := fun j => Phi o π π' 0 = Phi o π π' j → 0 = j) (fun _ => rfl) (fun e => absurd e h.n1) (fun e => absurd e h.n2))
    (forall3 (P := fun j => Phi o π π' 1 = Phi o π π' j → 1 = j) (fun e => absurd e h.n1.symm) (fun _ => rfl) (fun e => absurd e h.n3))
    (forall3 (P := fun j => Phi o π π' 2 = Phi o π π' j → 2 = j) (fun e => absurd e h.n2.symm) (fun e => absurd e h.n3.symm) (fun _ => rfl))
  exact fun i j => inj' i j
theorem Tri.cΦ {W : Finset (AutomorphicTensorProduct.Pl k)} {lv μ n N} {o π π' : CF k} (h : Tri W lv μ n N o π π') (i) : HasControlledRamification W lv μ (Phi o π π' i) :=
  forall3 (P := fun i => HasControlledRamification W lv μ (Phi o π π' i)) h.c0 h.c1 h.c2 i
theorem Tri.rkΦ {W : Finset (AutomorphicTensorProduct.Pl k)} {lv μ n N} {o π π' : CF k} (h : Tri W lv μ n N o π π') (i) : (Phi o π π' i).rk ≤ n ^ 2 :=
  forall3 (P := fun i => (Phi o π π' i).rk ≤ n ^ 2)
    (by show o.rk ≤ n ^ 2; rw [h.r0]; nlinarith [h.hn]) (by show π.rk ≤ n ^ 2; rw [h.r1]; nlinarith [h.hn]) h.r2 i
theorem Tri.ndΦ {W : Finset (AutomorphicTensorProduct.Pl k)} {lv μ n N} {o π π' : CF k} (h : Tri W lv μ n N o π π') (i j) (hij : i ≠ j) :
    ∀ t, ¬ RankinSelbergTheory.Du (Phi o π π' i).f (Phi o π π' j).f.dual t := by
  have mem : ∀ i, Phi o π π' i ∈ [o, π, π'] := forall3 (P := fun i => Phi o π π' i ∈ [o, π, π'])
    (by show o ∈ _; simp) (by show π ∈ _; simp) (by show π' ∈ _; simp)
  exact h.nd _ (mem i) _ (mem j) fun e => hij (h.inj e)
theorem Tri.hu (I : AutomorphicTensorProduct.In) {W : Finset (AutomorphicTensorProduct.Pl k)} {lv μ n N} {o π π' : CF k} (h : Tri W lv μ n N o π π') (v : {v // v ∉ W}) :
    (∑ j, uS W (Phi o π π') j v).card ≤ N ∧ ∀ a ∈ ∑ j, uS W (Phi o π π') j v, ‖a‖ = 1 := by
  rw [Fin.sum_univ_three]
  have u0 : uS W (Phi o π π') 0 v = {1} := h.sat_o v.1
  refine ⟨?_, fun a ha => ?_⟩
  · have x0 : (uS W (Phi o π π') 0 v).card = 1 := by rw [u0]; rfl
    have x1 : (uS W (Phi o π π') 1 v).card = π.rk := sat_card I π (h.c1.2.1 v.1 v.2)
    have x2 : (uS W (Phi o π π') 2 v).card = π'.rk := sat_card I π' (h.c2.2.1 v.1 v.2)
    rw [Multiset.card_add, Multiset.card_add, x0, x1, x2, h.r1, h.hN]
    have := h.r2
    omega
  · rcases Multiset.mem_add.1 ha with e | e
    · rcases Multiset.mem_add.1 e with e | e
      · rw [u0, Multiset.mem_singleton] at e
        simp [e]
      · exact h.t1 v.1 v.2 a e
    · exact h.t2 v.1 v.2 a e
theorem sum_norm_rpow_neg_two_le_finrank (zb : InverseSquareNormSumBound) (W : Finset (AutomorphicTensorProduct.Pl k)) (Tt : Finset {v // v ∉ W}) :
    ∑ v ∈ Tt, qS W v ^ (-2 : ℝ) ≤ (Module.finrank ℚ k : ℝ) := by
  have := zb k (Tt.map (Function.Embedding.subtype _))
  rw [Finset.sum_map] at this
  exact this
theorem nine (I : AutomorphicTensorProduct.In) (zb : InverseSquareNormSumBound) (rs : RankinSelbergFunctionsExist) {W : Finset (AutomorphicTensorProduct.Pl k)} {lv : AutomorphicTensorProduct.Pl k → ℕ} {μ : (k →+* ℂ) → ℝ} {n N R A : ℕ} {o π π' : CF k}
    {c z K : ℝ} (hc : ThreeByThreeEulerProductBound R c) (h : Tri W lv μ n N o π π') (z1 : 1 ≤ z ^ A)
    (left : ∀ (a b : CF k) (e : ℕ) (f : ℂ → ℂ), a.rk ≤ n ^ 2 → b.rk ≤ n ^ 2 → HasControlledRamification W lv μ a → HasControlledRamification W lv μ b → e ≤ 1 → IsEntirePartialLFunction₂ W (pt2 a b) e f →
      ∀ s : ℂ, s.re = 1 / 2 - R → ‖f s‖ ≤ z ^ A * (1 + |s.im|) ^ (A * Module.finrank ℚ k) * ‖f (s + 2 * R)‖)
    (K3 : 3 ≤ K) (K3D : (3 : ℝ) ^ (9 * (A * Module.finrank ℚ k) + 3) ≤ K)
    (KK : (z ^ A) ^ 9 * ((R : ℝ) + 1) ^ 3 * Real.exp (2 * N ^ 2 * Module.finrank ℚ k) ≤ K)
    (ou : o.f.Unitary) (o_sph : ∀ v, (o.f.loc v).Sph)
    {S : Finset (AutomorphicTensorProduct.Pl k)} (sub : S ⊆ W) (tp : TpO S π) {L₀ : ℂ → ℂ} (hL₀ : IsEntirePartialLFunction₂ S (satI {π}) 0 L₀) (β : ℝ) (hzero : L₀ β = 0) :
    β ≤ 1 - c / Real.log K := by
  have H : ∀ p : Fin 3 × Fin 3, (∀ v ∉ W, pt2 (Phi o π π' p.1) (du (Phi o π π' p.2)) v =
        tn (satI {Phi o π π' p.1} v) ((satI {Phi o π π' p.2} v).map (·⁻¹))) ∧
      ∃ f, IsEntirePartialLFunction₂ W (pt2 (Phi o π π' p.1) (du (Phi o π π' p.2))) (if Phi o π π' p.1 = Phi o π π' p.2 then 1 else 0) f ∧
        ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0 := fun p =>
    rs k W (Phi o π π' p.1) (Phi o π π' p.2) (h.cΦ _).1 (h.cΦ _).1 (fun v hv => ⟨(h.cΦ _).2.1 v hv, (h.cΦ _).2.1 v hv⟩) (by
      by_cases e : p.1 = p.2
      · exact Or.inl (congrArg (Phi o π π') e)
      · exact Or.inr (h.ndΦ _ _ e))
  obtain ⟨e, he0⟩ : ∃ e : Fin 3 × Fin 3 → ℕ, ∀ p, e p = if Phi o π π' p.1 = Phi o π π' p.2 then 1 else 0 := ⟨_, fun _ => rfl⟩
  have H2 : ∀ p, ∃ f, IsEntirePartialLFunction₂ W (pt2 (Phi o π π' p.1) (du (Phi o π π' p.2))) (e p) f ∧ ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0 := fun p => by
    rw [he0]; exact (H p).2
  choose f hf fnz using H2
  have he : ∀ p : Fin 3 × Fin 3, p.1 ≠ p.2 → e p = 0 := fun p e' => by
    rw [he0]; exact if_neg fun h' => e' (h.inj h')
  have he' : ∀ i : Fin 3, e (i, i) = 1 := fun i => by rw [he0]; exact if_pos rfl
  have esum : ∑ p, e p = 3 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, he', he (0, 1) (by decide), he (0, 2) (by decide), he (1, 0) (by decide),
      he (1, 2) (by decide), he (2, 0) (by decide), he (2, 1) (by decide), Nat.add_zero, Nat.zero_add]
  have hE : ∀ p, IsCompletedEulerProduct (qS W) (fun v => tn (uS W (Phi o π π') p.1 v) ((uS W (Phi o π π') p.2 v).map (·⁻¹))) (e p) (f p) := fun p => by
    have a : IsEntirePartialLFunction₂ W (fun v => tn (satI {Phi o π π' p.1} v) ((satI {Phi o π π' p.2} v).map (·⁻¹))) (e p) (f p) :=
      isEntirePartialLFunction_congr₂ (H p).1 (hf p)
    have b := isCompletedEulerProduct_of_isEntirePartialLFunction a
    exact b
  have u0 : ∀ v, uS W (Phi o π π') 0 v = {1} := fun v => h.sat_o v.1
  have q2 : ∀ v, 2 ≤ qS W v := fun v => SymplecticTransfer.two_le_residueCard₃ v.1
  have lf : ∀ p (s : ℂ), s.re = 1 / 2 - R → ‖f p s‖ ≤ z ^ A * (1 + |s.im|) ^ (A * Module.finrank ℚ k) * ‖f p (s + 2 * R)‖ := fun p s hs => by
    have e1 : e p ≤ 1 := by
      rw [he0]; split_ifs <;> omega
    exact left (Phi o π π' p.1) (du (Phi o π π' p.2)) (e p) (f p) (h.rkΦ p.1) (h.rkΦ p.2) (h.cΦ p.1) (h.d _ (h.cΦ p.2)) e1 (hf p) s hs
  have pto : ∀ v ∉ W, pt2 π (du o) v = satI {π} v := fun v hv => by
    have := (H (1, 0)).1 v hv
    refine Eq.trans this ?_
    show tn (satI {π} v) ((satI {o} v).map _) = _
    rw [h.sat_o, tn_singleton_one_map_inv_right]
  have a10 : IsEntirePartialLFunction₂ W (satI {π}) 0 (f (1, 0)) := by
    have h10 : IsEntirePartialLFunction₂ W (pt2 π (du o)) (e (1, 0)) (f (1, 0)) := hf (1, 0)
    rw [he (1, 0) (by decide)] at h10
    exact isEntirePartialLFunction_congr₂ pto h10
  have hz' : f (1, 0) β = 0 := lift sub hL₀ a10 tp hzero
  have Zs := zeros (q := qS W) (u := uS W (Phi o π π')) (e := e) (f := f) (β := β) (fun v => by have := q2 v; linarith)
    (fun v a e' => h.t1 v.1 v.2 a e')
    (fun p => (hf p).1) hE u0 (he (1, 0) (by decide)) (he (0, 1) (by decide)) (he (2, 0) (by decide)) (he (0, 2) (by decide))
    (he (1, 2) (by decide)) (he (2, 1) (by decide)) hz' (by
      rcases h.hcase with e' | ⟨-, E₁, E₂, Y, Y', a, b, hY⟩
      · left
        intro v
        show satI {π'} v.1 = (satI {π} v.1).map _
        rw [e', TraceIntegralityDifferent.isobaricSatake_singleton₆, TraceIntegralityDifferent.isobaricSatake_singleton₆]
        exact (AutomorphicTensorProduct.sat_dual I.glob I.exp π.2 h.c1.1 (h.c1.2.1 v.1 v.2)).2
      · right
        have a' := isCompletedEulerProduct_of_isEntirePartialLFunction a
        have b' := isCompletedEulerProduct_of_isEntirePartialLFunction b
        exact ⟨fun v => Y v.1, fun v => Y' v.1, E₁, E₂, a.1, b.1, a', b',
          fun v => ((H (1, 2)).1 v.1 v.2).symm.trans (hY v.1 v.2).1,
          fun v => ((H (2, 1)).1 v.1 v.2).symm.trans (hY v.1 v.2).2⟩)
  exact hc _ (qS W) (uS W (Phi o π π')) e f N (Module.finrank ℚ k : ℝ) (z ^ A) K β (A * Module.finrank ℚ k)
    q2 (h.hu I) (sum_norm_rpow_neg_two_le_finrank zb W) esum (fun p => (hf p).1) (fun p => (hf p).2.1) hE fnz z1 lf K3 K3D KK Zs
end AnalyticConductorInequalities
end CyclicBaseChange.L
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AnalyticConductorInequalities
theorem nSk (I : AutomorphicTensorProduct.In) (co : Core) (eu : Eul) (zb : InverseSquareNormSumBound) (pb : LeftRightLineBound) (rs : RankinSelbergFunctionsExist) (cb : ConductorControlBasic) (pi : Pick) (di : Disc) : NSk := by
  intro n hn
  obtain ⟨C1, hC1⟩ := cb n
  obtain ⟨C2, hC2⟩ := pi n hn
  obtain ⟨R, A, hR, hPB⟩ := pb (n ^ 2)
  obtain ⟨c, c0, hc⟩ := AnalyticConductorInequalities.exists_threeByThreeEulerProductBound eu co R hR
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + n + n ^ 2 := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = C1 + C2 * (C1 + 1) + 1 := ⟨_, rfl⟩
  refine ⟨c / (((9 * A + 3 * R + 2 * N ^ 2 + 3 : ℕ) : ℝ) * ((2 * E + 2 : ℕ) : ℝ)), by positivity, ?_⟩
  intro k _ tr S l π rk un sp tp fx h0
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  obtain ⟨T, psiT, ParameterPos, Tdisc⟩ := di k
  have Tout : ∀ v ∉ T, cψ (ψv v) = 0 := fun v hv => by
    have := psiT v hv
    simp [cψ, this]
  have μ0 : ∀ τ, 0 ≤ mu π τ := mu_nonneg π
  have sub : S ⊆ S ∪ T := Finset.subset_union_left
  have sp' : ∀ v ∉ S ∪ T, (π.f.loc v).Sph := fun v hv => sp v fun h => hv (sub h)
  have tp' : TpO (S ∪ T) π := fun v hv => tp v fun h => hv (sub h)
  have psi' : AdditiveCharacterUnramifiedOutside (S ∪ T) := fun v hv => psiT v fun h => hv (Finset.mem_union_right _ h)
  have fx' : ∀ v ∈ S ∪ T, HasCongruenceFixedVector (x := ptV k v) (π.f.loc v) (if v ∈ S then l v else 0) := fun v hv => by
    by_cases h : v ∈ S
    · simpa [h] using fx v h
    · have := (hC1 k S l (mu π) π rk μ0).2.2.2.2 v un (sp v h)
      simpa [h] using this
  have cπ := (hC1 k (S ∪ T) (fun v => if v ∈ S then l v else 0) (mu π) π rk μ0).1 un sp' fx' fun τ z hz => le_mu π τ hz
  obtain ⟨lv, hlv⟩ : ∃ lv : AutomorphicTensorProduct.Pl k → ℕ, lv = fun v => C1 * ((if v ∈ S then l v else 0) + cψ (ψv v) + 1) := ⟨_, rfl⟩
  rw [← hlv] at cπ
  obtain ⟨π', rk', cπ', tp2, n1, n2, n3, nd, hcase⟩ := hC2 k tr (S ∪ T) lv (mu π) π rk μ0 cπ tp' h0
  obtain ⟨o, ho⟩ : ∃ o, o = TotallyRealFunctoriality.ofUnitaryCusp (UC.one k) := ⟨_, rfl⟩
  rw [← ho] at n1 n2 nd
  obtain ⟨Lv, hLv0⟩ : ∃ Lv : AutomorphicTensorProduct.Pl k → ℕ, Lv = fun v => lv v + C2 * (lv v + cψ (ψv v) + 1) := ⟨_, rfl⟩
  obtain ⟨μ2, hμd⟩ : ∃ μ2 : (k →+* ℂ) → ℝ, μ2 = fun τ => 2 * mu π τ := ⟨_, rfl⟩
  have μ20 : ∀ τ, 0 ≤ μ2 τ := fun τ => by have := μ0 τ; simp only [hμd]; linarith
  have hμ2 : ∀ τ, mu π τ ≤ μ2 τ := fun τ => by have := μ0 τ; simp only [hμd]; linarith
  have co' : HasControlledRamification (S ∪ T) Lv μ2 o := ho ▸ (hC1 k (S ∪ T) Lv μ2 π rk μ20).2.2.1
  have c1 : HasControlledRamification (S ∪ T) Lv μ2 π := (hC1 k (S ∪ T) lv (mu π) π rk μ0).2.2.2.1 Lv μ2 (fun v => by simp only [hLv0]; omega) hμ2 cπ
  have c2 : HasControlledRamification (S ∪ T) Lv μ2 π' := by
    obtain ⟨_, h⟩ := cb π'.rk
    rw [← hμd] at cπ'
    exact (h k (S ∪ T) _ μ2 π' rfl μ20).2.2.2.1 Lv μ2 (fun v => by simp only [hLv0]; omega) (fun _ => le_rfl) cπ'
  have ro : o.rk = 1 := by rw [ho]; rfl
  have dd : ∀ a, HasControlledRamification (S ∪ T) Lv μ2 a → HasControlledRamification (S ∪ T) Lv μ2 (du a) := fun a ha => by
    obtain ⟨_, h⟩ := cb a.rk
    exact (h k (S ∪ T) Lv μ2 a rfl μ20).2.1 ha
  have o_sph : ∀ v, (o.f.loc v).Sph := fun v => by rw [ho]; exact (AutomorphicTensorProduct.one_sat I.glob v).1
  have sat_o : ∀ v, satI {o} v = {1} := fun v => by
    rw [TraceIntegralityDifferent.isobaricSatake_singleton₆, ho]; exact (AutomorphicTensorProduct.one_sat I.glob v).2
  have tri : Tri (S ∪ T) Lv μ2 n N o π π' := ⟨co', c1, c2, dd, sat_o, ro, rk, rk', hn, hN, tp', tp2, n1, n2, n3, nd, hcase⟩
  have hLv : ∀ v ∈ S ∪ T, Lv v + cψ (ψv v) + 1 ≤ E * ((if v ∈ S then l v else 0) + cψ (ψv v) + 1) := fun v _ => by
    rw [hEd]
    simp only [hLv0, hlv]
    exact level_linear_bound_le C1 C2 _ _
  obtain ⟨s3, zle, z3d⟩ := sz_le S T l Lv E π un ParameterPos Tout Tdisc hLv
  rw [← hμd] at zle z3d
  obtain ⟨z, hz⟩ : ∃ z, z = sz (S ∪ T) Lv μ2 := ⟨_, rfl⟩
  rw [← hz] at z3d zle
  have d1 : 1 ≤ Module.finrank ℚ k := Module.finrank_pos
  have z3 : 3 ≤ z := by
    refine le_trans ?_ z3d
    calc (3 : ℝ) = 3 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) d1
  obtain ⟨K3, K3D, KK⟩ := Kb z (Module.finrank ℚ k) A R N z3d z3 d1 (by omega)
  have z1 : 1 ≤ z ^ A := one_le_pow₀ (by linarith)
  have left : ∀ (a b : CF k) (e : ℕ) (f : ℂ → ℂ), a.rk ≤ n ^ 2 → b.rk ≤ n ^ 2 → HasControlledRamification (S ∪ T) Lv μ2 a → HasControlledRamification (S ∪ T) Lv μ2 b → e ≤ 1 →
      IsEntirePartialLFunction₂ (S ∪ T) (pt2 a b) e f → ∀ s : ℂ, s.re = 1 / 2 - R →
      ‖f s‖ ≤ z ^ A * (1 + |s.im|) ^ (A * Module.finrank ℚ k) * ‖f (s + 2 * R)‖ := fun a b e f ra rb ca cb' e1 hf s hs => by
    rw [hz]
    exact hPB k (S ∪ T) Lv μ2 a b e f ra rb μ20 ca cb' psi' e1 hf s hs
  have ou : o.f.Unitary := co'.1
  have ndo : ∀ t, ¬ RankinSelbergTheory.Du π.f o.f.dual t := nd π (by simp) o (by simp) n1.symm
  obtain ⟨-, L₀, hL₀, nzL⟩ := rs k S π o un ou (fun v hv => ⟨sp v hv, o_sph v⟩) (Or.inr ndo)
  rw [if_neg n1.symm] at hL₀
  have pto : ∀ v, pt2 π (du o) v = satI {π} v := fun v => by
    rw [TraceIntegralityDifferent.pairParameter_dual_eq_tensor_inv I π o ou v (o_sph v), sat_o, tn_singleton_one_map_inv_right]
  have hL₁ : IsEntirePartialLFunction₂ S (satI {π}) 0 L₀ := isEntirePartialLFunction_congr₂ (fun v _ => pto v) hL₀
  refine ⟨L₀, hL₁, fun β hβ hzero => ?_⟩
  have bd := nine I zb rs hc tri z1 left K3 K3D KK ou o_sph sub tp hL₁ β hzero
  have fin := le_one_sub_div_log_of_pow_bound c0 (by omega : 0 < 9 * A + 3 * R + 2 * N ^ 2 + 3) (by omega : 0 < 2 * E + 2) s3 z3 zle rfl bd
  exact absurd fin (not_le.2 hβ)
end CyclicBaseChange.L
end
end
