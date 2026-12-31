import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.GammaMonodromy
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.ArchimedeanEquality
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.IsolatedZeros
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF Module Filter ArtinGalois.EL ArtinGalois.Par
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.FunctionalEquationOperations
open ArtinGaloisProofs.e_e22 (kN S q_pow)
open ArtinGaloisProofs.WeilDeligneDecomposition (Dec z0)
variable {x : LF} {n m : ℕ}

theorem dec_of_sum {ι : Type} [Fintype ι] {d : ι → ℕ} {U : ∀ i, WD x (d i)} {V : WD x n} (h : WD.IsSum U 0 V) :
    ∃ j, Dec V U j ∧ ∀ i, V.N * j i = j i * (U i).N := by
  obtain ⟨hn, j, hj, hr⟩ := h
  refine ⟨j, ⟨hn, hj, fun i w => ?_⟩, fun i => (hr i).1⟩
  simpa [WeilDeligneDictionary.WeilDeligneTempered.nrm_zero] using (hr i).2 w

theorem map_prod_sum {ι : Type} (s : Finset ι) (T : ι → Multiset ℂ) (f : ℂ → ℂ) :
    ((∑ i ∈ s, T i).map f).prod = ∏ i ∈ s, ((T i).map f).prod := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add, Multiset.prod_add, ih]

theorem complex_multiset_map_sum {ι : Type} (s : Finset ι) (T : ι → Multiset ℂ) (f : ℂ → ℂ) :
    (∑ i ∈ s, T i).map f = ∑ i ∈ s, (T i).map f := map_sum (Multiset.mapAddMonoidHom f) T s

def E0 (ε : EpsilonFactorFunction) (V : WD x n) (ψ : AddChar x.K Circle) (s : ℂ) : ℂ := ε x ψ (V.tr * nrm s)

theorem epsilon_factor_ne_zero {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hE : IsEps a ε) (D : Ms x) (V : WD x n) (s : ℂ) : E0 ε V D.ψ s ≠ 0 := by
  have := hE.ne x D n (ArtinGaloisProofs.e_e22.tw V (ArtinGaloisProofs.e_e22.nrmHom x s) (ArtinGaloisProofs.e_e22.open_nrm x s))
  unfold E0
  convert this using 2
  funext w
  show _ = ((ArtinGaloisProofs.e_e22.nrmHom x s w : ℂ) • V.ρ w).trace
  rw [Matrix.trace_smul, smul_eq_mul, mul_comm]
  rfl

theorem P_sum {ι : Type} [Fintype ι] (T : ι → Multiset ℂ) (d : ℂ) : P (∑ i, T i) d = ∏ i, P (T i) d :=
  map_prod_sum _ T _

theorem prod_eq_of_trace_eq {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hE : IsEps a ε) (D : Ms x) {Φ : x.W} (hΦ : deg Φ = -1) {k l : ℕ}
    {d : Fin k → ℕ} {d' : Fin l → ℕ} (V : WD x n) (U : ∀ i, WD x (d i)) (W : ∀ i, WD x (d' i))
    (e : V.tr + ∑ i, (W i).tr = ∑ i, (U i).tr) (s : ℂ) :
    (E0 ε V D.ψ s * ∏ i, E0 ε (W i) D.ψ s = ∏ i, E0 ε (U i) D.ψ s) ∧
    (T1 V Φ s * ∏ i, T1 (W i) Φ s = ∏ i, T1 (U i) Φ s) ∧
    (T2 V Φ s * ∏ i, T2 (W i) Φ s = ∏ i, T2 (U i) Φ s) := by
  let d'' : Fin (l + 1) → ℕ := Fin.cons n d'
  let Z : ∀ i, WD x (d'' i) := Fin.cons (α := fun i => WD x (d'' i)) V W
  have z0 : Z 0 = V := rfl
  have zs : ∀ i : Fin l, Z i.succ = W i := fun i => rfl
  have e' : ∑ i, (Z i).tr = ∑ i, (U i).tr := by rw [Fin.sum_univ_succ, ← e]; rfl
  have hM := M_sum Z U e' hΦ
  rw [Fin.sum_univ_succ] at hM
  have hM' : M V Φ + ∑ i, M (W i) Φ = ∑ i, M (U i) Φ := hM
  refine ⟨?_, ?_, ?_⟩
  · have h1 := eps_sum hE D s Z
    rw [e', eps_sum hE D s U, Fin.prod_univ_succ] at h1
    exact h1.symm
  · simp only [T1]
    rw [← map_prod_sum, ← map_prod_sum, ← Multiset.prod_add, ← Multiset.map_add, hM']
  · simp only [T2, P]
    rw [← map_prod_sum, ← map_prod_sum, ← complex_multiset_map_sum, ← complex_multiset_map_sum, ← Multiset.prod_add, ← Multiset.map_add,
      ← Multiset.map_add, hM']

theorem S_N0 {V : WD x n} (hN : V.N = 0) {Φ : x.W} (hΦ : deg Φ = -1) : S V Φ = M V Φ := by
  refine multiset_eq_of_count_cpow_eq x (zero_notMem₂ V Φ) (zero_notMem₂ (z0 V) Φ) fun z => ?_
  rw [M, ArtinGaloisProofs.e_e22.count_eq V hΦ, ArtinGaloisProofs.e_e22.count_eq (z0 V) hΦ]
  unfold kN
  rw [hN]
  rfl

theorem inverse_lFactor_of_monodromy_zero {V : WD x n} (hN : V.N = 0) {Φ : x.W} (hΦ : deg Φ = -1) (s : ℂ) : V.WeilDeligneLFactorInv Φ s = T1 V Φ s := by
  rw [ArtinGaloisProofs.e_e22.invLFactor_eq_prod, S_N0 hN hΦ, T1]

theorem inverse_lFactor_dual_of_monodromy_zero {V U : WD x n} (h : V.IsDual U) (hN : V.N = 0) {Φ : x.W} (hΦ : deg Φ = -1) (t : ℂ) :
    U.WeilDeligneLFactorInv Φ t = T2 V Φ (1 - t) := by
  have hq : (x.q : ℂ) ≠ 0 := LocalFieldBasicFacts.q_ne x
  have e := S_dual h hΦ
  rw [S_N0 hN hΦ] at e
  rw [ArtinGaloisProofs.e_e22.invLFactor_eq_prod, T2, ← add_right_cancel e, P, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun l _ => ?_)
  show 1 - _ = 1 - _
  rw [div_div_eq_mul_div, show -t = (1 - t) + -1 by ring, Complex.cpow_add _ _ hq, Complex.cpow_neg_one]
  ring

theorem sum_loc {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hE : IsEps a ε) (D : Ms x) {Φ : x.W} (hΦ : deg Φ = -1) {k : ℕ}
    {d : Fin k → ℕ} {U U' : ∀ i, WD x (d i)} {V V' : WD x n} (h : WD.IsSum U 0 V) (hV : V.IsDual V')
    (hU : ∀ i, (U i).IsDual (U' i)) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = ∏ i, (U i).WeilDeligneLFactorInv Φ s ∧ V'.WeilDeligneLFactorInv Φ s = ∏ i, (U' i).WeilDeligneLFactorInv Φ s ∧
      V.eps ε Φ D.ψ s = ∏ i, (U i).eps ε Φ D.ψ s := by
  obtain ⟨j, hd, hN⟩ := dec_of_sum h
  have hS := S_dec hd hN hΦ
  have hM := M_dec hd hΦ
  have e := S_dual hV hΦ
  have e2 : ∑ i, ((S (U' i) Φ).map (fun l => (x.q : ℂ) / l) + M (U i) Φ) =
      ∑ i, ((M (U i) Φ).map (fun l => (x.q : ℂ) * l) + S (U i) Φ) :=
    Finset.sum_congr rfl fun i _ => S_dual (hU i) hΦ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← complex_multiset_map_sum, ← complex_multiset_map_sum, ← hS, ← hM, ← e] at e2
  have hi : Function.Injective fun l : ℂ => (x.q : ℂ) / l := fun u v e => by
    simp only at e
    rw [← div_div_cancel₀ (b := u) (LocalFieldBasicFacts.q_ne x), e, div_div_cancel₀ (LocalFieldBasicFacts.q_ne x)]
  have hS' : ∑ i, S (U' i) Φ = S V' Φ := Multiset.map_injective hi (add_right_cancel e2)
  refine ⟨?_, ?_, ?_⟩
  · simp only [ArtinGaloisProofs.e_e22.invLFactor_eq_prod]; rw [hS, map_prod_sum]
  · simp only [ArtinGaloisProofs.e_e22.invLFactor_eq_prod]; rw [← hS', map_prod_sum]
  · simp only [eps_eq]
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, ← map_prod_sum, ← map_prod_sum, ← hS, ← hM, ← eps_sum hE D s U,
      ArtinGaloisProofs.WeilDeligneDecomposition.tr_dec hd]

def G (ε : EpsilonFactorFunction) (V : WD x n) (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) : ℂ := V.eps ε Φ ψ s * V.WeilDeligneLFactorInv Φ s

theorem G_ne {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hE : IsEps a ε) (D : Ms x) (V : WD x n) (Φ : x.W) (s : ℂ) (h : V.WeilDeligneLFactorInv Φ s ≠ 0) :
    G ε V Φ D.ψ s ≠ 0 := by
  refine mul_ne_zero ?_ h
  rw [eps_eq]
  exact mul_ne_zero (epsilon_factor_ne_zero hE D V s) (div_ne_zero (prod_ne (zero_notMem₂ (z0 V) Φ) (q_pow x _)) (prod_ne (zero_notMem₂ V Φ) (q_pow x _)))

theorem gamma_equation_virtual_sum {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hE : IsEps a ε) (D : Ms x) {Φ : x.W} (hΦ : deg Φ = -1) {k l : ℕ}
    {d : Fin k → ℕ} {d' : Fin l → ℕ} {V V' : WD x n} {U U' : ∀ i, WD x (d i)} {W W' : ∀ i, WD x (d' i)}
    (hV : V.IsDual V') (hU : ∀ i, (U i).IsDual (U' i)) (hW : ∀ i, (W i).IsDual (W' i))
    (e : V.tr + ∑ i, (W i).tr = ∑ i, (U i).tr) (s : ℂ) (hT : T2 V Φ s * ∏ i, T2 (W i) Φ s ≠ 0) :
    G ε V Φ D.ψ s * (∏ i, G ε (W i) Φ D.ψ s) * ∏ i, (U' i).WeilDeligneLFactorInv Φ (1 - s) =
      (∏ i, G ε (U i) Φ D.ψ s) * (V'.WeilDeligneLFactorInv Φ (1 - s) * ∏ i, (W' i).WeilDeligneLFactorInv Φ (1 - s)) := by
  obtain ⟨e0, e1, e2⟩ := prod_eq_of_trace_eq hE D hΦ V U W e s
  have gV : G ε V Φ D.ψ s * T2 V Φ s = E0 ε V D.ψ s * T1 V Φ s * V'.WeilDeligneLFactorInv Φ (1 - s) := gam ε hV hΦ D.ψ s
  have gW : (∏ i, G ε (W i) Φ D.ψ s) * ∏ i, T2 (W i) Φ s =
      (∏ i, E0 ε (W i) D.ψ s) * (∏ i, T1 (W i) Φ s) * ∏ i, (W' i).WeilDeligneLFactorInv Φ (1 - s) := by
    simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => gam ε (hW i) hΦ D.ψ s
  have gU : (∏ i, G ε (U i) Φ D.ψ s) * ∏ i, T2 (U i) Φ s =
      (∏ i, E0 ε (U i) D.ψ s) * (∏ i, T1 (U i) Φ s) * ∏ i, (U' i).WeilDeligneLFactorInv Φ (1 - s) := by
    simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => gam ε (hU i) hΦ D.ψ s
  rw [← e0, ← e1, ← e2] at gU
  refine mul_right_cancel₀ hT ?_
  generalize ∏ i, G ε (W i) Φ D.ψ s = a1 at *
  generalize ∏ i, G ε (U i) Φ D.ψ s = a2 at *
  generalize G ε V Φ D.ψ s = a3 at *
  generalize ∏ i, (W' i).WeilDeligneLFactorInv Φ (1 - s) = b1 at *
  generalize ∏ i, (U' i).WeilDeligneLFactorInv Φ (1 - s) = b2 at *
  generalize V'.WeilDeligneLFactorInv Φ (1 - s) = b3 at *
  generalize ∏ i, T2 (W i) Φ s = c1 at *
  generalize ∏ i, T1 (W i) Φ s = c2 at *
  generalize ∏ i, E0 ε (W i) D.ψ s = c3 at *
  linear_combination (a1 * b2 * c1) * gV + (E0 ε V D.ψ s * T1 V Φ s * b3 * b2) * gW - (b3 * b1) * gU

def NonvanishingCodiscrete (f : ℂ → ℂ) : Prop := ∀ᶠ s in codiscrete ℂ, f s ≠ 0

theorem nz_half {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (u : ℂ) (h : ∀ᶠ s in 𝓝 u, f s ≠ 0) : NonvanishingCodiscrete f := by
  refine MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero hf
    ((hf.exists_meromorphicOrderAt_ne_top_iff_forall_mem isConnected_univ).1 ⟨u, trivial, fun e => ?_⟩)
  obtain ⟨s, h1, h2⟩ := ((meromorphicOrderAt_eq_top_iff.1 e).and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact h2 h1

theorem nz_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (u : ℂ) (h : f u ≠ 0) : NonvanishingCodiscrete f :=
  nz_half (fun s _ => (hf.analyticAt s).meromorphicAt) u (hf.continuous.continuousAt.eventually_ne h)

theorem nz_all {ι : Type} (t : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i ∈ t, NonvanishingCodiscrete (f i)) : NonvanishingCodiscrete fun s => ∏ i ∈ t, f i s := by
  filter_upwards [(Finset.eventually_all t).2 h] with s hs
  exact Finset.prod_ne_zero_iff.2 hs

theorem differentiable_multiset_prod_one_sub {T : Multiset ℂ} {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ fun s => (T.map fun l => 1 - g s * l).prod :=
  ArtinGaloisProofs.e_e22.diff_prod (fun l s => 1 - g s * l) (fun l => (hg.mul_const l).const_sub 1) T

theorem nonvanishingCodiscrete_euler_factor (x : LF) (T : Multiset ℂ) {a b : ℂ} (ha : a = 1 ∨ a = -1) :
    NonvanishingCodiscrete fun s => (T.map fun l => 1 - (x.q : ℂ) ^ (a * s + b) * l).prod := by
  induction T using Multiset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun s => by simp
  | cons l T ih =>
    have hd : Differentiable ℂ fun s => 1 - (x.q : ℂ) ^ (a * s + b) * l :=
      (((((differentiable_id.const_mul a).add_const b)).const_cpow (.inl (LocalFieldBasicFacts.q_ne x))).mul_const l).const_sub 1
    have h1 : NonvanishingCodiscrete fun s => 1 - (x.q : ℂ) ^ (a * s + b) * l := by
      by_contra hc
      have h0 : ∀ u, 1 - (x.q : ℂ) ^ (a * u + b) * l = 0 := fun u => by
        by_contra hu; exact hc (nz_diff hd u hu)
      have e1 := h0 0
      have e2 := h0 a
      have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
      rw [haa, Complex.cpow_add _ _ (LocalFieldBasicFacts.q_ne x), Complex.cpow_one] at e2
      rw [mul_zero, zero_add] at e1
      have : (x.q : ℂ) = 1 := by linear_combination ((x.q : ℂ) : ℂ) * e1 - e2
      have hq := ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt x
      rw [Nat.cast_eq_one] at this
      omega
    filter_upwards [h1, ih] with s s1 s2
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul_ne_zero s1 s2

theorem nz_inverse_lFactor (V : WD x n) (Φ : x.W) : NonvanishingCodiscrete (fun s => V.WeilDeligneLFactorInv Φ s) ∧ NonvanishingCodiscrete fun s => V.WeilDeligneLFactorInv Φ (1 - s) := by
  constructor
  · filter_upwards [nonvanishingCodiscrete_euler_factor x (S V Φ) (a := -1) (b := 0) (.inr rfl)] with s hs
    simpa [ArtinGaloisProofs.e_e22.invLFactor_eq_prod] using hs
  · filter_upwards [nonvanishingCodiscrete_euler_factor x (S V Φ) (a := 1) (b := -1) (.inl rfl)] with s hs
    rw [ArtinGaloisProofs.e_e22.invLFactor_eq_prod]
    simpa [show -(1 - s) = 1 * s + -1 by ring] using hs

theorem nz_T2 (V : WD x n) (Φ : x.W) : NonvanishingCodiscrete fun s => T2 V Φ s := by
  filter_upwards [nonvanishingCodiscrete_euler_factor x ((M V Φ).map fun l => 1 / ((x.q : ℂ) * l)) (a := 1) (b := 0) (.inl rfl)] with s hs
  simpa [T2, P, Multiset.map_map, div_eq_mul_inv, Function.comp_def] using hs

end ArtinGaloisProofs.FunctionalEquationOperations
end
