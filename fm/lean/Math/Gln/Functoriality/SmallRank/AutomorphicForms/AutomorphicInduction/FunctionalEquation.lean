import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl)
namespace Ai
section evq
variable {k : Fld} [NumberField k]
theorem differentiable_evalq (w : AutomorphicTensorProduct.Pl k) (P : Polynomial ℂ) : Differentiable ℂ (evq w P) := by
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
  intro s
  unfold evq
  exact (P.differentiable _).comp s ((differentiableAt_id.neg).const_cpow (Or.inl hq))
theorem continuous_evalq (w : AutomorphicTensorProduct.Pl k) (P : Polynomial ℂ) : Continuous (evq w P) := (differentiable_evalq w P).continuous
theorem exists_norm_evq_le_on_halfPlane (w : AutomorphicTensorProduct.Pl k) (P : Polynomial ℂ) (a : ℝ) : ∃ M : ℝ, ∀ s : ℂ, a ≤ s.re → ‖evq w P s‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (SymplecticTransfer.qv w ^ (-a))).exists_bound_of_continuousOn
    (P.continuous.continuousOn (s := Metric.closedBall 0 (SymplecticTransfer.qv w ^ (-a))))
  refine ⟨M, fun s hs => hM _ ?_⟩
  have hq : 1 < SymplecticTransfer.qv w := SymplecticTransfer.one_lt_residueCard₇ w
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp only [Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
theorem poly_mul {f g : ℂ → ℂ} (hf : RankinSelbergTheory.Poly f) (hg : ∀ a : ℝ, ∃ M : ℝ, ∀ s : ℂ, a ≤ s.re → ‖g s‖ ≤ M) :
    RankinSelbergTheory.Poly fun s => f s * g s := by
  intro a b
  obtain ⟨C, N, hC⟩ := hf a b
  obtain ⟨M, hM⟩ := hg a
  refine ⟨C * max M 0, N, fun s h1 h2 => ?_⟩
  rw [norm_mul]
  have h3 := hC s h1 h2
  have h4 : ‖g s‖ ≤ max M 0 := (hM s h1).trans (le_max_left _ _)
  have h5 : 0 ≤ C * (1 + |s.im|) ^ N := (norm_nonneg _).trans h3
  calc ‖f s‖ * ‖g s‖ ≤ (C * (1 + |s.im|) ^ N) * max M 0 :=
        mul_le_mul h3 h4 (norm_nonneg _) h5
    _ = C * max M 0 * (1 + |s.im|) ^ N := by ring
theorem exists_norm_prod_evq_le_on_halfPlane {ι : Type*} (T : Finset ι) (pl : ι → AutomorphicTensorProduct.Pl k) (P : ι → Polynomial ℂ) (a : ℝ) :
    ∃ M : ℝ, ∀ s : ℂ, a ≤ s.re → ‖∏ i ∈ T, evq (pl i) (P i) s‖ ≤ M := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, fun s _ => by simp⟩
  | insert i T hi ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨M', hM'⟩ := exists_norm_evq_le_on_halfPlane (pl i) (P i) a
    refine ⟨max M' 0 * max M 0, fun s hs => ?_⟩
    rw [Finset.prod_insert hi, norm_mul]
    exact mul_le_mul ((hM' s hs).trans (le_max_left _ _)) ((hM s hs).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
end evq
section few
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {S : Finset (AutomorphicTensorProduct.Pl k)} {n N : ℕ}
theorem disjoint_ov_of_ne (v v' : AutomorphicTensorProduct.Pl k) (hv : v ≠ v') : Disjoint (ov h v) (ov h v') :=
  Finset.disjoint_left.2 fun w h1 h2 => hv ((mem_placesOver₆.1 h1).symm.trans (mem_placesOver₆.1 h2))
theorem fp_split (g : AutomorphicTensorProduct.Pl k' → ℂ) (B : Finset (AutomorphicTensorProduct.Pl k)) (hSB : S ⊆ B) (hg : ∀ w, und h w ∉ B → g w = 1) :
    ∏ᶠ w, g w = (∏ w ∈ S.biUnion (ov h), g w) * ∏ v ∈ B \ S, ∏ w ∈ ov h v, g w := by
  rw [finprod_eq_prod_of_mulSupport_subset (s := B.biUnion (ov h)) g ?_]
  · rw [Finset.prod_biUnion (fun v _ v' _ hv => disjoint_ov_of_ne h v v' hv), Finset.prod_biUnion (fun v _ v' _ hv => disjoint_ov_of_ne h v v' hv),
      ← Finset.prod_sdiff hSB, mul_comm]
  · intro w hw
    by_contra hB
    exact hw (hg w fun hu => hB (Finset.mem_biUnion.2 ⟨_, hu, mem_placesOver₆.2 rfl⟩))
theorem fpS (g : AutomorphicTensorProduct.Pl k → ℂ) (B : Finset (AutomorphicTensorProduct.Pl k)) (hg : ∀ v, v ∉ B → v ∉ S → g v = 1) :
    ∏ᶠ v : {v // v ∉ S}, g v = ∏ v ∈ B \ S, g v := by
  rw [finprod_subtype_eq_finprod_cond]
  refine finprod_mem_eq_prod_of_subset g ?_ ?_
  · rintro v ⟨hv1, hv2⟩
    simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe]
    refine ⟨?_, hv1⟩
    by_contra hB; exact hv2 (hg v hB hv1)
  · intro v hv
    simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe] at hv
    exact hv.2
theorem weak_functional_equation_of_pair_extension {φ : CD S n} {τ : Cusp k (Fin N)} {x₀ : ℝ} {aa bb f fd : ℂ → ℂ} {PK PdK : AutomorphicTensorProduct.Pl k' → Polynomial ℂ}
    {εK : AutomorphicTensorProduct.Pl k' → ℂ → ℂ} (F : Finset (AutomorphicTensorProduct.Pl k')) {c : AutomorphicTensorProduct.Pl k → ℂ}
    (hf : Differentiable ℂ f) (hfP : RankinSelbergTheory.Poly f) (hfd : Differentiable ℂ fd)
    (hK : ∀ s : ℂ, x₀ ≤ s.re → HasProd (fun w => (evq w (PK w) s)⁻¹) (f s) ∧
      HasProd (fun w => (evq w (PdK w) s)⁻¹) (fd s) ∧ fd s ≠ 0 ∧
      ∀ w ∈ S.biUnion (ov h), evq w (PK w) s ≠ 0 ∧ evq w (PdK w) s ≠ 0)
    (hFE : ∀ᶠ s in codiscrete ℂ, f (1 - s) * bb (1 - s) = aa (1 - s) * (∏ᶠ w, εK w (1 - s)) * fd s)
    (hε : ∀ w ∉ F, ∀ s, εK w s = 1) (hεc : ∀ w, Continuous (εK w) ∧ ∀ s, εK w s ≠ 0)
    (hc : ∀ v, c v ≠ 0) (hc1 : {v | c v ≠ 1}.Finite)
    (hL : ∀ P Pd ε, φ.LE τ P Pd ε → ∀ v ∉ S, ∀ s,
      ((φ.D v).map fun a => evq v (P v a) s).prod = ∏ w ∈ ov h v, evq w (PK w) s ∧
      ((φ.D v).map fun a => evq v (Pd v a) s).prod = ∏ w ∈ ov h v, evq w (PdK w) s ∧
      ((φ.D v).map fun a => ε v a s).prod = c v * ∏ w ∈ ov h v, εK w s) :
    FunctionalEquationOffDiscrete φ x₀ τ aa bb (fun s => (∏ᶠ v : {v // v ∉ S}, c v)⁻¹ *
        ∏ w ∈ S.biUnion (ov h), (εK w (1 - s) * evq w (PK w) (1 - s) / evq w (PdK w) s))
      (fun s => f s * ∏ w ∈ S.biUnion (ov h), evq w (PK w) s) := by
  set SK := S.biUnion (ov h) with hSK
  have hdP : Differentiable ℂ fun s => ∏ w ∈ SK, evq w (PK w) s := by
    have := Differentiable.finsetProd (u := SK) (fun w _ => differentiable_evalq w (PK w))
    simpa [Finset.prod_fn] using this
  refine ⟨hf.mul hdP,
    poly_mul hfP fun a => exists_norm_prod_evq_le_on_halfPlane SK id PK a, fun P Pd ε hl => ?_⟩
  set B : Finset (AutomorphicTensorProduct.Pl k) := F.image (und h) ∪ S ∪ hc1.toFinset with hB
  have hSB : S ⊆ B := fun v hv => by simp [hB, hv]
  have hFB : ∀ w, und h w ∉ B → w ∉ F := fun w hw hF =>
    hw (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hF)))
  have hCB : ∀ v, v ∉ B → c v = 1 := fun v hv => by
    by_contra hc'; exact hv (Finset.mem_union_right _ (hc1.mem_toFinset.2 hc'))
  set Cst := ∏ v ∈ B \ S, c v with hCst
  have hCst0 : Cst ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => hc v
  set R : ℂ → ℂ := fun t => ∏ v ∈ B \ S, ∏ w ∈ ov h v, εK w t with hR
  have hRc : Continuous R := continuous_finset_prod _ fun v _ => continuous_finset_prod _ fun w _ => (hεc w).1
  have hR0 : ∀ t, R t ≠ 0 := fun t => Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 fun w _ => (hεc w).2 t
  have e1 : ∀ t, PartialEpsilonFactor φ ε t = Cst * R t := by
    intro t
    have hg : ∀ v, v ∉ B → v ∉ S → ((φ.D v).map fun a => ε v a t).prod = 1 := fun v hvB hvS => by
      rw [(hL P Pd ε hl v hvS t).2.2, hCB v hvB, one_mul]
      exact Finset.prod_eq_one fun w hw => hε w (hFB w (by rw [mem_placesOver₆.1 hw]; exact hvB)) t
    calc PartialEpsilonFactor φ ε t = ∏ v ∈ B \ S, ((φ.D v).map fun a => ε v a t).prod :=
          fpS (fun v => ((φ.D v).map fun a => ε v a t).prod) B hg
      _ = Cst * R t := by
          rw [hR, hCst, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun v hv => (hL P Pd ε hl v (Finset.mem_sdiff.1 hv).2 t).2.2
  have e2 : ∀ t, ∏ᶠ w, εK w t = (∏ w ∈ SK, εK w t) * R t := fun t =>
    fp_split h (fun w => εK w t) B hSB fun w hw => hε w (hFB w hw) t
  have e3 : ∏ᶠ v : {v // v ∉ S}, c v = Cst := fpS c B fun v hvB _ => hCB v hvB
  refine ⟨fun s => fd s * ∏ w ∈ SK, evq w (PdK w) s, fun s => Cst * R (1 - s), ?_, ?_, fun s hs => ?_, ?_⟩
  · exact (hfd.continuous.mul (continuous_finset_prod _ fun w _ => continuous_evalq w (PdK w))).continuousOn
  · exact (continuous_const.mul (hRc.comp (by fun_prop : Continuous fun s : ℂ => 1 - s))).continuousOn
  · obtain ⟨k1, k2, k3, k4⟩ := hK s hs
    refine ⟨mul_ne_zero k3 (Finset.prod_ne_zero_iff.2 fun w hw => (k4 w hw).2), mul_ne_zero hCst0 (hR0 _),
      (e1 _).symm, ?_, ?_⟩
    · have g1 := hasProd_group (und h) (ov h) (fun w v => mem_placesOver₆) k1
      have g2 := hasProd_compl S (fun v hv => Finset.prod_ne_zero_iff.2 fun w hw =>
        inv_ne_zero (k4 w (Finset.mem_biUnion.2 ⟨v, hv, hw⟩)).1) g1
      convert g2 using 1
      · funext v
        unfold TwistedLocalLFactor
        rw [(hL P Pd ε hl v.1 v.2 s).1, Finset.prod_inv_distrib]
      · show f s * ∏ w ∈ S.biUnion (ov h), evq w (PK w) s = _
        rw [Finset.prod_biUnion (fun v _ v' _ hv => disjoint_ov_of_ne h v v' hv)]
        simp [Finset.prod_inv_distrib]
    · have g1 := hasProd_group (und h) (ov h) (fun w v => mem_placesOver₆) k2
      have g2 := hasProd_compl S (fun v hv => Finset.prod_ne_zero_iff.2 fun w hw =>
        inv_ne_zero (k4 w (Finset.mem_biUnion.2 ⟨v, hv, hw⟩)).2) g1
      convert g2 using 1
      · funext v
        unfold TwistedLocalLFactor
        rw [(hL P Pd ε hl v.1 v.2 s).2.1, Finset.prod_inv_distrib]
      · show fd s * ∏ w ∈ S.biUnion (ov h), evq w (PdK w) s = _
        rw [Finset.prod_biUnion (fun v _ v' _ hv => disjoint_ov_of_ne h v v' hv)]
        simp [Finset.prod_inv_distrib]
  · filter_upwards [hFE] with s hs hre
    obtain ⟨-, -, -, k4⟩ := hK s hre
    have hPd : ∏ w ∈ SK, evq w (PdK w) s ≠ 0 := Finset.prod_ne_zero_iff.2 fun w hw => (k4 w hw).2
    rw [e3, e2] at *
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    have : f (1 - s) * (∏ w ∈ SK, evq w (PK w) (1 - s)) * bb (1 - s) =
        (f (1 - s) * bb (1 - s)) * ∏ w ∈ SK, evq w (PK w) (1 - s) := by ring
    rw [this, hs]
    field_simp
theorem FunctionalEquationOffDiscrete.congr {S : Finset (AutomorphicTensorProduct.Pl k)} {φ : CD S n} {x₀ : ℝ} {τ : Cusp k (Fin N)} {aa bb H H' E : ℂ → ℂ}
    (h : FunctionalEquationOffDiscrete φ x₀ τ aa bb H E) (e : MeromorphicEq H H') : FunctionalEquationOffDiscrete φ x₀ τ aa bb H' E := by
  obtain ⟨h1, h2, h⟩ := h
  refine ⟨h1, h2, fun P Pd ε hl => ?_⟩
  obtain ⟨D, Ep, a, b, c, d⟩ := h P Pd ε hl
  refine ⟨D, Ep, a, b, c, ?_⟩
  have e' : ∀ᶠ s in codiscrete ℂ, H s = H' s := e
  filter_upwards [d, e'] with s hs hH hre
  rw [← hH]; exact hs hre
end few
section alg
theorem cpow_pow_real (q : ℝ) (hq : 0 < q) (m : ℕ) (x : ℂ) : ((q ^ m : ℝ) : ℂ) ^ x = (q : ℂ) ^ ((m : ℂ) * x) := by
  have h1 : Complex.log ((q ^ m : ℝ) : ℂ) = m * Complex.log (q : ℂ) := by
    rw [← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hq.le, Real.log_pow]; push_cast; ring
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos hq m).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), h1]
  ring_nf
theorem cpow_sum' {ι : Type*} (q : ℂ) (hq : q ≠ 0) (t : Finset ι) (a : ι → ℂ) :
    ∏ i ∈ t, q ^ a i = q ^ (∑ i ∈ t, a i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, Complex.cpow_add _ _ hq, ih]
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k')
def kap [IsCMField k] (f : AutomorphicTensorProduct.Pl k' → ℤ) (v : AutomorphicTensorProduct.Pl k) : ℤ :=
  ∑ w ∈ ov h v, (fd h w : ℤ) * f w - ∑ w ∈ ov h (cv v), (fd h w : ℤ) * f w
theorem prod_placesAbove_residueCard_cpow (f : AutomorphicTensorProduct.Pl k' → ℤ) (v : AutomorphicTensorProduct.Pl k) (x : ℂ) :
    ∏ w ∈ ov h v, (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * x)) =
      (SymplecticTransfer.qv v : ℂ) ^ (-(((∑ w ∈ ov h v, (fd h w : ℤ) * f w : ℤ) : ℂ) * x)) := by
  have hq : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ v
  have : ∀ w ∈ ov h v, (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * x)) = (SymplecticTransfer.qv v : ℂ) ^ ((fd h w : ℂ) * (-((f w : ℂ) * x))) := by
    intro w hw
    rw [BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h w, mem_placesOver₆.1 hw, cpow_pow_real _ (SymplecticTransfer.residueCard_pos₃ v)]
  rw [Finset.prod_congr rfl this, cpow_sum' _ hq]
  congr 1
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring
theorem char_S [IsCMField k] (S1 : Finset (AutomorphicTensorProduct.Pl k)) (hS1 : ∀ v ∈ S1, cv v ∉ S1) (hcv : ∀ v : AutomorphicTensorProduct.Pl k, cv (cv v) = v)
    (hq : ∀ v : AutomorphicTensorProduct.Pl k, SymplecticTransfer.qv (cv v) = SymplecticTransfer.qv v) (f : AutomorphicTensorProduct.Pl k' → ℤ) (δ : AutomorphicTensorProduct.Pl k → ℂ) (Δ : AutomorphicTensorProduct.Pl k' → ℂ)
    (hΔ1 : ∀ w, und h w ∈ S1 → Δ w = δ (und h w)) (hΔ2 : ∀ w, cv (und h w) ∈ S1 → Δ w = -δ (cv (und h w))) :
    ∏ w ∈ (S1 ∪ S1.image cv).biUnion (ov h), (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * Δ w)) =
      ∏ v ∈ S1, (SymplecticTransfer.qv v : ℂ) ^ (-((kap h f v : ℂ) * δ v)) := by
  have hinj : Set.InjOn cv (S1 : Set (AutomorphicTensorProduct.Pl k)) := fun a _ b _ e => by rw [← hcv a, e, hcv]
  have hdisj : Disjoint S1 (S1.image cv) := Finset.disjoint_left.2 fun v hv hv' => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv'
    exact hS1 u hu hv
  rw [Finset.prod_biUnion (fun v _ v' _ hv => disjoint_ov_of_ne h v v' hv), Finset.prod_union hdisj,
    Finset.prod_image (fun a ha b hb e => hinj ha hb e), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v hv => ?_
  have e1 : ∏ w ∈ ov h v, (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * Δ w)) = ∏ w ∈ ov h v, (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * δ v)) :=
    Finset.prod_congr rfl fun w hw => by rw [hΔ1 w (by rw [mem_placesOver₆.1 hw]; exact hv), mem_placesOver₆.1 hw]
  have e2 : ∏ w ∈ ov h (cv v), (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * Δ w)) = ∏ w ∈ ov h (cv v), (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * -δ v)) :=
    Finset.prod_congr rfl fun w hw => by rw [hΔ2 w (by rw [mem_placesOver₆.1 hw, hcv]; exact hv), mem_placesOver₆.1 hw, hcv]
  have hq0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ v
  rw [e1, e2, prod_placesAbove_residueCard_cpow, prod_placesAbove_residueCard_cpow (x := -δ v), hq, ← Complex.cpow_add _ _ hq0, kap]
  congr 1; push_cast; ring
end alg
end Ai
end BaseChangeAndInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl)
namespace CyclicBaseChange₃
open Ai
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {n N : ℕ}

def fib (S' : Finset (AutomorphicTensorProduct.Pl k')) (u : AutomorphicTensorProduct.Pl k) : Finset {w // w ∉ S'} := (ov h u).subtype (· ∉ S')

theorem hasProd_fib {S' : Finset (AutomorphicTensorProduct.Pl k')} {Sk : Finset (AutomorphicTensorProduct.Pl k)} (hS : ∀ w, w ∈ S' ↔ und h w ∈ Sk)
    {X : AutomorphicTensorProduct.Pl k' → ℂ} {y : AutomorphicTensorProduct.Pl k → ℂ} {a : ℂ} (hm : Multipliable fun w : {w // w ∉ S'} => X w)
    (hy : ∀ u ∉ Sk, ∏ w ∈ ov h u, X w = y u)
    (ha : HasProd (fun u : {u // u ∉ Sk} => y u) a) : HasProd (fun w : {w // w ∉ S'} => X w) a := by
  let p : {w // w ∉ S'} → {u // u ∉ Sk} := fun w => ⟨und h w.1, fun hu => w.2 ((hS _).2 hu)⟩
  let F : {u // u ∉ Sk} → Finset {w // w ∉ S'} := fun u => fib h S' u.1
  have hF : ∀ i b, i ∈ F b ↔ p i = b := by
    intro i b
    simp only [F, fib, Finset.mem_subtype, p]
    rw [mem_placesOver₆]
    exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  refine hasProd_ungroup p F hF hm ?_
  convert ha using 1
  funext u
  rw [← hy u.1 u.2]
  simp only [F, fib]
  rw [Finset.prod_subtype_eq_prod_filter (fun w => X w), Finset.filter_true_of_mem]
  intro w hw hwS
  exact u.2 (by rw [← mem_placesOver₆.1 hw]; exact (hS w).1 hwS)
theorem weak_functional_equation_of_pair_base {S' : Finset (AutomorphicTensorProduct.Pl k')} {Sk : Finset (AutomorphicTensorProduct.Pl k)} (hS : ∀ w, w ∈ S' ↔ und h w ∈ Sk)
    {φ : CD S' n} {τ : Cusp k' (Fin N)} {x₀ : ℝ} {aa bb f fd : ℂ → ℂ} {PK PdK : AutomorphicTensorProduct.Pl k → Polynomial ℂ}
    {εK : AutomorphicTensorProduct.Pl k → ℂ → ℂ} (F : Finset (AutomorphicTensorProduct.Pl k)) {c : AutomorphicTensorProduct.Pl k → ℂ}
    (hf : Differentiable ℂ f) (hfP : RankinSelbergTheory.Poly f) (hfd : Differentiable ℂ fd)
    (hK : ∀ s : ℂ, x₀ ≤ s.re → HasProd (fun u => (evq u (PK u) s)⁻¹) (f s) ∧
      HasProd (fun u => (evq u (PdK u) s)⁻¹) (fd s) ∧ fd s ≠ 0 ∧
      ∀ u ∈ Sk, evq u (PK u) s ≠ 0 ∧ evq u (PdK u) s ≠ 0)
    (hFE : ∀ᶠ s in codiscrete ℂ, f (1 - s) * bb (1 - s) = aa (1 - s) * (∏ᶠ u, εK u (1 - s)) * fd s)
    (hε : ∀ u ∉ F, ∀ s, εK u s = 1) (hεc : ∀ u, Continuous (εK u) ∧ ∀ s, εK u s ≠ 0)
    (hc : ∀ u, c u ≠ 0) (hc1 : {u | c u ≠ 1}.Finite)
    (hD : ∀ P Pd ε, φ.LE τ P Pd ε → (∀ s : ℂ, x₀ ≤ s.re → Multipliable (TwistedLocalLFactor φ P s) ∧ Multipliable (TwistedLocalLFactor φ Pd s)) ∧
      {w | ∃ t, ((φ.D w).map fun a => ε w a t).prod ≠ 1}.Finite ∧
      ∀ u ∉ Sk, ∀ s, ∏ w ∈ ov h u, ((φ.D w).map fun a => evq w (P w a) s).prod = evq u (PK u) s ∧
        ∏ w ∈ ov h u, ((φ.D w).map fun a => evq w (Pd w a) s).prod = evq u (PdK u) s ∧
        ∏ w ∈ ov h u, ((φ.D w).map fun a => ε w a s).prod = c u * εK u s) :
    FunctionalEquationOffDiscrete φ x₀ τ aa bb (fun s => (∏ᶠ u : {u // u ∉ Sk}, c u)⁻¹ *
        ∏ u ∈ Sk, (εK u (1 - s) * evq u (PK u) (1 - s) / evq u (PdK u) s))
      (fun s => f s * ∏ u ∈ Sk, evq u (PK u) s) := by
  have hdP : Differentiable ℂ fun s => ∏ u ∈ Sk, evq u (PK u) s := by
    have := Differentiable.finsetProd (u := Sk) (fun u _ => differentiable_evalq u (PK u))
    simpa [Finset.prod_fn] using this
  refine ⟨hf.mul hdP, poly_mul hfP fun a => exists_norm_prod_evq_le_on_halfPlane Sk id PK a, fun P Pd ε hl => ?_⟩
  obtain ⟨hM, hF', hL⟩ := hD P Pd ε hl
  set B : Finset (AutomorphicTensorProduct.Pl k) := F ∪ Sk ∪ hc1.toFinset ∪ hF'.toFinset.image (und h) with hB
  have hSB : Sk ⊆ B := fun u hu => by simp [hB, hu]
  have hFB : ∀ u, u ∉ B → u ∉ F := fun u hu hF => hu (by simp [hB, hF])
  have hCB : ∀ u, u ∉ B → c u = 1 := fun u hu => by
    by_contra hc'; exact hu (by simp [hB, hc'])
  have hF'B : ∀ w, und h w ∉ B → ∀ t, ((φ.D w).map fun a => ε w a t).prod = 1 := fun w hw t => by
    by_contra hne
    exact hw (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hF'.mem_toFinset.2 ⟨t, hne⟩)))
  set Cst := ∏ u ∈ B \ Sk, c u with hCst
  have hCst0 : Cst ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => hc u
  set R : ℂ → ℂ := fun t => ∏ u ∈ B \ Sk, εK u t with hR
  have hRc : Continuous R := continuous_finsetProd _ fun u _ => (hεc u).1
  have hR0 : ∀ t, R t ≠ 0 := fun t => Finset.prod_ne_zero_iff.2 fun u _ => (hεc u).2 t
  have hSo : ∀ u ∉ Sk, ∀ w ∈ ov h u, w ∉ S' := fun u hu w hw hwS => hu (by rw [← mem_placesOver₆.1 hw]; exact (hS w).1 hwS)
  have e1 : ∀ t, PartialEpsilonFactor φ ε t = Cst * R t := by
    intro t
    let g : AutomorphicTensorProduct.Pl k' → ℂ := fun w => ((φ.D w).map fun a => ε w a t).prod
    have : PartialEpsilonFactor φ ε t = ∏ᶠ w ∈ {w | w ∉ S'}, g w := finprod_subtype_eq_finprod_cond (f := g) (fun w => w ∉ S')
    rw [this, finprod_mem_eq_prod_of_subset g (t := (B \ Sk).biUnion (ov h))]
    · rw [Finset.prod_biUnion (fun u _ u' _ hu => disjoint_ov_of_ne h u u' hu), hR, hCst, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun u hu => (hL u (Finset.mem_sdiff.1 hu).2 t).2.2
    · rintro w ⟨hw2, hw1⟩
      simp only [Finset.coe_biUnion, Finset.coe_sdiff, Set.mem_iUnion, Finset.mem_coe, Set.mem_sdiff]
      have hwB : und h w ∈ B := by by_contra hB'; exact hw1 (hF'B w hB' t)
      exact ⟨und h w, ⟨hwB, fun hS' => hw2 ((hS w).2 hS')⟩, mem_placesOver₆.2 rfl⟩
    · intro w hw
      simp only [Finset.coe_biUnion, Finset.coe_sdiff, Set.mem_iUnion, Finset.mem_coe, Set.mem_sdiff] at hw
      obtain ⟨u, ⟨-, hu⟩, hwu⟩ := hw
      exact hSo u hu w hwu
  have e2 : ∀ t, ∏ᶠ u, εK u t = (∏ u ∈ Sk, εK u t) * R t := by
    intro t
    rw [finprod_eq_prod_of_mulSupport_subset (s := B) (fun u => εK u t) ?_]
    · simp only [hR]
      rw [← Finset.prod_sdiff hSB, mul_comm]
    · intro u hu
      by_contra hB'
      exact hu (hε u (hFB u hB') t)
  have e3 : ∏ᶠ u : {u // u ∉ Sk}, c u = Cst := fpS c B fun u hvB _ => hCB u hvB
  refine ⟨fun s => fd s * ∏ u ∈ Sk, evq u (PdK u) s, fun s => Cst * R (1 - s), ?_, ?_, fun s hs => ?_, ?_⟩
  · exact (hfd.continuous.mul (continuous_finsetProd _ fun u _ => continuous_evalq u (PdK u))).continuousOn
  · exact (continuous_const.mul (hRc.comp (by fun_prop : Continuous fun s : ℂ => 1 - s))).continuousOn
  · obtain ⟨k1, k2, k3, k4⟩ := hK s hs
    obtain ⟨m1, m2⟩ := hM s hs
    refine ⟨mul_ne_zero k3 (Finset.prod_ne_zero_iff.2 fun u hu => (k4 u hu).2), mul_ne_zero hCst0 (hR0 _),
      (e1 _).symm, ?_, ?_⟩
    · have g2 := hasProd_compl Sk (fun u hu => inv_ne_zero (k4 u hu).1) k1
      refine hasProd_fib h hS (X := fun w => ((φ.D w).map fun a => evq w (P w a) s).prod⁻¹) m1 (y := fun u => (evq u (PK u) s)⁻¹)
        (fun u hu => by rw [Finset.prod_inv_distrib, (hL u hu s).1]) ?_
      convert g2 using 1
      simp [Finset.prod_inv_distrib]
    · have g2 := hasProd_compl Sk (fun u hu => inv_ne_zero (k4 u hu).2) k2
      refine hasProd_fib h hS (X := fun w => ((φ.D w).map fun a => evq w (Pd w a) s).prod⁻¹) m2 (y := fun u => (evq u (PdK u) s)⁻¹)
        (fun u hu => by rw [Finset.prod_inv_distrib, (hL u hu s).2.1]) ?_
      convert g2 using 1
      simp [Finset.prod_inv_distrib]
  · filter_upwards [hFE] with s hs hre
    obtain ⟨-, -, -, k4⟩ := hK s hre
    have hPd : ∏ u ∈ Sk, evq u (PdK u) s ≠ 0 := Finset.prod_ne_zero_iff.2 fun u hu => (k4 u hu).2
    rw [e3, e2] at *
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    have : f (1 - s) * (∏ u ∈ Sk, evq u (PK u) (1 - s)) * bb (1 - s) =
        (f (1 - s) * bb (1 - s)) * ∏ u ∈ Sk, evq u (PK u) (1 - s) := by ring
    rw [this, hs]
    field_simp
end CyclicBaseChange₃
end BaseChangeAndInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace Ai
theorem cpow_neg_mul_add_eq_mul (q : ℝ) (hq : q ≠ 0) (f : ℤ) (t Δ : ℂ) :
    (q : ℂ) ^ (-(f * (t + Δ))) = (q : ℂ) ^ (-(f * t)) * (q : ℂ) ^ (-(f * Δ)) := by
  rw [← Complex.cpow_add _ _ (by exact_mod_cast hq)]; ring_nf
theorem gam_shift {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {S₁ T : Multiset (Cl x)} (h1 : AllCuspidal S₁)
    (hT : AllCuspidal T) (Δ : ℂ) {f : ℤ} (hm : Mono x (multisetGammaFactor S₁ T ψ) f) :
    MeromorphicEq (multisetGammaFactor (S₁.map (tw (nu x Δ))) T ψ) fun t => multisetGammaFactor S₁ T ψ t * (SymplecticTransfer.qv x.v : ℂ) ^ (-(f * Δ)) := by
  rw [multisetGamma_twist_absValuePow G Δ h1 hT]
  obtain ⟨c, c0, e⟩ := hm
  refine (e.shift Δ).trans ((MeromorphicEq.of_eq fun t => ?_).trans (e.mul (MeromorphicEq.rfl (f := fun _ => (SymplecticTransfer.qv x.v : ℂ) ^ (-(f * Δ))))).symm)
  show c * _ = c * _ * _
  rw [cpow_neg_mul_add_eq_mul _ (SymplecticTransfer.residueCard_ne_zero₄ _)]; ring
section hind
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') [IsCMField k]
theorem H_indep (S1 : Finset (AutomorphicTensorProduct.Pl k)) (hS1 : ∀ v ∈ S1, cv v ∉ S1) (hcv : ∀ v : AutomorphicTensorProduct.Pl k, cv (cv v) = v)
    (hq : ∀ v : AutomorphicTensorProduct.Pl k, SymplecticTransfer.qv (cv v) = SymplecticTransfer.qv v) (f : AutomorphicTensorProduct.Pl k' → ℤ) (z z₀ : AutomorphicTensorProduct.Pl k → ℂ) (Δ : AutomorphicTensorProduct.Pl k' → ℂ)
    (hΔ1 : ∀ w, und h w ∈ S1 → Δ w = z (und h w) - z₀ (und h w))
    (hΔ2 : ∀ w, cv (und h w) ∈ S1 → Δ w = -(z (cv (und h w)) - z₀ (cv (und h w))))
    (γ γ₀ : AutomorphicTensorProduct.Pl k' → ℂ → ℂ) (C C₀ : ℂ) (hC : C = C₀)
    (hγ : ∀ w ∈ (S1 ∪ S1.image cv).biUnion (ov h), MeromorphicEq (γ w) fun t => γ₀ w t * (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * Δ w))) :
    MeromorphicEq (fun s => C⁻¹ * ∏ w ∈ (S1 ∪ S1.image cv).biUnion (ov h), γ w (1 - s))
      fun s => (C₀⁻¹ * (∏ w ∈ (S1 ∪ S1.image cv).biUnion (ov h), γ₀ w (1 - s)) *
        ∏ v ∈ S1, (SymplecticTransfer.qv v : ℂ) ^ ((kap h f v : ℂ) * z₀ v)) * ∏ v ∈ S1, (SymplecticTransfer.qv v : ℂ) ^ (-((kap h f v : ℂ) * z v)) := by
  subst hC
  have e1 := (MeromorphicEq.prod _ fun w hw => (hγ w hw).refl 1)
  refine (MeromorphicEq.rfl.mul e1).trans (MeromorphicEq.of_eq fun s => ?_)
  beta_reduce
  rw [Finset.prod_mul_distrib, char_S h S1 hS1 hcv hq f (fun v => z v - z₀ v) Δ hΔ1 hΔ2, mul_assoc, mul_assoc]
  congr 2
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hq0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ v
  rw [← Complex.cpow_add _ _ hq0]; ring_nf
end hind
section nai
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') [IsCMField k]
theorem nice_automorphicInduction_datum {m n : ℕ} (T : Types k (2 * m + 1)) (l : ArithProgressionWeights k) (φ : CD T.S n) (x₀ : ℝ) (aa bb : ℂ → ℂ)
    (hb : Differentiable ℂ bb) (hb0 : bb ≠ 0) (hcv : ∀ v : AutomorphicTensorProduct.Pl k, cv (cv v) = v)
    (hq : ∀ v : AutomorphicTensorProduct.Pl k, SymplecticTransfer.qv (cv v) = SymplecticTransfer.qv v) (f : AutomorphicTensorProduct.Pl k' → ℤ) (z₀ : AutomorphicTensorProduct.Pl k → ℂ) (γ₀ : AutomorphicTensorProduct.Pl k' → ℂ → ℂ) (C₀ : ℂ)
    (H : ∀ τ z, TwZ T l τ z → ∃ (fK fd : ℂ → ℂ) (PK PdK : AutomorphicTensorProduct.Pl k' → Polynomial ℂ) (εK : AutomorphicTensorProduct.Pl k' → ℂ → ℂ)
      (F : Finset (AutomorphicTensorProduct.Pl k')) (c : AutomorphicTensorProduct.Pl k → ℂ) (Δ : AutomorphicTensorProduct.Pl k' → ℂ),
      Differentiable ℂ fK ∧ RankinSelbergTheory.Poly fK ∧ Differentiable ℂ fd ∧
      (∀ s : ℂ, x₀ ≤ s.re → HasProd (fun w => (evq w (PK w) s)⁻¹) (fK s) ∧
        HasProd (fun w => (evq w (PdK w) s)⁻¹) (fd s) ∧ fd s ≠ 0 ∧
        ∀ w ∈ T.S.biUnion (ov h), evq w (PK w) s ≠ 0 ∧ evq w (PdK w) s ≠ 0) ∧
      (∀ᶠ s in codiscrete ℂ, fK (1 - s) * bb (1 - s) = aa (1 - s) * (∏ᶠ w, εK w (1 - s)) * fd s) ∧
      (∀ w ∉ F, ∀ s, εK w s = 1) ∧ (∀ w, Continuous (εK w) ∧ ∀ s, εK w s ≠ 0) ∧
      (∀ v, c v ≠ 0) ∧ {v | c v ≠ 1}.Finite ∧
      (∀ P Pd ε, φ.LE τ P Pd ε → ∀ v ∉ T.S, ∀ s,
        ((φ.D v).map fun a => evq v (P v a) s).prod = ∏ w ∈ ov h v, evq w (PK w) s ∧
        ((φ.D v).map fun a => evq v (Pd v a) s).prod = ∏ w ∈ ov h v, evq w (PdK w) s ∧
        ((φ.D v).map fun a => ε v a s).prod = c v * ∏ w ∈ ov h v, εK w s) ∧
      (∏ᶠ v : {v // v ∉ T.S}, c v) = C₀ ∧
      (∀ w, und h w ∈ T.S1 → Δ w = z (und h w) - z₀ (und h w)) ∧
      (∀ w, cv (und h w) ∈ T.S1 → Δ w = -(z (cv (und h w)) - z₀ (cv (und h w)))) ∧
      ∀ w ∈ T.S.biUnion (ov h), MeromorphicEq (fun t => εK w t * evq w (PK w) t / evq w (PdK w) (1 - t))
        fun t => γ₀ w t * (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * Δ w))) :
    IsNiceConverseDatum T l φ x₀ := by
  refine isNiceConverseDatum_of_functionalEquationOffDiscrete T l φ x₀ aa bb (fun s => C₀⁻¹ * (∏ w ∈ T.S.biUnion (ov h), γ₀ w (1 - s)) *
    ∏ v ∈ T.S1, (SymplecticTransfer.qv v : ℂ) ^ ((kap h f v : ℂ) * z₀ v)) (kap h f) hb hb0 fun τ z hz => ?_
  obtain ⟨fK, fd, PK, PdK, εK, F, c, Δ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := H τ z hz
  refine ⟨_, (weak_functional_equation_of_pair_extension h F a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).congr ?_⟩
  have := H_indep h T.S1 T.sp hcv hq f z z₀ Δ a12 a13
    (fun w t => εK w t * evq w (PK w) t / evq w (PdK w) (1 - t)) γ₀ _ C₀ a11 a14
  refine (MeromorphicEq.of_eq fun s => ?_).trans this
  beta_reduce
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [sub_sub_cancel]
end nai
end Ai
end BaseChangeAndInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl)
namespace CyclicBaseChange₃
open Ai
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k']

theorem char_S' (S1 : Finset (AutomorphicTensorProduct.Pl k')) (hS1 : ∀ w ∈ S1, cv w ∉ S1) (hcv : ∀ w : AutomorphicTensorProduct.Pl k', cv (cv w) = w)
    (hq : ∀ w : AutomorphicTensorProduct.Pl k', SymplecticTransfer.qv (cv w) = SymplecticTransfer.qv w) (g : AutomorphicTensorProduct.Pl k' → ℤ) (δ Δ : AutomorphicTensorProduct.Pl k' → ℂ)
    (hΔ1 : ∀ w ∈ S1, Δ w = δ w) (hΔ2 : ∀ w ∈ S1, Δ (cv w) = -δ w) :
    ∏ w ∈ S1 ∪ S1.image cv, (SymplecticTransfer.qv w : ℂ) ^ (-((g w : ℂ) * Δ w)) =
      ∏ w ∈ S1, (SymplecticTransfer.qv w : ℂ) ^ (-(((g w - g (cv w) : ℤ) : ℂ) * δ w)) := by
  have hinj : Set.InjOn cv (S1 : Set (AutomorphicTensorProduct.Pl k')) := fun a _ b _ e => by rw [← hcv a, e, hcv]
  have hdisj : Disjoint S1 (S1.image cv) := Finset.disjoint_left.2 fun v hv hv' => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv'
    exact hS1 u hu hv
  rw [Finset.prod_union hdisj, Finset.prod_image (fun a ha b hb e => hinj ha hb e), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hq0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
  rw [hΔ1 w hw, hΔ2 w hw, hq w, ← Complex.cpow_add _ _ hq0]
  congr 1; push_cast; ring

theorem H_indep' (S1 : Finset (AutomorphicTensorProduct.Pl k')) (hS1 : ∀ w ∈ S1, cv w ∉ S1) (hcv : ∀ w : AutomorphicTensorProduct.Pl k', cv (cv w) = w)
    (hq : ∀ w : AutomorphicTensorProduct.Pl k', SymplecticTransfer.qv (cv w) = SymplecticTransfer.qv w) (g : AutomorphicTensorProduct.Pl k' → ℤ) (z z₀ Δ : AutomorphicTensorProduct.Pl k' → ℂ)
    (hΔ1 : ∀ w ∈ S1, Δ w = z w - z₀ w) (hΔ2 : ∀ w ∈ S1, Δ (cv w) = -(z w - z₀ w))
    (γ γ₀ : AutomorphicTensorProduct.Pl k' → ℂ → ℂ) (C C₀ : ℂ) (hC : C = C₀)
    (hγ : ∀ w ∈ S1 ∪ S1.image cv, MeromorphicEq (γ w) fun t => γ₀ w t * (SymplecticTransfer.qv w : ℂ) ^ (-((g w : ℂ) * Δ w))) :
    MeromorphicEq (fun s => C⁻¹ * ∏ w ∈ S1 ∪ S1.image cv, γ w (1 - s))
      fun s => (C₀⁻¹ * (∏ w ∈ S1 ∪ S1.image cv, γ₀ w (1 - s)) *
        ∏ w ∈ S1, (SymplecticTransfer.qv w : ℂ) ^ ((((g w - g (cv w) : ℤ)) : ℂ) * z₀ w)) *
        ∏ w ∈ S1, (SymplecticTransfer.qv w : ℂ) ^ (-((((g w - g (cv w) : ℤ)) : ℂ) * z w)) := by
  subst hC
  have e1 := (MeromorphicEq.prod _ fun w hw => (hγ w hw).refl 1)
  refine (MeromorphicEq.rfl.mul e1).trans (MeromorphicEq.of_eq fun s => ?_)
  beta_reduce
  rw [Finset.prod_mul_distrib, char_S' S1 hS1 hcv hq g (fun w => z w - z₀ w) Δ hΔ1 hΔ2, mul_assoc, mul_assoc]
  congr 2
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hq0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
  rw [← Complex.cpow_add _ _ hq0]; ring_nf
theorem nice_baseChange_datum {m n : ℕ} (h : k ≤ k') (T : Types k' (2 * m + 1)) (l : ArithProgressionWeights k') (φ : CD T.S n) (x₀ : ℝ) (aa bb : ℂ → ℂ)
    (hb : Differentiable ℂ bb) (hb0 : bb ≠ 0) (hcv : ∀ w : AutomorphicTensorProduct.Pl k', cv (cv w) = w)
    (hq : ∀ w : AutomorphicTensorProduct.Pl k', SymplecticTransfer.qv (cv w) = SymplecticTransfer.qv w) (Sk : Finset (AutomorphicTensorProduct.Pl k)) (hS : ∀ w, w ∈ T.S ↔ und h w ∈ Sk)
    (hSk : Sk = T.S.image (und h)) (hinj : Set.InjOn (und h) (T.S : Set (AutomorphicTensorProduct.Pl k')))
    (g : AutomorphicTensorProduct.Pl k' → ℤ) (z₀ : AutomorphicTensorProduct.Pl k' → ℂ) (γ₀ : AutomorphicTensorProduct.Pl k' → ℂ → ℂ) (C₀ : ℂ)
    (H : ∀ τ z, TwZ T l τ z → ∃ (fK fd : ℂ → ℂ) (PK PdK : AutomorphicTensorProduct.Pl k → Polynomial ℂ) (εK : AutomorphicTensorProduct.Pl k → ℂ → ℂ)
      (F : Finset (AutomorphicTensorProduct.Pl k)) (c : AutomorphicTensorProduct.Pl k → ℂ) (Δ : AutomorphicTensorProduct.Pl k' → ℂ),
      Differentiable ℂ fK ∧ RankinSelbergTheory.Poly fK ∧ Differentiable ℂ fd ∧
      (∀ s : ℂ, x₀ ≤ s.re → HasProd (fun u => (evq u (PK u) s)⁻¹) (fK s) ∧
        HasProd (fun u => (evq u (PdK u) s)⁻¹) (fd s) ∧ fd s ≠ 0 ∧
        ∀ u ∈ Sk, evq u (PK u) s ≠ 0 ∧ evq u (PdK u) s ≠ 0) ∧
      (∀ᶠ s in codiscrete ℂ, fK (1 - s) * bb (1 - s) = aa (1 - s) * (∏ᶠ u, εK u (1 - s)) * fd s) ∧
      (∀ u ∉ F, ∀ s, εK u s = 1) ∧ (∀ u, Continuous (εK u) ∧ ∀ s, εK u s ≠ 0) ∧
      (∀ u, c u ≠ 0) ∧ {u | c u ≠ 1}.Finite ∧
      (∀ P Pd ε, φ.LE τ P Pd ε → (∀ s : ℂ, x₀ ≤ s.re → Multipliable (TwistedLocalLFactor φ P s) ∧ Multipliable (TwistedLocalLFactor φ Pd s)) ∧
        {w | ∃ t, ((φ.D w).map fun a => ε w a t).prod ≠ 1}.Finite ∧
        ∀ u ∉ Sk, ∀ s, ∏ w ∈ ov h u, ((φ.D w).map fun a => evq w (P w a) s).prod = evq u (PK u) s ∧
          ∏ w ∈ ov h u, ((φ.D w).map fun a => evq w (Pd w a) s).prod = evq u (PdK u) s ∧
          ∏ w ∈ ov h u, ((φ.D w).map fun a => ε w a s).prod = c u * εK u s) ∧
      (∏ᶠ u : {u // u ∉ Sk}, c u) = C₀ ∧
      (∀ w ∈ T.S1, Δ w = z w - z₀ w) ∧ (∀ w ∈ T.S1, Δ (cv w) = -(z w - z₀ w)) ∧
      ∀ w ∈ T.S, MeromorphicEq (fun t => εK (und h w) t * evq (und h w) (PK (und h w)) t / evq (und h w) (PdK (und h w)) (1 - t))
        fun t => γ₀ w t * (SymplecticTransfer.qv w : ℂ) ^ (-((g w : ℂ) * Δ w))) :
    IsNiceConverseDatum T l φ x₀ := by
  refine isNiceConverseDatum_of_functionalEquationOffDiscrete T l φ x₀ aa bb (fun s => C₀⁻¹ * (∏ w ∈ T.S1 ∪ T.S1.image cv, γ₀ w (1 - s)) *
    ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ ((((g w - g (cv w) : ℤ)) : ℂ) * z₀ w)) (fun w => g w - g (cv w)) hb hb0 fun τ z hz => ?_
  obtain ⟨fK, fd, PK, PdK, εK, F, c, Δ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := H τ z hz
  refine ⟨_, (weak_functional_equation_of_pair_base h hS F a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).congr ?_⟩
  have := H_indep' T.S1 T.sp hcv hq g z z₀ Δ a12 a13
    (fun w t => εK (und h w) t * evq (und h w) (PK (und h w)) t / evq (und h w) (PdK (und h w)) (1 - t)) γ₀ _ C₀ a11 a14
  refine (MeromorphicEq.of_eq fun s => ?_).trans this
  beta_reduce
  congr 1
  have e : T.S1 ∪ T.S1.image cv = T.S := rfl
  rw [e, hSk, Finset.prod_image fun a ha b hb e => hinj ha hb e]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [sub_sub_cancel]
end CyclicBaseChange₃
end BaseChangeAndInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CyclicBaseChange₃

theorem nu_period (x : Pt) (hq : 1 < (x.q : ℝ)) :
    nu x (2 * Real.pi * Complex.I / (Real.log x.q : ℂ)) = 1 := by
  ext a
  rw [E.coe_normQuasicharacter]
  have hq0 : (x.q : ℂ) ≠ 0 := by exact_mod_cast (show (x.q : ℝ) ≠ 0 by linarith)
  have hl : (Real.log x.q : ℂ) ≠ 0 := by
    have : Real.log x.q ≠ 0 := (Real.log_pos hq).ne'
    exact_mod_cast this
  rw [Complex.cpow_def_of_ne_zero hq0, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
  rw [Complex.exp_eq_one_iff.2 ⟨-(E.F.od a), by field_simp; push_cast; ring⟩]
  simp

theorem dvd_of_period {c : ℂ} (hc : c ≠ 0) (f : ℤ) {m : ℕ} (hm : 0 < m) {q : ℝ} (hq : 1 < q)
    (h : MeromorphicEq (fun t => c * (q : ℂ) ^ (-((f : ℂ) * t)))
      (fun t => c * (q : ℂ) ^ (-((f : ℂ) * (t + 2 * Real.pi * Complex.I / (m * Real.log q)))))) : (m : ℤ) ∣ f := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by linarith)
  have hc1 : Continuous fun t : ℂ => c * (q : ℂ) ^ (-((f : ℂ) * t)) :=
    continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hq0))
  have hc2 : Continuous fun t : ℂ => c * (q : ℂ) ^ (-((f : ℂ) * (t + 2 * Real.pi * Complex.I / (m * Real.log q)))) :=
    continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hq0))
  have e := congrFun (h.eq_of_cont hc1 hc2) 0
  simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one, zero_add] at e
  have e2 : (q : ℂ) ^ (-((f : ℂ) * (2 * Real.pi * Complex.I / (m * Real.log q)))) = 1 := by
    have := mul_left_cancel₀ hc (e.symm.trans (mul_one c).symm)
    exact this
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.exp_eq_one_iff] at e2
  obtain ⟨n, hn⟩ := e2
  have hl : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have hlc : Complex.log (q : ℂ) = (Real.log q : ℂ) := (Complex.ofReal_log (by linarith)).symm
  rw [hlc] at hn
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hl0 : (Real.log q : ℂ) ≠ 0 := by exact_mod_cast hl
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have e3 : (f : ℂ) = -(n * m) := by
    field_simp at hn
    linear_combination -hn
  exact ⟨-n, by exact_mod_cast (show ((f : ℤ) : ℂ) = ((m * -n : ℤ) : ℂ) by push_cast; linear_combination e3)⟩
theorem gammaProduct_shift_support (hDL : DivLoc) {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {S₀ T : Multiset (Cl x)}
    (hS₀ : AllCuspidal S₀) (hT : AllCuspidal T) (hFF : ∀ s, FF S₀ T s = 0) {m : ℕ} (hm : 0 < m)
    (hper : S₀ = S₀.map (tw (nu x (2 * Real.pi * Complex.I / (m * Real.log (SymplecticTransfer.qv x.v)))))) :
    ∃ g : ℤ, ∀ Δ : ℂ, MeromorphicEq (multisetGammaFactor (S₀.map (tw (nu x Δ))) T ψ)
      fun t => multisetGammaFactor S₀ T ψ t * (((SymplecticTransfer.qv x.v ^ m : ℝ)) : ℂ) ^ (-((g : ℂ) * Δ)) := by
  obtain ⟨f, hf⟩ := (hDL x ψ S₀ T G hS₀ hT).2.2.1 hFF
  have hq : 1 < SymplecticTransfer.qv x.v := SymplecticTransfer.one_lt_residueCard₇ _
  obtain ⟨c, hc, e⟩ := hf
  have hdiv : (m : ℤ) ∣ f := by
    refine dvd_of_period hc f hm hq ?_
    have e1 := e.shift (2 * Real.pi * Complex.I / (m * Real.log (SymplecticTransfer.qv x.v)))
    rw [← multisetGamma_twist_absValuePow G _ hS₀ hT, ← hper] at e1
    exact e.symm.trans e1
  obtain ⟨g, rfl⟩ := hdiv
  refine ⟨g, fun Δ => (Ai.gam_shift G hS₀ hT Δ ⟨c, hc, e⟩).trans (MeromorphicEq.of_eq fun t => ?_)⟩
  beta_reduce
  rw [Ai.cpow_pow_real _ (SymplecticTransfer.residueCard_pos₃ _)]
  congr 2; push_cast; ring
end CyclicBaseChange₃
end BaseChangeAndInduction
end
end
