import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Poles
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.DiagramChase
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.CauchyFantappieSymbol
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.AnalyticGerms
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
open Z.K
open CechFormalProperties
variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ} {F : (J → ℂ) → ℂ} {x : J → ℂ} {S : Set (ChartCandidate J)}

theorem coe_mem_meromorphic_of_analyticAt (h : AnalyticAt ℂ F x) {s : List (ChartCandidate J)} : (F : Fn J) ∈ mer s x := mem_mer_of_isMeromorphicWithPolesAlong (isMeromorphicWithPolesAlong_coe h)

theorem hadamard (o : Fin d ≃ J) (h : AnalyticAt ℂ F x) (h0 : F x = 0) : ∃ G : Fin d → (J → ℂ) → ℂ, (∀ j, AnalyticAt ℂ (G j) x) ∧
    (∀ j, G j x = fderiv ℂ F x (Pi.single (o j) 1)) ∧ ∑ j, (G j : Fn J) * zs x o j - F ∈ near x := by
  obtain ⟨G, h1, h2⟩ := Fr.hadamard (x := x) ⟨F, h⟩
  simp only [h0, zero_smul, sub_zero, ← map_mul, ← map_sum, Fr.gm_eq] at h2
  refine ⟨fun j => (G (o j)).1, fun j => (G _).2, fun j => h1 _, ?_⟩
  have : Germ.coeRingHom _ (∑ j, (G j).1 * (Fr.W x j).1 - F) ∈ near x := coe_mem_near.2 <| (h2.filter_mono inf_le_left).mono fun z e => by
    simpa [sub_eq_zero] using e
  rwa [map_sub, map_sum, ← o.sum_comp] at this

theorem pole_symbol (o : Fin (d + 1) ≃ J) {t : Fin (d + 1) → (J → ℂ) → ℂ} (ht : ∀ j, AnalyticAt ℂ (t j) x) (t0 : ∀ j, t j x = 0)
    (hF : AnalyticAt ℂ F x) {D : ℂ} (hD : (of fun i j => fderiv ℂ (t i) x (Pi.single (o j) 1)).det = D) (D0 : D ≠ 0)
    {τ : ChartCandidate J → Fin (d + 1) → Fn J} (hτ : ∀ U j, τ U j ∈ mer [U] x) (τ1 : ∀ U ∈ S, ∑ j, τ U j * (t j : Fn J) = 1)
    {c e : List (ChartCandidate J) → Fn J} (he : ∀ s, e s ∈ mer s x) (hc : ∀ s, IsListOfLengthIn S (d + 1) s → c s = (F : Fn J) * cf τ s + cob e s) :
    Pole x o S c (F x / D) := by
  choose B B1 B2 B3 using fun i => hadamard o (ht i) (t0 i)
  have aB : AnalyticAt ℂ (of B).det x := det_mem (S := Fr.AnalyticAtSubalgebra x) B1
  have eB : (of B).det x = D := ((Pi.evalRingHom _ x).map_det (of B)).trans (hD ▸ congrArg det (Matrix.ext B2))
  obtain ⟨g, g1, -, g2⟩ := hadamard o ((hF.div aB (eB ▸ D0)).sub (analyticAt_const (v := F x / D))) (by simp [eB])
  have g3 : (↑(F / (of B).det * (of B).det - F) : Fn J) ∈ near x := coe_mem_near.2 <|
    ((aB.continuousAt.eventually_ne (eB ▸ D0)).filter_mono inf_le_left).mono fun z h => by simp [h]
  let σ (U : ChartCandidate J) (j) : Fn J := ∑ i, τ U i * (B i j : Fn J)
  have σ1 (U j) : σ U j ∈ mer [U] x := sum_mem fun i _ => mul_mem (hτ U i) (coe_mem_meromorphic_of_analyticAt (B1 i j))
  have σ2 (U) (hU : U ∈ S) : σ U ⬝ᵥ zs x o - 1 ∈ near x := by
    have := sum_mem fun i (_ : i ∈ Finset.univ) => (near x).mul_mem_left (τ U i) (B3 i)
    simp only [mul_sub, Finset.sum_sub_distrib, τ1 U hU, Finset.mul_sum] at this
    rw [Finset.sum_comm] at this
    simpa only [σ, dotProduct, Finset.sum_mul, mul_assoc] using this
  refine ⟨σ, fun s => e s + ∑ j, (g j : Fn J) * ((-1) ^ j.1 * cf (fun U i => σ U (j.succAbove i)) s), σ1, fun s =>
    add_mem (he s) (sum_mem fun j _ => mul_mem (coe_mem_meromorphic_of_analyticAt (g1 j)) (mul_mem (pow_mem (neg_mem (one_mem _)) _)
      (cauchyFantappie_mem fun U h i => meromorphic_mono_of_subset (by simpa) (σ1 U _)))), fun _ => σ2, fun U hU => ?_⟩
  have e1 : cf σ (.ofFn U) = cf τ (.ofFn U) * ((of B).det : Fn J) := by
    rw [cauchyFantappie_ofFn_eq_det, cauchyFantappie_ofFn_eq_det, ← Germ.coe_coeRingHom, RingHom.map_det, ← det_mul]; rfl
  have e2 (j : Fin (d + 1)) : zs x o j * cf σ (.ofFn U) - (-1) ^ j.1 * cob (cf fun U i => σ U (j.succAbove i)) (.ofFn U) ∈ near x := by
    simp only [← Ideal.Quotient.eq, dotProduct, map_sum, map_mul, map_pow, map_neg, map_one, map_cob, map_cauchyFantappie] at σ2 ⊢
    exact mul_cauchyFantappie_eq_coboundary (a := fun j => Ideal.Quotient.mk (near x) (zs x o j)) List.length_ofFn (List.forall_mem_ofFn_iff.2 fun i => σ2 _ (hU i)) j
  have e3 := sum_mem fun j (_ : j ∈ Finset.univ) => (near x).mul_mem_left (g j : Fn J) (e2 j)
  convert sub_mem (sub_mem e3 ((near x).mul_mem_left (cf σ (.ofFn U)) g2)) ((near x).mul_mem_left (cf τ (.ofFn U)) g3) using 1
  rw [hc _ ⟨List.length_ofFn, List.forall_mem_ofFn_iff.2 hU⟩, ← cauchyFantappie_ofFn_eq_det σ U, show cst (F x / D) = (↑(fun _ : J → ℂ => F x / D) : Fn J) from rfl]
  simp only [cob_add, cob_sum, cob_mul, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, Germ.coe_sub, Germ.coe_mul, e1]
  ring

end ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
