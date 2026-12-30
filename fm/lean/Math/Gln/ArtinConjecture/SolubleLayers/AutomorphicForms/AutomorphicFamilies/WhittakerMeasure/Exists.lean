import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.WhittakerMeasure.Moments
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.ApproximateIdentities
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DerivativeStability.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.SpectralMeasureCombination
noncomputable section
open MeasureTheory Filter NumberField
set_option linter.unusedSectionVars false
namespace ArtinSoluble.X.Fr.WhittakerMeasure
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Pair
open ArtinGaloisProofs.SpectralMeasureMeasurability (hecke_eq word_good whittakerCoefficient_one_sum_mul)
open A12.P3.SmoothApproximation (HasLieDerivative flow jFin_mul)
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} {w w' : RamanujanSelberg.G k r → ℂ}

theorem heckeWord_cons (p) (l : LocalElementWord k r) : hkW (p :: l) w = RamanujanSelberg.hecke p.1 p.2 (hkW l w) := rfl

theorem hecke_fix {v : RamanujanSelberg.Pl k} (sph : ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) {u} (m : cpt v u ∈ RamanujanSelberg.KO v r) (h : ∀ g, w (g * u) = w g) (t g) :
    RamanujanSelberg.hecke v t w (g * u) = RamanujanSelberg.hecke v t w g := by
  let c : RamanujanSelberg.KO v r := ⟨_, m⟩
  unfold RamanujanSelberg.hecke
  conv_rhs => rw [← MulAction.smul_orbit c, ← Set.image_smul, finsum_mem_image (MulAction.injective c).injOn]
  refine finsum_mem_congr rfl fun y _ => ?_
  obtain ⟨x, e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v r) (cpt v u * y.out)
  rw [← show ((cpt v u * y.out :) : _ ⧸ RamanujanSelberg.KO v r) = c • y from MulAction.Quotient.mk_smul_out _ (cpt v u) y, e, map_mul, ← mul_assoc, sph _ x.2]
  conv_rhs => rw [← h, mul_assoc, jFin_mul, inv_mul_cancel_left, map_mul]
  simp only [← mul_assoc, sph _ m]

theorem heckeWord_invariant (sph : ∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) (l : LocalElementWord k r) (off : ∀ p ∈ l, p.1 ∉ Sg) (u)
    (m : ∀ v, cpt v u ∈ RamanujanSelberg.KO v r) (h : ∀ g, w (g * u) = w g) : ∀ g, hkW l w (g * u) = hkW l w g := by
  induction l generalizing u with
  | nil => exact h
  | cons p l ih =>
    rw [List.forall_mem_cons] at off
    refine hecke_fix (w := hkW l w) (fun x hx => ih off.2 _ (fun v => ?_) (sph _ off.1 x hx)) (m _) (ih off.2 u m h) _
    rcases eq_or_ne v p.1 with rfl | n
    · rwa [A12.P3.SmoothApproximation.Bump.cpt_jFin]
    · rw [A12.P3.SmoothApproximation.Bump.cpt_jFin_ne n]; exact one_mem _

theorem heckeWord_memLp (h : Z.InPoincareClosure Sg w) (l : LocalElementWord k r) : MemLp (hkW l w) 2 (Z.μ.restrict Z.D) := by
  have : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  induction l with
  | nil => exact h.2.2.2.1
  | cons p l ih =>
    have G := word_good l ⟨h.1, h.2.1⟩
    rw [heckeWord_cons, funext (hecke_eq p.1 p.2 (hkW l w))]
    exact memLp_finset_sum _ fun y _ => MeasureTheory.memLp_iff.2 ((ArtinGaloisProofs.DerivativeStability.iso Z (hkW l w) G.2 _).trans_lt ih.eLpNorm_lt_top)

open ArtinGaloisProofs.DerivativeStability ArtinGalois.AutomorphicHeckeAnalysis in
theorem heckeWord_hasDeriv {a : LieAlgebraBasisIndex k r} (h : HasLieDerivative a w w') (l : LocalElementWord k r) : HasLieDerivative a (hkW l w) (hkW l w') := by
  induction l with
  | nil => exact h
  | cons p l ih =>
    have c (t x) : RamanujanSelberg.finitePlaceEmbedding p.1 x * flow a t = flow a t * RamanujanSelberg.finitePlaceEmbedding p.1 x := comm_Pt a t _ x
    intro g
    simp only [heckeWord_cons, hecke_eq]
    exact .fun_sum fun y _ => by simpa only [mul_assoc, c] using ih (g * RamanujanSelberg.finitePlaceEmbedding p.1 y.out)

theorem sobolev_map (T : (RamanujanSelberg.G k r → ℂ) → RamanujanSelberg.G k r → ℂ) (d : ∀ a w w', HasLieDerivative a w w' → HasLieDerivative a (T w) (T w')) {j B B'} (s : Z.Sob j B w)
    (h : ∀ l, l.length ≤ j → Continuous (T (der l w)) ∧ eLpNorm (T (der l w)) 2 (Z.μ.restrict Z.D) ≤ .ofReal B') : Z.Sob j B' (T w) := by
  have D (a l) (n : l.length < j) : HasLieDerivative a (T (der l w)) (T (der (a :: l) w)) := d _ _ _ fun g => ((s l n.le).2.2 n a g).hasDerivAt
  have e (l) (n : l.length ≤ j) : der l (T w) = T (der l w) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [← (D a l n).eq, ← ih (Nat.le_of_succ_le n)]; rfl
  intro l n
  rw [e l n]
  exact ⟨(h l n).1, (h l n).2, fun n a g => (D a l n g).differentiableAt⟩

theorem eigenvalueWord_memLp {ν} (h : Z.IsSphericalSpectralMeasure Sg w ν) (l : LocalElementWord k r) (off : ∀ p ∈ l, p.1 ∉ Sg) : MemLp (evW l) 2 ν := by
  refine (memLp_two_iff_integrable_sq_norm ?_).2 (by simpa [sq] using (h.2.2 l l (List.forall_mem_append.2 ⟨off, off⟩)).1.norm)
  exact (h.2.2 l [] (by rwa [List.append_nil])).1.1.congr (.of_forall fun x => by simp [evW])

variable (Z) in
theorem exists_isWhittakerSpectralMeasure (sob : WhittakerSobolevInequality) (ex : SpectralMeasureExists) (r0 : 0 < r) (st : ∀ Sg w ν, Z.Unr Sg → Z.InPoincareClosure Sg w → Z.IsSphericalSpectralMeasure Sg w ν → ∀ᵐ x ∂ν, ∃ S, IsDatumOfIsobaricSum Sg r S x) :
    ∃ (j : ℕ) (C : ℝ), ∀ Sg w (L : ℕ) B, Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → ArtinGalois.AdelicMeasuresSpectralDensities.Lev L w → 0 ≤ B → Z.Sob j B w →
      ∃ ν d, Z.IsWhittakerSpectralMeasure Sg w ν d ∧ ν .univ ≤ .ofReal (C * L ^ C * B) := by
  obtain ⟨j, C, sob⟩ := sob k r Z r0
  let I := {l : List (LieAlgebraBasisIndex k r) // l.length ≤ j}
  have : Fintype I := (List.finite_length_le _ j).fintype
  obtain ⟨N, hN⟩ : ∃ N : NNReal, Fintype.card I ≤ (N : ENNReal) ^ 2 := ⟨Fintype.card I, by exact_mod_cast Nat.le_self_pow two_ne_zero _⟩
  refine ⟨j, max (|C| * N) C, fun Sg w L B unr H L0 lev B0 S => ?_⟩
  let W := {l : LocalElementWord k r // ∀ p ∈ l, p.1 ∉ Sg}
  have Hd (l : I) : Z.InPoincareClosure Sg (der l.1 w) := ArtinGalois.BaseChangeLemmaOfInputs.stableUnderDerivativesClaim_holds₂ k r Z r0 Sg w l B H fun m n => (S m (n.trans l.2)).imp id (.imp id fun h n => h (n.trans_le l.2))
  choose ν hν using fun l => ex k r Z r0 Sg _ (Hd l).1 (Hd l).2.1 (Hd l).2.2.1 (Hd l).2.2.2.1
  have G (l) := gram (fun p : W => eigenvalueWord_memLp (hν l) p.1 p.2) (fun p => heckeWord_memLp (Hd l) p.1) fun p q => ((hν l).2.2 p q (List.forall_mem_append.2 ⟨p.2, q.2⟩)).2
  obtain ⟨c, hc⟩ : ∃ c : NNReal, (c : ℝ) = |C| * (L : ℝ) ^ C := ⟨⟨_, by positivity⟩, rfl⟩
  obtain ⟨μ, d, ac, le, m, b, mom⟩ := exists_measure (fun p : W => memLp_sum fun l => eigenvalueWord_memLp (hν l) p.1 p.2) (fun p => Z.WhittakerCoefficientAt (hkW p.1 w) 1) c fun s a B' B0 le => by
    have g (l : I) (p : W) : ArtinGaloisProofs.SpectralMeasureMeasurability.Good (hkW p.1 (der l.1 w)) := word_good p.1 ⟨(Hd l).1, (Hd l).2.1⟩
    rw [← whittakerCoefficient_one_sum_mul Z s a (fun p => hkW p.1 w) fun p _ => g ⟨[], j.zero_le⟩ p, hc]
    refine (sob _ L B' (fun γ x => ?_) L0 (fun u i f x => ?_) B0 ?_).trans (by gcongr; exact le_abs_self C)
    · exact Finset.sum_congr rfl fun p _ => congrArg _ ((g ⟨[], j.zero_le⟩ p).2 γ x)
    · exact Finset.sum_congr rfl fun p _ => congrArg _ (heckeWord_invariant H.2.2.1 p.1 p.2 u (fun v => (f v).1) (lev u i f) x)
    · exact sobolev_map (fun w g => ∑ p ∈ s, a p * hkW p.1 w g) (fun _ _ _ h g => HasDerivAt.fun_sum fun p _ => (heckeWord_hasDeriv h p.1 g).const_mul _) S fun l n =>
        ⟨continuous_finset_sum _ fun p _ => continuous_const.mul (g ⟨l, n⟩ p).1, (G ⟨l, n⟩ s a).ge.trans ((eLpNorm_mono_measure _ (Measure.le_sum ν _)).trans le)⟩
  have mass (l : I) : ν l .univ ≤ .ofReal B ^ (2 : ℝ) := by
    have e := G l {⟨[], List.forall_mem_nil _⟩} 1
    simp only [Finset.sum_singleton, Pi.one_apply, one_mul] at e
    rw [← ENNReal.rpow_inv_le_iff two_pos]
    simpa [evW, eLpNorm_const'] using e.trans_le (S l l.2).2.1
  have : Measure.sum ν .univ ^ (2⁻¹ : ℝ) ≤ N * .ofReal B := by
    rw [ENNReal.rpow_inv_le_iff two_pos, Measure.sum_apply _ .univ, tsum_fintype]
    refine (Finset.sum_le_sum fun l _ => mass l).trans ?_
    simp only [ENNReal.rpow_two, mul_pow, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul' hN le_rfl
  have le : μ .univ ≤ .ofReal (max (|C| * N) C * L ^ max (|C| * N) C * B) := by
    refine (le.trans (mul_le_mul' le_rfl this)).trans ?_
    simp only [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    rw [hc, ← mul_assoc, mul_right_comm |C|]
    have : (1 : ℝ) ≤ L := Nat.one_le_cast.2 L0
    gcongr <;> simp
  exact ⟨μ, d, ⟨⟨le.trans_lt ENNReal.ofReal_lt_top⟩, m, b, ac.ae_le (Measure.ae_sum_iff.2 fun l => st Sg _ _ unr (Hd l) (hν l)), fun p h => mom ⟨p, h⟩⟩, le⟩

end ArtinSoluble.X.Fr.WhittakerMeasure
