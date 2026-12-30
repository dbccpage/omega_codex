import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.BandIdentityComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

theorem map_up {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {m n : ℕ} (h : m ≤ n) (g : GL (Fin m) R) :
    GeneralLinearGroup.map f (up h g) = up h (GeneralLinearGroup.map f g) := by
  apply Units.ext
  show ((1 + inc R n m * (g.val - 1) * (inc R n m)ᵀ : Matrix (Fin n) (Fin n) R)).map f =
    1 + inc R' n m * (g.val.map f - 1) * (inc R' n m)ᵀ
  have e : (inc R n m).map f = inc R' n m := by
    ext a b; simp only [inc, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
  rw [Matrix.map_add _ (map_add f), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, e,
    Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_one _ (map_zero f) (map_one f)]

theorem col_zero {R : Type} [CommRing R] {n : ℕ} (l : ℕ) : (col l (0 : Fin l → R) : GL (Fin n) R) = 1 := by
  apply Units.ext
  show (1 + blk _ : Matrix (Fin n) (Fin n) R) = 1
  have : (blk (n := n) (i := l) fun p => if p.1.2.val = l then (0 : Fin l → R) ⟨p.1.1, p.2.1⟩ else 0) = 0 := by
    ext a b; simp [blk]
  rw [this, add_zero]

theorem map_det {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n : ℕ} (g : GL (Fin n) R) :
    f (GeneralLinearGroup.det g).val = (GeneralLinearGroup.map f g).val.det := by
  show f g.val.det = (f.mapMatrix g.val).det
  rw [RingHom.map_det]

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem adelicBlockEmbed_continuous : Continuous (uh : G k m → G k (m + 1)) := Continuous.units_map _ (by
  show Continuous fun g : Matrix (Fin m) (Fin m) (Ad k) =>
    (1 + inc (Ad k) (m + 1) m * (g - 1) * (inc (Ad k) (m + 1) m)ᵀ : Matrix (Fin (m + 1)) (Fin (m + 1)) (Ad k))
  fun_prop)

theorem localComponent_adelicBlockEmbed_eq (u : Pl k) (h : G k m) : gv u (uh h) = up m.le_succ (gv u h) := map_up _ _ _
theorem archComponent_adelicBlockEmbed_eq (h : G k m) : glInfiniteComponent (uh h) = up m.le_succ (glInfiniteComponent h) := map_up _ _ _
theorem adelicBlockEmbed_rational_eq (γ : GL (Fin m) k) : uh (rat γ : G k m) = rat (up m.le_succ γ) := (map_up _ _ _).symm

theorem mul_comm_adelicBlockEmbed_localEmbed (c : St_cmp) {S : Finset (Pl k)} {g : G k (m + 1)} (hg : Ofs S g) {u : Pl k} (hu : u ∈ S)
    (x : GL (Fin m) (u.adicCompletion k)) : g * uh (finitePlaceEmbedding u x) = uh (finitePlaceEmbedding u x) * g := by
  refine (c k (m + 1)).ext _ _ ?_ fun w => ?_
  · rw [map_mul, map_mul, archComponent_adelicBlockEmbed_eq, ((c k m).jF u x).1, map_one, one_mul, mul_one]
  · rw [map_mul, map_mul, localComponent_adelicBlockEmbed_eq]
    by_cases hw : w = u
    · subst hw; rw [hg w hu, one_mul, mul_one]
    · rw [((c k m).jF u x).2.2 w hw, map_one, one_mul, mul_one]

theorem logDet_mul_eq_add₂ (l : AllIdeleLogNormProperties) (g h : G k m) : lnd (g * h) = lnd g + lnd h := by
  unfold lnd; rw [map_mul, (l k).mul]

theorem logDet_continuous (l : AllIdeleLogNormProperties) : Continuous (lnd : G k m → ℝ) := by
  unfold lnd
  refine (l k).cont.comp ?_
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · show Continuous fun g : G k m => g.val.det
    exact Units.continuous_val.matrix_det
  · show Continuous fun g : G k m => ((GeneralLinearGroup.det g)⁻¹ : (Ad k)ˣ).val
    have : (fun g : G k m => ((GeneralLinearGroup.det g)⁻¹ : (Ad k)ˣ).val) = fun g : G k m => (g⁻¹).val.det := by
      funext g; rw [← map_inv]; rfl
    rw [this]
    exact Units.continuous_coe_inv.matrix_det

theorem logDet_localEmbed_eq_log_norm_det (c : St_cmp) (l : AllIdeleLogNormProperties) (v : Pl k) (x : GL (Fin m) (v.adicCompletion k)) :
    lnd (finitePlaceEmbedding v x : G k m) = Real.log ‖x.val.det‖ := by
  unfold lnd
  rw [(l k).fin _ {v}]
  · rw [Finset.sum_singleton, map_det]
    show Real.log ‖(gv v (finitePlaceEmbedding v x)).val.det‖ = _
    rw [((c k m).jF v x).2.1]
  · rw [map_det]
    show (glInfiniteComponent (finitePlaceEmbedding v x)).val.det = 1
    rw [((c k m).jF v x).1]; simp
  · intro w hw
    rw [map_det]
    show ‖(gv w (finitePlaceEmbedding v x)).val.det‖ = 1
    rw [((c k m).jF v x).2.2 w (by simpa using hw)]; simp

theorem scalar_mul_comm₄ {R : Type} [CommRing R] (d : Rˣ) (g : GL (Fin m) R) : blockScalarDiagonal m d * g = g * blockScalarDiagonal m d := by
  have e : (blockScalarDiagonal m d : GL (Fin m) R).val = (d : R) • 1 := by
    show diagonal _ = _
    ext a b
    simp [diagonal_apply, one_apply, a.2]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, e]
  simp

theorem hecke_cen (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (φ : G k m → ℂ)
    (hK : ∀ κ ∈ KO v m, ∀ g, φ (g * finitePlaceEmbedding v κ) = φ g) (g : G k m) :
    hecke v (blockScalarDiagonal m ϖ) φ g = φ (g * finitePlaceEmbedding v (blockScalarDiagonal m ϖ)) := by
  have ho : MulAction.orbit (KO v m) ((blockScalarDiagonal m ϖ : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m) = {↑(blockScalarDiagonal m ϖ : GL (Fin m) (v.adicCompletion k))} := by
    ext x
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨κ, rfl⟩
      show ((κ.1 * blockScalarDiagonal m ϖ : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m) = _
      rw [← scalar_mul_comm₄]
      exact QuotientGroup.eq.mpr (by simpa using (KO v m).inv_mem κ.2)
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  unfold hecke
  rw [ho, finsum_mem_singleton]
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO v m) (blockScalarDiagonal m ϖ)
  rw [hκ, map_mul, ← mul_assoc, hK _ κ.2]

theorem hs_scale (e : ℕ → ℂ) (c : ℂ) (m : ℕ) (j : ℕ) : hs (fun i => c ^ i * e i) m j = c ^ j * hs e m j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simp [hs]
    | succ n =>
      rw [hs, hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [ih (n - i.val) (by omega)]
        have : c ^ (n + 1) = c ^ (i.val + 1) * c ^ (n - i.val) := by
          rw [← pow_add]; congr 1; have := i.2; omega
        rw [this]; ring
      · simp

theorem esymm_scale (β : Multiset ℂ) (c : ℂ) (i : ℕ) : (β.map (c * ·)).esymm i = c ^ i * β.esymm i := by
  rw [Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, ← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun t ht => ?_)
  rw [Function.comp_apply, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id',
    (Multiset.mem_powersetCard.mp ht).2]

theorem ds {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (U : ℕ → X → ℂ) (c : ℕ → ℝ)
    (hm : ∀ j, AEStronglyMeasurable (U j) μ) (hb : ∀ j, ∀ᵐ x ∂μ, ‖U j x‖ ≤ c j) (hc : Summable c) :
    Integrable (fun x => ∑' j, U j x) μ ∧ HasSum (fun j => ∫ x, U j x ∂μ) (∫ x, ∑' j, U j x ∂μ) := by
  have hall : ∀ᵐ x ∂μ, ∀ j, ‖U j x‖ ≤ c j := ae_all_iff.mpr hb
  have hsum : ∀ᵐ x ∂μ, Summable fun j => U j x := hall.mono fun x hx => Summable.of_norm_bounded hc hx
  refine ⟨Integrable.mono' (integrable_const (∑' j, c j)) ?_ (hall.mono fun x hx => tsum_of_norm_bounded hc.hasSum hx), ?_⟩
  · exact aestronglyMeasurable_of_tendsto_ae atTop (f := fun n x => ∑ j ∈ Finset.range n, U j x)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ fun j _ => hm j) (hsum.mono fun x h => h.hasSum.tendsto_sum_nat)
  · exact hasSum_integral_of_dominated_convergence (fun j _ => c j) hm hb (ae_of_all _ fun _ => hc) (integrable_const _)
      (hsum.mono fun x h => h.hasSum)

end GeneralLinearForms.Proofs₂.BandIdentityComparison
