import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.LevelsAndContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.RealScalarMatrix
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.SlabLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.CayleyRelation.DeterminantNorm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_cut
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.Proofs₂.SupportCuttingStep (kl_inv mul_bd add_bd)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def PrincipalCongruenceSubgroup₁₀ (B : St_base) (v : Pl k) (n : ℕ) (t : v.adicCompletion k) : Subgroup (GL (Fin n) (v.adicCompletion k)) where
  carrier := LocalZetaFunction.PrincipalCongruenceSubgroup₉ v n t
  one_mem' := ⟨(KO v n).one_mem, fun a b => by simp⟩
  inv_mem' := fun {x} h => ⟨(KO v n).inv_mem h.1, kl_inv (B.bas k) t x h⟩
  mul_mem' := fun {x y} hx hy => ⟨(KO v n).mul_mem hx.1 hy.1, fun a b => by
    have e : (x * y).val - 1 = (x.val - 1) * y.val + (y.val - 1) := by rw [Units.val_mul]; noncomm_ring
    rw [e, Matrix.add_apply]
    refine add_bd _ _ _ ?_ (hy.2 a b)
    have := mul_bd (x.val - 1) y.val ‖t‖ 1 (norm_nonneg _) zero_le_one hx.2 (fun a b => (((B.cmp k n).ko v y).1 hy.1 a b).1) a b
    simpa using this⟩

theorem unipotent_mul_mem_unipotentSaturation_iff {R : Type} [CommRing R] (M : MatApi R n) (Ω : Set (GL (Fin n) R)) {y : GL (Fin n) R} (hy : Uni y) (g) : y * g ∈ UnipotentSaturation₂ Ω ↔ g ∈ UnipotentSaturation₂ Ω := by
  have um : ∀ a b : GL (Fin n) R, Uni a → Uni b → Uni (a * b) := fun a b ha hb =>
    (M.z0 _).1.2 ((M.qs 0).2.1 _ _ ((M.z0 _).1.1 ha) ((M.z0 _).1.1 hb))
  have ui : Uni y⁻¹ := (M.z0 _).1.2 ((M.qs 0).2.2 _ ((M.z0 _).1.1 hy))
  constructor
  · rintro ⟨z, hz, h⟩; exact ⟨z * y, um _ _ hz hy, by rwa [mul_assoc]⟩
  · rintro ⟨z, hz, h⟩; exact ⟨z * y⁻¹, um _ _ hz ui, by rwa [mul_assoc, inv_mul_cancel_left]⟩

theorem uni_inv {R : Type} [CommRing R] (M : MatApi R n) {y : GL (Fin n) R} (hy : Uni y) : Uni y⁻¹ := (M.z0 _).1.2 ((M.qs 0).2.2 _ ((M.z0 _).1.1 hy))
theorem uni_mul {R : Type} [CommRing R] (M : MatApi R n) {a b : GL (Fin n) R} (ha : Uni a) (hb : Uni b) : Uni (a * b) :=
  (M.z0 _).1.2 ((M.qs 0).2.1 _ _ ((M.z0 _).1.1 ha) ((M.z0 _).1.1 hb))
theorem uni_one {R : Type} [CommRing R] : Uni (1 : GL (Fin n) R) := fun a b _ => by simp [Matrix.one_apply]
theorem uni_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {y : GL (Fin n) R} (hy : Uni y) : Uni (GeneralLinearGroup.map f y) := by
  intro i j hij
  show f (y.val i j) = _
  rw [hy i j hij]; split_ifs <;> simp
theorem unipotent_localComponent₆ (v : Pl k) {y : G k n} (hy : Uni y) : Uni (gv v y) := uni_map _ hy
theorem uni_rat {y : GL (Fin n) k} (hy : Uni y) : Uni (rat y : G k n) := uni_map _ hy

theorem mul_congruence_mem_unipotentSaturation_iff (B : St_base) {v : Pl k} {t : v.adicCompletion k} {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ LocalZetaFunction.PrincipalCongruenceSubgroup₉ v n t) (g) :
    g * κ ∈ UnipotentSaturation₂ (LocalZetaFunction.PrincipalCongruenceSubgroup₉ v n t) ↔ g ∈ UnipotentSaturation₂ (LocalZetaFunction.PrincipalCongruenceSubgroup₉ v n t) := by
  constructor
  · rintro ⟨z, hz, h⟩
    refine ⟨z, hz, ?_⟩
    have := (PrincipalCongruenceSubgroup₁₀ B v n t).mul_mem h ((PrincipalCongruenceSubgroup₁₀ B v n t).inv_mem hκ)
    rwa [← mul_assoc, mul_inv_cancel_right] at this
  · rintro ⟨z, hz, h⟩
    exact ⟨z, hz, by rw [← mul_assoc]; exact (PrincipalCongruenceSubgroup₁₀ B v n t).mul_mem h hκ⟩

theorem kl_nhd (B : St_base) (v : Pl k) {t : v.adicCompletion k} (ht : t ≠ 0) : {y : G k n | gv v y ∈ LocalZetaFunction.PrincipalCongruenceSubgroup₉ v n t} ∈ 𝓝 (1 : G k n) := by
  have := ((B.cmp k n).cont.2.2 v).tendsto 1
  rw [map_one] at this
  exact this (GeneralLinearForms.Proofs₂.BigCellSupportInduction.kl_nhd (B.bas k) t ht)

theorem chi_lc (B : St_base) (v : Pl k) {t : v.adicCompletion k} (ht : t ≠ 0) : IsLocallyConstant fun g : G k n => gv v g ∈ UnipotentSaturation₂ (LocalZetaFunction.PrincipalCongruenceSubgroup₉ v n t) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
  have c : Tendsto (fun x : G k n => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
    have := (continuous_const_mul g⁻¹).tendsto g
    rwa [inv_mul_cancel] at this
  filter_upwards [c (kl_nhd B v ht)] with x hx
  have := mul_congruence_mem_unipotentSaturation_iff B hx (gv v g)
  rw [← map_mul, mul_inv_cancel_left] at this
  exact propext this

theorem cut_cont (B : St_base) (v : Pl k) {t : v.adicCompletion k} (ht : t ≠ 0) {A : G k n → ℂ} (hA : Continuous A) : Continuous (unipotentSaturationCutoff v t A) := by
  have e : unipotentSaturationCutoff v t A = fun g => (if gv v g ∈ UnipotentSaturation₂ (LocalZetaFunction.PrincipalCongruenceSubgroup₉ v n t) then (1 : ℂ) else 0) * A g := by
    funext g; unfold unipotentSaturationCutoff; split_ifs <;> simp
  rw [e]
  exact ((chi_lc B v ht).comp fun p : Prop => if p then (1 : ℂ) else 0).continuous.mul hA

theorem ne_norm (B : St_base) {A : G k n → ℂ} (h : ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 A) {y : G k n} (hy : Uni y) (g) : ‖A (y * g)‖ = ‖A g‖ := by
  rw [h y g hy, norm_mul, (B.psi k).2.1, one_mul]

theorem ne_invQ (B : St_base) {A : G k n → ℂ} (h : ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 A) : IsInvariantRationalUnipotentFromRow 0 A := by
  intro γ g hγ
  have hu : Uni γ := ((B.mat k n).z0 _).1.2 hγ
  have : sup 0 (rat γ : G k n) = algebraMap k (Ad k) (sup 0 γ) := (((B.mat k n).map _ (algebraMap k (Ad k))).2.2.2 γ).2.1 0
  rw [h _ _ (uni_rat hu), this, ← map_mul, (B.psi k).2.2.2.1, one_mul]

theorem logNormDet_unipotent_mul₅ (B : St_base) {y : G k n} (hy : Uni y) (g) : lnd (y * g) = lnd g := by
  rw [(B.om k n).lnd.2.1]
  unfold lnd
  rw [((B.mat _ n).z0 y).2.2.2.2.2.2 hy, GeneralLinearForms.Proofs₂.CentralAverage.logNorm_one₂ (B.ln k), zero_add]

theorem logNormDet_mul_finiteEmbedding_integralGL (B : St_base) {v : Pl k} {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) (g : G k n) : lnd (g * finitePlaceEmbedding v κ) = lnd g := by
  rw [(B.om k n).lnd.2.1, GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.logNormDet_finEmbed_eq_zero (B.cmp k n) (B.ln k) v κ (GeneralLinearForms.Proofs₂.CayleyDeterminantNorm.norm_det_eq_one_of_mem_maximalCompact₅ hκ), add_zero]

theorem bd_of (B : St_base) {A : G k n → ℂ} (hc : Continuous A) (h : ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 A) (hn : HasCompactSupportModUnipotent A) : ∃ C, ∀ g, ‖A g‖ ≤ C := by
  obtain ⟨Ω, hΩ, hA⟩ := hn
  obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, fun g => ?_⟩
  by_cases h0 : A g = 0
  · simp [h0]
  · obtain ⟨y, hy, hg⟩ := hA g h0
    rw [← ne_norm B h hy]; exact (hC _ hg).trans (le_max_left _ _)

theorem ex_small (B : St_base) (v : Pl k) (r : ℝ) (hr : 0 < r) : ∃ t : v.adicCompletion k, t ≠ 0 ∧ ‖t‖ < r := by
  obtain ⟨x, hx⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective k v (WithZero.exp (-1 : ℤ))
  have h0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact WithZero.exp_ne_zero hx.symm
  have h1 : ‖x‖ < 1 := by
    rw [← not_le]; intro h
    have := (((B.bas k).nrm v 1).2.2 x).1.1 (by simpa using h)
    rw [hx, map_one, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    omega
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr h1
  exact ⟨x ^ N, pow_ne_zero _ h0, by rwa [norm_pow]⟩

end GeneralLinearForms.Proofs₂.PoincareParseval_cut
