import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.InertTestFunctions.Hecke
noncomputable section
namespace ArtinSoluble.X.OutI
open MeasureTheory Matrix ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx
open scoped Classical
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QL G) {N : ℕ}
open ArtinGaloisProofs.InertUnramifiedVector (act_mul act_mem_symmetricSpace₅ norm_σ conjMatrix_one₄ conjMatrix_mul₄ conjMatrix_inv isUnit_det_conjMatrix)
local notation "Mx" => Matrix (Fin N) (Fin N) (LocalCorrespondence.LF.K (QL.x Q))

def b0 (s : Mx) : ℂ := if Q.InLocalSymmetricSpace s ∧ ∀ i j, ‖s i j‖ ≤ 1 then 1 else 0

theorem act_one (s : Mx) : Q.act s 1 = s := by rw [QL.act, inv_one, conjMatrix_one₄, one_mul, mul_one]
theorem act_act (s : Mx) (g h : Q.x.G N) : Q.act (Q.act s g.val) h.val = Q.act s (g * h).val := (act_mul ..).symm
theorem act_inv (s : Mx) (g : Q.x.G N) : Q.act (Q.act s g.val) g⁻¹.val = s := by rw [← act_mul, g.mul_inv, act_one]
theorem mem_symmetricSpace_act_iff (s : Mx) (g : Q.x.G N) : Q.InLocalSymmetricSpace (Q.act s g.val) ↔ Q.InLocalSymmetricSpace s :=
  ⟨fun h => act_inv Q s g ▸ act_mem_symmetricSpace₅ Q _ _ (isUnits_det_units _) h, act_mem_symmetricSpace₅ Q _ _ (isUnits_det_units _)⟩
theorem Bd.bar {A : Mx} {r : ℝ} (h : Bd A r) : Bd (Q.entrywiseConjugate A) r := fun i j => (norm_σ Q _).trans_le (h i j)

theorem integralIndicator_eq_ite {s : Mx} (hs : Q.InLocalSymmetricSpace s) : b0 Q s = if IsPrincipalCongruent s 0 then 1 else 0 :=
  if_congr ⟨fun h => ⟨h.2, Bd.det_eq (x := Q.x) h.2 (Bd.bar Q h.2) hs, fun i j => by
    simpa using SymplecticTransfer.norm_sub_le_of_le_local (h.2 i j) (Bd.one (x := Q.x) i j)⟩, fun h => ⟨hs, h.1⟩⟩ rfl rfl

theorem b0_act (s : Mx) {g : Mx} (hg : Bd g 1) (hd : ‖g.det‖ = 1) : b0 Q (Q.act s g) = b0 Q s := by
  obtain ⟨g, rfl⟩ : IsUnit g := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun h => by simp [h] at hd)
  refine if_congr (ArtinGaloisProofs.InertUnramifiedVector.act_iff Q s g hg ?_) rfl rfl
  rw [coe_units_inv]
  exact hg.inv.mono (by rw [hd, inv_one])

theorem b0_cen (s : Mx) (z : Q.x.Kˣ) : b0 Q (Q.act s ((z : Q.x.K) • 1)) = b0 Q s := by
  have h : ((z : Q.x.K)⁻¹ • 1 : Mx) * ((z : Q.x.K) • 1) = 1 := by simp
  refine if_congr (and_congr (mem_symmetricSpace_act_iff Q s ⟨_, _, mul_eq_one_comm.1 h, h⟩) (forall₂_congr fun i j => ?_)) rfl rfl
  rw [QL.act, inv_eq_left_inv h, smul_one_eq_diagonal, smul_one_eq_diagonal, QL.entrywiseConjugate, diagonal_map (map_zero _),
    mul_diagonal, diagonal_mul, norm_mul, norm_σ, ← norm_mul, mul_right_comm, inv_mul_cancel₀ z.ne_zero, one_mul]

theorem b0_level {x : Q.x.G N} {a b c : ℕ} (h1 : Bd x.val ((Q.x.q : ℝ) ^ a)) (h2 : Bd x⁻¹.val ((Q.x.q : ℝ) ^ b))
    (hc : b + a ≤ c) (s : Mx) {g : Mx} (hg : IsPrincipalCongruent g c) : b0 Q (Q.act (Q.act s g) x.val) = b0 Q (Q.act s x.val) := by
  have hq := one_lt_q Q.x
  have e : g * x.val = x.val * (x⁻¹.val * g * x.val) := by rw [mul_assoc, x.mul_inv_cancel_left]
  rw [← act_mul, e, act_mul]
  refine b0_act Q _ (Bd.of_sub ?_) (by rw [det_units_conj', hg.2.1])
  have := (h2.mul (B := g - 1) hg.2.2).mul h1
  rw [mul_sub, sub_mul, mul_one, x.inv_mul] at this
  refine this.mono ?_
  rw [mul_right_comm, ← pow_add, _root_.zpow_neg, zpow_natCast]
  exact mul_inv_le_one_of_le₀ (pow_le_pow_right₀ hq.le hc) (by positivity)

theorem b0_supp {s : Mx} {x : Q.x.G N} (h : b0 Q (Q.act s x.val) ≠ 0) :
    Q.InLocalSymmetricSpace s ∧ ∃ u : Mx, Bd u 1 ∧ s = x.val * u * Q.entrywiseConjugate x⁻¹.val := by
  obtain ⟨h1, h2⟩ := (ite_ne_right_iff.1 h).1
  refine ⟨(mem_symmetricSpace_act_iff Q s x).1 h1, _, h2, (act_inv Q s x).symm.trans ?_⟩
  rw [QL.act, ← coe_units_inv, inv_inv]

def comb {ι : Type} [Fintype ι] (a : ι → ℂ) (x : ι → Q.x.G N) (s : Mx) : ℂ := ∑ i, a i * b0 Q (Q.act s (x i).val)

variable {ι : Type} [Fintype ι]
theorem inertLocalBounds_combination (a : ι → ℂ) {t : Q.x.G N} {g : ι → Q.x.G N} {τ e : ℕ} (h1 : Bd t.val ((Q.x.q : ℝ) ^ τ))
    (h2 : Bd t⁻¹.val ((Q.x.q : ℝ) ^ τ)) (hg : ∀ i, Bd (g i).val 1 ∧ ‖(g i).val.det‖⁻¹ ≤ (Q.x.q : ℝ) ^ e) :
    InertLocalBounds Q (comb Q a fun i => t * g i) (∑ i, ‖a i‖) (e + τ + τ) fun _ => ((Q.x.q : ℝ) ^ τ) ^ (2 * N) * (Q.x.q : ℝ) ^ e := by
  have hT : 1 ≤ (Q.x.q : ℝ) ^ τ := one_le_pow₀ (one_lt_q _).le
  have b1 : ∀ i, Bd (t * g i).val ((Q.x.q : ℝ) ^ τ) := fun i => (h1.mul (hg i).1).mono (mul_one _).le
  have b2 : ∀ i, Bd (t * g i)⁻¹.val ((Q.x.q : ℝ) ^ (e + τ)) := fun i => by
    rw [_root_.mul_inv_rev, Units.val_mul, coe_units_inv, pow_add]
    exact ((hg i).1.inv.mono (hg i).2).mul h2
  refine ⟨fun s => norm_sum_le_of_le _ fun i _ => ?_, fun s u hu => Finset.sum_congr rfl fun i _ => ?_,
    fun s hs => ?_, fun s hs r hr _ _ => ?_⟩
  · unfold b0; split_ifs <;> simp
  · rw [b0_level Q (b1 i) (b2 i) le_rfl s hu]
  all_goals
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    obtain ⟨hS, u, hu, rfl⟩ := b0_supp Q (right_ne_zero_of_mul hi)
  · exact ⟨hS, (((b1 i).mul hu).mul ((b2 i).bar Q)).mono (le_of_eq (by ring))⟩
  have hd := isUnits_det_units (g i)
  have key := Bd.minor (x := Q.x) (B := (Q.entrywiseConjugate t⁻¹.val).submatrix id fun j : Fin r => (⟨j.val, by omega⟩ : Fin N))
    (C := ((t * g i).val * u).submatrix (fun j : Fin r => (⟨N - r + j.val, by omega⟩ : Fin N)) id)
    (((hg i).1.bar Q).mono hT) (fun _ _ => h2.bar Q _ _) (fun _ _ => ((b1 i).mul hu _ _).trans (mul_one _).le)
    (by positivity) (isUnit_det_conjMatrix Q _ hd)
  have hn : ‖(Q.entrywiseConjugate (g i).val).det‖ = ‖(g i).val.det‖ := by rw [← norm_σ Q (g i).val.det, RingEquiv.map_det]; rfl
  beta_reduce
  rw [_root_.mul_inv_rev, Units.val_mul (g i)⁻¹, conjMatrix_mul₄, coe_units_inv (g i), conjMatrix_inv Q _ hd, ← mul_assoc]
  refine le_trans key (mul_le_mul (pow_le_pow_right₀ hT ?_) (hn ▸ (hg i).2) (by positivity) (by positivity))
  simp only [Fintype.card_fin]; omega

theorem comb_test {a : ι → ℂ} {x : ι → Q.x.G N} {B e y} (h : InertLocalBounds Q (comb Q a x) B e y) : Q.Test 1 (comb Q a x) := by
  refine ⟨fun s hs => by_contra fun l => hs (h.2.2.1 s l).1, ⟨_, eventually_congruent_one_nhds Q.x N e, h.2.1⟩, ?_, fun z s => ?_⟩
  · exact .of_support_subset_isCompact (isCompact_closedBall (0 : Q.x.K) ((Q.x.q : ℝ) ^ e)).matrix
      fun s hs i j => mem_closedBall_zero_iff.2 ((h.2.2.1 s hs).2 i j)
  · rw [MonoidHom.one_apply, Units.val_one, one_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← act_mul, show ((z : Q.x.K) • 1 : Mx) * (x i).val = (x i).val * ((z : Q.x.K) • 1) by simp, act_mul, b0_cen]

theorem b0_test : Q.Test 1 (b0 Q (N := N)) := by
  convert comb_test Q (inertLocalBounds_combination Q (N := N) (fun _ : Unit => 1) (t := 1) (g := fun _ => 1) (τ := 0) (e := 0)
    (Bd.one.mono (by simp)) (Bd.one.mono (by simp)) fun _ => ⟨Bd.one, by simp⟩)
  funext s
  simp [comb, act_one]

end ArtinSoluble.X.OutI
