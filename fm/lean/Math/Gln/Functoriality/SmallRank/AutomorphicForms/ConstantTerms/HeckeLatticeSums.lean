import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.PureTensors
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Lattices.HeckeHeights.DedekindIndices
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GrowthAndConstantTerms
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem hecke_sum {v : Pl F} {η : GL (Fin n) (Fv F v) → ℂ} (hη : IsHecke v η) :
    ∃ T : Finset (GL (Fin n) (Fv F v)), (∀ b, η b ≠ 0 → ∃ t ∈ T, t⁻¹ * b ∈ IntegralGLSubgroup v (Fin n)) ∧
      (∀ t ∈ T, ∀ t' ∈ T, t⁻¹ * t' ∈ IntegralGLSubgroup v (Fin n) → t = t') ∧
      ∀ f : GL (Fin n) (Fv F v) → ℂ, (∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), f (g * k) = f g) →
        ∫ g, η g * f g ∂normalizedHaar _ (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv F v))) = ∑ t ∈ T, η t * f t := by
  have hB : IsCompact (tsupport η * (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv F v)))) :=
    hη.1.isCompact.mul integralGLSubgroup_compact
  have hJ : ∀ b ∈ tsupport η * (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv F v))), ∀ j ∈ IntegralGLSubgroup v (Fin n),
      b * j ∈ tsupport η * (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv F v))) := by
    rintro _ ⟨x, hx, k, hk, rfl⟩ j hj
    exact ⟨x, hx, k * j, mul_mem hk hj, (mul_assoc _ _ _).symm⟩
  have hm : ∀ b, η b ≠ 0 → b ∈ tsupport η * (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv F v))) :=
    fun b hb => ⟨b, subset_tsupport _ hb, 1, one_mem _, mul_one _⟩
  obtain ⟨T, h1, h2, h3⟩ := exists_coset_reps integralGLSubgroup_open hB hJ
  refine ⟨T, fun b hb => h2 b (hm b hb), h3, fun f hf => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := tsupport η * (IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (Fv F v))))
    (fun x hx => by rw [not_not.1 (mt (hm x) hx), zero_mul]),
    setIntegral_of_reps _ integralGLSubgroup_open (by rw [haarGL_K]; simp) hJ h1 h2 h3
      (fun b _ j hj => by rw [(hη.2 j hj b).2, hf b j hj])]
  simp [Measure.real, haarGL_K]

variable [IsTotallyReal F] {S0 : Finset (Pl F)}
theorem modGrowth_add [NeZero n] {f g : AdelicGL F S0 (Fin n) → ℂ} (hf : ModGrowth f) (hg : ModGrowth g) :
    ModGrowth (f + g) := by
  obtain ⟨C, A, h⟩ := hf
  obtain ⟨C', A', h'⟩ := hg
  set c : ℝ := ((Fintype.card (Fin n) : ℝ)⁻¹) ^ Fintype.card (InfinitePlace F)
  have c0 : 0 < c := by
    have : (0 : ℝ) < Fintype.card (Fin n) := by exact_mod_cast Fintype.card_pos
    positivity
  have key : ∀ (A B : ℝ), A ≤ B → ∀ a : AdelicGL F S0 (Fin n), adelicHeightGL a ^ A ≤ c ^ (A - B) * adelicHeightGL a ^ B := by
    intro A B hAB a
    have := Real.rpow_le_rpow_of_nonpos c0 (inv_card_pow_le_adelicHeightGL a) (sub_nonpos.2 hAB)
    calc adelicHeightGL a ^ A = adelicHeightGL a ^ (A - B) * adelicHeightGL a ^ B := by
          rw [← Real.rpow_add (adelicHeightGL_pos a)]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (adelicHeightGL_pos a).le _)
  refine ⟨|C| * c ^ (A - max A A') + |C'| * c ^ (A' - max A A'), max A A', fun a => ?_⟩
  have p := fun x => Real.rpow_nonneg (adelicHeightGL_pos a).le x
  have e1 := mul_le_mul (le_abs_self C) (key A _ (le_max_left A A') a) (p _) (abs_nonneg _)
  have e2 := mul_le_mul (le_abs_self C') (key A' _ (le_max_right A A') a) (p _) (abs_nonneg _)
  have := norm_add_le (f a) (g a)
  rw [Pi.add_apply]
  nlinarith [h a, h' a]

theorem familyModerateGrowth_of_sphericalModerateGrowth (hn : 1 ≤ n) (e7 : StandardModuleWhittakerExistence F n) (h52 : SphericalModerateGrowth F S0 n) : FamilyModerateGrowth F S0 n := by
  intro b0 ψ φ Ψ hΨ ξ hξ
  have : NeZero n := ⟨by omega⟩
  refine Datum.Pif_ind (p := fun ξ => ModGrowth (Ψ ξ)) (fun W hW => ?_) ⟨0, 0, by simp⟩
    (fun x _ y _ hx hy => by rw [map_add]; exact modGrowth_add hx hy)
    (fun c x _ ⟨C, A, h⟩ => ⟨‖c‖ * C, A, fun a => by
      rw [map_smul, Pi.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h a) (norm_nonneg _)⟩) hξ
  obtain ⟨v, -, ⟨hs, hu⟩, -⟩ := exists_two_places_distinct_residue_char (hW.2.and φ.unr)
  obtain ⟨W0, -, -, -, -, hl, -⟩ := (e7 v.1 (ψ.loc v) (φ.fam v) (φ.z v) (ψ.loc_cont v) (ψ.ne v)).2 hu
    (φ.lang v)
  obtain ⟨h1, h2, h3⟩ := hΨ.1 _ hW.mem
  have h4 : ∀ g a, Ψ (whittakerEulerProduct W) (a * (1, localToFiniteAdelicGL₂ v g)) = Ψ (tensorExtendAtPlace W v (rt g (W v))) a := fun g a => by
    rw [← rightTranslate_embP_extL, tensorExtendAtPlace_self hW.2, h3]; rfl
  refine h52 v _ h1 h2 (fun k hk => funext fun a => ?_) fun η hη => ?_
  · change Ψ (whittakerEulerProduct W) (a * (1, localToFiniteAdelicGL₂ v k)) = _
    rw [h4, hs.2 k hk, tensorExtendAtPlace_self hW.2]
  obtain ⟨T, -, -, hT⟩ := hecke_sum hη
  have hK : ∀ g, ∀ k ∈ IntegralGLSubgroup v.1 (Fin n), rt (g * k) (W v) = rt g (W v) := fun g k hk => by
    rw [rightTranslate_mul₂, hs.2 k hk]
  set W' : GL (Fin n) (Fv F v.1) → ℂ := ∑ t ∈ T, η t • rt t (W v) with hW'
  have e : ∀ x, W' x = ∫ g, η g * W v (x * g)
      ∂normalizedHaar _ (IntegralGLSubgroup v.1 (Fin n) : Set (GL (Fin n) (Fv F v.1))) := fun x => by
    rw [hT (fun g => W v (x * g)) fun g k hk => congrFun (hK g k hk) x, hW']
    simp [rt]
  obtain ⟨c, hc⟩ := hl W' (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
    (Fam.rInv_whittakerModel _ _ _ _ (hW.1 v))) fun k hk => funext fun x => by
      change W' (x * k) = _
      rw [e, e, ← integral_mul_left_eq_self (fun g => η g * W v (x * g)) k]
      simp only [(hη.2 k hk _).1, mul_assoc]
  obtain ⟨c', hc'⟩ := hl (W v) (hW.1 v) hs.2
  have c0 : c' ≠ 0 := by
    rintro rfl
    have := hs.1
    rw [hc'] at this; simp at this
  refine ⟨c / c', fun a => ?_⟩
  have e2 : W' = (c / c') • W v := by rw [hc, hc', smul_smul, div_mul_cancel₀ _ c0]
  simp only [h4]
  rw [hT (fun g => Ψ (tensorExtendAtPlace W v (rt g (W v))) a) fun g k hk => by rw [hK g k hk],
    ← tensorExtendAtPlace_self hW.2 v, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul, ← map_smul, ← e2, hW']
  simp
end SymplecticTransfer.GrowthAndConstantTerms
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GrowthAndConstantTerms
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
abbrev LocalGLFamily (F : Type) [Field F] [NumberField F] (n : ℕ) := (v : Pl F) → GL (Fin n) (Fv F v)
theorem norm_vecMul_le_norm_mul_matrixNorm {v : Pl F} (z : Fin n → Fv F v) (A : Matrix (Fin n) (Fin n) (Fv F v)) :
    ‖z ᵥ* A‖ ≤ ‖z‖ * matrixEntrySupNorm A := by
  have p := mul_nonneg (norm_nonneg z) (mnorm_nonneg' A)
  refine (pi_norm_le_iff_of_nonneg p).2 fun j => norm_sum_le_of_le_local _ _ p fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_le_pi_norm z i) (le_mnorm A i j) (norm_nonneg _) (norm_nonneg _)
theorem norm_vecMul_le_of_integral₂ {v : Pl F} {z : Fin n → Fv F v} {A : Matrix (Fin n) (Fin n) (Fv F v)} {r : ℝ}
    (hz : ‖z‖ ≤ r) (hA : IsIntegralMatrix₃ v A) : ‖z ᵥ* A‖ ≤ r :=
  (norm_vecMul_le_norm_mul_matrixNorm z A).trans ((mul_le_of_le_one_right (norm_nonneg _) (integralMatrix_iff_mnorm_le_one.1 hA)).trans hz)
theorem vadd_le {v : Pl F} {z z' : Fin n → Fv F v} {r : ℝ} (h : ‖z‖ ≤ r) (h' : ‖z'‖ ≤ r) :
    ‖z + z'‖ ≤ r := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')
theorem vsub_le {v : Pl F} {z z' : Fin n → Fv F v} {r : ℝ} (h : ‖z‖ ≤ r) (h' : ‖z'‖ ≤ r) :
    ‖z - z'‖ ≤ r := by rw [sub_eq_add_neg]; exact vadd_le h (by rwa [norm_neg])
def ev {v : Pl F} (g : GL (Fin n) (Fv F v)) : (Fin n → F) →+ (Fin n → Fv F v) where
  toFun x := (toV v ∘ x) ᵥ* g.val
  map_zero' := by rw [show (toV v ∘ (0 : Fin n → F)) = 0 from funext fun _ => map_zero _, zero_vecMul]
  map_add' x y := by
    rw [show toV v ∘ (x + y) = toV v ∘ x + toV v ∘ y from funext fun _ => map_add _ _ _, add_vecMul]
theorem ev_smul {v : Pl F} (g : GL (Fin n) (Fv F v)) (c : F) (x : Fin n → F) :
    ev g (c • x) = toV v c • ev g x := by
  change (toV v ∘ (c • x)) ᵥ* g.val = _
  rw [show toV v ∘ (c • x) = toV v c • (toV v ∘ x) from funext fun _ => map_mul _ _ _, smul_vecMul]
  rfl
theorem localEval_smul_ringOfIntegers {v : Pl F} (g : GL (Fin n) (Fv F v)) (c : 𝓞 F) (x : Fin n → F) :
    ev g (c • x) = toV v (c : F) • ev g x := ev_smul g c x
theorem ev_mul {v : Pl F} (g h : GL (Fin n) (Fv F v)) (x : Fin n → F) :
    ev (g * h) x = ev g x ᵥ* h.val := (vecMul_vecMul (toV v ∘ x) g.val h.val).symm
theorem ev_rat {v : Pl F} (γ : GL (Fin n) F) (g : GL (Fin n) (Fv F v)) (x : Fin n → F) :
    ev (GeneralLinearGroup.map (toV v) γ * g) x = ev g (x ᵥ* γ.val) := by
  rw [ev_mul]
  exact congrArg (· ᵥ* g.val) (funext fun i => ((toV v).map_vecMul γ.val x i).symm)
def Lat (b : LocalGLFamily F n) : Submodule (𝓞 F) (Fin n → F) where
  carrier := {x | ∀ v, ‖ev (b v) x‖ ≤ 1}
  add_mem' h h' v := by rw [map_add]; exact vadd_le (h v) (h' v)
  zero_mem' v := by simp
  smul_mem' c x h v := by
    rw [localEval_smul_ringOfIntegers, norm_smul]; exact mul_le_one₀ (norm_toCompletion_integer_le_one c) (norm_nonneg _) (h v)
theorem mem_Lat {b : LocalGLFamily F n} {x} : x ∈ Lat b ↔ ∀ v, ‖ev (b v) x‖ ≤ 1 := Iff.rfl
open Classical in
def upd (b : LocalGLFamily F n) (v : Pl F) (y : GL (Fin n) (Fv F v)) : LocalGLFamily F n :=
  Function.update b v (b v * y)
theorem mem_lattice_update_iff {b : LocalGLFamily F n} {v : Pl F} {y : GL (Fin n) (Fv F v)} {x} : x ∈ Lat (upd b v y) ↔
    ‖ev (b v) x ᵥ* y.val‖ ≤ 1 ∧ ∀ v' ≠ v, ‖ev (b v') x‖ ≤ 1 := by
  classical
  rw [mem_Lat, ← ev_mul, upd]
  exact Function.forall_update_iff b fun v' g => ‖ev g x‖ ≤ 1
def Bd (b : LocalGLFamily F n) (M : ℕ) : Prop := 0 < M ∧ ∀ v, ‖(M : Fv F v)‖ * hl (b v) ≤ 1
theorem Bd.ev_le {b b' : LocalGLFamily F n} {M : ℕ} {v : Pl F} (h : ‖(M : Fv F v)‖ * hl ((b v)⁻¹ * b' v) ≤ 1)
    {x} (hx : ‖ev (b v) x‖ ≤ 1) : ‖ev (b' v) (M • x)‖ ≤ 1 := by
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (Fv F v), norm_smul, ← mul_inv_cancel_left (b v) (b' v),
    ev_mul]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_vecMul_le_norm_mul_matrixNorm _ _).trans ?_) (norm_nonneg _)) h
  exact (mul_le_of_le_one_left (mnorm_nonneg' _) hx).trans (le_max_left _ _)
theorem Bd.of_one {b : LocalGLFamily F n} {M : ℕ} (h : Bd b M) {x} (hx : x ∈ Lat (1 : LocalGLFamily F n)) :
    M • x ∈ Lat b := fun v => Bd.ev_le (b := 1) (by simpa using h.2 v) (hx v)
theorem Bd.to_one {b : LocalGLFamily F n} {M : ℕ} (h : Bd b M) {x} (hx : x ∈ Lat b) :
    M • x ∈ Lat (1 : LocalGLFamily F n) := fun v => Bd.ev_le (b := b) (by simpa [glHeight_inv] using h.2 v) (hx v)
variable [IsTotallyReal F] {b : LocalGLFamily F n} {M : ℕ} {v : Pl F}
theorem Bd.approx (h : Bd b M) (z : Fin n → Fv F v) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, ‖ev (b v) x - z‖ ≤ ε ∧ ∀ v' ≠ v, ‖ev (b v') x‖ ≤ 1 := by
  have M0 : (M : Fv F v) ≠ 0 := by exact_mod_cast h.1.ne'
  set y := (M : Fv F v)⁻¹ • (z ᵥ* ((b v)⁻¹).val)
  have : ∀ i, ∃ q : F, ‖toV v q - y i‖ ≤ ε ∧ ∀ v' ≠ v, ‖toV v' q‖ ≤ 1 := fun i => by
    classical
    obtain ⟨q, h1, -, h2⟩ := strong_approx (S0 := {v})
      (fun w => Function.update (β := fun v => Fv F v) 0 v (y i) w.1) 0 ∅ hε
    refine ⟨q, by simpa using h1 ⟨v, Finset.mem_singleton_self v⟩, fun v' hv => ?_⟩
    simpa using h2 ⟨v', by simpa using hv⟩
  choose q h1 h2 using this
  refine ⟨M • q, ?_, fun v' hv => Bd.ev_le (b := 1) (by simpa using h.2 v') ?_⟩
  · have e : ev (b v) (M • q) - z = (M : Fv F v) • ((toV v ∘ q - y) ᵥ* (b v).val) := by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (Fv F v), sub_vecMul, smul_sub, smul_vecMul,
        smul_inv_smul₀ M0, vecMul_vecMul, Units.inv_mul, vecMul_one]; rfl
    have l : ‖toV v ∘ q - y‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε.le).2 h1
    rw [e, norm_smul]
    calc _ ≤ ‖(M : Fv F v)‖ * (ε * hl (b v)) := mul_le_mul_of_nonneg_left ((norm_vecMul_le_norm_mul_matrixNorm _ _).trans
          (mul_le_mul l (le_max_left _ _) (mnorm_nonneg' _) hε.le)) (norm_nonneg _)
      _ ≤ ε := by nlinarith [h.2 v]
  · change ‖(toV v' ∘ q) ᵥ* (1 : Matrix _ _ _)‖ ≤ 1
    rw [vecMul_one]; exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => h2 i v' hv
theorem Bd.approx' (h : Bd b M) {z : Fin n → Fv F v} (hz : ‖z‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Lat b, ‖ev (b v) x - z‖ ≤ ε := by
  obtain ⟨x, h1, h2⟩ := h.approx z (lt_min hε one_pos)
  refine ⟨x, fun v' => ?_, h1.trans (min_le_left _ _)⟩
  by_cases e : v' = v
  · subst e; simpa using vadd_le (h1.trans (min_le_right _ _)) hz
  · exact h2 v' e
theorem Bd.lattice_le_update_iff_integral (h : Bd b M) {y : GL (Fin n) (Fv F v)} : Lat b ≤ Lat (upd b v y) ↔ IsIntegralMatrix₃ v y.val := by
  refine ⟨fun H i j => ?_, fun H x hx => mem_lattice_update_iff.2 ⟨norm_vecMul_le_of_integral₂ (hx v) H, fun v' _ => hx v'⟩⟩
  have p := mnorm_nonneg' y.val
  obtain ⟨x, hx, h1⟩ := h.approx' (v := v) (z := Pi.single i 1) (by simp [Pi.norm_single])
    (ε := (matrixEntrySupNorm y.val + 1)⁻¹) (by positivity)
  have h2 : ‖(ev (b v) x - Pi.single i 1) ᵥ* y.val‖ ≤ 1 := (norm_vecMul_le_norm_mul_matrixNorm _ _).trans <|
    (mul_le_mul_of_nonneg_right h1 p).trans (by rw [inv_mul_le_iff₀ (by positivity)]; linarith)
  have h3 := vsub_le (mem_lattice_update_iff.1 (H hx)).1 h2
  rw [← sub_vecMul, sub_sub_cancel, single_one_vecMul] at h3
  exact (norm_le_pi_norm _ j).trans h3
def sc (n : ℕ) (v : Pl F) : GL (Fin n) (Fv F v) := GeneralLinearGroup.scalar _ (unif v)
theorem sc_comm (g : GL (Fin n) (Fv F v)) : sc n v * g = g * sc n v :=
  Units.ext ((scalar_commute (unif v).val (fun _ => mul_comm _ _) g.val).eq)
theorem vecMul_scalar_uniformizer (z : Fin n → Fv F v) : z ᵥ* (sc n v).val = (unif v).val • z := by
  ext i; simp [sc, vecMul_diagonal, mul_comm]
theorem vecMul_scalar_uniformizer_inv (z : Fin n → Fv F v) : z ᵥ* ((sc n v)⁻¹).val = ((unif v).val)⁻¹ • z := by
  rw [eq_inv_smul_iff₀ (unif v).ne_zero, ← vecMul_scalar_uniformizer, vecMul_vecMul, Units.inv_mul, vecMul_one]
theorem mem_lattice_update_scalar_inv_iff {x} : x ∈ Lat (upd b v (sc n v)⁻¹) ↔ x ∈ Lat b ∧ ‖ev (b v) x‖ ≤ (qv v)⁻¹ := by
  rw [mem_lattice_update_iff, vecMul_scalar_uniformizer_inv, norm_smul, norm_inv, norm_unif, inv_mul_le_iff₀ (inv_residueCard_pos₂ v), mul_one]
  refine ⟨fun h => ⟨fun v' => ?_, h.1⟩, fun h => ⟨h.2, fun v' _ => h.1 v'⟩⟩
  by_cases e : v' = v
  · subst e; exact h.1.trans (inv_residueCard_lt_one₂ _).le
  · exact h.2 v' e
theorem idealInv_lattice_update_le : CellEstimates.ExpPolynomialsAndLatticeHeights.idealInverseSubmodule v.asIdeal (Lat (upd b v (sc n v)⁻¹)) ≤ Lat b := by
  intro x hx v'
  by_cases e : v' = v
  · subst e
    have u1 : ‖(unif v').val‖ ≤ 1 := (norm_unif v').trans_le (inv_residueCard_lt_one₂ _).le
    obtain ⟨a, ha⟩ := exists_int_approx u1 (inv_residueCard_pos₂ v')
    have na : ‖toV v' (a : F)‖ = (qv v')⁻¹ := by
      rw [← norm_unif] at ha ⊢
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (unif v').val)
        (y := -((unif v').val - toV v' (a : F))) (by rw [norm_neg]; exact ha.ne')
      rw [norm_neg, max_eq_left ha.le] at this
      simpa using this
    have := (mem_lattice_update_scalar_inv_iff.1 (hx a ((norm_toCompletion_lt_one_iff₂ a).1 (na.trans_lt (inv_residueCard_lt_one₂ _))))).2
    rw [localEval_smul_ringOfIntegers, norm_smul, na] at this
    exact (mul_le_iff_le_one_right (inv_residueCard_pos₂ v')).1 this
  · have : ¬ v.asIdeal ≤ v'.asIdeal := fun h =>
      e (HeightOneSpectrum.ext (v.isMaximal.eq_of_le v'.isPrime.ne_top h).symm)
    obtain ⟨a, ha, ha'⟩ := SetLike.not_le_iff_exists.1 this
    have na : ‖toV v' (a : F)‖ = 1 :=
      le_antisymm (norm_toCompletion_integer_le_one a) (not_lt.1 (mt (norm_toCompletion_lt_one_iff₂ a).1 ha'))
    have := (mem_lattice_update_scalar_inv_iff.1 (hx a ha)).1 v'
    rwa [localEval_smul_ringOfIntegers, norm_smul, na, one_mul] at this
theorem smul_Lat (b : LocalGLFamily F n) (v : Pl F) : v.asIdeal • Lat b = Lat (upd b v (sc n v)⁻¹) := by
  refine le_antisymm (Submodule.smul_le.2 fun c hc x hx => mem_lattice_update_scalar_inv_iff.2
    ⟨Submodule.smul_mem _ _ hx, ?_⟩) ?_
  · rw [localEval_smul_ringOfIntegers, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hx v)).trans
      ((norm_lt_one_iff _).1 ((norm_toCompletion_lt_one_iff₂ c).2 hc))
  rw [← CellEstimates.ExpPolynomialsAndLatticeHeights.smul_idealInv_submodule F v.ne_bot (Lat (upd b v (sc n v)⁻¹))]
  exact Submodule.smul_mono le_rfl idealInv_lattice_update_le
theorem idealInv_smul_lattice_le : CellEstimates.ExpPolynomialsAndLatticeHeights.idealInverseSubmodule v.asIdeal (v.asIdeal • Lat b) ≤ Lat b := smul_Lat b v ▸ idealInv_lattice_update_le
end SymplecticTransfer.GrowthAndConstantTerms
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GrowthAndConstantTerms
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {b : LocalGLFamily F n} {M : ℕ} {v : Pl F} [IsTotallyReal F]
theorem update_update_mul (y y' : GL (Fin n) (Fv F v)) : upd (upd b v y) v y' = upd b v (y * y') := by
  simp [upd, mul_assoc]
theorem familyUpdate_one : upd b v 1 = b := by simp [upd]
theorem norm_nat_le (v : Pl F) (m : ℕ) : ‖(m : Fv F v)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ m
theorem exists_nat_eq_localHeight [NeZero n] (g : GL (Fin n) (Fv F v)) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) = hl g ∧ ‖(m : Fv F v)‖ * hl g ≤ 1 := by
  have key : ∀ A : Matrix (Fin n) (Fin n) (Fv F v), 1 ≤ matrixEntrySupNorm A → ∃ k : ℕ, matrixEntrySupNorm A = qv v ^ k := by
    intro A hA
    obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ (fun p : Fin n × Fin n => ‖A p.1 p.2‖)
      Finset.univ_nonempty
    have e : matrixEntrySupNorm A = ‖A p.1 p.2‖ := le_antisymm ((mnorm_le_iff (norm_nonneg _)).2 fun i j =>
      hp (i, j) (Finset.mem_univ _)) (le_mnorm _ _ _)
    obtain ⟨k, hk⟩ := exists_norm_zpow (x := A p.1 p.2) (by rintro h; rw [e, h] at hA; norm_num at hA)
    rw [e, hk] at hA ⊢
    lift k to ℕ using (one_le_zpow_iff_right₀ (one_lt_residueCard₇ v)).1 hA
    exact ⟨k, zpow_natCast _ _⟩
  have : ∃ k : ℕ, hl g = qv v ^ k := by
    have := one_le_localHeightGL g
    unfold hl at this ⊢
    rcases max_choice (matrixEntrySupNorm g.val) (matrixEntrySupNorm (g⁻¹).val) with h | h <;> rw [h] at this ⊢ <;>
      exact key _ this
  obtain ⟨k, hk⟩ := this
  have q0 := residueCard_pos₃ v
  have q1 : ‖(Ideal.absNorm v.asIdeal : Fv F v)‖ ≤ (qv v)⁻¹ := by
    simpa using (norm_lt_one_iff _).1 ((norm_toCompletion_lt_one_iff₂ _).2 (Ideal.absNorm_mem v.asIdeal))
  refine ⟨Ideal.absNorm v.asIdeal ^ k, pow_pos (by unfold qv at q0; exact_mod_cast q0) _,
    by rw [hk, Nat.cast_pow]; rfl, ?_⟩
  rw [hk, Nat.cast_pow, norm_pow, ← mul_pow]
  exact pow_le_one₀ (by positivity) ((mul_le_mul_of_nonneg_right q1 q0.le).trans_eq
    (inv_mul_cancel₀ q0.ne'))
theorem Bd.upd [NeZero n] (h : Bd b M) (y : GL (Fin n) (Fv F v)) : ∃ M', Bd (upd b v y) M' := by
  classical
  obtain ⟨m, m0, -, hm⟩ := exists_nat_eq_localHeight y
  refine ⟨M * m, mul_pos h.1 m0, fun v' => ?_⟩
  rw [Nat.cast_mul, norm_mul]
  by_cases e : v' = v
  · subst e
    rw [GrowthAndConstantTerms.upd, Function.update_self]
    calc _ ≤ ‖(M : Fv F v')‖ * ‖(m : Fv F v')‖ * (hl (b v') * hl y) :=
          mul_le_mul_of_nonneg_left (glHeight_mul_le_nonarchimedean _ _) (by positivity)
      _ = (‖(M : Fv F v')‖ * hl (b v')) * (‖(m : Fv F v')‖ * hl y) := by ring
      _ ≤ 1 := mul_le_one₀ (h.2 v') (mul_nonneg (norm_nonneg _) (glHeight_nonneg _)) hm
  · rw [GrowthAndConstantTerms.upd, Function.update_of_ne e, mul_right_comm]
    exact mul_le_one₀ (h.2 v') (norm_nonneg _) (norm_nat_le _ _)
def LatticeOfMatrix (y : GL (Fin n) (Fv F v)) : AddSubgroup (Fin n → Fv F v) where
  carrier := {z | ‖z ᵥ* y.val‖ ≤ 1}
  add_mem' h h' := by change ‖_‖ ≤ 1; rw [add_vecMul]; exact vadd_le h h'
  zero_mem' := by simp
  neg_mem' h := by change ‖_‖ ≤ 1; rwa [neg_vecMul, norm_neg]
theorem mem_latticeOfMatrix_iff {y : GL (Fin n) (Fv F v)} {z} : z ∈ LatticeOfMatrix y ↔ ‖z ᵥ* y.val‖ ≤ 1 := Iff.rfl
theorem mem_latticeOfMatrix_one_iff {z} : z ∈ LatticeOfMatrix (1 : GL (Fin n) (Fv F v)) ↔ ‖z‖ ≤ 1 := by simp [mem_latticeOfMatrix_iff]
theorem Nv_le_of_integral_inv_mul {y y' : GL (Fin n) (Fv F v)} (h : IsIntegralMatrix₃ v (y⁻¹ * y').val) : LatticeOfMatrix y ≤ LatticeOfMatrix y' := fun z hz => by
  simpa [mem_latticeOfMatrix_iff] using norm_vecMul_le_of_integral₂ hz h
theorem Nv_mul_of_mem_integralGL (y : GL (Fin n) (Fv F v)) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : LatticeOfMatrix (y * k) = LatticeOfMatrix y :=
  le_antisymm (Nv_le_of_integral_inv_mul (by simpa using (mem_integralGLSubgroup.1 hk).2)) (Nv_le_of_integral_inv_mul (by simpa using (mem_integralGLSubgroup.1 hk).1))
theorem idx_K (y : GL (Fin n) (Fv F v)) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) :
    (LatticeOfMatrix (k * y)).relIndex (LatticeOfMatrix 1) = (LatticeOfMatrix y).relIndex (LatticeOfMatrix 1) := by
  let φ : (Fin n → Fv F v) →+ (Fin n → Fv F v) := (vecMulLinear k.val).toAddMonoidHom
  have e1 : LatticeOfMatrix (k * y) = (LatticeOfMatrix y).comap φ := by ext z; simp [mem_latticeOfMatrix_iff, φ]
  have e2 : (LatticeOfMatrix 1).map φ = LatticeOfMatrix (1 : GL (Fin n) (Fv F v)) := by
    ext z
    simp only [AddSubgroup.mem_map, mem_latticeOfMatrix_one_iff]
    refine ⟨?_, fun h => ⟨z ᵥ* (k⁻¹).val, norm_vecMul_le_of_integral₂ h (mem_integralGLSubgroup.1 hk).2, by simp [φ]⟩⟩
    rintro ⟨w, h, rfl⟩; exact norm_vecMul_le_of_integral₂ h (mem_integralGLSubgroup.1 hk).1
  rw [e1, AddSubgroup.relIndex_comap, e2]
def HS (n : ℕ) (v : Pl F) (m : ℕ) : Set (GL (Fin n) (Fv F v)) := {y | IsIntegralMatrix₃ v (y⁻¹).val ∧
  IsIntegralMatrix₃ v (sc n v * y).val ∧ (LatticeOfMatrix y).relIndex (LatticeOfMatrix 1) = Ideal.absNorm v.asIdeal ^ m}
theorem HS_K {m : ℕ} {y k : GL (Fin n) (Fv F v)} (hk : k ∈ IntegralGLSubgroup v (Fin n)) (h : y ∈ HS n v m) :
    k * y ∈ HS n v m ∧ y * k ∈ HS n v m := by
  obtain ⟨k1, k2⟩ := mem_integralGLSubgroup.1 hk
  refine ⟨⟨?_, ?_, (idx_K y hk).trans h.2.2⟩, ?_, ?_, by rw [Nv_mul_of_mem_integralGL y hk]; exact h.2.2⟩
  · rw [_root_.mul_inv_rev]; exact h.1.mul k2
  · rw [← mul_assoc, sc_comm, mul_assoc]; exact k1.mul h.2.1
  · rw [_root_.mul_inv_rev]; exact k2.mul h.1
  · rw [← mul_assoc]; exact h.2.1.mul k1
theorem isHecke_HS (m : ℕ) : IsHecke v ((HS n v m).indicator (1 : GL (Fin n) (Fv F v) → ℂ)) := by
  refine ⟨?_, fun k hk g => ⟨?_, ?_⟩⟩
  · have c : IsCompact (Metric.closedBall (0 : Fin n → Fin n → Fv F v) (matrixEntrySupNorm ((sc n v)⁻¹).val)) :=
      isCompact_closedBall _ _
    refine HasCompactSupport.intro ((gl_closedEmb (ι := Fin n)).isCompact_preimage
      (IsCompact.prod (X := Matrix (Fin n) (Fin n) (Fv F v)) c isCompact_integralMatrices)) fun x hx =>
      Set.indicator_of_notMem (fun h => hx ⟨mem_closedBall_zero_iff.2 ?_, h.1⟩) _
    have := mnorm_mul_le_nonarchimedean ((sc n v)⁻¹).val (sc n v * x).val
    rw [← Units.val_mul, inv_mul_cancel_left] at this
    exact this.trans (mul_le_of_le_one_right (mnorm_nonneg' _) (integralMatrix_iff_mnorm_le_one.1 h.2.1))
  · by_cases h : g ∈ HS n v m
    · simp [h, (HS_K hk h).1]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h
        (by simpa using (HS_K (inv_mem hk) h').1)]
  · by_cases h : g ∈ HS n v m
    · simp [h, (HS_K hk h).2]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h
        (by simpa using (HS_K (inv_mem hk) h').2)]
theorem exists_latticeOfMatrix_eq_submodule (W : Submodule (v.adicCompletionIntegers F) (Fin n → v.adicCompletionIntegers F))
    {u : v.adicCompletionIntegers F} (hu : u ≠ 0) (hW : ∀ z, u • z ∈ W) :
    ∃ y : GL (Fin n) (Fv F v), ∀ z, z ∈ LatticeOfMatrix y ↔ ∃ w ∈ W, z = fun i => (w i : Fv F v) := by
  have rk : Module.finrank (v.adicCompletionIntegers F) W = n := by
    refine le_antisymm (by simpa using W.finrank_le) ?_
    have := LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.codRestrict W (u • LinearMap.id) hW) fun x y h =>
        smul_right_injective _ hu (congrArg Subtype.val h)
    simpa using this
  let β := Module.finBasisOfFinrankEq _ W rk
  let B : Matrix (Fin n) (Fin n) (Fv F v) := of fun i j => ((β i).1 j : Fv F v)
  have hB : ∀ c : Fin n → v.adicCompletionIntegers F, (fun i => (c i : Fv F v)) ᵥ* B =
      fun j => ((∑ i, c i • β i : W).1 j : Fv F v) := fun c => by
    funext j; simp [B, vecMul, dotProduct]
  have hB' : ∀ w : W, (fun i => (β.repr w i : Fv F v)) ᵥ* B = fun j => (w.1 j : Fv F v) := fun w => by
    rw [hB, β.sum_repr]
  have u0 : (u : Fv F v) ≠ 0 := by exact_mod_cast hu
  let C : Matrix (Fin n) (Fin n) (Fv F v) :=
    (u : Fv F v)⁻¹ • of fun i k => (β.repr ⟨_, hW (Pi.single i 1)⟩ k : Fv F v)
  have hC : C * B = 1 := by
    rw [smul_mul, inv_smul_eq_iff₀ u0]
    refine Matrix.ext fun i j => ?_
    refine (congrFun (hB' ⟨_, hW (Pi.single i 1)⟩) j).trans ?_
    by_cases e : i = j <;> simp [e, one_apply, eq_comm]
  have hC' : B * C = 1 := mul_eq_one_comm.1 hC
  refine ⟨⟨C, B, hC, hC'⟩, fun z => ⟨fun h => ?_, ?_⟩⟩
  · have := hB fun i => ⟨(z ᵥ* C) i, (mem_int_iff _).2 ((norm_le_pi_norm _ i).trans h)⟩
    refine ⟨_, Subtype.prop _, Eq.trans ?_ this⟩
    change z = (z ᵥ* C) ᵥ* B
    rw [vecMul_vecMul, hC, vecMul_one]
  · rintro ⟨w, hw, rfl⟩
    change ‖_ ᵥ* C‖ ≤ 1
    rw [← hB' ⟨w, hw⟩, vecMul_vecMul, hC', vecMul_one]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (mem_int_iff _).1 (Subtype.prop _)
theorem between {Λ : Submodule (𝓞 F) (Fin n → F)} (h1 : v.asIdeal • Lat b ≤ Λ) (h2 : Λ ≤ Lat b) :
    ∃ y, Λ = Lat (upd b v y) := by
  have ni : ∀ z : Fin n → v.adicCompletionIntegers F, ‖fun i => (z i : Fv F v)‖ ≤ 1 := fun z =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (mem_int_iff _).1 (Subtype.prop _)
  let W : Submodule (v.adicCompletionIntegers F) (Fin n → v.adicCompletionIntegers F) :=
    { carrier := {z | ∃ x ∈ Λ, ‖ev (b v) x - fun i => (z i : Fv F v)‖ ≤ (qv v)⁻¹}
      add_mem' := by
        rintro z z' ⟨x, hx, h⟩ ⟨x', hx', h'⟩
        refine ⟨x + x', add_mem hx hx', le_of_eq_of_le (congrArg _ ?_) (vadd_le h h')⟩
        funext i; simp; ring
      zero_mem' := ⟨0, zero_mem _, by
        refine le_of_eq_of_le ?_ (inv_residueCard_pos₂ v).le
        rw [norm_eq_zero]; funext i; simp⟩
      smul_mem' := by
        rintro c z ⟨x, hx, h⟩
        obtain ⟨a, ha⟩ := exists_int_approx ((mem_int_iff _).1 c.2) one_pos
        refine ⟨a • x, Λ.smul_mem _ hx, le_of_eq_of_le (congrArg _ ?_)
          (vsub_le (z := toV v (a : F) • (ev (b v) x - fun i => (z i : Fv F v)))
            (z' := ((c : Fv F v) - toV v (a : F)) • fun i => (z i : Fv F v)) ?_ ?_)⟩
        · rw [localEval_smul_ringOfIntegers]; funext i; simp; ring
        · rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_toCompletion_integer_le_one a)).trans h
        · rw [norm_smul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (ni z)).trans ((norm_lt_one_iff _).1 ha) }
  have u1 : ‖(unif v).val‖ ≤ 1 := (norm_unif v).trans_le (inv_residueCard_lt_one₂ _).le
  obtain ⟨y, hy⟩ := exists_latticeOfMatrix_eq_submodule W (u := ⟨_, (mem_int_iff _).2 u1⟩)
    (fun h => (unif v).ne_zero (congrArg Subtype.val h)) fun z => ⟨0, zero_mem _, by
      rw [map_zero, zero_sub, norm_neg]
      change ‖(unif v).val • fun i => (z i : Fv F v)‖ ≤ _
      rw [norm_smul, norm_unif]; exact mul_le_of_le_one_right (inv_residueCard_pos₂ v).le (ni z)⟩
  refine ⟨y, le_antisymm (fun x hx => mem_lattice_update_iff.2 ⟨(hy _).2 ⟨fun i => ⟨ev (b v) x i, (mem_int_iff _).2
    ((norm_le_pi_norm _ i).trans (h2 hx v))⟩, ⟨x, hx, ?_⟩, rfl⟩, fun v' _ => h2 hx v'⟩) fun x hx => ?_⟩
  · simpa using (inv_residueCard_pos₂ v).le
  obtain ⟨hx1, hx2⟩ := mem_lattice_update_iff.1 hx
  obtain ⟨w, ⟨x', hx', h⟩, e⟩ := (hy _).1 hx1
  have hx3 : x ∈ Lat b := fun v' => by
    by_cases e' : v' = v
    · subst e'; rw [e]; exact ni w
    · exact hx2 v' e'
  have := h1 (smul_Lat b v ▸ mem_lattice_update_scalar_inv_iff.2 ⟨sub_mem (h2 hx') hx3, by rwa [map_sub, e]⟩)
  simpa using sub_mem hx' this
variable [NeZero n]
theorem Bd.lattice_update_le_update_iff (h : Bd b M) {y y' : GL (Fin n) (Fv F v)} :
    Lat (GrowthAndConstantTerms.upd b v y) ≤ Lat (GrowthAndConstantTerms.upd b v y') ↔ IsIntegralMatrix₃ v (y⁻¹ * y').val := by
  obtain ⟨M', h'⟩ := h.upd y
  rw [← h'.lattice_le_update_iff_integral, update_update_mul, mul_inv_cancel_left]
theorem Bd.lattice_update_eq_update_iff (h : Bd b M) {y y' : GL (Fin n) (Fv F v)} :
    Lat (GrowthAndConstantTerms.upd b v y) = Lat (GrowthAndConstantTerms.upd b v y') ↔ y⁻¹ * y' ∈ IntegralGLSubgroup v (Fin n) := by
  rw [le_antisymm_iff, h.lattice_update_le_update_iff, h.lattice_update_le_update_iff, mem_integralGLSubgroup, _root_.mul_inv_rev, inv_inv]
theorem Bd.idx (h : Bd b M) {y : GL (Fin n) (Fv F v)} (hy : IsIntegralMatrix₃ v (y⁻¹).val) :
    (Lat (GrowthAndConstantTerms.upd b v y)).toAddSubgroup.relIndex (Lat b).toAddSubgroup = (LatticeOfMatrix y).relIndex (LatticeOfMatrix 1) := by
  have e1 : (Lat (GrowthAndConstantTerms.upd b v y)).toAddSubgroup ⊓ (Lat b).toAddSubgroup =
      (LatticeOfMatrix y).comap (ev (b v)) ⊓ (Lat b).toAddSubgroup := by
    ext x
    exact ⟨fun h => ⟨(mem_lattice_update_iff.1 h.1).1, h.2⟩, fun h => ⟨mem_lattice_update_iff.2 ⟨h.1, fun v' _ => h.2 v'⟩, h.2⟩⟩
  have e2 : LatticeOfMatrix y ⊔ (Lat b).toAddSubgroup.map (ev (b v)) = LatticeOfMatrix 1 := by
    refine le_antisymm (sup_le (Nv_le_of_integral_inv_mul (by simpa using hy)) ?_) fun z hz => ?_
    · rintro _ ⟨x, hx, rfl⟩; exact mem_latticeOfMatrix_one_iff.2 (hx v)
    have p := mnorm_nonneg' y.val
    obtain ⟨x, hx, h1⟩ := h.approx' (mem_latticeOfMatrix_one_iff.1 hz) (ε := (matrixEntrySupNorm y.val + 1)⁻¹) (by positivity)
    have h2 : ev (b v) x - z ∈ LatticeOfMatrix y := (norm_vecMul_le_norm_mul_matrixNorm _ _).trans <|
      (mul_le_mul_of_nonneg_right h1 p).trans (by rw [inv_mul_le_iff₀ (by positivity)]; linarith)
    simpa using sub_mem (AddSubgroup.mem_sup_right (S := LatticeOfMatrix y)
      (AddSubgroup.mem_map_of_mem (ev (b v)) (K := (Lat b).toAddSubgroup) hx))
      (AddSubgroup.mem_sup_left (T := (Lat b).toAddSubgroup.map (ev (b v))) h2)
  rw [← AddSubgroup.inf_relIndex_right, e1, AddSubgroup.inf_relIndex_right,
    AddSubgroup.relIndex_comap, ← e2, AddSubgroup.relIndex_sup_left]
theorem Bd.mem_terms (h : Bd b M) {y : GL (Fin n) (Fv F v)} {m : ℕ} : Lat (GrowthAndConstantTerms.upd b v y) ∈
    CellEstimates.ExpPolynomialsAndLatticeHeights.heckeTerms v.asIdeal (Ideal.absNorm v.asIdeal) m (Lat b) ↔ y ∈ HS n v m := by
  have e1 : Lat (GrowthAndConstantTerms.upd b v y) ≤ Lat b ↔ IsIntegralMatrix₃ v (y⁻¹).val := by
    simpa [familyUpdate_one] using h.lattice_update_le_update_iff (y := y) (y' := 1)
  change _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _
  rw [smul_Lat, h.lattice_update_le_update_iff, inv_inv, e1]
  exact ⟨fun H => ⟨H.2.1, H.1, h.idx H.2.1 ▸ H.2.2⟩, fun H => ⟨H.2.1, H.1, (h.idx H.1).trans H.2.2⟩⟩
end SymplecticTransfer.GrowthAndConstantTerms
end
end
