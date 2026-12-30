import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.BorelEisenstein.Statements
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MinimalVectorTransference
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MirabolicUnfolding
import Gln.Functoriality.SmallRank.AutomorphicForms.BorelEisenstein.LocalSections
import Gln.Functoriality.SmallRank.AutomorphicForms.BorelEisenstein.AdelicHaarMeasure
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryWhittaker.B1.BruhatDecompositionGL
variable {F : Type} [Field F] {n : ℕ}
abbrev Mx (F : Type) (n : ℕ) := Matrix (Fin n) (Fin n) F
def Uni {F : Type} [Field F] {n : ℕ} (M : Mx F n) : Prop := ∀ i j, j ≤ i → M i j = (1 : Matrix _ _ F) i j
abbrev Up (M : Mx F n) : Prop := M.BlockTriangular id
variable {u u' v v' s M : Mx F n}
theorem Uni.up (h : Uni u) : Up u := fun i j e => (h i j (le_of_lt e)).trans (one_apply_ne (ne_of_gt e))
theorem Uni.dg (h : Uni u) (i) : u i i = 1 := (h i i le_rfl).trans (one_apply_eq i)
theorem uni_of (h : Up u) (h' : ∀ i, u i i = 1) : Uni u := fun i j e => by
  rcases e.eq_or_lt with rfl | e
  · simp [h']
  · rw [h e, one_apply_ne e.ne']
theorem upperTriangular_mul_diag₅ (h : Up u) (h' : Up v) (i) : (u * v) i i = u i i * v i i := by
  rw [mul_apply, Finset.sum_eq_single i (fun b _ e => ?_) (by simp)]
  rcases lt_or_gt_of_ne e with e | e
  · rw [h e, zero_mul]
  · rw [h' e, mul_zero]
theorem uni_one : Uni (1 : Mx F n) := fun _ _ _ => rfl
theorem Uni.mul (h : Uni u) (h' : Uni v) : Uni (u * v) :=
  uni_of (h.up.mul h'.up) fun i => by rw [upperTriangular_mul_diag₅ h.up h'.up, h.dg, h'.dg, one_mul]
theorem Uni.det (h : Uni u) : IsUnit u.det := by rw [det_of_upperTriangular h.up]; simp [h.dg]
theorem up_inv (h : Up u) (e : IsUnit u.det) : Up u⁻¹ := by
  have := invertibleOfIsUnitDet u e; exact blockTriangular_inv_of_blockTriangular h
theorem Uni.inv (h : Uni u) : Uni u⁻¹ := uni_of (up_inv h.up h.det) fun i => by
  have := upperTriangular_mul_diag₅ (up_inv h.up h.det) h.up i
  rwa [nonsing_inv_mul _ h.det, h.dg, mul_one, one_apply_eq, eq_comm] at this
theorem row_ne (h : IsUnit M.det) (a) : ∃ c, M a c ≠ 0 := by
  by_contra! H; exact h.ne_zero (det_eq_zero_of_row_eq_zero a H)
def Mon (s : Mx F n) (σ : Equiv.Perm (Fin n)) : Prop := (∀ a b, b ≠ σ a → s a b = 0) ∧ ∀ a, s a (σ a) ≠ 0
theorem bruhat (h : IsUnit M.det) : ∃ u s u' σ, Uni u ∧ Uni u' ∧ Mon s σ ∧ M = u * s * u' := by
  have key : ∀ k : ℕ, ∃ u s u' : Mx F n, Uni u ∧ Uni u' ∧ M = u * s * u' ∧ ∀ a : Fin n, n ≤ a + k →
      ∃ c, (∀ c' ≠ c, s a c' = 0) ∧ ∀ a' ≠ a, s a' c = 0 := fun k => by
    induction k with
    | zero => exact ⟨1, M, 1, uni_one, uni_one, by simp, fun a e => absurd a.2 (by omega)⟩
    | succ k ih =>
      obtain ⟨u, s, u', h1, h2, h3, h4⟩ := ih
      by_cases hk : n ≤ k
      · exact ⟨u, s, u', h1, h2, h3, fun a _ => h4 a (by omega)⟩
      let j : Fin n := ⟨n - (k + 1), by omega⟩
      have hs : IsUnit s.det := by
        rw [h3, det_mul, det_mul] at h; exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)
      obtain ⟨c, hc, cm⟩ := (wellFounded_lt (α := Fin n)).has_min {c | s j c ≠ 0} (row_ne hs j)
      have hc : s j c ≠ 0 := hc
      let r : Fin n → F := fun c' => if c < c' then s j c' / s j c else 0
      let q : Fin n → F := fun a => if a < j then s a c / s j c else 0
      have rc : r c = 0 := if_neg (lt_irrefl _)
      have qj : q j = 0 := if_neg (lt_irrefl _)
      let s1 : Mx F n := of fun a b => s a b - s a c * r b
      let s2 : Mx F n := of fun a b => s1 a b - q a * s1 j b
      have r1 : ∀ b ≠ c, s1 j b = 0 := fun b e => by
        rcases lt_or_gt_of_ne e with e | e
        · have : s j b = 0 := by_contra fun o => cm b o e
          simp [s1, r, this]
        · simp [s1, r, e]; field_simp; ring
      refine ⟨u * (1 + vecMulVec q (Pi.single j 1)), s2, (1 + vecMulVec (Pi.single c 1) r) * u', h1.mul fun a b e => ?_,
        Uni.mul (fun a b e => ?_) h2, ?_, fun a e => ?_⟩
      · by_cases o : b = j
        · subst o; simp [vecMulVec_apply, q, not_lt.2 e]
        · simp [vecMulVec_apply, o]
      · by_cases o : a = c
        · subst o; simp [vecMulVec_apply, r, not_lt.2 e]
        · simp [vecMulVec_apply, o]
      · have e1 : (1 + vecMulVec q (Pi.single j 1)) * s2 = s1 := by
          ext a b; simp [add_mul, vecMulVec_mul, vecMulVec_apply, s2, qj]
        have e2 : s1 * (1 + vecMulVec (Pi.single c 1) r) = s := by
          ext a b; simp [mul_add, mul_vecMulVec, vecMulVec_apply, s1, rc]
        rw [h3, ← e2, ← e1]; simp only [Matrix.mul_assoc]
      have old : ∀ a : Fin n, n ≤ a + k → s a c = 0 := fun a e => by
        obtain ⟨c', p1, p2⟩ := h4 a e
        exact p1 c fun o => hc (o ▸ p2 j fun o => by simp [← o, j] at e; omega)
      by_cases o : a = j
      · subst o
        refine ⟨c, fun b e => by simp [s2, r1 b e], fun a e => ?_⟩
        rcases lt_or_gt_of_ne e with e | e
        · simp [s2, s1, rc, q, e, hc]
        · simp [s2, s1, rc, q, not_lt.2 e.le, old a (by simp only [j, gt_iff_lt, Fin.lt_def] at e; omega)]
      · have e' : n ≤ a + k := by
          have : (a : ℕ) ≠ n - (k + 1) := fun x => o (Fin.ext x)
          omega
        obtain ⟨c', p1, p2⟩ := h4 a e'
        have z := p2 j (Ne.symm o)
        have qa : q a = 0 := if_neg (by simp only [j, Fin.lt_def]; omega)
        exact ⟨c', fun b e => by simp [s2, s1, qa, old a e', p1 b e], fun b e => by simp [s2, s1, r, z, p2 b e]⟩
  obtain ⟨u, s, u', h1, h2, h3, h4⟩ := key n
  choose c c1 c2 using fun a => h4 a (Nat.le_add_left _ _)
  have hs : IsUnit s.det := by
    rw [h3, det_mul, det_mul] at h; exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)
  have c0 : ∀ a, s a (c a) ≠ 0 := fun a => by
    obtain ⟨b, hb⟩ := row_ne hs a
    rwa [← show b = c a from by_contra fun o => hb (c1 a b o)]
  have inj : Function.Injective c := fun a b e => by_contra fun o => c0 a (e ▸ c2 b a o)
  exact ⟨u, s, u', .ofBijective c (Finite.injective_iff_bijective.1 inj), h1, h2, ⟨c1, c0⟩, h3⟩
end UnitaryWhittaker.B1.BruhatDecompositionGL
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.B1
open AutomorphicRepresentationsGL SymplecticTransfer
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele eR eC jG)
open UnitaryWhittaker.AdelicUnitaryHeight (RR PP lw fM)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem norm_det_v {v : Pl K} {j : ℕ} (P : Matrix (Fin j) (Fin j) (Fv K v)) {r : ℝ} (r1 : 1 ≤ r)
    (h : ∀ a b, ‖P a b‖ ≤ r) : ‖P.det‖ ≤ r ^ j := by
  rw [Matrix.det_apply']
  refine norm_sum_le_of_le_local _ _ (by positivity) fun σ _ => ?_
  have e : ‖((Equiv.Perm.sign σ : ℤ) : Fv K v)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [norm_mul, e, one_mul, norm_prod]
  calc _ ≤ ∏ i : Fin j, r := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
    _ = r ^ j := by simp
theorem minor_bd (M : GL (Fin m) (AdeleRingProduct K)) {j : ℕ} (hj : j ≤ m) (e f : Fin j → Fin m) (y : IdeleGroup₃ K)
    (hy : ideleToAdele y = (M.val.submatrix e f).det) :
    abI y ≤ (m.factorial : ℝ) ^ (Fintype.card (RP K) + 2 * Fintype.card (CP K)) *
      ht M ^ (m * (Fintype.card (RP K) + 2 * Fintype.card (CP K)) + m) := by
  set c := Fintype.card (RP K) + 2 * Fintype.card (CP K) with hc
  set P := M.val.submatrix e f with hP
  have h1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht M
  have R1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_archimedeanEntrySize M.val
  have P1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_finiteHeight (fM M.val)
  have RH : RR M.val ≤ ht M := by rw [UnitaryWhittaker.AdelicUnitaryHeight.ht_eq]; exact le_mul_of_one_le_right (by linarith) P1
  have PH : PP (fM M.val) ≤ ht M := by rw [UnitaryWhittaker.AdelicUnitaryHeight.ht_eq]; exact le_mul_of_one_le_left (by linarith) R1
  have ent : ∀ a b, ‖(M.val a b).1‖ ≤ RR M.val := fun a b => by
    have : ‖(M.val a b).1‖ ≤ ∑ i, ∑ j, ‖(M.val i j).1‖ :=
      (Finset.single_le_sum (f := fun j => ‖(M.val a j).1‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, ‖(M.val i j).1‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))
    exact this.trans (le_add_of_nonneg_left zero_le_one)
  set A : ℝ := (m.factorial : ℝ) * ht M ^ m with hA
  have m1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  have jf : (j.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hj
  have hp : RR M.val ^ j ≤ ht M ^ m := (pow_le_pow_left₀ (by linarith) RH j).trans (pow_le_pow_right₀ h1 hj)
  have A1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le m1 (one_le_pow₀ h1)
  have hR : ∀ w, |(y.1.1 w : ℝ)| ≤ A := fun w => by
    have e1 : (y.1.1 w : ℝ) = (P.map (eR w)).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← hy]; rfl
    rw [e1]
    have := Matrix.det_le (A := P.map (eR w)) (abv := AbsoluteValue.abs) (x := RR M.val) fun a b => by
      show |eR w (M.val (e a) (f b))| ≤ _
      refine le_trans ?_ (ent (e a) (f b))
      exact (norm_le_pi_norm (f := fun w => (M.val (e a) (f b)).1.1 w) w).trans (le_max_left _ _)
    refine this.trans ?_
    simp only [Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul jf hp (by positivity) (by positivity)
  have hC : ∀ w, ‖(y.1.2 w : ℂ)‖ ≤ A := fun w => by
    have e1 : (y.1.2 w : ℂ) = (P.map (eC w)).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← hy]; rfl
    rw [e1]
    have := Matrix.det_le (A := P.map (eC w)) (abv := NormedField.toAbsoluteValue ℂ) (x := RR M.val) fun a b => by
      show ‖eC w (M.val (e a) (f b))‖ ≤ _
      refine le_trans ?_ (ent (e a) (f b))
      exact (norm_le_pi_norm (f := fun w => (M.val (e a) (f b)).1.2 w) w).trans (le_max_right _ _)
    refine le_trans this ?_
    simp only [Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul jf hp (by positivity) (by positivity)
  obtain ⟨T, hT⟩ := UnitaryWhittaker.AdelicUnitaryHeight.exists_Off (fM M.val)
  have hv : ∀ v, ∀ r : ℝ, 1 ≤ r → (∀ a b, ‖ev v ((fM M.val) a b)‖ ≤ r) → ‖ev v y.2.val‖ ≤ r ^ j := fun v r r1 h => by
    have e1 : ev v y.2.val = (P.map fun x => ev v x.2).det := by
      have : y.2.val = (ideleToAdele y).2 := rfl
      rw [this, hy]
      exact RingHom.map_det ((ev v).comp (RingHom.snd _ _)) P
    rw [e1]
    exact norm_det_v _ r1 fun a b => h _ _
  have hT' : y.2.val ∈ AfT T := fun v hv' => by
    have := hv v 1 le_rfl fun a b => hT a b v hv'
    simpa using this
  have hF : abF y.2 ≤ PP (fM M.val) ^ j := by
    refine (LocalHarmonicAnalysis.FlathNumberField.finiteIdeleNorm_le_prod y.2 hT').trans ?_
    rw [UnitaryWhittaker.AdelicUnitaryHeight.finiteHeight_eq_prod_localHeight hT, ← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ =>
      hv v _ (UnitaryWhittaker.AdelicUnitaryHeight.one_le_localHeight _ _) fun a b => UnitaryWhittaker.AdelicUnitaryHeight.norm_entry_le_localHeight _ _ _ _
  have hF' : abF y.2 ≤ ht M ^ m := hF.trans ((pow_le_pow_left₀ (by linarith) PH j).trans (pow_le_pow_right₀ h1 hj))
  have a1 : (∏ w, |(y.1.1 w : ℝ)|) ≤ A ^ Fintype.card (RP K) := by
    calc _ ≤ ∏ w : RP K, A := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun w _ => hR w
      _ = _ := by simp
  have a2 : (∏ w, ‖(y.1.2 w : ℂ)‖ ^ 2) ≤ A ^ (2 * Fintype.card (CP K)) := by
    calc _ ≤ ∏ w : CP K, A ^ 2 := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hC w) 2
      _ = _ := by simp [pow_mul]
  have key : abI y = (∏ w, |(y.1.1 w : ℝ)|) * (∏ w, ‖(y.1.2 w : ℂ)‖ ^ 2) * abF y.2 := rfl
  rw [key]
  calc _ ≤ A ^ Fintype.card (RP K) * A ^ (2 * Fintype.card (CP K)) * ht M ^ m := by
        refine mul_le_mul (mul_le_mul a1 a2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)) hF'
          (finiteIdeleNorm_pos₂ y.2).le (by positivity)
    _ = _ := by
        rw [← pow_add, ← hc, hA, mul_pow, ← pow_mul, mul_assoc, ← pow_add]
theorem exists_minor {j : ℕ} (e : Fin j → Fin m) (he : Function.Injective e) (γ : GL (Fin m) K) :
    ∃ f : Fin j → Fin m, (γ.val.submatrix e f).det ≠ 0 := by
  set R : Matrix (Fin j) (Fin m) K := γ.val.submatrix e id with hR
  set S : Matrix (Fin m) (Fin j) K := (γ⁻¹).val.submatrix id e with hS
  have RS : R * S = 1 := by
    have : (γ.val * (γ⁻¹).val).submatrix e e = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.submatrix_one _ he
    rw [← this]; rfl
  let c : Fin m → (Fin j → K) := fun b a => R a b
  have top : Submodule.span K (range c) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have : y = ∑ b, (S *ᵥ y) b • c b := by
      funext a
      have := congrFun (congrArg (fun X => X *ᵥ y) RS) a
      simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at this
      rw [← this]
      simp [Matrix.mulVec, dotProduct, c, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  obtain ⟨f', h1, h2, h3⟩ := Submodule.exists_fun_fin_finrank_span_eq K (range c)
  have cd : Module.finrank K (Submodule.span K (range c)) = j := by rw [top]; simp
  choose b hb using h1
  let f : Fin j → Fin m := fun a => b (Fin.cast cd.symm a)
  refine ⟨f, fun h0 => ?_⟩
  have li : LinearIndependent K (fun a : Fin j => c (f a)) := by
    have : (fun a : Fin j => c (f a)) = f' ∘ Fin.cast cd.symm := funext fun a => hb _
    rw [this]
    exact h3.comp _ (Fin.cast_injective _)
  have := (Matrix.linearIndependent_cols_iff_isUnit (A := γ.val.submatrix e f)).1 li
  exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero h0
end UnitaryWhittaker.B1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.B1
open AutomorphicRepresentationsGL SymplecticTransfer
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele eR eC jG eA aT eU adK LogIdeleNorm)
open LocalHarmonicAnalysis.Red (dU IsUpperUnitriangularGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
variable (K m) in
def BK : Subgroup (GL (Fin m) K) where
  carrier := {b | b.val.BlockTriangular id}
  mul_mem' {a b} ha hb := by
    show (a.val * b.val).BlockTriangular id
    exact BlockTriangular.mul ha hb
  one_mem' := by
    show (1 : Matrix (Fin m) (Fin m) K).BlockTriangular id
    exact blockTriangular_one
  inv_mem' {a} ha := by
    have : Invertible a.val := ⟨(a⁻¹).val, a.inv_mul, a.mul_inv⟩
    have h := blockTriangular_inv_of_blockTriangular (M := a.val) ha
    show (a⁻¹).val.BlockTriangular id
    have e : (a⁻¹).val = a.val⁻¹ := by
      rw [Matrix.inv_eq_right_inv a.mul_inv]
    rwa [e]
theorem mem_rationalBorelSubgroup {b : GL (Fin m) K} : b ∈ BK K m ↔ b.val.BlockTriangular id := Iff.rfl
theorem phi_inj : Function.Injective (φK K) := (φK K).injective
theorem borel_eq_rational_mul_compact_mul_torus_mul_compact (χ : ArchimedeanCompletionProduct K →ₐ[ℝ] ℂ) : ∃ (ω S : Set (GL (Fin m) (AdeleRingProduct K))) (B : ℝ), IsCompact ω ∧ IsCompact S ∧ (∀ u ∈ ω, IsUpperUnitriangularGL u) ∧
    ∀ b : GL (Fin m) (AdeleRingProduct K), b.val.IsUpperTriangular → ∃ δ ∈ BK K m, ∃ u ∈ ω, ∃ τ : Fin m → ℝ, ∃ y ∈ S,
      (∀ i, |LogIdeleNorm (b.val i i) - (AutomorphicRepresentationsGL.dK K : ℝ) * τ i| ≤ B) ∧ b = GeneralLinearGroup.map (φK K) δ * (u * aT τ * y) := by
  obtain ⟨C, hC, h⟩ := LocalHarmonicAnalysis.FlathNumberField.ideleK (K := K)
  obtain ⟨B', hB⟩ := (LocalHarmonicAnalysis.FlathNumberField.lgK (K := K)).2.2 C hC
  obtain ⟨ω, w1, w2, w3⟩ := (adK χ).uni_red (ι := Fin m)
  refine ⟨ω, _, B', w1, (isCompact_univ_pi fun _ => LocalHarmonicAnalysis.Red.cpt_units hC).image LocalHarmonicAnalysis.Red.continuous_dU, w2, fun b hb => ?_⟩
  choose q τ d q0 d1 d2 e1 using fun i => h (LocalHarmonicAnalysis.Red.up_unit hb i).unit
  simp only [IsUnit.unit_spec] at e1
  let D := adK (K := K) χ
  let Q : GL (Fin m) K := dU fun i => Units.mk0 (q i) (q0 i)
  let u := (D.rat Q)⁻¹ * b * (aT τ * dU d)⁻¹
  have hu : IsUpperUnitriangularGL u := fun i j hij => by
    have : u.val i j = D.φ (q i)⁻¹ * b.val i j * (((d j)⁻¹).val * eA (-τ j)) := by
      simp only [u, _root_.mul_inv_rev, ← map_inv]
      show (((Matrix.diagonal fun i => (q i)⁻¹).map D.φ) * b.val * ((Matrix.diagonal fun i => ((d i)⁻¹).val) *
        Matrix.diagonal fun i => (eA (-τ i) : AdeleRingProduct K))) i j = _
      rw [diagonal_map (map_zero _), diagonal_mul_diagonal, mul_diagonal, diagonal_mul]
    rw [this]
    rcases hij.eq_or_lt with rfl | h
    · have h2 : D.φ (q j)⁻¹ * D.φ (q j) = 1 := by rw [← map_mul, inv_mul_cancel₀ (q0 j), map_one]
      have e1' : b.val j j = D.φ (q j) * eA (τ j) * (d j).val := e1 j
      rw [e1', one_apply_eq]
      linear_combination (eA (τ j) * (d j).val * ((d j)⁻¹).val * eA (-τ j)) * h2 +
        (eA (τ j) * eA (-τ j)) * (d j).inv_mul + LocalHarmonicAnalysis.FlathNumberField.e_neg (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (τ j)
    · rw [hb h, one_apply_ne h.ne']; simp
  obtain ⟨γ', h'⟩ := w3 u hu
  have g1 : IsUpperUnitriangularGL (D.rat γ') := by
    have : D.rat γ' = (D.rat γ' * u) * u⁻¹ := by group
    rw [this]
    exact SymplecticTransfer.UniT.mul (w2 _ h') (SymplecticTransfer.UniT.inv hu)
  have g2 : γ' ∈ BK K m := fun i j (hij : j < i) => phi_inj (by
    have := g1 i j hij.le
    rw [one_apply_ne hij.ne'] at this
    simpa using this)
  have q1 : Q ∈ BK K m := fun i j (hij : j < i) => by
    show (Matrix.diagonal fun i => (q i)) i j = 0
    rw [diagonal_apply_ne _ hij.ne']
  refine ⟨Q * γ'⁻¹, mul_mem q1 (inv_mem g2), _, h', τ, _, ⟨d, fun i _ => ⟨d1 i, d2 i⟩, rfl⟩, fun i => ?_, ?_⟩
  · have uq : IsUnit (φK K (q i)) := (IsUnit.mk0 _ (q0 i)).map _
    have le : LogIdeleNorm (eA (τ i) : AdeleRingProduct K) = (AutomorphicRepresentationsGL.dK K : ℝ) * τ i := (adK χ).Le (τ i)
    have k : LogIdeleNorm (b.val i i) = (AutomorphicRepresentationsGL.dK K : ℝ) * τ i + LogIdeleNorm (d i).val := by
      rw [e1, LocalHarmonicAnalysis.FlathNumberField.lgK.1 _ _ (uq.mul (LocalHarmonicAnalysis.FlathNumberField.e_unit _)) (d i).isUnit, LocalHarmonicAnalysis.FlathNumberField.lgK.1 _ _ uq (LocalHarmonicAnalysis.FlathNumberField.e_unit _),
        LocalHarmonicAnalysis.FlathNumberField.lgK.2.1 _ (q0 i), le, zero_add]
    have a1 := hB _ (d1 i) (d i).isUnit
    have a2 := hB _ (d2 i) ((d i)⁻¹).isUnit
    have a3 : LogIdeleNorm ((d i)⁻¹).val = - LogIdeleNorm (d i).val := by
      have := LocalHarmonicAnalysis.FlathNumberField.lgK.1 _ _ (d i).isUnit ((d i)⁻¹).isUnit
      rw [(d i).mul_inv, LocalHarmonicAnalysis.FlathNumberField.lgK.one] at this
      linarith
    rw [k, add_sub_cancel_left, abs_le]
    constructor <;> linarith
  · rw [map_mul, map_inv]
    simp only [u]
    show b = D.rat Q * (D.rat γ')⁻¹ * (D.rat γ' * ((D.rat Q)⁻¹ * b * (aT τ * dU d)⁻¹) * aT τ * dU d)
    group
theorem abel (E σ : ℝ) (hσ : 0 ≤ σ) : ∀ (n : ℕ) (a l : ℕ → ℝ), (∀ i, i < n → a (i + 1) - a i ≤ -σ) →
    (∀ p, p ≤ n → -E ≤ ∑ x ∈ Finset.range (n + 1 - p), l (p + x)) →
    ∑ i ∈ Finset.range (n + 1), a i * l i ≤ a 0 * ∑ i ∈ Finset.range (n + 1), l i + (a 0 - a n) * E -
      σ * ∑ p ∈ Finset.range n, (∑ x ∈ Finset.range (n - p), l (p + 1 + x) + E) := by
  intro n
  induction n with
  | zero => intro a l _ _; simp
  | succ n ih =>
    intro a l ha hl
    have h := ih (fun i => a (i + 1)) (fun i => l (i + 1)) (fun i hi => ha _ (by omega)) fun p hp => by
      have := hl (p + 1) (by omega)
      rw [show n + 1 + 1 - (p + 1) = n + 1 - p by omega] at this
      refine this.trans_eq (Finset.sum_congr rfl fun x _ => ?_)
      congr 1; omega
    have P1 := hl 1 (by omega)
    simp only [show n + 1 + 1 - 1 = n + 1 by omega] at P1
    have e1 : ∑ i ∈ Finset.range (n + 1 + 1), a i * l i = a 0 * l 0 + ∑ i ∈ Finset.range (n + 1), a (i + 1) * l (i + 1) := by
      rw [Finset.sum_range_succ']; ring
    have e2 : ∑ i ∈ Finset.range (n + 1 + 1), l i = l 0 + ∑ i ∈ Finset.range (n + 1), l (i + 1) := by
      rw [Finset.sum_range_succ']; ring
    have e3 : ∑ p ∈ Finset.range (n + 1), (∑ x ∈ Finset.range (n + 1 - p), l (p + 1 + x) + E) =
        (∑ x ∈ Finset.range (n + 1), l (x + 1) + E) +
          ∑ p ∈ Finset.range n, (∑ x ∈ Finset.range (n - p), l (p + 1 + 1 + x) + E) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      · simp only [Nat.sub_zero, zero_add]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by congr 1; omega
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [show n + 1 - (p + 1) = n - p by omega]
    have e4 : ∑ x ∈ Finset.range (n + 1), l (1 + x) = ∑ x ∈ Finset.range (n + 1), l (x + 1) :=
      Finset.sum_congr rfl fun x _ => by congr 1; omega
    rw [e4] at P1
    rw [e1, e2, e3]
    have h0 := ha 0 (by omega)
    simp only [zero_add] at h0
    set P := ∑ x ∈ Finset.range (n + 1), l (x + 1) with hP
    set Q := ∑ p ∈ Finset.range n, (∑ x ∈ Finset.range (n - p), l (p + 1 + 1 + x) + E)
    have h' : ∑ i ∈ Finset.range (n + 1), a (i + 1) * l (i + 1) ≤ a 1 * P + (a 1 - a (n + 1)) * E - σ * Q := by
      have eQ : Q = ∑ p ∈ Finset.range n, (∑ x ∈ Finset.range (n - p), l (p + 1 + x + 1) + E) :=
        Finset.sum_congr rfl fun p _ => by
          congr 1
          exact Finset.sum_congr rfl fun x _ => by congr 1; omega
      rw [eQ]
      exact h
    nlinarith [mul_nonneg (show 0 ≤ a 0 - a 1 - σ by linarith) (show 0 ≤ P + E by linarith)]
theorem abel_term_le_sum_suffix_sums (E : ℝ) (hE : 0 ≤ E) (n : ℕ) (l : ℕ → ℝ)
    (hl : ∀ p, p ≤ n → -E ≤ ∑ x ∈ Finset.range (n + 1 - p), l (p + x)) (i : ℕ) (hi : i ≤ n) :
    l i ≤ ∑ p ∈ Finset.range n, (∑ x ∈ Finset.range (n - p), l (p + 1 + x) + E) +
      (∑ i ∈ Finset.range (n + 1), l i) + E := by
  set X : ℕ → ℝ := fun p => ∑ x ∈ Finset.range (n - p), l (p + 1 + x) + E with hX
  have X0 : ∀ p, p < n → 0 ≤ X p := fun p hp => by
    have := hl (p + 1) (by omega)
    rw [show n + 1 - (p + 1) = n - p by omega] at this
    simp only [hX]; linarith
  have Q0 : 0 ≤ ∑ p ∈ Finset.range n, X p := Finset.sum_nonneg fun p hp => X0 p (Finset.mem_range.1 hp)
  have st : ∀ p, p < n + 1 → ∑ x ∈ Finset.range (n + 1 - p), l (p + x) =
      l p + ∑ x ∈ Finset.range (n - p), l (p + 1 + x) := fun p hp => by
    rw [show n + 1 - p = n - p + 1 by omega, Finset.sum_range_succ', add_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by congr 1; omega
  have P0 := hl 0 (Nat.zero_le _)
  have e0 : ∑ x ∈ Finset.range (n + 1 - 0), l (0 + x) = ∑ i ∈ Finset.range (n + 1), l i := by simp
  rw [e0] at P0
  have Xn : ∀ p, p ≤ n → 0 ≤ X p := fun p hp => by
    rcases hp.lt_or_eq with h | rfl
    · exact X0 p h
    · simpa [hX] using hE
  rcases i with _ | i
  · have s := st 0 (by omega)
    rw [e0] at s
    have x0 := Xn 0 (Nat.zero_le _)
    have : X 0 = ∑ x ∈ Finset.range (n - 0), l (0 + 1 + x) + E := rfl
    linarith
  · have s := st (i + 1) (by omega)
    rw [show n + 1 - (i + 1) = n - i by omega] at s
    have a1 : X i = ∑ x ∈ Finset.range (n - i), l (i + 1 + x) + E := rfl
    have a2 : X (i + 1) = ∑ x ∈ Finset.range (n - (i + 1)), l (i + 1 + 1 + x) + E := rfl
    have a3 := Xn (i + 1) hi
    have a4 : X i ≤ ∑ p ∈ Finset.range n, X p :=
      Finset.single_le_sum (f := X) (fun p hp => X0 p (Finset.mem_range.1 hp)) (Finset.mem_range.2 (by omega))
    linarith
end UnitaryWhittaker.B1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.B1
open AutomorphicRepresentationsGL SymplecticTransfer
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele eR eC jG eA aT eU adK LogIdeleNorm AdelicMaximalCompact₂)
open LocalHarmonicAnalysis.Red (dU IsUpperUnitriangularGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
def lx (t : Fin m → IdeleGroup₃ K) (i : ℕ) : ℝ := if h : i < m then Real.log (abI (t ⟨i, h⟩)) else 0
theorem ideleNorm_prod₂ {ι : Type} (s : Finset ι) (f : ι → IdeleGroup₃ K) : abI (∏ a ∈ s, f a) = ∏ a ∈ s, abI (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [ideleNorm_one₂]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ideleNorm_mul₃, ih]
theorem log_ideleNorm_prod {ι : Type} (s : Finset ι) (f : ι → IdeleGroup₃ K) :
    Real.log (abI (∏ a ∈ s, f a)) = ∑ a ∈ s, Real.log (abI (f a)) := by
  rw [ideleNorm_prod₂, Real.log_prod fun a _ => (ideleNorm_pos₂ _).ne']
theorem ht_K : ∃ C : ℝ, 1 ≤ C ∧ ∀ k ∈ AdelicMaximalCompact₂ K (Fin m), ht k ≤ C := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin m)
  obtain ⟨C, hC⟩ := (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ (ι := Fin m) χ).bddAbove_image (UnitaryWhittaker.AdelicUnitaryHeight.ht_cont (E := K) (ι := Fin m)).continuousOn
  exact ⟨max 1 C, le_max_left _ _, fun k hk => (hC ⟨k, hk, rfl⟩).trans (le_max_right _ _)⟩
theorem lowB : ∃ (C₁ : ℝ) (e₁ : ℕ), 0 ≤ C₁ ∧ ∀ (γ : GL (Fin m) K) (g b k : GL (Fin m) (AdeleRingProduct K)) (t : Fin m → IdeleGroup₃ K),
    k ∈ AdelicMaximalCompact₂ K (Fin m) → b.val.IsUpperTriangular → (∀ i, b.val i i = ideleToAdele (t i)) →
    GeneralLinearGroup.map (φK K) γ * g = b * k →
    ∀ p, p < m → -(C₁ + e₁ * Real.log (ht g⁻¹)) ≤ ∑ x ∈ Finset.range (m - p), lx t (p + x) := by
  obtain ⟨Ck, c1, hCk⟩ := ht_K (K := K) (m := m)
  set c := Fintype.card (RP K) + 2 * Fintype.card (CP K) with hc
  set e₁ := m * c + m with he₁
  have m1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  refine ⟨c * Real.log m.factorial + e₁ * Real.log Ck, e₁, ?_, ?_⟩
  · have := Real.log_nonneg m1
    have := Real.log_nonneg c1
    positivity
  intro γ g b k t hk hb ht' he p hp
  set M := k * g⁻¹ with hM
  have hγ : GeneralLinearGroup.map (φK K) γ = b * M := by rw [hM, ← mul_assoc, ← he, mul_inv_cancel_right]
  set j := m - p with hj
  let e : Fin j → Fin m := fun a => ⟨p + a, by have := a.2; omega⟩
  have he' : Function.Injective e := fun a a' h => Fin.ext (by
    have := congrArg Fin.val h
    simp only [e] at this
    omega)
  obtain ⟨f, hf⟩ := exists_minor e he' γ
  set q := (γ.val.submatrix e f).det with hq
  have sub : (GeneralLinearGroup.map (φK K) γ).val.submatrix e f = (b.val.submatrix e e) * (M.val.submatrix e f) := by
    have hh : (GeneralLinearGroup.map (φK K) γ).val = b.val * M.val := by rw [hγ]; rfl
    refine Matrix.ext fun a c' => ?_
    rw [submatrix_apply, hh, mul_apply, mul_apply]
    refine (Fintype.sum_of_injective e he' _ _ (fun i hi => ?_) (fun i => rfl)).symm
    have : i.val < p := by
      by_contra h
      exact hi ⟨⟨i.val - p, by have := i.2; omega⟩, Fin.ext (by simp only [e]; omega)⟩
    rw [hb (show i < e a from Fin.lt_def.2 (by simp only [e]; omega)), zero_mul]
  have dt : (b.val.submatrix e e).det = ∏ a, ideleToAdele (t (e a)) := by
    have bt : (b.val.submatrix e e).IsUpperTriangular := fun a a' (h : a' < a) => hb (show e a' < e a from Fin.lt_def.2 (by
      simp only [e]; have := Fin.lt_def.1 h; omega))
    exact (Matrix.det_of_upperTriangular bt).trans (Finset.prod_congr rfl fun a _ => ht' _)
  have lhs : ((GeneralLinearGroup.map (φK K) γ).val.submatrix e f).det = φK K q :=
    (RingHom.map_det (φK K) (γ.val.submatrix e f)).symm
  set x := (M.val.submatrix e f).det with hx
  have main : φK K q = ideleToAdele (∏ a, t (e a)) * x := by
    rw [← lhs, sub, det_mul, dt, map_prod]
  have uq : IsUnit (φK K q) := (IsUnit.mk0 _ hf).map _
  have ux : IsUnit x := isUnit_of_mul_isUnit_right (main ▸ uq)
  obtain ⟨y, hy⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_vI_eq_of_isUnit ux
  have hb' := minor_bd M (j := j) (by omega) e f y hy
  have pr : (∏ a, t (e a)) * y = principalIdele₂ K (Units.mk0 q hf) := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by
    rw [map_mul, hy, ← main, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq]; rfl)
  have l1 : Real.log (abI (∏ a, t (e a))) + Real.log (abI y) = 0 := by
    rw [← Real.log_mul (ideleNorm_pos₂ _).ne' (ideleNorm_pos₂ _).ne', ← ideleNorm_mul₃, pr, ideleNorm_principal_eq_one, Real.log_one]
  have l2 : ∑ x ∈ Finset.range j, lx t (p + x) = Real.log (abI (∏ a, t (e a))) := by
    rw [log_ideleNorm_prod, Finset.sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : p + a.val < m := by have := a.2; omega
    rw [lx, dif_pos this]
  have hM1 : ht M ≤ Ck * ht g⁻¹ := (UnitaryWhittaker.AdelicUnitaryHeight.ht_mul _ _).trans
    (mul_le_mul_of_nonneg_right (hCk k hk) (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht g⁻¹]))
  have hg1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht g⁻¹
  have hMp : 0 < ht M := by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht M]
  have l3 : Real.log (abI y) ≤ c * Real.log m.factorial + e₁ * (Real.log Ck + Real.log (ht g⁻¹)) := by
    have a1 := Real.log_le_log (ideleNorm_pos₂ y) hb'
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at a1
    have a2 : Real.log (ht M) ≤ Real.log Ck + Real.log (ht g⁻¹) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log hMp hM1
    refine a1.trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left a2 (by positivity)
  rw [l2]
  have : Real.log (abI (∏ a, t (e a))) = -Real.log (abI y) := by linarith
  rw [this]
  have := mul_add (e₁ : ℝ) (Real.log Ck) (Real.log (ht g⁻¹))
  linarith
def LogAbsDetAdelic (x : GL (Fin m) (AdeleRingProduct K)) : ℝ := LogIdeleNorm x.val.det
theorem logAbsDet_mul₃ (x y : GL (Fin m) (AdeleRingProduct K)) : LogAbsDetAdelic (x * y) = LogAbsDetAdelic x + LogAbsDetAdelic y := by
  rw [LogAbsDetAdelic, Units.val_mul, det_mul]
  exact LocalHarmonicAnalysis.FlathNumberField.lgK.1 _ _ ((Matrix.isUnits_det_units x)) ((Matrix.isUnits_det_units y))
theorem logAbsDet_one₂ : LogAbsDetAdelic (1 : GL (Fin m) (AdeleRingProduct K)) = 0 := by
  simp [LogAbsDetAdelic, LocalHarmonicAnalysis.FlathNumberField.lgK.one]
theorem Dt_inv_eq_neg (x : GL (Fin m) (AdeleRingProduct K)) : LogAbsDetAdelic x⁻¹ = -LogAbsDetAdelic x := by
  have := logAbsDet_mul₃ x x⁻¹
  rw [mul_inv_cancel, logAbsDet_one₂] at this
  linarith
theorem Dt_rational_eq_zero (γ : GL (Fin m) K) : LogAbsDetAdelic (GeneralLinearGroup.map (φK K) γ) = 0 := by
  have : (GeneralLinearGroup.map (φK K) γ).val.det = φK K γ.val.det := (RingHom.map_det (φK K) γ.val).symm
  rw [LogAbsDetAdelic, this]
  exact LocalHarmonicAnalysis.FlathNumberField.lgK.2.1 _ (Matrix.isUnits_det_units γ).ne_zero
theorem Dt_upperTriangular_eq_sum {b : GL (Fin m) (AdeleRingProduct K)} (hb : b.val.IsUpperTriangular) {t : Fin m → IdeleGroup₃ K}
    (ht' : ∀ i, b.val i i = ideleToAdele (t i)) : LogAbsDetAdelic b = ∑ x ∈ Finset.range m, lx t x := by
  have e : b.val.det = ideleToAdele (∏ i, t i) := by
    rw [det_of_upperTriangular hb, map_prod]
    exact Finset.prod_congr rfl fun i _ => ht' i
  rw [LogAbsDetAdelic, e, LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, log_ideleNorm_prod, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [lx, dif_pos i.2]
theorem exists_abs_Dt_le_on_KK : ∃ B : ℝ, 0 ≤ B ∧ ∀ k ∈ AdelicMaximalCompact₂ K (Fin m), |LogAbsDetAdelic k| ≤ B := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin m)
  have hc : IsCompact ((fun k : GL (Fin m) (AdeleRingProduct K) => k.val.det) '' (AdelicMaximalCompact₂ K (Fin m) : Set _)) :=
    (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ).image Units.continuous_val.matrix_det
  obtain ⟨B, hB⟩ := LocalHarmonicAnalysis.FlathNumberField.lgK.2.2 _ hc
  refine ⟨max 0 B, le_max_left _ _, fun k hk => abs_le.2 ⟨?_, ?_⟩⟩
  · have := hB _ ⟨k⁻¹, inv_mem hk, rfl⟩ (Matrix.isUnits_det_units _)
    have e : LogIdeleNorm (k⁻¹).val.det = -LogAbsDetAdelic k := Dt_inv_eq_neg k
    rw [e] at this
    linarith [le_max_right 0 B]
  · exact (hB _ ⟨k, hk, rfl⟩ (Matrix.isUnits_det_units _)).trans (le_max_right _ _)
theorem exists_t {b : GL (Fin m) (AdeleRingProduct K)} (hb : b.val.IsUpperTriangular) : ∃ t : Fin m → IdeleGroup₃ K, ∀ i, b.val i i = ideleToAdele (t i) := by
  choose t ht' using fun i => LocalHarmonicAnalysis.FlathNumberField.exists_vI_eq_of_isUnit (LocalHarmonicAnalysis.Red.up_unit hb i)
  exact ⟨t, fun i => (ht' i).symm⟩
theorem exists_abs_logAbsDet_le_log_height (hm : 0 < m) : ∃ (C₂ : ℝ) (e₂ : ℕ), 0 ≤ C₂ ∧ ∀ g : GL (Fin m) (AdeleRingProduct K),
    |LogAbsDetAdelic g| ≤ C₂ + e₂ * Real.log (ht g * ht g⁻¹) := by
  obtain ⟨C₁, e₁, c0, h⟩ := lowB (K := K) (m := m)
  obtain ⟨B, B0, hB⟩ := exists_abs_Dt_le_on_KK (K := K) (m := m)
  have key : ∀ g : GL (Fin m) (AdeleRingProduct K), -(C₁ + e₁ * Real.log (ht g⁻¹)) - B ≤ LogAbsDetAdelic g := fun g => by
    obtain ⟨b, k, hk, hb, e⟩ := LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL g
    obtain ⟨t, ht'⟩ := exists_t hb
    have := h 1 g b k t hk hb ht' (by rw [map_one, one_mul]; exact e) 0 hm
    simp only [Nat.sub_zero, zero_add] at this
    rw [← Dt_upperTriangular_eq_sum hb ht'] at this
    have e2 : LogAbsDetAdelic g = LogAbsDetAdelic b + LogAbsDetAdelic k := by rw [e, logAbsDet_mul₃]
    linarith [(abs_le.1 (hB k hk)).1]
  refine ⟨C₁ + B, e₁, by positivity, fun g => ?_⟩
  have h1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht g
  have h2 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht g⁻¹
  have l1 := Real.log_nonneg h1
  have l2 := Real.log_nonneg h2
  rw [Real.log_mul (by linarith) (by linarith)]
  have a := key g
  have b := key g⁻¹
  rw [inv_inv, Dt_inv_eq_neg] at b
  have p1 : 0 ≤ (e₁ : ℝ) * Real.log (ht g) := by positivity
  have p2 : 0 ≤ (e₁ : ℝ) * Real.log (ht g⁻¹) := by positivity
  rw [abs_le, mul_add]
  constructor <;> linarith
end UnitaryWhittaker.B1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.B1
open AutomorphicRepresentationsGL SymplecticTransfer
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele eR eC jG eA aT eU adK LogIdeleNorm AdelicMaximalCompact₂)
open LocalHarmonicAnalysis.Red (dU IsUpperUnitriangularGL)
open UnitaryWhittaker.AdelicUnitaryHeight (RR PP lw fM)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem aT_ent (τ : Fin m → ℝ) (i j) : (aT τ : GL (Fin m) (AdeleRingProduct K)).val i j = if i = j then eA (τ i) else 0 := by
  show (Matrix.diagonal fun i => (eA (τ i) : AdeleRingProduct K)) i j = _
  rw [Matrix.diagonal_apply]
theorem ht_aT (τ : Fin m → ℝ) : ht (aT τ : GL (Fin m) (AdeleRingProduct K)) ≤ 1 + ∑ i, Real.exp (τ i) := by
  have o : UnitaryWhittaker.AdelicUnitaryHeight.Off ∅ (fM (aT τ : GL (Fin m) (AdeleRingProduct K)).val) := fun i j w _ => by
    show ‖ev w ((aT τ : GL (Fin m) (AdeleRingProduct K)).val i j).2‖ ≤ 1
    rw [aT_ent]
    split_ifs
    · show ‖ev w (1 : FiniteAdeles₄ K)‖ ≤ 1
      simp
    · simp
  rw [UnitaryWhittaker.AdelicUnitaryHeight.ht_eq, UnitaryWhittaker.AdelicUnitaryHeight.finiteHeight_eq_prod_localHeight o, Finset.prod_empty, mul_one]
  have : ∀ i, ∑ j, ‖((aT τ : GL (Fin m) (AdeleRingProduct K)).val i j).1‖ = Real.exp (τ i) := fun i => by
    rw [Finset.sum_eq_single i (fun j _ h => by rw [aT_ent, if_neg h.symm]; simp) (by simp), aT_ent, if_pos rfl]
    have := LocalHarmonicAnalysis.FlathNumberField.e_norm (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (τ i) 1
    simpa using this
  show 1 + ∑ i, ∑ j, ‖((aT τ : GL (Fin m) (AdeleRingProduct K)).val i j).1‖ ≤ _
  rw [Finset.sum_congr rfl fun i _ => this i]
theorem ht_cpt {S : Set (GL (Fin m) (AdeleRingProduct K))} (hS : IsCompact S) : ∃ C : ℝ, 1 ≤ C ∧ ∀ k ∈ S, ht k ≤ C := by
  obtain ⟨C, hC⟩ := hS.bddAbove_image (UnitaryWhittaker.AdelicUnitaryHeight.ht_cont (E := K) (ι := Fin m)).continuousOn
  exact ⟨max 1 C, le_max_left _ _, fun k hk => (hC ⟨k, hk, rfl⟩).trans (le_max_right _ _)⟩
def Hh (g : GL (Fin m) (AdeleRingProduct K)) : ℝ := ht g * ht g⁻¹
theorem one_le_symmetricHeight (g : GL (Fin m) (AdeleRingProduct K)) : 1 ≤ Hh g :=
  one_le_mul_of_one_le_of_one_le (UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht _) (UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht _)
theorem log_ht_inv_le (g : GL (Fin m) (AdeleRingProduct K)) : Real.log (ht g⁻¹) ≤ Real.log (Hh g) := by
  have h1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht g
  have h2 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht g⁻¹
  rw [Hh, Real.log_mul (by linarith) (by linarith)]
  linarith [Real.log_nonneg h1]
set_option maxHeartbeats 1000000 in
theorem termB (hm : 0 < m) : ∃ (C₃ : ℝ) (e₃ : ℕ), 0 ≤ C₃ ∧ ∀ (a : Fin m → ℝ) (σ : ℝ), 0 ≤ σ →
    (∀ i (h : i + 1 < m), a ⟨i + 1, h⟩ - a ⟨i, by omega⟩ ≤ -σ) →
    ∀ (γ : GL (Fin m) K) (g b k : GL (Fin m) (AdeleRingProduct K)) (t : Fin m → IdeleGroup₃ K),
    k ∈ AdelicMaximalCompact₂ K (Fin m) → b.val.IsUpperTriangular → (∀ i, b.val i i = ideleToAdele (t i)) →
    GeneralLinearGroup.map (φK K) γ * g = b * k → ∃ δ ∈ BK K m,
    ∑ i, a i * Real.log (abI (t i)) ≤ (3 * ∑ i, |a i| + σ) * (C₃ + e₃ * Real.log (Hh g)) -
      σ * Real.log (ht (GeneralLinearGroup.map (φK K) (δ * γ))) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨C₁, e₁, c1, hlow⟩ := lowB (K := K) (m := n + 1)
  obtain ⟨C₂, e₂, c2, hdet⟩ := exists_abs_logAbsDet_le_log_height (K := K) hm
  obtain ⟨B, B0, hB⟩ := exists_abs_Dt_le_on_KK (K := K) (m := n + 1)
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin (n + 1))
  obtain ⟨ω, S, B', w1, s1, -, hred⟩ := borel_eq_rational_mul_compact_mul_torus_mul_compact (K := K) (m := n + 1) χ
  obtain ⟨Cω, cω, hω⟩ := ht_cpt w1
  obtain ⟨CS, cS, hS⟩ := ht_cpt s1
  obtain ⟨Ck, ck, hk'⟩ := ht_K (K := K) (m := n + 1)
  set C₆ := Real.log (Cω * CS * Ck * (n + 2)) with hC₆
  have l6 : 0 ≤ C₆ := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le cω cS) ck) this)
  have Bp : 0 ≤ |B'| := abs_nonneg _
  refine ⟨C₆ + |B'| + 2 * C₁ + 2 * (C₂ + B), 2 * e₁ + 2 * e₂ + 1, by positivity, ?_⟩
  intro a σ σ0 ha γ g b k t hk hb ht' he
  obtain ⟨δ₀, d1, u, hu, τ, y, hy, hτ, eb⟩ := hred b hb
  refine ⟨δ₀⁻¹, inv_mem d1, ?_⟩
  set Lh := Real.log (Hh g) with hLh
  have L0 : 0 ≤ Lh := Real.log_nonneg (one_le_symmetricHeight g)
  set E := C₁ + e₁ * Lh with hE
  have E0 : 0 ≤ E := by positivity
  set l := lx t with hl
  have hsuf : ∀ p, p ≤ n → -E ≤ ∑ x ∈ Finset.range (n + 1 - p), l (p + x) := fun p hp => by
    have := hlow γ g b k t hk hb ht' he p (by omega)
    have a1 : (e₁ : ℝ) * Real.log (ht g⁻¹) ≤ e₁ * Lh := mul_le_mul_of_nonneg_left (log_ht_inv_le g) (by positivity)
    linarith
  set a' : ℕ → ℝ := fun i => if h : i < n + 1 then a ⟨i, h⟩ else 0 with ha'
  have ha2 : ∀ i, i < n → a' (i + 1) - a' i ≤ -σ := fun i hi => by
    simp only [ha', dif_pos (show i + 1 < n + 1 by omega), dif_pos (show i < n + 1 by omega)]
    exact ha i (by omega)
  have ab := abel E σ σ0 n a' l ha2 hsuf
  have ab2 := abel_term_le_sum_suffix_sums E E0 n l hsuf
  set Q := ∑ p ∈ Finset.range n, (∑ x ∈ Finset.range (n - p), l (p + 1 + x) + E) with hQ
  have Q0 : 0 ≤ Q := Finset.sum_nonneg fun p hp => by
    have := hsuf (p + 1) (by have := Finset.mem_range.1 hp; omega)
    rw [show n + 1 - (p + 1) = n - p by omega] at this
    linarith
  set P := ∑ i ∈ Finset.range (n + 1), l i with hP
  have PD : P = LogAbsDetAdelic b := (Dt_upperTriangular_eq_sum hb ht').symm
  have hP1 : |P| ≤ C₂ + B + e₂ * Lh := by
    have e2 : LogAbsDetAdelic b = LogAbsDetAdelic g + -LogAbsDetAdelic k := by
      have := congrArg LogAbsDetAdelic he
      rw [logAbsDet_mul₃, logAbsDet_mul₃, Dt_rational_eq_zero] at this
      linarith
    have a1 : |LogAbsDetAdelic g| ≤ C₂ + e₂ * Lh := hdet g
    have a2 := hB k hk
    rw [PD, e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  set A := ∑ i, |a i| with hA
  have A0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have aA : ∀ i, |a' i| ≤ A := fun i => by
    simp only [ha']
    split_ifs with h
    · exact Finset.single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    · simpa using A0
  have es : ∑ i, a i * Real.log (abI (t i)) = ∑ i ∈ Finset.range (n + 1), a' i * l i := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ha', hl, lx, dif_pos i.2]
  set T := Q + |P| + E + |B'| with hT
  have T0 : 0 ≤ T := by positivity
  have hτT : ∀ i, τ i ≤ T := fun i => by
    have h1 := ab2 i (by have := i.2; omega)
    have h2 : l i = LogIdeleNorm (b.val i i) := by
      simp only [hl, lx, dif_pos i.2, ht', Fin.eta, LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI]
    have h3 := (abs_le.1 (hτ i)).1
    have h4 := le_abs_self B'
    have h5 := le_abs_self P
    have d1' : (1 : ℝ) ≤ AutomorphicRepresentationsGL.dK K := by exact_mod_cast dK_pos
    by_cases c : τ i ≤ 0
    · linarith
    · have : τ i ≤ (AutomorphicRepresentationsGL.dK K : ℝ) * τ i := le_mul_of_one_le_left (by linarith) d1'
      have a1 := (abs_le.1 (hτ i)).2
      linarith
  have hrep : GeneralLinearGroup.map (φK K) (δ₀⁻¹ * γ) = u * aT τ * y * k * g⁻¹ := by
    have : GeneralLinearGroup.map (φK K) γ = b * k * g⁻¹ := eq_mul_inv_of_mul_eq he
    rw [map_mul, map_inv, this, eb]
    group
  set Y := Real.log (ht (GeneralLinearGroup.map (φK K) (δ₀⁻¹ * γ))) with hY
  have hs : 1 + ∑ i, Real.exp (τ i) ≤ (n + 2) * Real.exp T := by
    have e1 : (1 : ℝ) ≤ Real.exp T := Real.one_le_exp T0
    have e2 : ∑ i, Real.exp (τ i) ≤ (n + 1) * Real.exp T := by
      calc _ ≤ ∑ i : Fin (n + 1), Real.exp T := Finset.sum_le_sum fun i _ => Real.exp_le_exp.2 (hτT i)
        _ = _ := by simp
    linarith
  have g1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht g⁻¹
  have hh : ht (GeneralLinearGroup.map (φK K) (δ₀⁻¹ * γ)) ≤ Cω * CS * Ck * (n + 2) * Real.exp T * ht g⁻¹ := by
    rw [hrep]
    have o1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht u
    have o2 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (aT τ : GL (Fin (n + 1)) (AdeleRingProduct K))
    have o3 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht y
    have o4 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht k
    have b1 := UnitaryWhittaker.AdelicUnitaryHeight.ht_mul (u * aT τ * y * k) g⁻¹
    have b2 := UnitaryWhittaker.AdelicUnitaryHeight.ht_mul (u * aT τ * y) k
    have b3 := UnitaryWhittaker.AdelicUnitaryHeight.ht_mul (u * aT τ) y
    have b4 := UnitaryWhittaker.AdelicUnitaryHeight.ht_mul u (aT τ)
    have c1' : ht (u * aT τ) ≤ Cω * ((n + 2) * Real.exp T) :=
      b4.trans (mul_le_mul (hω u hu) ((ht_aT τ).trans hs) (by linarith) (by linarith))
    have c2' : ht (u * aT τ * y) ≤ Cω * ((n + 2) * Real.exp T) * CS :=
      b3.trans (mul_le_mul c1' (hS y hy) (by linarith) (by have := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (u * aT τ); positivity))
    have c3' : ht (u * aT τ * y * k) ≤ Cω * ((n + 2) * Real.exp T) * CS * Ck :=
      b2.trans (mul_le_mul c2' (hk' k hk) (by linarith) (by positivity))
    refine b1.trans ((mul_le_mul_of_nonneg_right c3' (by linarith)).trans_eq ?_)
    ring
  have hYb : Y ≤ C₆ + T + Lh := by
    have a1 := Real.log_le_log (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (GeneralLinearGroup.map (φK K) (δ₀⁻¹ * γ))]) hh
    have p6 : 0 < Cω * CS * Ck * (n + 2) := by positivity
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul p6.ne' (Real.exp_pos _).ne', Real.log_exp] at a1
    linarith [log_ht_inv_le g]
  set Λ := C₆ + |B'| + 2 * C₁ + 2 * (C₂ + B) + ((2 * e₁ + 2 * e₂ + 1 : ℕ) : ℝ) * Lh with hΛ
  have Lc : ((2 * e₁ + 2 * e₂ + 1 : ℕ) : ℝ) * Lh = 2 * (e₁ * Lh) + 2 * (e₂ * Lh) + Lh := by push_cast; ring
  have p1 : 0 ≤ (e₁ : ℝ) * Lh := by positivity
  have p2 : 0 ≤ (e₂ : ℝ) * Lh := by positivity
  have hPΛ : |P| ≤ Λ := by rw [hΛ, Lc]; linarith
  have hEΛ : E ≤ Λ := by rw [hΛ, Lc, hE]; linarith
  have hZ : C₆ + |P| + E + |B'| + Lh ≤ Λ := by rw [hΛ, Lc, hE]; linarith
  have t1 : a' 0 * P ≤ A * |P| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (aA 0) (abs_nonneg _))
  have t2 : (a' 0 - a' n) * E ≤ 2 * A * E := mul_le_mul_of_nonneg_right (by
    linarith [(abs_le.1 (aA 0)).2, (abs_le.1 (aA n)).1]) E0
  rw [es]
  have t3 : A * |P| ≤ A * Λ := mul_le_mul_of_nonneg_left hPΛ A0
  have t4 : 2 * A * E ≤ 2 * A * Λ := mul_le_mul_of_nonneg_left hEΛ (by positivity)
  have t5 : σ * (Y - Λ) ≤ σ * Q := mul_le_mul_of_nonneg_left (by rw [hT] at hYb; linarith) σ0
  have t5' : σ * Y - σ * Λ ≤ σ * Q := by rw [← mul_sub]; exact t5
  have e9 : (3 * A + σ) * Λ = A * Λ + 2 * A * Λ + σ * Λ := by ring
  rw [e9]
  linarith
end UnitaryWhittaker.B1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.B1
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele eR eC jG eA aT eU adK LogIdeleNorm AdelicMaximalCompact₂ tG)
open LocalHarmonicAnalysis.Red (dU IsUpperUnitriangularGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
def hR (γ : GL (Fin m) K) : ℝ := ht (GeneralLinearGroup.map (φK K) γ)
theorem one_le_rationalHeight (γ : GL (Fin m) K) : 1 ≤ hR γ := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht _
theorem ht_sum : ∃ κ₀ : ℝ, 0 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ → Summable fun γ : GL (Fin m) K => hR γ ^ (-κ) := by
  obtain ⟨C, r, hc⟩ := (UnitaryWhittaker.tHt K (Fin m)).2.2.2.2
  set r' := max r 0 with hr'
  set C' := max C 0 with hC'
  have r0 : 0 ≤ r' := le_max_right _ _
  have C0 : 0 ≤ C' := le_max_right _ _
  refine ⟨r' + 1, by positivity, fun κ hκ => ?_⟩
  have κ0 : 0 ≤ κ := by linarith
  have fin : ∀ n : ℕ, {γ : GL (Fin m) K | hR γ ≤ 2 ^ n}.Finite := fun n => (hc (2 ^ n) (one_le_pow₀ one_le_two)).1
  have cnt : ∀ n : ℕ, ((fin n).toFinset.card : ℝ) ≤ C' * (2 ^ n : ℝ) ^ r' := fun n => by
    have h1 := (hc (2 ^ n) (one_le_pow₀ one_le_two)).2
    have h2 : ((2 : ℝ) ^ n) ^ r ≤ (2 ^ n : ℝ) ^ r' :=
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (le_max_left _ _)
    have e : ({γ : GL (Fin m) K | hR γ ≤ 2 ^ n}.ncard : ℝ) = ((fin n).toFinset.card : ℝ) := by
      rw [Set.ncard_eq_toFinset_card _ (fin n)]
    rw [← e]
    refine h1.trans ?_
    have p : 0 ≤ ((2 : ℝ) ^ n) ^ r := by positivity
    exact mul_le_mul (le_max_left _ _) h2 p C0
  set f : GL (Fin m) K → ℝ := fun γ => hR γ ^ (-κ) with hf
  have f0 : ∀ γ, 0 ≤ f γ := fun γ => by
    have := one_le_rationalHeight γ
    positivity
  have f1 : ∀ γ, f γ ≤ 1 := fun γ => Real.rpow_le_one_of_one_le_of_nonpos (one_le_rationalHeight γ) (by linarith)
  set a : ℕ → ℝ := fun n => ∑ γ ∈ (fin n).toFinset, f γ with ha
  set D := C' * 2 ^ r' with hD
  have D0 : 0 ≤ D := by positivity
  have step : ∀ n, a (n + 1) ≤ a n + D * (1 / 2) ^ n := fun n => by
    have sub : (fin n).toFinset ⊆ (fin (n + 1)).toFinset := fun γ hγ => by
      simp only [Finite.mem_toFinset, mem_setOf_eq] at hγ ⊢
      exact hγ.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ n))
    have e := Finset.sum_sdiff (f := f) sub
    have b : ∑ γ ∈ (fin (n + 1)).toFinset \ (fin n).toFinset, f γ ≤ D * (1 / 2) ^ n := by
      have each : ∀ γ ∈ (fin (n + 1)).toFinset \ (fin n).toFinset, f γ ≤ ((2 : ℝ) ^ n) ^ (-κ) := fun γ hγ => by
        have h2 := (Finset.mem_sdiff.1 hγ).2
        simp only [Finite.mem_toFinset, mem_setOf_eq, not_le] at h2
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h2.le (by linarith)
      refine (Finset.sum_le_card_nsmul _ _ _ each).trans ?_
      rw [nsmul_eq_mul]
      have c1 : (((fin (n + 1)).toFinset \ (fin n).toFinset).card : ℝ) ≤ C' * (2 ^ (n + 1) : ℝ) ^ r' :=
        le_trans (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) (cnt (n + 1))
      have p2 : (0 : ℝ) < 2 ^ n := by positivity
      have e2 : ((2 : ℝ) ^ (n + 1)) ^ r' = ((2 : ℝ) ^ n) ^ r' * 2 ^ r' := by
        rw [pow_succ, Real.mul_rpow p2.le (by norm_num)]
      have e3 : ((2 : ℝ) ^ n) ^ r' * ((2 : ℝ) ^ n) ^ (-κ) ≤ (1 / 2) ^ n := by
        rw [← Real.rpow_add p2]
        have : ((2 : ℝ) ^ n) ^ (r' + -κ) ≤ ((2 : ℝ) ^ n) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by linarith)
        refine this.trans_eq ?_
        rw [Real.rpow_neg_one, one_div, inv_pow]
      calc _ ≤ C' * ((2 : ℝ) ^ (n + 1)) ^ r' * ((2 : ℝ) ^ n) ^ (-κ) :=
            mul_le_mul_of_nonneg_right c1 (by positivity)
        _ = D * (((2 : ℝ) ^ n) ^ r' * ((2 : ℝ) ^ n) ^ (-κ)) := by rw [e2, hD]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e3 D0
    simp only [ha]
    linarith
  have bd : ∀ n, a n ≤ a 0 + 2 * D := fun n => by
    have : ∀ n, a n ≤ a 0 + D * (2 - 2 * (1 / 2) ^ n) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have := step n
        have p : (0:ℝ) ≤ D * (1 / 2) ^ n := by positivity
        have e : D * (2 - 2 * (1 / 2) ^ (n + 1)) = D * (2 - 2 * (1 / 2) ^ n) + D * (1 / 2) ^ n := by
          rw [pow_succ]; ring
        rw [e]; linarith
    have p : (0:ℝ) ≤ D * (2 * (1 / 2) ^ n) := by positivity
    have := this n
    have e : D * (2 - 2 * (1 / 2) ^ n) = 2 * D - D * (2 * (1 / 2) ^ n) := by ring
    linarith
  refine summable_of_sum_le f0 (c := a 0 + 2 * D) fun s => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ γ ∈ s, hR γ ≤ 2 ^ n := by
    obtain ⟨M, hM⟩ := (s.finite_toSet.image hR).bddAbove
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (one_lt_two (α := ℝ))
    exact ⟨n, fun γ hγ => (hM ⟨γ, hγ, rfl⟩).trans hn.le⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) fun γ _ _ => f0 γ).trans (bd n)
  simpa using hn γ hγ
end UnitaryWhittaker.B1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.B1
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele eR eC jG eA aT eU adK LogIdeleNorm AdelicMaximalCompact₂ tG jG_tG_eq_self adelicEmbedding_rational_eq_map)
open LocalHarmonicAnalysis.Red (dU IsUpperUnitriangularGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {χ : Fin m → Hecke K} {s : Fin m → ℂ} {Φ : G K m → ℂ}
theorem continuous_toAdelicGroup : Continuous (tG : GL (Fin m) (AdeleRingProduct K) → G K m) :=
  ((continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_realComponent w)).prodMk
    (continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w))).prodMk (SymplecticTransfer.glMap_cont continuous_snd)
def ax (s : Fin m → ℂ) (i : Fin m) : ℝ := (s i + rhoB m i).re
theorem sec_norm (hU : ∀ i, UHe (χ i)) (hΦ : IsGlobalBorelSection χ s Φ) {b : G K m} {t : Fin m → IdeleGroup₃ K} (g : G K m)
    (hb : (jG b).val.BlockTriangular id) (ht' : ∀ i, (jG b).val i i = ideleToAdele (t i)) :
    ‖Φ (b * g)‖ = Real.exp (∑ i, ax s i * Real.log (abI (t i))) * ‖Φ g‖ := by
  rw [hΦ.2 b t g hb ht', norm_mul, norm_prod, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_mul, hU i, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ideleNorm_pos₂ _), Real.rpow_def_of_pos (ideleNorm_pos₂ _),
    mul_comm]
  rfl
theorem section_rationalBorel_mul (hU : ∀ i, UHe (χ i)) (hΦ : IsGlobalBorelSection χ s Φ) {b : GL (Fin m) K} (hb : b ∈ BK K m) (g : G K m) :
    Φ (rationalToAdelicGL₄ K _ b * g) = Φ g := by
  have u : ∀ i, b.val i i ≠ 0 := fun i h0 => by
    have := (Matrix.isUnits_det_units b).ne_zero
    rw [det_of_upperTriangular hb] at this
    exact this (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have := hΦ.2 (rationalToAdelicGL₄ K _ b) (fun i => principalIdele₂ K (Units.mk0 _ (u i))) g (by
      rw [adelicEmbedding_rational_eq_map]
      exact fun i j h => by
        show φK K (b.val i j) = 0
        rw [hb h, map_zero]) fun i => by
      rw [adelicEmbedding_rational_eq_map, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq]; rfl
  rw [this]
  simp [(χ _).triv, ideleNorm_principal_eq_one]
theorem sec_bd (hm : 0 < m) : ∃ c : ℝ, 0 ≤ c ∧ (Summable fun γ : GL (Fin m) K => hR γ ^ (-(c + 1))) ∧
    ∀ (χ : Fin m → Hecke K) s Φ, (∀ i, UHe (χ i)) → InShiftedDominantCone c s → IsGlobalBorelSection χ s Φ →
    ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧ ∀ (γ : GL (Fin m) K) (g : G K m), ∃ δ ∈ BK K m,
      ‖Φ (rationalToAdelicGL₄ K _ γ * g)‖ ≤ C * Hh (jG g) ^ r * hR (δ * γ) ^ (-(c + 1)) := by
  obtain ⟨κ₀, k0, hk⟩ := ht_sum (K := K) (m := m)
  obtain ⟨C₃, e₃, c3, hT⟩ := termB (K := K) hm
  refine ⟨κ₀, k0, hk _ (by linarith), fun χ s Φ hU hc hΦ => ?_⟩
  obtain ⟨ν, hν⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin m)
  have cK : IsCompact ((tG : GL (Fin m) (AdeleRingProduct K) → G K m) '' (AdelicMaximalCompact₂ K (Fin m) : Set _)) :=
    (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ ν).image continuous_toAdelicGroup
  obtain ⟨M, hM⟩ := cK.exists_bound_of_continuousOn hΦ.1.continuousOn
  set σ := κ₀ + 1 with hσ
  set A := ∑ i, |ax s i| with hA
  have A0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set w := 3 * A + σ with hw
  have w0 : 0 ≤ w := by positivity
  have hax : ∀ i (h : i + 1 < m), ax s ⟨i + 1, h⟩ - ax s ⟨i, by omega⟩ ≤ -σ := fun i h => by
    have := hc ⟨i, by omega⟩ ⟨i + 1, h⟩ (Fin.lt_def.2 (by simp))
    simp only [ax, Complex.add_re, rhoB]
    have e : ∀ a b : ℕ, (((m : ℂ) - 1) / 2 - (a : ℂ)).re - (((m : ℂ) - 1) / 2 - (b : ℂ)).re = (b : ℝ) - a := fun a b => by
      simp
    have e' := e (i + 1) i
    push_cast at e' ⊢
    linarith
  set r := ⌈w * e₃⌉₊ with hr
  refine ⟨max M 0 * Real.exp (w * C₃), r, by positivity, fun γ g => ?_⟩
  obtain ⟨b, k, hk', hb, e⟩ := LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL (GeneralLinearGroup.map (φK K) γ * jG g)
  obtain ⟨t, ht'⟩ := exists_t hb
  obtain ⟨δ, d1, hd⟩ := hT (ax s) σ (by positivity) hax γ (jG g) b k t hk' hb ht' e
  refine ⟨δ, d1, ?_⟩
  have eg : rationalToAdelicGL₄ K _ γ * g = tG b * tG k := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by
    rw [map_mul, map_mul, adelicEmbedding_rational_eq_map, jG_tG_eq_self, jG_tG_eq_self, e])
  have nrm := sec_norm hU hΦ (b := tG b) (t := t) (tG k) (by rw [jG_tG_eq_self]; exact hb) (fun i => by rw [jG_tG_eq_self]; exact ht' i)
  rw [eg, nrm]
  have Hp := one_le_symmetricHeight (jG g)
  have hp := one_le_rationalHeight (δ * γ)
  have bk : ‖Φ (tG k)‖ ≤ max M 0 := (hM _ ⟨k, hk', rfl⟩).trans (le_max_left _ _)
  have ee : Real.exp (∑ i, ax s i * Real.log (abI (t i))) ≤ Real.exp (w * C₃) * Hh (jG g) ^ r * hR (δ * γ) ^ (-σ) := by
    refine (Real.exp_le_exp.2 hd).trans ?_
    have L0 : 0 ≤ Real.log (Hh (jG g)) := Real.log_nonneg Hp
    have e1 : (w * e₃) * Real.log (Hh (jG g)) ≤ r * Real.log (Hh (jG g)) :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) L0
    have e2 : Hh (jG g) ^ r = Real.exp (r * Real.log (Hh (jG g))) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    have e3 : hR (δ * γ) ^ (-σ) = Real.exp (-σ * Real.log (hR (δ * γ))) := by
      rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    rw [e2, e3, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : Real.log (ht (GeneralLinearGroup.map (φK K) (δ * γ))) = Real.log (hR (δ * γ)) := rfl
    rw [this]
    nlinarith
  calc _ ≤ (Real.exp (w * C₃) * Hh (jG g) ^ r * hR (δ * γ) ^ (-σ)) * max M 0 :=
        mul_le_mul ee bk (norm_nonneg _) (by positivity)
    _ = _ := by ring
end UnitaryWhittaker.B1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.B1
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele eR eC jG eA aT eU adK LogIdeleNorm AdelicMaximalCompact₂ tG jG_tG_eq_self adelicEmbedding_rational_eq_map)
open LocalHarmonicAnalysis.Red (dU IsUpperUnitriangularGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {χ : Fin m → Hecke K} {s : Fin m → ℂ} {Φ : G K m → ℂ}
variable (K m) in
abbrev RationalBorelCosets := Quotient (QuotientGroup.rightRel (BK K m))
def cl (γ : GL (Fin m) K) : RationalBorelCosets K m := Quotient.mk _ γ
theorem cl_eq {γ γ' : GL (Fin m) K} : cl γ = cl γ' ↔ γ' * γ⁻¹ ∈ BK K m := by
  rw [cl, cl, Quotient.eq]
  exact QuotientGroup.rightRel_apply
theorem cl_mul {b γ : GL (Fin m) K} (hb : b ∈ BK K m) : cl (b * γ) = cl γ :=
  cl_eq.2 (by simpa using inv_mem hb)
theorem exists_rep (x : RationalBorelCosets K m) : ∃ γ, cl γ = x ∧ ∀ γ', cl γ' = x → hR γ ≤ hR γ' := by
  obtain ⟨γ₀, h₀⟩ := Quotient.exists_rep x
  obtain ⟨C, r, hc⟩ := (UnitaryWhittaker.tHt K (Fin m)).2.2.2.2
  have fin : {γ : GL (Fin m) K | cl γ = x ∧ hR γ ≤ hR γ₀}.Finite :=
    (hc _ (one_le_rationalHeight γ₀)).1.subset fun γ h => h.2
  obtain ⟨a, ⟨a1, a2⟩, a3⟩ := Set.exists_min_image _ hR fin ⟨γ₀, h₀, le_rfl⟩
  refine ⟨a, a1, fun γ' h => ?_⟩
  by_cases c : hR γ' ≤ hR γ₀
  · exact a3 _ ⟨h, c⟩
  · exact a2.trans (not_le.1 c).le
def rr (x : RationalBorelCosets K m) : GL (Fin m) K := (exists_rep x).choose
theorem borelCoset_mk_representative (x : RationalBorelCosets K m) : cl (rr x) = x := (exists_rep x).choose_spec.1
theorem hR_rr_le (x : RationalBorelCosets K m) {γ} (h : cl γ = x) : hR (rr x) ≤ hR γ := (exists_rep x).choose_spec.2 γ h
theorem rr_injective : Function.Injective (rr : RationalBorelCosets K m → _) := fun x y e => by rw [← borelCoset_mk_representative x, e, borelCoset_mk_representative]
theorem exists_eq_borel_mul_rr_cl (γ : GL (Fin m) K) : ∃ b ∈ BK K m, γ = b * rr (cl γ) :=
  ⟨γ * (rr (cl γ))⁻¹, cl_eq.1 (borelCoset_mk_representative _), by group⟩
theorem cl_tr (a d : GL (Fin m) K) : cl (rr (cl a) * d) = cl (a * d) := by
  obtain ⟨b, hb, e⟩ := exists_eq_borel_mul_rr_cl a
  conv_rhs => rw [e, mul_assoc]
  exact (cl_mul hb).symm
def rg (γ : GL (Fin m) K) : RationalBorelCosets K m ≃ RationalBorelCosets K m where
  toFun x := cl (rr x * γ)
  invFun x := cl (rr x * γ⁻¹)
  left_inv x := by
    show cl (rr (cl (rr x * γ)) * γ⁻¹) = x
    rw [cl_tr, mul_inv_cancel_right, borelCoset_mk_representative]
  right_inv x := by
    show cl (rr (cl (rr x * γ⁻¹)) * γ) = x
    rw [cl_tr, inv_mul_cancel_right, borelCoset_mk_representative]
def IsBorelSectionBound (c C : ℝ) (r : ℕ) (Φ : G K m → ℂ) : Prop := 0 ≤ c ∧ 0 ≤ C ∧ (Summable fun γ : GL (Fin m) K => hR γ ^ (-(c + 1))) ∧
  ∀ (γ : GL (Fin m) K) (g : G K m), ∃ δ ∈ BK K m, ‖Φ (rationalToAdelicGL₄ K _ γ * g)‖ ≤ C * Hh (jG g) ^ r * hR (δ * γ) ^ (-(c + 1))
def uu (c : ℝ) (x : RationalBorelCosets K m) : ℝ := hR (rr x) ^ (-(c + 1))
theorem summable_uu₂ {c : ℝ} (h : Summable fun γ : GL (Fin m) K => hR γ ^ (-(c + 1))) : Summable (uu c : RationalBorelCosets K m → ℝ) :=
  h.comp_injective rr_injective
theorem cosetMajorant_nonneg (c : ℝ) (x : RationalBorelCosets K m) : 0 ≤ uu c x := by
  have := one_le_rationalHeight (rr x)
  unfold uu; positivity
theorem term_bd {c C r} (h : IsBorelSectionBound c C r Φ) (x : RationalBorelCosets K m) (g : G K m) :
    ‖Φ (rationalToAdelicGL₄ K _ (rr x) * g)‖ ≤ C * Hh (jG g) ^ r * uu c x := by
  obtain ⟨c0, C0, -, hb⟩ := h
  obtain ⟨δ, d1, e⟩ := hb (rr x) g
  refine e.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg C0 (by have := one_le_symmetricHeight (jG g); positivity)))
  exact Real.rpow_le_rpow_of_nonpos (by linarith [one_le_rationalHeight (rr x)]) (hR_rr_le x (by rw [cl_mul d1, borelCoset_mk_representative])) (by linarith)
def BorelEisensteinSum (Φ : G K m → ℂ) (g : G K m) : ℂ := ∑' x : RationalBorelCosets K m, Φ (rationalToAdelicGL₄ K _ (rr x) * g)
theorem continuous_Hh_jG : Continuous fun g : G K m => Hh (jG g) :=
  (UnitaryWhittaker.AdelicUnitaryHeight.ht_cont.comp LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous).mul (UnitaryWhittaker.AdelicUnitaryHeight.ht_cont.comp LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous.inv)
theorem summable_norm_borelEisenstein_terms {c C r} (h : IsBorelSectionBound c C r Φ) (g : G K m) : Summable fun x : RationalBorelCosets K m => ‖Φ (rationalToAdelicGL₄ K _ (rr x) * g)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bd h · g) ((summable_uu₂ h.2.2.1).mul_left _)
theorem continuous_borelEisensteinSum {c C r} (h : IsBorelSectionBound c C r Φ) (cΦ : Continuous Φ) : Continuous (BorelEisensteinSum Φ) := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  set U := {g : G K m | Hh (jG g) < Hh (jG g₀) + 1} with hU
  have oU : IsOpen U := isOpen_lt continuous_Hh_jG continuous_const
  have hc : ContinuousOn (BorelEisensteinSum Φ) U := continuousOn_tsum
    (fun x => (cΦ.comp (continuous_const.mul continuous_id)).continuousOn)
    ((summable_uu₂ h.2.2.1).mul_left (C * (Hh (jG g₀) + 1) ^ r)) fun x g hg => (term_bd h x g).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [one_le_symmetricHeight (jG g)]) (le_of_lt hg) r) h.2.1)
        (cosetMajorant_nonneg c x))
  exact hc.continuousAt (oU.mem_nhds (by simp [hU]))
theorem norm_eisenstein_le {c C r} (h : IsBorelSectionBound c C r Φ) (g : G K m) : ‖BorelEisensteinSum Φ g‖ ≤ (C * ∑' x : RationalBorelCosets K m, uu c x) * Hh (jG g) ^ r := by
  have u := summable_uu₂ (K := K) (m := m) h.2.2.1
  refine (norm_tsum_le_tsum_norm (summable_norm_borelEisenstein_terms h g)).trans ?_
  refine ((summable_norm_borelEisenstein_terms h g).tsum_le_tsum (term_bd h · g) (u.mul_left _)).trans_eq ?_
  rw [tsum_mul_left]; ring
theorem eisenstein_rational_mul (hU : ∀ i, UHe (χ i)) (hΦ : IsGlobalBorelSection χ s Φ) (γ : GL (Fin m) K) (g : G K m) :
    BorelEisensteinSum Φ (rationalToAdelicGL₄ K _ γ * g) = BorelEisensteinSum Φ g := by
  have key : ∀ x, Φ (rationalToAdelicGL₄ K _ (rr x) * (rationalToAdelicGL₄ K _ γ * g)) = Φ (rationalToAdelicGL₄ K _ (rr (rg γ x)) * g) := fun x => by
    obtain ⟨b, hb, e⟩ := exists_eq_borel_mul_rr_cl (rr x * γ)
    have e' : rationalToAdelicGL₄ K _ (rr x * γ) = rationalToAdelicGL₄ K _ b * rationalToAdelicGL₄ K _ (rr (cl (rr x * γ))) := by rw [← map_mul, ← e]
    rw [← mul_assoc, ← map_mul, e', mul_assoc, section_rationalBorel_mul hU hΦ hb]
    rfl
  rw [BorelEisensteinSum, tsum_congr key]
  exact (rg γ).tsum_eq fun x => Φ (rationalToAdelicGL₄ K _ (rr x) * g)
theorem eisenstein_scalar_mul {z : IdeleGroup₃ K} {d : ℂ} (hz : ∀ g, Φ (scA z * g) = d * Φ g) (g : G K m) : BorelEisensteinSum Φ (scA z * g) = d * BorelEisensteinSum Φ g := by
  rw [BorelEisensteinSum, BorelEisensteinSum, ← tsum_mul_left]
  exact tsum_congr fun x => by rw [← hz, ← mul_assoc, ← mul_assoc, AutomorphicRepresentationsGL.adelicScalar_comm z (rationalToAdelicGL₄ K _ (rr x))]
theorem sec_a (hΦ : IsGlobalBorelSection χ s Φ) : ∃ z : ℂ, ∀ (τ : ℝ) g, Φ (scA (aI τ) * g) = Complex.exp (z * τ) * Φ g := by
  choose w hw using fun i => (χ i).exp
  refine ⟨∑ i, (w i + AutomorphicRepresentationsGL.dK K * (s i + rhoB m i)), fun τ g => ?_⟩
  have hj : ∀ a b, (jG (scA (aI τ) : G K m)).val a b = (Matrix.diagonal fun _ => ideleToAdele (aI τ : IdeleGroup₃ K)) a b := fun a b => by
    have := _root_.RankinSelbergTheory.vG_scA_eq_diagonal (K := K) (ι := Fin m) (aI τ)
    exact congrFun (congrFun this a) b
  rw [hΦ.2 (scA (aI τ)) (fun _ => aI τ) g (fun a b h => by
      have : a ≠ b := fun e => by subst e; exact lt_irrefl _ h
      rw [hj, diagonal_apply_ne _ this])
    (fun i => by rw [hj, diagonal_apply_eq])]
  congr 1
  rw [Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hw, ideleNorm_archimedeanScalar, add_mul, Complex.exp_add]
  congr 1
  rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), ← Complex.ofReal_exp,
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  congr 1
  push_cast
  ring
end UnitaryWhittaker.B1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.B1
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele jG tG jG_tG_eq_self adelicEmbedding_rational_eq_map)
variable {m : ℕ}
section ring
variable {A B : Type} [CommRing A] [CommRing B]
theorem permMatrix_mul_eq_submatrix₂ (σ : Equiv.Perm (Fin m)) (X : Matrix (Fin m) (Fin m) A) :
    (1 : Matrix (Fin m) (Fin m) A).submatrix σ id * X = X.submatrix σ id := Matrix.ext fun a b => by
  simp [mul_apply, one_apply]
theorem mul_permMatrix_eq_submatrix (σ : Equiv.Perm (Fin m)) (X : Matrix (Fin m) (Fin m) A) :
    X * (1 : Matrix (Fin m) (Fin m) A).submatrix σ.symm id = X.submatrix id σ := Matrix.ext fun a b => by
  rw [mul_apply, Finset.sum_eq_single (σ b) (fun c _ h => ?_) (by simp)]
  · simp [one_apply]
  · have : σ.symm c ≠ b := fun e => h (by rw [← e]; simp)
    simp [one_apply, this]
def pm (σ : Equiv.Perm (Fin m)) : GL (Fin m) A :=
  ⟨(1 : Matrix (Fin m) (Fin m) A).submatrix σ id, (1 : Matrix (Fin m) (Fin m) A).submatrix σ.symm id,
    by rw [mul_permMatrix_eq_submatrix]; exact Matrix.ext fun a b => by simp [one_apply],
    by rw [permMatrix_mul_eq_submatrix₂]; exact Matrix.ext fun a b => by simp [one_apply]⟩
theorem permMatrixGL_conj_apply (σ : Equiv.Perm (Fin m)) (u : GL (Fin m) A) (a b) :
    (pm σ * u * (pm σ)⁻¹).val a b = u.val (σ a) (σ b) := by
  have : (pm σ * u * (pm σ)⁻¹).val = (1 : Matrix (Fin m) (Fin m) A).submatrix σ id * u.val *
      (1 : Matrix (Fin m) (Fin m) A).submatrix σ.symm id := rfl
  rw [this, mul_permMatrix_eq_submatrix, permMatrix_mul_eq_submatrix₂]; rfl
theorem map_permMatrixGL (f : A →+* B) (σ : Equiv.Perm (Fin m)) : GeneralLinearGroup.map f (pm σ) = pm σ :=
  Units.ext (Matrix.ext fun a b => by
    show f ((1 : Matrix (Fin m) (Fin m) A) (σ a) b) = (1 : Matrix (Fin m) (Fin m) B) (σ a) b
    simp [one_apply, apply_ite f])
structure IsTransitiveBelowLt (P : Fin m → Fin m → Prop) : Prop where
  tr : ∀ {a b c}, P a b → P b c → P a c
  lt : ∀ {a b}, P a b → a < b
def Pat (P : Fin m → Fin m → Prop) (M : Matrix (Fin m) (Fin m) A) : Prop := ∀ a b, ¬P a b → M a b = (1 : Matrix (Fin m) (Fin m) A) a b
variable {P : Fin m → Fin m → Prop}
theorem Pat.one : Pat P (1 : Matrix (Fin m) (Fin m) A) := fun _ _ _ => rfl
theorem Pat.mul (hP : IsTransitiveBelowLt P) {M N : Matrix (Fin m) (Fin m) A} (h : Pat P M) (h' : Pat P N) : Pat P (M * N) := fun a b hab => by
  have haa : ¬P a a := fun e => lt_irrefl _ (hP.lt e)
  rw [mul_apply, Finset.sum_eq_single a (fun c _ hc => ?_) (by simp), h a a haa, one_apply_eq, one_mul, h' a b hab]
  by_cases p : P a c
  · have q : ¬P c b := fun e => hab (hP.tr p e)
    have ne : c ≠ b := fun e => hab (e ▸ p)
    rw [h' c b q, one_apply_ne ne, mul_zero]
  · rw [h a c p, one_apply_ne hc.symm, zero_mul]
theorem Pat.map (f : A →+* B) {M : Matrix (Fin m) (Fin m) A} (h : Pat P M) : Pat P (M.map f) := fun a b hab => by
  rw [map_apply, h a b hab]
  simp [one_apply, apply_ite f]
theorem exists_isPatternMatrix_mul_mem (f : A →+* B) {C : Set B} (hC : ∀ x, ∃ q, x + f q ∈ C) (hP : IsTransitiveBelowLt P) {g : Matrix (Fin m) (Fin m) B}
    (hg : Pat P g) (d : ℕ) : ∃ γ : Matrix (Fin m) (Fin m) A, Pat P γ ∧
      ∀ a b, P a b → b.val - a.val ≤ d → (γ.map f * g) a b ∈ C := by
  induction d with
  | zero =>
    refine ⟨1, Pat.one, fun a b h k => ?_⟩
    have := Fin.lt_def.1 (hP.lt h)
    omega
  | succ d ih =>
    obtain ⟨γ, h1, h2⟩ := ih
    choose q hq using hC
    set u := γ.map f * g with hu
    have ru : Pat P u := (h1.map f).mul hP hg
    let X : Matrix (Fin m) (Fin m) A := Matrix.of fun a b => if P a b ∧ b.val - a.val = d + 1 then q (u a b) else 0
    have X0 : ∀ a c, ¬(P a c ∧ c.val - a.val = d + 1) → X a c = 0 := fun a c h => if_neg h
    have pX : Pat P (1 + X) := fun a b h => by
      rw [Matrix.add_apply, X0 a b fun e => h e.1, add_zero]
    refine ⟨(1 + X) * γ, pX.mul hP h1, fun a b k1 k2 => ?_⟩
    rw [Matrix.map_mul, Matrix.mul_assoc, ← hu, Matrix.map_add _ (map_add f), Matrix.map_one _ (map_zero f) (map_one f),
      add_mul, one_mul, Matrix.add_apply, mul_apply]
    have lab := Fin.lt_def.1 (hP.lt k1)
    by_cases e : b.val - a.val = d + 1
    · rw [Finset.sum_eq_single b (fun c _ hc => ?_) (by simp), map_apply, ru b b (fun x => lt_irrefl _ (hP.lt x)), one_apply_eq, mul_one]
      · have : X a b = q (u a b) := if_pos ⟨k1, e⟩
        rw [this]
        exact hq _
      · rw [map_apply, X0 a c fun x => hc (Fin.ext (by have := Fin.lt_def.1 (hP.lt x.1); omega)), map_zero, zero_mul]
    · have le : b.val - a.val ≤ d := by omega
      rw [Finset.sum_eq_zero fun c _ => ?_, add_zero]
      · exact h2 a b k1 le
      · rw [map_apply]
        by_cases x : P a c ∧ c.val - a.val = d + 1
        · have lc := Fin.lt_def.1 (hP.lt x.1)
          have hcb : ¬P c b := fun y => by
            have := Fin.lt_def.1 (hP.lt y)
            omega
          have ne : c ≠ b := fun y => by
            subst y
            omega
          rw [ru c b hcb, one_apply_ne ne, mul_zero]
        · rw [X0 a c x, map_zero, zero_mul]
end ring
end UnitaryWhittaker.B1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.B1
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele jG tG jG_tG_eq_self adelicEmbedding_rational_eq_map)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical νV ColumnRadicalFundamentalDomain jH rG sA GG mem_adelicColumnRadical jH_rG_eq_map adelicGL_embedding_injective mem_ΓL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
variable (K m) in
abbrev AdelicUnipotentGroup := AdelicColumnRadical m K 1
variable (K m) in
abbrev Γn : Subgroup (AdelicUnipotentGroup K m) := (Γ1 K (Fin m)).subgroupOf (AdelicUnipotentGroup K m)
theorem col_iff {A : Type} [CommRing A] {u : GL (Fin m) A} : CellEstimates.MirabolicSeriesAndConstantTerms.Col 1 u ↔ UniT u := by
  constructor
  · exact LocalHarmonicAnalysis.Four.unitriangular_of_columnUnipotent
  · intro h i j hij
    have : j ≤ i := by
      rcases hij with e | e
      · exact Fin.le_def.2 e
      · exact Fin.le_def.2 (by omega)
    rw [h i j this, one_apply]
    simp [eq_comm]
theorem mem_adelicUnipotentGroup {u : GG K m} : u ∈ AdelicUnipotentGroup K m ↔ UniT (jH u) := mem_adelicColumnRadical.trans col_iff
theorem rationalEmbedding_injective₄ : Function.Injective fun η : GL (Fin m) K => (rG η : GG K m) := fun a b h => by
  have := congrArg jH h
  rw [jH_rG_eq_map, jH_rG_eq_map] at this
  refine Units.ext (Matrix.ext fun i j => phi_inj ?_)
  exact congrArg (fun g : GL (Fin m) (AdeleRingProduct K) => g.val i j) this
variable (K m) in
def RationalUnipotentGL : Subgroup (GL (Fin m) K) := (AdelicUnipotentGroup K m).comap rG
theorem uni_rat {η : GL (Fin m) K} : UniT (GeneralLinearGroup.map (φK K) η) ↔ UniT η := by
  refine forall₃_congr fun i j h => ?_
  show φK K (η.val i j) = _ ↔ _
  have : (1 : Matrix (Fin m) (Fin m) (AdeleRingProduct K)) i j = φK K ((1 : Matrix (Fin m) (Fin m) K) i j) := by
    simp [one_apply, apply_ite (φK K)]
  rw [this]
  exact phi_inj.eq_iff
theorem mem_rationalUnipotent_iff {η : GL (Fin m) K} : η ∈ RationalUnipotentGL K m ↔ UniT η := by
  show rG η ∈ AdelicUnipotentGroup K m ↔ _
  rw [mem_adelicUnipotentGroup, jH_rG_eq_map, uni_rat]
theorem NK_le_BK : RationalUnipotentGL K m ≤ BK K m := fun η h i j (hij : j < i) => by
  rw [mem_rationalUnipotent_iff.1 h i j hij.le, one_apply_ne hij.ne']
def Stab (g : GL (Fin m) K) : Subgroup (AdelicUnipotentGroup K m) := (((BK K m).comap (MulAut.conj g).toMonoidHom).map rG).subgroupOf _
theorem mem_Stab {g : GL (Fin m) K} {u : AdelicUnipotentGroup K m} : u ∈ Stab g ↔ ∃ η, g * η * g⁻¹ ∈ BK K m ∧ rG η = u.1 := Iff.rfl
theorem Stab_le (g : GL (Fin m) K) : Stab g ≤ Γn K m := fun x ⟨η, _, e⟩ =>
  Subgroup.mem_subgroupOf.2 (mem_ΓL.2 ⟨η, e⟩)
instance (g : GL (Fin m) K) : Countable (Stab g) := (Subgroup.inclusion_injective (Stab_le g)).countable
instance : DiscreteTopology (Γn K m) :=
  DiscreteTopology.of_continuous_injective (f := fun x : Γn K m => (⟨x.1.1, x.2⟩ : Γ1 K (Fin m)))
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Γ1 K (Fin m) => z.1) h))
instance (g : GL (Fin m) K) : DiscreteTopology (Stab g) :=
  DiscreteTopology.of_continuous_injective (f := Subgroup.inclusion (Stab_le g))
    (continuous_subtype_val.subtype_mk _) (Subgroup.inclusion_injective _)
def Orb {R : Type} (r : R → GL (Fin m) K) (g : GL (Fin m) K) : Set R := {i | ∃ η ∈ RationalUnipotentGL K m, g * η * (r i)⁻¹ ∈ BK K m}
theorem Orb_eq {R : Type} {r : R → GL (Fin m) K} {g g' η : GL (Fin m) K} (hη : η ∈ RationalUnipotentGL K m)
    (h : g * η * g'⁻¹ ∈ BK K m) : Orb r g = Orb r g' := by
  ext γ
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨η⁻¹ * a, mul_mem (inv_mem hη) ha, by convert mul_mem (inv_mem h) e using 1; group⟩
  · rintro ⟨a, ha, e⟩
    exact ⟨η * a, mul_mem hη ha, by convert mul_mem h e using 1; group⟩
def iN (η : RationalUnipotentGL K m) : AdelicUnipotentGroup K m := ⟨rG η.1, η.2⟩
theorem mem_Γn {u : AdelicUnipotentGroup K m} : u ∈ Γn K m ↔ ∃ η : RationalUnipotentGL K m, iN η = u := by
  constructor
  · intro h
    obtain ⟨η, e⟩ := mem_ΓL.1 (Subgroup.mem_subgroupOf.1 h)
    exact ⟨⟨η, show rG η ∈ AdelicUnipotentGroup K m from e ▸ u.2⟩, Subtype.ext e⟩
  · rintro ⟨η, rfl⟩
    exact Subgroup.mem_subgroupOf.2 (mem_ΓL.2 ⟨_, rfl⟩)
theorem orb_reps {R : Type} {r : R → GL (Fin m) K} (hR : ∀ γ, ∃! i, γ * (r i)⁻¹ ∈ BK K m) (g : GL (Fin m) K) :
    ∃ η : Orb r g → AdelicUnipotentGroup K m, RepsOf (Γn K m) (Stab g) η ∧
      ∀ i, ∃ η' ∈ RationalUnipotentGL K m, (η i).1 = rG η' ∧ g * η' * (r i.1)⁻¹ ∈ BK K m := by
  choose η h1 h2 using fun i : Orb r g => i.2
  refine ⟨fun i => ⟨rG (η i), h1 i⟩, ⟨fun i => mem_Γn.2 ⟨⟨_, h1 i⟩, rfl⟩, fun γ hγ => ?_⟩, fun i => ⟨_, h1 i, rfl, h2 i⟩⟩
  obtain ⟨⟨η', m1⟩, e⟩ := mem_Γn.1 hγ
  obtain ⟨i0, k, -⟩ := hR (g * η')
  have oi : i0 ∈ Orb r g := ⟨η', m1, k⟩
  refine ⟨⟨i0, oi⟩, ?_, fun i hi => ?_⟩
  · refine ⟨η' * (η ⟨i0, oi⟩)⁻¹, ?_, ?_⟩
    · change g * (η' * (η ⟨i0, oi⟩)⁻¹) * g⁻¹ ∈ BK K m
      convert mul_mem k (inv_mem (h2 ⟨i0, oi⟩)) using 1; group
    · subst e
      simp [iN, map_mul, map_inv]
  · obtain ⟨x, x1, x2⟩ := mem_Stab.1 hi
    have : x = η' * (η i)⁻¹ := rationalEmbedding_injective₄ (x2.trans (by subst e; simp [iN, map_mul, map_inv]))
    subst this
    have k2 : g * η' * (r i.1)⁻¹ ∈ BK K m := by
      convert mul_mem x1 (h2 i) using 1; group
    exact Subtype.ext ((hR (g * η')).unique k2 k)
end UnitaryWhittaker.B1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.B1
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele jG tG jG_tG_eq_self adelicEmbedding_rational_eq_map)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical νV ColumnRadicalFundamentalDomain jH rG sA GG mem_adelicColumnRadical jH_rG_eq_map adelicGL_embedding_injective mem_ΓL qV)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem bruhatK (γ : GL (Fin m) K) : ∃ σ : Equiv.Perm (Fin m), ∃ b ∈ BK K m, ∃ η ∈ RationalUnipotentGL K m, γ = b * pm σ * η := by
  obtain ⟨u, s, u', σ, h1, h2, h3, h4⟩ := BruhatDecompositionGL.bruhat (Matrix.isUnits_det_units γ)
  let d : Fin m → K := fun a => s a (σ a)
  have d0 : ∀ a, d a ≠ 0 := h3.2
  have sd : s = Matrix.diagonal d * (pm σ : GL (Fin m) K).val := Matrix.ext fun a b => by
    rw [Matrix.diagonal_mul]
    show s a b = d a * (1 : Matrix (Fin m) (Fin m) K) (σ a) b
    by_cases e : b = σ a
    · subst e; simp [d]
    · rw [h3.1 a b e, one_apply_ne (Ne.symm e), mul_zero]
  have dd : (Matrix.diagonal d).det ≠ 0 := by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun a _ => d0 a
  let U : GL (Fin m) K := GeneralLinearGroup.mkOfDetNeZero u h1.det.ne_zero
  let U' : GL (Fin m) K := GeneralLinearGroup.mkOfDetNeZero u' h2.det.ne_zero
  let D : GL (Fin m) K := GeneralLinearGroup.mkOfDetNeZero _ dd
  refine ⟨σ, U * D, mul_mem (NK_le_BK (mem_rationalUnipotent_iff.2 h1)) ?_, U', mem_rationalUnipotent_iff.2 h2, Units.ext ?_⟩
  · exact fun i j (hij : j < i) => diagonal_apply_ne _ hij.ne'
  · show γ.val = u * Matrix.diagonal d * (pm σ : GL (Fin m) K).val * u'
    rw [h4, sd]
    simp only [Matrix.mul_assoc]
theorem Jn_eq_pm_revPerm : (Jn m K) = pm Fin.revPerm := Units.ext (Matrix.ext fun i j => by
  rw [Jn_val]
  show _ = (1 : Matrix (Fin m) (Fin m) K) (Fin.rev i) j
  simp [one_apply, eq_comm])
theorem stab_J {u : AdelicUnipotentGroup K m} (h : u ∈ Stab (Jn m K)) : u = 1 := by
  obtain ⟨η, x1, x2⟩ := mem_Stab.1 h
  have hη : η ∈ RationalUnipotentGL K m := by
    show rG η ∈ AdelicUnipotentGroup K m
    rw [x2]; exact u.2
  have : η = 1 := Units.ext (Matrix.ext fun i j => by
    rcases lt_trichotomy i j with e | e | e
    · have t := mem_rationalBorelSubgroup.1 x1 (show id (Fin.rev j) < id (Fin.rev i) from Fin.rev_lt_rev.2 e)
      have t' : (pm Fin.revPerm * η * (pm Fin.revPerm)⁻¹).val (Fin.rev i) (Fin.rev j) = 0 := by rw [← Jn_eq_pm_revPerm]; exact t
      rw [permMatrixGL_conj_apply] at t'
      simp only [Fin.revPerm_apply, Fin.rev_rev] at t'
      rw [t']
      exact (one_apply_ne e.ne).symm
    · subst e; exact mem_rationalUnipotent_iff.1 hη _ _ le_rfl
    · exact mem_rationalUnipotent_iff.1 hη _ _ e.le)
  subst this
  exact Subtype.ext (by rw [← x2, map_one]; rfl)
theorem ctW {R : Type} [Countable R] {r : R → GL (Fin m) K} (hR : ∀ γ, ∃! i, γ * (r i)⁻¹ ∈ BK K m)
    (T : GL (Fin m) K → AdelicUnipotentGroup K m → ℂ) (cT : ∀ γ, Continuous (T γ))
    (TP : ∀ b ∈ BK K m, ∀ γ, T (b * γ) = T γ)
    (TN : ∀ γ η (u u' : AdelicUnipotentGroup K m), u'.1 = rG η * u.1 → η ∈ RationalUnipotentGL K m → T (γ * η) u = T γ u')
    (hfin : ∫⁻ u in ColumnRadicalFundamentalDomain m K 1, ∑' i, ‖T (r i) u‖ₑ ∂νV m K 1 ≠ ⊤)
    (van : ∀ σ : Equiv.Perm (Fin m), σ ≠ Fin.revPerm → ∀ (ι : Type) (η : ι → AdelicUnipotentGroup K m), RepsOf (Γn K m) (Stab (pm σ)) η →
      ∑' i, ∫⁻ z in ColumnRadicalFundamentalDomain m K 1, ‖T (pm σ) (η i * z)‖ₑ ∂νV m K 1 ≠ ∞ →
      ∑' i, ∫ z in ColumnRadicalFundamentalDomain m K 1, T (pm σ) (η i * z) ∂νV m K 1 = 0) :
    Integrable (T (Jn m K)) (νV m K 1) ∧
      ∫ u in ColumnRadicalFundamentalDomain m K 1, ∑' i, T (r i) u ∂νV m K 1 = ∫ u, T (Jn m K) u ∂νV m K 1 := by
  have hq := qV (F := K) (n := m) 1
  have := hq.1
  have := hq.prob
  have : SFinite (νV m K 1) := inferInstance
  set ν := νV m K 1 with hν
  set F := ColumnRadicalFundamentalDomain m K 1 with hF
  have ms : ∀ i : R, AEMeasurable (fun u => ‖T (r i) u‖ₑ) (ν.restrict F) := fun i =>
    (cT _).measurable.enorm.aemeasurable
  have hfin' := hfin
  rw [lintegral_tsum ms] at hfin
  rw [integral_tsum (fun i : R => (cT _).aestronglyMeasurable) hfin]
  set a : R → ℂ := fun i => ∫ u in F, T (r i) u ∂ν with ha
  have sa : Summable a := E6.summable_of_enorm (fun i => enorm_integral_le_lintegral_enorm _) hfin
  have orb : ∀ g, ∃ η : Orb r g → AdelicUnipotentGroup K m, RepsOf (Γn K m) (Stab g) η ∧
      ∑' i : Orb r g, a i = ∑' i, ∫ z in F, T g (η i * z) ∂ν ∧
      ∑' i, ∫⁻ z in F, ‖T g (η i * z)‖ₑ ∂ν ≠ ∞ := fun g => by
    obtain ⟨η, r1, r2⟩ := orb_reps hR g
    have e : ∀ i z, T g (η i * z) = T (r i.1) z := fun i z => by
      obtain ⟨η', m', e1, e2⟩ := r2 i
      rw [← TN g η' z _ (by rw [← e1]; rfl) m', ← TP _ e2 (r i.1), inv_mul_cancel_right]
    refine ⟨η, r1, by simp only [e, ha], ?_⟩
    simp only [e]
    exact ne_top_of_le_ne_top hfin (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun i : R => ∫⁻ z in F, ‖T (r i) z‖ₑ ∂ν)
  have self : ∀ i : R, i ∈ Orb r (r i) := fun i => ⟨1, one_mem _, by simp [one_mem]⟩
  have fib : ∀ g, {i : R | Orb r (r i) = Orb r g} = Orb r g := fun g => Set.ext fun i =>
    ⟨fun h => (show Orb r (r i) = _ from h) ▸ self i, fun ⟨η, m', e⟩ => (Orb_eq m' e).symm⟩
  set b : Set R → ℂ := fun S => ∑' i : {i : R | Orb r (r i) = S}, a i with hb
  have tot : ∑' i, a i = ∑' S, b S := by
    set e := Equiv.sigmaFiberEquiv fun i : R => Orb r (r i)
    rw [← e.tsum_eq]
    exact (e.summable_iff.2 sa).tsum_sigma
  have bO : ∀ g, b (Orb r g) = ∑' i : Orb r g, a i := fun g => tsum_congr_set_coe a (fib g)
  have cls : ∀ S, b S = 0 ∨ S = Orb r (Jn m K) := fun S => by
    rcases isEmpty_or_nonempty {i : R | Orb r (r i) = S} with h | ⟨⟨i, hi⟩⟩
    · exact .inl tsum_empty
    obtain ⟨σ, b', hb', η, hη, e⟩ := bruhatK (r i)
    have e0 : pm σ * η * (r i)⁻¹ = b'⁻¹ := by rw [e]; group
    have e1 : S = Orb r (pm σ) := (show Orb r (r i) = S from hi).symm.trans (Orb_eq (η := η) hη (by
      rw [e0]; exact inv_mem hb')).symm
    by_cases c : σ = Fin.revPerm
    · exact .inr (by rw [e1, c, Jn_eq_pm_revPerm])
    · obtain ⟨η, r1, r2, r3⟩ := orb (pm σ)
      exact .inl (by rw [e1, bO, r2]; exact van σ c _ η r1 r3)
  rw [tot]
  rw [tsum_eq_single (Orb r (Jn m K)) fun S hS => (cls S).resolve_right hS, bO]
  obtain ⟨η, r1, r2, r3⟩ := orb (Jn m K)
  let e : Orb r (Jn m K) ≃ Γn K m :=
    Equiv.ofBijective (fun i => ⟨η i, r1.1 i⟩) ⟨fun i i' h => (r1.2 _ (r1.1 i)).unique (by simp [one_mem])
      (by rw [show η i = η i' from congrArg Subtype.val h]; simp [one_mem]), fun γ => by
        obtain ⟨i, hi, -⟩ := r1.2 _ γ.2
        exact ⟨i, Subtype.ext (mul_inv_eq_one.1 (stab_J hi)).symm⟩⟩
  have int : Integrable (T (Jn m K)) ν := ⟨(cT _).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_enorm, hq.2.1.lintegral_eq_tsum'', ← e.tsum_eq]; exact r3.lt_top⟩
  refine ⟨int, ?_⟩
  rw [r2, hq.2.1.integral_eq_tsum'' _ int, ← e.tsum_eq]
  rfl
end UnitaryWhittaker.B1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.B1
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele jG tG jG_tG_eq_self adelicEmbedding_rational_eq_map)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical νV ColumnRadicalFundamentalDomain jH rG sA GG mem_adelicColumnRadical jH_rG_eq_map adelicGL_embedding_injective mem_ΓL qV)
open LocalHarmonicAnalysis.Red (IsUpperUnitriangularGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
def cj (σ : Equiv.Perm (Fin m)) (v : AdelicUnipotentGroup K m) : GL (Fin m) (AdeleRingProduct K) := pm σ * jH v.1 * (pm σ)⁻¹
theorem weylConj_mul (σ : Equiv.Perm (Fin m)) (a b : AdelicUnipotentGroup K m) : cj σ (a * b) = cj σ a * cj σ b := by
  simp only [cj, Subgroup.coe_mul, map_mul]; group
theorem weylConj_inv (σ : Equiv.Perm (Fin m)) (a : AdelicUnipotentGroup K m) : cj σ a⁻¹ = (cj σ a)⁻¹ := by
  simp only [cj, Subgroup.coe_inv, map_inv]; group
theorem continuous_weylConj (σ : Equiv.Perm (Fin m)) : Continuous (cj (K := K) σ) :=
  (continuous_const.mul (LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosedEmbedding_jH.continuous.comp continuous_subtype_val)).mul continuous_const
def UnipotentInterWeylConj (σ : Equiv.Perm (Fin m)) : Subgroup (AdelicUnipotentGroup K m) where
  carrier := {v | UniT (cj σ v)}
  mul_mem' {a b} ha hb := by
    show UniT _
    rw [weylConj_mul]; exact UniT.mul ha hb
  one_mem' := by
    show UniT _
    have : cj (K := K) σ 1 = 1 := by simp [cj]
    rw [this]; exact fun _ _ _ => rfl
  inv_mem' {a} ha := by
    show UniT _
    rw [weylConj_inv]; exact UniT.inv ha
theorem mem_unipotentInterWeylConj {σ : Equiv.Perm (Fin m)} {v : AdelicUnipotentGroup K m} : v ∈ UnipotentInterWeylConj σ ↔ UniT (cj σ v) := Iff.rfl
theorem isClosed_unipotentInterWeylConj (σ : Equiv.Perm (Fin m)) : IsClosed (UnipotentInterWeylConj (K := K) σ : Set (AdelicUnipotentGroup K m)) := by
  obtain ⟨wt, hw⟩ := SymplecticTransfer.exists_strictAnti (Fin m)
  have : (UnipotentInterWeylConj (K := K) σ : Set (AdelicUnipotentGroup K m)) = (fun v => (cj σ v).val) ⁻¹' {M | Rad wt M} :=
    Set.ext fun v => isUnitriangular_iff_radical hw
  rw [this]
  exact (rad_closed wt).preimage (Units.continuous_val.comp (continuous_weylConj σ))
instance (σ : Equiv.Perm (Fin m)) : LocallyCompactSpace (UnipotentInterWeylConj (K := K) σ) := (isClosed_unipotentInterWeylConj σ).locallyCompactSpace
theorem weylConj_rational (σ : Equiv.Perm (Fin m)) (η : GL (Fin m) K) (v : AdelicUnipotentGroup K m) (h : v.1 = rG η) :
    cj σ v = GeneralLinearGroup.map (φK K) (pm σ * η * (pm σ)⁻¹) := by
  rw [cj, h, jH_rG_eq_map, map_mul, map_mul, map_inv, map_permMatrixGL]
theorem stabilizer_le_unipotentInterWeylConj (σ : Equiv.Perm (Fin m)) : Stab (K := K) (pm σ) ≤ UnipotentInterWeylConj σ := fun u hu => by
  obtain ⟨η, x1, x2⟩ := mem_Stab.1 hu
  have hη : UniT η := mem_rationalUnipotent_iff.1 (show rG η ∈ AdelicUnipotentGroup K m by rw [x2]; exact u.2)
  rw [mem_unipotentInterWeylConj, weylConj_rational σ η u x2.symm, uni_rat]
  intro i j hij
  rcases hij.eq_or_lt with rfl | e
  · rw [permMatrixGL_conj_apply, hη _ _ le_rfl]; simp
  · rw [one_apply_ne e.ne']
    exact mem_rationalBorelSubgroup.1 x1 e
def Pσ (σ : Equiv.Perm (Fin m)) (x y : Fin m) : Prop := x < y ∧ σ.symm x < σ.symm y
theorem isTransitiveBelowLt_permPattern (σ : Equiv.Perm (Fin m)) : IsTransitiveBelowLt (Pσ σ) := ⟨fun h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩, fun h => h.1⟩
theorem Pat.det {A : Type} [CommRing A] {P : Fin m → Fin m → Prop} (hP : IsTransitiveBelowLt P) {M : Matrix (Fin m) (Fin m) A} (h : Pat P M) :
    M.det = 1 := by
  have bt : M.IsUpperTriangular := fun a b (e : b < a) => by
    rw [h a b fun x => lt_asymm e (hP.lt x), one_apply_ne e.ne']
  rw [det_of_upperTriangular bt]
  refine Finset.prod_eq_one fun a _ => ?_
  rw [h a a fun x => lt_irrefl _ (hP.lt x), one_apply_eq]
theorem pattern_Vs {σ : Equiv.Perm (Fin m)} (v : UnipotentInterWeylConj (K := K) σ) : Pat (Pσ σ) (jH v.1.1).val := fun x y hxy => by
  have hu : UniT (jH v.1.1) := mem_adelicUnipotentGroup.1 v.1.2
  rcases lt_or_ge x y with e | e
  · have l : σ.symm y ≤ σ.symm x := by
      by_contra c
      exact hxy ⟨e, not_le.1 c⟩
    have := (mem_unipotentInterWeylConj.1 v.2) _ _ l
    rw [cj, permMatrixGL_conj_apply] at this
    simp only [Equiv.apply_symm_apply] at this
    rw [this, one_apply_ne, one_apply_ne e.ne]
    exact fun c => e.ne (σ.symm.injective c)
  · exact hu _ _ e
theorem exists_isQ_stab_Vs (σ : Equiv.Perm (Fin m)) : ∃ ν E, IsQ (Stab (K := K) (pm σ)) (UnipotentInterWeylConj σ) ν E := by
  obtain ⟨C₀, c1, c3⟩ := LocalHarmonicAnalysis.FlathNumberField.cocompact_field_in_adeles (K := K)
  obtain ⟨K₀, k1, l1⟩ := WhittakerFunctionals.cpt_GL (ι := Fin m) ((c1.insert 0).insert 1)
  have emb : IsClosedEmbedding fun v : UnipotentInterWeylConj (K := K) σ => jH v.1.1 :=
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosedEmbedding_jH.comp ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosed_adelicUnipotentRadicalGL _).isClosedEmbedding_subtypeVal.comp (isClosed_unipotentInterWeylConj σ).isClosedEmbedding_subtypeVal)
  refine WhittakerFunctionals.exists_quotient_measure_of_cocompact (emb.isCompact_preimage k1) fun v => ?_
  have hP := isTransitiveBelowLt_permPattern σ
  obtain ⟨γ₀, p1, p2⟩ := exists_isPatternMatrix_mul_mem (φK K) c3 hP (pattern_Vs v) m
  have d1 : γ₀.det = 1 := Pat.det hP p1
  let η : GL (Fin m) K := GeneralLinearGroup.mkOfDetNeZero γ₀ (by rw [d1]; exact one_ne_zero)
  have hη : η ∈ RationalUnipotentGL K m := mem_rationalUnipotent_iff.2 fun i j hij => p1 i j fun x => absurd x.1 (not_lt.2 hij)
  let u : AdelicUnipotentGroup K m := ⟨rG η, hη⟩
  have hs : u ∈ Stab (K := K) (pm σ) := mem_Stab.2 ⟨η, fun a b (e : b < a) => by
    rw [permMatrixGL_conj_apply]
    have := p1 (σ a) (σ b) fun x => lt_asymm e (by simpa using x.2)
    show γ₀ (σ a) (σ b) = 0
    rw [this, one_apply_ne fun c => e.ne' (σ.injective c)], rfl⟩
  refine ⟨⟨u, stabilizer_le_unipotentInterWeylConj σ hs⟩, hs, ?_⟩
  show jH (rG η * v.1.1) ∈ K₀
  have e : jH (rG η * v.1.1) = GeneralLinearGroup.map (φK K) η * jH v.1.1 := by rw [map_mul, jH_rG_eq_map]
  rw [e]
  have pp : Pat (Pσ σ) (γ₀.map (φK K) * (jH v.1.1).val) := (p1.map _).mul hP (pattern_Vs v)
  refine l1 _ (Pat.det hP pp) fun a b => ?_
  show (γ₀.map (φK K) * (jH v.1.1).val) a b ∈ _
  by_cases h : Pσ σ a b
  · exact .inr (.inr (p2 a b h (by have := b.2; omega)))
  · rw [pp a b h]
    by_cases c : a = b
    · subst c; exact .inl (one_apply_eq a)
    · exact .inr (.inl (one_apply_ne c))
def xE (i j : Fin m) (h : i ≠ j) (t : AdeleRingProduct K) : GL (Fin m) (AdeleRingProduct K) :=
  ⟨transvection i j t, transvection i j (-t), by rw [transvection_mul_transvection_same i j h]; simp,
    by rw [transvection_mul_transvection_same i j h]; simp⟩
theorem xE_val_apply (i j : Fin m) (h : i ≠ j) (t : AdeleRingProduct K) (a b) :
    (xE i j h t).val a b = (1 : Matrix (Fin m) (Fin m) (AdeleRingProduct K)) a b + if i = a ∧ j = b then t else 0 := by
  show (1 + Matrix.single i j t) a b = _
  rw [Matrix.add_apply, Matrix.single_apply]
def xG (i j : Fin m) (h : i ≠ j) (t : AdeleRingProduct K) : GG K m := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mk1 (xE i j h t) (det_transvection_of_ne i j h t)
theorem jH_xG_eq_xE (i j : Fin m) (h : i ≠ j) (t : AdeleRingProduct K) : jH (xG i j h t) = xE i j h t := LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH_mk1_eq_self _ _
theorem rootElement_mem_adelicUnipotentGroup {i j : Fin m} (h : i < j) (t : AdeleRingProduct K) : xG i j h.ne t ∈ AdelicUnipotentGroup K m := mem_adelicUnipotentGroup.2 fun a b hab => by
  rw [jH_xG_eq_xE, xE_val_apply, if_neg (fun e : i = a ∧ j = b => by obtain ⟨rfl, rfl⟩ := e; exact absurd hab (not_le.2 h)), add_zero]
theorem rootElement_mem_unipotentInterWeylConj {σ : Equiv.Perm (Fin m)} {i j : Fin m} (h : Pσ σ i j) (t : AdeleRingProduct K) :
    (⟨xG i j h.1.ne t, rootElement_mem_adelicUnipotentGroup h.1 t⟩ : AdelicUnipotentGroup K m) ∈ UnipotentInterWeylConj σ := mem_unipotentInterWeylConj.2 fun a b hab => by
  rw [cj, permMatrixGL_conj_apply, jH_xG_eq_xE, xE_val_apply, if_neg (fun e : i = σ a ∧ j = σ b => absurd (show σ.symm j ≤ σ.symm i by simpa [e.1, e.2] using hab) (not_le.2 h.2))]
  simp [one_apply]
theorem sA_x {i j : Fin m} (h : i ≠ j) (hj : (j : ℕ) = i + 1) (t : AdeleRingProduct K) : sA (xG i j h t) = t := by
  rw [sA, jH_xG_eq_xE, superdiagonalSum_fin, Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun b _ => ?_) (by simp),
    Finset.sum_eq_single j (fun b _ hb => ?_) (by simp), if_pos hj, xE_val_apply, one_apply_ne h, if_pos ⟨rfl, rfl⟩, zero_add]
  · split_ifs with c
    · rw [xE_val_apply, one_apply_ne (fun e => by subst e; omega), if_neg fun e => hb e.2.symm, add_zero]
    · rfl
  · split_ifs with c
    · rw [xE_val_apply, one_apply_ne (fun e => by subst e; omega), if_neg fun e => ha e.1.symm, add_zero]
    · rfl
theorem exists_asc (hm : 0 < m) {σ : Equiv.Perm (Fin m)} (hσ : σ ≠ Fin.revPerm) :
    ∃ i j : Fin m, (j : ℕ) = i + 1 ∧ Pσ σ i j := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  by_contra H
  push_neg at H
  have st : StrictMono (fun a => Fin.rev (σ.symm a)) := Fin.strictMono_iff_lt_succ.2 fun i => by
    have h1 : (i.castSucc : Fin (n + 1)) < i.succ := Fin.castSucc_lt_succ
    have h2 : ¬ σ.symm i.castSucc < σ.symm i.succ := fun e => H _ _ (by simp) ⟨h1, e⟩
    have h3 : σ.symm i.succ ≠ σ.symm i.castSucc := fun e => h1.ne (σ.symm.injective e).symm
    exact Fin.rev_lt_rev.2 (lt_of_le_of_ne (not_lt.1 h2) h3)
  have id' : (fun a => Fin.rev (σ.symm a)) = id := (st.range_inj strictMono_id).1 (by
    rw [Set.range_id]
    exact (Fin.revPerm.surjective.comp σ.symm.surjective).range_eq)
  refine hσ (Equiv.ext fun a => ?_)
  have := congrFun id' (σ a)
  simp only [Equiv.symm_apply_apply, id] at this
  rw [← this]; simp
end UnitaryWhittaker.B1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.B1
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele jG tG jG_tG_eq_self adelicEmbedding_rational_eq_map)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical νV ColumnRadicalFundamentalDomain jH rG sA GG mem_adelicColumnRadical jH_rG_eq_map adelicGL_embedding_injective mem_ΓL qV IsNondegenerateAdeleCharacter)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {χ : Fin m → Hecke K} {s : Fin m → ℂ} {Φ : G K m → ℂ}
  {ψ : AddChar (AdeleRingProduct K) ℂ}
def TT (ψ : AddChar (AdeleRingProduct K) ℂ) (Φ : G K m → ℂ) (g : G K m) (γ : GL (Fin m) K) (u : AdelicUnipotentGroup K m) : ℂ :=
  Φ (rationalToAdelicGL₄ K _ γ * u.1.1 * g) * conj (ψ (sA u.1))
theorem psi_rat (hps : IsNondegenerateAdeleCharacter ψ) (η : GL (Fin m) K) : ψ (sA (rG η : GG K m)) = 1 := by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_rat]; exact hps.rat _
theorem TT_cont (hps : IsNondegenerateAdeleCharacter ψ) (cΦ : Continuous Φ) (g : G K m) (γ : GL (Fin m) K) : Continuous (TT ψ Φ g γ) :=
  (cΦ.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const)).mul
    (Complex.continuous_conj.comp (hps.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val)))
theorem TT_P (hU : ∀ i, UHe (χ i)) (hΦ : IsGlobalBorelSection χ s Φ) (g : G K m) {b : GL (Fin m) K} (hb : b ∈ BK K m) (γ : GL (Fin m) K) :
    TT ψ Φ g (b * γ) = TT ψ Φ g γ := funext fun u => by
  simp only [TT, map_mul, mul_assoc, section_rationalBorel_mul hU hΦ hb]
theorem TT_N (hps : IsNondegenerateAdeleCharacter ψ) (g : G K m) (γ : GL (Fin m) K) {η : GL (Fin m) K} {u u' : AdelicUnipotentGroup K m} (h : u'.1 = rG η * u.1)
    (hη : η ∈ RationalUnipotentGL K m) : TT ψ Φ g (γ * η) u = TT ψ Φ g γ u' := by
  have e1 : u'.1.1 = rationalToAdelicGL₄ K _ η * u.1.1 := by rw [h]; rfl
  have e2 : sA u'.1 = sA (rG η : GG K m) + sA u.1 := by rw [h]; exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_mul hη u.2
  simp only [TT, map_mul, e1, e2, AddChar.map_add_eq_mul, psi_rat hps, one_mul, mul_assoc]
theorem sec_N (hΦ : IsGlobalBorelSection χ s Φ) {n : G K m} (hn : UniT (jG n)) (g : G K m) : Φ (n * g) = Φ g := by
  have := hΦ.2 n (fun _ => 1) g (fun a b h => by
      rw [hn a b (le_of_lt h), one_apply_ne (fun e => by subst e; exact lt_irrefl _ h)]) fun i => by
    rw [hn i i le_rfl, one_apply_eq, map_one]
  rw [this]
  simp [ideleNorm_one₂]
theorem van_T (hm : 0 < m) (hU : ∀ i, UHe (χ i)) (hΦ : IsGlobalBorelSection χ s Φ) (hps : IsNondegenerateAdeleCharacter ψ) (g : G K m) {σ : Equiv.Perm (Fin m)}
    (hσ : σ ≠ Fin.revPerm) (ι : Type) (η : ι → AdelicUnipotentGroup K m) (hr : RepsOf (Γn K m) (Stab (pm σ)) η)
    (hi : ∑' i, ∫⁻ z in ColumnRadicalFundamentalDomain m K 1, ‖TT ψ Φ g (pm σ) (η i * z)‖ₑ ∂νV m K 1 ≠ ∞) :
    ∑' i, ∫ z in ColumnRadicalFundamentalDomain m K 1, TT ψ Φ g (pm σ) (η i * z) ∂νV m K 1 = 0 := by
  obtain ⟨ν, E, q⟩ := exists_isQ_stab_Vs (K := K) σ
  have hq := qV (F := K) (n := m) 1
  have := hq.1
  have : SFinite (νV m K 1) := inferInstance
  refine EisensteinContinuation.L.orbit_zero hq.2.1 (Stab_le _) hr q (fun δ hδ u => ?_) (TT_cont hps hΦ.1 g _).measurable
    (fun δ hδ z => ?_) hi fun y => ?_
  · have d := stabilizer_le_unipotentInterWeylConj σ hδ
    exact ⟨fun h => mul_mem (mul_mem d h) (inv_mem d), fun h => by
      simpa [mul_assoc] using mul_mem (mul_mem (inv_mem d) h) d⟩
  · obtain ⟨x, x1, x2⟩ := mem_Stab.1 hδ
    have hx : x ∈ RationalUnipotentGL K m := by
      show rG x ∈ AdelicUnipotentGroup K m
      rw [x2]; exact δ.2
    rw [← TT_N hps g (pm σ) (u := z) (u' := δ * z) (by rw [Subgroup.coe_mul, x2]) hx]
    have : pm σ * x = (pm σ * x * (pm σ)⁻¹) * pm σ := by group
    rw [this, TT_P hU hΦ g x1]
  obtain ⟨i, j, hj, hP⟩ := exists_asc hm hσ
  obtain ⟨t, ht⟩ : ∃ t, ψ t ≠ 1 := by
    by_contra c
    push_neg at c
    exact one_ne_zero (hps.nd 1 fun y => c _)
  let x : UnipotentInterWeylConj (K := K) σ := ⟨⟨xG i j hP.1.ne t, rootElement_mem_adelicUnipotentGroup hP.1 t⟩, rootElement_mem_unipotentInterWeylConj hP t⟩
  have sx : sA x.1.1 = t := sA_x hP.1.ne hj t
  have key : ∀ e : UnipotentInterWeylConj (K := K) σ, TT ψ Φ g (pm σ) (e.1 * y) = conj (ψ (sA e.1.1)) * TT ψ Φ g (pm σ) y := fun e => by
    let n : G K m := rationalToAdelicGL₄ K _ (pm σ) * e.1.1.1 * (rationalToAdelicGL₄ K _ (pm σ))⁻¹
    have hn : UniT (jG n) := by
      have : jG n = cj σ e.1 := by
        simp only [n, map_mul, map_inv, adelicEmbedding_rational_eq_map, map_permMatrixGL]
        rfl
      rw [this]; exact e.2
    have e1 : rationalToAdelicGL₄ K _ (pm σ) * (e.1 * y).1.1 * g = n * (rationalToAdelicGL₄ K _ (pm σ) * y.1.1 * g) := by
      simp only [n, Subgroup.coe_mul]; group
    have e2 : sA (e.1 * y).1 = sA e.1.1 + sA y.1 := LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_mul e.1.2 y.2
    rw [TT, e1, sec_N hΦ hn, e2, AddChar.map_add_eq_mul, map_mul, TT]
    ring
  simp only [key]
  rw [integral_mul_const]
  have z0 : ∫ e in E, conj (ψ (sA e.1.1)) ∂ν = 0 := by
    refine q.integral_eq_zero (f := fun e => conj (ψ (sA e.1.1))) (x := x) (c := conj (ψ t)) (fun γ hγ u => ?_) ?_ fun u => ?_
    · obtain ⟨w, -, w2⟩ := mem_Stab.1 hγ
      have e2 : sA (γ * u).1.1 = sA (rG w : GG K m) + sA u.1.1 := by
        have := LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_mul (w2 ▸ γ.1.2 : (rG w : GG K m) ∈ AdelicUnipotentGroup K m) u.1.2
        rw [← this, w2]; rfl
      simp only [e2, AddChar.map_add_eq_mul, psi_rat hps, one_mul]
    · intro c
      apply ht
      have := congrArg conj c
      simpa using this
    · have e2 : sA (u * x).1.1 = sA u.1.1 + sA x.1.1 := LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_mul u.1.2 x.1.2
      simp only [e2, sx, AddChar.map_add_eq_mul, map_mul]
      ring
  rw [z0, zero_mul]
end UnitaryWhittaker.B1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.B1
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele eR eC jG eA aT eU adK LogIdeleNorm AdelicMaximalCompact₂ tG jG_tG_eq_self adelicEmbedding_rational_eq_map)
open LocalHarmonicAnalysis.Red (dU IsUpperUnitriangularGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {Φ : G K m → ℂ}
theorem ht3 {u y : GL (Fin m) (AdeleRingProduct K)} {Cu Cy : ℝ} (hu : ht u ≤ Cu) (hy : ht y ≤ Cy) (t : Fin m → ℝ) {T : ℝ} (T0 : 0 ≤ T)
    (ht' : ∀ i, t i ≤ T) : ht (u * aT t * y) ≤ Cu * ((m + 1) * Real.exp T) * Cy := by
  have o1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht u
  have o2 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht y
  have o3 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (u * aT t)
  have o4 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (aT t : GL (Fin m) (AdeleRingProduct K))
  have e1 : (1 : ℝ) ≤ Real.exp T := Real.one_le_exp T0
  have e2 : 1 + ∑ i, Real.exp (t i) ≤ (m + 1) * Real.exp T := by
    have : ∑ i, Real.exp (t i) ≤ m * Real.exp T := by
      calc _ ≤ ∑ i : Fin m, Real.exp T := Finset.sum_le_sum fun i _ => Real.exp_le_exp.2 (ht' i)
        _ = _ := by simp
    linarith
  have b1 : ht (u * aT t) ≤ Cu * ((m + 1) * Real.exp T) :=
    (UnitaryWhittaker.AdelicUnitaryHeight.ht_mul _ _).trans (mul_le_mul hu ((ht_aT t).trans e2) (by linarith) (by linarith))
  exact (UnitaryWhittaker.AdelicUnitaryHeight.ht_mul _ _).trans (mul_le_mul b1 hy (by linarith) (mul_nonneg (by linarith) (by positivity)))
theorem mg (hm : 0 < m) {c C : ℝ} {r : ℕ} (h : IsBorelSectionBound c C r Φ) {z : ℂ}
    (hz : ∀ (τ : ℝ) g, BorelEisensteinSum Φ (scA (aI τ) * g) = Complex.exp (z * τ) * BorelEisensteinSum Φ g)
    (hr : ∀ γ g, BorelEisensteinSum Φ (rationalToAdelicGL₄ K _ γ * g) = BorelEisensteinSum Φ g) : ∃ r' B, HasModerateGrowth₃ r' B (BorelEisensteinSum Φ) := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin m)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin m) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  obtain ⟨ω, E, c', ρ, h1, h2, h3, h4⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel1 P
  have hS : IsCompact (LocalHarmonicAnalysis.Red.dU '' E * (LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K (Fin m) : Set _)) := (h2.image LocalHarmonicAnalysis.Red.continuous_dU).mul (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ)
  obtain ⟨A, A0, hA⟩ := RankinSelbergTheory.C2.up_dd' h1 h3 hS c'
  obtain ⟨Cu, cu, hCu⟩ := ht_cpt h1
  obtain ⟨Cu', cu', hCu'⟩ := ht_cpt h1.inv
  obtain ⟨Cy, cy, hCy⟩ := ht_cpt hS
  obtain ⟨Cy', cy', hCy'⟩ := ht_cpt hS.inv
  set B₀ := C * ∑' x : RationalBorelCosets K m, uu c x with hB₀
  have B0 : 0 ≤ B₀ := mul_nonneg h.2.1 (tsum_nonneg (cosetMajorant_nonneg c))
  set A₁ := max A 1 with hA₁
  have a1 : 1 ≤ A₁ := le_max_right _ _
  set C₃ := Cu * Cy * Cu' * Cy' * (m + 1) ^ 2 * Real.exp |ρ| * A₁ ^ (m + 1) with hC₃
  have C30 : 0 ≤ C₃ := by positivity
  set q := ⌈|z.re|⌉₊ with hq
  refine ⟨(m + 1) * r + q, B₀ * C₃ ^ r, fun h' => ?_⟩
  set M := max (max 1 (max (dd h')⁻¹ (dd' h')⁻¹)) (max (ad h') (ad h')⁻¹) with hM
  have M1 : 1 ≤ M := le_max_of_le_left (le_max_left _ _)
  have Md : (dd' h')⁻¹ ≤ M := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have Ma : ad h' ≤ M := le_max_of_le_right (le_max_left _ _)
  have Ma' : (ad h')⁻¹ ≤ M := le_max_of_le_right (le_max_right _ _)
  set g := (pj h').1 with hg
  have g1 : ad g = 1 := absDet_normOneProjection h'
  have ld : (LocalHarmonicAnalysis.FlathNumberField.adK χ).LogDet₂ (jG g) = 0 := by
    rw [LocalHarmonicAnalysis.FlathNumberField.AD.LogDet₂, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]
    show LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm _ = 0
    rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, show abI (adelicDet g) = 1 from g1, Real.log_one]
  obtain ⟨γ, u, hu, t, d, hd, k, hk, ho, hρ, e⟩ := h4 _ ld
  have e' : jG (rationalToAdelicGL₄ K _ γ * g) = u * aT t * (LocalHarmonicAnalysis.Red.dU d * k) := by
    rw [map_mul, adelicEmbedding_rational_eq_map, ← e]; rfl
  have y1 : LocalHarmonicAnalysis.Red.dU d * k ∈ LocalHarmonicAnalysis.Red.dU '' E * (LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K (Fin m) : Set _) := ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  set y := LocalHarmonicAnalysis.Red.dU d * k with hy
  have dd2 : dd' h' = mv (iT g) := by rw [dd', dd, pj_iT_fst]
  have dp := dd'_pos h'
  have up : ∀ i, mv (iT g) ≤ A * Real.exp (-t i) := fun i => by
    have := hA _ u hu t _ y1 ho e' i
    rwa [adelicInvTranspose_mul, iT_ratG, mv_rat] at this
  set T := Real.log (A₁ * M) with hT
  have AM : 1 ≤ A₁ * M := one_le_mul_of_one_le_of_one_le a1 M1
  have T0 : 0 ≤ T := Real.log_nonneg AM
  have eT : Real.exp T = A₁ * M := Real.exp_log (by linarith)
  have tT : ∀ i, t i ≤ T := fun i => by
    rw [← Real.exp_le_exp, eT]
    have a := up i
    rw [← dd2, Real.exp_neg] at a
    have b : Real.exp (t i) ≤ A * (dd' h')⁻¹ := by
      have p := Real.exp_pos (t i)
      rw [← div_eq_mul_inv, le_div_iff₀ dp]
      calc _ ≤ Real.exp (t i) * (A * (Real.exp (t i))⁻¹) := mul_le_mul_of_nonneg_left a p.le
        _ = A := by field_simp
    exact b.trans (mul_le_mul (le_max_left _ _) Md (by positivity) (by linarith))
  have tW : ∀ i, -t i ≤ |ρ| + m * T := fun i => by
    have s1 := Finset.add_sum_erase Finset.univ t (Finset.mem_univ i)
    have s2 : ∑ j ∈ Finset.univ.erase i, t j ≤ (m - 1 : ℕ) * T := by
      calc _ ≤ ∑ j ∈ Finset.univ.erase i, T := Finset.sum_le_sum fun j _ => tT j
        _ = _ := by simp
    have s3 : ((m - 1 : ℕ) : ℝ) * T ≤ m * T := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) T0
    have s4 := (abs_le.1 hρ).1
    have s5 := le_abs_self ρ
    linarith
  set W := |ρ| + m * T with hW
  have W0 : 0 ≤ W := by positivity
  have H1 : ht (jG (rationalToAdelicGL₄ K _ γ * g)) ≤ Cu * ((m + 1) * Real.exp T) * Cy := by
    rw [e']; exact ht3 (hCu u hu) (hCy y y1) t T0 tT
  have H2 : ht (jG (rationalToAdelicGL₄ K _ γ * g))⁻¹ ≤ Cy' * ((m + 1) * Real.exp W) * Cu' := by
    have : (jG (rationalToAdelicGL₄ K _ γ * g))⁻¹ = y⁻¹ * aT (-t) * u⁻¹ := by
      rw [e', ← LocalHarmonicAnalysis.FlathNumberField.aT_inv]; group
    rw [this]
    exact ht3 (hCy' _ (inv_mem_inv.2 y1)) (hCu' _ (inv_mem_inv.2 hu)) _ W0 tW
  have HH : Hh (jG (rationalToAdelicGL₄ K _ γ * g)) ≤ C₃ * M ^ (m + 1) := by
    have o := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (jG (rationalToAdelicGL₄ K _ γ * g))
    have o' := UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (jG (rationalToAdelicGL₄ K _ γ * g))⁻¹
    have e1 : Real.exp T * Real.exp W = Real.exp |ρ| * (A₁ * M) ^ (m + 1) := by
      rw [← Real.exp_add, show T + W = |ρ| + (m + 1 : ℕ) * T by rw [hW]; push_cast; ring, Real.exp_add, Real.exp_nat_mul, eT]
    calc _ ≤ (Cu * ((m + 1) * Real.exp T) * Cy) * (Cy' * ((m + 1) * Real.exp W) * Cu') :=
          mul_le_mul H1 H2 (by linarith) (by linarith [o])
      _ = Cu * Cy * Cu' * Cy' * (m + 1) ^ 2 * (Real.exp T * Real.exp W) := by ring
      _ = _ := by rw [e1, hC₃, mul_pow]; ring
  have Eg : ‖BorelEisensteinSum Φ g‖ ≤ B₀ * (C₃ * M ^ (m + 1)) ^ r := by
    rw [← hr γ g]
    exact (norm_eisenstein_le h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [one_le_symmetricHeight (jG (rationalToAdelicGL₄ K _ γ * g))]) HH r) B0)
  set τ := AutomorphicRepresentationsGL.tG h' with hτ
  have eh : h' = scA (aI τ) * g := by
    show h' = scA (aI τ) * (scA (aI (-τ)) * h')
    rw [← mul_assoc, ← adelicScalar_mul, ← archimedeanScalarIdele_add]
    simp [adelicScalar_one, archimedeanScalarIdele_zero]
  have nd1 : (1 : ℝ) ≤ nd K (Fin m) := by
    have a : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have b : (1 : ℝ) ≤ dK K := by exact_mod_cast dK_pos
    simpa [nd] using one_le_mul_of_one_le_of_one_le a b
  have lt : |τ| ≤ Real.log M := by
    have p := ad_pos h'
    have hl : Real.log (ad h') = nd K (Fin m) * τ := by rw [ad_eq h', Real.log_exp]
    have u1 : Real.log (ad h') ≤ Real.log M := Real.log_le_log p Ma
    have u2 : -Real.log (ad h') ≤ Real.log M := by
      rw [← Real.log_inv]; exact Real.log_le_log (by positivity) Ma'
    have u3 : |nd K (Fin m) * τ| ≤ Real.log M := by
      rw [← hl, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by linarith)] at u3
    exact (le_mul_of_one_le_left (abs_nonneg _) nd1).trans u3
  have ex : ‖Complex.exp (z * τ)‖ ≤ M ^ q := by
    have LM : 0 ≤ Real.log M := Real.log_nonneg M1
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have e1 : M ^ q = Real.exp (q * Real.log M) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    rw [e1]
    refine Real.exp_le_exp.2 ?_
    calc z.re * τ ≤ |z.re| * |τ| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ q * Real.log M := mul_le_mul (Nat.le_ceil _) lt (abs_nonneg _) (by positivity)
  rw [eh, hz, norm_mul]
  calc _ ≤ M ^ q * (B₀ * (C₃ * M ^ (m + 1)) ^ r) := mul_le_mul ex Eg (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
end UnitaryWhittaker.B1
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.B1
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele jG tG jG_tG_eq_self adelicEmbedding_rational_eq_map)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical νV ColumnRadicalFundamentalDomain jH rG sA GG mem_adelicColumnRadical jH_rG_eq_map adelicGL_embedding_injective mem_ΓL qV IsNondegenerateAdeleCharacter)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {χ : Fin m → Hecke K} {s : Fin m → ℂ} {Φ : G K m → ℂ}
  {ψ : AddChar (AdeleRingProduct K) ℂ}
theorem existsUnique_mul_rr_inv_mem_BK (γ : GL (Fin m) K) : ∃! i : RationalBorelCosets K m, γ * (rr i)⁻¹ ∈ BK K m :=
  ⟨cl γ, by
      obtain ⟨b, hb, e⟩ := exists_eq_borel_mul_rr_cl γ
      have : γ * (rr (cl γ))⁻¹ = b := mul_inv_eq_of_eq_mul e
      show γ * (rr (cl γ))⁻¹ ∈ BK K m
      rw [this]; exact hb, fun i h => by
    have := cl_eq.2 h
    rwa [borelCoset_mk_representative] at this⟩
instance instCountableGeneralLinearGroupFin : Countable (GL (Fin m) K) :=
  Function.Injective.countable (f := fun η : GL (Fin m) K => (⟨rG η, mem_ΓL.2 ⟨η, rfl⟩⟩ : Γ1 K (Fin m)))
    fun a b e => rationalEmbedding_injective₄ (congrArg Subtype.val e)
instance : Countable (RationalBorelCosets K m) := Quotient.countable
theorem whittaker_eisensteinSum_eq_integral (hm : 0 < m) (hU : ∀ i, UHe (χ i)) (hΦ : IsGlobalBorelSection χ s Φ) (hps : IsNondegenerateAdeleCharacter ψ) {c C : ℝ} {r : ℕ} (h : IsBorelSectionBound c C r Φ) (g : G K m) :
    Integrable (TT ψ Φ g (Jn m K)) (νV m K 1) ∧
      PartialWhittakerCoefficient ψ 1 (BorelEisensteinSum Φ) g = ∫ u, TT ψ Φ g (Jn m K) u ∂νV m K 1 := by
  have hq := qV (F := K) (n := m) 1
  have := hq.1
  obtain ⟨K₀, k1, k2⟩ := hq.2.2.2
  have cH : Continuous fun u : AdelicUnipotentGroup K m => Hh (jG (u.1.1 * g)) :=
    continuous_Hh_jG.comp ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const)
  obtain ⟨M, hM⟩ := k1.exists_bound_of_continuousOn cH.continuousOn
  set D := C * (max M 1) ^ r with hD
  have D0 : 0 ≤ D := mul_nonneg h.2.1 (by positivity)
  have us := summable_uu₂ (K := K) (m := m) h.2.2.1
  have nT : ∀ x u, ‖TT ψ Φ g (rr x) u‖ = ‖Φ (rationalToAdelicGL₄ K _ (rr x) * (u.1.1 * g))‖ := fun x u => by
    rw [TT, norm_mul, RCLike.norm_conj, hps.nrm, mul_one, mul_assoc]
  have bd : ∀ x, ∀ u ∈ ColumnRadicalFundamentalDomain m K 1, ‖TT ψ Φ g (rr x) u‖ ≤ D * uu c x := fun x u hu => by
    rw [nT]
    refine (term_bd h x _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h.2.1) (cosetMajorant_nonneg c x))
    refine pow_le_pow_left₀ (by linarith [one_le_symmetricHeight (jG (u.1.1 * g))]) ?_ r
    exact (le_abs_self _).trans ((hM u (k2 hu)).trans (le_max_left _ _))
  have hfin : ∫⁻ u in ColumnRadicalFundamentalDomain m K 1, ∑' x : RationalBorelCosets K m, ‖TT ψ Φ g (rr x) u‖ₑ ∂νV m K 1 ≠ ⊤ := by
    have a1 : ∀ᵐ u ∂(νV m K 1).restrict (ColumnRadicalFundamentalDomain m K 1), ∑' x : RationalBorelCosets K m, ‖TT ψ Φ g (rr x) u‖ₑ ≤ ENNReal.ofReal (∑' x, D * uu c x) :=
      (ae_restrict_iff'₀ hq.2.1.nullMeasurableSet).2 (ae_of_all _ fun u hu => by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg D0 (cosetMajorant_nonneg c x)) (us.mul_left _)]
        exact ENNReal.tsum_le_tsum fun x => by
          rw [← ofReal_norm_eq_enorm]
          exact ENNReal.ofReal_le_ofReal (bd x u hu))
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae a1)
    rw [lintegral_const, Measure.restrict_apply_univ, hq.2.2.1, mul_one]
    exact ENNReal.ofReal_ne_top
  obtain ⟨w1, w2⟩ := ctW existsUnique_mul_rr_inv_mem_BK (TT ψ Φ g) (TT_cont hps hΦ.1 g) (fun b hb γ => TT_P hU hΦ g hb γ)
    (fun γ η u u' e hη => TT_N hps g γ e hη) hfin (fun σ hσ ι η hr hi => van_T hm hU hΦ hps g hσ ι η hr hi)
  refine ⟨w1, Eq.trans ?_ w2⟩
  show ∫ u in ColumnRadicalFundamentalDomain m K 1, BorelEisensteinSum Φ (u.1.1 * g) * conj (ψ (sA u.1)) ∂νV m K 1 = _
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show BorelEisensteinSum Φ (u.1.1 * g) * conj (ψ (sA u.1)) = ∑' x, TT ψ Φ g (rr x) u
  rw [BorelEisensteinSum, ← tsum_mul_right]
  exact tsum_congr fun x => by simp only [TT, mul_assoc]
end UnitaryWhittaker.B1
namespace UnitaryWhittaker.B
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory UnitaryWhittaker.B1
theorem e1 : E1 := fun K _ _ m hm => by
  obtain ⟨c, c0, sum, hb⟩ := sec_bd (K := K) hm
  refine ⟨c, fun χ s Φ hU hc hΦ => ?_⟩
  obtain ⟨C, r, C0, hB⟩ := hb χ s Φ hU hc hΦ
  have h : IsBorelSectionBound c C r Φ := ⟨c0, C0, sum, hB⟩
  obtain ⟨z, hz⟩ := sec_a hΦ
  have hz' : ∀ (τ : ℝ) g, BorelEisensteinSum Φ (scA (aI τ) * g) = Complex.exp (z * τ) * BorelEisensteinSum Φ g := fun τ g => eisenstein_scalar_mul (hz τ) g
  have hr := eisenstein_rational_mul hU hΦ
  have hps : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter (χb K false) := _root_.RankinSelbergTheory.C2.ps_b false
  refine ⟨BorelEisensteinSum Φ, ⟨continuous_borelEisensteinSum h hΦ.1, hr⟩, mg hm h hz' hr, ⟨z, hz'⟩, fun g => ?_⟩
  obtain ⟨w1, w2⟩ := whittaker_eisensteinSum_eq_integral hm hU hΦ hps h g
  refine ⟨?_, w2⟩
  refine w1.mono ?_ (ae_of_all _ fun u => ?_)
  · exact (hΦ.1.comp (((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val))).mul
      continuous_const)).aestronglyMeasurable
  · rw [UnitaryWhittaker.B1.TT, norm_mul, RCLike.norm_conj, hps.nrm, mul_one]
end UnitaryWhittaker.B
end
end
section
theorem UnitaryWhittaker.borelEisenstein_holds : ArchimedeanWhittakerTheory.BorelEisensteinAbsoluteConvergence := UnitaryWhittaker.B.e3 UnitaryWhittaker.B.e1 UnitaryWhittaker.B.e2
end
