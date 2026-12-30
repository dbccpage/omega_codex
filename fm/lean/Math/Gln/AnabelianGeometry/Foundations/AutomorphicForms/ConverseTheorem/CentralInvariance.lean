import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.TwoSides
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.InverseCharacter
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.CongruenceColumns
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.InfinitelyManyPlaces
import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.EulerProduct
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.PoincareSeriesEigenforms
open B2 WhittakerUnfolding GoodLocalData
section
variable {K : Type} [Field K] {k : ℕ}
theorem row_up {X : GL (Fin (k + 2)) K} (h : ∀ a : Fin (k + 1), X.val a.castSucc = (1 : Matrix _ _ K) a.castSucc) (h' : X.val (Fin.last _) (Fin.last _) = 1) (y : GL (Fin (k + 1)) K) :
    Lo.Up (cy (k + 2) K * up y * X * (up y)⁻¹ * (cy (k + 2) K)⁻¹) := fun a b hab => by
  have e1 : ∀ a : Fin (k + 1), (up y * X).val a.castSucc = (up y).val a.castSucc := fun a => funext fun b => by
    conv_rhs => rw [← mul_one (up y).val]
    simp [mul_apply, Fin.sum_univ_castSucc (n := k + 1), h, ConverseTheoremMatrixIdentities.up_val, ConverseTheoremMatrixIdentities.ex]
  have e2 : ∀ (a : Fin (k + 1)) b, (up y * X * (up y)⁻¹).val a.castSucc b = (1 : Matrix _ _ K) a.castSucc b := fun a b => by
    rw [Units.val_mul, mul_apply, e1, ← mul_apply, Units.mul_inv]
  have e3 : (up y * X * (up y)⁻¹).val (Fin.last _) (Fin.last _) = 1 := by
    rw [← upperBlockEmbedding_inv matrix_identities_hold]
    simp [mul_apply, Fin.sum_univ_castSucc (n := k + 1), h', ConverseTheoremMatrixIdentities.up_val, ConverseTheoremMatrixIdentities.ex]
  obtain ⟨a, rfl⟩ := (finRotate _).surjective a
  obtain ⟨b, rfl⟩ := (finRotate _).surjective b
  rw [show cy (k + 2) K * up y * X * (up y)⁻¹ = cy (k + 2) K * (up y * X * (up y)⁻¹) by group, ConverseTheoremTwists.cyclicPermMatrix_conj_val_finRotate]
  induction a using Fin.lastCases with
  | last =>
    have : finRotate _ b = finRotate _ (Fin.last (k + 1)) := le_antisymm hab (by rw [finRotate_last]; exact Fin.zero_le _)
    rw [(finRotate _).injective this, e3, if_pos rfl]
  | cast a => rw [e2, one_apply]; simp only [EmbeddingLike.apply_eq_iff_eq]
theorem dec {s γ : GL (Fin (k + 2)) K} (hs : s = 1 ∨ s = cy (k + 2) K) (h1 : γ.val (Fin.last _) (Fin.last _) = 1)
    (h : ∀ a : Fin (k + 1), (if s = 1 then γ.val (Fin.last _) a.castSucc else γ.val a.castSucc (Fin.last _)) = 0) :
    ∃ δ : GL (Fin (k + 1)) K, (∀ a b, δ.val a b = γ.val a.castSucc b.castSucc) ∧ ∀ y, Lo.Up (s * up y * (γ * (up δ)⁻¹) * (up y)⁻¹ * s⁻¹) := by
  by_cases e : s = 1
  · simp only [if_pos e] at h
    obtain ⟨δ, t, rfl⟩ := exists_eq_up_mul_col_of_mirabolic γ fun b => by induction b using Fin.lastCases <;> simp [h, h1]
    have c := fun u => ((matrix_identities_hold K k).2.1 u).2.2
    refine ⟨δ, fun a b => by simp [ConverseTheoremMatrixIdentities.up_val, ConverseTheoremMatrixIdentities.col_val, ConverseTheoremMatrixIdentities.ex_mul]; simp [ConverseTheoremMatrixIdentities.ex], fun y => ?_⟩
    rw [e, c, one_mul, inv_one, mul_one, mul_inv_cancel_right, c, mul_inv_cancel_right]
    exact (col_up matrix_identities_hold _).1
  · simp only [if_neg e] at h
    have d : (γ.val.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
      have := γ.det_ne_zero
      rw [det_succ_column _ (Fin.last _), Fin.sum_univ_castSucc] at this
      simp only [h, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.succAbove_last] at this
      exact right_ne_zero_of_mul this
    let δ := GeneralLinearGroup.mkOfDetNeZero _ d
    refine ⟨δ, fun _ _ => rfl, hs.resolve_left e ▸ row_up (fun a => funext fun b => ?_) ?_⟩
    · have : γ.val a.castSucc = (up δ).val a.castSucc := funext fun b => by
        induction b using Fin.lastCases <;> simp [ConverseTheoremMatrixIdentities.up_val, ConverseTheoremMatrixIdentities.ex, h, δ]
      rw [Units.val_mul, mul_apply, this, ← mul_apply, Units.mul_inv]
    · rw [← upperBlockEmbedding_inv matrix_identities_hold]
      simp [mul_apply, Fin.sum_univ_castSucc (n := k + 1), h1, ConverseTheoremMatrixIdentities.up_val, ConverseTheoremMatrixIdentities.ex]
theorem chain {a : Fin (k + 1) → ℤ} {e : ℤ} (h : ∀ i : Fin k, a i.succ - a i.castSucc ≤ e) {i j : Fin (k + 1)} (hij : i ≤ j) : a j - a i ≤ k * |e| := by
  have : Antitone fun i : Fin (k + 1) => a i - (i : ℕ) * |e| := Fin.antitone_iff_succ_le.2 fun i => by
    have := h i; have := le_abs_self e
    simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; linarith
  have h1 := this hij
  have h2 : ((j : ℕ) : ℤ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  have h3 := abs_nonneg e
  have h4 := Int.natCast_nonneg (i : ℕ)
  simp only at h1
  nlinarith
end
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} {F : AdditiveCharacterFrame ka K Om}
theorem cong_of {V : P ka K} {t : Kˣ} (ht : B.IsUnif V (t : K)) {N : ℤ} (hN : 0 ≤ N) {h : GL (Fin k) K} (d : V.1.valuation h.val.det = 1)
    (e : ∀ a b, V.1.valuation ((h.val - 1) a b) ≤ V.1.valuation t ^ N) : Cong V N h := by
  refine ⟨mem_maximalCompact_of_valuation_det_eq_one (fun a b => ?_) d, fun t' ht' a b => unif_eq ht ht' ▸ e a b⟩
  have := (V.1.valuation_le_one_iff _).1 ((e a b).trans (zpow_le_one₀ (by simp [zero_lt_iff]) ht.1.le hN))
  simpa using add_mem this ((mem_Kg_iff_integral_and_inv_integral.1 (one_mem (Lo.IntegralGeneralLinearSubgroup V.1 k))).1 a b)
theorem fin_div (hF : F.IsAdmissibleAdditiveCharacterFrame) (C : B.HDiv ka K) (d : ℤ) : {a : Fin k → B.HDiv ka K | hd a k = d ∧ ((∀ i, -C ≤ a i) ∨ ∀ i, a i ≤ C)}.Finite := by
  have := hF.1.1
  have f : ∀ d, {a : Fin k → B.HDiv ka K | hd a k = d ∧ ∀ i, 0 ≤ a i}.Finite := fun d =>
    (((FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K hF.1.2.1).1 d).biUnion fun E _ => Set.finite_Icc (0 : Fin k → B.HDiv ka K) fun _ => E).subset fun a ⟨h1, h2⟩ =>
      Set.mem_biUnion (x := ∑ i, a i) ⟨Finset.sum_nonneg fun i _ => h2 i, ((map_sum (B.degHom ka K) _ _).trans (hd_eq_sum_deg a).symm).trans h1⟩
        ⟨h2, fun i => Finset.single_le_sum (fun i _ => h2 i) (Finset.mem_univ i)⟩
  let c : Fin k → B.HDiv ka K := fun _ => C
  refine (((f (d + hd c k)).image (· - c)).union ((f (hd c k - d)).image (c - ·))).subset fun a ⟨h1, h2⟩ => h2.imp
    (fun h => ⟨a + c, ⟨by rw [partial_divisor_sum_add, h1], fun i => neg_le_iff_add_nonneg.1 (h i)⟩, by simp⟩) fun h => ⟨c - a, ⟨?_, fun i => sub_nonneg.2 (h i)⟩, by simp⟩
  have := partial_divisor_sum_add (c - a) a
  rw [sub_add_cancel] at this
  omega
theorem supp (kf : CuspFormHypothesesConjunction) (hF : F.IsAdmissibleAdditiveCharacterFrame) {w} {Wh : Fam ka K (k + 1) → Om} (h : Sph F w Wh) {g} (hg : IsAdelicFamily g) : ∃ E : B.HDiv ka K, ∀ V ∉ F.T, ∀ (y : Fam ka K (k + 1)) a, ∀ u ∈ Kx _ V, IsAdelicFamily y →
    y V = Lo.pw (F.pi V) a * u → Wh (y * g) ≠ 0 → ∀ i : Fin k, a i.succ - a i.castSucc ≤ E V := by
  obtain ⟨M, m1, -, m3⟩ := (((kf.2.2.2.2.1 ka K Om _ _ _ _ (k + 1) hF.1).2.2 0 le_rfl).2.2.1 g hg).2
  refine ⟨F.D + M, fun V hV y a u hu hy e h0 i => not_lt.1 fun hl => ?_⟩
  obtain ⟨ψ, fr, hψ⟩ := (frame hF (kG1 kf) V).2
  obtain ⟨x, hx, x1⟩ := fr.2.2.2.2.2
  rw [hψ, K0_eq F (ne_and_notMem_of_notMem_places hV).2] at x1
  let n := tv (Fin.castSucc_lt_succ (i := i)).ne (x / F.pi V / (F.pi V : K) ^ F.D V)
  have n0 : n.val - 1 = single i.castSucc i.succ (x / F.pi V / (F.pi V : K) ^ F.D V) := add_sub_cancel_left _ _
  have n1 : Lo.Up n := fun p q hpq => by
    rw [← one_apply, ← sub_eq_zero, ← Matrix.sub_apply, n0, single_apply, if_neg]
    rintro ⟨rfl, rfl⟩; exact Fin.castSucc_lt_succ.not_ge hpq
  have n2 : Lo.sd n = x / F.pi V / (F.pi V : K) ^ F.D V := by rw [sd_eq, n0]; simp [single_apply]
  have c1 : Cong V (M V) (Lo.pw (F.pi V) (-a) * n * Lo.pw (F.pi V) (- -a)) := cong_of (hF.2.1 V) (m1 V) (by rw [up_det (up_conj _ n1), map_one]) fun p q => by
    have : ((Lo.pw (F.pi V) (-a) * n * Lo.pw (F.pi V) (- -a)).val - 1) p q = (F.pi V : K) ^ (a q - a p) * (n.val - 1) p q := by
      rw [Matrix.sub_apply, pw_mul_mul_pw_apply, Matrix.sub_apply, mul_sub]
      congr 1
      · congr 2; simp only [Pi.neg_apply]; ring
      · by_cases c : p = q <;> simp [c]
    rw [this, n0, single_apply]
    split_ifs with c
    · obtain ⟨rfl, rfl⟩ := c
      have p0 : 0 < V.1.valuation (F.pi V) := by simp [zero_lt_iff]
      rw [show (F.pi V : K) ^ (a i.succ - a i.castSucc) * (x / F.pi V / (F.pi V : K) ^ F.D V) = x * (F.pi V : K) ^ (a i.succ - a i.castSucc - F.D V - 1) by
        rw [zpow_sub₀ (F.pi V).ne_zero _ 1, zpow_sub₀ (F.pi V).ne_zero _ (F.D V)]; field_simp, map_mul, map_zpow₀]
      refine (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 hx)).trans (zpow_le_zpow_right_of_le_one₀ p0 (hF.2.1 V).1.le ?_)
      simp only [Finsupp.add_apply] at hl; omega
    · simp
  obtain ⟨M', -, k2, k3⟩ := (((kf.2.2.2.2.1 ka K Om _ _ _ _ (k + 1) hF.1).2.2 M m1).2.2.1 _ (ad_single V u)).2
  have c2 := (m3 _ (k3 (Pi.mulSingle V (Lo.pw (F.pi V) (-a) * n * Lo.pw (F.pi V) (- -a))) fun W => by
    by_cases c : W = V
    · subst c; rwa [k2 _ (single_K hu _), Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne c]; exact cong_one _ _) V).1
  have := sph_rk h V _ (ad_mul hy hg) _ c2
  rw [single_conj, spherical_mulSingle_unipotent_mul h hV _ _ _ (ad_mul hy hg)] at this <;>
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same, e, ← pw_inv_eq_pw_neg, mul_assoc, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left, mul_inv_cancel, mul_one] at this ⊢
  · exact x1 (n2 ▸ (mul_eq_right₀ h0).1 this)
  · exact n1
theorem whittaker_mul_tp_const_eq_mul (kf : CuspFormHypothesesConjunction) (hF : F.IsAdmissibleAdditiveCharacterFrame) {w} {Wh : Fam ka K (k + 2) → Om} (h : Sph F w Wh) {dt : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ} (hd : ∀ V ∉ F.S, ({(w V).prod} : Multiset Om) = chS F.pi dt V)
    (D : B.HDiv ka K) : ∀ g, IsAdelicFamily g → Wh (g * tp F.pi fun _ => D) = dt (FunctionFieldLFunctionRoots.piE F.pi (D.filter (· ∉ F.T))) * Wh g := by
  have p : ∀ D D' : B.HDiv ka K, FunctionFieldLFunctionRoots.piE F.pi ((D + D').filter (· ∉ F.T)) = FunctionFieldLFunctionRoots.piE F.pi (D.filter (· ∉ F.T)) * FunctionFieldLFunctionRoots.piE F.pi (D'.filter (· ∉ F.T)) := fun D D' => by
    rw [Finsupp.filter_add]; exact Subtype.ext (funext fun V => zpow_add _ _ _)
  have p0 : FunctionFieldLFunctionRoots.piE F.pi 0 = 1 := Subtype.ext (funext fun V => zpow_zero _)
  have q : ∀ D D' : B.HDiv ka K, (tp F.pi fun _ : Fin (k + 2) => D + D') = (tp F.pi fun _ => D) * tp F.pi fun _ => D' := fun D D' => torus_family_add _ _ _
  have q0 : (tp F.pi fun _ : Fin (k + 2) => 0) = 1 := funext fun _ => uniformizerDiagonal_zero₂
  let H : AddSubgroup (B.HDiv ka K) :=
    { carrier := {D | ∀ g, IsAdelicFamily g → Wh (g * tp F.pi fun _ => D) = dt (FunctionFieldLFunctionRoots.piE F.pi (D.filter (· ∉ F.T))) * Wh g}
      zero_mem' := fun g _ => by simp [q0, p0, Finsupp.filter_zero]
      add_mem' := fun a b g hg => by rw [p, q, ← mul_assoc, b _ (ad_mul hg (isAdelicFamily_tp_of_units _ _)), a _ hg, map_mul, Units.val_mul]; ring
      neg_mem' := fun {D} a g hg => by
        have := a _ (ad_mul hg (isAdelicFamily_tp_of_units F.pi fun _ => -D))
        rw [mul_assoc, ← q, neg_add_cancel, q0, mul_one] at this
        rw [this, ← mul_assoc, ← Units.val_mul, ← map_mul, ← p]; simp [p0, Finsupp.filter_zero] }
  change D ∈ H
  induction D using Finsupp.induction_linear with
  | zero => exact H.zero_mem
  | add a b ha hb => exact H.add_mem ha hb
  | single V n =>
    rw [← Finsupp.smul_single_one]
    refine H.zsmul_mem (fun g hg => ?_) n
    rw [show (tp F.pi fun _ : Fin (k + 2) => Finsupp.single V 1) = _ from tp_sg_eq_mulSingle F.pi V 1]
    by_cases hV : V ∈ F.T
    · rw [Finsupp.filter_single_of_neg _ (by simpa using hV), p0, map_one, Units.val_one, one_mul]
      exact sph_congr h fun W hW => by simp [(ne_of_mem_of_not_mem hV hW).symm]
    · rw [Finsupp.filter_single_of_pos (· ∉ F.T) hV, sph_cen kf hF h hV hg, Multiset.singleton_inj.1 (hd V (ne_and_notMem_of_notMem_places hV).2)]
theorem cen (kf : CuspFormHypothesesConjunction) (hF : F.IsAdmissibleAdditiveCharacterFrame) {w} {Wh : Fam ka K (k + 2) → Om} (hw : HasRankAndHeckeDeterminant F (k + 2) w) (h : Sph F w Wh) : ∃ N : ℕ, ∀ a : Kˣ,
    (∀ z ∈ F.T, z.1.valuation (a : K) = 1 ∧ Lo.IsDivisibleByUniformizerPow z.1 (F.pi z) ((a : K) - 1) N) → ∀ g, IsAdelicFamily g → Wh (g * cst (sc _ a)) = Wh g := by
  obtain ⟨N, dt, ⟨-, d1, d2⟩, hd⟩ := hw
  refine ⟨N, fun a ha g hg => ?_⟩
  obtain ⟨D, hD⟩ := hF.1.2.2.2.2.1.2.2.2.1 a a.ne_zero
  have D0 : ∀ z ∈ F.T, D z = 0 := fun z hz => GodementJacquetCoefficient.valuation_zpow_injective₃ (hF.2.1 z).1 (by rw [← hD z _ (hF.2.1 z), (ha z hz).1, zpow_zero])
  have u : ∀ V : P ka K, V.1.valuation ((a / F.pi V ^ D V :) : K) = 1 := fun V => by simp [hD V _ (hF.2.1 V), zpow_ne_zero]
  let x : FunctionFieldLFunctionRoots.Ide ka K := ⟨fun V => a / F.pi V ^ D V, Set.finite_empty.subset fun V hV => hV (u V)⟩
  have e1 := d1 (FunctionFieldLFunctionRoots.piE F.pi D * x) ⟨a, fun V => mul_div_cancel _ _⟩
  rw [map_mul, d2 x u fun V hV => by
    have := Finset.mem_insert_of_mem (b := F.v) hV
    simpa [x, D0 V this] using (ha V this).2, mul_one] at e1
  have e : (cst (sc _ a) : Fam ka K (k + 2)) = (tp F.pi fun _ => D) * fun V => sc _ (a / F.pi V ^ D V) := funext fun V => Units.ext (by
    simp [cst, tp, sc_val, uniformizerDiagonal_val₃, mul_div_cancel₀, zpow_ne_zero])
  rw [e, ← mul_assoc, h.2.2.1 _ _ (ad_mul hg (isAdelicFamily_tp_of_units _ _)) (KN_zero_iff_forall_mem_Kx.2 fun V => mem_maximalCompact_of_valuation_det_eq_one (fun a b => ?_) ?_), whittaker_mul_tp_const_eq_mul kf hF h (fun V hV => (hd V hV).2) D g hg,
    Finsupp.filter_eq_self_iff (· ∉ F.T) _ |>.2 fun V hV c => hV (D0 V c), e1, Units.val_one, one_mul]
  · rw [sc_val, diagonal_apply]; split_ifs
    exacts [(V.1.valuation_le_one_iff _).1 (u V).le, zero_mem _]
  · rw [sc_val, det_diagonal, map_prod]; simp only [u, Finset.prod_const_one]
end PadicSections.G.FunctionFieldLanglands.Cv.PoincareSeriesEigenforms
