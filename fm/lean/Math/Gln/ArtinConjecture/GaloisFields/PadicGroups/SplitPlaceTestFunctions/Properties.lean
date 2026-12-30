import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.NormBounds
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity ArtinGalois.AutomorphicAnalyticInputs
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)

section kphi
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem unit_of_cong {Q : QS G} {n : ℕ} {t : GL (Fin (2 * n + 1)) Q.x.K}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K)
    (hM : IsPrincipalCongruent ((t⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val * M * t.val) 0) (hu : IsUnit M.det) :
    ∃ h : GL (Fin (2 * n + 1)) Q.x.K, h.val = M ∧ t⁻¹ * h * t ∈ RamanujanSelberg.KO Q.w (2 * n + 1) := by
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M (isUnit_iff_ne_zero.1 hu), rfl, ?_⟩
  obtain ⟨g', hg', e'⟩ := exists_mem_KO_val_eq_of_CongO_zero hM
  have : g' = t⁻¹ * GeneralLinearGroup.mkOfDetNeZero M (isUnit_iff_ne_zero.1 hu) * t := by
    ext1; rw [e']; simp only [Units.val_mul]; rfl
  rw [← this]; exact hg'

theorem isUnit_of_cong {x : LocalCorrespondence.LF} {N a : ℕ} {g : Matrix (Fin N) (Fin N) x.K} (hg : IsPrincipalCongruent g a) : IsUnit g.det := by
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  have := hg.2.1; rw [h0, norm_zero] at this; exact zero_ne_one this

set_option maxHeartbeats 800000 in
theorem kPhi : BasicFunctionHeckeProperties := by
  intro n hn O₁
  refine ⟨O₁ + (2 * n + 1) * (2 * n + 1) + 1, ?_⟩
  intro F k _ _ _ _ _ G Q hD hDy t ht
  have hq2 : (2 : ℝ) ≤ (Q.x.q : ℝ) := two_le_residueCard_splitPlace (Q := Q)
  have hq1 : (1 : ℝ) ≤ (Q.x.q : ℝ) := by linarith
  have hq0 : (0 : ℝ) < (Q.x.q : ℝ) := by linarith
  set a₀ := ⌈rt t⌉₊ with ha₀def
  set At := ⌈ct t⌉₊ with hAtdef
  set C : ℝ := if t = 1 then 1 else max (max (rt t) ((Q.x.q : ℝ) ^ (a₀ + At))) (ct t ^ 2) with hCdef
  have hC1 : 1 ≤ C := by
    rw [hCdef]; split_ifs
    · exact le_rfl
    · exact le_trans (one_le_diagonalRatio t) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hCt : t = 1 → C = 1 := fun h => by rw [hCdef, if_pos h]
  have hC2 : t ≠ 1 → rt t ≤ C ∧ (Q.x.q : ℝ) ^ (a₀ + At) ≤ C ∧ ct t ^ 2 ≤ C := fun h => by
    rw [hCdef, if_neg h]
    exact ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _), le_max_right _ _⟩
  have hctC : ct t ^ 2 ≤ C := by
    by_cases h : t = 1
    · subst h; rw [conjugationConstant_one, hCt rfl]; norm_num
    · exact (hC2 h).2.2
  have hct1 := one_le_conjugationConstant t
  have hctq : t ≠ 1 → ct t ≤ (Q.x.q : ℝ) ^ At := fun _ =>
    (Nat.le_ceil _).trans (natCast_lt_q_pow (Q := Q) At).le
  refine ⟨C, hC1, hCt, fun c ω hωu hω1 => ⟨fun ht1 hc1 s hs => basicFunction_eq_one_of_congruent_zero hωu ht1 hc1 s hs, ?_,
    fun s x₁ x₂ h₁ h₂ => basicFunction_conj_integralGL_invariant hωu s x₁ x₂ h₁ h₂, ?_⟩⟩
  · intro r hr b hb
    refine basicFunction_corner_invariant hωu ht (by omega) b ?_
    rcases hb with h | h
    · exact Or.inl h
    · by_cases h1 : t = 1
      · exact Or.inl h1
      · exact Or.inr ((Nat.ceil_mono (hC2 h1).1).trans h)
  intro L J cc l hL hHk
  obtain ⟨hcc, m, hm⟩ := hHk
  have hl : ∀ j, ∀ p ∈ l j, (∀ i, 0 ≤ m p.2 i) ∧ dpow Q.w Q.D.ϖ (m p.2) p.2 :=
    fun j p hp => ⟨((hm j).1 p hp).2.1, ((hm j).1 p hp).2.2⟩
  have hLj : ∀ j, ((l j).map fun p => gain m p.2).prod ≤ L := fun j => (hm j).2
  set D : Fin J → ℤ := fun j => ((l j).map fun p => ∑ i, m p.2 i).sum with hDdef
  have hD0 : ∀ j, 0 ≤ D j := fun j => List.sum_nonneg fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact Finset.sum_nonneg fun i _ => (hl j p hp).1 i
  have hLq : ∀ j, ((l j).map fun p => gain m p.2).prod = (Q.x.q : ℝ) ^ ((D j).toNat) := fun j => by
    rw [gain_prod, ← zpow_natCast, Int.toNat_of_nonneg (hD0 j)]
  obtain ⟨Dm, hDmdef⟩ : ∃ Dm : ℕ, Dm = Finset.univ.sup fun j => (D j).toNat := ⟨_, rfl⟩
  have hDm1 : (Q.x.q : ℝ) ^ Dm ≤ L := by
    rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin J)) with h0 | hne
    · rw [hDmdef, h0, Finset.sup_empty]; simpa using hL
    · obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_sup _ hne fun j => (D j).toNat
      rw [hDmdef, hj0, ← hLq]; exact hLj j0
  have hDm2 : ∀ j, ((l j).map fun p => gain m p.2).prod ≤ (Q.x.q : ℝ) ^ Dm := fun j => by
    rw [hLq, hDmdef]; exact pow_le_pow_right₀ hq1 (Finset.le_sup (f := fun j => (D j).toNat) (Finset.mem_univ j))
  have hG : ∀ j, 1 ≤ G1 m (l j) ∧ 1 ≤ G2 m (l j) := fun j => G_ge (l j) fun p hp => (hl j p hp).1
  have hGL : ∀ j, G1 m (l j) * G2 m (l j) = ((l j).map fun p => gain m p.2).prod := fun j => G_mul m (l j)
  have ha₀ : 1 ≤ a₀ := Nat.one_le_iff_ne_zero.2 fun h => by
    rw [ha₀def, Nat.ceil_eq_zero] at h; linarith [one_le_diagonalRatio t]
  set δ : ℝ := (Q.x.q : ℝ) ^ (-(a₀ : ℤ)) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ < 1 := by
    rw [hδdef, _root_.zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by omega))
  set V : Set (Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) := {M | ∀ i j, ‖(M - 1) i j‖ ≤ δ} with hVdef
  have hV : V ∈ 𝓝 (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) := by
    have hδp : 0 < δ := by positivity
    have h1 : ∀ i j, ∀ᶠ M in 𝓝 (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K), ‖(M - 1) i j‖ < δ := by
      intro i j
      have hc : Continuous fun M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K => ‖(M - 1) i j‖ :=
        continuous_norm.comp ((continuous_id.sub continuous_const).matrix_elem i j)
      exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hδp)
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => h1 i j] with M hM i j
      using (hM i j).le
  have hVK : ∀ M ∈ V, IsPrincipalCongruent ((t⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val * M * t.val) 0 := fun M hM =>
    cong_lvl ht a₀ (Or.inr le_rfl) M ⟨norm_entry_le_of_sub hδ1.le hM, det_near_one hδ0 hδ1 hM, hM⟩
  have hinv : ∀ s (g₁ g₂ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K),
      IsPrincipalCongruent ((t⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val * g₁ * t.val) 0 →
      IsPrincipalCongruent ((t⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val * g₂ * t.val) 0 → IsUnit g₁.det → IsUnit g₂.det →
      phiNu Q n t (conjugateMaximalCompactTestFunction Q n t c ω) J cc l (g₁⁻¹ * s * g₂) = phiNu Q n t (conjugateMaximalCompactTestFunction Q n t c ω) J cc l s := by
    intro s g₁ g₂ h₁ h₂ u₁ u₂
    obtain ⟨k₁, e₁, hk₁⟩ := unit_of_cong g₁ h₁ u₁
    obtain ⟨k₂, e₂, hk₂⟩ := unit_of_cong g₂ h₂ u₂
    rw [← e₁, ← e₂]
    exact phiNu_inv (Q := Q) (n := n) (t := t) (c := c) hωu J cc l k₁ k₂ hk₁ hk₂ s
  have hsupp : ∀ s, phiNu Q n t (conjugateMaximalCompactTestFunction Q n t c ω) J cc l s ≠ 0 → ∃ j, ∃ z : Q.x.Kˣ,
      ∃ U : GL (Fin (2 * n + 1)) Q.x.K, s = (z : Q.x.K) • U.val ∧
      (∀ r, MinorsBoundedBy (x := Q.x) r U.val (ct t * G2 m (l j)) ∧ MinorsBoundedBy (x := Q.x) r (U⁻¹).val (ct t * G1 m (l j))) ∧
      (U.val ∈ ⋃ j ∈ (Finset.univ : Finset (Fin J)), ⋃ a ∈ Paths (w := Q.w) (l j),
        (fun M => (t * a.1).val * M * (a.2⁻¹ * t⁻¹).val) '' {M | IsPrincipalCongruent M 0}) := by
    intro s hs
    obtain ⟨j, a, ha, z, κ, hκ, rfl⟩ := phiNu_supp (Q := Q) (n := n) (t := t) (c := c) hωu J cc l s hs
    refine ⟨j, z, t * a.1 * κ * (a.2⁻¹ * t⁻¹), rfl, fun r => ?_, ?_⟩
    · obtain ⟨i1, i2, i3, i4⟩ := scalesMinorBoundLeft_of_mem_paths Q.D.unif m r (l j) (hl j) a ha
      refine ⟨scalesMinorBoundLeft_diagonal_conj ht r (by linarith [(hG j).2]) i1 hκ i4, ?_⟩
      have e : (t * a.1 * κ * (a.2⁻¹ * t⁻¹))⁻¹ = t * a.2 * κ⁻¹ * (a.1⁻¹ * t⁻¹) := by group
      rw [e]; exact scalesMinorBoundLeft_diagonal_conj ht r (by linarith [(hG j).1]) i3 (inv_mem hκ) i2
    · refine Set.mem_iUnion₂.2 ⟨j, Finset.mem_coe.2 (Finset.mem_univ j), Set.mem_iUnion₂.2 ⟨a, ha, κ.val,
        congruent_zero_of_mem_integralGL (x := Q.x) hκ, ?_⟩⟩
      simp only [Units.val_mul, Matrix.mul_assoc]
  have hGa : ∀ j, ct t * G2 m (l j) ≤ (Q.x.q : ℝ) ^ ((if t = 1 then 0 else a₀ + At) + Dm) ∧
      ct t * G1 m (l j) ≤ (Q.x.q : ℝ) ^ ((if t = 1 then 0 else a₀ + At) + Dm) := by
    intro j
    have g2 : G2 m (l j) ≤ (Q.x.q : ℝ) ^ Dm := by
      have := hDm2 j; rw [← hGL j] at this; nlinarith [(hG j).1, (hG j).2]
    have g1 : G1 m (l j) ≤ (Q.x.q : ℝ) ^ Dm := by
      have := hDm2 j; rw [← hGL j] at this; nlinarith [(hG j).1, (hG j).2]
    have hb : ct t ≤ (Q.x.q : ℝ) ^ (if t = 1 then 0 else a₀ + At) := by
      by_cases h : t = 1
      · subst h; rw [if_pos rfl, conjugationConstant_one, pow_zero]
      · rw [if_neg h]
        exact (hctq h).trans (pow_le_pow_right₀ hq1 (by omega))
    rw [pow_add]
    have hp : (0 : ℝ) ≤ (Q.x.q : ℝ) ^ Dm := by positivity
    exact ⟨mul_le_mul hb g2 (by linarith [(hG j).2]) (by positivity),
      mul_le_mul hb g1 (by linarith [(hG j).1]) (by positivity)⟩
  refine ⟨⟨⟨V, hV, fun s g₁ g₂ hg₁ hg₂ hu₁ hu₂ => hinv s g₁ g₂ (hVK g₁ hg₁) (hVK g₂ hg₂) hu₁ hu₂⟩,
      ⟨⋃ j ∈ (Finset.univ : Finset (Fin J)), ⋃ a ∈ Paths (w := Q.w) (l j),
        (fun M => (t * a.1).val * M * (a.2⁻¹ * t⁻¹).val) '' {M | IsPrincipalCongruent M 0}, ?_, ?_, ?_⟩,
      fun z s => phiNu_smul (Q := Q) (n := n) (t := t) (c := c) hωu J cc l z s⟩, ⟨V, hV, fun h hh => ⟨fun s => ⟨?_, ?_⟩, ?_⟩⟩,
    ‖c‖ * L ^ (O₁ + (2 * n + 1) * (2 * n + 1)), (if t = 1 then 0 else a₀ + At) + Dm, fun _ => C * L,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun r => le_rfl⟩
  · refine (Finset.univ : Finset (Fin J)).isCompact_biUnion fun j _ =>
      (Paths (w := Q.w) (l j)).isCompact_biUnion fun a _ => isCompact_congruent_zero.image ?_
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  · intro s hs
    obtain ⟨j, -, hs⟩ := Set.mem_iUnion₂.1 hs
    obtain ⟨a, -, M, hM, rfl⟩ := Set.mem_iUnion₂.1 hs
    simp only [Matrix.det_mul]
    refine ((Matrix.isUnits_det_units _).mul (isUnit_of_cong hM)).mul (Matrix.isUnits_det_units _)
  · intro s hs
    obtain ⟨j, z, U, rfl, -, hU⟩ := hsupp s hs
    refine ⟨?_, z⁻¹, ?_⟩
    · rw [Matrix.det_smul]; exact (z.isUnit.pow _).mul (Matrix.isUnits_det_units U)
    · rw [smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ z.ne_zero, one_smul]; exact hU
  · have e : ((h.val⁻¹ * s * (1 : GL (Fin (2 * n + 1)) Q.x.K).val)) = h.val⁻¹ * s := by simp
    have := phiNu_inv (Q := Q) (n := n) (t := t) (c := c) hωu J cc l h 1 ?_ (by simp) s
    · rwa [e] at this
    · obtain ⟨h', e', hk⟩ := unit_of_cong h.val (hVK _ hh) (Matrix.isUnits_det_units h)
      have : h' = h := Units.ext e'
      rwa [this] at hk
  · have e : (((1 : GL (Fin (2 * n + 1)) Q.x.K).val⁻¹ * s * h.val)) = s * h.val := by simp
    have := phiNu_inv (Q := Q) (n := n) (t := t) (c := c) hωu J cc l 1 h (by simp) ?_ s
    · rwa [e] at this
    · obtain ⟨h', e', hk⟩ := unit_of_cong h.val (hVK _ hh) (Matrix.isUnits_det_units h)
      have : h' = h := Units.ext e'
      rwa [this] at hk
  · obtain ⟨h', e', hk⟩ := unit_of_cong h.val (hVK _ hh) (Matrix.isUnits_det_units h)
    have : h' = h := Units.ext e'
    rwa [this] at hk
  ·
    intro s
    rw [phiNu_eq]
    refine (norm_sum_le _ _).trans ?_
    have hF : ∀ j, ‖Fold (w := Q.w) (l j) (HeckeTermFunction Q n t c ω s) (t, t)‖ ≤ L ^ ((2 * n + 1) * (2 * n + 1)) * ‖c‖ := by
      intro j
      refine (fold_bound (fs_rk (Q := Q) (n := n) (t := t) (c := c) hωu s) (fun y => norm_basicFunction_le hω1 _) (l j) (t, t)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg c)
      refine (card_prod_le Q.D.unif m (l j) (hl j)).trans ?_
      exact pow_le_pow_left₀ (List.prod_nonneg fun _ h' => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h'; exact le_trans zero_le_one (gain_ge (hl j p hp).1)) (hLj j) _
    calc ∑ j, ‖cc j * Fold (w := Q.w) (l j) (HeckeTermFunction Q n t c ω s) (t, t)‖
        ≤ ∑ j, ‖cc j‖ * (L ^ ((2 * n + 1) * (2 * n + 1)) * ‖c‖) := Finset.sum_le_sum fun j _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hF j) (norm_nonneg _)
      _ = (∑ j, ‖cc j‖) * (L ^ ((2 * n + 1) * (2 * n + 1)) * ‖c‖) := by rw [Finset.sum_mul]
      _ ≤ L ^ O₁ * (L ^ ((2 * n + 1) * (2 * n + 1)) * ‖c‖) :=
          mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = ‖c‖ * L ^ (O₁ + (2 * n + 1) * (2 * n + 1)) := by rw [pow_add]; ring
  ·
    intro s g₁ g₂ h₁ h₂
    have hb : t = 1 ∨ ⌈rt t⌉₊ ≤ (if t = 1 then 0 else a₀ + At) + Dm := by
      by_cases h : t = 1
      · exact Or.inl h
      · right; rw [if_neg h]; omega
    exact hinv s g₁ g₂ (cong_lvl ht _ hb g₁ h₁) (cong_lvl ht _ hb g₂ h₂) (isUnit_of_cong h₁) (isUnit_of_cong h₂)
  ·
    intro s hs
    obtain ⟨j, z, U, rfl, hMB, -⟩ := hsupp s hs
    refine ⟨?_, z⁻¹, fun i i' => ?_, fun i i' => ?_⟩
    · rw [Matrix.det_smul]; exact (z.isUnit.pow _).mul (Matrix.isUnits_det_units U)
    · rw [Units.val_inv_eq_inv_val, smul_smul, inv_mul_cancel₀ z.ne_zero, one_smul, entry_eq (x := Q.x) U.val i i']
      exact ((hMB 1).1 _ _).trans (hGa j).1
    · rw [ArtinGaloisProofs.TwistedLocalTestFunctions.inv_smul_u, Units.val_inv_eq_inv_val, inv_inv, smul_smul,
        mul_inv_cancel₀ z.ne_zero, one_smul, ← Matrix.coe_units_inv, entry_eq (x := Q.x) (U⁻¹).val i i']
      exact ((hMB 1).2 _ _).trans (hGa j).2
  ·
    intro s hs r hr h1r h2r
    obtain ⟨j, z, U, rfl, hMB, -⟩ := hsupp s hs
    rw [ArtinGaloisProofs.TwistedLocalTestFunctions.inv_smul_u, ArtinGaloisProofs.TwistedLocalTestFunctions.lowMinor_smul,
      ArtinGaloisProofs.TwistedLocalTestFunctions.lowMinor_smul, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, ← Matrix.coe_units_inv]
    have hz : ‖(z : Q.x.K)‖ ^ r * (‖(z : Q.x.K)‖⁻¹) ^ r = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 z.ne_zero), one_pow]
    have b1 : ‖ArtinGalois.KA.lowMinor U.val r hr‖ ≤ ct t * G2 m (l j) := by rw [lowMinor_eq]; exact (hMB r).1 _ _
    have b2 : ‖ArtinGalois.KA.lowMinor (U⁻¹).val r hr‖ ≤ ct t * G1 m (l j) := by rw [lowMinor_eq]; exact (hMB r).2 _ _
    calc ‖(z : Q.x.K)‖ ^ r * ‖ArtinGalois.KA.lowMinor U.val r hr‖ * ((‖(z : Q.x.K)‖⁻¹) ^ r * ‖ArtinGalois.KA.lowMinor (U⁻¹).val r hr‖)
        = ‖ArtinGalois.KA.lowMinor U.val r hr‖ * ‖ArtinGalois.KA.lowMinor (U⁻¹).val r hr‖ := by
          linear_combination (‖ArtinGalois.KA.lowMinor U.val r hr‖ * ‖ArtinGalois.KA.lowMinor (U⁻¹).val r hr‖) * hz
      _ ≤ (ct t * G2 m (l j)) * (ct t * G1 m (l j)) :=
          mul_le_mul b1 b2 (norm_nonneg _) (by nlinarith [(hG j).2, hct1])
      _ = ct t ^ 2 * ((l j).map fun p => gain m p.2).prod := by rw [← hGL j]; ring
      _ ≤ C * L := mul_le_mul hctC (hLj j) (List.prod_nonneg fun _ h' => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h'; exact le_trans zero_le_one (gain_ge (hl j p hp).1))
          (by linarith)
  ·
    have h1 : L ^ (O₁ + (2 * n + 1) * (2 * n + 1)) ≤ L ^ (O₁ + (2 * n + 1) * (2 * n + 1) + 1) :=
      pow_le_pow_right₀ hL (by omega)
    calc ‖c‖ * L ^ (O₁ + (2 * n + 1) * (2 * n + 1)) ≤ 1 * ‖c‖ * L ^ (O₁ + (2 * n + 1) * (2 * n + 1) + 1) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
      _ ≤ C * ‖c‖ * L ^ (O₁ + (2 * n + 1) * (2 * n + 1) + 1) := by gcongr
  ·
    have hLO : L ≤ L ^ (O₁ + (2 * n + 1) * (2 * n + 1) + 1) := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ _ := pow_le_pow_right₀ hL (by omega)
    have hx : (Q.x.q : ℝ) ^ (if t = 1 then 0 else a₀ + At) ≤ C := by
      by_cases h : t = 1
      · rw [if_pos h, pow_zero]; exact hC1
      · rw [if_neg h]; exact (hC2 h).2.1
    rw [pow_add]
    calc (Q.x.q : ℝ) ^ (if t = 1 then 0 else a₀ + At) * (Q.x.q : ℝ) ^ Dm ≤ C * L :=
          mul_le_mul hx hDm1 (by positivity) (by linarith)
      _ ≤ C * L ^ (O₁ + (2 * n + 1) * (2 * n + 1) + 1) := mul_le_mul_of_nonneg_left hLO (by linarith)
end kphi
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
