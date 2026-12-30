import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.ComponentEdges
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.IdlePieceBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma prod_bd {ι : Type} [Fintype ι] (f : ι → ℂ) {b : ℝ} {k : ℕ} (hb : 1 ≤ b) (hk : Fintype.card ι ≤ k)
    (hf : ∀ a, ‖f a‖ ≤ b) : ‖∏ a, f a‖ ≤ b ^ k := by
  rw [norm_prod]
  calc ∏ a, ‖f a‖ ≤ ∏ _a : ι, b := Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => hf a
    _ = b ^ Fintype.card ι := by simp
    _ ≤ b ^ k := pow_le_pow_right₀ hb hk

def ShiftIntegrandExponent (c : Consts) (u : ℝ) : ℝ :=
  (c.R : ℝ) ^ 2 * max (8 * CoupleDenominatorExponent c + 16) u + c.R * max 4 u + c.R + 1 +
    c.R * (2 * (c.C + 3 + 2 * c.C₁ * c.C) + 2 * CoupleDenominatorExponent c + 2)

set_option maxHeartbeats 800000 in
lemma norm_tint_shifted_le₂ (hT7 : MeanValueTheory.BasicEstimatesConjunction) (hL61 : A6.ContourWeightEstimate) (hL63 : A6.FactorApproximationEstimate) (c : Consts) :
    ∃ C' e₀ : ℝ, ∀ e₁, e₀ ≤ e₁ → 0 ≤ e₁ → ∃ N₀ : ℕ, ∀ (B : Base) (W : TowerWithFamilies B), N₀ ≤ W.N → W.Ax c → ∀ nB : ℕ,
    ∃ K T₀, 0 ≤ K ∧ ∀ i, T₀ ≤ W.T i → ∀ M, Choice W c i M → ∀ a₀ n r (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ),
      Legs W c i nB e₁ a₀ (List.ofFn med) lg → ∀ m ≤ c.R, ∀ (d : Dg m r n) (a : Fin m), d.Valid → d.IsInactiveVertex a →
      ∀ (κ : Fin m → Kind B) (t : Fin m → ℝ) (α : Fin m → ℂ), (∀ b, IsAdmissibleKind W c i M (κ b)) → (∀ b, 0 < rho W (κ b)) →
      (∀ b, t b ∈ rng W c i (κ b)) → (∀ b, d.g b = none → α b = 0) → (∀ b l, d.g b = some l → (α b).re = 3 * c.y) →
      ‖diagramIntegrand W c i e₁ a₀ med lg d (fun b => (κ b, (pt W i M (κ b) (t b)).2 + (MeanValueIntermediateSteps.ind (d.piece a) c.y b : ℂ))) α‖ ≤
        K * W.T i ^ ShiftIntegrandExponent c |e₁ * C'| * W.X i ^ (-c.y / 2) * ∏ b, (rho W (κ b))⁻¹ := by
  obtain ⟨⟨hm, -, -, -, -, hnu, hpt⟩, -, -, -, hsym, h61, -⟩ := hT7
  obtain ⟨C', e₀, hL⟩ := hL63 c
  refine ⟨C', e₀, fun e₁ he₁ he₁0 => ?_⟩
  obtain ⟨N₀, hN⟩ := hL e₁ he₁
  refine ⟨max N₀ ⌈e₁⌉₊, fun B W hWN h nB => ?_⟩
  have hNe : e₁ ≤ (W.N : ℝ) := (Nat.le_ceil e₁).trans (by exact_mod_cast le_of_max_le_right hWN)
  obtain ⟨hLl, hLs⟩ := hN B W (le_of_max_le_left hWN) h nB
  obtain ⟨Kg, T₁, hKg, hreg⟩ := hLl
  obtain ⟨Ks, T₂, hKs, hsrc⟩ := hLs 1 one_pos
  obtain ⟨Kw, T₃, hKw, hwt⟩ := wt_le h hnu hsym
  obtain ⟨Kp, T₄, hKp, hpf⟩ := norm_pairFactor_le_mul_rpow h hm hL61
  obtain ⟨T₅, henv⟩ := exists_env_of_large_T h
  obtain ⟨_, T₆, -, hE⟩ := (h61 B c W h nB).2.1 1 one_pos
  obtain ⟨Km, hmean⟩ := mean_le h hm h61 nB
  set EA := 4 * Real.exp (3 * (c.A : ℝ) * W.N)
  set EM := 4 * Real.exp (3 * (1 / 2 : ℝ) * W.N) * (nB + 1 : ℝ)
  refine ⟨(max 1 (Kp + Kg)) ^ c.R ^ 2 * (max 1 (1 + Ks + Kg)) ^ c.R * (max 1 EA) ^ c.R * (max 1 EM) ^ nB *
      Kw ^ c.R * max 1 Km, max (max (max T₁ T₂) (max T₃ T₄)) (max T₅ T₆), by positivity,
    fun i hT M hM a₀ n r med lg hlegs m hm' d a hv hinactive κ t α hk hρ ht hα0 hα1 => ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨⟨⟨t1, t2⟩, t3, t4⟩, t5, t6⟩ := hT
  have he := henv i t5
  have hT1 : 1 ≤ W.T i := by linarith [he.hT]
  have hT0 : 0 < W.T i := by linarith
  have hX := X_one (i := i) h
  have hX0 : 0 < W.X i := by linarith
  have hy := y_pos (c := c); have hty := y_eq (c := c); have hth := theta_le (c := c)
  have hi := he.hi; have hiy := he.hy
  set u := |e₁ * C'| with hu
  have hu0 : 0 ≤ u := abs_nonneg _
  have hY : (W.T i ^ e₁) ^ C' ≤ W.T i ^ u := by
    rw [← Real.rpow_mul hT0.le]; exact Real.rpow_le_rpow_of_exponent_le hT1 (le_abs_self _)
  obtain ⟨hr, hn, hsource, hmed, hlg⟩ := hlegs
  rw [List.length_ofFn] at hn
  have hnsq : ∀ f, Tame W c i nB f → nsq (part 0 (W.X i ^ (c.A : ℝ)) f) ≤ W.𝓛 i := fun f hf => by
    have := (hE i t6 f hf).2.2; simpa using this
  set x : Fin m → ℝ := MeanValueIntermediateSteps.ind (d.piece a) c.y with hx
  have hx0 : ∀ b, 0 ≤ x b ∧ x b ≤ c.y := fun b => by simp only [hx, MeanValueIntermediateSteps.ind]; split_ifs <;> constructor <;> linarith
  have hα : ∀ b, 0 ≤ (α b).re ∧ (α b).re ≤ 3 * c.y := fun b => by
    rcases hg : d.g b with _ | l
    · rw [hα0 b hg, Complex.zero_re]; constructor <;> linarith
    · rw [hα1 b l hg]; constructor <;> linarith
  set ξ : Fin m → KindPoint B := fun b => mv W i M (κ b) (t b) (x b) with hξ
  have hbdd : ∀ b, Bdd W c i (ξ b) := fun b => mv_bdd h he (hk b) (ht b) (hx0 b).1 (hx0 b).2
  have notLong : ∀ l, d.g (d.cL l) = none ∨ l ∈ d.s → x (d.cL l) = 0 := by
    intro l hl
    simp only [hx, MeanValueIntermediateSteps.ind]; rw [if_neg]
    intro hp
    rcases hinactive with ⟨l₀, hg, hc⟩ | ⟨hg, -, hc, -⟩
    · rcases hl with hl | hl
      · rw [hp.2, hg] at hl; simp at hl
      · have := hp.2; rw [hg, hv.2.1 l hl, Option.some.injEq] at this; exact hc (this ▸ hp)
    · exact hc l hp
  have hpairs : ‖∏ b, ∏ b', if b < b' then
      (let γ := if d.g b = d.g b' then 0 else α b + α b'
       if (b, b') ∈ d.Edges₂ then pfG W γ (ξ b) (ξ b') - regularPairFactor W (W.T i ^ e₁) γ (ξ b) (ξ b') else regularPairFactor W (W.T i ^ e₁) γ (ξ b) (ξ b'))
      else 1‖ ≤ (max 1 (Kp + Kg)) ^ c.R ^ 2 * W.T i ^ ((c.R : ℝ) ^ 2 * max (8 * CoupleDenominatorExponent c + 16) u) := by
    set P := max (8 * CoupleDenominatorExponent c + 16) u
    have hP0 : 0 ≤ P := hu0.trans (le_max_right _ _)
    set b₀ := max 1 (Kp + Kg) * W.T i ^ P
    have hb0 : 1 ≤ b₀ := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow hT1 hP0)
    have : ‖∏ b, ∏ b', if b < b' then
      (let γ := if d.g b = d.g b' then 0 else α b + α b'
       if (b, b') ∈ d.Edges₂ then pfG W γ (ξ b) (ξ b') - regularPairFactor W (W.T i ^ e₁) γ (ξ b) (ξ b') else regularPairFactor W (W.T i ^ e₁) γ (ξ b) (ξ b'))
      else 1‖ ≤ (b₀ ^ c.R) ^ c.R := by
      refine prod_bd _ (one_le_pow₀ hb0) (by simpa using hm') fun b => prod_bd _ hb0 (by simpa using hm') fun b' => ?_
      by_cases hlt : b < b'
      · rw [if_pos hlt]
        simp only
        set γ : ℂ := if d.g b = d.g b' then 0 else α b + α b' with hγ
        have hγr : |γ.re| ≤ 1 := by
          rw [hγ]; split_ifs
          · simp
          · rw [Complex.add_re, abs_le]; constructor <;> linarith [hα b, hα b']
        have hR : ‖regularPairFactor W (W.T i ^ e₁) γ (ξ b) (ξ b')‖ ≤ Kg * W.T i ^ P :=
          ((hreg i t1 γ (ξ b) hγr (hbdd b)).1 _ (hbdd b')).trans (up hT1 hKg.le le_rfl (le_max_right _ _)
            (mul_le_mul_of_nonneg_left hY hKg.le))
        split_ifs with hE
        · have hG : ‖pfG W γ (ξ b) (ξ b')‖ ≤ Kp * W.T i ^ P := by
            refine up hT1 (by linarith) le_rfl (le_max_left _ u) (hpf i t4 he M hM (κ b) (κ b') (hk b) (hk b')
              (t b) (ht b) (t b') (ht b') (x b) (x b') (hx0 b).1 (hx0 b).2 (hx0 b').1 (hx0 b').2 γ ?_)
            rw [hγ]; split_ifs with hg
            · refine Or.inr ⟨rfl, ?_⟩
              simp only [hx, MeanValueIntermediateSteps.ind, piece_edge d hv a hE hg]
            · refine Or.inl ?_
              rw [Complex.add_re]
              rcases h1 : d.g b with _ | l
              · rcases h2 : d.g b' with _ | l'
                · exact absurd (h1.trans h2.symm) hg
                · linarith [hα1 b' l' h2, (hα b).1]
              · linarith [hα1 b l h1, (hα b').1]
          calc _ ≤ _ := norm_sub_le _ _
            _ ≤ Kp * W.T i ^ P + Kg * W.T i ^ P := add_le_add hG hR
            _ ≤ b₀ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        · exact hR.trans (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) (by positivity))
      · rw [if_neg hlt]; simpa using hb0
    refine this.trans_eq ?_
    rw [← pow_mul, ← sq, mul_pow, ← Real.rpow_natCast (W.T i ^ P), ← Real.rpow_mul hT0.le]
    push_cast; ring_nf
  have hse : ‖∏ b, if b ∈ d.MarkedVertices then src W a₀ (α b) (ξ b) - srcReg W (W.T i ^ e₁) a₀ (α b) (ξ b) else srcReg W (W.T i ^ e₁) a₀ (α b) (ξ b)‖
      ≤ (max 1 (1 + Ks + Kg)) ^ c.R * W.T i ^ ((c.R : ℝ) * max 4 u) := by
    set P := max 4 u
    have hP4 : (4 : ℝ) ≤ P := le_max_left _ _
    set b₀ := max 1 (1 + Ks + Kg) * W.T i ^ P
    refine (prod_bd _ (k := c.R) (b := b₀) (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow hT1 (by linarith)))
      (by simpa using hm') fun b => ?_).trans_eq ?_
    · have hR : ‖srcReg W (W.T i ^ e₁) a₀ (α b) (ξ b)‖ ≤ Kg * W.T i ^ P :=
        ((hreg i t1 (α b) (ξ b) (by rw [abs_le]; constructor <;> linarith [hα b]) (hbdd b)).2 a₀ hsource).trans
          (up hT1 hKg.le le_rfl (le_max_right _ _) (mul_le_mul_of_nonneg_left hY hKg.le))
      split_ifs with hS
      · have hG : ‖src W a₀ (α b) (ξ b)‖ ≤ (1 + Ks) * W.T i ^ P := by
          rcases hg : d.g b with _ | l
          · have hx' : x b = 0 := by
              simp only [hx, MeanValueIntermediateSteps.ind]; rw [if_neg]
              intro hp
              rcases hinactive with ⟨l₀, hg', -⟩ | ⟨-, hno, -⟩
              · rw [hp.2, hg'] at hg; simp at hg
              · exact hno b hp hS
            rw [hα0 b hg, show ξ b = pt W i M (κ b) (t b) by simp only [hξ, hx', mv_zero]]
            refine up hT1 hKs.le (by linarith) (show (1 : ℝ) ≤ P by linarith) ?_
            exact ((hsrc i t2 M hM 0 (Or.inl rfl)).2 a₀ hsource).1 _ ⟨hk b, t b, ht b, rfl⟩ |>.1
          · refine up hT1 zero_le_one (by linarith) hP4 ?_
            rw [one_mul, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hsup : ∀ p, a₀ p ≠ 0 → (nm p : ℝ) ≤ W.T i ^ e₁ := fun p hp => not_lt.1 fun hlt => hp (hsource.2 p hlt)
            have hle : W.T i ^ e₁ ≤ W.X i ^ (c.A : ℝ) := by
              rw [X_rpow h]
              exact Real.rpow_le_rpow_of_exponent_le hT1
                (hNe.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast h.A1.1)))
            refine src_le h hm he (Real.one_le_rpow hT1 he₁0) hsup ?_ fun q hq => ?_
            · have := hnsq a₀ hsource.1
              rwa [part_eq h fun p hp => (hsup p hp).trans hle] at this
            · have hq' := near_of_mem_mems_pt_add h he (hk b) (ht b) (x b) q hq
              obtain ⟨q0, -, q2, -⟩ := near_re he (hx0 b).1 (hx0 b).2 hq'
              exact ⟨hq'.1, by rw [abs_of_nonneg q0, hα1 b l hg]; linarith⟩
        calc _ ≤ _ := norm_sub_le _ _
          _ ≤ (1 + Ks) * W.T i ^ P + Kg * W.T i ^ P := add_le_add hG hR
          _ ≤ b₀ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · exact hR.trans (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) (by positivity))
    · rw [mul_pow, ← Real.rpow_natCast (W.T i ^ P), ← Real.rpow_mul hT0.le, mul_comm P]
  have hlong : ‖∏ l, pr (lg l) (sh (chG W (ξ (d.cL l))) (if l ∈ d.s then 0 else α (d.cL l)))‖ ≤
      (max 1 EA) ^ c.R * W.T i ^ (c.R : ℝ) := by
    refine (prod_bd _ (k := c.R) (b := max 1 EA * W.T i) (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hT1)
      (by simp [Consts.R]; omega) fun l => ?_).trans_eq (by rw [mul_pow, Real.rpow_natCast])
    have hβ : ((if l ∈ d.s then 0 else α (d.cL l)) = 0 ∧ x (d.cL l) ≤ 0) ∨
        ((if l ∈ d.s then 0 else α (d.cL l)).re = 3 * c.y ∧ (0 : ℝ) ≤ 0) := by
      split_ifs with hl
      · exact Or.inl ⟨rfl, (notLong l (Or.inr hl)).le⟩
      · rcases hg : d.g (d.cL l) with _ | l'
        · exact Or.inl ⟨hα0 _ hg, (notLong l (Or.inl hg)).le⟩
        · exact Or.inr ⟨hα1 _ l' hg, le_rfl⟩
    refine (leg_le h hm he (σ := (c.A : ℝ)) (Nat.cast_nonneg _) le_rfl (fun p hp => by simpa using ((hlg l).2 p hp).2)
      (hnsq _ (hlg l).1) (hk (d.cL l)) (ht _) (hx0 _).1 (hx0 _).2 hβ).trans ?_
    rw [mul_zero, Real.rpow_zero, mul_one]
    exact mul_le_mul (le_max_right _ _) (by linarith [L_le (i := i) h]) (by linarith [he.hL]) (by positivity)
  have hmedium : ‖∏ k, pr (med k) (sh (chG W (ξ (d.cM k))) (α (d.cM k)))‖ ≤
      (max 1 EM) ^ nB * W.T i * W.X i ^ (c.y / 2) := by
    set x' : Fin n → ℝ := fun k => if d.g a = none ∧ d.cM k ∈ d.piece a then c.y else 0 with hx'
    have hsum : ∑ k, x' k ≤ c.y := by
      simp only [hx', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_of_le_one_left hy.le ?_
      rcases hinactive with ⟨l₀, hg, -⟩ | ⟨hg, -, -, hc⟩
      · simp [hg]
      · rw [Set.ncard_eq_toFinset_card'] at hc
        exact_mod_cast (le_of_eq_of_le (by congr 1; ext k; simp [hg]) hc)
    have hone : ∀ k, ‖pr (med k) (sh (chG W (ξ (d.cM k))) (α (d.cM k)))‖ ≤
        max 1 EM * W.T i ^ ((nB + 1 : ℝ)⁻¹) * W.X i ^ (1 / 2 * x' k) := by
      intro k
      obtain ⟨hk1, hk2⟩ := hmed (med k) (by simp [List.mem_ofFn])
      have hβ : (α (d.cM k) = 0 ∧ x (d.cM k) ≤ x' k) ∨ ((α (d.cM k)).re = 3 * c.y ∧ 0 ≤ x' k) := by
        rcases hg : d.g (d.cM k) with _ | l'
        · refine Or.inl ⟨hα0 _ hg, ?_⟩
          simp only [hx, hx', MeanValueIntermediateSteps.ind]
          split_ifs with q1 q2 q3
          · exact le_rfl
          · exact absurd ⟨by rw [← q1.2, hg], q1⟩ q2
          · exact hy.le
          · exact le_rfl
        · exact Or.inr ⟨hα1 _ l' hg, by simp only [hx']; split_ifs <;> linarith⟩
      refine (leg_le h hm he (σ := (1 / 2 : ℝ)) (by norm_num)
        (le_trans (by norm_num) (show (1 : ℝ) ≤ c.A by exact_mod_cast h.A1.1)) (fun p hp => (hk2 p hp).2) (hnsq _ hk1)
        (hk (d.cM k)) (ht _) (hx0 _).1 (hx0 _).2 hβ).trans ?_
      calc _ ≤ 4 * Real.exp (3 * (1 / 2 : ℝ) * W.N) * W.X i ^ (1 / 2 * x' k) * ((nB + 1 : ℝ) * W.T i ^ ((nB + 1 : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left (log_le_eps hT1 nB) (by positivity)
        _ = EM * W.T i ^ ((nB + 1 : ℝ)⁻¹) * W.X i ^ (1 / 2 * x' k) := by simp only [EM]; ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => hone k).trans ?_
    rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hX0, ← Finset.mul_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    refine mul_le_mul (mul_le_mul (pow_le_pow_right₀ (le_max_left _ _) hn) ?_ (by positivity) (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity) (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    refine (Real.rpow_le_rpow_of_exponent_le hT1 ?_).trans_eq (Real.rpow_one _)
    rw [inv_mul_le_iff₀ (by positivity)]
    have : (n : ℝ) ≤ nB := by exact_mod_cast hn
    linarith
  set Cw := 2 * (c.C + 3 + 2 * c.C₁ * c.C) + 2 * CoupleDenominatorExponent c + 2
  have hw : ‖∏ b, wt W c i (ξ b)‖ ≤ Kw ^ c.R * W.T i ^ ((c.R : ℝ) * Cw) * W.X i ^ (-c.y) * ∏ b, (rho W (κ b))⁻¹ := by
    have hC0 : 0 ≤ Cw := by
      have := h.A1.2.1; have := h.A1.2.2.1; have := Cn_nonneg₂ h
      simp only [Cw]; nlinarith
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ =>
      hwt i t3 he M (κ b) (hk b) (hρ b) (t b) (ht b) (x b) (hx0 b).1 (hx0 b).2).trans ?_
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (pow_le_pow_right₀ hKw hm') ?_ (by positivity) (by positivity))
      ?_ (Finset.prod_nonneg fun b _ => by positivity) (by positivity)) (Finset.prod_nonneg fun b _ => inv_nonneg.2 (hρ b).le)
    · rw [← Real.rpow_natCast (W.T i ^ Cw), ← Real.rpow_mul hT0.le, mul_comm]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (mul_le_mul_of_nonneg_right (by exact_mod_cast hm') hC0)
    · rw [← Real.rpow_sum_of_pos hX0]
      refine Real.rpow_le_rpow_of_exponent_le hX ?_
      rw [Finset.sum_neg_distrib, neg_le_neg_iff]
      have : x a = c.y := by simp [hx, MeanValueIntermediateSteps.ind, Dg.piece, Dg.comp]
      rw [← this]
      exact Finset.single_le_sum (fun b _ => (hx0 b).1) (Finset.mem_univ a)
  have hmn : ‖W.placewiseMean i 1 (a₀ + ∑ b, sh (chG W (ξ b)) (α b))‖ ≤ max 1 Km :=
    (hmean i he M a₀ hsource.1 m hm' κ t x α fun b => ⟨hk b, ht b, (hx0 b).1, (hx0 b).2, hα b⟩).trans (le_max_right _ _)
  obtain ⟨o₀, hΓ, hint, -⟩ := hpt B c W h i
  have hint1 : (∫ o, ∏ b, W.Γs i (α b) (kindPointMembers (ξ b)) o ∂W.μΩ i) = 1 := by rw [hint]; simp [hΓ]
  have hρ0 : 0 ≤ ∏ b, (rho W (κ b))⁻¹ := Finset.prod_nonneg fun b _ => inv_nonneg.2 (hρ b).le
  show ‖diagramIntegrand W c i e₁ a₀ med lg d ξ α‖ ≤ _
  unfold diagramIntegrand
  simp only [norm_mul]
  calc _ ≤ ((max 1 (Kp + Kg)) ^ c.R ^ 2 * W.T i ^ ((c.R : ℝ) ^ 2 * max (8 * CoupleDenominatorExponent c + 16) u)) *
        ((max 1 (1 + Ks + Kg)) ^ c.R * W.T i ^ ((c.R : ℝ) * max 4 u)) * ((max 1 EA) ^ c.R * W.T i ^ (c.R : ℝ)) *
        ((max 1 EM) ^ nB * W.T i * W.X i ^ (c.y / 2)) *
        (Kw ^ c.R * W.T i ^ ((c.R : ℝ) * Cw) * W.X i ^ (-c.y) * ∏ b, (rho W (κ b))⁻¹) * max 1 Km * 1 := by
        gcongr
        simp [hint1]
    _ = _ := by
        rw [show W.X i ^ (-c.y / 2) = W.X i ^ (c.y / 2) * W.X i ^ (-c.y) by rw [← Real.rpow_add hX0]; ring_nf]
        simp only [ShiftIntegrandExponent, Cw, Real.rpow_add hT0, Real.rpow_one]
        ring

end ArtinGaloisProofs.IdlePieceBound
