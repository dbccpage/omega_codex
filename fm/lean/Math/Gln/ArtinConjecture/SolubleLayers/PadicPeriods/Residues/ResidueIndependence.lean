import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.CosetResidue
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.P.LubinTateResidues
open Phase Phase.LT
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : Cover B f κ} {n : ℕ}
  {d : Type} [Fintype d] [DecidableEq d]
local notation "𝕠" => WittVector p κ
variable {F G : (d → L.X) → C} {h : ℕ}

theorem rad_lt {m : ℕ} (k : m < h) : ‖L.rad h‖ < ‖(p : 𝕠) ^ m • L.ξ‖ := by
  refine (rad_anti (show m + 1 ≤ h from k)).trans_lt ?_
  simp only [ϖ_rad, ϖ_ξ', ϖ_lt_iff, ← pow_succ']
  exact lt_mul_of_one_lt_left (pow_pos (pow_pos pR0 _) _) (one_lt_prime_pow_div_prime L)

theorem rad_lt' {a : 𝕠} (k : ¬ (p : 𝕠) ^ h ∣ a) : ‖L.rad h‖ < ‖a • L.ξ‖ := by
  obtain ⟨m, u, rfl⟩ := a.exists_eq_pow_p_mul' (by rintro rfl; simp at k)
  refine (rad_lt (m := m) (not_le.1 fun e => k ((pow_dvd_pow _ e).mul_right _))).trans_le (le_of_eq_of_le ?_ (L.norm_smul ↑u⁻¹ _))
  rw [smul_smul, mul_comm, Units.mul_inv_cancel_right]

variable (L n d) in
def mults : Submonoid ((d → L.X) → C) where
  carrier := {u | ∃ (c : C) (m : (d → L.X) → B.T), (∀ b, L.IsMul fun x => m (x + L.cen b)) ∧ ∀ x, u x = c * (B.teich n).tm (m x)}
  one_mem' := ⟨1, 1, fun _ => .one, by simp⟩
  mul_mem' := fun ⟨c, m, h, e⟩ ⟨c', m', h', e'⟩ => ⟨c * c', m * m', fun b =>
    ⟨fun U hU => ((h b).1 U hU).mul hU ((h' b).1 U hU), fun x => nmul ((h b).2 x) ((h' b).2 x)⟩, fun x => by simp [e, e']; ring⟩

theorem exists_runge {ι : Type} (b : ι → d → 𝕠) (a : d → 𝕠) (S : Finset ι) (hS : ∀ j ∈ S, ∃ i, ¬ (p : 𝕠) ^ h ∣ a i - b j i) :
    ∃ u ∈ mults L n d, Close (L.torus (rd L d h)) (fun x => u (x + L.cen a)) (fun _ => 1) ∧
      ∀ j ∈ S, ∀ x ∈ L.torus (rd L d h), ‖u (x + L.cen (b j))‖ ≤ 2⁻¹ := by
  classical
  induction S using Finset.induction_on_max_value fun j => ‖L.cen a - L.cen (b j)‖ with
  | empty => exact ⟨1, one_mem _, ⟨0, by simp⟩, by simp⟩
  | insert j S _ mx ih => ?_
  rw [Finset.forall_mem_insert] at hS
  obtain ⟨u, hu, cu, su⟩ := ih hS.2
  obtain ⟨i0, h0⟩ := hS.1
  have : Nonempty d := ⟨i0⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖L.cen a i - L.cen (b j) i‖
  have lt : ‖L.rad h‖ < ‖L.cen a i - L.cen (b j) i‖ := (rad_lt' h0).trans_le (by rw [sub_smul]; exact hi i0)
  have D0 := (norm_nonneg _).trans_lt lt
  obtain ⟨t, ht⟩ : ∃ t, t = L.c (L.cen a i) - L.c (L.cen (b j) i) := ⟨_, rfl⟩
  have nt : ‖t‖ = ‖L.cen a i - L.cen (b j) i‖ := ht ▸ L.norm_sub _ _
  obtain ⟨m, hm⟩ : ∃ m : (d → L.X) → B.T, ∀ x, m x = (L.c (x i) - L.c (L.cen (b j) i)) / t := ⟨_, fun _ => rfl⟩
  have one (x : L.X) : ‖L.c x‖ ≤ 1 := by simpa using (L.norm_lt x).le
  have mem : (fun x => (B.teich n).tm (m x)) ∈ mults L n d := ⟨(B.teich n).tm t⁻¹, fun x => L.c (x i) - L.c (L.cen (b j) i),
    fun _ => ⟨fun U hU => (hol_add hU i _).sub hU (.const _), fun _ => norm_sub_le_of_le_ultrametric₂ (one _) (one _)⟩, by simp [hm, div_eq_inv_mul]⟩
  have le1 (z : d → L.X) (hz : ‖L.cen a - z‖ ≤ ‖L.cen a - L.cen (b j)‖) x (hx : x ∈ L.torus (rd L d h)) : ‖m (x + z)‖ ≤ 1 := by
    rw [hm, norm_div, L.norm_sub, nt, div_le_one D0, Pi.add_apply, add_sub_assoc]
    exact norm_add_le_of_le_ultrametric₄ ((hx i).trans_le lt.le) (norm_sub_le_trans_ultrametric₂ ((norm_sub_rev _ _).trans_le
      (((norm_le_pi_norm _ i).trans hz).trans ((pi_norm_le_iff_of_nonneg D0.le).2 hi))) le_rfl)
  have c1 : ‖(B.teich n).tm (L.rad h / t)‖ < 1 := by
    rw [Teich.normTeichmuller₂]; exact Real.rpow_lt_one (norm_nonneg _) (by rwa [norm_div, nt, div_lt_one D0]) (Teich.e_pos _)
  have cm : Close (L.torus (rd L d h)) (fun x => (B.teich n).tm (m (x + L.cen a))) fun _ => 1 := by
    refine ⟨_, max_lt c1 (B.teich n).ε_lt, fun x hx => ?_⟩
    rw [div_one, ← (B.teich n).tm.map_one]
    refine Teich.sub_le _ (le1 _ (by simp) x hx) norm_one.le (le_max_right ..) (le_max_of_le_left (Teich.le _ ?_))
    rw [hm, div_sub_one (norm_pos_iff.1 (nt ▸ D0))]; simp [ht, L.norm_sub, hx i]
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, ‖u (x + L.cen (b j))‖ ≤ c := by
    obtain ⟨c, m, k, e⟩ := hu
    exact ⟨‖c‖, fun x => e _ ▸ nmul' le_rfl (Teich.le_one _ ((k _).2 x))⟩
  obtain ⟨N, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) c1).mul_const c).eventually_le_const
    (show 0 * c < 2⁻¹ by simp)).exists
  refine ⟨_, mul_mem (pow_mem mem N) hu, by simpa using (Close.prod (.range N) fun _ _ => cm).mul cu,
    (Finset.forall_mem_insert ..).2 ⟨fun x hx => (norm_mul_le_of_le ?_ (hc x)).trans hN,
      fun l hl x hx => nmul (npow (Teich.le_one _ (le1 _ (mx l hl) x hx)) N) (su l hl x hx)⟩⟩
  rw [Pi.pow_apply, norm_pow]; gcongr
  exact Teich.le _ (by simp [hm, L.norm_sub, hx i])

theorem res_eq_zero {ι : Type} [Fintype ι] {b : ι → d → 𝕠} (hb : ∀ j l, (∀ i, (p : 𝕠) ^ h ∣ b j i - b l i) → j = l)
    (hF : ∀ b, IsAnalyticAtCoset L n h b F) (e : ∀ α, ∑ j, Res L n h (b j) F α = 0) (j α) : Res L n h (b j) F α = 0 := by
  classical
  have D : L.Dom (L.torus (rd L d h)) := rad_rd.dom
  have A {u} (hu : u ∈ mults L n d) b : IsAnalyticAtCoset L n h b fun x => u x * F x := by
    obtain ⟨c, m, k, e⟩ := hu
    simp only [e]; exact ((IsLaurentAnalyticOn.const c).mul D (((k b).1 _ D).univ.tm D)).mul D (hF b)
  have Z {u} (hu : u ∈ mults L n d) : ∑ j, Res L n h (b j) (fun x => u x * F x) α = 0 := by
    obtain ⟨c, m, k, e'⟩ := hu
    have S := op_sum (m := m) (admissible_radius_zero (L := L) 0) (by simpa using k 0) .univ 1 (fun j _ => res_conv (hF (b j))) α
    simp only [Pi.one_apply, one_mul, e, res_mul k (hF _)] at S
    have R b := res_lin c 0 (A (u := fun x => (B.teich n).tm (m x)) ⟨1, m, k, by simp⟩ b) (hF b) α
    simp only [zero_mul, add_zero] at R
    simp only [e', mul_assoc, R, ← Finset.mul_sum, ← S]; simp [Phase.LT.op]
  obtain ⟨u, hu, cu, su⟩ := exists_runge (L := L) (n := n) (h := h) b (b j) (.erase .univ j) fun l hl =>
    not_forall.1 fun k => Finset.ne_of_mem_erase hl (hb _ _ k).symm
  have T := tendsto_finsetSum .univ fun l _ => res_tendsto (hF (b l)) (u := fun N => u ^ p ^ N) (.of_forall fun N => A (pow_mem hu _) _)
    (t := if l = j then 1 else 0) (fun δ hδ => by
      split
      · subst l; simpa only [div_one, Pi.pow_apply] using cu.pow_p B hδ
      · filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp
          (tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt)).eventually_le_const hδ] with N hN x hx
        rw [sub_zero, Pi.pow_apply, norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) (su l (by simpa) x hx) _).trans hN) α
  simp only [Z (pow_mem hu _)] at T
  simpa [eq_comm] using T

theorem pp_analytic_mul_eq_zero {ρ : d → B.T} (hρ : Rad ρ) (hF : L.IsLaurentAnalyticOn (B.teich n) .univ (L.torus ρ) F) (hG : L.IsLaurentAnalyticOn (B.teich n) ∅ (L.torus ρ) G)
    (e : ∀ α, L.pp (B.teich n).tm ρ F α = 0) (α) : L.pp (B.teich n).tm ρ (fun x => G x * F x) α = 0 := by
  have D := hρ.dom (L := L.toLT)
  obtain ⟨M, hM⟩ := hF.bdd D
  refine IsLaurentAnalyticOn.ext D hG (fun G => L.pp (B.teich n).tm ρ (fun x => G x * F x) α) (‖(B.teich n).tm (mon ρ α.1)‖ * M)
    (fun G G' a a' => ?_) (fun G δ _ a k => ?_) fun r β hβ => ?_
  · simp only [add_mul]; exact principalPart_add₂ hρ (a.univ.mul D hF) (a'.univ.mul D hF) α
  · exact (norm_principalPart_le₃ hρ (a.univ.mul D hF) (fun x hx => norm_mul_le_of_le (k x hx) (hM x hx)) α).trans_eq (by ring)
  · have := principalPart_sum₂ hρ {()} (fun _ => r) (fun _ _ => (IsLaurentAnalyticOn.monomial β (by simp)).mul D hF) α
    simp only [Finset.sum_singleton] at this
    simp only [mul_assoc, this]
    refine mul_eq_zero_of_right _ (Eq.trans (shnirelmanIntegral_congr₂ hρ fun x hx => ?_)
      (e ⟨α.1 + β, fun i => add_pos_of_pos_of_nonneg (α.2 i) (hβ i (by simp))⟩))
    simp only [Phase.LT.mono, mon_add (D.ne hx), map_mul, mul_assoc]

theorem top_pole {D} {G : Mon d D → (d → L.X) → C} (hG : ∀ k, L.IsLaurentAnalyticOn (B.teich n) ∅ (L.torus (rd L d h)) (G k)) {k c}
    (cG : Close (L.torus (rd L d h)) (G k) fun _ => c) :
    ¬ ∀ α, L.pp (B.teich n).tm (rd L d h) (fun x => ∑ k, frac L n (G k) k.1 x) α = 0 := by
  intro e
  have U : L.Dom (L.torus (rd L d h)) := rad_rd.dom
  have cl i := ((ann_rad (L := L) h).close n).comp (V := L.torus (rd L d h)) (· i) fun x hx => hx i
  have inv {S i} (hi : i ∈ S) := analytic_inv_of_close_mul_Y (S := S) U hi (cl i) (analytic_logarithm_coord U n i)
  let α : Idx p d := ⟨fun _ => ppow p (n + f * -(h : ℤ)), fun _ => ppow_pos _⟩
  have A l : L.IsLaurentAnalyticOn (B.teich n) .univ _ (frac L n (G l) l.1) := analytic_div_prod_pow U (hG l) (fun i => inv (Set.mem_univ i)) _
  have P {S : Set d} := IsLaurentAnalyticOn.prod U .univ fun i _ => (analytic_logarithm_coord (n := n) (S := S) U n i).pow U (k.1 i)
  have Z := pp_analytic_mul_eq_zero rad_rd (IsLaurentAnalyticOn.sum _ fun l _ => A l) P e α
  have S := principalPart_sum₂ rad_rd .univ 1 (fun l _ => P.mul U (A l)) α
  simp only [Pi.one_apply, one_mul] at S
  simp only [Finset.mul_sum] at Z
  rw [S, Fintype.sum_eq_single k] at Z
  · obtain ⟨r, cr⟩ : ∃ r, Close (L.torus (rd L d h)) (fun x => (∏ i, Lo L n n (x i) ^ k.1 i) * frac L n (G k) k.1 x)
        fun x => r * (B.teich n).tm (L.mono x (-α.1)) := by
      refine ⟨c / ∏ _i : d, (p : C) ^ h, (cG.mul (Close.prod .univ fun i _ => (cl i).symm)).congr fun x hx => ?_⟩
      have : ∏ i, Lo L n n (x i) ^ k.1 i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((cl i).ne hx).1
      have m : (B.teich n).tm (L.mono x (-α.1)) = (∏ i, Y B f n (-h) (L.c (x i)))⁻¹ := by
        rw [Phase.LT.mono, mon_neg, map_inv₀, mon, map_prod]; simp only [α, fractionalPow_primePow]; rfl
      simp only [m, frac, pow_succ, Finset.prod_mul_distrib]
      rw [← mul_div_assoc, mul_div_mul_left _ _ this]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
    obtain ⟨t, t1, ht⟩ := id cr
    have r0 : r ≠ 0 := left_ne_zero_of_mul (cr.ne (x := fun _ => L.pt (L.rad h)) fun _ => L.norm_pt (ann_rad h).lt).2
    have T : L.IsLaurentAnalyticOn (B.teich n) .univ (L.torus (rd L d h)) _ := .term r (-α.1) (by simp)
    have := norm_principalPart_mul_le₂ rad_rd ((P.mul U (A k)).sub U T) (M := t * ‖r‖ * ‖(B.teich n).tm (mon (rd L d h) (-α.1))‖) (fun x hx => by
      have := ht x hx
      rw [div_sub_one (cr.ne hx).2, norm_div, div_le_iff₀ (norm_pos_iff.2 (cr.ne hx).2)] at this
      exact this.trans_eq (by simp only [norm_mul, norm_mono hx, mul_assoc])) α
    rw [principalPart_sub₂ rad_rd (P.mul U (A k)) T, Z, principalPart_monomial rad_rd] at this
    have := le_of_mul_le_mul_right this (Teich.pos _ (mon_ne (rad_rd (L := L)).1 _))
    simp [r0] at this; linarith
  · intro l hl
    obtain ⟨j, hj⟩ : ∃ j, l.1 j + 1 ≤ k.1 j := by
      by_contra! o
      exact hl (Subtype.ext (Finsupp.ext fun i => ((Finset.sum_eq_sum_iff_of_le fun i _ => Nat.le_of_lt_succ (o i)).1
        ((Finset.mem_finsuppAntidiag.1 k.2).1.trans (Finset.mem_finsuppAntidiag.1 l.2).1.symm) i (by simp)).symm))
    refine principalPart_eq_zero_of_holomorphic (S := {j}ᶜ) (i := j) rad_rd (((hG l).any.mul U (IsLaurentAnalyticOn.prod U .univ
      (F := fun i x => Lo L n n (x i) ^ k.1 i * (Lo L n n (x i))⁻¹ ^ (l.1 i + 1)) fun i _ => ?_)).congr fun x _ => ?_) (by simp) α
    · by_cases o : i = j
      · subst o
        exact ((analytic_logarithm_coord U n i).pow U (k.1 i - (l.1 i + 1))).congr fun x hx => by rw [pow_sub₀ _ ((cl i).ne hx).1 hj, inv_pow]
      · exact ((analytic_logarithm_coord U n i).pow U _).mul U ((inv (S := {j}ᶜ) o).pow U _)
    · simp only [frac, Finset.prod_mul_distrib, inv_pow, Finset.prod_inv_distrib]; ring

end ArtinSoluble.P.LubinTateResidues
