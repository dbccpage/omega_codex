import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.Logarithm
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

section Close
variable {α β : Type} {U U' : Set α} {F G F' G' : α → C}

def Close (U : Set α) (F G : α → C) : Prop := ∃ c < 1, ∀ x ∈ U, ‖F x / G x - 1‖ ≤ c

theorem Close.one (h : Close U F G) {x} (hx : x ∈ U) : ‖F x / G x‖ = 1 := by
  obtain ⟨c, hc, h⟩ := h
  exact (neq (b := 1) (by rw [norm_one]; exact (h x hx).trans_lt hc)).trans norm_one

theorem Close.ne (h : Close U F G) {x} (hx : x ∈ U) : F x ≠ 0 ∧ G x ≠ 0 :=
  div_ne_zero_iff.1 (norm_pos_iff.1 (by rw [h.one hx]; simp))

theorem Close.norm (h : Close U F G) {x} (hx : x ∈ U) : ‖F x‖ = ‖G x‖ := eq_of_div_eq_one (by simpa using h.one hx)

theorem Close.congr (h : Close U F G) (e : ∀ x ∈ U, F' x / G' x = F x / G x) : Close U F' G' :=
  Exists.imp (fun _ h => ⟨h.1, fun x hx => e x hx ▸ h.2 x hx⟩) h

theorem Close.comp (h : Close U F G) {V : Set β} (φ : β → α) (k : ∀ x ∈ V, φ x ∈ U) : Close V (fun x => F (φ x)) fun x => G (φ x) :=
  Exists.imp (fun _ h => ⟨h.1, fun x hx => h.2 _ (k x hx)⟩) h

theorem Close.union (h : Close U F G) (k : Close U' F G) : Close (U ∪ U') F G := by
  obtain ⟨c, hc, h⟩ := h; obtain ⟨c', hc', k⟩ := k
  exact ⟨_, max_lt hc hc', fun x hx => le_max_iff.2 (Or.imp (h x) (k x) hx)⟩

theorem Close.mul (h : Close U F G) (k : Close U F' G') : Close U (fun x => F x * F' x) fun x => G x * G' x := by
  obtain ⟨c, hc, H⟩ := id h; obtain ⟨c', hc', K⟩ := k
  refine ⟨_, max_lt hc hc', fun x hx => ?_⟩
  simpa [mul_div_mul_comm] using norm_mul_sub_mul_le (r := max c c') (h.one hx).le norm_one.le (le_max_of_le_left (H x hx)) (le_max_of_le_right (K x hx))

theorem Close.prod {ι : Type} (s : Finset ι) {F G : ι → α → C} (h : ∀ i ∈ s, Close U (F i) (G i)) :
    Close U (fun x => ∏ i ∈ s, F i x) fun x => ∏ i ∈ s, G i x := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons i s hi ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.prod_cons] using h.1.mul (ih h.2)

theorem Close.trans (h : Close U F G) (k : Close U G G') : Close U F G' :=
  (h.mul k).congr fun x hx => by have := (h.ne hx).2; field_simp

theorem Close.symm (h : Close U F G) : Close U G F := by
  obtain ⟨c, hc, H⟩ := id h
  refine ⟨c, hc, fun x hx => le_of_eq_of_le ?_ (H x hx)⟩
  rw [div_sub_one (h.ne hx).1, div_sub_one (h.ne hx).2, norm_div, norm_div, h.norm hx, norm_sub_rev]

theorem Close.of_le {a b : ℝ} (h : a < b) (b0 : 0 < b) (k : ∀ x ∈ U, ‖F x - G x‖ ≤ a) (e : ∀ x ∈ U, ‖G x‖ = b) : Close U F G :=
  ⟨a / b, (div_lt_one b0).2 h, fun x hx => by
    rw [div_sub_one (norm_pos_iff.1 (e x hx ▸ b0)), norm_div, e x hx]; gcongr; exact k x hx⟩

theorem Close.pow_p (B : Boundary p C) (h : Close U F G) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ U, ‖(F x / G x) ^ p ^ N - 1‖ ≤ δ := by
  obtain ⟨c, hc, H⟩ := id h
  obtain ⟨e, e0, e1, ce, pe⟩ : ∃ e, 0 ≤ e ∧ e < 1 ∧ c ≤ e ∧ ‖(p : C)‖ ≤ e :=
    ⟨max c ‖(p : C)‖, by simp, max_lt hc (B.norm_prime_eq_inv₈ ▸ inv_lt_one_of_one_lt₀ pR), by simp, by simp⟩
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one e0 e1)).eventually_le_const hδ] with N hN x hx
  refine le_trans ?_ hN
  clear hN
  induction N with
  | zero => simpa using (H x hx).trans hc.le
  | succ N ih =>
    have k := ((norm_pow_sub_pow_le₂ (h.one hx).le norm_one.le (p ^ N)).trans (H x hx)).trans ce
    rw [one_pow] at k
    have := norm_pow_p_sub hp.1 (npow (h.one hx).le (p ^ N)) norm_one.le pe
      ((pow_le_of_le_one (norm_nonneg _) (k.trans e1.le) (by have := hp.1.two_le; omega)).trans k)
    rw [one_pow, ← pow_mul] at this
    exact this.trans (by rw [pow_succ']; gcongr)
end Close

variable {S : Set d} {U : Set (d → L.X)} {F G : (d → L.X) → C} {h : ℕ} {r r' : ℝ} {ρ : d → B.T}

theorem Close.analytic_inv_of_close (c : Close U F G) (hU : L.Dom U) (hF : L.IsLaurentAnalyticOn (B.teich n) S U F) (hG : L.IsLaurentAnalyticOn (B.teich n) S U fun x => (G x)⁻¹) :
    L.IsLaurentAnalyticOn (B.teich n) S U fun x => (F x)⁻¹ := by
  obtain ⟨c, hc, H⟩ := c
  exact hF.inv hU hG hc (by simpa only [div_eq_mul_inv] using H)

variable (L) in
def Ann (h : ℕ) (r : ℝ) : Prop := ∃ s, 1 < s ∧ s < (p : ℝ) ^ f ∧ r = ϖ L ^ (s * ((p : ℝ) ^ f) ^ h)

theorem one_lt_prime_pow_div_prime (L : Cover B f κ) : 1 < (p : ℝ) ^ f / p := (one_lt_div pR0).2 (lt_self_pow₀ pR L.two_le)

theorem ann_rad (h) : Ann L h ‖L.rad h‖ := ⟨_, one_lt_prime_pow_div_prime L, div_lt_self (pow_pos pR0 _) pR, ϖ_rad h⟩

theorem ann_sq (h3 : 2 < p) (h) : Ann L h ‖L.rad h ^ 2‖ := by
  have k := one_lt_prime_pow_div_prime L
  have h3 : (2 : ℝ) < p := mod_cast h3
  exact ⟨(p : ℝ) ^ f / p * 2, by linarith, by nlinarith [div_mul_cancel₀ ((p : ℝ) ^ f) (pR0 (p := p)).ne'],
    by rw [norm_pow, ϖ_rad, ϖ_pow]; congr 1; ring⟩

theorem Ann.pos (a : Ann L h r) : 0 < r := by obtain ⟨s, -, -, rfl⟩ := a; exact ϖ_rpow_pos _

theorem Ann.lt (a : Ann L h r) : r < 1 := by
  obtain ⟨s, k, -, rfl⟩ := a
  have := pR0 (p := p)
  exact Real.rpow_lt_one ϖ_pos.le ϖ_lt (by positivity)

theorem Ann.cen (a : Ann L h r) {b : 𝕠} (hb : (p : 𝕠) ^ h ∣ b) : ‖b • L.ξ‖ < r := by
  obtain ⟨s, -, k, rfl⟩ := a
  have := pR0 (p := p)
  refine (L.norm_dvd hb _).trans_lt ?_
  rw [← L.norm_ppow, ϖ_ξ', ϖ_lt_iff]; gcongr

theorem Ann.pow_lt (a : Ann L h r) (a' : Ann L h r') : r ^ p ^ f < r' := by
  obtain ⟨s, k, -, rfl⟩ := a; obtain ⟨s', -, k', rfl⟩ := a'
  have := pR0 (p := p)
  rw [ϖ_pow, ϖ_lt_iff, mul_right_comm, Nat.cast_pow]; gcongr; nlinarith [four_le L]

theorem rad_anti : Antitone fun h => ‖L.rad h‖ := fun h h' k => by
  simp only [ϖ_rad, ϖ_le_iff]; gcongr; linarith [four_le L]

theorem rad_eq (h : ℕ) : ‖L.rad h‖ = ‖L.rad 0‖ ^ p ^ (f * h) := by rw [ϖ_rad, ϖ_rad, ϖ_pow]; simp [pow_mul]

theorem adm_one (a : ∀ i, Ann L h ‖ρ i‖) {b : d → 𝕠} (hb : ∀ i, (p : 𝕠) ^ h ∣ b i) : L.Adm ρ 1 b :=
  .one (fun i => (a i).lt) (fun i => (a i).cen (hb i)) fun i j => (a j).pow_lt (a i)

theorem rad_of_ann (a : ∀ i, Ann L h ‖ρ i‖) : Rad ρ := ⟨fun i => norm_pos_iff.1 (a i).pos, fun i => (a i).lt⟩

theorem Y_ppow (i) (h : ℕ) (x) : Y B f n i (L.c ((p : 𝕠) ^ h • x)) = Y B f n (i + h) (L.c x) := by rw [L.c_ppow, map_pow, Y_pow]

variable (n) in
theorem Ann.close (a : Ann L h r) : Close {x | ‖x‖ = r} (Lo L n n) fun x => (p : C) ^ h * Y B f n (-h) (L.c x) := by
  obtain ⟨s, h1, h2, rfl⟩ := a
  obtain ⟨c, hc, H⟩ := Log_dominant L n h1 h2
  refine ⟨c, hc, fun x (hx : _ = _) => ?_⟩
  obtain ⟨y, rfl⟩ := L.div h x
  simp only [Y_ppow, Lo_smul, map_pow, map_natCast, neg_add_cancel]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (norm_pos_iff.1 (by simp [B.norm_prime_eq_inv₈, hp.1.pos])))]
  refine H _ ?_
  rw [L.norm_c, ← pow_left_inj₀ (norm_nonneg _) (ϖ_rpow_pos _).le (pow_ne_zero (f * h) hp.1.ne_zero), ← L.norm_ppow, hx, ϖ_pow]
  simp [pow_mul]

theorem analytic_Y_coord_inv (hU : L.Dom U) {i} (hi : i ∈ S) (l) : L.IsLaurentAnalyticOn (B.teich n) S U fun x => (Y B f n l (L.c (x i)))⁻¹ := by
  simpa using analytic_Y_comp (n := n) hU (isLaurentAnalyticOn_coord_zpow (S := S) i (-1) (by simp [hi])) l

theorem analytic_inv_of_close_mul_Y (hU : L.Dom U) {i} (hi : i ∈ S) {l a} (c : Close U F fun x => a * Y B f n l (L.c (x i)))
    (hF : L.IsLaurentAnalyticOn (B.teich n) S U F) : L.IsLaurentAnalyticOn (B.teich n) S U fun x => (F x)⁻¹ :=
  c.analytic_inv_of_close hU hF (by simpa only [mul_inv] using (IsLaurentAnalyticOn.const a⁻¹).mul hU (analytic_Y_coord_inv hU hi l))

theorem analytic_div_prod_pow (hU : L.Dom U) (hG : L.IsLaurentAnalyticOn (B.teich n) ∅ U G) {w : d → (d → L.X) → C}
    (hw : ∀ i, L.IsLaurentAnalyticOn (B.teich n) S U fun x => (w i x)⁻¹) (k : d → ℕ) : L.IsLaurentAnalyticOn (B.teich n) S U fun x => G x / ∏ i, w i x ^ k i := by
  simpa [div_eq_mul_inv] using hG.any.mul hU (IsLaurentAnalyticOn.prod hU .univ fun i _ => (hw i).pow hU (k i))

variable (L n) in
def Holo (r : ℝ) (G : (d → L.X) → C) : Prop :=
  ∀ b U, L.Dom U → (∀ x ∈ U, ∀ i, ‖x i‖ ≤ r) → L.IsLaurentAnalyticOn (B.teich n) ∅ U fun x => G (x + L.cen b)

variable (L n) in
def frac (G : (d → L.X) → C) (k : d →₀ ℕ) (x : d → L.X) : C := G x / ∏ i, Lo L n n (x i) ^ (k i + 1)

theorem frac_add (k x b) : frac L n G k (x + L.cen b) = G (x + L.cen b) / ∏ i, Lo L n n (x i) ^ (k i + 1) := by
  simp [frac, Phase.LT.cen]

theorem Holo.an₂ (H : Holo L n r G) {ρ' : d → B.T} (a : ∀ i, Ann L h ‖ρ i‖) (a' : ∀ i, Ann L h ‖ρ' i‖) (l : ∀ i, ‖ρ i‖ ≤ r)
    (l' : ∀ i, ‖ρ' i‖ ≤ r) (k b) : L.IsLaurentAnalyticOn (B.teich n) .univ (L.torus ρ ∪ L.torus ρ') fun x => frac L n G k (x + L.cen b) := by
  have hU : L.Dom (L.torus ρ ∪ L.torus ρ') := (rad_of_ann a).dom.union (rad_of_ann a').dom
  simp only [frac_add]
  exact analytic_div_prod_pow hU (H b _ hU fun x hx i => hx.elim (fun e => (e i).trans_le (l i)) fun e => (e i).trans_le (l' i))
    (fun i => analytic_inv_of_close_mul_Y hU (Set.mem_univ i) ((((a i).close n).union ((a' i).close n)).comp (fun x : d → L.X => x i)
      fun x hx => Or.imp (· i) (· i) hx) (analytic_logarithm_coord hU n i)) _

theorem Holo.an (H : Holo L n r G) (a : ∀ i, Ann L h ‖ρ i‖) (l : ∀ i, ‖ρ i‖ ≤ r) (k b) :
    L.IsLaurentAnalyticOn (B.teich n) .univ (L.torus ρ) fun x => frac L n G k (x + L.cen b) := by simpa using H.an₂ a a l l k b

theorem hol_add (hU : L.Dom U) (i : d) (z : L.X) : L.IsLaurentAnalyticOn (.id p B.T) S U fun x => L.c (x i + z) := by
  simpa using (Hol.smul_add hU 1 (.coord hU i) (.const z)).1.any (S := S)

end ArtinSoluble.P.LubinTateResidues
