import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Maps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Evaluation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.LocalHolomorphy
open Filter Topology IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Edge
open Iwasawa Chars
variable {p : ℕ} [Fact p.Prime] {α G H Λ Λ' C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ']
  [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C]
  [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A}
  (E : Edge p G) {E' : Edge p H} {φ : G →ₜ* H} (hι : IsPoint ι) {x y : E.𝔸 Λ}

theorem val_chars_map {C' : Type} [NormedField C'] [NormedAlgebra C' A] (f : C →+* C') (hf)
    (e : ∀ c, algebraMap C' A (f c) = algebraMap C A c) (ι : Λ →+* A) (x : E.𝔸 Λ) (χ : Chars G C) :
    E.val ι x (Chars.map f hf χ) = E.val ι x χ := by
  simp only [val, Bdry.val, t_map, ← map_pow, ← map_inv₀, Algebra.smul_def, e,
    ← ev_congr (p := p) ι _ (χ := χ) (χ' := Chars.map f hf χ) fun g => (e _).symm]

include hι

variable (C) in
theorem exists_small : ∃ M : ℝ, ∀ c : ℕ, ∀ᶠ χ in E.near C, (∀ k, ∀ a ∈ maximalIdeal Λ ^ k, ‖ι a‖ ≤ M * (‖E.t χ‖ ^ c) ^ k) ∧
    ∀ k, ∀ a ∈ E.I Λ ^ k, ‖ev ι a χ‖ ≤ M * (‖E.t χ‖ ^ c) ^ k := by
  obtain ⟨M, r, h0, h1, H⟩ := hι.exists_forall
  refine ⟨M, fun c => ?_⟩
  filter_upwards [E.eventually_le_pow C h1 c, E.eventually_nearSet C c] with χ a b
  exact ⟨H _ a, norm_ev_of_mem (h0.trans a) (H _ a) fun d hd => b.2 d hd.1 hd.2⟩

theorem eventually_conv (c : ℕ) : ∀ᶠ χ in E.near C, E.Conv ι c χ := by
  obtain ⟨M, H⟩ := E.exists_small C hι
  filter_upwards [H (c + 1), E.eventually_nearSet C 1] with χ a b
  refine ⟨⟨hι.evHom χ, rfl⟩, ?_, E.t_ne_zero b, E.norm_t_lt χ, M, _, by positivity,
    pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.2 (E.t_ne_zero b)) (E.norm_t_lt χ) c.lt_succ_self, a.2⟩
  rw [← hι.evHom_apply, T, map_sub, map_one, hι.evHom_apply, ev_of, t, map_sub, map_one]

theorem val_algebraMap : ∀ᶠ χ in E.near C, ∀ a, E.val ι (algebraMap (Iwasawa Λ G) _ a) χ = ev ι a χ :=
  (E.eventually_conv hι 0).mono fun _ h => Bdry.Conv.val_algebraMap h
theorem val_zero : ∀ᶠ χ in E.near C, E.val ι 0 χ = 0 := (E.eventually_conv hι 0).mono fun _ h => Bdry.Conv.val_zero h
theorem val_one : ∀ᶠ χ in E.near C, E.val ι 1 χ = 1 := (E.eventually_conv hι 0).mono fun _ h => Bdry.Conv.val_one h
theorem val_add (hx : x.IsOver) (hy : y.IsOver) : ∀ᶠ χ in E.near C, E.val ι (x + y) χ = E.val ι x χ + E.val ι y χ :=
  (hx.eventually.and hy.eventually).exists.elim fun c k => (E.eventually_conv hι c).mono fun _ h => Bdry.Conv.val_add h k.1 k.2
theorem val_sub (hx : x.IsOver) (hy : y.IsOver) : ∀ᶠ χ in E.near C, E.val ι (x - y) χ = E.val ι x χ - E.val ι y χ :=
  (hx.eventually.and hy.eventually).exists.elim fun c k => (E.eventually_conv hι c).mono fun _ h => Bdry.Conv.val_sub h k.1 k.2
theorem val_mul (hx : x.IsOver) (hy : y.IsOver) : ∀ᶠ χ in E.near C, E.val ι (x * y) χ = E.val ι x χ * E.val ι y χ :=
  (hx.eventually.and hy.eventually).exists.elim fun c k => (E.eventually_conv hι c).mono fun _ h => Bdry.Conv.val_mul h k.1 k.2

variable (C) in
def valGerm : Bdry.dagger (E.I Λ) (E.T Λ) →+* Germ (E.near C) A where
  toFun x := (E.val (C := C) ι x.1 : Germ (E.near C) A)
  map_zero' := Germ.coe_eq.2 (E.val_zero hι)
  map_one' := Germ.coe_eq.2 (E.val_one hι)
  map_add' x y := Germ.coe_eq.2 (E.val_add hι x.2 y.2)
  map_mul' x y := Germ.coe_eq.2 (E.val_mul hι x.2 y.2)

theorem val_sum (s : Finset α) {x : α → E.𝔸 Λ} (hx : ∀ i ∈ s, (x i).IsOver) :
    ∀ᶠ χ in E.near C, E.val ι (∑ i ∈ s, x i) χ = ∑ i ∈ s, E.val ι (x i) χ := by
  induction s using Finset.cons_induction with
  | empty => exact E.val_zero hι
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at hx
    filter_upwards [ih hx.2, E.val_add hι hx.1 ((Bdry.dagger _ _).sum_mem hx.2)] with χ h k
    rw [Finset.sum_cons, Finset.sum_cons, k, h]

theorem val_prod (s : Finset α) {x : α → E.𝔸 Λ} (hx : ∀ i ∈ s, (x i).IsOver) :
    ∀ᶠ χ in E.near C, E.val ι (∏ i ∈ s, x i) χ = ∏ i ∈ s, E.val ι (x i) χ := by
  induction s using Finset.cons_induction with
  | empty => exact E.val_one hι
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at hx
    filter_upwards [ih hx.2, E.val_mul hι hx.1 ((Bdry.dagger _ _).prod_mem hx.2)] with χ h k
    rw [Finset.prod_cons, Finset.prod_cons, k, h]

theorem val_map_uniform (h : E.IsHom E' φ) (f : Λ' →+* Λ) [IsLocalHom f] (c : ℕ) :
    ∀ᶠ χ in E'.near C, ∀ m (x : E.𝔸 Λ'), x.Over c m → E'.val ι (map h f x) χ = E.val (ι.comp f) x (χ.comp φ) := by
  obtain ⟨n, hn⟩ := over_map f h
  filter_upwards [E'.eventually_conv hι (n * (c + 1)), (h.tendsto C).eventually (E.eventually_conv (hι.comp f) c)] with χ a b m x hx
  exact Bdry.Conv.val_map b a (extends_map f h) (fun a => (hι.ev_push φ _ χ).trans (ev_mapCoeff ι f a _)) (hn c m) hx

theorem val_map (h : E.IsHom E' φ) (f : Λ' →+* Λ) [IsLocalHom f] {x : E.𝔸 Λ'} (hx : x.IsOver) :
    ∀ᶠ χ in E'.near C, E'.val ι (map h f x) χ = E.val (ι.comp f) x (χ.comp φ) := by
  obtain ⟨c, m, hx⟩ := hx
  exact (E.val_map_uniform hι h f c).mono fun _ k => k m x hx

theorem val_spec (f : Λ' →+* Λ) [IsLocalHom f] {x : E.𝔸 Λ'} (hx : x.IsOver) :
    ∀ᶠ χ in E.near C, E.val ι (E.spec f x) χ = E.val (ι.comp f) x χ := E.val_map hι E.isHom_id f hx

theorem val_twist_uniform [IsAdicComplete (maximalIdeal Λ) Λ] (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ)
    (χ₀ : Chars G C) (e : ∀ g, ι (η g) = algebraMap C A (χ₀ g)) (c : ℕ) :
    ∀ᶠ χ in E.near C, ∀ m (x : E.𝔸 Λ), x.Over c m → E.val ι (E.twist η hη x) χ = E.val ι x (χ₀ * χ) := by
  obtain ⟨n, hn⟩ := (E.extends_twist η hη).exists_over
  filter_upwards [E.eventually_conv hι (n * (c + 1)), (E.tendsto_mul χ₀).eventually (E.eventually_conv hι c)] with χ a b m x hx
  exact Bdry.Conv.val_map b a (E.extends_twist η hη) (fun a => hι.ev_twist _ _ η _ χ₀ e a χ) (hn c m) hx

theorem val_twist [IsAdicComplete (maximalIdeal Λ) Λ] (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ)
    (χ₀ : Chars G C) (e : ∀ g, ι (η g) = algebraMap C A (χ₀ g)) (hx : x.IsOver) :
    ∀ᶠ χ in E.near C, E.val ι (E.twist η hη x) χ = E.val ι x (χ₀ * χ) := by
  obtain ⟨c, m, hx⟩ := hx
  exact (E.val_twist_uniform hι η hη χ₀ e c).mono fun _ k => k m x hx

variable (C) in
theorem exists_holAt (c : ℕ) : ∃ (c' : ℕ) (M : ℝ), ∀ m (x : E.𝔸 Λ), x.Over c m →
    E.HolAt (c' + 1) (E.val (C := C) ι x) ∧ ∀ χ ∈ E.nearSet C (c' + 1), ‖E.val ι x χ‖ ≤ M * p ^ m := by
  obtain ⟨M, H⟩ := E.exists_small C hι
  obtain ⟨c', H⟩ := (E.eventually_near'.1 ((H (c + 1)).and (E.eventually_conv hι c))).exists
  refine ⟨c', M, fun m x ⟨b, hb⟩ => ?_⟩
  have key K χ (hχ : χ ∈ E.nearSet C (c' + 1)) :
      ‖E.val ι x χ - ∑ k ∈ .range K, (E.t χ ^ (c * k + m))⁻¹ • ev ι (b k) χ‖ ≤ M * p ^ m * ‖E.t χ‖ ^ K := by
    obtain ⟨⟨h0, h1⟩, h2⟩ := H χ hχ
    have M0 : 0 ≤ M := by simpa using h0 0 0
    have t0 := Bdry.Conv.pos h2
    have h3 := Bdry.Conv.hasSum h2 hb
    rw [← hasSum_nat_add_iff' K] at h3
    rw [val, ← h3.tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => ?_
    rw [norm_smul, norm_inv, norm_pow]
    refine (mul_le_mul_of_nonneg_left (h1 _ _ (hb.mem _)) (by positivity)).trans ?_
    calc _ = M * ‖E.t χ‖⁻¹ ^ m * ‖E.t χ‖ ^ K * ‖E.t χ‖ ^ k := by rw [inv_pow]; field_simp; ring
      _ ≤ M * p ^ m * ‖E.t χ‖ ^ K * 1 := by
        gcongr
        exacts [inv_le_of_inv_le₀ (inv_pos.1 (Pow.inv_p_pos p)) (E.le_norm_t hχ), pow_le_one₀ t0.le h2.norm_lt.le]
      _ = _ := mul_one _
  refine ⟨.of_pow _ fun K => ⟨_, .sum _ fun k _ => .smul ?_ ((hι.hol_ev _).holAt E _), key K⟩, by simpa using key 0⟩
  simpa only [inv_pow] using (HolAt.t_inv (E := E) (C := C) (c := c' + 1)).pow (c * k + m)

theorem overFun_val (hx : x.IsOver) : E.OverFun (E.val (C := C) ι x) := by
  obtain ⟨c, m, hx⟩ := hx
  obtain ⟨c', M, H⟩ := E.exists_holAt C hι c
  exact ⟨⟨_, (H m x hx).1⟩, _, (E.eventually_nearSet C _).mono (H m x hx).2⟩

variable [NormMulClass A] [NormOneClass A]

theorem norm_val_of_mem (hx : x.IsOver) (h : x ∈ E.𝕀 Λ) (k : ℕ) : ∀ᶠ χ in E.near C, ‖E.val ι x χ‖ ≤ ‖E.t χ‖ ^ k := by
  obtain ⟨c, m, hx⟩ := hx
  filter_upwards [E.eventually_conv hι (c + (k + m))] with χ (H : Bdry.Conv ..)
  have := H.norm_le (((Bdry.over_inv_pow k).mul hx).of_mem (Ideal.mul_mem_left _ _ h))
  rwa [H.val_inv_pow_mul (hx.mono (by simp) le_rfl), norm_smul, norm_inv, norm_pow, pow_zero, inv_one,
    inv_mul_le_one₀ (pow_pos H.pos _)] at this

theorem norm_val_of_orderZero (hx : x.IsOver) (h : x.OrderZero) : ∀ᶠ χ in E.near C, ‖E.val ι x χ‖ = 1 := by
  obtain ⟨u, hu⟩ := h
  filter_upwards [E.norm_val_of_mem hι (hx.sub (Bdry.isOver_algebraMap _)) hu 1, E.val_sub hι hx (Bdry.isOver_algebraMap u.1),
    E.val_algebraMap hι, E.eventually_conv hι 0] with χ a b c (H : Bdry.Conv ..)
  have h1 a : ‖hι.evHom χ a‖ ≤ 1 := by simpa using H.norm_e_le (k := 0) (a := a) (by simp)
  have h2 : ‖hι.evHom χ u‖ * ‖hι.evHom χ ↑u⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul, u.mul_inv, map_one, norm_one]
  have h3 : ‖ev ι u.1 χ‖ = 1 := (h1 u).antisymm (h2.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (h1 _)))
  rw [b, c, pow_one] at a
  have h4 := (a.trans_lt H.norm_lt).trans_eq h3.symm
  rw [← sub_add_cancel (E.val ι x χ) (ev ι u.1 χ), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h4.ne, max_eq_right h4.le, h3]

omit hι in
theorem unit_T_zpow (k : ℤ) : (↑((Bdry.isUnit_T (E.I Λ) (E.T Λ)).unit ^ k) : E.𝔸 Λ) =
    algebraMap _ _ (E.T Λ ^ k.toNat) * Bdry.inv _ _ ^ (-k).toNat := by
  conv_lhs => rw [← k.toNat_sub_toNat_neg, zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow]
  rw [map_pow]; rfl

theorem exists_norm_val (hD : E.D = ⊤) (hx : x.IsOver) (h : x ∉ E.𝕀 Λ) :
    ∃ k : ℤ, (k = 0 → x.OrderZero) ∧ ∀ᶠ χ in E.near C, ‖E.val ι x χ‖ = ‖E.t χ‖ ^ k := by
  obtain ⟨k, u, hu, rfl⟩ := E.exists_order hD h
  have h1 (k : ℤ) : Bdry.IsOver (↑((Bdry.isUnit_T (E.I Λ) (E.T Λ)).unit ^ k) : E.𝔸 Λ) := by
    rw [unit_T_zpow]; exact ((Bdry.over_inv_pow (c := 0) _).smul _).isOver
  have h2 : u.IsOver := by simpa only [zpow_neg, Units.inv_mul_cancel_left] using (h1 (-k)).mul hx
  refine ⟨k, fun e => by simpa [e] using hu, ?_⟩
  filter_upwards [E.val_mul hι (h1 k) h2, E.norm_val_of_orderZero hι h2 hu, E.eventually_conv hι 0] with χ a b (H : Bdry.Conv ..)
  rw [a, norm_mul, b, mul_one, unit_T_zpow, val, H.val_term, ← hι.evHom_apply, map_pow, hι.evHom_apply, H.e_T, norm_smul, norm_inv,
    norm_pow, norm_pow, norm_algebraMap', inv_mul_eq_div, ← zpow_natCast_sub_natCast₀ H.pos.ne', Int.toNat_sub_toNat_neg]

theorem orderZero_of_norm_val (hD : E.D = ⊤) (hx : x.IsOver) (h : ∃ᶠ χ in E.near C, ‖E.val ι x χ‖ = 1) : x.OrderZero := by
  obtain ⟨k, hk, H⟩ := E.exists_norm_val (C := C) hι hD hx fun k => by
    obtain ⟨χ, a, b⟩ := (h.and_eventually (E.norm_val_of_mem hι hx k 1)).exists
    linarith [E.norm_t_lt χ]
  obtain ⟨χ, a, b⟩ := (h.and_eventually H).exists
  exact hk ((zpow_eq_one_iff_right₀ (norm_nonneg _) (E.norm_t_lt χ).ne).1 (b.symm.trans a))

end ArtinSoluble.L.Edge
