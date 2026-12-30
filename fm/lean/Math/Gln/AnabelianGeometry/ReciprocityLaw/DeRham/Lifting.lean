import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Descent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open Filter Topology Matrix

variable {p : ℕ} [Fact p.Prime] {N : ℕ} {G : OpenSubgroup (LocalGroup p)} {τ : LocalRep p N}
  (P : DeRhamRing p) (tate : AxSenTate p)
include tate

namespace Lifting

theorem exists_coboundary (hτ : IsRep G τ) (hHT : IsHodgeTate τ) {w n : ℕ} (hn : w < n)
    {c : LocalGroup p → Fin N → ℂ_[p]} (cont : ContinuousOn c G) (hc : ∀ g ∈ G, ∀ h ∈ G,
      c (g * h) = cyclotomic h ^ w • c g + cyclotomic g ^ n • action τ g (c h)) :
    ∃ z, ∀ g ∈ G, c g = cyclotomic g ^ n • action τ g z - cyclotomic g ^ w • z := by
  obtain ⟨b, v, hb⟩ := hHT.exists_basis hτ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.le
  have repr (g) (hg : g ∈ G) := repr_action b fun i => (hb i).2 g hg
  have smul (a : ℚ_[p]) (x i) : b.repr (a • x) i = a • b.repr x i :=
    (b.coord i).map_smul_of_tower a x
  have (i : Fin N) := tate.cocycle G (k + v i : ℕ) (fun g => (cyclotomic g ^ w)⁻¹ • b.repr (c g) i)
    (by omega) (((continuous_cyclotomic.pow w).inv₀ (by simp)).continuousOn.smul
      ((b.coord i).continuous_on_pi.comp_continuousOn cont)) fun g hg h hh => by
    simp only [hc g hg h hh, map_add, Finsupp.add_apply, smul, repr g hg, act_smul, zpow_natCast,
      cyclotomic_mul, mul_pow, pow_add]
    have := cyclotomic_ne_zero g
    have := cyclotomic_ne_zero h
    match_scalars <;> field_simp
  choose z hz using this
  refine ⟨∑ i, z i • b i, fun g hg => b.ext_elem fun i => ?_⟩
  rw [(inv_smul_eq_iff₀ (by simp)).1 (hz i g hg), map_sub, Finsupp.sub_apply, smul, smul, repr g hg,
    b.repr_sum_self, zpow_natCast]
  module

theorem exists_lift_succ (hτ : IsRep G τ) (hHT : IsHodgeTate τ) {w n : ℕ} (hn : w < n)
    (x : Fin N → P.B) (hx : ∀ g ∈ G, ∀ i, P.t ^ n ∣ P.action τ g x i - cyclotomic g ^ w • x i) :
    ∃ y : Fin N → P.B, (∀ i, P.t ^ n ∣ y i - x i) ∧
      ∀ g ∈ G, ∀ i, P.t ^ (n + 1) ∣ P.action τ g y i - cyclotomic g ^ w • y i := by
  obtain ⟨c, hc, cont, mul⟩ := P.exists_cocycle hτ hx
  obtain ⟨z, hz⟩ := exists_coboundary tate hτ hHT hn cont mul
  obtain ⟨y, rfl⟩ := P.exists_θ_comp z
  refine ⟨x - P.t ^ n • y, by simp, fun g hg i => ?_⟩
  have dvd := (P.θ_comp_eq_iff (c g) (cyclotomic g ^ n • P.action τ g y - cyclotomic g ^ w • y)).1
    (by simpa using hz g hg) i
  have : P.action τ g (x - P.t ^ n • y) - cyclotomic g ^ w • (x - P.t ^ n • y) =
      P.t ^ n • (c g - (cyclotomic g ^ n • P.action τ g y - cyclotomic g ^ w • y)) := by
    simp only [P.action_sub, P.action_t_pow_smul, smul_sub, ← hc g hg, smul_comm (P.t ^ n)]
    abel
  rw [pow_succ]
  exact (mul_dvd_mul_left _ dvd).trans (congrFun this i).symm.dvd

theorem exists_lift (hτ : IsRep G τ) (hHT : IsHodgeTate τ) {w : ℕ} {x : Fin N → P.B}
    (hx : ∀ g ∈ G, ∀ i, P.t ^ (w + 1) ∣ P.action τ g x i - cyclotomic g ^ w • x i) :
    ∃ y : Fin N → P.B, (∀ i, P.t ^ (w + 1) ∣ y i - x i) ∧
      ∀ g ∈ G, P.action τ g y = cyclotomic g ^ w • y := by
  choose! next close eigen using fun k =>
    exists_lift_succ P tate hτ hHT (show w < w + 1 + k by omega)
  let f (k : ℕ) : Fin N → P.B := k.rec x next
  have hf (k) : ∀ g ∈ G, ∀ i, P.t ^ (w + 1 + k) ∣ P.action τ g (f k) i - cyclotomic g ^ w • f k i := by
    induction k with
    | zero => exact hx
    | succ k ih => exact eigen k _ ih
  have step (k i) : P.t ^ (w + 1 + k) ∣ f (k + 1) i - f k i := close k _ (hf k) i
  choose y hy using fun i => P.exists_limit (f := (f · i)) fun k =>
    (pow_dvd_pow _ le_add_self).trans (step k i)
  refine ⟨y, fun i => ?_, fun g hg => funext fun i =>
    sub_eq_zero.1 (P.eq_zero_of_forall_dvd fun k => ?_)⟩
  · have := (hy i (w + 1)).add <| Finset.dvd_sum (s := .range (w + 1)) fun k _ =>
      (pow_dvd_pow _ le_self_add).trans (step k i)
    rwa [Finset.sum_range_sub (f · i), sub_add_sub_cancel] at this
  choose d hd using (hy · k)
  rw [show y = f k + P.t ^ k • d from funext fun i => eq_add_of_sub_eq' (hd i), P.action_add,
    P.action_t_pow_smul, smul_add, smul_comm _ (P.t ^ k), Pi.add_apply, Pi.add_apply,
    add_sub_add_comm]
  exact ((pow_dvd_pow _ le_add_self).trans (hf k g hg i)).add
    (dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _))

theorem exists_lift_invariant (hτ : IsRep G τ) (hHT : IsHodgeTate τ) {z : Fin N → ℂ_[p]}
    (hz : ∀ g ∈ G, action τ g z = z) :
    ∃ x : Fin N → P.B, P.θ ∘ x = z ∧ ∀ g ∈ G, P.action τ g x = x := by
  obtain ⟨x, rfl⟩ := P.exists_θ_comp z
  simpa [P.θ_comp_eq_iff] using exists_lift P tate hτ hHT (w := 0) (x := x) fun g hg => by
    simpa using (P.θ_comp_eq_iff (P.action τ g x) x).1 (by simpa using hz g hg)

theorem exists_lift_scalar {z : ℂ_[p]} (hz : ∀ g ∈ G, act g z = z) :
    ∃ b, P.θ b = z ∧ ∀ g ∈ G, P.gal g b = b := by
  have hHT : IsHodgeTate (1 : LocalRep p 1) := Submodule.eq_top_iff'.2 fun x => by
    rw [show x = x 0 • 1 by simp [funext_iff]]
    exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span
      (Eventually.of_forall fun g => by simp [funext_iff, action])))
  obtain ⟨x, hx, h⟩ := exists_lift_invariant P tate (G := G) (τ := 1)
    ⟨rfl, by simp, continuousOn_const⟩ hHT (z := fun _ => z) (by simpa [funext_iff, action] using hz)
  exact ⟨x 0, congrFun hx 0, by simpa [funext_iff, DeRhamRing.action] using h⟩

theorem exists_lift_of_isDeRham (hτ : IsRep G τ) (h : P.IsDeRham τ) {w : ℕ} {z : Fin N → ℂ_[p]}
    (hz : ∀ g ∈ G, action τ g z = cyclotomic g ^ w • z) :
    ∃ x : Fin N → P.B, P.θ ∘ x = z ∧ ∀ g ∈ G, P.action τ g x = cyclotomic g ^ w • x := by
  obtain ⟨e, he⟩ := Descent.exists_basis_mem (P.span_θ_image h)
  choose x hx hxe using he
  choose v _ hx using hx
  obtain ⟨U, hU⟩ := eventually_nhds_one_iff.1 ((eventually_all.2 hx).and G.mem_nhds_one)
  have coord (i g) (hg : g ∈ U) :
      cyclotomic g ^ v i • act g (e.repr z i) = cyclotomic g ^ w • e.repr z i := by
    rw [← repr_action (τ := τ) e (c := (cyclotomic g ^ v ·)) fun i => by
      simpa [hxe] using congrArg (P.θ ∘ ·) ((hU g hg).1 i), hz g (hU g hg).2]
    exact (e.coord i).map_smul_of_tower _ z
  have (i : Fin N) : ∃ b, P.θ b = e.repr z i ∧
      ∀ g ∈ U, cyclotomic g ^ v i • P.gal g b = cyclotomic g ^ w • b := by
    by_cases hi : v i = w
    · obtain ⟨b, hb, h⟩ := exists_lift_scalar P tate (G := U) (z := e.repr z i) fun g hg =>
        (smul_right_inj (pow_ne_zero w (cyclotomic_ne_zero g))).1 (hi ▸ coord i g hg)
      exact ⟨b, hb, fun g hg => by rw [hi, h g hg]⟩
    refine ⟨0, (map_zero _).trans (tate.twisted U (v i - w) _ (by omega) fun g hg => ?_).symm, by simp⟩
    rw [zpow_sub₀ (by simp), zpow_natCast, zpow_natCast, div_eq_inv_mul, mul_smul, coord i g hg,
      inv_smul_smul₀ (by simp)]
  choose b hb gal using this
  have hθ : P.θ ∘ ∑ i, b i • x i = z := by simp [hb, hxe]
  rw [← hθ] at hz ⊢
  refine P.exists_average hτ (eventually_nhds_one_iff.2 ⟨U, fun g hg => ?_⟩) hz
  rw [P.action_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [P.action_smul, (hU g hg).1, smul_comm, ← smul_assoc, gal i g hg, smul_assoc]

omit tate in
theorem exists_basis (hτ : IsRep G τ) (hHT : IsHodgeTate τ)
    (h : ∀ w : ℕ, w ≤ 1 → ∀ z, (∀ g ∈ G, action τ g z = cyclotomic g ^ w • z) →
      ∃ x : Fin N → P.B, P.θ ∘ x = z ∧ ∀ g ∈ G, P.action τ g x = cyclotomic g ^ w • x) :
    ∃ (b : Module.Basis (Fin N) P.B (Fin N → P.B)) (w : Fin N → ℕ),
      ∀ i, w i ≤ 1 ∧ ∀ g ∈ G, P.action τ g (b i) = cyclotomic g ^ w i • b i := by
  obtain ⟨e, w, he⟩ := hHT.exists_basis hτ
  choose x hxe hx using fun i => h _ (he i).1 _ (he i).2
  obtain ⟨b, rfl⟩ := P.exists_basis_of_θ e hxe
  exact ⟨b, w, fun i => ⟨(he i).1, hx i⟩⟩

end Lifting

theorem lifting : Lifting P where
  lift _ _ _ _ _ hτ hHT := Lifting.exists_lift P tate hτ hHT
  basis _ _ _ hτ h := Lifting.exists_basis P hτ h.isHodgeTate fun _ _ _ =>
    Lifting.exists_lift_of_isDeRham P tate hτ h
  criterion N G τ hτ := by
    refine ⟨fun h => ⟨h.isHodgeTate, fun z hz => ?_⟩, fun ⟨hHT, h⟩ => ?_⟩
    · obtain ⟨x, hxz, hx⟩ := Lifting.exists_lift_of_isDeRham P tate hτ h (w := 1) (z := z) (by simpa)
      exact ⟨x, hxz, fun g hg i => by simp [hx g hg]⟩
    obtain ⟨b, w, hb⟩ := Lifting.exists_basis P hτ hHT fun w hw z hz => by
      interval_cases w
      · simpa using Lifting.exists_lift_invariant P tate hτ hHT (z := z) (by simpa using hz)
      obtain ⟨x, rfl, hx⟩ := h z (by simpa using hz)
      obtain ⟨y, hyx, hy⟩ := Lifting.exists_lift P tate hτ hHT (w := 1) (x := x) (by simpa using hx)
      exact ⟨y, (P.θ_comp_eq_iff _ _).2 fun i => (dvd_pow_self _ two_ne_zero).trans (hyx i), hy⟩
    exact eq_top_mono (Submodule.span_mono (Set.range_subset_iff.2 fun i =>
      ⟨w i, (hb i).1, eventually_nhds_one_iff.2 ⟨G, (hb i).2⟩⟩)) b.span_eq

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
