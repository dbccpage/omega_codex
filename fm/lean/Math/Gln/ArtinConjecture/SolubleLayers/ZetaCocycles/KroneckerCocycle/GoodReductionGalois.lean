import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReductionAction
noncomputable section
open Matrix Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Good
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {f f' f₀ : (J → ℂ) → ℂ} {a x y z : J → ℂ}

variable (L) in
structure HasCM : Prop where
  one : 1 ∈ tors L
  mul : ∀ x ∈ tors L, ∀ y ∈ tors L, x * y ∈ tors L

variable {act : RingAut ℂ → (J → ℂ) → J → ℂ} {p : ℕ} [Fact p.Prime] (j : ℂ ≃+* PadicAlgCl p)

theorem abelian (M : HasCM L) (c : TorsionAffineCoordinates L) : ∃ S ∈ Fix, ∀ σ ∈ S, ∀ φ ∈ S, ∀ x ∈ tor L, ∀ i, φ (σ (c.g i x)) = σ (φ (c.g i x)) := by
  classical
  obtain ⟨act, A⟩ := exists_act c
  have fg := c.pol.lat.fg
  obtain ⟨D, D0, hD⟩ := exists_nsmul_le (L' := L) (fg.mul fg)
    ((Submodule.mul_le (P := (tor L).toIntSubmodule)).2 fun a ha b hb => M.mul a (mem_tors ha) b (mem_tors hb))
  have t {a x} (ha : a ∈ L) (hx : x ∈ tor L) : D • (a * x) ∈ tor L := (tor L).nsmul_mem (M.mul a (mem_tors ha) x hx) D
  have k (a) (ha : a ∈ L) : ∀ᶠ s in Fix, ∀ x ∈ tor L, D • (a * act s x) - act s (D • (a * x)) ∈ L := by
    have e (x) : diagonal (D • a) *ᵥ x = D • (a * x) := by ext; rw [mulVec_diagonal]; simp [mul_assoc]
    simpa only [e] using A.mulVec c (diagonal (D • a)) fun b hb => e b ▸ hD _ (Submodule.mul_mem_mul ha hb)
  let S := {s | c.Acts s (act s) ∧ ∀ x ∈ tor L, ∀ a ∈ L, L.mkQ (act s (D • (a * x))) = L.mkQ (D • (a * act s x))}
  refine ⟨S, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := (Submodule.fg_top L).2 fg
    filter_upwards [c.acts A, u.eventually_all.2 fun a _ => k a a.2] with s B h
    refine ⟨B, fun x hx a ha => ?_⟩
    let F : L →+ (J → ℂ) ⧸ L := .mk' (fun a => L.mkQ (act s (D • (a.1 * x))) - L.mkQ (D • (a.1 * act s x))) fun a b => by
      simp only [Submodule.coe_add, add_mul, smul_add, B.add _ (t a.2 hx) _ (t b.2 hx), map_add]; abel
    have : F.toIntLinearMap = 0 := LinearMap.ext_on hu fun a ha => sub_eq_zero.2 (mk_eq.2 (h a ha x hx)).symm
    exact sub_eq_zero.1 (LinearMap.congr_fun this ⟨a, ha⟩)
  have q {σ φ} (hσ : σ ∈ S) (hφ : φ ∈ S) {m : ℕ} (hm : m ≠ 0) {x y} (hx : m • x ∈ L) (hy : m • y ∈ L) :
      L.mkQ (act φ (act σ (D • m • (x * y)))) = L.mkQ (D • m • (act σ y * act φ x)) := by
    rw [← smul_mul_assoc m, hφ.1.congr (hσ.1.mem (t hx ⟨m, hm, hy⟩)) (hσ.2 y ⟨m, hm, hy⟩ _ hx), ← smul_mul_assoc m,
      ← hφ.2 x ⟨m, hm, hx⟩ _ (hσ.1.order hm hy), smul_mul_assoc, smul_mul_assoc, mul_comm]
  intro σ hσ φ hφ z hz i
  rw [hσ.1.val i z hz, hφ.1.val i z hz, hσ.1.val i _ (hφ.1.mem hz), hφ.1.val i _ (hσ.1.mem hz)]
  refine (c.g_eq (hφ.1.mem (hσ.1.mem hz))).2 ?_ i
  obtain ⟨E, E0, hE⟩ := M.one
  obtain ⟨x, ⟨m, hm, hx⟩, rfl⟩ := tor_div hz (mul_ne_zero D0 E0)
  obtain ⟨y, -, e⟩ := tor_div (le_tor hE) hm
  rw [← e] at hE
  rw [show (D * E) • x = D • m • (x * y) by rw [← mul_smul_comm m, e, mul_smul_comm, mul_one, mul_smul],
    q hσ hφ hm hx hE, mul_comm x, q hφ hσ hm hE hx, mul_comm]

theorem inert_points (o : p ≠ 2) (M : HasCM L) (c : TorsionAffineCoordinates L) (A : IsAct L act) :
    ∀ᶠ σ in Fix, Inert j σ → ∀ x ∈ two L, act σ x - x ∈ L := by
  obtain ⟨S, hS, ab⟩ := abelian M c
  obtain ⟨φ, n, hφ, T⟩ := tame j o (P := (· ∈ S)) hS
  filter_upwards [hS, c.acts A, c.eventually_fixes_torsion four_ne_zero] with σ hσ B h4 I x hx
  have co (i) (k : ℕ) : ∀ x ∈ tor L, φ ((σ ^ k) (c.g i x)) = (σ ^ k) (φ (c.g i x)) := by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih => intro x hx; rw [pow_succ, aut_mul, aut_mul, ← ab σ hσ φ hφ x hx, B.val i x hx, ih _ (B.mem hx)]
  rw [← mk_eq, ← B.fx (two_le hx)]
  obtain ⟨e, he⟩ := hx
  induction e generalizing x with
  | zero => exact h4 x (nsmul_mem (by simpa using he) _)
  | succ e ih =>
    have h := ih (2 • x) (by rwa [smul_smul])
    have hx := two_le ⟨_, he⟩
    obtain ⟨y, hy, rfl⟩ := tor_div hx (pow_ne_zero n two_ne_zero)
    have e : 2 ^ (n + 1) • y = 2 • 2 ^ n • y := by rw [pow_succ', mul_smul]
    have := B.minkowski_fixes_pow_two_pow_iff h4 hy (n + 1); rw [e] at this
    exact (B.minkowski_fixes_pow_two_pow_iff h4 hy n h).1 fun i => T σ I _ (co i · y hy) ((this (B.fixes_two_nsmul (nsmul_mem hx 2) h)).2 h i)

theorem quadratic {c : (J → ℂ) → ℂ} (c0 : c 0 = 1) (ne : ∀ x ∈ two L, c x ≠ 0) (per : ∀ x ∈ two L, ∀ a ∈ L, c (x + a) = c x)
    (par : ∀ x ∈ two L, ∀ y ∈ two L, c (x + y) * c (x - y) = c x ^ 2 * c y ^ 2) (hx : x ∈ two L) : c x = 1 := by
  obtain ⟨e, he⟩ := id hx
  obtain ⟨y, hy, rfl⟩ := two_div hx (e + 1)
  have k (n : ℕ) : c (n • y) = c y ^ n ^ 2 := by
    induction n using Nat.twoStepInduction with
    | zero => simpa
    | one => simp
    | more n a b =>
      have := par _ (nsmul_mem hy (n + 1)) y hy
      rw [b, ← succ_nsmul, succ_nsmul y n, add_sub_cancel_right, a] at this
      exact mul_right_cancel₀ (pow_ne_zero _ (ne y hy)) (this.trans (by ring))
  rw [smul_smul] at he
  have a := per 0 (zero_mem _) _ he
  have b := per y hy _ he
  rw [zero_add, k, c0] at a
  rw [← succ_nsmul', k, add_sq, pow_add, pow_add, a, one_mul, one_pow, pow_one, mul_eq_right₀ (ne y hy)] at b
  rw [k, ← b]; congr 1; ring

theorem inert_values (o : p ≠ 2) (M : HasCM L) (h : IsPol L H) (hf : f ∈ N L H) : ∀ᶠ s in atTop, ∀ x ∈ two L, f x ∈ unr j s := by
  obtain ⟨c⟩ := nonempty_co h
  obtain ⟨act, A⟩ := exists_act c
  obtain ⟨d, hd, n⟩ := N_generic h
  have k {H f d} (h : IsPol L H) (hf : f ∈ N L H) (hd : d ∈ N L H) (n : ∀ z ∈ tor L, d z ≠ 0) :
      ∀ᶠ σ in Fix, Inert j σ → ∀ x ∈ two L, σ (f x) = σ (d x) / d x * f x := by
    filter_upwards [inert_points j o M c A, A h hf hd n] with σ a b I x hx
    rw [div_mul_comm, ← N_ratio h hf hd (a I x hx), ← b x (two_le hx), ← map_mul, div_mul_cancel₀ _ (n x (two_le hx))]
  have h2 := h.nsmul two_ne_zero
  obtain ⟨r, t, b, -, m, e⟩ := N_basis h2
  have k2 {F} (hF : F ∈ N L (2 • H)) := k h2 hF (N_pow hd 2) fun z hz => pow_ne_zero 2 (n z hz)
  refine mem_unr j (S := (two L : Set (J → ℂ))) ?_
  filter_upwards [k h hf hd n, fix (d 0), eventually_all.2 fun i => k2 (m i),
    eventually_all.2 fun i => k2 (N_right hd hd (t i))] with σ w z u v I x hx
  rw [w I x hx, quadratic (c := fun x => σ (d x) / d x) (by simp [z, n]) (fun x hx => by simp [n x (two_le hx)]) ?_ ?_ hx, one_mul]
  · rintro x ⟨e, he⟩ a ha
    have : phase H x a ^ 2 ^ e = 1 := by
      rw [← h.phase_eq_one he ha, phase, phase, ← Complex.exp_nat_mul, herm_nsmul_left]
      generalize 2 ^ e = n; congr 1; simp; ring
    rw [N_period h hd ha x, map_mul, I.root (not_dvd_two o e) this, phase, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  · intro x hx y hy
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero (n _ (two_le (add_mem hx hy))) (n _ (two_le (sub_mem hx hy)))), ← map_mul,
      e _ (N_left hd hd y) x, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, u i I x hx, v i I y hy]; simp only [Pi.pow_apply, map_pow]; ring

variable (L) in
def Over (K : Subfield ℂ) (H : Matrix J J ℂ) : Prop :=
  theta L H ≤ Submodule.span ℂ {θ | θ ∈ theta L H ∧ ∀ x ∈ two L, normalisedValue H θ x ∈ K}

theorem over_one (o : p ≠ 2) (M : HasCM L) (h : IsPol L H) : ∀ᶠ s in atTop, Over L (unr j s) H := by
  obtain ⟨u, hu⟩ := Module.Finite.iff_fg.1 h.finite
  have m := Submodule.span_le.1 hu.le
  filter_upwards [u.eventually_all.2 fun θ hθ => inert_values j o M h ⟨θ, m hθ, rfl⟩] with s hs
  exact hu.ge.trans (Submodule.span_mono fun θ hθ => ⟨m hθ, hs θ hθ⟩)

theorem over_all (o : p ≠ 2) (M : HasCM L) (h : IsPol L H) : ∀ᶠ s in atTop, ∀ e : ℕ, Over L (unr j s) (2 ^ e • H) := by
  filter_upwards [(finite_Iio 3).eventually_all.2 fun e _ => over_one j o M (h.nsmul (pow_ne_zero e two_ne_zero))] with s hs e
  induction e using Nat.strong_induction_on with | _ e ih
  rcases lt_or_ge e 3 with l | l
  · exact hs e l
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le l
  have ih := ih (2 + e) (by omega)
  rw [pow_add, mul_smul] at ih ⊢
  refine (h.nsmul (pow_ne_zero e two_ne_zero)).mul_eq.ge.trans ((mul_le_mul' ih ih).trans ?_)
  rw [Submodule.span_mul_span, show 2 ^ 3 = 2 ^ 2 + 2 ^ 2 from rfl, add_smul]
  exact Submodule.span_mono (mul_subset_iff.2 fun a ha b hb =>
    ⟨mul_mem_theta ha.1 hb.1, fun x hx => by rw [normalisedValue_mul]; exact mul_mem (ha.2 x hx) (hb.2 x hx)⟩)

end ArtinSoluble.Z.K.Good
