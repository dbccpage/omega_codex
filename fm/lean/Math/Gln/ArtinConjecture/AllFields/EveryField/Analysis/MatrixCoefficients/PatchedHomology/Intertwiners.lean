import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.BernsteinRelations
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble.L
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : PField p} [FiniteDimensional ℚ_[p] K] {A H : Type} [CommRing A] [AddCommGroup H] [Module A H]
  (Δ : Submonoid (GL (Fin N) K)) (ϖ : Kˣ) (q : ℕ) (r : IwahoriModuleEnd K N → H →ₗ[A] H) (z : Fin N → A)

structure IsHeckeRingAction : Prop where
  add : ∀ a ∈ IwahoriModuleEnd.ring Δ, ∀ b ∈ IwahoriModuleEnd.ring Δ, r (a + b) = r a + r b
  mul : ∀ a ∈ IwahoriModuleEnd.ring Δ, ∀ b ∈ IwahoriModuleEnd.ring Δ, ∀ h, r (a * b) h = r a (r b h)

def Roots (v : H) : Prop := ∀ j ≤ N, (q ^ (N - j).choose 2 : A) • r (.U N ϖ j) v = (∏ i with j ≤ i.1, z i) • v

inductive Rooted : GL (Fin N) K → ℕ → A → Prop
  | U (j) : j ≤ N → Rooted (dg N j ϖ) (q ^ (N - j).choose 2) (∏ i with j ≤ i.1, z i)
  | cen (t : Kˣ) (e : ℕ) : ‖t.val‖ = ‖ϖ.val‖ ^ (e + 1) → Rooted (dg N 0 t) ((q ^ N.choose 2) ^ (e + 1)) ((∏ i, z i) ^ (e + 1))

variable {Δ ϖ q r z} {v : H}

theorem Roots.smul (h : Roots ϖ q r z v) (c : A) : Roots ϖ q r z (c • v) := fun j l => by rw [map_smul, smul_comm, h j l, smul_comm]

theorem prod_succ (z : Fin N → A) (j : Fin N) : ∏ i with j.1 ≤ i.1, z i = z j * ∏ i with j.1 + 1 ≤ i.1, z i := by
  rw [← Finset.prod_insert (by simp)]; congr 1; ext; simp only [Finset.mem_filter_univ, Finset.mem_insert]; omega

theorem T_centre {t t' : Kˣ} (h : ‖t.val‖ = ‖t'.val‖) : IwahoriModuleEnd.T (dg N 0 t) = IwahoriModuleEnd.U N t' 0 := by
  have e : dg N 0 t * (dg N 0 t')⁻¹ = dg N 0 (t * t'⁻¹) := by simp only [dg, ← map_inv, ← map_mul]; rfl
  have one : ‖(t * t'⁻¹).val‖ = 1 := by rw [Units.val_mul, norm_mul, h, ← norm_mul, Units.mul_inv, norm_one]
  have : (↑(dg N 0 t)⁻¹ : GL (Fin N) K ⧸ iwahoriSubgroup₈ K N) = ↑(dg N 0 t')⁻¹ := by
    rw [QuotientGroup.eq, inv_inv, e]
    generalize t * t'⁻¹ = u at one
    exact mem_iwahori_iff₆.2 ⟨⟨mem_integral_iff_norm_le_one.1 (mon_le (stepDiagonal_mem_monoid one.le)), show ‖(Matrix.diagonal fun _ : Fin N => u.val).det‖ = 1 by rw [Matrix.det_diagonal, norm_prod, one, Finset.prod_const_one]⟩, fun i j l => by rw [show dg N 0 u i j = 0 from Matrix.diagonal_apply_ne _ l.ne', norm_zero]; exact one_pos⟩
  simp only [IwahoriModuleEnd.U, IwahoriModuleEnd.T, this]

variable (hk : IsHeckeRingAction Δ r) (un : IsUnif ϖ q) (le : mon K N ≤ Δ)
include hk un le

theorem Roots.rooted (h : Roots ϖ q r z v) {g n b} (k : Rooted ϖ q z g n b) : IwahoriModuleEnd.T g ∈ IwahoriModuleEnd.ring (mon K N) ∧ (n : A) • r (.T g) v = b • v := by
  have l := ((un.lt _).2 le_rfl).le
  obtain ⟨j, k⟩ | ⟨t, e, k⟩ := k
  · exact ⟨IwahoriModuleEnd.U_mem l, by rw [Nat.cast_pow]; exact h j k⟩
  have m : IwahoriModuleEnd.U N ϖ 0 ∈ IwahoriModuleEnd.ring Δ := Subring.closure_mono (Set.image_mono le) (IwahoriModuleEnd.U_mem l)
  rw [T_centre (t' := ϖ ^ (e + 1)) (k.trans (norm_pow ..).symm), ← IwahoriModuleEnd.U_pow l, Nat.cast_pow, Nat.cast_pow]
  replace h : (q ^ N.choose 2 : A) • r (.U N ϖ 0) v = (∏ i, z i) • v := by simpa using h 0 N.zero_le
  refine ⟨pow_mem (IwahoriModuleEnd.U_mem l) _, ?_⟩
  clear k
  induction e with
  | zero => simpa
  | succ e ih => rw [pow_succ (IwahoriModuleEnd.U N ϖ 0), hk.mul _ (pow_mem m _) _ m, pow_succ, mul_smul, ← map_smul, h, map_smul, smul_comm, ih, smul_smul, ← pow_succ']

theorem Roots.swap (h : Roots ϖ q r z v) {i j : Fin N} (e : i.1 + 1 = j) (ok : i ≠ 0 ∨ Δ = intg K N) :
    ∃ τ v', Roots ϖ q r (z ∘ Equiv.swap i j) v' ∧ r τ v' = ((q * z i - z j) * (q * z j - z i) * ∏ i, z i) • v := by
  obtain ⟨τ, m, m', tX, tU, sq⟩ := un.exists_swap e
  have sub : IwahoriModuleEnd.ring (mon K N) ≤ IwahoriModuleEnd.ring Δ := Subring.closure_mono (Set.image_mono le)
  have mτ : τ ∈ IwahoriModuleEnd.ring Δ := ok.elim (sub <| m' ·) (· ▸ m)
  have mi : IwahoriModuleEnd.X ϖ q i ∈ IwahoriModuleEnd.ring Δ := ok.elim (sub <| un.X_mem ·) (· ▸ un.X_mem_ring_intg i)
  have mj : IwahoriModuleEnd.X ϖ q j ∈ IwahoriModuleEnd.ring Δ := sub (un.X_mem fun h => by simp [h] at e)
  have mU (k) : IwahoriModuleEnd.U N ϖ k ∈ IwahoriModuleEnd.ring Δ := sub (IwahoriModuleEnd.U_mem ((un.lt _).2 le_rfl).le)
  have ns {a} (m : a ∈ IwahoriModuleEnd.ring Δ) (n : ℕ) : r (n • a) = (n : A) • r a := by
    induction n with
    | zero => simpa using hk.add 0 (zero_mem _) 0 (zero_mem _)
    | succ n ih => rw [succ_nsmul, hk.add _ (nsmul_mem m n) _ m, ih, Nat.cast_succ, add_smul, one_smul]
  have sb {a b} (m : a ∈ IwahoriModuleEnd.ring Δ) (m' : b ∈ IwahoriModuleEnd.ring Δ) : r (q • a - b) = (q : A) • r a - r b := by
    rw [← ns m, eq_sub_iff_add_eq, ← hk.add _ (sub_mem (nsmul_mem m q) m') _ m', sub_add_cancel]
  have rel {k : Fin N} (m : IwahoriModuleEnd.X ϖ q k ∈ IwahoriModuleEnd.ring Δ) (v) :
      (q ^ (N - k).choose 2 : A) • r (.U N ϖ k) v = r (.X ϖ q k) ((q ^ (N - (k + 1)).choose 2 : A) • r (.U N ϖ (k + 1)) v) := by
    rw [map_smul, ← hk.mul _ m _ (mU _), un.X_mul_U, ns (mU _), show N - k = N - (k + 1) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right, pow_add, mul_comm,
      mul_smul, Nat.cast_pow]; rfl
  have eX {k : Fin N} (m : IwahoriModuleEnd.X ϖ q k ∈ IwahoriModuleEnd.ring Δ) : r (.X ϖ q k) ((∏ i, z i) • v) = z k • (∏ i, z i) • v := by
    rw [← Finset.prod_filter_not_mul_prod_filter _ fun i : Fin N => k.1 + 1 ≤ i.1, mul_smul, map_smul]
    conv_lhs => rw [← h _ k.2, ← rel m, h _ k.2.le, prod_succ]
    module
  replace h := h.smul (∏ i, z i)
  rw [mul_smul]
  generalize (∏ i, z i) • v = v at h eX
  have off (k) (l : k ≤ N) (n : k ≠ j.1) : (q ^ (N - k).choose 2 : A) • r (.U N ϖ k) (r τ v) = (∏ a with k ≤ a.1, (z ∘ Equiv.swap i j) a) • r τ v := by
    rw [← hk.mul _ (mU _) _ mτ, ← (tU k n).eq, hk.mul _ mτ _ (mU _), ← map_smul, h k l, map_smul]
    refine congrArg (· • _) (Finset.prod_equiv (.swap i j) (fun a => ?_) (by simp))
    simp only [Finset.mem_filter_univ, Equiv.swap_apply_def]; split_ifs <;> omega
  refine ⟨τ, r τ v, fun k l => (eq_or_ne k j).elim (fun n => ?_) (off k l), ?_⟩
  · have := tX i
    rw [Equiv.swap_apply_left] at this
    rw [n, rel mj, off _ j.2 (by simp), prod_succ _ j, map_smul, ← hk.mul _ mj _ mτ, ← this, hk.mul _ mτ _ mi, eX mi, map_smul, smul_comm, mul_smul,
      Function.comp_apply, Equiv.swap_apply_right]
  · rw [← hk.mul _ mτ _ mτ, sq, hk.mul _ (sub_mem (nsmul_mem mi q) mj) _ (sub_mem (nsmul_mem mj q) mi), sb mi mj, sb mj mi]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, eX mi, eX mj]; module

theorem Roots.move (h : Roots ϖ q r z v) (reg : ∀ i, IsRegular (z i)) (gap : ∀ i j, IsRegular (q * z i - z j)) (G : H → A → Prop) {c} (rc : IsRegular c) (g : G v c)
    (sm : ∀ (b : A) {v c}, G v c → G (b • v) (b * c)) (up : ∀ τ {v c}, G (r τ v) c → G v c) :
    ∃ c, IsRegular c ∧ ∀ i j : Fin N, i = j ∨ i ≠ 0 ∧ j ≠ 0 ∨ Δ = intg K N → ∃ (π : Equiv.Perm (Fin N)) (v : _), π j = i ∧ Roots ϖ q r (z ∘ π) v ∧ G v c := by
  let P (i j : Fin N) := ∃ c : A, IsRegular c ∧ ∃ (π : Equiv.Perm (Fin N)) (v : _), π j = i ∧ Roots ϖ q r (z ∘ π) v ∧ G v c
  have step {a k i j : Fin N} (e : i.1 + 1 = j) (ok : i ≠ 0 ∨ Δ = intg K N) : P a k → P a (Equiv.swap i j k) := fun ⟨c, rc, π, v, b, h, g⟩ =>
    let ⟨τ, v', h, e⟩ := h.swap hk un le e ok
    ⟨_, (((gap (π i) (π j)).mul (gap (π j) (π i))).mul (.prod (s := .univ) fun i _ => reg (π i))).mul rc, π * Equiv.swap i j, v', by simpa, h, up τ (e ▸ sm _ g)⟩
  have far (a) {i : Fin N} (ok : i ≠ 0 ∨ Δ = intg K N) (j : ℕ) (l : i.1 ≤ j) : ∀ b, P a i ↔ P a ⟨j, b⟩ := by
    induction j, l using Nat.le_induction with
    | base => exact fun _ => .rfl
    | succ j l ih =>
      intro b
      have s := fun k => @step a k ⟨j, by omega⟩ ⟨j + 1, b⟩ rfl (ok.imp_left (by simp only [ne_eq, Fin.ext_iff, Fin.val_zero]; omega))
      exact (ih (by omega)).trans ⟨fun h => by simpa using s _ h, fun h => by simpa using s _ h⟩
  have all (a : {a : Fin N × Fin N // a.1 = a.2 ∨ a.1 ≠ 0 ∧ a.2 ≠ 0 ∨ Δ = intg K N}) : P a.1.1 a.1.2 :=
    have s : P a.1.1 a.1.1 := ⟨c, rc, 1, v, rfl, h, g⟩
    a.2.elim (fun e => by rwa [← e]) fun k =>
      (le_total a.1.1.1 a.1.2).elim (fun l => (far _ (k.imp_left (·.1)) _ l _).1 s) fun l => (far _ (k.imp_left (·.2)) _ l _).2 s
  choose c rc π v k using all
  refine ⟨∏ a, c a, .prod fun a _ => rc a, fun i j ok => ?_⟩
  rw [← Finset.prod_erase_mul _ c (Finset.mem_univ ⟨(i, j), ok⟩)]
  exact ⟨_, _, (k ⟨(i, j), ok⟩).1, (k _).2.1.smul _, sm _ (k _).2.2⟩

end ArtinAllFields.EF.An.Find
