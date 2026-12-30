import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Staircase
noncomputable section
open Function
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.F
variable {p : ℕ} [Fact p.Prime] {V V' : Type} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup V'] [Module (ZMod p) V']
  (d σ : Module.End (ZMod p) V) (M : ℕ → Submodule (ZMod p) V) {j n m n₀ : ℕ} {x y : V}

def rho (j : ℕ) : Module.End (ZMod p) V := alt p j (σ ^ ·)

structure IsOrderPComplex : Prop where
  pow : σ ^ p = 1
  act : ∀ {n x}, x ∈ M n → σ x ∈ M n
  mem : ∀ {n x}, x ∈ M (n + 1) → d x ∈ M n
  dd : ∀ {n x}, x ∈ M n → d (d x) = 0
  d_act : ∀ {n x}, x ∈ M n → d (σ x) = σ (d x)

def IsExactAtDegree (n : ℕ) : Prop := ∀ x ∈ M n, d x = 0 → ∃ y ∈ M (n + 1), d y = x

def Kb (j n : ℕ) (x : V) : Prop := ∃ z ∈ M (n + 1), rho σ j z = 0 ∧ d z = x

def IsTateBoundary (j n : ℕ) (x : V) : Prop := ∃ z ∈ M (n + 1), rho σ j z = 0 ∧ ∃ w ∈ M n, d z + rho σ (j + 1) w = x

def TEx (n : ℕ) : Prop := ∀ j, ∀ x ∈ M n, rho σ j x = 0 → ∀ k w, d x = rho σ k w → IsTateBoundary d σ M j n x

def IEx (j n : ℕ) : Prop := ∀ x ∈ M n, d (rho σ j x) = 0 → ∃ y ∈ M (n + 1), d (rho σ j y) = rho σ j x

structure IsSt (n₀ m : ℕ) (B : ℕ → V) : Prop where
  mem : ∀ r, B r ∈ M (n₀ + r + 1)
  inv : rho σ 0 (d (B 0)) = 0
  step : ∀ r < m, d (B (r + 1)) = rho σ r (B r)

variable {d σ M}

theorem rho_apply : rho σ j x = alt p j fun r => (σ ^ r) x := map_alt (LinearMap.applyₗ (R := ZMod p) x) _

theorem rho_mod (h : j % 2 = n % 2) : rho σ j = rho σ n := alt_mod h _

theorem rho_two : rho σ (j + 1 + 1) = rho σ j := rho_mod (by omega)

theorem rho_zero : rho σ 0 x = 0 ↔ σ x = x := by simp [rho, alt, sub_eq_zero]

theorem rho_inv (h : σ x = x) (j) : rho σ j x = 0 := by
  simp only [rho_apply, Module.End.pow_apply, iterate_fixed h]
  exact alt_const (by rw [← Nat.cast_smul_eq_nsmul (ZMod p)]; simp)

theorem map_rho (e : V →ₗ[ZMod p] V') {σ' : Module.End (ZMod p) V'} (h : ∀ x, e (σ x) = σ' (e x)) (j x) : e (rho σ j x) = rho σ' j (e x) := by
  simp only [rho_apply, map_alt, Module.End.pow_apply, (Semiconj.iterate_right (f := e) h _).eq]

theorem rho_kill (e : V →ₗ[ZMod p] V') (h : ∀ x, e (σ x) = e x) (j x) : e (rho σ j x) = 0 := (map_rho e (σ' := 1) h j x).trans (rho_inv rfl _)

theorem funLeft_pow {Q : Type} (F : Q → Q) (r : ℕ) (x : Q → ZMod p) (q) : (LinearMap.funLeft (ZMod p) (ZMod p) F ^ r) x q = x (F^[r] q) := by
  induction r generalizing q with
  | zero => rfl
  | succ r ih => rw [pow_succ']; exact ih _

theorem exists_prim {Q : Type} {F nf : Q → Q} (hF : F^[p] = id) (co : Function.Commute nf F) (S : Submodule (ZMod p) (Q → ZMod p))
    (act : ∀ x ∈ S, x ∘ F ∈ S) (cut : ∀ x ∈ S, ∀ φ : Q → ZMod p, (fun q => φ (nf q) * x q) ∈ S) {x} (hx : x ∈ S)
    (k : rho (LinearMap.funLeft (ZMod p) (ZMod p) F) j x = 0) (z : ∀ q, F (nf q) = nf q → x q = 0) :
    ∃ y ∈ S, rho (LinearMap.funLeft (ZMod p) (ZMod p) F) (j + 1) y = x := by
  obtain ⟨idx, hi⟩ := exists_idx hF
  have it r : x ∘ F^[r] ∈ S := by induction r with | zero => exact hx | succ r ih => exact act _ ih
  refine ⟨fun q => prim j (idx (nf q)) fun r => x (F^[r] q), ?_, funext fun q => ?_⟩
  · convert S.sum_mem (t := .univ) fun (c : ZMod p) _ => cut _ (prim_mem (n := j) (a := c) it) fun q => if idx q = c then 1 else 0 using 1
    ext q; simp [prim_apply]
  simp only [rho_apply, alt_apply, funLeft_pow, (co.iterate_right _).eq, ← iterate_add_apply]
  by_cases e : F (nf q) = nf q
  · have (r : ℕ) : x (F^[r] q) = 0 := z _ (by rwa [(co.iterate_right _).eq, iterate_fixed e])
    simp [this, z q e]
  simp only [hi _ e]
  exact alt_prim _ (fun r => x (F^[r] q)) fun r => by
    simpa only [rho_apply, alt_apply, funLeft_pow, ← iterate_add_apply, Pi.zero_apply] using congrFun k (F^[r] q)

namespace IsOrderPComplex
variable (c : IsOrderPComplex d σ M)
include c

theorem pow_mem (h : x ∈ M n) (r : ℕ) : (σ ^ r) x ∈ M n := Module.End.pow_apply_mem_of_forall_mem r (fun _ => c.act) x h

theorem rho_mem (h : x ∈ M n) (j) : rho σ j x ∈ M n := by rw [rho_apply]; exact alt_mem (c.pow_mem h)

theorem comm (h : x ∈ M n) : d (rho σ j x) = rho σ j (d x) := by
  simp only [rho_apply, map_alt]; congr 1; ext r
  induction r with
  | zero => rfl
  | succ r ih => simp only [pow_succ', Module.End.mul_apply, c.d_act (c.pow_mem h r), ih]

theorem rr : rho σ j (rho σ (j + 1) x) = 0 := by
  rw [← alt_alt (p := p) (n := j) (fun r => (σ ^ r) x) (by simp [c.pow]), rho_apply]
  simp only [rho_apply, map_alt, ← Module.End.mul_apply, ← pow_add, add_comm]

theorem rr' : rho σ (j + 1) (rho σ j x) = 0 := by rw [← rho_two (j := j), c.rr]

theorem kb (e : IEx d σ M j (n + 1)) (hy : y ∈ M (n + 1)) (k : rho σ j (d y) = 0) : Kb d σ M j n (d y) := by
  obtain ⟨w, hw, e⟩ := e y hy (by rwa [c.comm hy])
  exact ⟨y - d w, sub_mem hy (c.mem hw), by rw [map_sub, ← c.comm hw, e, sub_self], by simp [c.dd hw]⟩

theorem ib (e : IEx d σ M (j + 1) (n + 1)) (t : TEx d σ M (n + 1)) (hy : y ∈ M (n + 1)) (k : d y = rho σ j x) :
    ∃ w ∈ M (n + 1), d (rho σ j w) = rho σ j x := by
  obtain ⟨z, hz, r, e⟩ := c.kb e hy (by rw [k, c.rr'])
  obtain ⟨v, hv, -, w, hw, rfl⟩ := t _ z hz r _ _ (e.trans k)
  exact ⟨w, hw, by rwa [map_add, c.dd hv, zero_add, rho_two, k] at e⟩

theorem iEx {b} (e : ∀ n > n₀, IsExactAtDegree d M n) (t : ∀ n > n₀, TEx d σ M n) (hb : ∀ n ≥ b, IEx d σ M 1 n) (j) : IEx d σ M j (n₀ + 1) := by
  suffices ∀ m j n, n₀ < n → b ≤ n + m → (j + m) % 2 = 1 → IEx d σ M j n from this (2 * b + j + 1) _ _ (by omega) (by omega) (by omega)
  intro m
  induction m with
  | zero => intro j n _ l o; rw [IEx, rho_mod (j := j) (n := 1) o]; exact hb n l
  | succ m ih =>
    intro j n l _ _ x hx k
    obtain ⟨y, hy, k⟩ := e n l _ (c.rho_mem hx j) k
    exact c.ib (ih _ _ (by omega) (by omega) (by omega)) (t _ (by omega)) hy k

theorem stair (t : ∀ n > n₀, TEx d σ M n) (hx : x ∈ M (n₀ + m + 1)) (cl : d x = 0) (k : rho σ (m + 1) x = 0) :
    ∃ B, IsSt d σ M n₀ m B ∧ ∃ z ∈ M (n₀ + m + 2), rho σ (m + 1) z = 0 ∧ d z + rho σ m (B m) = x := by
  induction m using Nat.strong_induction_on generalizing x with | _ m ih
  obtain ⟨z, hz, kz, w, hw, rfl⟩ := t _ (by omega) _ x hx k 0 0 (by simpa)
  rw [rho_two] at cl ⊢
  rw [map_add, c.dd hz, zero_add, c.comm hw] at cl
  rcases m with _ | m
  · exact ⟨fun r => if r = 0 then w else 0, ⟨by rintro (_ | r); exacts [hw, zero_mem _], cl, by simp⟩, z, hz, kz, rfl⟩
  obtain ⟨B, s, v, hv, kv, e⟩ := ih m (by omega) (c.mem hw) (c.dd hw) cl
  refine ⟨update B (m + 1) (w - v), ⟨fun r => ?_, by simpa using s.inv, fun r l => ?_⟩, z, hz, kz, by simp [kv]⟩
  · obtain rfl | ne := eq_or_ne r (m + 1)
    · rw [update_self]; exact sub_mem hw hv
    · rw [update_of_ne ne]; exact s.mem r
  rw [update_of_ne l.ne]
  obtain rfl | ne := eq_or_ne r m
  · simp [← e]
  · rw [update_of_ne (by omega), s.step r (by omega)]

theorem up (e : IsExactAtDegree d M (n + 1)) (hy : y ∈ M (n + 1)) (k : Kb d σ M j n (d y)) : Kb d σ M (j + 1) (n + 1) (rho σ j y) := by
  obtain ⟨z, hz, k, dz⟩ := k
  obtain ⟨w, hw, e⟩ := e _ (sub_mem hy hz) (by simp [dz])
  exact ⟨_, c.rho_mem hw j, c.rr', by simp [c.comm hw, e, k]⟩

theorem climb (bot : ∀ x ∈ M 0, x = 0) (e : ∀ n ≤ n₀ + m, IsExactAtDegree d M n) (t : ∀ n < n₀, ∀ j, ∀ x ∈ M n, rho σ j x = 0 → d x = 0 → IsTateBoundary d σ M j n x)
    {B} (s : IsSt d σ M n₀ m B) (f : IsTateBoundary d σ M 0 n₀ (d (B 0))) : ∃ y ∈ M (n₀ + m + 1), d y = 0 ∧ rho σ m y = rho σ m (B m) := by
  have lo : ∀ n ≤ n₀, ∀ j x, d x = 0 → IsTateBoundary d σ M j n x → Kb d σ M j n x := by
    intro n
    induction n with
    | zero => rintro - j _ - ⟨z, hz, k, w, hw, rfl⟩; exact ⟨z, hz, k, by simp [bot w hw]⟩
    | succ n ih =>
      rintro l j _ cl ⟨z, hz, k, w, hw, rfl⟩
      rw [map_add, c.dd hz, zero_add, c.comm hw] at cl
      obtain ⟨v, hv, k', dv⟩ := c.up (e _ (by omega)) hw (ih (by omega) _ _ (c.dd hw) (t n l _ _ (c.mem hw) cl (c.dd hw)))
      rw [rho_two] at k'
      exact ⟨_, add_mem hz hv, by simp [k, k'], by simp [dv]⟩
  have hi : ∀ r ≤ m, Kb d σ M r (n₀ + r) (d (B r)) := by
    intro r l
    induction r with
    | zero => exact lo _ le_rfl _ _ (c.dd (s.mem 0)) f
    | succ r ih => rw [s.step r l]; exact c.up (e (n₀ + r + 1) (by omega)) (s.mem r) (ih (by omega))
  obtain ⟨z, hz, k, dz⟩ := hi m le_rfl
  exact ⟨_, sub_mem (s.mem m) hz, by simp [dz], by simp [k]⟩

theorem line {v} (l : ∀ x ∈ M n, d x = 0 → ∃ u : ZMod p, x - u • v ∈ (M (n + 1)).map d) (hy : y ∈ M n) (cl : d y = 0) :
    rho σ 1 y ∈ (M (n + 1)).map d := by
  have st x : x ∈ (M (n + 1)).map d → rho σ 1 x ∈ (M (n + 1)).map d := by rintro ⟨w, hw, rfl⟩; exact ⟨_, c.rho_mem hw 1, c.comm hw⟩
  obtain ⟨a, ha⟩ := l y hy cl
  obtain ⟨b, hb⟩ := l _ (c.rho_mem hy 1) (by rw [c.comm hy, cl, map_zero])
  obtain rfl | ne := eq_or_ne b 0
  · rwa [zero_smul, sub_zero] at hb
  have := st _ hb
  rw [map_sub, rho_inv (rho_zero.1 c.rr), zero_sub, neg_mem_iff, map_smul, Submodule.smul_mem_iff _ ne] at this
  simpa only [map_sub, map_smul, sub_add_cancel] using add_mem (st _ ha) (Submodule.smul_mem _ a this)

theorem shift {B} (s : IsSt d σ M n₀ m B) (hy : y ∈ M (n₀ + 1)) (k : σ y = y) :
    ∃ B', IsSt d σ M n₀ m B' ∧ B' 0 = B 0 - y ∧ rho σ m (B' m) = rho σ m (B m) := by
  have e r : rho σ r (if r = 0 then B 0 - y else B r) = rho σ r (B r) := by cases r <;> simp [rho_inv k]
  exact ⟨fun r => if r = 0 then B 0 - y else B r, ⟨by rintro (_ | r); exacts [sub_mem (s.mem 0) hy, s.mem _],
    by simp [s.inv, ← c.comm hy, rho_inv k], fun r l => (s.step r l).trans (e r).symm⟩, rfl, e m⟩

end ArtinAllFields.SphereSpectrum.BrauerQuotient.F.IsOrderPComplex
