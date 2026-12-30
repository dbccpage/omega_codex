import Gln.GaussianModel.Arakelov.Hodge.Surjectivity

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Hodge
open CategoryTheory MonoidalCategory CartesianMonoidalCategory GaussianVarieties GaussianVarieties.Weil GaussianFoundations.Laurent RamanujanBound ComplexConjugate Super Module
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} [Algebra Qbar ℂ] {C : Currents γ} (s : Classes C)
  {V W : Obj} {p q p' q' : ℕ}

def Pure {S : Blocks} (p q : ℕ) (a : Form S) : Prop := a ∈ closed S ∧ a ∈ type S p q

theorem flip_times (a : Form V.S) (b : Form W.S) : flip (times a b) = times (flip a) (flip b) := by
  simp only [Arrow.times_eq, map_mul, flip, Arrow.pull, IsMap.pull_pull]

namespace Pure
variable {a : Form V.S} {b : Form W.S} (h : Pure p q a)
include h

theorem mem : a ∈ cycles _ (p - q) := mem_cycles h.1 h.2
theorem times (k : Pure p' q' b) : Pure (p + p') (q + q') (times a b) := ⟨box_closed h.1 k.1, type_mul (IsMap.pull_type _ h.2) (IsMap.pull_type _ k.2)⟩
theorem bar : Pure q p a.bar := ⟨bar_closed h.1, bar_type h.2⟩
theorem flip : Pure q p (flip a) := ⟨IsMap.pull_closed _ h.1, mem_type.2 fun z => by simp [Hodge.flip, mem_type.1 h.2, mul_comm]⟩

end Pure

theorem cross_slice {a a' : (super γ).H V} {b b' : (super γ).H W} (h : cross a b = cross a' b') (y) : (y * b).chi • a = (y * b').chi • a' :=
  ext_dual fun x => by simpa [chi_nest, mul_comm (H.chi (y * _))] using congrArg (fun z => (H.pull (snd V W) y * H.pull (fst V W) x * z).chi) h

theorem exists_chi_ne {b : (super γ).H W} (n : b ≠ 0) : ∃ y, (y * b).chi ≠ 0 := not_forall.1 (mt H.eq_zero n)

theorem cross_cancel {a a' : (super γ).H V} {b : (super γ).H W} (n : b ≠ 0) (h : cross a b = cross a' b) : a = a' :=
  (exists_chi_ne n).elim fun y n => smul_right_injective _ n (cross_slice h y)

theorem cross_ne {a : (super γ).H V} {b : (super γ).H W} (m : a ≠ 0) (n : b ≠ 0) : cross a b ≠ 0 := fun z => m (cross_cancel n (z.trans (by simp [cross])))

namespace Classes

def on (W : Obj) [W.HasMovingFactors] (p q : ℕ) := s.cls (p - q) W

variable [V.HasMovingFactors] [W.HasMovingFactors] {a : Form V.S} {b : Form W.S}

theorem on_times (h : Pure p q a) (k : Pure p' q' b) : s.on _ (p + p') (q + q') (Hodge.times a b) = cross (s.on V p q a) (s.on W p' q' b) :=
  .trans (congrArg (s.cls · _ _) (by omega)) (s.times h.mem k.mem)

theorem on_self (h : Pure p p a) : s.on V p p a = C.cls V a := by rw [on, sub_self]; exact s.zero (by simpa using h.mem)

theorem unique (f : ∀ (W : Obj) [W.HasMovingFactors], ℕ → ℕ → Form W.S → (super γ).H W) (zero : ∀ (W : Obj) [W.HasMovingFactors] p a, Pure p p a → f W p p a = C.cls W a)
    (mul : ∀ (V W : Obj) [V.HasMovingFactors] [W.HasMovingFactors] {p q p' q' a b}, Pure p q a → Pure p' q' b → f _ (p + p') (q + q') (Hodge.times a b) = cross (f V p q a) (f W p' q' b)) :
    ∃ u ≠ (0 : ℂ), ∀ {W : Obj} [W.HasMovingFactors] {p q a}, Pure p q a → f W p q a = u ^ (p - q : ℤ) • s.on W p q a := by
  have both {V W : Obj} [V.HasMovingFactors] [W.HasMovingFactors] {p q p' q' a b} (h : Pure p q a) (k : Pure p' q' b) (e : p + p' = q + q') :
      cross (f V p q a) (f W p' q' b) = cross (s.on V p q a) (s.on W p' q' b) := by
    have := h.times k
    rw [← mul _ _ h k, ← s.on_times h k]; rw [e] at this ⊢; rw [zero _ _ _ this, s.on_self this]
  let Good (m : ℤ) (u : ℂ) := ∃ (U : Obj) (_ : U.HasMovingFactors) (p q : ℕ) (b : _), Pure p q b ∧ p - q = m ∧ s.on U p q b ≠ 0 ∧ f U p q b = u • s.on U p q b
  have key {m u} (g : Good m u) {W : Obj} [W.HasMovingFactors] {p q a} (h : Pure p q a) (e : p - q = -m) : u • f W p q a = s.on W p q a :=
    let ⟨_, _, _, _, _, k, _, n, v⟩ := g; cross_cancel n (.trans (by simp [v, cross]) (both h k (by omega)))
  have add {m n u v} : Good m u → Good n v → Good (m + n) (u * v) := fun ⟨_, _, _, _, _, h, _, a, b⟩ ⟨_, _, _, _, _, k, _, c, d⟩ =>
    ⟨_, inferInstance, _, _, _, h.times k, by omega, s.on_times h k ▸ cross_ne a c, by rw [mul _ _ h k, s.on_times h k, b, d]; simp [cross, smul_smul, mul_comm]⟩
  obtain ⟨X, g, c, t, n : s.on _ 1 0 g ≠ 0, n' : s.on _ 0 1 g.bar ≠ 0⟩ := s.exists_odd
  have h : Pure 1 0 g := ⟨c, t⟩
  obtain ⟨u, e⟩ : ∃ u : ℂ, f _ 1 0 g = u • s.on _ 1 0 g := by
    obtain ⟨y, z⟩ := exists_chi_ne (b := f _ 0 1 g.bar) fun z => cross_ne n n' (by rw [← both h h.bar rfl, z, cross, map_zero, mul_zero])
    exact ⟨_, ((eq_inv_smul_iff₀ z).2 (cross_slice (both h h.bar rfl) y)).trans (smul_smul ..)⟩
  have one : Good 1 u := ⟨_, inferInstance, _, _, _, h, rfl, n, e⟩
  have inv := key one h.bar rfl
  have nz : u ≠ 0 := left_ne_zero_of_smul (inv ▸ n')
  have neg : Good (-1) u⁻¹ := ⟨_, inferInstance, _, _, _, h.bar, rfl, n', (eq_inv_smul_iff₀ nz).2 inv⟩
  have all (m) : Good m (u ^ m) := m.induction_on (by simpa [nz] using add one neg) (fun m g => zpow_add_one₀ nz _ ▸ add g one) fun m g => zpow_sub_one₀ nz _ ▸ add g neg
  exact ⟨u, nz, fun {_ _ p q _} h => by rw [← key (all (q - p)) h (by omega), smul_smul, ← zpow_add₀ nz]; simp⟩

theorem exists_conj : ∃ u ≠ (0 : ℂ), ∀ {W : Obj} [W.HasMovingFactors] {p q a}, Pure p q a → (s.on W q p a.bar).par.conj = u ^ (p - q : ℤ) • s.on W p q a :=
  s.unique (fun W _ p q a => (s.on W q p a.bar).par.conj) (fun W _ p a h => by simp [s.on_self h.bar, ← C.cls_bar (closed_basic h.bar.1)]) fun V W _ _ _ _ _ _ a b h k => by
    rw [show (Hodge.times a b).bar = Hodge.times a.bar b.bar by simp [Arrow.times_eq, Arrow.pull], s.on_times h.bar k.bar]; simp [cross, H.conj_mul]

variable {Z : Type} [Group Z] [TopologicalSpace Z] [IsHard (lin F)] [AlgClosed F] [γ.HasModels] {t : Z →* ℝ} {σ φ} (A : Acts γ t σ φ) {z : Z} {ψ : ∀ S, Form S → Form S}

theorem act_cross (x : (super γ).H V) (y : (super γ).H W) : A.act z (cross x y) = cross (A.act z x) (A.act z y) :=
  (map_mul ..).trans (congrArg₂ _ (Rational.onH _ _ (isBlock_fst ..).rational x) (Rational.onH _ _ (isBlock_snd ..).rational y))

theorem act_cls {u} (m : C.Moves (fun _ => move (A.symm z)) (t z) u ψ) (h : Pure p p a) : A.act z (C.cls V a) = (u : ℂ) ^ p • C.cls V (ψ _ a) :=
  ext_even ((Symmetry.onH_par ..).symm.trans (congrArg (A.act z) C.par_cls)) (by simp) fun x => by
    obtain ⟨x, rfl⟩ : ∃ y, move (A.symm z) y = x := ⟨_, (A.move_mul z z⁻¹ x).trans (by rw [mul_inv_cancel, A.move_one])⟩
    rw [mul_smul_comm, map_smul]
    refine .trans ?_ (m V (C.has_cls x) (C.has_cls _) p a h.1 h.2).symm
    rw [← A.act_toH, ← map_mul]; exact (Symmetry.chi_onH ..).trans (by simp)

theorem exists_circle {r : ℂ} (n : r ≠ 0) (h : ∀ (W : Obj) [W.HasMovingFactors] p a, Pure p p a → A.act z (C.cls W a) = r ^ (p + p) • C.cls W a) :
    ∃ u ≠ (0 : ℂ), ∀ {W : Obj} [W.HasMovingFactors] {p q a}, Pure p q a → A.act z (s.on W p q a) = (r ^ (p + q) * u ^ (p - q : ℤ)) • s.on W p q a := by
  simpa only [inv_smul_eq_iff₀ (pow_ne_zero _ n), smul_smul] using s.unique (fun W _ p q a => (r ^ (p + q))⁻¹ • A.act z (s.on W p q a))
    (fun W _ p a k => by simp [s.on_self k, h W p a k, n]) fun V W _ _ _ _ _ _ a b h k => by
      rw [s.on_times h k, act_cross]; simp only [cross, map_smul, smul_mul_smul_comm]; congr 1; ring

theorem exists_flip (m : C.Moves (fun _ => move (A.symm z)) (t z) (-1) fun _ a => flip a) :
    ∃ u ≠ (0 : ℂ), ∀ {W : Obj} [W.HasMovingFactors] {p q a}, Pure p q a → u ^ (p - q : ℤ) • A.act z (s.on W p q a) = Complex.I ^ (p + q) • s.on W q p (flip a) := by
  have inv {W : Obj} (z) (x : (super γ).H W) : A.act z⁻¹ (A.act z x) = x := by rw [← AlgHom.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  refine (s.unique (fun W _ p q a => A.act z⁻¹ (Complex.I ^ (p + q) • s.on W q p (flip a))) (fun W _ p a k => ?_) fun V W _ _ _ _ _ _ a b h k => ?_).imp
    fun u => .imp_right fun e _ _ _ _ _ h => by rw [← map_smul, ← e h]; simpa only [inv_inv] using inv z⁻¹ _
  · rw [← inv z (C.cls W a), act_cls A m k, s.on_self k.flip, ← two_mul, pow_mul]; simp
  · simp only [map_smul, flip_times, s.on_times h.flip k.flip, act_cross]; simp only [cross, map_smul, smul_mul_smul_comm]; congr 1; ring

variable (W) in
theorem exists_sum (v : ℂ) : ∃ f : Form W.S →ₗ[ℂ] (super γ).H W, (∀ a ∈ Hodge.exact _, f a = 0) ∧ ∀ {p q a}, Pure p q a → f a = v ^ (p - q : ℤ) • s.on W p q a := by
  obtain ⟨M, le⟩ := exists_charges W.S
  refine ⟨∑ m ∈ M, v ^ m • s.cls m W, fun a h => by simp [s.exact h], fun {p q a} h => ?_⟩
  rw [LinearMap.sum_apply]
  exact Finset.sum_eq_single (p - q : ℤ) (fun m _ n => by simp [s.other h.mem n.symm]) fun n => by simp [le.2 p q n a h.2]

end Classes
end Arakelov.Hodge
