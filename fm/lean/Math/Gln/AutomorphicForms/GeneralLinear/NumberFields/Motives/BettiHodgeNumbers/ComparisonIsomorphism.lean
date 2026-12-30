import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.ComparisonOfForms

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GeneralLinearForms.Link.BettiHodgeNumbers.Iso
open Arakelov Arakelov.Hodge ComplexConjugate GaussianVarieties GaussianVarieties.Statement GaussianVarieties.Weil Finset Arakelov.Statement

section
variable [Setting] [Algebra Qbar ℂ] {γ : Germs Setting.F Setting.R} {σ : Setting.Z → Qbar ≃+* Qbar} {T : EquivariantWeilCohomology γ Setting.modulus σ fun z => Setting.actOp z}
  {Φ : ∀ X : Factor, Form X.blocks →ₗ[ℂ] T.H X} (real : Realises T Φ) {X : Factor}
include real

theorem mul_pow {f : Form X.blocks} (k : Pure 0 0 f) (m : ℕ) :
    Pure m m (f * fubini (S := X.blocks) () ^ m) ∧ Φ X (f * fubini (S := X.blocks) () ^ m) = Φ X f * T.ω ^ m := by
  induction m with
  | zero => simpa using k
  | succ m ih =>
    have u : Pure 1 1 (fubini (S := X.blocks) ()) := pure_fubini _
    rw [pow_succ, ← mul_assoc, real.mul ih.1 u, ih.2, real.fubini, pow_succ, mul_assoc (Φ X f)]
    exact ⟨⟨mul_mem ih.1.1 u.1, type_mul ih.1.2 u.2⟩, rfl⟩

theorem exact_of_pure (H : KahlerHodge.HodgeTheorem X) (point : ∀ f, Pure 0 0 f → Φ X f = 0 → f = 0) {p q a} (k : Pure p q a) (z : Φ X a = 0) : a ∈ Hodge.exact X.blocks := by
  by_contra ne
  obtain ⟨p', q', b, f, bc, bt, fc, ft, nz, e⟩ := H.dual _ a k.1 (type_le_ofDegree k.2) ne
  have l : Pure 0 0 f := ⟨fc, ft⟩
  have e := real.exact _ e
  rw [map_sub, real.mul ⟨bc, bt⟩ k, z, mul_zero, zero_sub, neg_eq_zero, (mul_pow real l _).2,
    T.commute (real.mem l) (SetLike.pow_mem_graded X.d T.ω_mem)] at e
  exact nz (point f l ((T.lefschetz (zero_add X.d)).injOn (real.mem l) (zero_mem _) (by simpa using e)))

theorem span_eq {f : ∀ n, DiffForm X n →ₗ[ℂ] Form X.blocks} (e : ∀ n {α a}, Agrees α a → f n α = a) (n) :
    T.deg X n = .span ℂ {(Φ X ∘ₗ f n) α | (α) (p) (q) (_ : IsPure p q α)} := by
  replace e {n α a} (k : Agrees α a) : (Φ X ∘ₗ f n) α = Φ X a := congrArg _ (e n k)
  refine congrFun (((DirectSum.Decomposition.isInternal (T.deg X)).submodule_iSupIndep.le_iff_eq_of_iSup_eq_top
    (f := fun n => .span ℂ {(Φ X ∘ₗ f n) α | (α) (p) (q) (_ : IsPure p q α)}) (top_unique ((real.span X).ge.trans (Submodule.span_le.2 ?_)))).1 fun n => Submodule.span_le.2 ?_).symm n
  · rintro _ ⟨a, p, q, k, rfl⟩
    exact (exists_pure k.1 k.2).elim fun α k => Submodule.mem_iSup_of_mem (p + q) (Submodule.subset_span ⟨α, p, q, k.1, e k.2⟩)
  · rintro _ ⟨α, p, q, k, rfl⟩
    obtain ⟨β, s⟩ := exists_same k.2.1
    rw [e s.agrees, ← k.1]; exact real.mem (s.pure k)

omit real in
theorem split (H : KahlerHodge.HodgeTheorem X) {n a} (c : a ∈ closed X.blocks) (d : a ∈ ofDegree _ n) :
    ∃ b ∈ Hodge.exact X.blocks, ∃ c : ℕ → Form X.blocks, (∀ p, Pure p (n - p) (c p)) ∧ a = b + ∑ p ∈ range (n + 1), c p := by
  obtain ⟨b, m, _, l, rfl⟩ := Submodule.mem_sup.1 (H.span n a c d)
  obtain ⟨y, k, e⟩ := exists_parts l
  exact ⟨b, m, y, k, by rw [e]⟩
end

end GeneralLinearForms.Link.BettiHodgeNumbers.Iso

namespace GeneralLinearForms.Link.BettiHodgeNumbers
open Iso Arakelov Arakelov.Hodge GaussianVarieties GaussianVarieties.Weil Finset Arakelov.Statement VarietiesAutomorphy

theorem s_iso [Ground] : St_iso := by
  intro H pts _ h Φ C P n
  obtain ⟨tan, null⟩ := pts P (H P).1
  have point (f) (k : Arakelov.Hodge.Pure 0 0 f) (z : Φ P f = 0) : f = 0 := by
    obtain ⟨α, r, s⟩ := exists_pure k.1 k.2
    exact s.unique agrees_zero ((null_iff tan).1 (null _ α r.2.1 (C.point k s z)))
  choose f e using exists_toForm P
  have val {α : DiffForm P n} {a} (k : Agrees α a) : (Φ P ∘ₗ f n) α = Φ P a := congrArg _ (e n k)
  refine ⟨Φ P ∘ₗ f n, ⟨fun {α} c => ?_, fun {α} c => ?_, ?_, fun {p q α} k z => ?_⟩, fun M g l α c => ?_⟩
  · obtain ⟨β, s⟩ := exists_same (α := α) c.1
    obtain ⟨b, m, y, k, eq⟩ := split (H P).2 (closed_of tan c s) s.agrees.1
    rw [val s.agrees, eq, map_add, show Φ P b = 0 from C.real.exact b m, zero_add, map_sum]
    refine sum_mem fun p l => ?_
    have := C.real.mem (k p)
    rwa [Nat.add_sub_cancel' (by simpa [Nat.lt_succ_iff] using l)] at this
  · obtain ⟨β, s⟩ := exists_same (α := α) c.1
    obtain ⟨b, m, y, k, eq⟩ := split (H P).2 (closed_of tan c s) s.agrees.1
    rw [val s.agrees, ← exact_iff tan s.agrees]
    refine ⟨fun z => ?_, C.real.exact _⟩
    rw [eq, map_add, show Φ P b = 0 from C.real.exact b m, zero_add, map_sum] at z
    exact eq ▸ add_mem m (sum_mem fun p l => exact_of_pure C.real (H P).2 point (k p)
      (eq_zero_of_types (ac P <| h ·) (Φ P <| y ·) (fun p => C.act (k p)) z p l))
  · simp only [pure_iff tan]
    exact (span_eq C.real e n).le
  · replace k := (pure_iff tan).1 k
    obtain ⟨β, s⟩ := exists_same k.2.1
    rw [val s.agrees]; exact C.act (s.pure k) z
  · obtain ⟨β, s⟩ := exists_same (α := α) c.1
    obtain ⟨b, m, y, k, eq⟩ := split (H P).2 (closed_of tan c s) s.agrees.1
    have z : Φ P ((arrow l).pull b) = 0 := C.real.exact _ ((arrow l).isMap.pull_exact m)
    rw [val s.agrees, val (agrees_pull l s), eq]
    simp only [map_add, map_sum, z, show Φ P b = 0 from C.real.exact b m, zero_add, map_zero]
    exact sum_congr rfl fun p _ => C.pull (arrow l) (k p)

end GeneralLinearForms.Link.BettiHodgeNumbers
