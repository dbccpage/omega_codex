import Gln.AnabelianGeometry.Foundations.Algebra.Norms.HilbertNinety
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.Lo
theorem nrm_holds : Nrm := by
  intro F F' R _ _ _ _ _ _ _ s hs th N
  have : Finite F := Finite.of_injective _ (algebraMap F F').injective
  have : Finite (F' ⊗[F] R) := Module.finite_of_finite F
  set n := Module.finrank F F' with hn
  have on : orderOf s = n := by
    rw [orderOf_eq_card_of_zpowers_eq_top hs, IsGalois.card_aut_eq_finrank]
  have sn : ∀ c, (s : F' →+* F')^[n] c = c := fun c => by
    have := congrArg (· c) (pow_orderOf_eq_one s)
    simpa [on, AlgEquiv.coe_pow] using this
  have li : ∀ w : ℕ → F', (∀ c, ∑ i ∈ Finset.range n, (s : F' →+* F')^[i] c * w i = 0) → w 0 = 0 := fun w h => by
    have l := (linearIndependent_monoidHom F' F').comp (fun i : Fin n => ((s ^ (i : ℕ) : F' ≃ₐ[F] F') : F' →* F')) fun i j e =>
      Fin.ext (pow_injOn_Iio_orderOf (x := s) (i.2.trans_eq on.symm) (j.2.trans_eq on.symm) (AlgEquiv.ext fun c => DFunLike.congr_fun e c))
    refine Fintype.linearIndependent_iff.1 l (fun i => w i) (funext fun c => ?_) ⟨0, Module.finrank_pos⟩
    rw [Pi.zero_apply, ← h c, Finset.sum_range]
    simp [AlgEquiv.coe_pow, mul_comm]
  have tt : ∀ c r, th (c ⊗ₜ r) = s c ⊗ₜ r := fun c r => rfl
  have sm : ∀ c x, (th : F' ⊗[F] R →+* F' ⊗[F] R) (c • x) = (s : F' →+* F') c • (th : F' ⊗[F] R →+* F' ⊗[F] R) x := fun c x => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
  have tn : ∀ x, (th : F' ⊗[F] R →+* F' ⊗[F] R)^[n] x = x := fun x => by
    induction x with
    | zero => exact iterate_map_zero _ _
    | add x y a b => rw [iterate_map_add, a, b]
    | tmul c r =>
      have : ∀ i, (th : F' ⊗[F] R →+* F' ⊗[F] R)^[i] (c ⊗ₜ r) = (s : F' →+* F')^[i] c ⊗ₜ r := fun i => by
        induction i with
        | zero => rfl
        | succ i ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
      rw [this, sn]
  have f1 : ∀ r : R, (th : F' ⊗[F] R →+* F' ⊗[F] R) (1 ⊗ₜ r) = 1 ⊗ₜ r := fun r => (tt 1 r).trans (by rw [map_one])
  refine ⟨fun c => ?_, fun J nil => ?_⟩
  · let _ : CommRing R := { ‹Ring R› with mul_comm := fun a b => (c a b).eq }
    have H : ∀ e, N e = 1 → ∃ u, IsUnit u ∧ e * th u = u := fun e he =>
      exists_isUnit_mul_apply_eq_of_norm_eq_one (A := F' ⊗[F] R) (th : F' ⊗[F] R →+* F' ⊗[F] R) (s : F' →+* F') sm sn li he
    refine ⟨fun g => ?_, H⟩
    obtain ⟨e, -, he⟩ := exists_partialNorm_eq_of_fixed (th : F' ⊗[F] R →+* F' ⊗[F] R) tn (IsUnit.submonoid _) (fun _ h => h) (fun x _ y _ => mul_comm x y)
      (fun x h => IsUnit.map _ h) (fun e _ h => H e h) (1 ⊗ₜ (g : R))
      (g.isUnit.map (Algebra.TensorProduct.includeRight (R := F) (A := F'))) (f1 _)
    exact ⟨e, he⟩
  set J' := J.toSubmodule.baseChange F' with hJ
  have ind : ∀ p : F' ⊗[F] R → Prop, (∀ c, ∀ r ∈ J, p (c ⊗ₜ r)) → (∀ x ∈ J', ∀ y ∈ J', p x → p y → p (x + y)) → ∀ x ∈ J', p x := by
    rintro p a b _ ⟨x, rfl⟩
    induction x with
    | zero => simpa using a 0 0 (zero_mem _)
    | add x y c d => rw [map_add]; exact b _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ c d
    | tmul c r => exact a c r r.2
  have tm : ∀ c, ∀ r ∈ J, c ⊗ₜ r ∈ J' := fun c r h => Submodule.tmul_mem_baseChange_of_mem c h
  have m : ∀ x ∈ J', ∀ y ∈ J', x * y ∈ J' :=
    ind _ (fun c r h => ind _ (fun c' r' h' => by
      rw [Algebra.TensorProduct.tmul_mul_tmul]; exact tm _ _ (mul_mem h h')) fun x _ y _ a b => by rw [mul_add]; exact add_mem a b)
      fun x _ y _ a b z hz => by rw [add_mul]; exact add_mem (a z hz) (b z hz)
  have t : ∀ x ∈ J', (th : F' ⊗[F] R →+* F' ⊗[F] R) x ∈ J' :=
    ind _ (fun c r h => tm (s c) r h) fun x _ y _ a b => by rw [map_add]; exact add_mem a b
  have H : ∀ e, e - 1 ∈ J' → N e = 1 → ∃ u, u - 1 ∈ J' ∧ e * th u = u := fun e h he =>
    exists_mul_map_eq_self_of_partialNorm_eq_one (th : F' ⊗[F] R →+* F' ⊗[F] R) (s : F' →+* F') sm sn li J' m t h he
  refine ⟨H, fun c g hg => ?_⟩
  have cm : ∀ x ∈ J', ∀ y ∈ J', Commute x y :=
    ind _ (fun a r h => ind _ (fun a' r' h' => Commute.tmul (Commute.all a a') (c r h r' h')) fun x _ y _ a b => a.add_right b)
      fun x _ y _ a b z hz => (a z hz).add_left (b z hz)
  have nl : ∀ x ∈ J', IsNilpotent x :=
    ind _ (fun a r h => by
      obtain ⟨i, hi⟩ := nil r h
      exact ⟨i, by rw [Algebra.TensorProduct.tmul_pow, hi, tmul_zero]⟩) fun x hx y hy a b => (cm x hx y hy).isNilpotent_add a b
  exact exists_partialNorm_eq_of_fixed (th : F' ⊗[F] R →+* F' ⊗[F] R) tn ⟨⟨{x | x - 1 ∈ J'}, mul_sub_one_mem_of_sub_one_mem m⟩, by simp⟩
    (fun x h => by simpa using (nl _ h).isUnit_add_one)
    (fun x h y h' => by
      simpa using (((cm _ h _ h').add_left (Commute.one_left _)).add_right (Commute.one_right _)).eq)
    (fun x h => by have := t _ h; rwa [map_sub, map_one] at this) H _
    (by
      change _ - _ ∈ J'
      rw [tmul_add, Algebra.TensorProduct.one_def, add_sub_cancel_left]; exact tm _ _ hg) (f1 _)
end PadicSections.G.FunctionFieldLanglands.Lo
