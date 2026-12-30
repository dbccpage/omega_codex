import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.LefschetzTraceInvariance
open TensorProduct

variable {W k : Type} [CommRing W] [Field k] [Algebra W k] {p : W}
variable {A' A B E : Type} [AddCommGroup A'] [Module W A'] [AddCommGroup A] [Module W A] [AddCommGroup B] [Module W B]
  [AddCommGroup E] [Module W E]

theorem one_tmul_eq_zero (hker : ∀ w, algebraMap W k w = 0 ↔ p ∣ w) [Module.Free W B] (x : B) :
    (1 : k) ⊗ₜ[W] x = 0 ↔ ∃ z, x = p • z := by
  constructor
  · intro h
    let e := Module.Free.chooseBasis W B
    have hc : ∀ i, p ∣ e.repr x i := by
      intro i
      have := congrArg (fun t => (Algebra.TensorProduct.basis k e).repr t i) h
      simp [Algebra.smul_def] at this
      exact (hker _).1 this
    have : x ∈ LinearMap.range (p • LinearMap.id : B →ₗ[W] B) := by
      rw [← e.linearCombination_repr x, Finsupp.linearCombination_apply]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨c, hc⟩ := hc i
      exact ⟨c • e i, by beta_reduce; rw [hc, mul_smul]; rfl⟩
    obtain ⟨z, hz⟩ := this
    exact ⟨z, hz.symm⟩
  · rintro ⟨z, rfl⟩
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, (hker p).2 dvd_rfl, zero_mul, TensorProduct.zero_tmul]

theorem one_tmul_surjective (hr : Function.Surjective (algebraMap W k)) (y : k ⊗[W] B) : ∃ x : B, (1 : k) ⊗ₜ[W] x = y :=
  TensorProduct.mk_surjective W B k hr y

theorem exists_div [IsDomain W] (hp : p ≠ 0) (f : B →ₗ[W] W) (h : ∀ x, p ∣ f x) : ∃ g : B →ₗ[W] W, f = p • g := by
  choose g hg using h
  refine ⟨⟨⟨g, fun x y => mul_left_cancel₀ hp ?_⟩, fun c x => mul_left_cancel₀ hp ?_⟩, LinearMap.ext hg⟩
  · rw [mul_add, ← hg, ← hg, ← hg, map_add]
  · simp only [RingHom.id_apply, smul_eq_mul]
    rw [mul_left_comm, ← hg, ← hg, map_smul, smul_eq_mul]

theorem step [IsDomain W] [Module.Free W B] [Module.Free W E] (hp : p ≠ 0)
    (hr : Function.Surjective (algebraMap W k)) (hker : ∀ w, algebraMap W k w = 0 ↔ p ∣ w)
    (a : A →ₗ[W] B) (b : B →ₗ[W] E) (hba : b ∘ₗ a = 0)
    (H : ∀ x, (∃ z, b x = p • z) → ∃ y z, x = a y + p • z)
    (φ : B →ₗ[W] W) (hφ : φ ∘ₗ a = 0) :
    ∃ ψ : E →ₗ[W] W, ∃ φ' : B →ₗ[W] W, φ = ψ ∘ₗ b + p • φ' ∧ φ' ∘ₗ a = 0 := by
  let φk : k ⊗[W] B →ₗ[k] k := LinearMap.liftBaseChange k ((Algebra.linearMap W k) ∘ₗ φ)
  have hφk : ∀ x, φk ((1 : k) ⊗ₜ x) = algebraMap W k (φ x) := fun x => by simp [φk]
  let bk := b.baseChange k
  have hle : LinearMap.ker bk ≤ LinearMap.ker φk := by
    intro y hy
    obtain ⟨x, rfl⟩ := one_tmul_surjective hr y
    rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, one_tmul_eq_zero hker] at hy
    obtain ⟨y, z, rfl⟩ := H x hy
    rw [LinearMap.mem_ker, hφk, hker, map_add, map_smul,
      show φ (a y) = 0 from LinearMap.congr_fun hφ y, zero_add]
    exact dvd_mul_right p _
  obtain ⟨χ, hχ⟩ := LinearMap.exists_extend
    (((LinearMap.ker bk).liftQ φk hle) ∘ₗ bk.quotKerEquivRange.symm.toLinearMap)
  have hχb : ∀ y, χ (bk y) = φk y := fun y => by
    refine (LinearMap.congr_fun hχ ⟨bk y, y, rfl⟩).trans ?_
    have : bk.quotKerEquivRange.symm ⟨bk y, y, rfl⟩ = Submodule.Quotient.mk y := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp [this]
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property (Algebra.linearMap W k)
    ((χ.restrictScalars W) ∘ₗ TensorProduct.mk W k E 1) hr
  obtain ⟨φ', hφ'⟩ := exists_div hp (φ - ψ ∘ₗ b) fun x => (hker _).1 (by
    have h1 : algebraMap W k (ψ (b x)) = χ (bk ((1 : k) ⊗ₜ x)) := by
      simpa [bk] using LinearMap.congr_fun hψ (b x)
    rw [LinearMap.sub_apply, map_sub, LinearMap.comp_apply, h1, hχb, hφk, sub_self])
  refine ⟨ψ, φ', by rw [← hφ', add_sub_cancel], LinearMap.ext fun y => mul_left_cancel₀ hp ?_⟩
  have := LinearMap.congr_fun hφ' (a y)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul,
    show φ (a y) = 0 from LinearMap.congr_fun hφ y, show b (a y) = 0 from LinearMap.congr_fun hba y] at this
  simpa using this.symm

theorem dual_exact_of_red [IsDomain W] [Module.Free W B] [Module.Free W E] (hp : p ≠ 0)
    [IsAdicComplete (Ideal.span {p}) W] (hr : Function.Surjective (algebraMap W k))
    (hker : ∀ w, algebraMap W k w = 0 ↔ p ∣ w) (a : A →ₗ[W] B) (b : B →ₗ[W] E) (hba : b ∘ₗ a = 0)
    (H : ∀ x, (∃ z, b x = p • z) → ∃ y z, x = a y + p • z)
    (φ : B →ₗ[W] W) (hφ : φ ∘ₗ a = 0) : ∃ ψ : E →ₗ[W] W, ψ ∘ₗ b = φ := by
  choose ψ φ' h1 h2 using fun t : {t : B →ₗ[W] W // t ∘ₗ a = 0} => step hp hr hker a b hba H t.1 t.2
  let seq : ℕ → {t : B →ₗ[W] W // t ∘ₗ a = 0} := fun n => Nat.rec ⟨φ, hφ⟩ (fun _ t => ⟨φ' t, h2 t⟩) n
  let S : ℕ → (E →ₗ[W] W) := fun n => ∑ m ∈ Finset.range n, p ^ m • ψ (seq m)
  have hS : ∀ n x, φ x = S n (b x) + p ^ n * (seq n).1 x := by
    intro n x
    induction n with
    | zero => simp [S, seq]
    | succ n ih =>
      rw [ih, show (seq n).1 x = ψ (seq n) (b x) + p * (seq (n + 1)).1 x from LinearMap.congr_fun (h1 (seq n)) x]
      simp [S, Finset.sum_range_succ, pow_succ]
      ring
  have hstep : ∀ m n, m ≤ n → ∀ x, p ^ m ∣ S m x - S n x := by
    intro m n hmn x
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have : S m x - S (n + 1) x = (S m x - S n x) - p ^ n * ψ (seq n) x := by
        simp [S, Finset.sum_range_succ]; ring
      rw [this]
      exact dvd_sub ih ((pow_dvd_pow p hmn).mul_right _)
  have hmem : ∀ (n : ℕ) (u v : W), u ≡ v [SMOD (Ideal.span {p} ^ n • ⊤ : Submodule W W)] ↔ p ^ n ∣ u - v := by
    intro n u v
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  let e := Module.Free.chooseBasis W E
  have hlim : ∀ j, ∃ L : W, ∀ n, p ^ n ∣ S n (e j) - L := by
    intro j
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (Ideal.span {p}) W) (f := fun n => S n (e j))
      (fun {m n} hmn => (hmem _ _ _).2 (hstep m n hmn _))
    exact ⟨L, fun n => (hmem _ _ _).1 (hL n)⟩
  choose L hL using hlim
  refine ⟨e.constr W L, LinearMap.ext fun x => ?_⟩
  have hdiv : ∀ n z, p ^ n ∣ S n z - e.constr W L z := by
    intro n
    have : (Submodule.mkQ (Ideal.span {p ^ n})) ∘ₗ (S n - e.constr W L) = 0 := by
      refine e.ext fun j => ?_
      exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton.2 (by simpa [e] using hL j n))
    intro z
    have := LinearMap.congr_fun this z
    exact Ideal.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 this)
  refine sub_eq_zero.1 (IsHausdorff.haus (inferInstance : IsHausdorff (Ideal.span {p}) W) _ fun n => (hmem _ _ _).2 ?_)
  rw [sub_zero, LinearMap.comp_apply, hS n x, ← sub_sub, ← neg_sub (S n (b x))]
  exact dvd_sub ((hdiv n _).neg_right) (dvd_mul_right _ _)

theorem red_exact_of_dual [Module.Free W B] [Module.Free W A] [IsDomain W] (hp : p ≠ 0)
    (hr : Function.Surjective (algebraMap W k)) (hker : ∀ w, algebraMap W k w = 0 ↔ p ∣ w)
    (a' : A' →ₗ[W] A) (a : A →ₗ[W] B) (b : B →ₗ[W] E) (haa : a ∘ₗ a' = 0)
    (hA : ∀ θ : A →ₗ[W] W, θ ∘ₗ a' = 0 → ∃ φ : B →ₗ[W] W, φ ∘ₗ a = θ)
    (hB : ∀ φ : B →ₗ[W] W, φ ∘ₗ a = 0 → ∃ ψ : E →ₗ[W] W, ψ ∘ₗ b = φ)
    (x : B) (hx : ∃ z, b x = p • z) : ∃ y z, x = a y + p • z := by
  by_cases h : (1 : k) ⊗ₜ[W] x ∈ LinearMap.range (a.baseChange k)
  · obtain ⟨y, hy⟩ := h
    obtain ⟨y, rfl⟩ := one_tmul_surjective hr y
    rw [LinearMap.baseChange_tmul] at hy
    obtain ⟨z, hz⟩ := (one_tmul_eq_zero hker (x - a y)).1 (by rw [TensorProduct.tmul_sub, hy, sub_self])
    exact ⟨y, z, by rw [← hz, add_sub_cancel]⟩
  exfalso
  obtain ⟨χ, hχx, hχ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (Algebra.linearMap W k)
    ((χ.restrictScalars W) ∘ₗ TensorProduct.mk W k B 1) hr
  have hφ' : ∀ y, algebraMap W k (φ y) = χ ((1 : k) ⊗ₜ y) := fun y => by simpa using LinearMap.congr_fun hφ y
  obtain ⟨θ, hθ⟩ := exists_div hp (φ ∘ₗ a) fun y => (hker _).1 (by
    rw [LinearMap.comp_apply, hφ', ← LinearMap.baseChange_tmul, ← Submodule.mem_bot k, ← hχ]
    exact Submodule.mem_map_of_mem ⟨_, rfl⟩)
  have hθ' : θ ∘ₗ a' = 0 := LinearMap.ext fun y => mul_left_cancel₀ hp (by
    have := LinearMap.congr_fun hθ (a' y)
    simp [show a (a' y) = 0 from LinearMap.congr_fun haa y] at this
    simpa [hp] using this)
  obtain ⟨φ₁, h1⟩ := hA θ hθ'
  obtain ⟨ψ, hψ⟩ := hB (φ - p • φ₁) (by rw [LinearMap.sub_comp, LinearMap.smul_comp, h1, hθ, sub_self])
  obtain ⟨z, hz⟩ := hx
  refine hχx ?_
  rw [← hφ', hker]
  have := LinearMap.congr_fun hψ x
  simp [hz] at this
  exact ⟨ψ z + φ₁ x, by rw [mul_add, this, sub_add_cancel]⟩

end ArtinAllFieldsProofs.LefschetzTraceInvariance
