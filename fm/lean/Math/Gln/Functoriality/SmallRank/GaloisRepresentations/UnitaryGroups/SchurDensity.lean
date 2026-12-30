import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D.SchurDensity
variable {L R : Type} [Field L] [IsAlgClosed L] [Ring R] [Algebra L R]

theorem schur {S : Type} [AddCommGroup S] [Module L S] [Module R S] [IsScalarTower L R S]
    [FiniteDimensional L S] [IsSimpleModule R S] (f : S →ₗ[R] S) : ∃ c : L, ∀ x, f x = c • x := by
  haveI : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.restrictScalars L)
  refine ⟨c, fun x => ?_⟩
  let g : S →ₗ[R] S := f - c • LinearMap.id
  have hg : LinearMap.ker g ≠ ⊥ := by
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    intro h
    have : v ∈ LinearMap.ker g := by
      simp only [g, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      have := hv.apply_eq_smul
      simp only [LinearMap.restrictScalars_apply] at this
      rw [this, sub_self]
    rw [h] at this; exact hv.2 ((Submodule.mem_bot R).1 this)
  have := (eq_bot_or_eq_top (LinearMap.ker g)).resolve_left hg
  have hx : x ∈ LinearMap.ker g := by rw [this]; trivial
  simpa [g, sub_eq_zero] using hx

theorem hom_zero {S A : Type} [AddCommGroup S] [Module R S] [IsSimpleModule R S]
    [AddCommGroup A] [Module R A] [IsSimpleModule R A] (hn : ¬ Nonempty (S ≃ₗ[R] A)) (φ : S →ₗ[R] A) :
    φ = 0 := by
  by_contra h
  exact hn ⟨LinearEquiv.ofBijective φ (LinearMap.bijective_of_ne_zero h)⟩

variable {S A : Type} [AddCommGroup S] [Module L S] [Module R S] [IsScalarTower L R S]
    [FiniteDimensional L S] [IsSimpleModule R S]
    [AddCommGroup A] [Module L A] [Module R A] [IsScalarTower L R A]
    [FiniteDimensional L A] [IsSimpleModule R A]

def bi (hn : ¬ Nonempty (S ≃ₗ[R] A)) (f : S →ₗ[L] S) (g : A →ₗ[L] A) :
    Module.End (Module.End R (S × A)) (S × A) where
  toFun m := (f m.1, g m.2)
  map_add' m m' := by simp
  map_smul' φ m := by
    have hn' : ¬ Nonempty (A ≃ₗ[R] S) := fun ⟨e⟩ => hn ⟨e.symm⟩
    obtain ⟨c1, h1⟩ := schur (L := L) ((LinearMap.fst R S A).comp (φ.comp (LinearMap.inl R S A)))
    obtain ⟨c2, h2⟩ := schur (L := L) ((LinearMap.snd R S A).comp (φ.comp (LinearMap.inr R S A)))
    have h3 := hom_zero hn ((LinearMap.snd R S A).comp (φ.comp (LinearMap.inl R S A)))
    have h4 := hom_zero hn' ((LinearMap.fst R S A).comp (φ.comp (LinearMap.inr R S A)))
    have key : ∀ x : S × A, φ x = (c1 • x.1, c2 • x.2) := fun x => by
      have e : x = (x.1, 0) + (0, x.2) := by simp
      have a1 := h1 x.1; have a2 := h2 x.2
      have a3 := LinearMap.congr_fun h3 x.1; have a4 := LinearMap.congr_fun h4 x.2
      simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, LinearMap.zero_apply] at a1 a2 a3 a4
      conv_lhs => rw [e, map_add]
      ext <;> simp [a1, a2, a3, a4]
    change (f (φ m).1, g (φ m).2) = φ (f m.1, g m.2)
    rw [key, key]
    simp

theorem density_two_nonisomorphic_simple (hn : ¬ Nonempty (S ≃ₗ[R] A)) (f : S →ₗ[L] S) (g : A →ₗ[L] A) :
    ∃ r : R, (∀ x : S, r • x = f x) ∧ ∀ y : A, r • y = g y := by
  haveI : IsSemisimpleModule R (S × A) := by
    have h1 : IsSemisimpleModule R (LinearMap.range (LinearMap.inl R S A)) := .range _
    have h2 : IsSemisimpleModule R (LinearMap.range (LinearMap.inr R S A)) := .range _
    have := IsSemisimpleModule.sup h1 h2
    rw [LinearMap.sup_range_inl_inr] at this
    exact IsSemisimpleModule.congr (Submodule.topEquiv (R := R) (M := S × A)).symm
  let b := Module.finBasis L (S × A)
  obtain ⟨r, hr⟩ := jacobson_density (bi hn f g) (Finset.univ.image b)
  have hall : ∀ m : S × A, bi hn f g m = r • m := by
    let F₁ : (S × A) →ₗ[L] (S × A) := LinearMap.prodMap f g
    let F₂ : (S × A) →ₗ[L] (S × A) := DistribSMul.toLinearMap L (S × A) r
    have : F₁ = F₂ := b.ext fun i => by
      have := hr (b i) (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      simpa [F₁, F₂, bi, DistribSMul.toLinearMap] using this
    intro m
    have := LinearMap.congr_fun this m
    simpa [F₁, F₂, bi, DistribSMul.toLinearMap] using this
  refine ⟨r, fun x => ?_, fun y => ?_⟩
  · have := hall (x, 0)
    simp only [bi, LinearMap.coe_mk, AddHom.coe_mk, map_zero] at this
    exact (congrArg Prod.fst this).symm
  · have := hall (0, y)
    simp only [bi, LinearMap.coe_mk, AddHom.coe_mk, map_zero] at this
    exact (congrArg Prod.snd this).symm

theorem burnside_exists_smul_eq (g : A →ₗ[L] A) : ∃ r : R, ∀ y : A, r • y = g y := by
  let F : Module.End (Module.End R A) A :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun φ m => by
        obtain ⟨c, h⟩ := schur (L := L) φ
        change g (φ m) = φ (g m)
        rw [h, h, map_smul] }
  let b := Module.finBasis L A
  obtain ⟨r, hr⟩ := jacobson_density F (Finset.univ.image b)
  let F₂ : A →ₗ[L] A := DistribSMul.toLinearMap L A r
  have : g = F₂ := b.ext fun i => by
    have := hr (b i) (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    simpa [F, F₂, DistribSMul.toLinearMap] using this
  exact ⟨r, fun y => by simpa [F₂, DistribSMul.toLinearMap] using (LinearMap.congr_fun this y).symm⟩

end UnitarySimilitudeShimura.D.SchurDensity
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D.SchurDensity
variable {L R : Type} [Field L] [IsAlgClosed L] [Ring R] [Algebra L R]
variable (A₀ : Type) [AddCommGroup A₀] [Module L A₀] [Module R A₀] [IsScalarTower L R A₀]
    [FiniteDimensional L A₀] [IsSimpleModule R A₀]

def Chain {V : Type} [AddCommGroup V] [Module R V] (m : ℕ) (M : ℕ → Submodule R V) (x : R) : Prop :=
  M 0 = ⊥ ∧ M m = ⊤ ∧ (∀ k, M k ≤ M (k + 1)) ∧ (∀ a : A₀, x • a = a) ∧
    ∀ k < m, (∀ v ∈ M (k + 1), x • v ∈ M k) ∨
      (∀ X : R, (∀ a : A₀, X • a = 0) → ∀ v ∈ M (k + 1), X • v ∈ M k)

theorem chain_aux (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module L V] [Module R V] [IsScalarTower L R V]
    [FiniteDimensional L V], Module.finrank L V = n →
    ∃ (m : ℕ) (M : ℕ → Submodule R V) (x : R), Chain A₀ m M x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ _ _ hn
  by_cases hV : Subsingleton V
  · refine ⟨0, fun _ => ⊥, 1, rfl, Subsingleton.elim _ _, fun _ => le_rfl, fun a => one_smul _ _,
      fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  rw [not_subsingleton_iff_nontrivial] at hV
  haveI : Module.Finite R V := Module.Finite.of_restrictScalars_finite L R V
  obtain ⟨c, hc, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R V)).resolve_left bot_ne_top
  haveI : IsSimpleModule R (V ⧸ c) := isSimpleModule_iff_isCoatom.2 hc
  haveI : FiniteDimensional L (V ⧸ c) :=
    Module.Finite.of_surjective (c.mkQ.restrictScalars L) (Submodule.mkQ_surjective c)
  haveI : FiniteDimensional L c :=
    Module.Finite.of_injective (c.subtype.restrictScalars L) Subtype.val_injective
  have hlt : Module.finrank L c < n := by
    rw [← hn]
    have : c.restrictScalars L < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => hc.1 ?_
      rw [← Submodule.restrictScalars_eq_top_iff L R V]; exact h
    exact Submodule.finrank_lt (lt_top_iff_ne_top.1 this)
  obtain ⟨m', M', x', h0, htop, hmono, hx', hch⟩ := ih _ hlt c rfl
  let M : ℕ → Submodule R V := fun k => if k ≤ m' then (M' k).map c.subtype else ⊤
  have hM : ∀ k ≤ m', M k = (M' k).map c.subtype := fun k hk => if_pos hk
  have hMm : M (m' + 1) = ⊤ := if_neg (by omega)
  have hMc : M m' = c := by rw [hM m' le_rfl, htop, Submodule.map_top, Submodule.range_subtype]
  have mono : ∀ k, M k ≤ M (k + 1) := fun k => by
    rcases lt_trichotomy k m' with h | h | h
    · rw [hM k h.le, hM (k + 1) h]; exact Submodule.map_mono (hmono k)
    · rw [h, hMm]; exact le_top
    · simp only [M, if_neg (show ¬ k ≤ m' by omega), if_neg (show ¬ k + 1 ≤ m' by omega), le_refl]
  have tr1 : ∀ y : R, ∀ k < m', (∀ v ∈ M' (k + 1), x' • v ∈ M' k) →
      ∀ v ∈ M (k + 1), (x' * y) • v ∈ M k := by
    intro y k hk h v hv
    rw [hM (k + 1) hk] at hv; rw [hM k hk.le]
    obtain ⟨v', hv', rfl⟩ := hv
    refine ⟨x' • y • v', h _ ((M' (k + 1)).smul_mem y hv'), ?_⟩
    simp [mul_smul]
  have tr2 : ∀ k < m', (∀ X : R, (∀ a : A₀, X • a = 0) → ∀ v ∈ M' (k + 1), X • v ∈ M' k) →
      (∀ X : R, (∀ a : A₀, X • a = 0) → ∀ v ∈ M (k + 1), X • v ∈ M k) := by
    intro k hk h X hX v hv
    rw [hM (k + 1) hk] at hv; rw [hM k hk.le]
    obtain ⟨v', hv', rfl⟩ := hv
    exact ⟨X • v', h X hX _ hv', rfl⟩
  by_cases hiso : Nonempty ((V ⧸ c) ≃ₗ[R] A₀)
  · obtain ⟨e⟩ := hiso
    refine ⟨m' + 1, M, x', by rw [hM 0 (Nat.zero_le _), h0, Submodule.map_bot], hMm, mono, hx', fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rcases hch k hk with h | h
      · left; have := tr1 1 k hk h
        intro v hv; simpa using this v hv
      · exact Or.inr (tr2 k hk h)
    · right; intro X hX v _
      rw [hMc, ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
      have : X • e (Submodule.Quotient.mk v) = 0 := hX _
      rw [← e.map_smul] at this
      exact e.map_eq_zero_iff.1 this
  · obtain ⟨xs, h1, h2⟩ := density_two_nonisomorphic_simple (L := L) hiso 0 LinearMap.id
    have hxs : ∀ v ∈ (⊤ : Submodule R V), xs • v ∈ c := fun v _ => by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, h1]; rfl
    refine ⟨m' + 1, M, x' * xs, by rw [hM 0 (Nat.zero_le _), h0, Submodule.map_bot], hMm, mono,
      fun a => by rw [mul_smul, h2, LinearMap.id_apply, hx'], fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rcases hch k hk with h | h
      · exact Or.inl (tr1 xs k hk h)
      · exact Or.inr (tr2 k hk h)
    · left; intro v _
      rw [hMc, mul_smul]
      exact c.smul_mem x' (hxs v trivial)

theorem chain (V : Type) [AddCommGroup V] [Module L V] [Module R V] [IsScalarTower L R V]
    [FiniteDimensional L V] : ∃ (m : ℕ) (M : ℕ → Submodule R V) (x : R), Chain A₀ m M x :=
  chain_aux (L := L) A₀ _ V rfl

end UnitarySimilitudeShimura.D.SchurDensity
end
end
section
open scoped Classical
open Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D.SchurDensity
variable {L : Type} [Field L]

theorem exists_idempotent_aeval_of_eval_eq_one {V : Type} [AddCommGroup V] [Module L V] [FiniteDimensional L V] (T : Module.End L V)
    {μ : L} (hμ : μ ≠ 0) :
    ∃ p : L[X], p.eval 0 = 0 ∧ p.eval μ = 1 ∧ aeval T p * aeval T p = aeval T p := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd T.charpoly
    (LinearMap.charpoly_monic T).ne_zero μ
  set a := T.charpoly.rootMultiplicity μ
  have h1 : IsCoprime ((X - C μ) ^ (a + 1)) (X * q) := by
    apply IsCoprime.pow_left
    apply IsCoprime.mul_right
    · refine ⟨-C μ⁻¹, C μ⁻¹, ?_⟩
      have : C μ⁻¹ * C μ = (1 : L[X]) := by rw [← C_mul, inv_mul_cancel₀ hμ, C_1]
      linear_combination this
    · exact (Polynomial.irreducible_X_sub_C μ).coprime_iff_not_dvd.2 hnd
  obtain ⟨u, v, huv⟩ := h1
  refine ⟨v * (X * q), by simp, ?_, ?_⟩
  · have := congrArg (eval μ) huv
    simpa using this
  · have e : v * (X * q) * (v * (X * q)) - v * (X * q) = (-(u * v * X * (X - C μ))) * T.charpoly := by
      rw [hq]; linear_combination (v * (X * q)) * huv
    have := congrArg (aeval T) e
    rw [map_mul, LinearMap.aeval_self_charpoly, mul_zero, map_sub, map_mul, sub_eq_zero] at this
    exact this

variable {R : Type} [Ring R] [Algebra L R]

theorem push (a b : R) (q : L[X]) : aeval (a * b) q * a = a * aeval (b * a) q := by
  induction q using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p p' h h' => simp [add_mul, mul_add, h, h']
  | monomial n c h =>
    have e : (C c * X ^ (n + 1) : L[X]) = C c * X ^ n * X := by ring
    rw [e, map_mul (aeval (a * b)) (C c * X ^ n) X, aeval_X, map_mul (aeval (b * a)) (C c * X ^ n) X, aeval_X]
    calc aeval (a * b) (C c * X ^ n) * (a * b) * a = (aeval (a * b) (C c * X ^ n) * a) * (b * a) := by
          simp only [mul_assoc]
      _ = a * (aeval (b * a) (C c * X ^ n) * (b * a)) := by rw [h, mul_assoc]

theorem aeval_idem {A : Type} [Ring A] [Algebra L A] {π : A} (hπ : π * π = π) (c : L) (p : L[X]) :
    aeval (c • π) p = p.eval 0 • (1 - π) + p.eval c • π := by
  induction p using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one, smul_sub]
  | add p p' h h' => simp only [map_add, h, h', eval_add, add_smul]; abel
  | monomial n a h =>
    rw [show (C a * X ^ (n + 1) : L[X]) = C a * X ^ n * X by ring, map_mul, aeval_X, h]
    simp only [eval_mul, eval_C, eval_pow, eval_X, mul_zero, zero_smul,
      zero_add, add_mul, smul_mul_smul_comm, sub_mul, one_mul, hπ, sub_self, smul_zero]

end UnitarySimilitudeShimura.D.SchurDensity
end
end
section
open scoped Classical
open Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D.SchurDensity
variable {L R : Type} [Field L] [IsAlgClosed L] [Ring R] [Algebra L R]

theorem act_aeval {M : Type} [AddCommGroup M] [Module L M] [Module R M] [IsScalarTower L R M]
    (r : R) (q : L[X]) (m : M) : aeval r q • m = aeval (Algebra.lsmul L L M r) q m := by
  rw [Polynomial.aeval_algHom_apply]; rfl

variable (A₀ : Type) [AddCommGroup A₀] [Module L A₀] [Module R A₀] [IsScalarTower L R A₀]
    [FiniteDimensional L A₀] [IsSimpleModule R A₀]

theorem exists_smul_eq_self_and_smul_eq_zero {J : Type} [Fintype J] (Aj : J → Type) [∀ j, AddCommGroup (Aj j)] [∀ j, Module L (Aj j)]
    [∀ j, Module R (Aj j)] [∀ j, IsScalarTower L R (Aj j)] [∀ j, FiniteDimensional L (Aj j)]
    [∀ j, IsSimpleModule R (Aj j)] (hJ : ∀ j, ¬ Nonempty (Aj j ≃ₗ[R] A₀)) :
    ∃ x : R, (∀ a : A₀, x • a = a) ∧ ∀ j (a : Aj j), x • a = 0 := by
  suffices ∀ s : Finset J, ∃ x : R, (∀ a : A₀, x • a = a) ∧ ∀ j ∈ s, ∀ a : Aj j, x • a = 0 by
    obtain ⟨x, h1, h2⟩ := this Finset.univ
    exact ⟨x, h1, fun j => h2 j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun a => one_smul _ _, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert j s _ ih =>
    obtain ⟨x, h1, h2⟩ := ih
    obtain ⟨xj, k1, k2⟩ := density_two_nonisomorphic_simple (L := L) (hJ j) 0 LinearMap.id
    refine ⟨x * xj, fun a => by rw [mul_smul, k2, LinearMap.id_apply, h1], fun i hi a => ?_⟩
    rw [mul_smul]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [k1, LinearMap.zero_apply, smul_zero]
    · exact h2 i hi _

end UnitarySimilitudeShimura.D.SchurDensity
end
end
section
open scoped Classical
open Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D.SchurDensity
variable {L R : Type} [Field L] [IsAlgClosed L] [Ring R] [Algebra L R]
variable (A₀ : Type) [AddCommGroup A₀] [Module L A₀] [Module R A₀] [IsScalarTower L R A₀]
    [FiniteDimensional L A₀] [IsSimpleModule R A₀]

theorem idem (V : Type) [AddCommGroup V] [Module L V] [Module R V] [IsScalarTower L R V]
    [FiniteDimensional L V] {J : Type} [Fintype J] (Aj : J → Type) [∀ j, AddCommGroup (Aj j)]
    [∀ j, Module L (Aj j)] [∀ j, Module R (Aj j)] [∀ j, IsScalarTower L R (Aj j)]
    [∀ j, FiniteDimensional L (Aj j)] [∀ j, IsSimpleModule R (Aj j)]
    (hJ : ∀ j, ¬ Nonempty (Aj j ≃ₗ[R] A₀)) (d : R) {μ₁ : L} (hμ : μ₁ ≠ 0)
    (hd : ∀ a : A₀, d • a = μ₁ • a) {y₁ : A₀} (hy : y₁ ≠ 0) :
    ∃ z : R, (∀ v : V, (d * z * d) • (d * z * d) • v = (d * z * d) • v) ∧
      (∀ a : A₀, ∃ c : L, (d * z * d) • a = c • y₁) ∧ (d * z * d) • y₁ = y₁ ∧
      (∀ j (a : Aj j), (d * z * d) • a = 0) ∧
      ∀ (X : R) (lam : L), (∀ a : A₀, X • a = lam • a) →
        ∃ m : ℕ, ∀ v : V, ((d * z * d) * X * (d * z * d) - lam • (d * z * d)) ^ m • v = 0 := by
  obtain ⟨xA, hxA, hxA'⟩ := exists_smul_eq_self_and_smul_eq_zero (L := L) (R := R) A₀ Aj hJ
  obtain ⟨m, M, xc, h0, htop, hmono, hxc, hch⟩ := chain (L := L) (R := R) A₀ V
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual L A₀, φ y₁ ≠ 0 := by
    by_contra h; push Not at h; exact hy ((Module.forall_dual_apply_eq_zero_iff L y₁).1 h)
  let ℓ : Module.Dual L A₀ := (φ y₁)⁻¹ • φ
  have hℓ : ℓ y₁ = 1 := by simp [ℓ, hφ]
  let π : Module.End L A₀ := ℓ.smulRight y₁
  have hπ : ∀ a, π a = ℓ a • y₁ := fun a => rfl
  have hππ : π * π = π := LinearMap.ext fun a => by simp [hπ, hℓ]
  obtain ⟨y, hy'⟩ := burnside_exists_smul_eq (R := R) π
  let e : R := xc * xA * y
  have he0 : ∀ a : A₀, e • a = π a := fun a => by simp only [e, mul_smul, hy', hxA, hxc]
  have heJ : ∀ j (a : Aj j), e • a = 0 := fun j a => by simp only [e, mul_smul, hxA', smul_zero]
  have heM : ∀ k < m, (∀ v ∈ M (k + 1), xc • v ∈ M k) → ∀ v ∈ M (k + 1), e • v ∈ M k :=
    fun k _ h v hv => by
      simp only [e, mul_smul]
      exact h _ ((M (k + 1)).smul_mem xA ((M (k + 1)).smul_mem y hv))
  let s : R := d * e * d
  have hμ2 : μ₁ * μ₁ ≠ 0 := mul_ne_zero hμ hμ
  obtain ⟨p, p0, pμ, pid⟩ := exists_idempotent_aeval_of_eval_eq_one (Algebra.lsmul L L V s) hμ2
  obtain ⟨p', hp'⟩ := (X_dvd_iff (f := p)).2 (by rw [coeff_zero_eq_eval_zero]; exact p0)
  refine ⟨aeval (e * d * d) p' * e, ?_⟩
  obtain ⟨E, hE⟩ : ∃ E, E = d * (aeval (e * d * d) p' * e) * d := ⟨_, rfl⟩
  rw [← hE]
  have key : E = aeval s p' * s := by
    have h := push d (e * d) p'
    have hs : d * (e * d) = s := by simp only [s, mul_assoc]
    rw [hs] at h
    calc E = d * aeval (e * d * d) p' * e * d := by simp only [hE, mul_assoc]
      _ = aeval s p' * d * e * d := by rw [← h]
      _ = aeval s p' * s := by simp only [s, mul_assoc]
  have key2 : E = aeval s p := by
    rw [key, hp', mul_comm, map_mul, aeval_X]
  have hsA : Algebra.lsmul L L A₀ s = (μ₁ * μ₁) • π := LinearMap.ext fun a => by
    change (d * e * d) • a = (μ₁ * μ₁) • π a
    rw [mul_smul, mul_smul, hd a, smul_comm e μ₁ a, he0, smul_comm d μ₁ (π a), hd, mul_smul]
  have hEA : ∀ a : A₀, E • a = π a := fun a => by
    rw [key2, act_aeval, hsA, aeval_idem hππ, p0, pμ, zero_smul, zero_add, one_smul]
  have hEJ : ∀ j (a : Aj j), E • a = 0 := fun j a => by
    have : Algebra.lsmul L L (Aj j) s = (1 : L) • (0 : Module.End L (Aj j)) := LinearMap.ext fun b => by
      simp [s, heJ]
    rw [key2, act_aeval, this, aeval_idem (mul_zero 0), p0]; simp
  have hEM : ∀ k < m, (∀ v ∈ M (k + 1), xc • v ∈ M k) → ∀ v ∈ M (k + 1), E • v ∈ M k :=
    fun k hk h v hv => by
      rw [key, mul_smul]
      refine (M k).smul_mem _ ?_
      simp only [s, mul_smul]
      exact (M k).smul_mem d (heM k hk h _ ((M (k + 1)).smul_mem d hv))
  refine ⟨fun v => ?_, fun a => ⟨ℓ a, by rw [hEA, hπ]⟩, by rw [hEA, hπ, hℓ, one_smul], hEJ, ?_⟩
  · rw [key2, act_aeval, act_aeval, ← Module.End.mul_apply, pid]
  · intro Xr lam hX
    set Y := E * Xr * E - lam • E
    have hY : ∀ k < m, ∀ v ∈ M (k + 1), Y • v ∈ M k := by
      intro k hk v hv
      rcases hch k hk with h | h
      · have h1 := hEM k hk h v hv
        simp only [Y, sub_smul, mul_smul, smul_assoc]
        exact (M k).sub_mem ((M k).smul_mem E ((M k).smul_mem Xr h1)) ((M k).smul_of_tower_mem lam h1)
      · refine h Y (fun a => ?_) v hv
        simp only [Y, sub_smul, mul_smul, smul_assoc, hEA, hX, map_smul]
        rw [← Module.End.mul_apply π π, hππ, sub_self]
    have : ∀ j ≤ m, ∀ v : V, Y ^ j • v ∈ M (m - j) := by
      intro j hj
      induction j with
      | zero => intro v; rw [pow_zero, one_smul, Nat.sub_zero, htop]; trivial
      | succ j ih =>
        intro v
        rw [pow_succ', mul_smul]
        have := hY (m - (j + 1)) (by omega) _ (by
          rw [show m - (j + 1) + 1 = m - j by omega]; exact ih (by omega) v)
        exact this
    exact ⟨m, fun v => by simpa [h0] using this m le_rfl v⟩

end UnitarySimilitudeShimura.D.SchurDensity
end
end
section
open scoped Classical Matrix
open Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitarySimilitudeShimura.D.SchurDensity

theorem psum_eq {K : Type} [Field K] [CharZero K] {s t : Multiset K} (hs : (0 : K) ∉ s) (ht : (0 : K) ∉ t)
    (r₀ : ℕ) (h : ∀ r, r₀ ≤ r → (s.map (· ^ r)).sum = (t.map (· ^ r)).sum) : s = t := by
  let T := (s + t).toFinset
  let n := T.card
  let e : Fin n ≃ T := T.equivFin.symm
  let x : Fin n → K := fun i => (e i : K)
  have hx : Function.Injective x := fun i j hij => e.injective (Subtype.ext hij)
  have hsum : ∀ u : Multiset K, u ≤ s + t → ∀ r, (u.map (· ^ r)).sum = ∑ i, (u.count (x i) : K) * x i ^ r := by
    intro u hu r
    rw [Finset.sum_multiset_map_count]
    have hsub : u.toFinset ⊆ T := Multiset.toFinset_subset.2 (Multiset.subset_of_le hu)
    rw [Finset.sum_subset hsub fun y _ hy => by
      rw [Multiset.count_eq_zero.2 (fun h => hy (Multiset.mem_toFinset.2 h)), zero_smul]]
    rw [← Finset.sum_coe_sort T, ← e.sum_comp]
    simp [nsmul_eq_mul, x]
  let a : Fin n → K := fun i => ((s.count (x i) : K) - t.count (x i)) * x i ^ r₀
  have ha : a = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero (M := (Matrix.vandermonde x)ᵀ) ?_ ?_
    · rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.2 hx
    · funext k
      have e1 := hsum s le_self_add (r₀ + k)
      have e2 := hsum t le_add_self (r₀ + k)
      have := h (r₀ + k) (by omega)
      rw [e1, e2] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, a, Pi.zero_apply]
      rw [← sub_eq_zero.2 this, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
  have hc : ∀ i, s.count (x i) = t.count (x i) := fun i => by
    have hi := congrFun ha i
    have hxi : x i ≠ 0 := fun h0 => by
      have := Multiset.mem_toFinset.1 (e i).2
      rcases Multiset.mem_add.1 this with h1 | h1
      · exact hs (h0 ▸ h1)
      · exact ht (h0 ▸ h1)
    simp only [a, Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff', hxi, false_and, or_false, sub_eq_zero] at hi
    exact_mod_cast hi
  ext y
  by_cases hy : y ∈ T
  · have := hc (e.symm ⟨y, hy⟩)
    simpa [x] using this
  · have h1 : y ∉ s := fun h => hy (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inl h)))
    have h2 : y ∉ t := fun h => hy (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inr h)))
    rw [Multiset.count_eq_zero.2 h1, Multiset.count_eq_zero.2 h2]

theorem charpoly_eq_prod_of_trace_pow {L : Type} [Field L] [IsAlgClosed L] [CharZero L] {n N : ℕ}
    (A : Matrix (Fin n) (Fin n) L) (hA : A.det ≠ 0) (β : Fin N → L) (hβ : ∀ i, β i ≠ 0) (r₀ : ℕ)
    (h : ∀ r, r₀ ≤ r → (A ^ r).trace = ∑ i, β i ^ r) :
    n = N ∧ A.charpoly = ∏ i, (X - C (β i)) := by
  have hM : A.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol A.charpoly.roots :=
    (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  have htr : ∀ r, (A ^ r).trace = (A.charpoly.roots.map (· ^ r)).sum := fun r => by
    rw [Matrix.trace_eq_sum_roots_charpoly, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ hM, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol,
      Polynomial.roots_multiset_prod_X_sub_C]
  have h0 : (0 : L) ∉ A.charpoly.roots := fun h0 => by
    have := AutomorphicRepresentationsGL.GaloisRepresentationBasics.det_aeval hM X
    rw [aeval_X] at this
    rw [this] at hA
    exact hA (Multiset.prod_eq_zero (by simpa using h0))
  have hβ0 : (0 : L) ∉ (Finset.univ.val.map β) := by
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, not_exists]
    exact fun i h => hβ i h
  have key := psum_eq h0 hβ0 r₀ fun r hr => by
    rw [← htr, h r hr, Multiset.map_map]; rfl
  have hc := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_card hM
  rw [key] at hc hM
  refine ⟨by simpa using hc.symm, ?_⟩
  rw [hM, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map]; rfl

theorem tr_idem {L V : Type} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (E G : Module.End L V) (hE : E * E = E) (hG : ∀ x ∈ LinearMap.range E, G x ∈ LinearMap.range E) :
    LinearMap.trace L V (E * G) = LinearMap.trace L _ (G.restrict hG) := by
  let W := LinearMap.range E
  let P : V →ₗ[L] W := E.codRestrict W fun x => LinearMap.mem_range_self E x
  have hEP : E * G = W.subtype ∘ₗ (P ∘ₗ G) := LinearMap.ext fun x => rfl
  rw [hEP, LinearMap.trace_comp_comm']
  congr 1
  refine LinearMap.ext fun w => Subtype.ext ?_
  obtain ⟨y, hy⟩ := hG w w.2
  change E (G w) = G w
  rw [← hy, ← Module.End.mul_apply, hE]

theorem trace_mul_mul_pow_eq_mul_trace_restrict {L V : Type} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (E D F : Module.End L V) (hE : E * E = E) (hEF : E * F = F * E) (hDF : D * F = F * D) (lam : L)
    (m : ℕ) (hY : (E * D * E - lam • E) ^ m = 0) (r : ℕ)
    (hW : ∀ x ∈ LinearMap.range E, (F ^ r) x ∈ LinearMap.range E) :
    LinearMap.trace L V (E * D * F ^ r) = lam * LinearMap.trace L _ ((F ^ r).restrict hW) := by
  have cE : Commute E (F ^ r) := (Commute.pow_right hEF r)
  have cD : Commute D (F ^ r) := (Commute.pow_right hDF r)
  set Y := E * D * E - lam • E
  have cY : Commute Y (F ^ r) := by
    simp only [Y]
    exact ((cE.mul_left cD).mul_left cE).sub_left (cE.smul_left lam)
  have e1 : LinearMap.trace L V (E * D * F ^ r) = LinearMap.trace L V (E * D * F ^ r * E) := by
    have h1 : E * D * F ^ r = E * D * F ^ r * E + E * D * F ^ r * (1 - E) := by noncomm_ring
    have h2 : LinearMap.trace L V (E * D * F ^ r * (1 - E)) = 0 := by
      rw [LinearMap.trace_mul_comm L (E * D * F ^ r) (1 - E)]
      have : (1 - E) * (E * D * F ^ r) = 0 := by
        rw [← mul_assoc, ← mul_assoc, sub_mul, one_mul, hE, sub_self, zero_mul, zero_mul]
      rw [this, map_zero]
    calc _ = LinearMap.trace L V (E * D * F ^ r * E + E * D * F ^ r * (1 - E)) := by rw [← h1]
      _ = _ := by rw [map_add, h2, add_zero]
  have e2 : E * D * F ^ r * E = Y * F ^ r + lam • (E * F ^ r) := by
    simp only [Y, sub_mul, smul_mul_assoc]
    rw [mul_assoc (E * D), ← cE.eq, ← mul_assoc]; abel
  have e3 : LinearMap.trace L V (Y * F ^ r) = 0 := by
    have : IsNilpotent (Y * F ^ r) := ⟨m, by rw [cY.mul_pow, hY, zero_mul]⟩
    exact (LinearMap.isNilpotent_trace_of_isNilpotent this).eq_zero
  rw [e1, e2, map_add, e3, zero_add, map_smul, tr_idem E (F ^ r) hE hW, smul_eq_mul]

end UnitarySimilitudeShimura.D.SchurDensity
end
end
section
open MvPolynomial Finset
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.IdempotentLifting₂
variable {K : Type} [Field K] [CharZero K]
def E (K : Type) [Field K] : ℕ → MvPolynomial ℕ K
  | 0 => 1
  | n + 1 => C ((n : K) + 1)⁻¹ * ∑ i : Fin (n + 1), (-1) ^ (n - i) * E K i * X (n - i + 1)
lemma E_rec (p : ℕ → K) (n : ℕ) : ((n : K) + 1) * eval p (E K (n + 1)) =
    ∑ i ∈ range (n + 1), (-1) ^ (n - i) * eval p (E K i) * p (n - i + 1) := by
  have : (n : K) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [E, map_mul, eval_C, ← mul_assoc, mul_inv_cancel₀ this, one_mul, map_sum, Finset.sum_range]
  simp
lemma E_psum {σ : Type} [Fintype σ] (x : σ → K) (n : ℕ) :
    eval (fun k => ∑ i, x i ^ k) (E K n) = eval x (esymm σ K n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [E]
    have h0 : (n : K) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    apply mul_left_cancel₀ h0
    have := congrArg (eval x) (mul_esymm_eq_sum σ K (n + 1))
    rw [map_mul, map_natCast, Nat.cast_succ] at this
    rw [this, E_rec, sum_filter, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ _ (n + 1)]
    simp only [lt_irrefl, if_false, add_zero, map_mul, map_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    obtain ⟨j, rfl⟩ : ∃ j, n = i + j := ⟨n - i, by omega⟩
    rw [if_pos hi, ih i hi, show i + j + 1 - i = j + 1 by omega, show i + j - i = j by omega]
    simp only [map_mul, map_pow, map_neg, map_one, psum, map_sum, eval_X]
    have : ((-1 : K) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    simp only [pow_succ, pow_add, ← mul_sum]
    linear_combination (-(-1) ^ j * eval x (esymm σ K i) * ∑ a, x a ^ j * x a) * this
lemma E_mat [IsAlgClosed K] {N : ℕ} (M : Matrix (Fin N) (Fin N) K) :
    eval (fun k => (M ^ k).trace) (E K (N + 1)) = 0 := by
  have h : M.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M.charpoly.roots :=
    (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic
  have hc := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_card h
  have : (fun k => (M ^ k).trace) = fun k => ∑ i : M.charpoly.roots.ToType, (i : K) ^ k := by
    funext k
    rw [Matrix.trace_eq_sum_roots_charpoly, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ h, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol,
      Polynomial.roots_multiset_prod_X_sub_C, ← Multiset.map_univ]
    rfl
  rw [this, E_psum, esymm, powersetCard_eq_empty.2 (by simp [hc])]; simp
lemma E_sq {p : ℕ → K} (h : ∀ k, p (k + 2) = 0) {N : ℕ} (h0 : eval p (E K (N + 1)) = 0) : p 1 = 0 := by
  by_contra hp
  have : ∀ n, eval p (E K n) ≠ 0 := fun n => by
    induction n with
    | zero => simp [E]
    | succ n ih =>
      intro e
      have := E_rec p n
      rw [e, mul_zero, sum_range_succ, sum_eq_zero fun i hi => by
        rw [show n - i + 1 = (n - i - 1) + 2 by have := mem_range.1 hi; omega, h, mul_zero]] at this
      simp [ih, hp] at this
  exact this _ h0
lemma E_idem {p : ℕ → K} {c : K} (h : ∀ k, p (k + 1) = c) {N : ℕ} (h0 : eval p (E K (N + 1)) = 0) :
    ∃ m : ℕ, c = m := by
  by_contra hp
  push Not at hp
  have r : ∀ n : ℕ, ((n : K) + 1) * eval p (E K (n + 1)) = (c - n) * eval p (E K n) := fun n => by
    rcases n with _ | n
    · rw [E_rec]; simp [h, mul_comm]
    have a := E_rec p n
    rw [E_rec, sum_range_succ, sum_congr rfl (g := fun i => -((-1) ^ (n - i) * eval p (E K i) * p (n - i + 1)))
      fun i hi => by
        rw [h, h, show n + 1 - i = n - i + 1 by have := mem_range.1 hi; omega]; ring, sum_neg_distrib, ← a]
    simp [h]; ring
  have : ∀ n, eval p (E K n) ≠ 0 := fun n => by
    induction n with
    | zero => simp [E]
    | succ n ih =>
      intro e
      have := r n
      rw [e, mul_zero] at this
      exact mul_ne_zero (sub_ne_zero.2 (hp n)) ih this.symm
  exact this _ h0
end UnitarySimilitudeShimura.IdempotentLifting₂
end
end
section
open MvPolynomial Finset Matrix
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.IdempotentLifting₂
variable {K : Type} [Field K] {B : Type} [Ring B] [Algebra K B]
lemma central {d : ℕ} [NeZero d] (τ : Matrix (Fin d) (Fin d) K →ₗ[K] K) (h : ∀ x y, τ (x * y) = τ (y * x))
    (x) : τ x = τ (single 0 0 1) * x.trace := by
  have : ∀ i j : Fin d, τ (single i j 1) = if i = j then τ (single 0 0 1) else 0 := fun i j => by
    have := h (single i 0 1) (single 0 j 1)
    rw [single_mul_single_same, mul_one] at this
    rw [this]
    split_ifs with e
    · subst e; simp
    · rw [single_mul_single_of_ne _ _ _ _ (Ne.symm e), map_zero]
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum]
  have e : ∀ i j, τ (single i j (x i j)) = x i j * τ (single i j 1) := fun i j => by
    rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  generalize τ (single 0 0 1) = c at this ⊢
  simp only [e, this]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, trace, Matrix.diag, mul_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _
lemma fd_of_gram (τ : B →ₗ[K] K) (nd : ∀ x, (∀ y, τ (x * y) = 0) → x = 0) {n : ℕ}
    (gr : ∀ x y : Fin n → B, (of fun i j => τ (x i * y j)).det = 0) : FiniteDimensional K B := by
  by_contra hf
  obtain ⟨x, hx⟩ : ∃ x : Fin n → B, LinearIndependent K x :=
    exists_linearIndependent_of_le_rank (R := K) (M := B) (n := n)
      ((Cardinal.natCast_lt_aleph0).le.trans (not_lt.1 fun h => hf (Module.rank_lt_aleph0_iff.1 h)))
  let f : B →ₗ[K] (Fin n → K) := LinearMap.pi fun i => τ ∘ₗ LinearMap.mulLeft K (x i)
  have sj : LinearMap.range f = ⊤ := by
    by_contra h
    obtain ⟨φ, h0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have := Fintype.linearIndependent_iff.1 hx (fun i => φ (Pi.single i 1)) (nd _ fun y => by
      have := hφ (LinearMap.mem_range_self f y)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
      rw [← this, sum_mul, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      congr 2
      ext j; simp [Pi.single_apply, eq_comm])
    exact h0 ((Pi.basisFun K (Fin n)).ext fun i => by simpa using this i)
  choose y hy using fun j => LinearMap.range_eq_top.1 sj (Pi.single j 1)
  have : (of fun i j => τ (x i * y j)) = 1 := by
    ext i j
    have := congrFun (hy j) i
    simpa [f, Pi.single_apply, one_apply] using this
  simpa [this] using gr x y
lemma coord [FiniteDimensional K B] (τ : B →ₗ[K] K) (nd : ∀ x, (∀ y, τ (x * y) = 0) → x = 0)
    {Γ : Type} (v : Γ → B) (hv : Submodule.span K (Set.range v) = ⊤) :
    ∃ (s : Type) (_ : Fintype s) (g : s → Γ) (C : s → B), ∀ x, x = ∑ i, τ (x * v (g i)) • C i := by
  obtain ⟨s, g, -, h1, h2⟩ := exists_linearIndependent' K v
  have : Finite s := h2.finite
  have := Fintype.ofFinite s
  let f : B →ₗ[K] (s → K) := LinearMap.pi fun i => τ ∘ₗ LinearMap.mulRight K (v (g i))
  obtain ⟨L, hL⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x hx => nd x fun y => by
    have : τ ∘ₗ LinearMap.mulLeft K x = 0 := LinearMap.ext_on_range (h1.trans hv) fun i => congrFun hx i
    exact LinearMap.congr_fun this y)
  refine ⟨s, this, g, fun i => L (Pi.single i 1), fun x => ?_⟩
  have := LinearMap.congr_fun hL x
  rw [LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ] at this
  refine this.symm.trans (sum_congr rfl fun i _ => ?_)
  congr 2
  ext j; simp [Pi.single_apply, eq_comm]
variable [CharZero K]
lemma isSemisimpleRing_of_nondegenerate_trace [FiniteDimensional K B] (τ : B →ₗ[K] K) (nd : ∀ x, (∀ y, τ (y * x) = 0) → x = 0) {N : ℕ}
    (nw : ∀ x : B, eval (fun k => τ (x ^ k)) (E K (N + 1)) = 0) : IsSemisimpleRing B := by
  have : IsArtinianRing B := IsArtinianRing.of_finite K B
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := B)
  generalize Ring.jacobson B = J at *
  have : ∀ n, J ^ (n + 1) = ⊥ → J = ⊥ := fun n => by
    induction n with
    | zero => intro h; rwa [zero_add, Submodule.pow_one] at h
    | succ n ih =>
      refine fun h => ih (eq_bot_iff.2 fun x hx => nd x fun y => ?_)
      have h1 := Ideal.mul_mem_left _ y hx
      have h2 := Ideal.mul_mem_mul h1 (Ideal.pow_le_self n.succ_ne_zero h1)
      rw [← Submodule.pow_succ, h, Ideal.mem_bot] at h2
      have := E_sq (p := fun k => τ ((y * x) ^ k)) (fun k => by simp [pow_succ, mul_assoc _ (y * x), h2]) (nw _)
      simpa using this
  exact this n (by rw [Submodule.pow_succ, hn]; simp)
lemma rep_of [IsAlgClosed K] [FiniteDimensional K B] [IsSemisimpleRing B] (τ : B →ₗ[K] K)
    (ce : ∀ x y, τ (x * y) = τ (y * x)) {N : ℕ} (h1 : τ 1 = N)
    (nw : ∀ x : B, eval (fun k => τ (x ^ k)) (E K (N + 1)) = 0) :
    ∃ φ : B →ₐ[K] Matrix (Fin N) (Fin N) K, ∀ x, (φ x).trace = τ x := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K B
  let σ : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K →ₗ[K] K := fun i =>
    τ ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.single K (fun i => Matrix (Fin (d i)) (Fin (d i)) K) i
  have hσ : ∀ i x, σ i x = τ (e.symm (Pi.single i x)) := fun _ _ => rfl
  have hc : ∀ i, ∃ m : ℕ, σ i (single 0 0 1) = m := fun i =>
    E_idem (p := fun k => τ (e.symm (Pi.single i (single 0 0 1)) ^ k)) (fun k => by
      have : IsIdempotentElem (e.symm (Pi.single i (single 0 0 1))) := by
        rw [IsIdempotentElem, ← map_mul, ← Pi.single_mul]; simp
      rw [this.pow_succ_eq, hσ]) (nw _)
  choose c hc using hc
  have ht : ∀ x, τ x = ∑ i, c i * (e x i).trace := fun x => by
    conv_lhs => rw [← e.symm_apply_apply x, ← univ_sum_single (e x)]
    simp only [map_sum, ← hσ]
    refine sum_congr rfl fun i _ => ?_
    rw [central (σ i) fun x y => by simp only [hσ, Pi.single_mul, map_mul]; exact ce _ _, hc]
  let ψ : B →+* Matrix (Σ p : Σ i, Fin (c i), Fin (d p.1)) (Σ p : Σ i, Fin (c i), Fin (d p.1)) K :=
    (blockDiagonal'RingHom (fun p : Σ i, Fin (c i) => Fin (d p.1)) K).comp
      (RingHom.pi fun p => (Pi.evalRingHom _ p.1).comp e.toRingEquiv.toRingHom)
  have hψ : ∀ x, ψ x = blockDiagonal' fun p : Σ i, Fin (c i) => e x p.1 := fun _ => rfl
  have tr : ∀ x, (ψ x).trace = τ x := fun x => by
    rw [hψ, trace_blockDiagonal', ht, Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => by
      rw [show ∑ _y : Fin (c i), (e x i).trace = _ from sum_const _]; simp
  have cd : Fintype.card (Σ p : Σ i, Fin (c i), Fin (d p.1)) = N := by
    have := tr 1
    rw [map_one, trace_one, h1] at this
    exact_mod_cast this
  let ψ' := AlgHom.mk' ψ fun (a : K) x => by rw [hψ, hψ, ← blockDiagonal'_smul, map_smul]; rfl
  refine ⟨(reindexAlgEquiv K K (Fintype.equivFinOfCardEq cd)).toAlgHom.comp ψ', fun x => ?_⟩
  rw [← tr]
  exact (Equiv.sum_comp (Fintype.equivFinOfCardEq cd).symm fun i => ψ x i i)
end UnitarySimilitudeShimura.IdempotentLifting₂
end
end
section
open MvPolynomial Finset Matrix
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.IdempotentLifting₂
section
variable {R Γ M : Type} [CommRing R] [Monoid Γ] [AddCommGroup M] [Module R M]
def lin (R : Type) [CommRing R] [Module R M] (t : Γ → M) : MonoidAlgebra R Γ →ₗ[R] M :=
  (MonoidAlgebra.basis Γ R).constr ℕ t
lemma lin_of (t : Γ → M) (g) : lin R t (MonoidAlgebra.of R Γ g) = t g :=
  (MonoidAlgebra.basis Γ R).constr_basis ℕ t g
lemma span_of : Submodule.span R (Set.range (MonoidAlgebra.of R Γ)) = ⊤ := (MonoidAlgebra.basis Γ R).span_eq
lemma eval_lin (t : Γ → R) (x) : eval t (lin R X x) = lin R t x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simp only [lin_of, eval_X]
  | add x y a b => simp only [map_add, a, b]
  | smul r x a => simp only [map_smul, smul_eval, a, smul_eq_mul]
lemma lin_tr {n : Type} [Fintype n] [DecidableEq n] (ρ : Γ →* Matrix n n R) (x) :
    lin R (fun g => (ρ g).trace) x = (MonoidAlgebra.lift R _ Γ ρ x).trace := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simp only [lin_of, MonoidAlgebra.lift_of]
  | add x y a b => simp only [map_add, a, b, trace_add]
  | smul r x a => simp only [map_smul, trace_smul, a]
lemma eval_bind {σ τ : Type} (t : τ → R) (f : σ → MvPolynomial τ R) (p) :
    eval t (bind₁ f p) = eval (fun i => eval t (f i)) p := by
  induction p using MvPolynomial.induction_on <;> simp [*]
end
variable {K : Type} [Field K]
lemma gram_zero {N : ℕ} (x y : Fin (N * N + 1) → Matrix (Fin N) (Fin N) K) :
    (of fun i j => (x i * y j).trace).det = 0 := by
  have : ¬ LinearIndependent K x := fun h => by
    have := h.fintype_card_le_finrank
    simp [Module.finrank_matrix] at this
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 this
  refine exists_vecMul_eq_zero_iff.1 ⟨c, fun e => hi (congrFun e i), funext fun j => ?_⟩
  have := congrArg (fun z => (z * y j).trace) hc
  simpa [sum_mul, trace_sum, vecMul, dotProduct] using this
theorem taylor [IsAlgClosed K] [CharZero K] {Γ : Type} [Monoid Γ] {N : ℕ} (T : Γ → K)
    (H : ∀ Q : MvPolynomial Γ K,
      (∀ ρ : Γ →* Matrix (Fin N) (Fin N) K, eval (fun g => (ρ g).trace) Q = 0) → eval T Q = 0) :
    ∃ ρ : Γ →* Matrix (Fin N) (Fin N) K, (∀ g, (ρ g).trace = T g) ∧
      (∀ V : Submodule K (Fin N → K), (∀ g, ∀ v ∈ V, ρ g *ᵥ v ∈ V) →
        ∃ V' : Submodule K (Fin N → K), (∀ g, ∀ v ∈ V', ρ g *ᵥ v ∈ V') ∧ IsCompl V V') ∧
      ∃ (s : Type) (_ : Fintype s) (g : s → Γ) (C : s → Matrix (Fin N) (Fin N) K),
        ∀ x, ρ x = ∑ i, T (x * g i) • C i := by
  let t := lin K T
  have ce : ∀ x y, t (x * y) = t (y * x) := fun x y => by
    have := H (lin K X (x * y) - lin K X (y * x)) fun ρ => by
      rw [map_sub, eval_lin, eval_lin, lin_tr, lin_tr, map_mul, map_mul, trace_mul_comm, sub_self]
    rwa [map_sub, eval_lin, eval_lin, sub_eq_zero] at this
  have h1 : t 1 = N := by
    have := H (lin K X 1 - C (N : K)) fun ρ => by
      rw [map_sub, eval_lin, lin_tr, map_one, eval_C]; simp
    rwa [map_sub, eval_lin, eval_C, sub_eq_zero] at this
  have gr : ∀ x y : Fin (N * N + 1) → MonoidAlgebra K Γ, (of fun i j => t (x i * y j)).det = 0 := fun x y => by
    have e : ∀ s : Γ → K, eval s (of fun i j => lin K X (x i * y j)).det =
        (of fun i j => lin K s (x i * y j)).det := fun s => by
      rw [RingHom.map_det]; congr 1; ext i j; exact eval_lin _ _
    rw [← e]
    refine H _ fun ρ => ?_
    simp only [e, lin_tr, map_mul]
    exact gram_zero _ _
  have nw : ∀ x, eval (fun k => t (x ^ k)) (E K (N + 1)) = 0 := fun x => by
    have := H (bind₁ (fun k => lin K X (x ^ k)) (E K (N + 1))) fun ρ => by
      simp only [eval_bind, eval_lin, lin_tr, map_pow]
      exact E_mat _
    simpa only [eval_bind, eval_lin] using this
  let I : Ideal (MonoidAlgebra K Γ) :=
    { carrier := {x | ∀ y, t (y * x) = 0}
      add_mem' := fun a b y => by rw [mul_add, map_add, a, b, add_zero]
      zero_mem' := fun y => by simp
      smul_mem' := fun c x a y => by rw [smul_eq_mul, ← mul_assoc, a] }
  have : I.IsTwoSided := ⟨fun b a y => by rw [← mul_assoc, ce, ← mul_assoc, a]⟩
  let π := Ideal.Quotient.mkₐ K I
  have sj : Function.Surjective π := Ideal.Quotient.mkₐ_surjective K I
  have ex : ∃ τ : (MonoidAlgebra K Γ ⧸ I) →ₗ[K] K, ∀ x, τ (π x) = t x := by
    obtain ⟨σ, hσ⟩ := π.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 sj)
    refine ⟨t ∘ₗ σ, fun x => ?_⟩
    have : σ (π x) - x ∈ I := Ideal.Quotient.eq.1 (LinearMap.congr_fun hσ (π x))
    simpa [sub_eq_zero] using this 1
  obtain ⟨τ, hτ⟩ := ex
  have nd : ∀ x, (∀ y, τ (y * x) = 0) → x = 0 := sj.forall.2 fun x h =>
    Ideal.Quotient.eq_zero_iff_mem.2 fun y => by rw [← hτ, map_mul, h]
  have ce' : ∀ x y, τ (x * y) = τ (y * x) := sj.forall₂.2 fun x y => by
    rw [← map_mul, ← map_mul, hτ, hτ, ce]
  have nd' : ∀ x, (∀ y, τ (x * y) = 0) → x = 0 := fun x h => nd x fun y => by rw [ce', h]
  have nw' : ∀ x, eval (fun k => τ (x ^ k)) (E K (N + 1)) = 0 := sj.forall.2 fun x => by
    simp only [← map_pow, hτ, nw]
  have := fd_of_gram τ nd' (n := N * N + 1) fun x y => by
    choose a ha using fun i => sj (x i)
    choose b hb using fun i => sj (y i)
    simp only [← ha, ← hb, ← map_mul, hτ, gr]
  have := isSemisimpleRing_of_nondegenerate_trace τ nd nw'
  obtain ⟨φ, hφ⟩ := rep_of τ ce' (by rw [← map_one π, hτ, h1]) nw'
  have sp : Submodule.span K (Set.range fun g => π (MonoidAlgebra.of K Γ g)) = ⊤ := by
    have := congrArg (Submodule.map π.toLinearMap) (span_of (R := K) (Γ := Γ))
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_eq_top.2 sj] at this
  obtain ⟨s, _, g, C, hC⟩ := coord τ nd' _ sp
  refine ⟨((φ.comp π : _ →ₐ[K] _) : _ →* _).comp (MonoidAlgebra.of K Γ), fun g => ?_, fun V hV => ?_,
    s, inferInstance, g, fun i => φ (C i), fun x => ?_⟩
  · exact (hφ _).trans ((hτ _).trans (lin_of _ _))
  · letI : Module (MonoidAlgebra K Γ ⧸ I) (Fin N → K) := Module.compHom _ φ.toRingHom
    have sm : ∀ (b : MonoidAlgebra K Γ ⧸ I) (v : Fin N → K), b • v = φ b *ᵥ v := fun _ _ => rfl
    let W : Submodule (MonoidAlgebra K Γ ⧸ I) (Fin N → K) :=
      { V.toAddSubmonoid with
        smul_mem' := fun b v hv => by
          rw [sm]
          have : b ∈ Submodule.span K (Set.range fun g => π (MonoidAlgebra.of K Γ g)) := sp ▸ trivial
          induction this using Submodule.span_induction with
          | mem x h => obtain ⟨g, rfl⟩ := h; exact hV g v hv
          | zero => simp
          | add x y _ _ a b => rw [map_add, add_mulVec]; exact V.add_mem a b
          | smul c x _ a => rw [map_smul, smul_mulVec]; exact V.smul_mem c a }
    obtain ⟨W', hW⟩ := exists_isCompl W
    refine ⟨{ W'.toAddSubmonoid with
      smul_mem' := fun c v hv => by
        have := W'.smul_mem (algebraMap K _ c) hv
        rw [sm, φ.commutes, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec] at this
        exact this }, fun g v hv => W'.smul_mem (π (MonoidAlgebra.of K Γ g)) hv, ?_, ?_⟩
    · exact Submodule.disjoint_def.2 fun v a b => Submodule.disjoint_def.1 hW.1 v a b
    · refine codisjoint_iff.2 (eq_top_iff.2 fun v _ => ?_)
      obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (hW.2.eq_top ▸ Submodule.mem_top : v ∈ W ⊔ W')
      exact Submodule.mem_sup.2 ⟨a, ha, b, hb, e⟩
  · have := congrArg φ (hC (π (MonoidAlgebra.of K Γ x)))
    simp only [map_sum, map_smul, ← map_mul, hτ, t, lin_of] at this
    exact this
end UnitarySimilitudeShimura.IdempotentLifting₂
end
end
