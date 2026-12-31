import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinSoluble.L.Rep.SelmerComparison
open LinearMap TensorProduct Function Filter
section
variable {R M N E : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup E] [Module R E]

theorem eventually_lift (z : N ⊗[R] E) : ∀ᶠ s : Finset E in atTop, ∀ (M : Type) [AddCommGroup M] [Module R M] (π : M →ₗ[R] E),
    (∀ e ∈ s, ∃ m, π m = e) → ∃ w, π.lTensor N w = z := by
  induction z with
  | zero => exact .of_forall fun _ _ _ _ _ _ => ⟨0, map_zero _⟩
  | tmul a e => exact (eventually_ge_atTop {e}).mono fun s l _ _ _ π h => (h e (l (by simp))).elim fun m k => ⟨a ⊗ₜ m, by simp [k]⟩
  | add x y a b => exact (a.and b).mono fun s k _ _ _ π h => (range (π.lTensor N)).add_mem (k.1 _ π h) (k.2 _ π h)

theorem eventually_eq [Module.Flat R N] (π : M →ₗ[R] E) (z z' : N ⊗[R] M) (h : π.lTensor N z = π.lTensor N z') :
    ∀ᶠ s : Finset M in atTop, ∀ (M' : Type) [AddCommGroup M'] [Module R M'] (ψ : M →ₗ[R] M'),
      (∀ r ∈ s, π r = 0 → ψ r = 0) → ψ.lTensor N z = ψ.lTensor N z' := by
  obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact N π.exact_subtype_ker_map (z - z')).1 (by simp [h])
  simp only [← eq_sub_iff_add_eq.1 hw, map_add, add_eq_right]
  clear hw
  induction w with
  | zero => simp
  | tmul a e => exact (eventually_ge_atTop {e.1}).mono fun s l _ _ _ ψ h => by simp [h e (l (by simp)) e.2]
  | add x y a b => exact (a.and b).mono fun s k _ _ _ ψ h => by simp [k.1 _ ψ h, k.2 _ ψ h]
end

variable (A ℭ : Type) {B C : Type} [CommRing A] [CommRing ℭ] [CommRing B] [CommRing C] [Algebra A B] [Algebra ℭ B] [Algebra B C]
  (I : ℕ → Ideal B) (f : (ℕ → B) →ₐ[B] C) (E : Type) [AddCommGroup E] [Module B E] [Module C E]

structure Tow where
  M : ℕ → Type
  [add : ∀ n, AddCommGroup (M n)]
  [modB : ∀ n, Module B (M n)]
  [modA : ∀ n, Module A (M n)]
  [modC : ∀ n, Module ℭ (M n)]
  [towA : ∀ n, IsScalarTower A B (M n)]
  [towC : ∀ n, IsScalarTower ℭ B (M n)]
  kills : ∀ n, ∀ a ∈ I n, ∀ x : M n, a • x = 0
  π : (∀ n, M n) →ₗ[B] E
  smul : ∀ (a : ℕ → B) m, π (a • m) = f a • π m

attribute [instance] Tow.add Tow.modA Tow.modB Tow.modC Tow.towA Tow.towC

instance : Inhabited (Tow A ℭ I f E) := ⟨{ M := fun _ => Unit, kills := by simp, π := 0, smul := by simp }⟩

variable {A ℭ I f E}

theorem exists_pi {M M' : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module B (M n)] [∀ n, AddCommGroup (M' n)] [∀ n, Module B (M' n)]
    (π : (∀ n, M n) →ₗ[B] E) (hπ : ∀ (a : ℕ → B) m, π (a • m) = f a • π m) (q : ∀ n, M n →ₗ[B] M' n) (hq : ∀ n, Surjective (q n))
    (h : ∀ m : ∀ n, M n, (∀ n, q n (m n) = 0) → π m = 0) :
    ∃ π' : (∀ n, M' n) →ₗ[B] E, (∀ m, π' (piMap q m) = π m) ∧ ∀ (a : ℕ → B) m, π' (a • m) = f a • π' m := by
  have s : Surjective (piMap q) := Surjective.piMap hq
  obtain ⟨π', e⟩ : ∃ π' : (∀ n, M' n) →ₗ[B] E, ∀ m, π' (piMap q m) = π m :=
    ⟨(ker (piMap q)).liftQ π (fun m k => h m (congrFun k)) ∘ₗ ((piMap q).quotKerEquivOfSurjective s).symm.toLinearMap,
      fun m => by rw [LinearMap.comp_apply, LinearEquiv.coe_coe, quotKerEquivOfSurjective_symm_apply]; rfl⟩
  exact ⟨π', e, fun a => s.forall.2 fun m => by
    rw [e, ← hπ, ← e]; exact congrArg _ (funext fun n => ((q n).map_smul _ _).symm)⟩

namespace Tow
variable (t : Tow A ℭ I f E)

theorem kill (s : Finset (∀ n, t.M n)) : ∃ (t' : Tow A ℭ I f E) (φ : ∀ n, t.M n →ₗ[B] t'.M n),
    t'.π ∘ₗ piMap φ = t.π ∧ ∀ r ∈ s, t.π r = 0 → piMap φ r = 0 := by
  classical
  let N n := Submodule.span B (.range fun r : {r : s // t.π r = 0} => r.1.1 n)
  obtain ⟨π, e, h⟩ := exists_pi t.π t.smul (fun n => (N n).mkQ) (fun n => (N n).mkQ_surjective) fun m h => by
    choose c hc using fun n => (Submodule.mem_span_range_iff_exists_fun B).1 ((Submodule.Quotient.mk_eq_zero _).1 (h n))
    rw [show m = ∑ r, (fun n => c n r) • r.1.1 from funext fun n => by simp [← hc], map_sum]
    exact Finset.sum_eq_zero fun r _ => by rw [t.smul, r.2, smul_zero]
  exact ⟨⟨fun n => t.M n ⧸ N n, fun n a ha => (N n).mkQ_surjective.forall.2 fun x => by rw [← map_smul, t.kills n a ha, map_zero], π, h⟩,
    fun n => (N n).mkQ, LinearMap.ext e,
    fun r hr z => funext fun n => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨⟨⟨r, hr⟩, z⟩, rfl⟩)⟩

theorem adjoin [IsScalarTower B C E] (hf : ∀ a, (∀ n, a n ∈ I n) → f a = 0) (s : Finset E) :
    ∃ (t' : Tow A ℭ I f E) (φ : ∀ n, t.M n →ₗ[B] t'.M n), t'.π ∘ₗ piMap φ = t.π ∧ ∀ e ∈ s, ∃ m, t'.π m = e := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨t, fun _ => .id, rfl, by simp⟩
  | insert x s _ ih =>
    obtain ⟨u, φ, hφ, hs⟩ := ih
    let ϖ : (∀ n, u.M n × B) →ₗ[B] E := u.π ∘ₗ piMap (fun _ => fst _ _ _) + f.toLinearMap.smulRight x ∘ₗ piMap fun _ => snd _ _ _
    have ap (m : ∀ n, u.M n) (b : ℕ → B) : ϖ (fun n => (m n, b n)) = u.π m + f b • x := rfl
    obtain ⟨π, e, h⟩ := exists_pi (f := f) ϖ (fun a m => (ap (a • fun n => (m n).1) (a * fun n => (m n).2)).trans (by
      rw [u.smul, map_mul, mul_smul, ← smul_add]; rfl)) (fun n => prodMap .id (Submodule.mkQ (I n)))
      (fun n => surjective_id.prodMap (Submodule.mkQ_surjective _)) fun m h => (ap (fun n => (m n).1) fun n => (m n).2).trans (by
        rw [show (fun n => (m n).1) = 0 from funext fun n => congr($(h n).1),
          hf (fun n => (m n).2) fun n => (Submodule.Quotient.mk_eq_zero _).1 congr($(h n).2)]; simp)
    have k m : π (piMap (fun n => inl B (u.M n) (B ⧸ I n)) m) = u.π m := ((e _).trans (ap m 0)).trans (by simp)
    exact ⟨⟨fun n => u.M n × B ⧸ I n, fun n a ha y => Prod.ext (u.kills n a ha _)
      (by simp [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem.2 ha]), π, h⟩, fun n => inl B (u.M n) (B ⧸ I n) ∘ₗ φ n,
      LinearMap.ext fun m => (k (piMap φ m)).trans congr($hφ m), (Finset.forall_mem_insert _ _ _).2
        ⟨⟨_, ((e _).trans (ap 0 1)).trans (by simp)⟩, fun y hy => (hs y hy).elim fun m hm => ⟨_, (k m).trans hm⟩⟩⟩

end Tow
end ArtinSoluble.L.Rep.SelmerComparison
