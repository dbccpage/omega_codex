import Gln.ArtinConjecture.AllFields.Chains.Homotopy
import Gln.ArtinConjecture.AllFields.Chains.TensorProduct
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta.FrameConstruction
open Ch
variable {R M N P Q : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

structure IsQuo {N : Type} [Zero N] (𝔟 : Ideal R) (f : M → N) : Prop where
  surj : Function.Surjective f
  ker : ∀ x, f x = 0 → x ∈ 𝔟 • (⊤ : Submodule R M)

variable [DifferentialGrading M] [DifferentialGrading N] [DifferentialGrading P] [DifferentialGrading Q] {e : ℤ}

variable (R) in
def Sim (f g : M → N) : Prop := ∃ h : M →ₗ[R] N, ∀ x, f x - g x = d (h x) + h (d x)

namespace Sim
variable {f g k f' g' : M → N}
theorem of (h : Htpy R e f g) : Sim R f g := h.imp fun _ h => h.2
theorem of_eq (h : ∀ x, f x = g x) : Sim R f g := ⟨0, by simp [h]⟩
theorem refl (f : M → N) : Sim R f f := of_eq fun _ => rfl
theorem congr (h : Sim R f g) (a : ∀ x, f' x = f x) (b : ∀ x, g' x = g x) : Sim R f' g' := by rwa [funext a, funext b]
theorem symm : Sim R f g → Sim R g f := fun ⟨h, e⟩ => ⟨-h, fun x => by rw [← neg_sub, e]; simp [add_comm]⟩
theorem trans : Sim R f g → Sim R g k → Sim R f k := fun ⟨h, e⟩ ⟨h', e'⟩ =>
  ⟨h + h', fun x => by rw [← sub_add_sub_cancel _ (g x), e, e']; simp; abel⟩
theorem add : Sim R f g → Sim R f' g' → Sim R (fun x => f x + f' x) fun x => g x + g' x := fun ⟨h, e⟩ ⟨h', e'⟩ =>
  ⟨h + h', fun x => by rw [add_sub_add_comm, e, e']; simp; abel⟩
theorem sum {ι : Type} (s : Finset ι) {f g : ι → M → N} (h : ∀ i, Sim R (f i) (g i)) : Sim R (fun x => ∑ i ∈ s, f i x) fun x => ∑ i ∈ s, g i x := by
  choose H e using h
  exact ⟨∑ i ∈ s, H i, fun x => by rw [← Finset.sum_sub_distrib]; simp only [e]; simp [Finset.sum_add_distrib]⟩
theorem left (h : Sim R f g) {F : N →ₗ[R] P} (hF : IsHom e F) : Sim R (fun x => F (f x)) fun x => F (g x) :=
  let ⟨h, e⟩ := h; ⟨F ∘ₗ h, fun x => by rw [← map_sub, e]; simp [hF.comm]⟩
theorem right (h : Sim R f g) {F : P →ₗ[R] M} (hF : IsHom e F) : Sim R (fun x => f (F x)) fun x => g (F x) :=
  let ⟨h, e⟩ := h; ⟨h ∘ₗ F, fun x => by rw [e]; simp [hF.comm]⟩
theorem smul (h : Sim R f g) (hM : IsDifferentialGraded R N) (a : R) : Sim R (fun x => a • f x) fun x => a • g x :=
  h.left (F := a • .id) (IsHom.id.smul hM a)

theorem flip {f : M →ₗ[R] N} {g : N →ₗ[R] M} {a : M →ₗ[R] M} {b : N →ₗ[R] N} {e₁ e₂ : ℤ} (h : Sim R (fun x => f (a x)) fun x => b (f x))
    (hg : IsHom e g) (ha : IsHom e₁ a) (hb : IsHom e₂ b) (l : Sim R (g ∘ f) id) (r : Sim R (f ∘ g) id) : Sim R (fun x => a (g x)) fun x => g (b x) :=
  (((l.right ha).symm.trans (h.left hg)).right hg).trans ((r.left hb).left hg)
end Sim

theorem hom_comp {e₁ e₂ : ℤ} {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hg : IsHom e₂ g) (hf : IsHom e₁ f) (h : e₁ + e₂ = e := by omega) : IsHom e (g ∘ₗ f) :=
  (hg.comp hf).cast h

theorem hom_prod {ι : Type} {e : ι → ℤ} {f : ι → Module.End R M} : ∀ {l : List ι}, (∀ i ∈ l, IsHom (-e i) (f i)) → IsHom (-(l.map e).sum) (l.map f).prod
  | [], _ => IsHom.id
  | i :: l, h => hom_comp (h i (by simp)) (hom_prod (l := l) fun j m => h j (by simp [m])) (by simp)

theorem Sim.prod {ι : Type} {e : ι → ℤ} {a : ι → Module.End R M} {b : ι → Module.End R N} {f : M → N} (ha : ∀ i, IsHom (-e i) (a i)) (hb : ∀ i, IsHom (-e i) (b i))
    (h : ∀ i, Sim R (fun x => f (a i x)) fun x => b i (f x)) : ∀ l : List ι, Sim R (fun x => f ((l.map a).prod x)) fun x => (l.map b).prod (f x)
  | [] => .refl _
  | i :: l => ((h i).right (hom_prod (l := l) fun j _ => ha j)).trans ((prod ha hb h l).left (hb i))

theorem exists_sign (h : IsDifferentialGraded R M) : ∃ s : Module.End R M, ∀ {n : ℕ} {x}, x ∈ DifferentialGrading.X n → s x = (-1 : ℤ) ^ n • x ∧ s (d x) = -((-1 : ℤ) ^ n • d x) := by
  obtain ⟨s, hs⟩ := h.exists_glue (N := M) fun n => (n.negOnePow : ℤ) • LinearMap.id
  refine ⟨s, fun {n x} m => ?_⟩
  rw [hs _ _ m, hs _ _ (h.d_mem m)]
  simp [Int.negOnePow_sub, Int.coe_negOnePow_natCast, -zsmul_eq_mul]

section
variable (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N)
include hM hN

theorem hom_map {R' M' N' : Type} [CommRing R'] [AddCommGroup M'] [Module R' M'] [AddCommGroup N'] [Module R' N'] [DifferentialGrading M'] [DifferentialGrading N'] {φ : R →+* R'}
    (hM' : IsDifferentialGraded R' M') (hN' : IsDifferentialGraded R' N') {f : M →ₛₗ[φ] M'} {g : N →ₛₗ[φ] N'} (hf : IsHom 0 f) (hg : IsHom e g) : IsHom e (TensorProduct.map f g) := by
  refine ⟨fun n x m => KunnethModels.X_le hM hN ((DifferentialGrading.X (n + e)).comap (TensorProduct.map f g).toAddMonoidHom)
    (fun i j h x a y b => KunnethModels.tmul_mem (hf.deg a) (hg.deg b) (by omega)) m, KunnethModels.ind₂ hM hN (fun i j x a y b => ?_) (by simp +contextual)⟩
  simp only [TensorProduct.map_tmul, d_tmul hM hN a, d_tmul hM' hN' (n := i) (hf.deg a), map_add, map_zsmul, hf.comm, hg.comm]

theorem hom_lTensor {g : Module.End R N} (hg : IsHom e g) : IsHom e (g.lTensor M) := hom_map hM hN hM hN (f := .id) IsHom.id hg

theorem hom_tmul {y : N} (m : y ∈ DifferentialGrading.X e) (c : d y = 0) : IsHom e ((TensorProduct.mk R M N).flip y) :=
  ⟨fun _ _ a => KunnethModels.tmul_mem a m rfl, KunnethModels.ind hM (fun n x a => by simp [d_tmul hM hN a, c]) fun x y a b => by simp only [map_add, a, b]⟩

theorem sim_map {f : Module.End R M} {g g' : Module.End R N} (hf : IsHom 0 f) (h : Sim R g g') : Sim R (TensorProduct.map f g) (TensorProduct.map f g') := by
  obtain ⟨h, e⟩ := h
  obtain ⟨s, hs⟩ := exists_sign hM
  refine ⟨TensorProduct.map (f ∘ₗ s) h, KunnethModels.ind₂ hM hN (fun i j x a y _ => ?_) fun x y a b => ?_⟩
  · rw [TensorProduct.map_tmul, TensorProduct.map_tmul, ← TensorProduct.tmul_sub, e]
    rcases neg_one_pow_eq_or ℤ i with k | k <;>
      simp [d_tmul hM hN a, d_tmul hM hN (n := i) (hf.deg a), hs a, k, hf.comm, TensorProduct.neg_tmul, TensorProduct.tmul_add] <;> abel
  · simp only [map_add]; rw [add_sub_add_comm, a, b]; abel

theorem exists_split (hP : IsDifferentialGraded R P) [Module.Projective R P] {i : M →ₗ[R] N} {π : N →ₗ[R] P} (hi : Deg 0 i) (hπ : Deg 0 π)
    (inj : Function.Injective i) (ex : Function.Exact i π) (su : Function.Surjective π) :
    ∃ (r : N →ₗ[R] M) (s : P →ₗ[R] N), Deg 0 r ∧ Deg 0 s ∧ (∀ x, r (i x) = x) ∧ (∀ x, π (s x) = x) ∧ ∀ x, i (r x) + s (π x) = x := by
  obtain ⟨s₀, h₀⟩ := Module.projective_lifting_property π .id su
  obtain ⟨s, hs⟩ := hP.exists_glue fun n => hN.part n ∘ₗ s₀
  have ds : Deg 0 s := fun n x m => by rw [hs n x m, add_zero]; exact hN.part_mem _ _
  have ps : ∀ x, π (s x) = x := hP.induct (fun n x m => by
    rw [hs n x m, LinearMap.comp_apply, hπ.map_part hN hP, ← π.comp_apply s₀, h₀, add_zero]; exact hP.part_self m) (by simp +contextual)
  obtain ⟨r, hr⟩ : ∃ r : N →ₗ[R] M, ∀ x, i (r x) = x - s (π x) :=
    ⟨(LinearEquiv.ofInjective i inj).symm.toLinearMap ∘ₗ (LinearMap.id - s ∘ₗ π).codRestrict _ fun x => (ex _).1 (by simp [ps]), fun x => by simp; rfl⟩
  refine ⟨r, s, fun n x m => ?_, ds, fun x => inj (by simp [hr, ex.apply_apply_eq_zero]), ps, by simp [hr]⟩
  have : hM.part n (r x) = r x := inj (by
    rw [hi.map_part hM hN, hr, add_zero]; exact hN.part_self (sub_mem m (by simpa using ds (hπ m))))
  rw [← this, add_zero]; exact hM.part_mem _ _
end

end ArtinAllFields.Zeta.FrameConstruction
