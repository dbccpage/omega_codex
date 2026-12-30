import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.AlexanderWhitney.Telescoping
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.AlexanderWhitneyInduction
open ArtinGalois.Z ArtinGalois.StokesWedgeAlexanderWhitney

section gen
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem dAt {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set E} (ho : IsOpen s) {f : E → G}
    (hf : ContDiffOn ℝ ∞ f s) {x : E} (hx : x ∈ s) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hx)

theorem good_add {n : ℕ} {s : Set E} (ho : IsOpen s) {f g : E → E [⋀^Fin n]→L[ℝ] W} (hf : Good s f)
    (hg : Good s g) : Good s (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, fun x hx => by
    rw [extDeriv_fun_add (dAt ho hf.1 hx) (dAt ho hg.1 hx), hf.2 x hx, hg.2 x hx, add_zero]⟩

theorem good_sub {n : ℕ} {s : Set E} (ho : IsOpen s) {f g : E → E [⋀^Fin n]→L[ℝ] W}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) (h : ∀ x ∈ s, extDeriv f x = extDeriv g x) :
    Good s (fun x => f x - g x) := by
  refine ⟨hf.sub hg, fun x hx => ?_⟩
  have e : (fun x => f x - g x) = f + (-1 : ℝ) • g := by funext y; simp [sub_eq_add_neg]
  rw [e, extDeriv_add (ω₂ := (-1 : ℝ) • g) (dAt ho hf hx) ((dAt ho hg hx).const_smul (-1 : ℝ)),
    extDeriv_smul, h x hx]
  simp
end gen

def TT {E V W F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : V →L[ℝ] W →L[ℝ] F) {q' r : ℕ}
    (Tr : (E → E [⋀^Fin q']→L[ℝ] V) → (E → E [⋀^Fin r]→L[ℝ] W) → (Fin (q' + r) → E) → F)
    (al : (E → E [⋀^Fin (r + 1)]→L[ℝ] W) → E → E → E [⋀^Fin r]→L[ℝ] W)
    (β : E → E [⋀^Fin q']→L[ℝ] V) (η : E → E [⋀^Fin (r + 1)]→L[ℝ] W) (z : Fin (q' + r + 1) → E) : F :=
  ((-1 : ℝ) ^ q') • (wedgeSimplexIntegral B β (al η (z 0)) z + Tr β (fun x => al η (z 1) x - al η (z 0) x) (z ∘ Fin.succ))

def P (q' q : ℕ) : Prop := ∀ (E V W F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (B : V →L[ℝ] W →L[ℝ] F) (s : Set E), IsOpen s → Convex ℝ s →
  ∃ T : (E → E [⋀^Fin q']→L[ℝ] V) → (E → E [⋀^Fin q]→L[ℝ] W) → (Fin (q' + q) → E) → F,
    (∀ β η z, Good s β → Good s η → (∀ i, z i ∈ s) → (∀ x ∈ convexHull ℝ (Set.range z), η x = 0) →
      T β η z = 0) ∧
    (∀ β β' η η' (A : E →L[ℝ] E) (Mv : V →L[ℝ] V) (Mw : W →L[ℝ] W), Good s β → Good s β' → Good s η →
      Good s η' → (∀ x ∈ s, A x ∈ s) → (∀ x ∈ s, ∀ v, β' (A x) (fun i => A (v i)) = Mv (β x v)) →
      (∀ x ∈ s, ∀ v, η' (A x) (fun i => A (v i)) = Mw (η x v)) → (∀ a b, B (Mv a) (Mw b) = B a b) →
      ∀ z, (∀ i, z i ∈ s) → T β' η' (fun i => A (z i)) = T β η z) ∧
    (q = 0 → ∀ β η z, T β η z = 0) ∧
    (∀ β η₁ η₂ z, Good s β → Good s η₁ → Good s η₂ → (∀ i, z i ∈ s) →
      T β (fun x => η₁ x + η₂ x) z = T β η₁ z + T β η₂ z) ∧
    ∀ β η, Good s β → Good s η → ∀ y : Fin (q' + q + 1) → E, (∀ i, y i ∈ s) →
      wedgeSimplexIntegral B β η y = ((-1 : ℝ) ^ (q' * q)) • genericCapTerm B β η y +
        ∑ k : Fin (q' + q + 1), ((-1 : ℝ) ^ k.val) • T β η (y ∘ k.succAbove)

theorem base (q' : ℕ) : P q' 0 := by
  intro E V W F _ _ _ _ _ _ _ _ _ _ _ _ B s ho hc
  refine ⟨fun _ _ _ => 0, fun _ _ _ _ _ _ _ => rfl, by intros; rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => by simp, ?_⟩
  intro β η hβ hη y hy
  simp only [mul_zero, pow_zero, one_smul, smul_zero, Finset.sum_const_zero, add_zero]
  have hc0 : ∀ t ∈ Setup.simp (q' + 0), η (associatedPoint y t) = η (y 0) := fun t ht =>
    const0 ho hc hη (gpt_mem_of_convex hc hy ht) (hy 0)
  have h1 : wedgeSimplexIntegral B β η y = ∫ t in Setup.simp q', B (β (associatedPoint y t) (fun i => y i.succ - y 0)) (η (y 0) 0) := by
    unfold wedgeSimplexIntegral
    refine setIntegral_congr_fun (simp_meas _) fun t ht => ?_
    rw [hc0 t ht, wedge_degree_zero_right]
    rfl
  have h2 := (B.flip (η (y 0) 0)).integral_comp_comm (intg hc hβ.1.continuousOn y hy (fun i => y i.succ - y 0))
  simp only [ContinuousLinearMap.flip_apply] at h2
  rw [h1, h2]
  unfold genericCapTerm
  have hb : (fun b : Fin (q' + 1) => y ⟨0 + b.val, by have := b.isLt; omega⟩) = y := by
    funext b; congr 1; ext; simp
  have hf : gI η (fun i : Fin (0 + 1) => y ⟨i.val, by have := i.isLt; omega⟩) = η (y 0) 0 := by
    unfold gI
    have : ∀ t : Fin 0 → ℝ, associatedPoint (fun i : Fin (0 + 1) => y ⟨i.val, by have := i.isLt; omega⟩) t = y 0 := by
      intro t; simp [associatedPoint]
    simp only [this]
    have hu : Setup.simp 0 = univ := by ext t; simp [Setup.simp]
    rw [hu, Measure.restrict_univ, integral_const]
    rw [show volume.real (univ : Set (Fin 0 → ℝ)) = 1 by simp [Measure.real, volume_pi, Measure.pi_univ], one_smul]
    congr 1
    exact Subsingleton.elim _ _
  rw [hb, hf]
  rfl

end ArtinGaloisProofs.AlexanderWhitneyInduction
