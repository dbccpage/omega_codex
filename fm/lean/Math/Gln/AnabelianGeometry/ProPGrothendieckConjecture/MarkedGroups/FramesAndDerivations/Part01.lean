import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open Matrix
section
variable {A n : Type} [CommRing A] [Fintype n]

private def ccB (a b g : Matrix n n A) : A := g.trace - (b * a).trace

private def ccF (a : Fin 3 → Matrix n n A) (S β : Fin 3 → Fin 3 → Matrix n n A) (γ : Fin 3 → Fin 3 → Fin 3 → Matrix n n A) : A :=
  ccB (a 0) (β 1 2) (γ 0 1 2) + ccB (a 1) (β 2 0) (γ 1 2 0) + ccB (a 2) (β 0 1) (γ 2 0 1)
    - ccB (a 0) (β 2 1) (γ 0 2 1) - ccB (a 1) (β 0 2) (γ 1 0 2) - ccB (a 2) (β 1 0) (γ 2 1 0)
    + (a 0 * a 1 * a 2).trace - (a 0 * a 2 * a 1).trace + (S 1 2 * a 0).trace - (S 2 1 * a 0).trace

private theorem cubicTrace_add (x y x' z' b b' g g' s s' : Matrix n n A) :
    ccB (x + x') (b' + y * z' + b) (x * b' + g' + s * z' + y * s' + g + b * x') =
      ccB x b g + ccB x' b' g' + (s * z').trace + (s' * y).trace - (x * y * z').trace - (y * z' * x').trace := by
  simp only [ccB, mul_add, add_mul, trace_add]
  rw [trace_mul_comm x b', trace_mul_comm y s', trace_mul_comm (y * z') x, ← mul_assoc]
  ring

private theorem trace_mul_three_expand (x y z x' y' z' : Matrix n n A) :
    ((x + x') * (y + y') * (z + z')).trace = (x * y * z).trace + (x' * y' * z').trace + (x * y * z').trace + (z * x * y').trace
      + (y * z * x').trace + (x * y' * z').trace + (y * z' * x').trace + (z * x' * y').trace := by
  simp only [mul_add, add_mul, trace_add]
  rw [trace_mul_cycle x y' z, trace_mul_cycle y z x', trace_mul_cycle y z' x', trace_mul_cycle x' y' z]
  ring

private theorem cubicTraceSum_add (a a' a'' : Fin 3 → Matrix n n A) (S S' S'' β β' β'' : Fin 3 → Fin 3 → Matrix n n A) (γ γ' γ'' : Fin 3 → Fin 3 → Fin 3 → Matrix n n A)
    (ha : ∀ i, a'' i = a i + a' i) (hS : ∀ i j, S'' i j = S i j + a j * a' i + a i * a' j + S' i j)
    (hβ : ∀ j k, β'' j k = β' j k + a j * a' k + β j k)
    (hγ : ∀ i j k, γ'' i j k = a i * β' j k + γ' i j k + S i j * a' k + a j * S' i k + γ i j k + β j k * a' i)
    (h : ∀ j, S 0 j = S j 0) (h' : ∀ j, S' 0 j = S' j 0) :
    ccF a'' S'' β'' γ'' = ccF a S β γ + ccF a' S' β' γ' + 2 * ((S 1 2 - S 2 1) * a' 0).trace := by
  simp only [ccF, ha, hβ, hγ, cubicTrace_add, trace_mul_three_expand, hS, h 1, h 2, h' 1, h' 2]
  simp only [mul_add, add_mul, sub_mul, trace_add, trace_sub]
  ring

private theorem cubicTraceSum_map (φ : Matrix n n A → Matrix n n A) (hm : ∀ x y, φ x * φ y = φ (x * y)) (ht : ∀ x, (φ x).trace = x.trace)
    (a : Fin 3 → Matrix n n A) (S β : Fin 3 → Fin 3 → Matrix n n A) (γ : Fin 3 → Fin 3 → Fin 3 → Matrix n n A) :
    ccF (fun i => φ (a i)) (fun i j => φ (S i j)) (fun i j => φ (β i j)) (fun i j k => φ (γ i j k)) = ccF a S β γ := by
  simp only [ccF, ccB, hm, ht]
end

theorem cc_holds : PairingIsCocycle := by
  intro G A n I _ _ _ _ _ _ x ρ D S β γ h hx h0
  have i1 : ∀ s (X : Matrix n n A), ρ s⁻¹ * (ρ s * X) = X := fun s X => by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have i2 : ∀ s (X : Matrix n n A), ρ s * (ρ s⁻¹ * X) = X := fun s X => by rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  let F : G → A := fun s => ccF (fun i => D i s * ρ s⁻¹) (fun i j => S i j s * ρ s⁻¹) (fun i j => β i j s * ρ s⁻¹) (fun i j k => γ i j k s * ρ s⁻¹)
  have hF : ∀ s t, F (s * t) = F s + F t + 2 * (ρ s⁻¹ * (S 1 2 - S 2 1) s * D 0 t * ρ t⁻¹).trace := by
    intro s t
    have e := cubicTraceSum_map (fun X => ρ s * X * ρ s⁻¹) (fun X Y => by simp only [mul_assoc, i1])
      (fun X => by rw [trace_mul_cycle, mul_assoc, i1])
      (fun i => D i t * ρ t⁻¹) (fun i j => S i j t * ρ t⁻¹) (fun i j => β i j t * ρ t⁻¹) (fun i j k => γ i j k t * ρ t⁻¹)
    simp only [F]
    rw [← e, cubicTraceSum_add (fun i => D i s * ρ s⁻¹) (fun i => ρ s * (D i t * ρ t⁻¹) * ρ s⁻¹) _ (fun i j => S i j s * ρ s⁻¹)
      (fun i j => ρ s * (S i j t * ρ t⁻¹) * ρ s⁻¹) _ (fun i j => β i j s * ρ s⁻¹) (fun i j => ρ s * (β i j t * ρ t⁻¹) * ρ s⁻¹) _
      (fun i j k => γ i j k s * ρ s⁻¹) (fun i j k => ρ s * (γ i j k t * ρ t⁻¹) * ρ s⁻¹)]
    · congr 2
      rw [mul_assoc (ρ s⁻¹), mul_assoc (ρ s⁻¹), trace_mul_comm (ρ s⁻¹)]
      simp only [Pi.sub_apply, sub_mul, mul_assoc, i1]
    · intro i
      simp only [(h i 0 0 s t).1, _root_.mul_inv_rev, map_mul, add_mul, mul_assoc, i1, i2]
    · intro i j
      simp only [(h i j 0 s t).2.1, _root_.mul_inv_rev, map_mul, add_mul, mul_assoc, i1, i2]
    · intro j k
      simp only [(h 0 j k s t).2.2.1, _root_.mul_inv_rev, map_mul, add_mul, mul_assoc, i1, i2]
    · intro i j k
      simp only [(h i j k s t).2.2.2, _root_.mul_inv_rev, map_mul, add_mul, mul_assoc, i1, i2]
    · intro j
      rw [h0 j]
    · intro j
      rw [h0 j]
  refine ⟨fun s => (1 / 2 : ℚ) • F s, fun s t => ?_, Finset.sum_eq_zero fun c _ => ?_⟩
  · simp only [hF, smul_add, two_mul]
    rw [← add_smul]
    norm_num
  · have a : ∀ i, D i (x c) = 0 := fun i => (hx i 0 0 c).1
    have b : ∀ i j k, γ i j k (x c) = 0 := fun i j k => (hx i j k c).2
    simp [F, ccF, ccB, a, b]

end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
