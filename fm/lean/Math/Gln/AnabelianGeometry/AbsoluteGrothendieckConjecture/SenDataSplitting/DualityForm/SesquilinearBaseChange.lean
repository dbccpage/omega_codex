import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.KoszulVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.SesquilinearDefect

namespace AbsoluteGrothendieck.W71.Du
open Matrix
noncomputable section
variable {S S' : Type} [CommRing S] [CommRing S'] {R : ℕ}

theorem ringHom_comp_mulVec (θ : S →+* S') {κ κ' : Type} [Fintype κ'] (N : Matrix κ κ' S) (x : κ' → S) :
    θ ∘ (N *ᵥ x) = N.map θ *ᵥ (θ ∘ x) :=
  funext fun i => RingHom.map_mulVec θ N x i

theorem ringHom_map_dotProduct_comp (θ : S →+* S') {κ : Type} [Fintype κ] (x y : κ → S) : θ (x ⬝ᵥ y) = (θ ∘ x) ⬝ᵥ (θ ∘ y) := by
  simp [dotProduct]

theorem ringHom_comp_single_one (θ : S →+* S') (l : Fin R) : θ ∘ (Pi.single l 1 : Fin R → S) = Pi.single l 1 := by
  funext r
  simp [Pi.single_apply, apply_ite θ]

theorem eq_form (σ ι : S →+* S) (hσι : ∀ f, σ (ι f) = ι (σ f)) (B U : Matrix (Fin R) (Fin R) S) (χ : S)
    (W W' : Fin R → S) :
    (ι ∘ (U *ᵥ (σ ∘ W'))) ⬝ᵥ (B *ᵥ (U *ᵥ (σ ∘ W))) - χ * σ ((ι ∘ W') ⬝ᵥ (B *ᵥ W)) =
      (ι ∘ (σ ∘ W')) ⬝ᵥ (((U.map ι)ᵀ * B * U - χ • B.map σ) *ᵥ (σ ∘ W)) := by
  have e : σ ∘ (ι ∘ W') = ι ∘ (σ ∘ W') := funext fun r => hσι _
  rw [ringHom_map_dotProduct_comp, e, ringHom_comp_mulVec σ, ringHom_comp_mulVec ι, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (ι ∘ (σ ∘ W')) (U.map ι)ᵀ, vecMul_transpose]

theorem koszul_form_equivariant_baseChange (z : S →+* S') (θ ιz : S →+* S) (σ ι : S' →+* S') (hσ : ∀ f, σ (z f) = z (θ f))
    (hι : ∀ f, ι (z f) = z (ιz f)) (hσι : ∀ f, σ (ι f) = ι (σ f)) (φ : Fin R → S)
    (B U : Matrix (Fin R) (Fin R) S) (χ : S)
    (h : ∀ x x' : Fin R → S, φ ⬝ᵥ x = 0 → φ ⬝ᵥ x' = 0 →
      (ιz ∘ (U *ᵥ (θ ∘ x'))) ⬝ᵥ (B *ᵥ (U *ᵥ (θ ∘ x))) = χ * θ ((ιz ∘ x') ⬝ᵥ (B *ᵥ x))) (a b a' b' : Fin R → S') :
    (ι ∘ (U.map z *ᵥ (σ ∘ koszulVector₂ (z ∘ φ) a' b'))) ⬝ᵥ (B.map z *ᵥ (U.map z *ᵥ (σ ∘ koszulVector₂ (z ∘ φ) a b))) =
      z χ * σ ((ι ∘ koszulVector₂ (z ∘ φ) a' b') ⬝ᵥ (B.map z *ᵥ koszulVector₂ (z ∘ φ) a b)) := by
  rw [← sub_eq_zero, eq_form σ ι hσι, map_koszulVector, map_koszulVector, map_koszulVector, ← Ideal.mem_bot]
  refine bilinear_koszulVector_mem_of_span (spansModIdeal_single ⊥) (spansModIdeal_single ⊥) _ _ _ (fun l1 l2 l3 l4 => ?_) _ _ _ _
  have e1 : koszulVector₂ (σ ∘ (z ∘ φ)) (Pi.single l1 1) (Pi.single l2 1) =
      σ ∘ (z ∘ koszulVector₂ φ (Pi.single l1 1) (Pi.single l2 1)) := by
    simp only [map_koszulVector, ringHom_comp_single_one]
  have e2 : koszulVector₂ (ι ∘ (σ ∘ (z ∘ φ))) (Pi.single l3 1) (Pi.single l4 1) =
      ι ∘ (σ ∘ (z ∘ koszulVector₂ φ (Pi.single l3 1) (Pi.single l4 1))) := by
    simp only [map_koszulVector, ringHom_comp_single_one]
  have hσ' : ∀ x : Fin R → S, σ ∘ (z ∘ x) = z ∘ (θ ∘ x) := fun x => funext fun r => hσ _
  have hι' : ∀ x : Fin R → S, ι ∘ (z ∘ x) = z ∘ (ιz ∘ x) := fun x => funext fun r => hι _
  rw [Ideal.mem_bot, e1, e2, ← eq_form σ ι hσι, sub_eq_zero, hσ', hσ', ← ringHom_comp_mulVec z, ← ringHom_comp_mulVec z,
    ← ringHom_comp_mulVec z, ← ringHom_comp_mulVec z, hι', hι', ← ringHom_map_dotProduct_comp, ← ringHom_map_dotProduct_comp, hσ, ← map_mul,
    h _ _ (form_dotProduct_koszulVector_eq_zero _ _ _) (form_dotProduct_koszulVector_eq_zero _ _ _)]

theorem koszulVector_equivariant (σ : S →+* S) (U : Matrix (Fin R) (Fin R) S) (φ : Fin R → S) (h : φ ᵥ* U = σ ∘ φ)
    (a b : Fin R → S) : U *ᵥ (σ ∘ koszulVector₂ φ a b) = koszulVector₂ φ (U *ᵥ (σ ∘ a)) (U *ᵥ (σ ∘ b)) := by
  rw [map_koszulVector, koszulVector₂, koszulVector₂, mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_mulVec, dotProduct_mulVec, h]

theorem dot_cong {J : Ideal S} (y : Fin R → S) {a a0 : Fin R → S} {c : S} (h : ∀ r, a r - c * a0 r ∈ J) :
    y ⬝ᵥ a - c * (y ⬝ᵥ a0) ∈ J := by
  have : y ⬝ᵥ a - c * (y ⬝ᵥ a0) = ∑ r, y r * (a r - c * a0 r) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  exact J.sum_mem fun r _ => J.mul_mem_left _ (h r)

theorem mul_sub_mul_mem_ideal_of_sub_mem {J : Ideal S} {x x0 y y0 c c' : S} (h : x - c * x0 ∈ J) (h' : y - c' * y0 ∈ J) :
    x * y - c * c' * (x0 * y0) ∈ J := by
  have : x * y - c * c' * (x0 * y0) = y * (x - c * x0) + c * x0 * (y - c' * y0) := by ring
  rw [this]
  exact J.add_mem (J.mul_mem_left _ h) (J.mul_mem_left _ h')

theorem koszulVector_congr_mod_ideal {J : Ideal S} (φ : Fin R → S) {a a0 b b0 : Fin R → S} {c c' : S}
    (ha : ∀ r, a r - c * a0 r ∈ J) (hb : ∀ r, b r - c' * b0 r ∈ J) (r : Fin R) :
    koszulVector₂ φ a b r - c * c' * koszulVector₂ φ a0 b0 r ∈ J := by
  have := J.sub_mem (mul_sub_mul_mem_ideal_of_sub_mem (dot_cong φ ha) (hb r)) (mul_sub_mul_mem_ideal_of_sub_mem (dot_cong φ hb) (ha r))
  convert this using 1
  simp only [koszulVector₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem b_cong {J : Ideal S} (ι : S →+* S) (hJ : ∀ x ∈ J, ι x ∈ J) (B : Matrix (Fin R) (Fin R) S)
    {v w v' w' : Fin R → S} {c c' : S} (hc' : ι c' = c') (h : ∀ r, v r - c * w r ∈ J)
    (h' : ∀ r, v' r - c' * w' r ∈ J) :
    (ι ∘ v') ⬝ᵥ (B *ᵥ v) - c * c' * ((ι ∘ w') ⬝ᵥ (B *ᵥ w)) ∈ J := by
  have h1 := dot_cong ((ι ∘ v') ᵥ* B) h
  have h2 : (B *ᵥ w) ⬝ᵥ (ι ∘ v') - c' * ((B *ᵥ w) ⬝ᵥ (ι ∘ w')) ∈ J :=
    dot_cong (B *ᵥ w) fun r => by simpa [hc'] using hJ _ (h' r)
  rw [← dotProduct_mulVec, ← dotProduct_mulVec] at h1
  rw [dotProduct_comm, dotProduct_comm (B *ᵥ w)] at h2
  convert J.add_mem h1 (J.mul_mem_left c h2) using 1
  ring

theorem derivation_defect_eq_dotProduct_mulVec (E : S → S) (hEa : ∀ a b, E (a + b) = E a + E b)
    (hEm : ∀ a b, E (a * b) = E a * b + a * E b) (ι : S →+* S) (hιE : ∀ a, E (ι a) = ι (E a))
    (B T : Matrix (Fin R) (Fin R) S) (v v' : Fin R → S) :
    E ((ι ∘ v') ⬝ᵥ (B *ᵥ v)) + (ι ∘ v') ⬝ᵥ (B *ᵥ v) - (ι ∘ v') ⬝ᵥ (B *ᵥ (E ∘ v + T *ᵥ v)) -
      (ι ∘ (E ∘ v' + T *ᵥ v')) ⬝ᵥ (B *ᵥ v) =
      (ι ∘ v') ⬝ᵥ ((B.map E + B - B * T - (T.map ι)ᵀ * B) *ᵥ v) := by
  have e1 : ι ∘ (E ∘ v' + T *ᵥ v') = E ∘ (ι ∘ v') + T.map ι *ᵥ (ι ∘ v') := by
    rw [← ringHom_comp_mulVec]
    funext r
    simp [hιE]
  rw [e1, derivation_dotProduct E hEa hEm, E_mulVec E hEa hEm, sub_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, mulVec_add]
  simp only [dotProduct_add, dotProduct_sub, add_dotProduct]
  rw [dotProduct_mulVec (ι ∘ v') (T.map ι)ᵀ, vecMul_transpose]
  ring

end
end AbsoluteGrothendieck.W71.Du
