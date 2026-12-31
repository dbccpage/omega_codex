import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonStep.MatrixCongruences
set_option maxSynthPendingDepth 3
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.NewtonStepAlgebra
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy IsLocalRing Filter Topology
open ArtinAllFieldsProofs.NewtonLifting (MIn MatrixCongruent)
variable {n : ℕ} {R : Type} [CommRing R] [CA.IsCNL R] {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem det_res {a : Mat n R} (h : MatrixCongruent (maximalIdeal R) a 1) : a.det - 1 ∈ maximalIdeal R := by
  simpa using MCong.det h

theorem exists_scale (hN : IsUnit ((n + 1 : ℕ) : R)) :
    ∃ l : Mat n R → R → R, (∀ a d, MatrixCongruent (maximalIdeal R) a 1 → d - 1 ∈ maximalIdeal R →
        l a d - 1 ∈ maximalIdeal R ∧ (l a d • a).det = d) ∧
      ∀ (I : Ideal R) a d a' d', MatrixCongruent (maximalIdeal R) a 1 → d - 1 ∈ maximalIdeal R → MatrixCongruent (maximalIdeal R) a' 1 → d' - 1 ∈ maximalIdeal R →
        d * a'.det - d' * a.det ∈ I → l a d - l a' d' ∈ I := by
  obtain ⟨r, hr⟩ := exists_root hN
  let l : Mat n R → R → R := fun a d => r (d * Ring.inverse a.det)
  have hu : ∀ {a : Mat n R}, MatrixCongruent (maximalIdeal R) a 1 → IsUnit a.det := fun {a} h => (residue_ne_zero_iff_isUnit _).1 <| by
    rw [show residue R a.det = residue R 1 from Ideal.Quotient.eq.2 (det_res h), map_one]; exact one_ne_zero
  have ha : ∀ {a : Mat n R} {d : R}, MatrixCongruent (maximalIdeal R) a 1 → d - 1 ∈ maximalIdeal R →
      d * Ring.inverse a.det - 1 ∈ maximalIdeal R := fun {a d} h hd => by
    have e := Ring.mul_inverse_cancel _ (hu h)
    rw [show d * Ring.inverse a.det - 1 = (d - a.det) * Ring.inverse a.det by linear_combination e]
    exact Ideal.mul_mem_right _ _ (by simpa using sub_mem hd (det_res h))
  refine ⟨l, fun a d h hd => ⟨(hr _ (ha h hd)).1, ?_⟩, fun I a d a' d' h hd h' hd' e => ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin, (hr _ (ha h hd)).2, mul_assoc, Ring.inverse_mul_cancel _ (hu h), mul_one]
  · refine sub_mem_of_pow hN (hr _ (ha h hd)).1 (hr _ (ha h' hd')).1 ?_
    rw [(hr _ (ha h hd)).2, (hr _ (ha h' hd')).2,
      show d * Ring.inverse a.det - d' * Ring.inverse a'.det = (d * a'.det - d' * a.det) * (Ring.inverse a.det * Ring.inverse a'.det) by
        linear_combination (d' * Ring.inverse a'.det) * Ring.mul_inverse_cancel _ (hu h) - (d * Ring.inverse a.det) * Ring.mul_inverse_cancel _ (hu h')]
    exact Ideal.mul_mem_right _ _ e

theorem scale {G : Type} [TopologicalSpace G] (hN : IsUnit ((n + 1 : ℕ) : R)) {x : G → Mat n R} {δ : G → R}
    (hx : IsEntrywiseAdicContinuous x) (hx1 : ∀ g, MatrixCongruent (maximalIdeal R) (x g) 1) (hδ1 : ∀ g, δ g - 1 ∈ maximalIdeal R)
    (hδc : ∀ k t, ∀ᶠ t' in 𝓝 t, δ t' - δ t ∈ maximalIdeal R ^ k) :
    ∃ c : G → R, (∀ g, c g - 1 ∈ maximalIdeal R) ∧ (∀ g, (c g • x g).det = δ g) ∧ IsEntrywiseAdicContinuous (fun g => c g • x g) ∧
      (∀ (I : Ideal R) g, (x g).det - δ g ∈ I → c g - 1 ∈ I) ∧
      ∀ (I : Ideal R) g g', MatrixCongruent I (x g) (x g') → δ g - δ g' ∈ I → c g - c g' ∈ I := by
  obtain ⟨l, hl, hl'⟩ := exists_scale (n := n) (R := R) hN
  have cong : ∀ (I : Ideal R) g g', MatrixCongruent I (x g) (x g') → δ g - δ g' ∈ I → l (x g) (δ g) - l (x g') (δ g') ∈ I := fun I g g' h d => by
    refine hl' I _ _ _ _ (hx1 g) (hδ1 g) (hx1 g') (hδ1 g') ?_
    rw [show δ g * (x g').det - δ g' * (x g).det = (δ g - δ g') * (x g').det - δ g' * ((x g).det - (x g').det) by ring]
    exact sub_mem (Ideal.mul_mem_right _ _ d) (Ideal.mul_mem_left _ _ (MCong.det h))
  refine ⟨fun g => l (x g) (δ g), fun g => (hl _ _ (hx1 g) (hδ1 g)).1, fun g => (hl _ _ (hx1 g) (hδ1 g)).2, fun k t => ?_,
    fun I g h => ?_, cong⟩
  · filter_upwards [hx k t, hδc k t] with t' a b i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show l (x t') (δ t') * x t' i j - l (x t) (δ t) * x t i j =
      (l (x t') (δ t') - l (x t) (δ t)) * x t' i j + l (x t) (δ t) * (x t' i j - x t i j) by ring]
    exact add_mem (Ideal.mul_mem_right _ _ (cong _ _ _ a b)) (Ideal.mul_mem_left _ _ (a i j))
  · have o := hl 1 1 (fun i j => by simp) (by simp)
    have o1 : l 1 1 = 1 := sub_eq_zero.1 (Submodule.mem_bot R |>.1 (sub_mem_of_pow hN (I := ⊥) o.1 (b := 1) (by simp) (by
      have := o.2; simp at this; simp [this])))
    have := hl' I (x g) (δ g) 1 1 (hx1 g) (hδ1 g) (fun i j => by simp) (by simp) (by simpa using I.neg_mem h)
    rwa [o1] at this

theorem eq_of_sec {σ : R → R} {I : Ideal R} (hσ : ∀ (k : ℕ) (a b : R), a - b ∈ I ⊔ maximalIdeal R ^ k → σ a - σ b ∈ maximalIdeal R ^ k)
    {a b : R} (h : a - b ∈ I) : σ a = σ b :=
  sub_eq_zero.1 ((Submodule.mem_bot R).1 (mem_of_forall fun k => Ideal.mem_sup_right (hσ k a b (Ideal.mem_sup_left h))))

theorem exists_norm (hN : IsUnit ((n + 1 : ℕ) : R)) {I I₀ : Ideal R} (hI : I ≤ maximalIdeal R) {T : Set (Place p)} {x : F.G → Mat n R}
    (hx : IsEntrywiseAdicContinuous x) (res : ∀ g, MatrixCongruent (maximalIdeal R) (x g) 1) (mul : ∀ g h, MatrixCongruent I (x (g * h)) (x g * x h))
    (unr : ∀ g ∈ inertiaOff F.G T, MatrixCongruent I (x g) 1) {δ : F.G → R} (hδ : ∀ g h, δ (g * h) = δ g * δ h) (hd : ∀ g, (x g).det = δ g)
    (hδu : ∀ g ∈ inertiaOff F.G T, δ g - 1 ∈ I₀) :
    ∃ x' : F.G → Mat n R, IsEntrywiseAdicContinuous x' ∧ (∀ g, (x' g).det = δ g) ∧ (∀ g, MatrixCongruent I (x' g) (x g)) ∧
      ∀ a, ∀ u ∈ inertiaOff F.G T, MatrixCongruent I₀ (x' (a * u)) (x' a) := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_sec I
  let y : F.G → Mat n R := fun g => (x g).map σ
  have yx : ∀ g, MatrixCongruent I (y g) (x g) := fun g i j => hσ _
  have hy : IsEntrywiseAdicContinuous y := fun k t => (hx k t).mono fun t' h i j => hσ' k _ _ (Ideal.mem_sup_right (h i j))
  have yres : ∀ g, MatrixCongruent (maximalIdeal R) (y g) 1 := fun g i j => by
    simpa using add_mem (hI (yx g i j)) (res g i j)
  obtain ⟨c, -, cd, cc, c1, cI⟩ := scale hN hy yres (fun g => hd g ▸ det_res (res g))
    (fun k t => (hx k t).mono fun t' h => by rw [← hd, ← hd]; exact MCong.det h)
  refine ⟨fun g => c g • y g, cc, cd, fun g i j => ?_, fun a u hu i j => ?_⟩
  · have hc := c1 I g (by rw [← hd]; exact MCong.det (yx g))
    rw [show (c g • y g) i j - x g i j = (c g - 1) * y g i j + (y g i j - x g i j) by simp; ring]
    exact add_mem (I.mul_mem_right _ hc) (yx g i j)
  · have e : y (a * u) = y a := Matrix.ext fun i j => eq_of_sec hσ' <| by
      have h := reduce_eq_iff_matrixCongruent.2 (mul a u)
      rw [map_mul, reduce_eq_iff_matrixCongruent.2 (unr u hu), map_one, mul_one] at h
      exact reduce_eq_iff_matrixCongruent.1 h i j
    have hc := cI I₀ (a * u) a (by rw [e]; exact fun i j => by simp) (by
      rw [hδ, show δ a * δ u - δ a = δ a * (δ u - 1) by ring]; exact I₀.mul_mem_left _ (hδu u hu))
    simp only [e, Matrix.smul_apply, smul_eq_mul, ← sub_mul]
    exact I₀.mul_mem_right _ hc

end ArtinAllFieldsProofs.NewtonStepAlgebra
