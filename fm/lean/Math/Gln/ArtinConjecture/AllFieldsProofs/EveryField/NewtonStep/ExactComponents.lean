import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonStep.ExactDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonStep.LocalLifts
set_option maxSynthPendingDepth 3
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.NewtonStepAlgebra
open ArtinSoluble ArtinSoluble.L DiscreteCohomology ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal.Framed IsLocalRing Filter Topology
open ArtinAllFieldsProofs.NewtonLifting (MIn MatrixCongruent)
variable {n : ℕ} {R : Type} [CommRing R] [CA.IsCNL R] {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem isUnit_det {a : Mat n R} (h : MatrixCongruent (maximalIdeal R) a 1) : IsUnit a.det := (residue_ne_zero_iff_isUnit _).1 <| by
  rw [show residue R a.det = residue R 1 from Ideal.Quotient.eq.2 (det_res h), map_one]; exact one_ne_zero

theorem one_of_idem {I : Ideal R} {a : Mat n R} (h : MatrixCongruent (maximalIdeal R) a 1) (e : MatrixCongruent I a (a * a)) : MatrixCongruent I a 1 :=
  reduce_eq_iff_matrixCongruent.1 <| by
    have hu : IsUnit (rd I a) := ((Matrix.isUnit_iff_isUnit_det a).2 (isUnit_det h)).map (rd I)
    have := reduce_eq_iff_matrixCongruent.2 e
    rw [map_mul] at this
    rw [map_one]
    exact (hu.mul_left_cancel (by rw [mul_one]; exact this)).symm

omit [CA.IsCNL R] in
theorem exists_poly {μ : R} {η : Fin (n + 1) → R} (y : Mat n R) : ∃ η' : Fin (n + 1) → R,
    μ • (1 + ∑ i, η i • y ^ i.1) = 1 + ∑ i, η' i • y ^ i.1 ∧ ∀ (I : Ideal R), μ - 1 ∈ I → ∀ i, η' i - η i ∈ I := by
  refine ⟨fun i => μ * η i + if i = 0 then μ - 1 else 0, ?_, fun I h i => ?_⟩
  · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      smul_add, Finset.smul_sum, smul_smul, Fin.val_zero, pow_zero, sub_smul, one_smul]
    abel
  · have : μ * η i - η i = (μ - 1) * η i := by ring
    rw [add_sub_right_comm, this]
    exact add_mem (I.mul_mem_right _ h) (by split <;> simp [h])

variable [Finite (ResidueField R)] {v : F.Prime}

theorem exists_comp (hN : IsUnit ((n + 1 : ℕ) : R)) (hd : Deep v) (hp : (p : R) ∈ maximalIdeal R) {I : Ideal R}
    {x : F.G → Mat n R} (hx : IsEntrywiseAdicContinuous x) (res : ∀ g, MatrixCongruent (maximalIdeal R) (x g) 1) (mul : ∀ g h, MatrixCongruent I (x (g * h)) (x g * x h))
    {δ : F.G → R} (hδ : ∀ g h, δ (g * h) = δ g * δ h) (hdet : ∀ g, (x g).det = δ g) {η : Fin (n + 1) → R}
    (hη : ∀ i, η i ∈ maximalIdeal R) (ch : MatrixCongruent I (x (tau v)) (1 + ∑ i, η i • (x (frob v) - 1) ^ i.1)) :
    ∃ (c : F.G → Mat n R) (η' : Fin (n + 1) → R), (∀ a b : F.G, ↑a ∈ v.place.D → ↑b ∈ v.place.D → c (a * b) = c a * c b) ∧
      (∀ k : ℕ, SmoothOn v.place.D fun g => rd (maximalIdeal R ^ k) (c g)) ∧ (∀ g : F.G, ↑g ∈ v.place.D → (c g).det = δ g) ∧
      (∀ g : F.G, ↑g ∈ v.place.D → MatrixCongruent I (c g) (x g)) ∧ c (tau v) = 1 + ∑ i, η' i • (c (frob v) - 1) ^ i.1 ∧ ∀ i, η' i - η i ∈ I := by
  let y := x (frob v) - 1
  let T₀ := 1 + ∑ i, η i • y ^ i.1
  have T₀res : MatrixCongruent (maximalIdeal R) T₀ 1 := by
    rw [mcong_iff, add_sub_cancel_left]; exact MIn.sum fun i _ => MIn.smul_mem (hη i) _
  obtain ⟨μ, μm, μd, -, μ1, -⟩ := scale (G := Unit) hN (x := fun _ => T₀) (δ := fun _ => δ (tau v))
    (fun k t => .of_forall fun _ => by simp [sub_self, MIn]) (fun _ => T₀res) (fun _ => hdet (tau v) ▸ det_res (res _))
    (fun k t => .of_forall fun _ => by simp)
  have hμ : μ () - 1 ∈ I := μ1 I () (by rw [← hdet]; simpa using I.neg_mem (MCong.det ch))
  obtain ⟨η', e', he⟩ := exists_poly (μ := μ ()) (η := η) y
  have T1 : MatrixCongruent (maximalIdeal R) (μ () • T₀) 1 := fun i j => by
    rw [show (μ () • T₀) i j - (1 : Mat n R) i j = (μ () - 1) * T₀ i j + (T₀ i j - (1 : Mat n R) i j) by simp; ring]
    exact add_mem (Ideal.mul_mem_right _ _ (μm ())) (T₀res i j)
  have comm : Commute (μ () • T₀) (x (frob v)) := by
    have h : Commute y (x (frob v)) := (Commute.refl _).sub_left (Commute.one_left _)
    exact ((Commute.one_left _).add_left (Commute.sum_left _ _ _ fun i _ => (h.pow_left _).smul_left _)).smul_left _
  obtain ⟨c, c1, cτ, cφ, cmul, csm⟩ := exists_lift hd hp T1 (res _) comm
  have x1 : ∀ J : Ideal R, I ≤ J → MatrixCongruent J (x 1) 1 := fun J le =>
    MIn.mono (one_of_idem (res 1) (by have := mul 1 1; rwa [mul_one] at this)) le
  have δ1 : δ 1 = 1 := by
    have e := hδ 1 1
    rw [mul_one] at e
    exact ((hdet 1 ▸ isUnit_det (res 1) : IsUnit (δ 1)).mul_left_cancel (by rw [mul_one]; exact e)).symm
  have eqc : c (tau v) = μ () • T₀ := cτ
  refine ⟨c, η', cmul, csm, fun g hg => ?_, fun g hg i j => ?_, by rw [eqc, cφ]; exact e', he I hμ⟩
  · refine sub_eq_zero.1 ((Submodule.mem_bot R).1 (mem_of_forall fun k => Ideal.mem_sup_right (Ideal.Quotient.eq.1 ?_)))
    refine ext_deep hd (f₁ := fun g : F.G => Ideal.Quotient.mk (maximalIdeal R ^ k) (c g).det)
      (f₂ := fun g : F.G => Ideal.Quotient.mk (maximalIdeal R ^ k) (δ g)) (by simp [c1]) (by simp [δ1])
      (fun a b ha hb => by simp [cmul a b ha hb]) (fun a b _ _ => by simp [hδ]) ?_ ?_ (by simp only [eqc, μd]) (by simp only [cφ, hdet]) g hg
    · have := ((csm k).comp₂ (csm k) fun a _ => a.det)
      exact this.imp fun _ h a u ha hu hx => by simpa [RingHom.map_det] using h a u ha hu hx
    · obtain ⟨U, hU⟩ := exists_uniform (f := fun g => Ideal.Quotient.mk (maximalIdeal R ^ k) (δ g))
        fun t => (hx k t).mono fun t' h => by rw [← hdet, ← hdet]; exact Ideal.Quotient.eq.2 (MCong.det h)
      exact ⟨U, fun a u _ _ hu => hU a u hu⟩
  · refine mem_of_forall fun k => reduce_eq_iff_matrixCongruent.1 ?_ i j
    refine ext_deep hd (f₁ := fun g : F.G => rd (I ⊔ maximalIdeal R ^ k) (c g))
      (f₂ := fun g : F.G => rd (I ⊔ maximalIdeal R ^ k) (x g)) (by simp [c1]) (by rw [reduce_eq_iff_matrixCongruent.2 (x1 _ le_sup_left), map_one])
      (fun a b ha hb => by simp [cmul a b ha hb]) (fun a b _ _ => (reduce_eq_iff_matrixCongruent.2 (MIn.mono (mul a b) le_sup_left)).trans (map_mul _ _ _))
      ?_ ?_ ?_ (congrArg _ cφ) g hg
    · refine (csm k).imp fun _ h a u ha hu hx => reduce_eq_iff_matrixCongruent.2 (MIn.mono (reduce_eq_iff_matrixCongruent.1 (h a u ha hu hx)) le_sup_right)
    · obtain ⟨U, hU⟩ := exists_uniform (f := fun g => rd (I ⊔ maximalIdeal R ^ k) (x g))
        fun t => (hx k t).mono fun t' h => reduce_eq_iff_matrixCongruent.2 (MIn.mono h le_sup_right)
      exact ⟨U, fun a u _ _ hu => hU a u hu⟩
    · refine reduce_eq_iff_matrixCongruent.2 (MIn.mono (J := I ⊔ maximalIdeal R ^ k) ?_ le_sup_left)
      rw [eqc]
      intro i j
      beta_reduce
      rw [show (μ () • T₀) i j - x (tau v) i j = (μ () - 1) * T₀ i j - (x (tau v) i j - T₀ i j) by simp; ring]
      exact sub_mem (I.mul_mem_right _ hμ) (ch i j)

end ArtinAllFieldsProofs.NewtonStepAlgebra
