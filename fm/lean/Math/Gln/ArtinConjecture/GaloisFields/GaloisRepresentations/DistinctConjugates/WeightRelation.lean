import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DistinctConjugates.DistinctWeights

set_option autoImplicit false
noncomputable section
open scoped Classical
open DworkFamily.St RegularReciprocity.PadicHodgeComparison
open ArtinGalois.Data (LieOverSamePlace Over Cosets stepWeights sqrtF I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum)
namespace ArtinGaloisProofs.HodgeTateWeightRelation
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

def eu (d8 : I8 d7) (t : AbsGaloisRat) (γ : Γ p) : (PadicAlgClosure p)ˣ :=
  Units.map (Matrix.detMonoidHom : Matrix (Fin 1) (Fin 1) (Ql p) →* Ql p) (d8.ψ (t⁻¹ * res d3.j γ * t))

theorem auxiliaryUnit_val (t : AbsGaloisRat) (γ : Γ p) : (eu (d3 := d3) d8 t γ : Ql p) = v d8 t (res d3.j γ) := by
  simp [eu, v, Matrix.det_unique]

theorem deRham_hodgeTate_conjugate_character (d9 : I9 d8) {L : Fld} (hL : Gal L ≤ Gal (d9.K ⊔ d6.Mt)) (fL : FiniteDimensional ℚ L) {t : AbsGaloisRat}
    (ht : t ∈ Gal (d2.k ⊔ d9.F)) :
    IsDeRhamLocalRep (localGaloisSubgroup d3.j L d3.P) (ch (eu (d3 := d3) d8 t)) ∧
      HasHodgeTateWeightMultiset (localGaloisSubgroup d3.j L d3.P) (ch (eu (d3 := d3) d8 t)) 1 {-d8.w (d3.j.comp (t : Qb →+* Qb))} := by
  have C := ctx p
  have htE : t ∈ Gal d2.E := gal_anti (le_sup_left.trans (le_sup_left.trans le_sup_left)) ht
  have h0 := ArtinGaloisProofs.InducedHodgeTateWeightStep.ht_pos d8 (ind_comp d3.hP t) fun x hx => by
    show d3.j (t x) = d3.j x
    rw [mem_gal.1 htE x hx]
  have h1 := h0.move (H' := localGaloisSubgroup d3.j L d3.P) (ρ' := ch (eu (d3 := d3) d8 t)) (open_loc C L d3.hP fL)
    (fun g hg => mem_locR.2 (by
      rw [res_comp']
      exact ⟨dec_conj t (mem_locR.1 hg).1, inv_conj_mem_gal_kM d9 ht (hL (mem_locR.1 hg).2)⟩))
    (fun g _ => by
      refine Units.ext ?_
      ext i k
      rw [character_val_eq, Subsingleton.elim i 0, Subsingleton.elim k 0]
      simp [eu, pullbackToLocalGalois, res_comp', Matrix.det_unique])
  refine ⟨h1.1, ?_⟩
  have e : ((1 : Γ p) : Ql p →+* Ql p).comp (d3.j.comp (t : Qb →+* Qb)) = d3.j.comp (t : Qb →+* Qb) :=
    RingHom.ext fun _ => rfl
  have := h1.2 1
  simp only at this
  rw [e] at this
  exact this

theorem wt_rel (d9 : I9 d8) {t1 u1 t2 u2 : AbsGaloisRat} (h1 : t1 ∈ Gal (d2.k ⊔ d9.F)) (h2 : u1 ∈ Gal (d2.k ⊔ d9.F))
    (h3 : t2 ∈ Gal (d2.k ⊔ d9.F)) (h4 : u2 ∈ Gal (d2.k ⊔ d9.F))
    (hl : ∀ h ∈ Gal (d9.K ⊔ d6.Mt), ArtinSoluble.P.padicLogarithm (v d8 t1 h) + ArtinSoluble.P.padicLogarithm (v d8 u1 h) =
      ArtinSoluble.P.padicLogarithm (v d8 t2 h) + ArtinSoluble.P.padicLogarithm (v d8 u2 h)) :
    d8.w (d3.j.comp (t1 : Qb →+* Qb)) + d8.w (d3.j.comp (u1 : Qb →+* Qb)) =
      d8.w (d3.j.comp (t2 : Qb →+* Qb)) + d8.w (d3.j.comp (u2 : Qb →+* Qb)) := by
  have C := ctx p
  have hp : p.Prime := Fact.out
  obtain ⟨K1, fK1, hK1⟩ := ArtinGaloisProofs.LargeFieldExistence.near_one (ArtinGaloisProofs.LargeFieldExistence.finiteDimensional_kM d7) d8.hψ.1 (r := (p : ℝ)⁻¹)
    (inv_pos.2 (by exact_mod_cast hp.pos))
  have := finiteDimensional_K_sup_dihedralField d9
  have := fin_map K1 t1 fK1
  have := fin_map K1 u1 fK1
  have := fin_map K1 t2 fK1
  have := fin_map K1 u2 fK1
  let L : Fld := d9.K ⊔ d6.Mt ⊔ K1.map (t1 : Qb →ₐ[ℚ] Qb) ⊔ K1.map (u1 : Qb →ₐ[ℚ] Qb) ⊔
    K1.map (t2 : Qb →ₐ[ℚ] Qb) ⊔ K1.map (u2 : Qb →ₐ[ℚ] Qb)
  have fL : FiniteDimensional ℚ L := inferInstance
  have hL : Gal L ≤ Gal (d9.K ⊔ d6.Mt) :=
    gal_anti (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
  have near : ∀ {t : AbsGaloisRat}, t ∈ Gal (d2.k ⊔ d9.F) → K1.map (t : Qb →ₐ[ℚ] Qb) ≤ L →
      ∀ γ ∈ localGaloisSubgroup d3.j L d3.P, ‖(eu (d3 := d3) d8 t γ : Ql p) - 1‖ < (p : ℝ)⁻¹ := by
    intro t ht le γ hγ
    rw [auxiliaryUnit_val]
    have hg := (mem_locR.1 hγ).2
    exact hK1 _ (inv_conj_mem_gal_kM d9 ht (hL hg)) (gal_map K1 t (gal_anti le hg))
  have r := core (open_loc C L d3.hP fL) (deRham_hodgeTate_conjugate_character d9 hL fL h1) (deRham_hodgeTate_conjugate_character d9 hL fL h2) (deRham_hodgeTate_conjugate_character d9 hL fL h3)
    (deRham_hodgeTate_conjugate_character d9 hL fL h4)
    (fun γ hγ => ⟨near h1 (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))) γ hγ,
      near h2 (le_sup_right.trans (le_sup_left.trans le_sup_left)) γ hγ,
      near h3 (le_sup_right.trans le_sup_left) γ hγ, near h4 le_sup_right γ hγ⟩)
    (fun γ hγ => by
      simp only [auxiliaryUnit_val]
      exact hl _ (hL (mem_locR.1 hγ).2))
  linarith

end ArtinGaloisProofs.HodgeTateWeightRelation
