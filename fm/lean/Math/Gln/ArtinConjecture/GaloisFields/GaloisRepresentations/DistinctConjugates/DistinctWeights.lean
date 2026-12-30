import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DistinctConjugates.ConjugateValues

set_option autoImplicit false
noncomputable section
open scoped Classical
open DworkFamily.St RegularReciprocity.PadicHodgeComparison
open ArtinGalois.Data (LieOverSamePlace Over Cosets stepWeights sqrtF I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum)
namespace ArtinGaloisProofs.HodgeTateWeightRelation
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem hasLog_v (d9 : I9 d8) {t h : AbsGaloisRat} (ht : t ∈ Gal (d2.k ⊔ d9.F)) (hh : h ∈ Gal (d9.K ⊔ d6.Mt)) :
    ArtinSoluble.L.HasLog p (v d8 t h) :=
  ArtinSoluble.L.HasLog.of_norm p (norm_one_of (v_near d9 ht hh))

theorem cont_v (d9 : I9 d8) {t : AbsGaloisRat} (ht : t ∈ Gal (d2.k ⊔ d9.F)) :
    ContinuousOn (fun h => ArtinSoluble.P.padicLogarithm (v d8 t h)) (Gal (d9.K ⊔ d6.Mt) : Set AbsGaloisRat) := by
  have c1 : ContinuousOn (fun g => (d8.ψ g).val 0 0) (Gal d7.frakKCompositumM : Set AbsGaloisRat) :=
    continuousOn_pi.1 (continuousOn_pi.1 d8.hψ.1.2 0) 0
  have c2 : Continuous fun h : AbsGaloisRat => t⁻¹ * h * t := (continuous_const.mul continuous_id).mul continuous_const
  have c3 : ContinuousOn (v d8 t) (Gal (d9.K ⊔ d6.Mt) : Set AbsGaloisRat) :=
    c1.comp c2.continuousOn fun h hh => inv_conj_mem_gal_kM d9 ht hh
  exact fun h hh => ((hasLog_v d9 ht hh).continuousAt_padicLog).comp_continuousWithinAt (c3 h hh)

theorem continuousHom_padicLog_sub (d9 : I9 d8) {t u : AbsGaloisRat} (ht : t ∈ Gal (d2.k ⊔ d9.F)) (hu : u ∈ Gal (d2.k ⊔ d9.F)) :
    ArtinGalois.Data.IsContinuousGaloisHom (d9.K ⊔ d6.Mt) (fun h => ArtinSoluble.P.padicLogarithm (v d8 t h) - ArtinSoluble.P.padicLogarithm (v d8 u h)) := by
  refine ⟨fun a ha b hb => ?_, (cont_v d9 ht).sub (cont_v d9 hu)⟩
  simp only
  rw [v_mul d9 ht ha hb, v_mul d9 hu ha hb, (hasLog_v d9 ht ha).padicLog_mul (hasLog_v d9 ht hb),
    (hasLog_v d9 hu ha).padicLog_mul (hasLog_v d9 hu hb)]
  ring

theorem wt_inj (d9 : I9 d8) {tt : Fin p → AbsGaloisRat} (cos : Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt) {a b : Fin p}
    (e : d8.w (d3.j.comp (tt a : Qb →+* Qb)) = d8.w (d3.j.comp (tt b : Qb →+* Qb))) : a = b := by
  have C := ctx p
  have hO : Over p d3.P := ind_max C d3.hP
  have hd := d8.dist d3.P hO (ArtinGaloisProofs.InducedHodgeTateWeightStep.places d3 hO rfl) d3.j d3.hP
  have nd : (stepWeights d3.b d4.κ).Nodup := by
    unfold stepWeights
    refine Multiset.Nodup.map (fun x y h => ?_) (Finset.nodup _)
    have k0 : (d4.κ : ℤ) ≠ 0 := by exact_mod_cast d4.pos.ne'
    exact mul_right_cancel₀ k0 h
  rw [← hd] at nd
  have inj := Multiset.inj_on_of_nodup_map nd
  have hσ : ∀ x, ∃ c, (d8.s c)⁻¹ * tt x ∈ Gal d7.frakKCompositumM := fun x =>
    d8.cos.2.2 _ (gal_anti (extensionField_le_base_sup_auxiliaryField d9) (cos.1 x))
  choose σ hσ using hσ
  have wx : ∀ x, d8.w (d3.j.comp (tt x : Qb →+* Qb)) = d8.w (d3.j.comp (d8.s (σ x) : Qb →+* Qb)) := fun x =>
    d8.weightEqOfRestrictEq _ _ fun y hy => by
      have h := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.1 (hσ x) y hy
      simp only [AlgEquiv.mul_apply] at h
      have h' := congrArg (d8.s (σ x)) h
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h'
      show d3.j (tt x y) = d3.j (d8.s (σ x) y)
      rw [← h']
  rw [wx a, wx b] at e
  have hab : σ a = σ b := inj _ (Finset.mem_univ_val _) _ (Finset.mem_univ_val _) e
  refine cos.2.1 a b (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨mul_mem (inv_mem (cos.1 a)) (cos.1 b), ?_⟩)
  have m := mul_mem (inv_mem (hσ a)) (hab ▸ hσ b)
  rw [show ((d8.s (σ a))⁻¹ * tt a)⁻¹ * ((d8.s (σ a))⁻¹ * tt b) = (tt a)⁻¹ * tt b by group] at m
  exact gal_anti le_sup_right m

end ArtinGaloisProofs.HodgeTateWeightRelation
