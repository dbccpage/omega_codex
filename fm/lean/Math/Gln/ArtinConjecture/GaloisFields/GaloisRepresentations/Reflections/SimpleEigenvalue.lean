import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.CharacterNontrivial
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ReflectionFixedIndex
open scoped Classical
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem inv_conj_mem_gal_kM_of_mem_gal_kk (d9 : I9 d8) {t y : AbsGaloisRat} (ht : t ∈ Gal d7.kk) (hy : y ∈ Gal (d9.K ⊔ d6.Mt)) :
    t⁻¹ * y * t ∈ Gal d7.frakKCompositumM := by
  obtain ⟨hK, hMt⟩ := gal_sup.mp hy
  show t⁻¹ * y * t ∈ Gal (d7.kk ⊔ d6.M)
  refine gal_sup.mpr ⟨mul_mem (mul_mem (inv_mem ht) (gal_anti (ArtinGaloisProofs.InducedMonomialMatrix.frakK_le_K d9) hK)) ht, ?_⟩
  exact gal_anti (ArtinGaloisProofs.LargeFieldExistence.M_le_dihedralField d6) (ArtinGaloisProofs.HodgeTateWeightRelation.inv_conj_mem_gal_dihedralField (gal_anti ArtinGaloisProofs.InducedMonomialMatrix.plusField_le_extensionField ht) hMt)

theorem cont_v' (d9 : I9 d8) {t : AbsGaloisRat} (ht : t ∈ Gal (d2.k ⊔ d9.F)) :
    ContinuousOn (ArtinGaloisProofs.HodgeTateWeightRelation.v d8 t) (Gal (d9.K ⊔ d6.Mt) : Set AbsGaloisRat) := by
  have c1 : ContinuousOn (fun g => (d8.ψ g).val 0 0) (Gal d7.frakKCompositumM : Set AbsGaloisRat) :=
    continuousOn_pi.1 (continuousOn_pi.1 d8.hψ.1.2 0) 0
  have c2 : Continuous fun h : AbsGaloisRat => t⁻¹ * h * t := (continuous_const.mul continuous_id).mul continuous_const
  exact c1.comp c2.continuousOn fun h hh => ArtinGaloisProofs.HodgeTateWeightRelation.inv_conj_mem_gal_kM d9 ht hh

theorem eig_fixed (hR : ArtinGalois.BNodes18.ConjDistinctR0) (hWd : ArtinGalois.BNodes18.ConjDistinctW) (hB : ArtinGalois.BNodes2.GlobalDataAuxiliaryProperty)
    (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) {c : AbsGaloisRat} (hc : d9.IsAdaptedConjugation c) {Pv : Ideal Zb} (hPv : SmallV d8 Pv) {dW : ℕ}
    {aw : AbsGaloisRat → Fin dW → ℤ_[p]} (hW : IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) d7.frakKCompositumM c Pv dW aw) {tt : Fin p → AbsGaloisRat}
    (htt : Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt) {c' g₀ : AbsGaloisRat} (hc' : RegularReciprocity.St.IsComplexConjugationElement c')
    (hg₀F : g₀ ∈ Gal d9.F) (hg₀ : ∀ x ∈ d9.K ⊔ d10.Ω, g₀ x = c' x) (hω : d2.ω g₀ = -1) {lam : AbsGaloisRat → ℚ_[p]}
    (hadd : ∀ x ∈ Gal d9.K, ∀ y ∈ Gal d9.K, lam (x * y) = lam x + lam y)
    (hcont : ContinuousOn lam (Gal d9.K : Set AbsGaloisRat)) (hinv : ∀ h ∈ Gal d9.K, lam (c * h * c⁻¹) = -lam h)
    (hlamConjInv : ∀ h ∈ Gal d9.K, lam (g₀ * h * g₀⁻¹) = lam h) (hnz : ∃ h ∈ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω), lam h ≠ 0) :
    ∃ h ∈ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω), lam ((h * g₀) ^ 2) ≠ 0 ∧
      (d8.r0 ((h * g₀) ^ 2)).val.charpoly.rootMultiplicity 1 = 1 ∧
      (Vax tt (d2.k ⊔ d9.F ⊔ d6.M) aw ((h * g₀) ^ 2)).charpoly.rootMultiplicity 1 = 1 := by
  have h7 := d3.ge7
  have hcF := hc.1
  have hc'F := cc_F d9 d10 hc'
  have hkpF := ArtinGaloisProofs.InducedMonomialMatrix.plusField_le_auxiliaryField d9
  have hc'0 : d6.c c' = 0 := cc_c_zero h7 d6 hc' (gal_anti hkpF hc'F)
  have hcM : c ∈ Gal d6.M := gal_mem.mpr fun x hx => hc.2.1 x (le_sup_right (a := d1.L ⊔ d9.F) hx)
  have hc0 : d6.c c = 0 := ((d6.hM c).mp hcM).2
  obtain ⟨a0, ha0, ha0u⟩ := fixed_index h7 d6 (ArtinGaloisProofs.InducedMonomialMatrix.kp_le_k_sup_F d9) htt (d6.c g₀)
  have fixε : ∀ {ε : AbsGaloisRat}, ε ∈ Gal d9.F → d6.c ε = 0 → ∀ h ∈ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω),
      ε⁻¹ * (h * g₀) ∈ Gal (d2.k ⊔ d9.F) →
      (ε⁻¹ * (tt a0)⁻¹ * (h * g₀) * tt a0 ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M)) ∧
      ∀ a b, ε⁻¹ * (tt a)⁻¹ * (h * g₀) * tt b ∈ Gal (d2.k ⊔ d9.F ⊔ d6.M) → b = a → a = a0 := by
    intro ε hεF hε0 h hS hεG
    obtain ⟨hGF, hGω, hGc, -, -⟩ := G_facts d9 d10 hc' hg₀F hg₀ hω hS
    have hGkp := gal_anti hkpF hGF
    have hεkp := gal_anti hkpF hεF
    have hw : ∀ a, ε⁻¹ * (tt a)⁻¹ * (h * g₀) * tt a ∈ Gal (d2.k ⊔ d9.F) := fun a =>
      mul_mem (w_mem d9 hεF hεG (htt.1 a)) (htt.1 a)
    refine ⟨(fix_iff d6 hεkp hε0 hGkp hGω (gal_anti (ArtinGaloisProofs.InducedMonomialMatrix.kp_le_k_sup_F d9) (htt.1 a0)) (hw a0)).mpr
      (by rw [hGc]; exact ha0), ?_⟩
    intro a b hm hba
    subst hba
    exact ha0u b (by rw [← hGc]; exact (fix_iff d6 hεkp hε0 hGkp hGω
      (gal_anti (ArtinGaloisProofs.InducedMonomialMatrix.kp_le_k_sup_F d9) (htt.1 b)) (hw b)).mp hm)
  have hc'G : ∀ h ∈ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω), c'⁻¹ * (h * g₀) ∈ Gal (d2.k ⊔ d9.F) := fun h hS =>
    gal_anti (ArtinGaloisProofs.InducedMonomialMatrix.kF_le_K d9) (c'invG d9 (G_facts d9 d10 hc' hg₀F hg₀ hω hS).2.2.2.1)
  have hcG : ∀ h ∈ Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω), c⁻¹ * (h * g₀) ∈ Gal (d2.k ⊔ d9.F) := fun h hS =>
    inv_conj_mul_mem_gal_sup d9 hc hc' (G_facts d9 d10 hc' hg₀F hg₀ hω hS).1 (G_facts d9 d10 hc' hg₀F hg₀ hω hS).2.2.2.1
  have qmap : ∀ h ∈ (Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω) : Set AbsGaloisRat), (h * g₀) * (h * g₀) ∈ Gal (d9.K ⊔ d6.Mt) :=
    fun h hS => (G_facts d9 d10 hc' hg₀F hg₀ hω hS).2.2.2.2
  have qcont : Continuous fun h : AbsGaloisRat => (h * g₀) * (h * g₀) :=
    (continuous_id.mul continuous_const).mul (continuous_id.mul continuous_const)
  have rod1 : ∀ a, IsRelOpenDense (Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω) : Set AbsGaloisRat)
      (fun h => a = a0 ∨ ArtinGaloisProofs.HodgeTateWeightRelation.v d8 (tt a) ((h * g₀) * (h * g₀)) ≠ 1) := by
    intro a
    by_cases ha : a = a0
    · exact ⟨fun _ _ _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => Or.inl ha⟩,
        fun _ _ ⟨h, hh⟩ => ⟨h, hh, Or.inl ha⟩⟩
    refine ⟨fun h hS hP => ?_, fun O hO hne => ?_⟩
    · obtain ⟨W, o, m, f⟩ := open_ne ((cont_v' d9 (htt.1 a)).comp qcont.continuousOn qmap) 1 h hS
        (hP.resolve_left ha)
      exact ⟨W, o, m, fun h' hh' => Or.inr (f h' hh')⟩
    · obtain ⟨h, hh, hv⟩ := dense_v hR d9 d10 hc' hg₀F hg₀ hω htt
        (fun h hS b hm hba => ha ((fixε hc'F hc'0 h hS (hc'G h hS)).2 a b hm hba)) O hO hne
      exact ⟨h, hh, Or.inr hv⟩
  have rod2 : ∀ a, IsRelOpenDense (Gal (d9.K ⊔ d6.Mt ⊔ d10.Ω) : Set AbsGaloisRat)
      (fun h => a = a0 ∨ aw ((tt a)⁻¹ * ((h * g₀) * (h * g₀)) * tt a) ≠ 0) := by
    intro a
    by_cases ha : a = a0
    · exact ⟨fun _ _ _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => Or.inl ha⟩,
        fun _ _ ⟨h, hh⟩ => ⟨h, hh, Or.inl ha⟩⟩
    refine ⟨fun h hS hP => ?_, fun O hO hne => ?_⟩
    · have c2 : Continuous fun h : AbsGaloisRat => (tt a)⁻¹ * ((h * g₀) * (h * g₀)) * tt a :=
        (continuous_const.mul qcont).mul continuous_const
      obtain ⟨W, o, m, f⟩ := open_ne (hW.cont.comp c2.continuousOn
        fun h hS => inv_conj_mem_gal_k_sup_F_sup_M d9 (htt.1 a) (qmap h hS)) 0 h hS (hP.resolve_left ha)
      exact ⟨W, o, m, fun h' hh' => Or.inr (f h' hh')⟩
    · obtain ⟨h, hh, hv⟩ := exists_mem_open_conj_sq_ne_zero hWd d9 d10 hc hPv hW hc' hg₀F hg₀ hω htt
        (fun h hS b hm hba => ha ((fixε hcF hc0 h hS (hcG h hS)).2 a b hm hba)) O hO hne
      exact ⟨h, hh, Or.inr hv⟩
  have hP := isRelOpenDense_and (isRelOpenDense_forall_fin rod1) (isRelOpenDense_forall_fin rod2)
  obtain ⟨h1, ⟨-, hS1⟩, hg1⟩ := hP.2 Set.univ isOpen_univ ⟨1, trivial, one_mem _⟩
  obtain ⟨W, hWo, hW1, hWg⟩ := hP.1 h1 hS1 hg1
  have L := hB p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10
  unfold LemmaB2_3 LemmaB2_3' at L
  have gK : ∀ x ∈ Gal (d9.K ⊔ d6.Mt), x ∈ Gal d9.K := fun x hx => (gal_sup.mp hx).1
  have hHom : IsContinuousGaloisHom (d9.K ⊔ d6.Mt) (fun g => algebraMap ℚ_[p] (Ql p) (lam g)) :=
    ⟨fun a ha b hb => by simp only; rw [hadd a (gK a ha) b (gK b hb), map_add],
      (continuous_algebraMap ℚ_[p] (Ql p)).comp_continuousOn (hcont.mono fun x hx => gK x hx)⟩
  have hg2 : g₀ ^ 2 ∈ Gal (d9.K ⊔ d6.Mt) := by
    have := qmap 1 (one_mem _)
    rw [one_mul] at this
    rw [pow_two]; exact this
  have hnInv : ¬ IsConjugationInvariant d9.F (d9.K ⊔ d6.Mt) (fun h => algebraMap ℚ_[p] (Ql p) (lam h) +
      algebraMap ℚ_[p] (Ql p) (lam (g₀ * h * g₀⁻¹))) := by
    intro hI
    obtain ⟨h1', hh1', hl1⟩ := hnz
    have hKMt := (gal_sup.mp hh1').1
    have hK1 := gK _ hKMt
    have e := hI c hcF h1' hKMt
    simp only at e
    rw [← map_add, ← map_add] at e
    have e' := (algebraMap ℚ_[p] (Ql p)).injective e
    have hch : c * h1' * c⁻¹ ∈ Gal d9.K := ArtinGaloisProofs.ReflectionExistence.K_conj d9 hcF hK1
    rw [hlamConjInv _ hch, hinv _ hK1, hlamConjInv _ hK1] at e'
    have h4 : (4 : ℚ_[p]) * lam h1' = 0 := by linear_combination -e'
    rcases mul_eq_zero.mp h4 with h | h
    · norm_num at h
    · exact hl1 h
  obtain ⟨h, ⟨hWh, hSh⟩, hlam⟩ := (L _ hHom).2 g₀ hg₀F hg2 hnInv 0 W hWo ⟨h1, hW1, hS1⟩
  have hgood := hWg h ⟨hWh, hSh⟩
  obtain ⟨-, -, -, -, hGG⟩ := G_facts d9 d10 hc' hg₀F hg₀ hω hSh
  refine ⟨h, hSh, fun h0 => hlam (by simp [h0]), ?_, ?_⟩
  · rw [pow_two]
    have hxkk : (h * g₀) * (h * g₀) ∈ Gal d7.kk := gal_anti (ArtinGaloisProofs.InducedMonomialMatrix.frakK_le_K d9) (gK _ hGG)
    have hD : ∀ y, (d8.s y)⁻¹ * ((h * g₀) * (h * g₀)) * d8.s y ∈ Gal d7.frakKCompositumM := fun y =>
      inv_conj_mem_gal_kM_of_mem_gal_kk d9 (d8.cos.1 y) hGG
    rw [ArtinGaloisProofs.InducedMonomialMatrix.r0_eq hxkk, ArtinGaloisProofs.InducedMonomialMatrix.mono_diag d8.cos.2.1 hD]
    have hσ : ∀ a, ∃ y, (d8.s y)⁻¹ * tt a ∈ Gal d7.frakKCompositumM := fun a =>
      d8.cos.2.2 (tt a) (gal_anti (ArtinGaloisProofs.InducedMonomialMatrix.frakK_le_compositum d9) (htt.1 a))
    choose σ hσ using hσ
    have σinj : Function.Injective σ := by
      intro a b hab
      have e1 : (tt a)⁻¹ * tt b = ((d8.s (σ a))⁻¹ * tt a)⁻¹ * ((d8.s (σ b))⁻¹ * tt b) := by rw [hab]; group
      refine htt.2.1 a b (gal_sup.mpr ⟨mul_mem (inv_mem (htt.1 a)) (htt.1 b), ?_⟩)
      rw [e1]
      exact gal_anti (le_sup_right : d6.M ≤ d7.kk ⊔ d6.M) (mul_mem (inv_mem (hσ a)) (hσ b))
    have σsurj := Finite.injective_iff_surjective.mp σinj
    have hmul : ∀ a ∈ Gal d7.frakKCompositumM, ∀ b ∈ Gal d7.frakKCompositumM,
        (d8.ψ (a * b)).val 0 0 = (d8.ψ a).val 0 0 * (d8.ψ b).val 0 0 := fun a ha b hb => ArtinGaloisProofs.InducedMonomialMatrix.psi_mul ha hb
    have hne : ∀ a ∈ Gal d7.frakKCompositumM, (d8.ψ a).val 0 0 ≠ 0 := fun a _ => ArtinGaloisProofs.InducedMonomialMatrix.psi_ne a
    have hval : ∀ a, (d8.ψ ((d8.s (σ a))⁻¹ * ((h * g₀) * (h * g₀)) * d8.s (σ a))).val 0 0 =
        ArtinGaloisProofs.HodgeTateWeightRelation.v d8 (tt a) ((h * g₀) * (h * g₀)) := by
      intro a
      have hcj := ArtinGaloisProofs.InducedMonomialMatrix.chi_conj (χ := fun u => (d8.ψ u).val 0 0) hmul hne (hσ a) (hD (σ a))
      unfold ArtinGaloisProofs.HodgeTateWeightRelation.v
      rw [show (tt a)⁻¹ * ((h * g₀) * (h * g₀)) * tt a = ((d8.s (σ a))⁻¹ * tt a)⁻¹ *
        ((d8.s (σ a))⁻¹ * ((h * g₀) * (h * g₀)) * d8.s (σ a)) * ((d8.s (σ a))⁻¹ * tt a) by group]
      exact hcj.symm
    refine rootMultiplicity_one_charpoly_diagonal _ (σ a0) ?_ ?_
    · show (d8.ψ ((d8.s (σ a0))⁻¹ * ((h * g₀) * (h * g₀)) * d8.s (σ a0))).val 0 0 = 1
      rw [hval]
      exact v_fix h7 d9 hc' (gal_anti (ArtinGaloisProofs.HodgeTateWeightRelation.compositum_le_base_sup_auxiliaryField_sup d9) (fixε hc'F hc'0 h hSh (hc'G h hSh)).1)
        (htt.1 a0) hGG
    · intro y hy
      obtain ⟨a, rfl⟩ := σsurj y
      have ha : a ≠ a0 := fun e => hy (by rw [e])
      show (d8.ψ ((d8.s (σ a))⁻¹ * ((h * g₀) * (h * g₀)) * d8.s (σ a))).val 0 0 ≠ 1
      rw [hval]
      exact (hgood.1 a).resolve_left ha
  · rw [pow_two]
    have e : Vax tt (d2.k ⊔ d9.F ⊔ d6.M) aw ((h * g₀) * (h * g₀)) =
        ArtinGaloisProofs.InducedMonomialMatrix.mono (Gal (d2.k ⊔ d9.F ⊔ d6.M)) tt (universalCharacterModP aw) ((h * g₀) * (h * g₀)) := rfl
    rw [e, ArtinGaloisProofs.InducedMonomialMatrix.mono_diag htt.2.1 fun y => inv_conj_mem_gal_k_sup_F_sup_M d9 (htt.1 y) hGG]
    refine rootMultiplicity_one_charpoly_diagonal _ a0 ?_ ?_
    · show ArtinGaloisProofs.InducedMonomialMatrix.BinomialProductSeriesModP (aw ((tt a0)⁻¹ * ((h * g₀) * (h * g₀)) * tt a0)) = 1
      rw [aw_conj_sq_eq_zero d9 hW (fixε hcF hc0 h hSh (hcG h hSh)).1 (htt.1 a0) hGG]
      exact Xs_at_zero
    · intro a ha
      show ArtinGaloisProofs.InducedMonomialMatrix.BinomialProductSeriesModP (aw ((tt a)⁻¹ * ((h * g₀) * (h * g₀)) * tt a)) ≠ 1
      exact Xs_ne_one_of_ne_zero ((hgood.2 a).resolve_left ha)

end ArtinGaloisProofs.ReflectionFixedIndex
