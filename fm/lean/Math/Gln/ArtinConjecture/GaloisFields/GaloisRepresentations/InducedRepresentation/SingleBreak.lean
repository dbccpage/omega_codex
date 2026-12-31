import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedRepresentation.WeightStep
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Pointwise
open DworkFamily.St ArtinGalois.Data RegularReciprocity.PadicHodgeComparison
noncomputable section
namespace ArtinGaloisProofs.B3tau
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff gal_le IsDeRhamWithHodgeTateWeights val_indRep_diag trans_F same_smul)
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem same_E (d3 : I3 p d1 d2) {P : Ideal Zb} (h : LieOverSamePlace d2.k P d3.v0 ∨ LieOverSamePlace d2.k P d3.v1) :
    LieOverSamePlace d2.E P d3.P := by
  rcases h with h | h
  · exact (ArtinGaloisProofs.InducedRepresentationBreaks.samePl_mono E_le_k h).trans d3.e0
  · exact (ArtinGaloisProofs.InducedRepresentationBreaks.samePl_mono E_le_k h).trans d3.e1

theorem ind_gam {j : Qb →+* Ql p} {P : Ideal Zb} (hj : Ind j P) (γ : Γ p) :
    Ind ((γ : Ql p →+* Ql p).comp j) P := by
  have hd : res j γ ∈ DecompositionGroupAt P := ((ctx p).tr.range P j hj).le ⟨γ, rfl⟩
  have e : (γ : Ql p →+* Ql p).comp j = j.comp (res j γ : Qb →+* Qb) :=
    RingHom.ext fun x => (res_spec' j γ x).symm
  rw [e]
  have h := ind_comp hj (res j γ)
  rwa [show (res j γ)⁻¹ • P = P from inv_mem hd] at h

section brk
variable (S : InductionData p d2) (d3 : I3 p d1 d2) (κ : ℕ) (g₀ g₁ : AbsGaloisRat) {ψ : Rep p 1}

theorem break_iff_weights_lt (h11 : ArtinGalois.Data.B1_1) (hκ : 0 < κ) (hψ : IsRep S.InducingField ψ)
    (htp : ∀ Q j, Ind j Q → (∀ x ∈ d2.E, j x = d3.j x) →
      IsDeRhamWithHodgeTateWeights (localGaloisSubgroup j S.InducingField Q) (pullbackToLocalGalois j ψ) fun γ => {-(w S d3 κ g₀ g₁ ((γ : Ql p →+* Ql p).comp j))})
    (hcr : ∀ Q j, Over p Q → Ind j Q → IsCrystallineRep (localGaloisSubgroup j S.InducingField Q) (pullbackToLocalGalois j ψ))
    (h0 : g₀⁻¹ • d3.P = d3.v0) (h1 : g₁⁻¹ • d3.P = d3.v1)
    {P : Ideal Zb} {j : Qb →+* Ql p} (hj : Ind j P)
    (hv : LieOverSamePlace d2.k P d3.v0 ∨ LieOverSamePlace d2.k P d3.v1) (i : ℕ) (i0 : 0 < i) (ip : i < p) :
    ArtinGalois.Data.Break (localGaloisSubgroup j d2.k P) (pullbackToLocalGalois j (IndRep S.s S.InducingField ψ)) κ i ↔
      ∃ I : Finset (Fin p), I.card = i ∧ ∀ τ, Ind τ P → ∀ a ∈ I, ∀ b ∉ I,
        w S d3 κ g₀ g₁ (τ.comp (S.s a : Qb →+* Qb)) < w S d3 κ g₀ g₁ (τ.comp (S.s b : Qb →+* Qb)) := by
  have C := ctx p
  have hP : Over p P := ind_max C hj
  have fk : FiniteDimensional ℚ d2.k := inferInstance
  have oH := open_loc C d2.k hj fk
  have e0 := ArtinGaloisProofs.InducedRepresentationBreaks.j_on_E d3 hj (same_E d3 hv)
  have conj : ∀ g, g ∈ DecompositionGroupAt P → g ∈ Gal d2.k → ∀ a, (S.s a)⁻¹ * g * S.s a ∈ Gal S.InducingField := fun g hd hk a =>
    (S.conj_mem_gal_inducingField_iff_of_mem_dec d3 hP hd hk a a).2 rfl
  have le : ∀ a, localGaloisSubgroup j d2.k P ≤ localGaloisSubgroup (j.comp (S.s a : Qb →+* Qb)) S.InducingField ((S.s a)⁻¹ • P) := fun a g hg => by
    refine mem_locR.2 ?_
    rw [res_comp']
    exact ⟨dec_conj _ (mem_locR.1 hg).1, conj _ (mem_locR.1 hg).1 (mem_locR.1 hg).2 a⟩
  have ea : ∀ a, ∀ x ∈ d2.E, (j.comp (S.s a : Qb →+* Qb)) x = d3.j x := fun a x hx => by
    rw [← e0 x hx]
    exact congrArg j (gal_iff.1 (S.s_k a) x (E_le_k hx))
  let χ : Fin p → LocalGaloisMatrixFunction p 1 := fun a => pullbackToLocalGalois (j.comp (S.s a : Qb →+* Qb)) ψ
  let wt : Fin p → Γ p → ℤ := fun a γ => w S d3 κ g₀ g₁ (((γ : Ql p →+* Ql p).comp j).comp (S.s a : Qb →+* Qb))
  have hb : ((p : ℤ) - 1) / 2 = (d3.b : ℤ) := by
    have := d3.hb
    omega
  refine (h11 p p κ (localGaloisSubgroup j d2.k P) χ (pullbackToLocalGalois j (IndRep S.s S.InducingField ψ)) wt hκ oH ?_ ?_ ?_ ?_ i i0 ip).trans ?_
  · intro a
    have hq := ind_comp hj (S.s a)
    have cr := hcr _ _ (ind_max C hq) hq
    exact Or.inl ((loc_move C 1 oH (le a) fun g _ => by simp [χ]).1 cr)
  · intro a γ
    exact ((htp _ _ (ind_comp hj (S.s a)) (ea a)).move oH (le a) fun g _ => rfl).2 γ
  · intro g hg
    have h := mem_locR.1 hg
    change (IndRep S.s S.InducingField ψ (res j g)).val = _
    rw [val_indRep_diag hψ S.cos' h.2 (conj _ h.1 h.2)]
    simp [χ, pullbackToLocalGalois, res_comp']
  · intro γ
    rw [hb]
    exact dist S d3 κ h0 h1 P hP hv _ (ind_gam hj γ)
  · refine exists_congr fun I => and_congr_right fun _ => ⟨fun h τ hτ => ?_, fun h γ => h _ (ind_gam hj γ)⟩
    obtain ⟨γ, hγ⟩ := LarsenPink.exists_gal hP.1 hj hτ
    rw [show τ = (γ : Ql p →+* Ql p).comp j from RingHom.ext fun x => (hγ x).symm]
    exact h γ

theorem least (hκ : 0 < κ) (h0 : g₀⁻¹ • d3.P = d3.v0) (h1 : g₁⁻¹ • d3.P = d3.v1)
    {P : Ideal Zb} (hP : Over p P) (hv : LieOverSamePlace d2.k P d3.v0) :
    ∃ a₀, ∀ τ, Ind τ P → ∀ b, b ≠ a₀ →
      w S d3 κ g₀ g₁ (τ.comp (S.s a₀ : Qb →+* Qb)) < w S d3 κ g₀ g₁ (τ.comp (S.s b : Qb →+* Qb)) := by
  have C := ctx p
  obtain ⟨Pv, oPv, hkk, hw⟩ := small S d3 κ (g₁ := g₁) h0 P hP hv
  have := hP.1
  have := oPv.1
  obtain ⟨g, hg, e⟩ := trans_F d2.k P Pv hkk.symm
  obtain ⟨a, ha⟩ := S.cos'.2.2 g⁻¹ ((Gal d2.k).inv_mem hg)
  refine ⟨a, fun τ hτ b hb => ?_⟩
  have hs : LieOverSamePlace S.InducingField ((S.s a)⁻¹ • P) Pv := by
    have h := same_smul ha Pv
    rw [e, ← mul_smul, inv_mul_cancel_right] at h
    rwa [← e] at h
  have h0' := hw _ _ (ind_comp hτ (S.s a)) (by simpa [e] using hs)
  have hd := dist S d3 κ h0 h1 P hP (Or.inl hv) τ hτ
  have hn : (stepWeights d3.b κ).Nodup :=
    (Finset.Icc _ _).nodup.map fun x y hxy => mul_right_cancel₀ (Int.ne_of_gt (by exact_mod_cast hκ)) hxy
  rw [← hd] at hn
  have ne : w S d3 κ g₀ g₁ (τ.comp (S.s b : Qb →+* Qb)) ≠ w S d3 κ g₀ g₁ (τ.comp (S.s a : Qb →+* Qb)) := fun h =>
    hb (Multiset.inj_on_of_nodup_map hn b (Finset.mem_univ b) a (Finset.mem_univ a) h)
  have hm : w S d3 κ g₀ g₁ (τ.comp (S.s b : Qb →+* Qb)) ∈ stepWeights d3.b κ :=
    hd ▸ Multiset.mem_map_of_mem (fun a => w S d3 κ g₀ g₁ (τ.comp (S.s a : Qb →+* Qb))) (Finset.mem_univ b)
  obtain ⟨x, hx, ex⟩ := Multiset.mem_map.1 hm
  have hx' := (Finset.mem_Icc.1 (Finset.mem_def.2 hx)).1
  rw [h0'] at ne ⊢
  refine lt_of_le_of_ne ?_ ne.symm
  rw [← ex, ← neg_mul]
  exact mul_le_mul_of_nonneg_right hx' (by positivity)

theorem break_induced_iff_eq_one (h11 : ArtinGalois.Data.B1_1) (hκ : 0 < κ) (hψ : IsRep S.InducingField ψ)
    (htp : ∀ Q j, Ind j Q → (∀ x ∈ d2.E, j x = d3.j x) →
      IsDeRhamWithHodgeTateWeights (localGaloisSubgroup j S.InducingField Q) (pullbackToLocalGalois j ψ) fun γ => {-(w S d3 κ g₀ g₁ ((γ : Ql p →+* Ql p).comp j))})
    (hcr : ∀ Q j, Over p Q → Ind j Q → IsCrystallineRep (localGaloisSubgroup j S.InducingField Q) (pullbackToLocalGalois j ψ))
    (h0 : g₀⁻¹ • d3.P = d3.v0) (h1 : g₁⁻¹ • d3.P = d3.v1) {φ₀ φ₁ : AbsGaloisRat}
    (hφ₀ : φ₀ ∈ DecompositionGroupAt d3.v0) (hφ₀k : φ₀ ∉ Gal d2.k) (hφ₁ : φ₁ ∈ DecompositionGroupAt d3.v1) (hφ₁k : φ₁ ∉ Gal d2.k) :
    ∀ j : Qb →+* Ql p, Ind j d3.v0 → ∀ i,
      ArtinGalois.Data.Break (localGaloisSubgroup j d2.k d3.v0) (pullbackToLocalGalois j (IndRep S.s S.InducingField ψ)) κ i ↔ i = 1 := by
  intro j hj i
  have hv : LieOverSamePlace d2.k d3.v0 d3.v0 := rfl
  refine ⟨fun hb => ?_, fun hi => ?_⟩
  · obtain ⟨I, hc, hI⟩ := (break_iff_weights_lt S d3 κ g₀ g₁ h11 hκ hψ htp hcr h0 h1 hj (Or.inl hv) i hb.1 hb.2.1).1 hb
    by_contra hne
    obtain ⟨τ, hτ, a, ha, a', ha', hlt⟩ := large S d3 κ hκ h0 h1 hφ₀ hφ₀k hφ₁ hφ₁k d3.v0 d3.o0 (Or.inl hv) I
      (fun _ => by have := hb.1; omega) (by have := hb.1; omega) (by have := hb.2.1; omega)
    exact lt_asymm hlt (hI τ hτ a ha a' ha')
  · subst hi
    obtain ⟨a₀, h⟩ := least S d3 κ g₀ g₁ hκ h0 h1 d3.o0 hv
    refine (break_iff_weights_lt S d3 κ g₀ g₁ h11 hκ hψ htp hcr h0 h1 hj (Or.inl hv) 1 one_pos (Fact.out : p.Prime).one_lt).2
      ⟨{a₀}, Finset.card_singleton a₀, fun τ hτ a ha b hb => ?_⟩
    rw [Finset.mem_singleton] at ha hb
    subst ha
    exact h τ hτ b hb

end brk
end ArtinGaloisProofs.B3tau
