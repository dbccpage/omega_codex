import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalProperties.ConjugateDual
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.LinkedForms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.EllipticComponent
set_option autoImplicit false
open scoped NumberField Classical Matrix Pointwise
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid
noncomputable section
namespace ArtinGaloisProofs.FormLocalProperties
variable {p : ℕ} [Fact p.Prime]

theorem hecke_zero {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) :
    RegularReciprocity.St.heckePoly 0 v a = AutomorphicRepresentationsGL.polyOf a := by
  simp [RegularReciprocity.St.heckePoly, AutomorphicRepresentationsGL.polyOf]

theorem map_symm_map (ι : Ql p ≃+* ℂ) (q : Polynomial ℂ) : (q.map ι.symm.toRingHom).map ι.toRingHom = q := by
  rw [Polynomial.map_map]
  have : ι.toRingHom.comp ι.symm.toRingHom = RingHom.id ℂ := by ext z; simp
  rw [this, Polynomial.map_id]

theorem polyOf_map_symm (ι : Ql p ≃+* ℂ) (a : Multiset ℂ) :
    (AutomorphicRepresentationsGL.polyOf a).map ι.symm.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (a.map ι.symm) := by
  simp [AutomorphicRepresentationsGL.polyOf, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def]

theorem pol_map (ι : Ql p ≃+* ℂ) (M : Multiset (Ql p)) :
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M).map ι.toRingHom = AutomorphicRepresentationsGL.polyOf (M.map ι) := by
  simp [AutomorphicRepresentationsGL.polyOf, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def]

theorem frob_poly {F : Fld} [NumberField F] {n : ℕ} {ι : Ql p ≃+* ℂ} {ρ : Rep p n} {P : Ideal Zb} {v : RamanujanSelberg.Pl F}
    {a : Multiset ℂ} (h : RegularReciprocity.St.MatchAt ι ((n : ℤ) - 1) ρ P v a) {φ : AbsGaloisRat} (hφ : IsFrob F P φ) :
    (ρ φ⁻¹).val.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (a.map ι.symm) := by
  rw [h φ hφ, sub_self, hecke_zero, polyOf_map_symm]

theorem frobenius_charpoly_inverseTranspose {n : ℕ} (ι : Ql p ≃+* ℂ) {A : GL (Fin n) (Ql p)} {a : Multiset ℂ}
    (h : A.val.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((a.map (·⁻¹)).map ι.symm)) :
    (inverseTransposeGL₃ A).val.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.polyOf a := by
  rw [inverseTransposeGL_val, Matrix.charpoly_transpose, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_inv₂ h (Units.mul_inv A), pol_map]
  simp only [Multiset.map_map, Function.comp_def]
  congr 1
  conv_rhs => rw [← Multiset.map_id a]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [map_inv₀]

variable {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2}

theorem conj_mem_inertia_inv_smul {c g : AbsGaloisRat} {P : Ideal Zb} (hg : g ∈ Ine P) : c⁻¹ * g * c ∈ Ine (c⁻¹ • P) := by
  rw [Ine, AddSubgroup.mem_inertia] at hg ⊢
  intro x
  change (c⁻¹ * g * c) • x - x ∈ c⁻¹ • P
  rw [Ideal.mem_inv_pointwise_smul_iff, smul_sub, ← mul_smul, show c * (c⁻¹ * g * c) = g * c by group, mul_smul]
  exact hg (c • x)

theorem conjSelfDual₂ (hBA : ArtinGalois.AutomorphyLiftingGlobalData.UnramifiedSatakeCompatibility) (hch : CharactersWithLocalConditions.Chebotarev) (d4 : I4 d3) : IsConjugateSelfDual₃ d2.k d4.r := by
  haveI := d4.cm
  have hl := d4.linked
  have hrep := isRep d4
  have hss : RegularReciprocity.St.IsSemisimpleOver d2.k d4.r := hl.bel.2.2.1
  intro c hc
  have hci := cc_inv hc
  let good : RamanujanSelberg.Pl d2.k → Prop := fun v => ∃ a, RamanujanSelberg.Sat v d4.f.φ a ∧
    ∀ v', UnitaryTraceFormula.IsConjugatePlace v v' → RamanujanSelberg.Sat v' d4.f.φ (a.map (·⁻¹))
  have hgood : {v | ¬ good v}.Finite := Filter.eventually_cofinite.1 hl.pol.2.2
  let Sp : Ideal Zb → Multiset ℂ → Prop := fun P a => ∃ v : RamanujanSelberg.Pl d2.k, v.asIdeal = P.under (𝓞 d2.k) ∧
    RamanujanSelberg.Sat v d4.f.φ a ∧ ∀ v', UnitaryTraceFormula.IsConjugatePlace v v' → RamanujanSelberg.Sat v' d4.f.φ (a.map (·⁻¹))
  let tt : Ideal Zb → Multiset ℂ := fun P => Classical.epsilon (Sp P)
  let B : Finset ℕ := insert p (hgood.toFinset.biUnion fun v => (Ideal.absNorm v.asIdeal).primeFactors)
  have key : ∀ P : Ideal Zb, P.IsMaximal → AutomorphyLiftingStatement.Off B P → (p : Zb) ∉ P ∧ Sp P (tt P) := by
    intro P hP hoff
    have hp : (p : Zb) ∉ P := hoff p (Finset.mem_insert_self _ _) Fact.out
    refine ⟨hp, ?_⟩
    obtain ⟨v, hv⟩ := ArtinGaloisProofs.B3low.exists_place_under_of_isMaximal d2.k hP
    have hg : good v := by
      by_contra hb
      have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
      set m := Ideal.absNorm v.asIdeal with hmdef
      have hm : ((m : ℕ) : 𝓞 d2.k) ∈ v.asIdeal := Ideal.absNorm_mem _
      have hmP : ((m : ℕ) : Zb) ∈ P := by
        rw [hv, Ideal.mem_comap, map_natCast] at hm; exact hm
      obtain ⟨l, hl1, hl2⟩ := ArtinGaloisProofs.B3low.prime_in_of_mem hP.isPrime h0 hmP
      exact hoff l (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨v, hgood.mem_toFinset.2 hb, hl1⟩))
        (Nat.prime_of_mem_primeFactors hl1) hl2
    obtain ⟨a, ha⟩ := hg
    exact Classical.epsilon_spec (p := Sp P) ⟨a, v, hv.symm ▸ rfl, ha⟩
  let R' : Rep p d4.f.n := fun g => inverseTransposeGL₃ (d4.r (c * g * c))
  have hFr : AutomorphicRepresentationsGL.HasFr d2.k d3.ι d4.r tt := by
    refine ⟨B, fun P hP hoff => ?_⟩
    obtain ⟨hp, v, hv, hsat, -⟩ := key P hP hoff
    obtain ⟨hunr, hmatch⟩ := (hBA p d2.k d3.ι d4.f d4.r P v (tt P) hl.bel hP hv
      (ArtinGaloisProofs.B3low.satOf_of_sat hl.pol.1 d4.f.cusp hsat)).1 hp
    refine ⟨hunr, fun φ hφ => ?_⟩
    rw [frob_poly hmatch hφ, pol_map]
    simp [Multiset.map_map]
  have hFr' : AutomorphicRepresentationsGL.HasFr d2.k d3.ι R' tt := by
    refine ⟨B, fun P hP hoff => ?_⟩
    obtain ⟨hp, v, hv, hsat, hconj⟩ := key P hP hoff
    obtain ⟨v', hvv'⟩ := ArtinGaloisProofs.B3low.conj_exists v
    have hQ : (c⁻¹ • P).under (𝓞 d2.k) = v'.asIdeal := by
      rw [hci]; exact ArtinGaloisProofs.B3low.conj_under hc hvv' hv.symm
    have hQm : (c⁻¹ • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ Zb c⁻¹)
    have hpQ : (p : Zb) ∉ c⁻¹ • P := by rw [UnitarySimilitudeShimura.SemisimpleMatrixFamilies.nat_c]; exact hp
    obtain ⟨hunr', hmatch'⟩ := (hBA p d2.k d3.ι d4.f d4.r (c⁻¹ • P) v' ((tt P).map (·⁻¹)) hl.bel hQm hQ.symm
      (ArtinGaloisProofs.B3low.satOf_of_sat hl.pol.1 d4.f.cusp (hconj v' hvv'))).1 hpQ
    refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
    · have e : c * g * c = c⁻¹ * g * c := by rw [hci]
      show inverseTransposeGL₃ (d4.r (c * g * c)) = 1
      rw [e, hunr' _ ⟨conj_mem_inertia_inv_smul hg.1, by rw [← e]; exact complexConj_mul_mul_mem_gal₃ hc hg.2⟩, inverseTransposeGL_one]
    · have hm : c⁻¹ * φ * c ∈ Gal d2.k := by rw [hci]; exact complexConj_mul_mul_mem_gal₃ hc hφ.1
      have hq : Nat.card (𝓞 d2.k ⧸ (c⁻¹ • P).under (𝓞 d2.k)) = Nat.card (𝓞 d2.k ⧸ P.under (𝓞 d2.k)) := by
        have := ArtinGaloisProofs.B3low.absNorm_conj hvv'
        rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply] at this
        rw [hQ, ← hv]
        exact this
      have hφ' := UnitarySimilitudeShimura.SemisimpleMatrixFamilies.frob_c hφ hm hq
      have e : c * φ⁻¹ * c = (c⁻¹ * φ * c)⁻¹ := by rw [mul_inv_rev, mul_inv_rev, inv_inv, hci, mul_assoc]
      show (inverseTransposeGL₃ (d4.r (c * φ⁻¹ * c))).val.charpoly.map _ = _
      rw [e]
      exact frobenius_charpoly_inverseTranspose d3.ι (frob_poly hmatch' hφ')
  obtain ⟨hRQ', hS'⟩ := dual_rep hrep hss hc
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev hch d4.f.n p d2.k d3.ι d4.r R' tt inferInstance ⟨hrep.1, hrep.2⟩ hRQ'
    (fun V hV => hss V hV) hS' hFr hFr'
  refine ⟨inverseTransposeGL₃ X⁻¹, fun g hg => ?_⟩
  have hY : (inverseTransposeGL₃ X⁻¹).val = X.valᵀ := by rw [inverseTransposeGL_val, inv_inv]
  rw [hY]
  have e1 : ((d4.r (c * g * c))⁻¹).val = (X⁻¹).valᵀ * (d4.r g).valᵀ * X.valᵀ := by
    have := congrArg (fun M => Mᵀ) (congrArg Units.val (hX g hg))
    simp only [R', inverseTransposeGL_val, Matrix.transpose_transpose, Units.val_mul, Matrix.transpose_mul] at this
    rw [this, Matrix.mul_assoc]
  have e2 : X.valᵀ * (X⁻¹).valᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  calc (d4.r g).valᵀ * X.valᵀ * (d4.r (c * g * c)).val
      = (X.valᵀ * (X⁻¹).valᵀ) * (d4.r g).valᵀ * X.valᵀ * (d4.r (c * g * c)).val := by rw [e2, Matrix.one_mul]
    _ = X.valᵀ * ((X⁻¹).valᵀ * (d4.r g).valᵀ * X.valᵀ) * (d4.r (c * g * c)).val := by
        simp only [Matrix.mul_assoc]
    _ = X.valᵀ := by rw [← e1, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

end ArtinGaloisProofs.FormLocalProperties
