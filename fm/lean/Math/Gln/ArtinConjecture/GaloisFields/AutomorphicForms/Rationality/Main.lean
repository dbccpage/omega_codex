import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.FixedTraces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.FrobeniusTraces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.SatakeAndInfinity

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam
noncomputable section
namespace ArtinGaloisProofs.DescentRationality

theorem rat [CanP] (Hi : AutomorphicInputs) (Hd : DescentsExistUnique) (Hf : DescentsToralLevelZero) : DescentRationality := by
  intro B D A η φ E hOK hS hA hD hV w a i hw ha
  refine mem_of_fixed E fun σ hσ => ?_
  set τ : ℂ ≃+* ℂ := (B.iC.symm.trans σ).trans B.iC with hτ
  have hM : A.Mid D.K := by
    obtain ⟨s, hs, hc, ho⟩ := A.onto 1 1 (Or.inl rfl)
    exact ⟨⟨kF_le, s, hs, hc, ho⟩, le_sup_left⟩
  obtain ⟨hη, j, χ, hj, hχ⟩ := hA
  obtain ⟨w0, hw0⟩ := exists_place B D.K
  have hCu : IsAlmostSphericalCuspForm φ := ⟨hD.1, (hD.2.1 w0 hw0).1⟩
  let χ' : Arith (D.noR D.K hM.1.1) :=
    { μ := χ.μ
      δ := 1
      cμ := χ.cμ
      cδ := continuous_const
      fδ := IsOfFinOrder.one
      χ := χ.χ
      fχ := χ.fχ
      m := χ.m
      m0 := χ.m0
      eq := χ.eq }
  have hF := (Hf B D A η ⟨hη, j, χ, hj, hχ⟩ hOK hS D.K hM φ hD).2.2.2.2.2 j χ' hj hχ
  obtain ⟨φ', hφ', hsat'⟩ := Hi.rat B (D.noR D.K hM.1.1) φ hCu (exists_regular_parameter_of_weight hF.2.2.1) τ
  have hN : 0 < D.N := by show 0 < B.p; have := B.h7; omega
  obtain ⟨ψ, -, hψ, hψsat⟩ := (Hi.smo D.K D.N φ' hN hφ').2.2
  have conj : ∀ u b, SatAt u φ b → RamanujanSelberg.Sat u ψ (b.map τ) := fun u b hb => by
    obtain ⟨b', hb', he⟩ := hsat' u b hb
    have hcard : b'.card = (b.map τ).card := by
      obtain ⟨x, -, -, hx⟩ := hb
      obtain ⟨y, -, -, hy⟩ := hb'
      rw [Multiset.card_map, sat_card hx, sat_card hy]
    have : b' = b.map τ := eq_of_esymm hcard fun k _ => by rw [esymm_map, he k]
    exact this ▸ hψsat u b' hb'
  have hD' : A.IsDescE η D.K ψ := by
    refine ⟨hψ.1, fun u hu => ?_, ?_⟩
    · obtain ⟨-, x, hx, hx0, b, hb⟩ := hD.2.1 u hu
      exact ⟨hψ.2, ψ, self_mem_span_of_cuspidal hψ, hψ.1.ne, _, conj u b ⟨x, hx, hx0, hb⟩⟩
    · have hp0 : ∀ᶠ u : RamanujanSelberg.Pl D.K in cofinite, (B.p : 𝓞 D.K) ∉ u.asIdeal := by
        rw [Filter.eventually_cofinite]
        simp only [not_not]
        refine (Ideal.finite_factors (I := Ideal.span {(B.p : 𝓞 D.K)}) ?_).subset fun u hu => ?_
        · simpa using B.fp.out.ne_zero
        · exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hu)
      filter_upwards [hD.2.2, hCu.2, hp0] with u hu ⟨b, hb⟩ hpu P f b' hP hf hb'
      obtain rfl := sat_unique hψ.1.ne hb' (conj u b (satAt_of_sat hCu hb))
      obtain ⟨e1, e2⟩ := hu P f b hP hf hb
      have hpP : (B.p : Zb) ∉ P := fun h => hpu (by
        rw [← hP.2, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h)
      set Mx := (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹).val with hMx
      have tr : ∀ e k : ℕ, σ ((Mx ^ e) ^ k).trace = ((Mx ^ e) ^ k).trace := fun e k => by
        rw [← pow_mul]
        exact hσ _ (trace_pow_mem A η hη hV hP.1 hpP hf _)
      constructor
      · rw [show (b.map τ).prod = τ b.prod from (map_multiset_prod τ b).symm, hτ]
        simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
        rw [e1]
        have := (fixed_rev B.iC σ (Mx ^ 1) fun k _ => tr 1 k).2
        rwa [pow_one] at this
      · set e := if A.ω f = 1 then 1 else 2
        have : (b.map τ).map (· ^ e) = (b.map (· ^ e)).map τ := by
          simp [Multiset.map_map]
        rw [this, hτ, hp_map, e2]
        exact (fixed_rev B.iC σ (Mx ^ e) fun k _ => tr e k).1
  have hSp : ArtinGalois.Aut.SatakeSpan ψ = ArtinGalois.Aut.SatakeSpan φ := (Hd B D A η ⟨hη, j, χ, hj, hχ⟩ D.K hM).2.1 ψ φ hD' hD
  obtain ⟨ψ0, -, hψ0, hψ0sat⟩ := (Hi.smo D.K D.N φ hN hCu).2.2
  have h1 : SatAt w φ (a.map τ) := ⟨ψ, hSp ▸ self_mem_span_of_cuspidal hψ, hψ.1.ne, conj w a ha⟩
  have h2 : a.map τ = a := sat_unique hψ0.1.ne (hψ0sat w _ h1) (hψ0sat w a ha)
  have h3 := hp_map B σ a
  rw [← hτ, h2] at h3
  conv_rhs => rw [h3]
  rw [coeff_map]
  rfl

end ArtinGaloisProofs.DescentRationality

theorem ArtinGalois.Fam.familyRationalityImplication_holds : ArtinGalois.Fam.FamilyRationalityImplication := fun Hi Hd Hf => ArtinGaloisProofs.DescentRationality.rat Hi Hd Hf
