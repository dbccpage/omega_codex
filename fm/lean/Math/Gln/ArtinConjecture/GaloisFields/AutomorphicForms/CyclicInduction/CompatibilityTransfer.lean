import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.RankOneClassFieldTheory
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.TameInertiaCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.WeilRestriction
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.RankOneHeckeRestriction
open DworkFamily.St (Fld Qb AbsGaloisRat Rep Ql)
open LocalCorrespondence (lf)

theorem q_two {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) : 2 ≤ (lf v).q := by
  show 2 ≤ Ideal.absNorm v.asIdeal
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem weilDeligne_iso_refl {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : V.Iso V := ⟨1, by simp, fun _ => by simp⟩

theorem loc_tr {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K0 K : Fld} [NumberField K0] [NumberField K] (h : K0 ≤ K)
    (ρ : Rep p 1) (χ0 : RamanujanSelberg.G K0 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ0) (χ : RamanujanSelberg.G K 1 → ℂ)
    (hLLC : LocalCorrespondence.LLC) (hSMO : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (hB : ArtinGalois.Aut.Belongs ι ⟨1, one_pos, χ0, hχ⟩ ρ)
    (hCu0 : ArtinGalois.Fam.IsAlmostSphericalCuspForm χ0) (hCu : ArtinGalois.Fam.IsAlmostSphericalCuspForm χ)
    (hres : ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (w : RamanujanSelberg.Pl K0) (w' : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf w) (lf w')) V V',
      ArtinGalois.Fam.EOv h e → ArtinGalois.Aut.HasFiniteLocalParameter r w χ0 V → LocalCorrespondence.WD.IsRes e V V' → ArtinGalois.Aut.HasFiniteLocalParameter r w' χ V') :
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (w : RamanujanSelberg.Pl K) (V : LocalCorrespondence.WD (lf w) 1) (i : Qb →+* (lf w).Kb),
      (p : 𝓞 K) ∉ w.asIdeal → ArtinGalois.Aut.HasFiniteLocalParameter r w χ V → RegularReciprocity.St.Over w i → RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0 := by
  intro ar ε r hL w V i hp hV hi
  letI : Algebra K0 K := (IntermediateField.inclusion h).toRingHom.toAlgebra
  obtain ⟨-, ⟨hCuspFormExistsEveryRank, hSatakeInfCharWellDefined, hRankOneCuspFormHeckeCharacter⟩, -⟩ := hLLC
  set v : RamanujanSelberg.Pl K0 := w.under (𝓞 K0) with hv
  obtain ⟨e, he⟩ : ∃ e : LocalCorrespondence.Ext (lf v) (lf w), e.Over := hRankOneCuspFormHeckeCharacter K0 K w
  have hEO : ArtinGalois.Fam.EOv h e := he
  have hpv : (p : 𝓞 K0) ∉ v.asIdeal := by
    intro hm
    apply hp
    have : algebraMap (𝓞 K0) (𝓞 K) (p : 𝓞 K0) ∈ w.asIdeal := hm
    rwa [map_natCast] at this
  obtain ⟨V0, σ0, hσ0, -⟩ := ((hSMO K0 1 χ0 one_pos hCu0).1 ar ε r hL v).1
  let i0 : Qb →+* (lf v).Kb := e.b.symm.toRingHom.comp i
  have hi0 : RegularReciprocity.St.Over v i0 := by
    intro a
    have h1 := hi (IntermediateField.inclusion h a)
    have h2 := he a
    show e.b.symm (i (a : Qb)) = _
    have h3 : i (a : Qb) = e.b (algebraMap (lf v).K (lf v).Kb (algebraMap K0 (lf v).K a)) := by
      rw [e.comm, h2]
      exact h1
    rw [h3, RingEquiv.symm_apply_apply]
  have hW0 := (hB.2.2.2 ar ε r hL v σ0 i0 hσ0 hi0).1 hpv
  have hπ := hSatakeInfCharWellDefined _ _ e
  have hcop : ∀ n, Nat.Coprime (lf v).q n → Nat.Coprime (lf w).q n := by
    intro n hn
    have hpr : (v.asIdeal).IsPrime := v.isPrime
    haveI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    have := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal v.asIdeal hpr v.ne_bot
    show Nat.Coprime (Ideal.absNorm w.asIdeal) n
    rw [this]
    exact Nat.Coprime.pow_left _ hn
  let V' := restrictRankOneWD e hπ (q_two v) hcop (r _ _ σ0)
  have hV' : ArtinGalois.Aut.HasFiniteLocalParameter r w χ V' :=
    hres ar ε r hL v w e (r _ _ σ0) V' hEO ⟨σ0, hσ0, weilDeligne_iso_refl _⟩ (restrictRankOneWD_res e hπ (q_two v) hcop _)
  have hiso := ((hSMO K 1 χ one_pos hCu).1 ar ε r hL w).2.1 V' V hV' hV
  obtain ⟨Φ, hΦ⟩ := (hCuspFormExistsEveryRank (lf w)).2.2
  obtain ⟨t, ht1, ht2, ht3⟩ := t_ex (p := p) w hp
  refine isWeilDeligne_of_rank_one Φ hΦ t ht1 ht2 ht3 fun w' g hg => ?_
  rw [iso1 hiso w']
  show (r _ _ σ0).ρ (pi e hπ w') 0 0 = _
  apply entry_eq_of_isWeilDeligneAwayFromP hW0
  intro z
  have hs := pi_spec e hπ w' (e.b.symm (i z))
  rw [RingEquiv.apply_symm_apply] at hs
  show e.b.symm (i (g z)) = (pi e hπ w').1.1 (e.b.symm (i z))
  rw [hg z, ← hs, RingEquiv.symm_apply_apply]
end ArtinGaloisProofs.RankOneHeckeRestriction
