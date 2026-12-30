import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistsAndDuals.TwistParameters
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompatibilityUnderTwist

theorem tensor_cast_rank {F : Type} [Field F] [NumberField F] {n N : ℕ} (h : n * 1 = N) (ψ : AutomorphicRepresentation.Fam F n) (ψc : AutomorphicRepresentation.Fam F 1)
    (χ' : AutomorphicRepresentation.Fam F (n * 1)) (hT : ψ.IsTensorFamily ψc χ') :
    (∀ v, (ψ.fin v).IsTensorProductWD (ψc.fin v) ((h ▸ χ').fin v)) ∧
      ∀ τ, Nonempty (((h ▸ χ').inf τ).Equiv ((ψ.inf τ).tprod (ψc.inf τ))) := by
  subst h; exact hT

theorem tw_tw (L2 : ArtinGalois.LocalGlobalInputs.Lent2) (hB : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] (f g : RamanujanSelberg.Form F) (φ η : ArtinGalois.Par.Fam F) (hf : ArtinGalois.Par.OfForm r f φ)
    (hg : ArtinGalois.Aut.Sph g.φ) (χ : RamanujanSelberg.Form F) (c : ArtinGalois.Par.Fam F) (hχ : χ.n = 1) (hc : ArtinGalois.Par.OfForm r χ c)
    (hT : ArtinGalois.Par.IsTensorFamily₃ φ c η) (hAE : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum g) (ArtinGalois.Pair.cuspFormDatum f * ArtinGalois.Pair.cuspFormDatum χ)) :
    ArtinGalois.Par.OfForm r g η := by
  haveI : Infinite (RamanujanSelberg.Pl F) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨nf, pf, φf, cf⟩ := f
  obtain ⟨ng, pg, φg, cg⟩ := g
  obtain ⟨nx, px, φx, cx⟩ := χ
  change nx = 1 at hχ
  subst hχ
  obtain ⟨m, finφ, reφ, coφ, dRφ, dCφ, unrφ⟩ := φ
  obtain ⟨mc, finc, rec, coc, dRc, dCc, unrc⟩ := c
  obtain ⟨h1, π, ψ, ⟨hcu, hun, hsat⟩, hrec, hX⟩ := hf
  change nf = m at h1
  subst m
  obtain ⟨h2, πc, ψc, ⟨hcuc, hunc, hsatc⟩, hrecc, hXc⟩ := hc
  change 1 = mc at h2
  subst mc
  have hXf : ArtinGalois.Par.IsSameParameterFamily ⟨nf, finφ, reφ, coφ, dRφ, dCφ, unrφ⟩ ψ := hX
  have hXc' : ArtinGalois.Par.IsSameParameterFamily ⟨1, finc, rec, coc, dRc, dCc, unrc⟩ ψc := hXc
  obtain ⟨h3, χ', hTen, hXη⟩ := (hB F).2.2.2 ⟨nf, finφ, reφ, coφ, dRφ, dCφ, unrφ⟩ ⟨1, finc, rec, coc, dRc, dCc, unrc⟩ η ψ ψc hXf hXc' hT
  obtain ⟨m', finη, reη, coη, dRη, dCη, unrη⟩ := η
  change nf * 1 = m' at h3
  have hm : nf = m' := by rw [← h3, Nat.mul_one]
  subst hm
  have hAE' : ∀ᶠ v in cofinite, ∀ m, 0 < m →
      ArtinGalois.Pair.ps (ArtinGalois.Pair.sat φg v) m = ArtinGalois.Pair.ps (ArtinGalois.Pair.sat φf v) m * ArtinGalois.Pair.ps (ArtinGalois.Pair.sat φx v) m := hAE
  have hng : nf = ng := by
    obtain ⟨v, ⟨a0, hfa, -⟩, ⟨c0, hxc, -⟩, ⟨b, hgb⟩, hps⟩ := (hsat.and (hsatc.and (hg.and hAE'))).exists
    obtain ⟨z, rfl⟩ : ∃ z, c0 = {z} := Multiset.card_eq_one.1 hxc.1
    have h0a : (0 : ℂ) ∉ a0.map (· * z) := fun h => by
      obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 h
      have hz : z ≠ 0 := fun e' => ArtinGaloisProofs.WeakTransferDataEquality.sat_zero cx.ne hxc (by simp [e'])
      have hy0 : y = 0 := (mul_eq_zero.1 e).resolve_right hz
      exact ArtinGaloisProofs.WeakTransferDataEquality.sat_zero cf.ne hfa (hy0 ▸ hy)
    have e := ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero cg.ne hgb) h0a fun m hm => by
      have := hps m hm
      rw [sat_of cg hgb, sat_of cf hfa, sat_of cx hxc] at this
      rw [this, ps_mul_single]
    have := congrArg Multiset.card e
    rw [Multiset.card_map, hgb.1, hfa.1] at this
    exact this.symm
  subst hng
  obtain ⟨hfin, hinf⟩ := tensor_cast_rank h3 ψ ψc χ' hTen
  obtain ⟨ρ, hρc, hρu, hρs, hρr⟩ := tw_core L2 hL pg cf cg cx π ψ πc ψc (h3 ▸ χ') hsat hcu hun hrec hsatc hcuc hunc
    hrecc hfin hinf hg hAE'
  exact ⟨rfl, ρ, (h3 ▸ χ' : AutomorphicRepresentation.Fam F nf), ⟨hρc, hρu, hρs⟩, hρr, hXη⟩
end ArtinGaloisProofs.CompatibilityUnderTwist
