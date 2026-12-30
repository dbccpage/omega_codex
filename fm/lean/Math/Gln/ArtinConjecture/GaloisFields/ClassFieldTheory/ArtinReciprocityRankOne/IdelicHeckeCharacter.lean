import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.ComplexPlaceIdeles
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.AdicHeckeCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
set_option autoImplicit false
noncomputable section
open NumberField
namespace ArtinGaloisProofs.ArtinMapComparison
open ArtinGalois.Fam.F8B_hk2 (IsUnitaryHeckeCharacter₆ Cen uF uC)
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)

section
variable {K : Type} [Field K] [NumberField K]

def mu (c : (RamanujanSelberg.Ad K)ˣ →* Circle) : WeilDeligneTheory.IdeleGroup₄ K →* ℂˣ :=
  Circle.toUnits.comp (c.comp ArtinGaloisProofs.HeckeCharacterExtension₂.Φ.symm.toMulEquiv.toMonoidHom)

theorem mu_apply (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (a : WeilDeligneTheory.IdeleGroup₄ K) :
    ((mu c a : ℂˣ) : ℂ) = (c (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ.symm a) : ℂ) := rfl

theorem mu_finitePlace_eq (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (v : RamanujanSelberg.Pl K) (x : (v.adicCompletion K)ˣ) :
    ((mu c (WeilDeligneTheory.F.atI v x) : ℂˣ) : ℂ) = (c (uF v x) : ℂ) := by
  rw [mu_apply, ← ideleDecomposition_finitePlaceUnit, ContinuousMulEquiv.symm_apply_apply]

theorem toUnits_cont : Continuous (Circle.toUnits) :=
  Units.continuous_iff.2 ⟨continuous_subtype_val,
    (continuous_subtype_val.comp continuous_inv : Continuous fun z : Circle => ((z⁻¹ : Circle) : ℂ))⟩

theorem mu_cont {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c) : Continuous (mu c) :=
  toUnits_cont.comp (hk.1.comp ArtinGaloisProofs.HeckeCharacterExtension₂.Φ.symm.continuous)

theorem mu_principal_eq_one₂ {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c) (u : Kˣ) : mu c (WeilDeligneTheory.principalIdele₄ K u) = 1 := by
  have e : ArtinGaloisProofs.HeckeCharacterExtension₂.Φ.symm (WeilDeligneTheory.principalIdele₄ K u) = Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom u := by
    show ArtinGaloisProofs.HeckeCharacterExtension₂.Φ.symm (AutomorphicRepresentationsGL.principalIdele₂ K u) = _
    rw [← ArtinGaloisProofs.HeckeCharacterExtension₂.Φ_rat]
    exact ContinuousMulEquiv.symm_apply_apply _ _
  show Circle.toUnits (c (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ.symm (WeilDeligneTheory.principalIdele₄ K u))) = 1
  rw [e, hk.2 u, map_one]

theorem mu_inf [IsTotallyComplex K] {c : (RamanujanSelberg.Ad K)ˣ →* Circle}
    (hc : ∀ (w : InfinitePlace K) (hw : w.IsComplex) (z : ℂˣ), c (uC w hw z) = 1)
    (x : ({w : InfinitePlace K // w.IsReal} → ℝˣ) × ({w : InfinitePlace K // w.IsComplex} → ℂˣ)) :
    mu c (x, 1) = 1 := by
  have e : ((x, 1) : WeilDeligneTheory.IdeleGroup₄ K) =
      ∏ w : {w : InfinitePlace K // w.IsComplex}, ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (uC w.1 w.2 (x.2 w)) := by
    simp_rw [ideleDecomposition_complexPlaceUnit]
    refine Prod.ext (Prod.ext (funext fun r =>
      absurd r.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))) ?_) ?_
    · simp [Prod.fst_prod, Prod.snd_prod, Finset.univ_prod_mulSingle]
    · simp [Prod.snd_prod]
  rw [e, map_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  show Circle.toUnits (c (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ.symm (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ _))) = 1
  rw [ContinuousMulEquiv.symm_apply_apply, hc, map_one]
end

theorem glob (hT : ArtinGalois.Fam.F8B_hk2.HeckeCharTrivialOfAlmostAll) (hCP : ArtinGalois.Fam.F8B_hk2.CenParC) {K : Fld} [NumberField K]
    [IsTotallyComplex K] {χ : RamanujanSelberg.G K 1 → ℂ} (hχ : RamanujanSelberg.IsCuspForm χ) (hS : ArtinGalois.Aut.Sph χ)
    (hP : ∀ e, ArtinGalois.Fam.HasEmbeddingParameter e χ {(0, 0)}) :
    ∃ c : (RamanujanSelberg.Ad K)ˣ →* Circle, (∀ ψ ∈ ArtinGalois.Aut.SatakeSpan χ, Cen ψ c) ∧ ∃ η : Gal K →* ℂˣ,
      IsOpen (η.ker : Set (Gal K)) ∧ (∃ m, 0 < m ∧ ∀ g, η g ^ m = 1) ∧
      ∀ (v : RamanujanSelberg.Pl K) (P : Ideal DworkFamily.St.Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 K) = v.asIdeal)
        (w : (WeilDeligneTheory.Pt.mk K inferInstance v P hP ho).W) (g : Gal K), (g : AbsGaloisRat) = w →
        (η g : ℂ) = (c (uF v (WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk K inferInstance v P hP ho) w)) : ℂ) := by
  obtain ⟨c, hk, hc⟩ := ArtinGaloisProofs.F8B_hk2.cen_exists hχ
  have hcs := ArtinGaloisProofs.F8B_hk2.rig1 hT hχ hS hk hc
  have hinf : ∀ (w : InfinitePlace K) (hw : w.IsComplex) (z : ℂˣ), c (uC w hw z) = 1 := by
    intro w hw z
    obtain ⟨q, hq, hz⟩ := ArtinGaloisProofs.F8B_hk2.typeOf hCP hk hcs ((hP w.embedding w hw).1 rfl)
    have hq' : q = (0, 0) := (Multiset.singleton_inj.1 hq).symm
    subst hq'
    exact Circle.ext (by rw [hz z]; simp [AutomorphicRepresentationsGL.chC])
  have hcont := mu_cont hk
  have hopen : IsOpen ((mu c).ker : Set (WeilDeligneTheory.IdeleGroup₄ K)) :=
    Subgroup.isOpen_of_mem_nhds _ (LocalCoefficients.Gal.open_ker hcont (fun x _ => mu_inf hinf x))
  have hprin : ∀ u, mu c (WeilDeligneTheory.principalIdele₄ K u) = 1 := mu_principal_eq_one₂ hk
  have hfin : (mu c).ker.FiniteIndex :=
    (ClassFieldsTheory.openSub K (mu c).ker hopen).2.2.1 (by rintro _ ⟨u, rfl⟩; exact hprin u)
  have hH : WeilDeligneTheory.T.Hecke := WeilDeligneTheory.hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil
  obtain ⟨η0, N, hN, h1, he⟩ := hH.surj K ℂˣ (mu c) hopen hfin hprin
  let η : Gal K →* ℂˣ := η0
  have hker : IsOpen (η.ker : Set (Gal K)) := by
    have := hN
    exact Subgroup.isOpen_mono (H₁ := (CharactersWithLocalConditions.Gal N).subgroupOf (CharactersWithLocalConditions.Gal K)) (fun g hg => h1 g hg)
      ((CharactersWithLocalConditions.isOpen_Gal N).preimage continuous_subtype_val)
  have hηc : Continuous η := continuous_of_continuousAt_one η (by
    refine ContinuousAt.congr (f := fun _ => (1 : ℂˣ)) continuousAt_const ?_
    filter_upwards [hker.mem_nhds (one_mem _)] with a ha
    exact (MonoidHom.mem_ker.1 ha).symm)
  have hcl : IsClosed ((Gal K : Subgroup AbsGaloisRat) : Set AbsGaloisRat) :=
    Subgroup.isClosed_of_isOpen _ (CharactersWithLocalConditions.isOpen_Gal K)
  have : CompactSpace (Gal K) := isCompact_iff_compactSpace.1 hcl.isCompact
  have : Finite (Gal K ⧸ η.ker) := Subgroup.quotient_finite_of_isOpen _ hker
  refine ⟨c, hcs, η, hker, ⟨η.ker.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, fun g => ?_⟩, ?_⟩
  · rw [← map_pow]
    exact Subgroup.pow_index_mem η.ker g
  · intro v P hP ho w g hgw
    obtain ⟨-, -, -, h5⟩ := hH.spec K ℂˣ η0 hηc
    have h6 := h5 v P hP ho w g (WeilDeligneTheory.F.atI v (WeilDeligneTheory.weilReciprocityMap _ w)) hgw (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele v _)
    rw [he] at h6
    show ((η0 g : ℂˣ) : ℂ) = _
    rw [← h6, mu_finitePlace_eq]

end ArtinGaloisProofs.ArtinMapComparison
