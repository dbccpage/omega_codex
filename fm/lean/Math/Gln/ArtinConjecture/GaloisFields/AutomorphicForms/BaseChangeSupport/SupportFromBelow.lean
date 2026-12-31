import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeSupport.RestrictedRankOne
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GeometricLemma
open NumberField Filter Matrix
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.SphericalBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction

theorem perm_of {β : Type*} {n : ℕ} (f g : Fin n → β)
    (h : (Finset.univ.val.map f) = (Finset.univ.val.map g)) : ∃ e : Fin n ≃ Fin n, ∀ i, f i = g (e i) := by
  rw [Fin.univ_val_map, Fin.univ_val_map] at h
  exact LocalHarmonicAnalysis.GeometricLemma.ofFn_perm.1 (Multiset.coe_eq_coe.1 h)

theorem enum {β : Type*} {n : ℕ} (X : Multiset β) (h : Multiset.card X = n) :
    ∃ f : Fin n → β, Finset.univ.val.map f = X := by
  subst h
  refine ⟨fun i => X.toList.get (i.cast (by simp)), ?_⟩
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList X]
  congr 1
  apply List.ext_get (by simp)
  intro i h1 h2
  simp

section main
variable {k k' : Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} {n : ℕ} (hn : 0 < n)
  {π : AutomorphicRepresentationsGL.Cusp k (Fin n)} {p : AutomorphicRepresentationsGL.Cusp k' (Fin n)} {v : RamanujanSelberg.Pl k} {w : RamanujanSelberg.Pl k'} (hv : und h w = v)

include hv in
theorem support_localBaseChange_eq_map
    (hA : BaseChangeAndInduction.PS (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v)) → BaseChangeAndInduction.IsLocalCharacterBaseChange h (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v)) (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass p w)))
    {μ : Fin n → BaseChangeAndInduction.Chr (ptV k v)} (hc : ∀ i, Continuous (μ i))
    (hs : LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (μ i)) :
    LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass p w) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (BaseChangeAndInduction.cN h w (μ i)) := by
  have ps : BaseChangeAndInduction.PS (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v)) := by
    rw [hs]; intro c hc'
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hc'
    exact BaseChangeAndInduction.dim_charClass (hc i)
  obtain ⟨X, -, hX1, hX2⟩ := hA ps
  have e : X = Finset.univ.val.map μ := Multiset.map_injective BaseChangeAndInduction.charClass_injective (by rw [← hX1, hs, Multiset.map_map]; rfl)
  rw [hX2, e, Multiset.map_map]; rfl

end main

section core
variable {k k' : Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} {n : ℕ}
  {π : AutomorphicRepresentationsGL.Cusp k (Fin n)} {p : AutomorphicRepresentationsGL.Cusp k' (Fin n)} {v : RamanujanSelberg.Pl k} {w : RamanujanSelberg.Pl k'}
  {φ1 : RamanujanSelberg.G k n → ℂ} {φ2 : RamanujanSelberg.G k' n → ℂ}

theorem fwd (hT : ArtinGalois.Fam.SuppTor) (hn : 0 < n) (hv : und h w = v) (u : π.Unitary) (u' : p.Unitary)
    (h1 : RamanujanSelberg.IsCuspForm φ1) (h2 : RamanujanSelberg.IsCuspForm φ2) (hs1 : ArtinGalois.Aut.Sph φ1) (hs2 : ArtinGalois.Aut.Sph φ2)
    (hl : RamanujanSelberg.Link φ1 π) (hl' : RamanujanSelberg.Link φ2 p) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w))
    (he : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; e.Over)
    (hA : BaseChangeAndInduction.PS (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v)) → BaseChangeAndInduction.IsLocalCharacterBaseChange h (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v)) (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass p w)))
    (hTv : ArtinGalois.Fam.IsToralAt v φ1) :
    ArtinGalois.Fam.IsToralAt w φ2 ∧ ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ2 V →
      ∃ U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V ∧ ∀ j, ∃ χ : LocalCorrespondence.WD (LocalCorrespondence.lf v) 1, LocalCorrespondence.WD.IsRes e χ (U j) := by
  have chars : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∃ μ1 : Fin n → BaseChangeAndInduction.Chr (ptV k v), (∀ i, Continuous (μ1 i)) ∧
      LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass p w) = (Finset.univ.val.map fun i => BaseChangeAndInduction.ch (BaseChangeAndInduction.cN h w (μ1 i))) ∧
      (1 < n → ∀ i, ∃ t : ℝ, |t| < 1 / 2 ∧ ∀ z, ‖(μ1 i z : ℂ)‖ = ‖(z : (ptV k v).K)‖ ^ t) := by
    intro a ε r L
    obtain ⟨V1, hV1⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.exists_finiteParameter hn φ1 h1 hs1 r v
    obtain ⟨U1, hU1, -⟩ := hTv a ε r L V1 hV1
    obtain ⟨μ1, hc1, hsc1, hsp⟩ := (hT k n φ1 π hn u hl v a ε r L).1 V1 hV1 U1 hU1
    exact ⟨μ1, hc1, support_localBaseChange_eq_map hv hA hc1 hsp, fun hn1 i => chi_exp hn1 h1 L hV1 hU1 hc1 hsc1 i⟩
  have toral : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ2 V →
      ∃ U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V := by
    intro a ε r L V hV
    rcases Nat.lt_or_ge 1 n with hn1 | hn1
    · obtain ⟨μ1, hc1, hsp, hex⟩ := chars a ε r L
      obtain ⟨U, hU, -⟩ := (hT k' n φ2 p hn u' hl' w a ε r L).2 (fun i => BaseChangeAndInduction.cN h w (μ1 i))
        (fun i => BaseChangeAndInduction.continuous_compNorm hv (hc1 i)) (fun i => let ⟨t, ht, hz⟩ := hex hn1 i; ⟨t, ht, norm_comp_norm_eq_rpow hv hz⟩) hsp V hV
      exact ⟨U, hU⟩
    · obtain rfl : n = 1 := by omega
      exact ⟨fun _ => V, isSum_rank_one_self V⟩
  refine ⟨ArtinGalois.Fam.n_InTor_holds ArtinGaloisProofs.l3b.llc k' n φ2 w ⟨h2, hs2⟩ toral, fun a ε r L V hV => ?_⟩
  obtain ⟨U, hU⟩ := toral a ε r L V hV
  obtain ⟨μ1, hc1, hsp, -⟩ := chars a ε r L
  obtain ⟨μ2, -, hsc2, hsp2⟩ := (hT k' n φ2 p hn u' hl' w a ε r L).1 V hV U hU
  obtain ⟨σ, hσ⟩ := perm_of (fun i => BaseChangeAndInduction.ch (BaseChangeAndInduction.cN h w (μ1 i))) (fun i => BaseChangeAndInduction.ch (μ2 i)) (hsp.symm.trans hsp2)
  refine ⟨U, hU, fun j => ?_⟩
  have hj : BaseChangeAndInduction.cN h w (μ1 (σ.symm j)) = μ2 j := by
    have := BaseChangeAndInduction.charClass_injective (hσ (σ.symm j))
    rwa [Equiv.apply_symm_apply] at this
  exact res_chi L e he (hc1 (σ.symm j)) (fun g => by rw [hsc2, ← hj])

theorem bwd (hT : ArtinGalois.Fam.SuppTor) (hn : 0 < n) (hv : und h w = v) (u : π.Unitary) (u' : p.Unitary)
    (h1 : RamanujanSelberg.IsCuspForm φ1) (h2 : RamanujanSelberg.IsCuspForm φ2) (hs1 : ArtinGalois.Aut.Sph φ1) (hs2 : ArtinGalois.Aut.Sph φ2)
    (hl : RamanujanSelberg.Link φ1 π) (hl' : RamanujanSelberg.Link φ2 p) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w))
    (he : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; e.Over)
    (hA : BaseChangeAndInduction.PS (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v)) → BaseChangeAndInduction.IsLocalCharacterBaseChange h (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v)) (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass p w)))
    (hB : (∀ c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass p w), ∃ χ : BaseChangeAndInduction.Chr (ptV k v), Continuous χ ∧ c = BaseChangeAndInduction.ch (BaseChangeAndInduction.cN h w χ)) →
      BaseChangeAndInduction.PS (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v)))
    (hQ : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ2 V →
      ∃ U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V ∧ ∀ j, ∃ χ : LocalCorrespondence.WD (LocalCorrespondence.lf v) 1, LocalCorrespondence.WD.IsRes e χ (U j)) :
    ArtinGalois.Fam.IsToralAt v φ1 := by
  refine ArtinGalois.Fam.n_InTor_holds ArtinGaloisProofs.l3b.llc k n φ1 v ⟨h1, hs1⟩ fun a ε r L V1 hV1 => ?_
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  swap
  · obtain rfl : n = 1 := by omega
    exact ⟨fun _ => V1, isSum_rank_one_self V1⟩
  obtain ⟨V2, hV2⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.exists_finiteParameter hn φ2 h2 hs2 r w
  obtain ⟨U2, hU2, hres⟩ := hQ a ε r L V2 hV2
  obtain ⟨μ2, hc2, hsc2, hsp2⟩ := (hT k' n φ2 p hn u' hl' w a ε r L).1 V2 hV2 U2 hU2
  have hν : ∀ j, ∃ ν : BaseChangeAndInduction.Chr (ptV k v), Continuous ν ∧ μ2 j = BaseChangeAndInduction.cN h w ν := fun j =>
    let ⟨_, hχ⟩ := hres j
    chr_of_res L e he hχ (hsc2 j)
  have ps := hB fun c hc => by
    rw [hsp2] at hc
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hc
    obtain ⟨ν, hν1, hν2⟩ := hν j
    exact ⟨ν, hν1, by rw [hν2]⟩
  obtain ⟨X, hXc, hX1, hX2⟩ := hA ps
  have hcard : Multiset.card X = n := by
    have := congrArg Multiset.card (hX2.symm.trans hsp2)
    simpa using this
  obtain ⟨μ, hμ⟩ := enum X hcard
  have hmem : ∀ i, μ i ∈ X := fun i => hμ ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  obtain ⟨Φ, hΦ⟩ := (ArtinGaloisProofs.l3b.llc.2.1.1 (LocalCorrespondence.lf w)).2.2
  have hex : ∀ i, ∃ t : ℝ, |t| < 1 / 2 ∧ ∀ z, ‖(μ i z : ℂ)‖ = ‖(z : (ptV k v).K)‖ ^ t := fun i => by
    have hx := hXc _ (hmem i)
    have m : BaseChangeAndInduction.ch (BaseChangeAndInduction.cN h w (μ i)) ∈ Finset.univ.val.map fun j => BaseChangeAndInduction.ch (μ2 j) := by
      rw [← hsp2, hX2]; exact Multiset.mem_map_of_mem (fun χ => BaseChangeAndInduction.ch (BaseChangeAndInduction.cN h w χ)) (hmem i)
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 m
    have hj' : μ2 j = BaseChangeAndInduction.cN h w (μ i) := BaseChangeAndInduction.charClass_injective hj
    obtain ⟨t, ht, hz⟩ := chi_exp hn1 h2 L hV2 hU2 hc2 hsc2 j
    have E := AutomorphicTensorProduct.hasCentralExponent_of_cuspidal (BaseChangeAndInduction.cuspidal_charClass hx)
    have E' : ∀ z, ‖(μ i z : ℂ)‖ = ‖(z : (ptV k v).K)‖ ^ LocalHarmonicAnalysis.GeometricLemma.nx (BaseChangeAndInduction.ch (μ i)) := fun z => by
      have := E z
      rwa [BaseChangeAndInduction.centralChar_charClass hx, BaseChangeAndInduction.dim_charClass hx, Nat.cast_one, one_mul] at this
    refine ⟨LocalHarmonicAnalysis.GeometricLemma.nx (BaseChangeAndInduction.ch (μ i)), ?_, E'⟩
    have z1 := norm_comp_norm_eq_rpow hv E' (a _ Φ)
    rw [← hj', hz] at z1
    have q1 : (1 : ℝ) < (LocalCorrespondence.lf w).q := by exact_mod_cast ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt _
    have lq : 0 < Real.log (LocalCorrespondence.lf w).q := Real.log_pos q1
    have nz : ‖((a (LocalCorrespondence.lf w) Φ : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K)‖ = ((LocalCorrespondence.lf w).q : ℝ) ^ (-1 : ℝ) := by
      rw [(L.1 _).2.1, hΦ, Real.rpow_neg_one, _root_.zpow_neg_one]
    rw [nz, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at z1
    have z2 := congrArg Real.log z1
    rw [Real.log_rpow (by positivity), Real.log_rpow (by positivity)] at z2
    have htt : t = LocalHarmonicAnalysis.GeometricLemma.nx (BaseChangeAndInduction.ch (μ i)) := by
      have := mul_right_cancel₀ lq.ne' z2
      linarith
    rw [← htt]; exact ht
  obtain ⟨U1, hU1, -⟩ := (hT k n φ1 π hn u hl v a ε r L).2 μ (fun i => hXc _ (hmem i)) hex
    (by rw [hX1, ← hμ, Multiset.map_map]; rfl) V1 hV1
  exact ⟨U1, hU1⟩

theorem perm (hT : ArtinGalois.Fam.SuppTor) (hn : 0 < n) (hv : und h w = v) (u : π.Unitary) (u' : p.Unitary)
    (hl : RamanujanSelberg.Link φ1 π) (hl' : RamanujanSelberg.Link φ2 p) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w))
    (he : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; e.Over)
    (hA : BaseChangeAndInduction.PS (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v)) → BaseChangeAndInduction.IsLocalCharacterBaseChange h (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v)) (LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass p w))) :
    ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V1 V2, ArtinGalois.Aut.HasFiniteLocalParameter r v φ1 V1 → ArtinGalois.Aut.HasFiniteLocalParameter r w φ2 V2 →
      ∀ (U1 : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf v) 1) (U2 : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1), LocalCorrespondence.WD.IsSum U1 0 V1 → LocalCorrespondence.WD.IsSum U2 0 V2 →
        ∃ σ : Equiv.Perm (Fin n), ∀ i, LocalCorrespondence.WD.IsRes e (U1 i) (U2 (σ i)) := by
  intro a ε r L V1 V2 hV1 hV2 U1 U2 hU1 hU2
  obtain ⟨μ1, hc1, hsc1, hsp1⟩ := (hT k n φ1 π hn u hl v a ε r L).1 V1 hV1 U1 hU1
  obtain ⟨μ2, -, hsc2, hsp2⟩ := (hT k' n φ2 p hn u' hl' w a ε r L).1 V2 hV2 U2 hU2
  have hsp := support_localBaseChange_eq_map hv hA hc1 hsp1
  obtain ⟨σ, hσ⟩ := perm_of _ _ (hsp.symm.trans hsp2)
  exact ⟨σ, fun i => res_of L e he (hsc1 i) fun g => by rw [hsc2, ← BaseChangeAndInduction.charClass_injective (hσ i)]⟩
end core
end ArtinGaloisProofs.SphericalBaseChange
