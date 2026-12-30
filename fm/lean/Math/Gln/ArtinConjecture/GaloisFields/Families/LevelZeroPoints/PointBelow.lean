import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.FormsWithOneSystem
import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.ClassMap
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_72
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {C : Cx D c H} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} {i : ℕ}

theorem sysT_at {n : ℕ} {w : RamanujanSelberg.Pl D.K} (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) (j : ℕ) :
    (heckeOperatorFamily (c := c) w j).at n = T D c n ⟨w, h⟩ j := by
  simp only [heckeOperatorFamily, bT.at]
  exact dif_pos h

theorem bdd (hH : C.FamilyComplexHypotheses) (i : ℕ) : Bdd fun n => C.rk n i :=
  let ⟨R, hR⟩ := hH.rankBounded; ⟨R i, fun n => hR n i⟩

theorem phi_acts (t : AbstractLevelHeckeAlgebra D c 0) :
    Acts (Z0 f0 C.rk C.d i) (extendedClassMap C f0 i) ((C.opT 0 t i).map f0) (Phi C f0 i t) := by
  intro x hx
  refine ⟨chain_z C f0 i (C.opT_isChain 0 t) x hx, ?_⟩
  rw [extendedClassMap_eq_cls C f0 i _ (chain_z C f0 i (C.opT_isChain 0 t) x hx), extendedClassMap_eq_cls C f0 i x hx, Phi_cls]

variable {y : bT D c →+* Ql B.p} {ι : (Fin (rankAtPoint y fun n => C.rk n i) → Ql B.p) →ₗ[Ql B.p] (Fin (C.rk 0 i) → Ql B.p)}

def SystemGeneralisedEigenspace (C : Cx D c H) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (i : ℕ) (y : bT D c →+* Ql B.p) : Submodule (Ql B.p) (LevelZeroCohomology C f0 i) :=
  ⨅ (w : PlaceOutsideLevel D 0) (j : ℕ), Module.End.maxGenEigenspace (Phi C f0 i (T D c 0 w j)) (eigensystemAtPoint y w.1 j)

theorem mem_Pw_iff_genEigenvector {v : LevelZeroCohomology C f0 i} :
    v ∈ SystemGeneralisedEigenspace C f0 i y ↔ ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), ∃ k : ℕ, ((Phi C f0 i (T D c 0 w j) - eigensystemAtPoint y w.1 j • 1) ^ k) v = 0 := by
  simp only [SystemGeneralisedEigenspace, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]

theorem stab_Phi_Pw : Stab (fun t => Phi C f0 i t) (SystemGeneralisedEigenspace C f0 i y) := by
  intro t v hv
  simp only [SystemGeneralisedEigenspace, Submodule.mem_iInf] at hv ⊢
  exact fun w j => Module.End.mapsTo_maxGenEigenspace_of_comm (Phi_comm C f0 i _ t) _ (hv w j)

theorem sys_acts (hR : ∀ i, Bdd fun n => C.rk n i) (hem : IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι) (w : PlaceOutsideLevel D 0) (j : ℕ) :
    Acts (C.CyclesAtPoint y i) (classMapComp C f0 i ι) (matrixFamilyAtPoint y fun n => C.opT n ((heckeOperatorFamily w.1 j).at n) i) (Phi C f0 i (T D c 0 w j)) := by
  intro x hx
  refine ⟨matY_mulVec_mem_Zy y hR (fun n => C.opT n ((heckeOperatorFamily w.1 j).at n)) (fun n => C.opT_isChain n _) i hx, ?_⟩
  have h : ∀ᶠ n in NatHyperfilter₂, Phi C f0 i (psi n ((heckeOperatorFamily w.1 j).at n)) (classMapComp C f0 i ι x) -
      Phi C f0 i (T D c 0 w j) (classMapComp C f0 i ι x) ∈ (⊥ : Submodule (Ql B.p) (LevelZeroCohomology C f0 i)) :=
    (eventually_level_not_in_badPlaces (in_s0 w.2)).mono fun n hn => by
      rw [sysT_at hn, psi_T]
      simp
  exact sub_eq_zero.1 ((Submodule.mem_bot _).1 (classMapComp_mulVec_sub_mem hem hR ⊥ (heckeOperatorFamily w.1 j) hx _ h))

theorem sys_pow (hR : ∀ i, Bdd fun n => C.rk n i) (hem : IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι) {x} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint y i) :
    classMapComp C f0 i ι x ∈ SystemGeneralisedEigenspace C f0 i y := by
  obtain ⟨hz, hk⟩ := hx
  refine mem_Pw_iff_genEigenvector.2 fun w j => ?_
  obtain ⟨k, hk⟩ := hk (heckeOperatorFamily w.1 j)
  obtain ⟨h1, h2⟩ := (sys_acts hR hem w j).pow (eigensystemAtPoint y w.1 j) k x hz
  exact ⟨k, h2.symm.trans (((pres_classMapComp hem hR).ker _ h1).2 hk)⟩

theorem occ0_sysY_of_occ (hR : ∀ i, Bdd fun n => C.rk n i) (hem : IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι) (ho : C.OccursInDegree i y) :
    C.OccursAtLevelZero f0 (eigensystemAtPoint y) i := by
  obtain ⟨x, hx, hB⟩ := ho
  refine ⟨∅, Set.finite_empty, ι x, hem.1 x hx.1, fun h => hB (hem.2.2.1 x hx.1 h), fun w j _ => ?_⟩
  obtain ⟨k, hk⟩ := mem_Pw_iff_genEigenvector.1 (sys_pow hR hem hx) w j
  obtain ⟨h1, h2⟩ := (phi_acts (C := C) (f0 := f0) (i := i) (T D c 0 w j)).pow (eigensystemAtPoint y w.1 j) k (ι x) (hem.1 x hx.1)
  exact ⟨k, (extendedClassMap_eq_zero_iff C f0 i _ h1).1 (h2.trans hk)⟩

theorem sys_le {g : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p} (hg0 : g.comp (algebraMap (LevelWeightDiamondAlgebra D c 0) (AbstractLevelHeckeAlgebra D c 0)) = f0)
    (hgT : ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), 0 < j → j ≤ D.N → g (T D c 0 w j) = eigensystemAtPoint y w.1 j) :
    SystemGeneralisedEigenspace C f0 i y ≤ jointGenEigenspace (fun t => Phi C f0 i t) g := by
  by_contra hne
  have hF : jointGenEigenspace (fun t => Phi C f0 i t) g ⊓ SystemGeneralisedEigenspace C f0 i y < SystemGeneralisedEigenspace C f0 i y :=
    lt_of_le_of_ne inf_le_right fun e => hne (e ▸ inf_le_left)
  have hs : Stab (fun t => Phi C f0 i t) (jointGenEigenspace (fun t => Phi C f0 i t) g ⊓ SystemGeneralisedEigenspace C f0 i y) := fun t v hv =>
    ⟨map_mem_jointGenEigenspace _ (fun s => Phi_comm C f0 i s t) v hv.1, stab_Phi_Pw t v hv.2⟩
  obtain ⟨v, hvP, hvF, e, he⟩ := joint (fun t => Phi C f0 i t) (fun s t => Phi_comm C f0 i s t) hF hs stab_Phi_Pw
  obtain ⟨e', he'⟩ := exists_char (Phi C f0 i) hs hvF he
  have hee : e' = g := by
    refine hom_ext (fun s => ?_) fun w j h0 hj => ?_
    · rw [he', show g (algebraMap (LevelWeightDiamondAlgebra D c 0) (AbstractLevelHeckeAlgebra D c 0) s) = f0 s from RingHom.congr_fun hg0 s]
      refine scal_eq hvF (he _) ?_
      rw [Phi_alg]
      simp
    · rw [he', hgT w j h0 hj]
      obtain ⟨k, hk⟩ := mem_Pw_iff_genEigenvector.1 hvP w j
      exact eig_eq (fun u hu => hs _ u hu) hvF (he _) hk
  refine hvF ⟨mem_jointGenEigenspace.2 fun t => ?_, hvP⟩
  have h1 := (he t).1
  rw [← he', hee] at h1
  obtain ⟨k, hk⟩ := mem_jointGenEigenspace.1 h1 t
  refine ⟨k + 1, ?_⟩
  rw [pow_succ, Module.End.mul_apply]
  simpa using hk

theorem core (hS : StrongMultiplicityOneHypothesis) (hL : ArtinGalois.CuspidalCohomologyInputs.L1b) (hH : C.FamilyComplexHypotheses) {χ : Arith D} (hδ : χ.δ = 1) (hμ : IsOfFinOrder χ.μ)
    {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hf0 : EvS χ 0 f0) (hy : LiesOverCharacter χ y) (ho : C.OccursInDegree D.β y) {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (hφ : IsAlmostSphericalCuspForm φ) (hsys : IsEigensystemOfCuspForm φ (eigensystemAtPoint y)) :
    ∃ (g : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p) (φ' : RamanujanSelberg.G D.K D.N → ℂ), g.comp (algebraMap (LevelWeightDiamondAlgebra D c 0) (AbstractLevelHeckeAlgebra D c 0)) = f0 ∧
      (∀ (w : PlaceOutsideLevel D 0) (j : ℕ), 0 < j → j ≤ D.N → g (T D c 0 w j) = eigensystemAtPoint y w.1 j) ∧ IsForm 0 χ φ' ∧ ArtinGalois.Aut.Sph φ' ∧
      EvF 0 χ φ' g ∧ ArtinGalois.Aut.SatakeSpan φ' = ArtinGalois.Aut.SatakeSpan φ := by
  obtain ⟨ι, hem, -, -⟩ := hH.lvl0 χ f0 y hμ hδ hf0 hy D.β
  obtain ⟨x, hx, hB⟩ := ho
  have hne : classMapComp C f0 D.β ι x ≠ 0 := fun e => hB (((pres_classMapComp hem (bdd hH)).ker x hx.1).1 e)
  have hlt : ⊥ < SystemGeneralisedEigenspace C f0 D.β y := bot_lt_iff_ne_bot.2 ((Submodule.ne_bot_iff _).2 ⟨_, sys_pow (bdd hH) hem hx, hne⟩)
  have hbot : Stab (fun t => Phi C f0 D.β t) ⊥ := fun t v hv => by simp [(Submodule.mem_bot _).1 hv]
  obtain ⟨v, hvP, hv0, e, he⟩ := joint (fun t => Phi C f0 D.β t) (fun s t => Phi_comm C f0 D.β s t) hlt hbot stab_Phi_Pw
  obtain ⟨g, hg⟩ := exists_char (Phi C f0 D.β) hbot hv0 he
  have hg0 : g.comp (algebraMap (LevelWeightDiamondAlgebra D c 0) (AbstractLevelHeckeAlgebra D c 0)) = f0 := RingHom.ext fun s => by
    rw [RingHom.comp_apply, hg]
    refine scal_eq hv0 (he _) ?_
    rw [Phi_alg]
    simp
  have hgT : ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), g (T D c 0 w j) = eigensystemAtPoint y w.1 j := fun w j => by
    rw [hg]
    obtain ⟨k, hk⟩ := mem_Pw_iff_genEigenvector.1 hvP w j
    exact eig_eq (fun u hu => hbot _ u hu) hv0 (he _) hk
  have hocc : C.OccursInDegree D.β (g.comp (prT D c 0)) := (occ_iff_genE_ne_bot hg0).2 ((Submodule.ne_bot_iff _).2 ⟨v, mem_jointGenEigenspace.2 fun t => ⟨1, by
    rw [pow_one, hg]
    simpa [LinearMap.sub_apply] using (Submodule.mem_bot _).1 (he t)⟩, fun h => hv0 ((Submodule.mem_bot _).2 h)⟩)
  obtain ⟨S, hr, ha, hs, hr1⟩ := hH.isoN 0 χ g (fun x => by rw [hδ]; rfl) hμ (hg0 ▸ hf0) hocc
  have hs' : SysIs S (eigensystemAtPoint y) := by
    filter_upwards [hs, eventually_not_in_levelZero_badPlaces (D := D)] with w ⟨a, ha', hv⟩ hw
    refine ⟨a, ha', fun j h0 hj => ?_⟩
    rw [← hv j h0 hj]
    show _ = g ((heckeOperatorFamily w j).at 0)
    rw [sysT_at hw]
    exact (hgT ⟨w, hw⟩ j).symm
  obtain ⟨φ', hform, hsph, hev⟩ := hr1 (r_one hS hL hφ hsys hr ha hs')
  have hsys' : IsEigensystemOfCuspForm φ' (eigensystemAtPoint y) := by
    filter_upwards [eventually_not_in_levelZero_badPlaces (D := D), hsys] with w hw _
    obtain ⟨-, ψ, hψ, hne', a, ha'⟩ := hform.2.2.2.1 w hw
    exact ⟨a, ⟨ψ, hψ, hne', ha'⟩, fun j h0 hj => (hgT ⟨w, hw⟩ j).symm.trans (hev.2 ⟨w, hw⟩ j a h0 hj ⟨ψ, hψ, hne', ha'⟩)⟩
  exact ⟨g, φ', hg0, fun w j _ _ => hgT w j, hform, hsph, hev, sys_eq hS ⟨hform.1, hsph⟩ hφ hsys' hsys⟩

end ArtinGaloisProofs.f7_72
