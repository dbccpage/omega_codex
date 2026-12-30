import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalClassFieldTheory
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilGroupInclusion
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.ExtensionComposition
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.depthResZ
open Polynomial

theorem deg_ne' {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) : e.deg ≠ 0 := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨M', ho⟩ := WeilDeligneDictionary.exists_model_extension x y e M
  exact ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.deg_ne ho

variable {x y z : LocalCorrespondence.LF}

def phi (jy : LocalCorrespondence.Ext x y) (j : LocalCorrespondence.Ext x z) : z.K →+* y.Kb :=
  ((jy.b.toRingHom.comp j.b.symm.toRingHom).comp (algebraMap z.K z.Kb))

theorem phi_f (jy : LocalCorrespondence.Ext x y) (j : LocalCorrespondence.Ext x z) (a : x.K) :
    phi jy j (j.f a) = algebraMap y.K y.Kb (jy.f a) := by
  simp only [phi, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [← j.comm a, RingEquiv.symm_apply_apply, jy.comm a]

theorem composite (hA : LocalCorrespondence.All) (jy : LocalCorrespondence.Ext x y) (j : LocalCorrespondence.Ext x z) :
    ∃ (M : LocalCorrespondence.LF) (yM : LocalCorrespondence.Ext y M) (zM : LocalCorrespondence.Ext z M), (∀ s : x.Kb, yM.b (jy.b s) = zM.b (j.b s)) ∧
      (∀ a : x.K, yM.f (jy.f a) = zM.f (j.f a)) ∧ yM.deg ≤ j.deg := by
  letI : Algebra x.K z.K := j.f.toAlgebra
  haveI : FiniteDimensional x.K z.K := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero (deg_ne' j))
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element x.K z.K
  set φ := phi jy j with hφ
  set β' : y.Kb := φ β with hβ'
  have hint : IsIntegral y.K β' := Algebra.IsIntegral.isIntegral β'
  let L : IntermediateField y.K y.Kb := IntermediateField.adjoin y.K {β'}
  haveI : FiniteDimensional y.K L := IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨M, yM, hM⟩ := hA.2 y L this
  have polarization_condition : ∀ r : x.K[X], φ (aeval β r) = aeval β' (r.map jy.f) := by
    intro r
    rw [aeval_def, Polynomial.hom_eval₂, aeval_def, Polynomial.eval₂_map]
    congr 1
    ext a
    exact phi_f jy j a
  have hmemL : ∀ q : y.K[X], aeval β' q ∈ L := by
    intro q
    have hb : β' ∈ L := IntermediateField.mem_adjoin_simple_self y.K β'
    have := Polynomial.aeval_algHom_apply L.val ⟨β', hb⟩ q
    simp only [IntermediateField.coe_val] at this
    rw [this]; exact (aeval (⟨β', hb⟩ : L) q).2
  have hL : ∀ c : z.K, φ c ∈ L := by
    intro c
    have hc : c ∈ IntermediateField.adjoin x.K {β} := by rw [hβ]; exact IntermediateField.mem_top
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff x.K c).1 hc
    rw [map_div₀, polarization_condition, polarization_condition]
    exact L.div_mem (hmemL _) (hmemL _)
  have hex : ∀ c : z.K, ∃ m : M.K, yM.b (φ c) = algebraMap M.K M.Kb m := fun c => (hM _).1 (hL c)
  choose g hg using hex
  have hinj := (algebraMap M.K M.Kb).injective
  let gR : z.K →+* M.K :=
    { toFun := g
      map_one' := hinj (by rw [← hg, map_one, map_one, map_one])
      map_mul' := fun c d => hinj (by rw [← hg, map_mul, map_mul, map_mul, hg, hg])
      map_zero' := hinj (by rw [← hg, map_zero, map_zero, map_zero])
      map_add' := fun c d => hinj (by rw [← hg, map_add, map_add, map_add, hg, hg]) }
  have hgf : ∀ a : x.K, gR (j.f a) = yM.f (jy.f a) := fun a => hinj (by
    show algebraMap M.K M.Kb (g (j.f a)) = _
    rw [← hg, phi_f, yM.comm])
  letI : NontriviallyNormedField x.K := ArtinGaloisProofs.DescentAtP.nontriviallyNormedFieldStructure x.v
  letI : Module x.K M.K := ((yM.f.comp jy.f).toAlgebra).toModule
  have hsm : ContinuousSMul x.K M.K := ⟨by
    show Continuous fun p : x.K × M.K => yM.f (jy.f p.1) * p.2
    exact ((yM.cont.comp jy.cont).comp continuous_fst).mul continuous_snd⟩
  have hsz : ContinuousSMul x.K z.K := ⟨by
    show Continuous fun p : x.K × z.K => j.f p.1 * p.2
    exact (j.cont.comp continuous_fst).mul continuous_snd⟩
  let gL : z.K →ₗ[x.K] M.K :=
    { toFun := gR
      map_add' := map_add gR
      map_smul' := fun a c => by
        show gR (j.f a * c) = yM.f (jy.f a) * gR c
        rw [map_mul, hgf] }
  have hcont : Continuous gR := gL.continuous_of_finiteDimensional
  let zM : LocalCorrespondence.Ext z M := ⟨gR, hcont, (j.b.symm.trans jy.b).trans yM.b, fun c => by
    simp only [RingEquiv.trans_apply]; exact hg c⟩
  refine ⟨M, yM, zM, fun s => ?_, fun a => (hgf a).symm, ?_⟩
  · show yM.b (jy.b s) = yM.b (jy.b (j.b.symm (j.b s)))
    rw [RingEquiv.symm_apply_apply]
  ·
    letI : Algebra y.K M.K := yM.f.toAlgebra
    have hML : ∀ m : M.K, yM.b.symm (algebraMap M.K M.Kb m) ∈ L := fun m =>
      (hM _).2 ⟨m, by rw [RingEquiv.apply_symm_apply]⟩
    let T : M.K →ₗ[y.K] L :=
      { toFun := fun m => ⟨yM.b.symm (algebraMap M.K M.Kb m), hML m⟩
        map_add' := fun m m' => by ext; simp
        map_smul' := fun c m => by
          ext
          change yM.b.symm (algebraMap M.K M.Kb (yM.f c * m)) = c • yM.b.symm (algebraMap M.K M.Kb m)
          rw [Algebra.smul_def, map_mul, map_mul, ← yM.comm, RingEquiv.symm_apply_apply] }
    have hTinj : Function.Injective T := fun m m' h => by
      have := congrArg (fun v : L => yM.b (v : y.Kb)) h
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, RingEquiv.apply_symm_apply] at this
      exact hinj this
    have h1 : Module.finrank y.K M.K ≤ Module.finrank y.K L := LinearMap.finrank_le_finrank_of_injective hTinj
    have h2 : Module.finrank y.K L = (minpoly y.K β').natDegree := IntermediateField.adjoin.finrank hint
    have hβint : IsIntegral x.K β := Algebra.IsIntegral.isIntegral β
    have h3 : (minpoly y.K β').natDegree ≤ (minpoly x.K β).natDegree := by
      have hroot : aeval β' ((minpoly x.K β).map jy.f) = 0 := by
        rw [← polarization_condition, minpoly.aeval, map_zero]
      have hne : (minpoly x.K β).map jy.f ≠ 0 := (Polynomial.map_ne_zero (minpoly.ne_zero hβint))
      calc (minpoly y.K β').natDegree ≤ ((minpoly x.K β).map jy.f).natDegree :=
            Polynomial.natDegree_le_of_dvd (minpoly.dvd y.K β' hroot) hne
        _ = (minpoly x.K β).natDegree := Polynomial.natDegree_map _
    have h4 : (minpoly x.K β).natDegree = j.deg := by
      rw [← IntermediateField.adjoin.finrank hβint, hβ, IntermediateField.finrank_top']
      rfl
    show Module.finrank y.K M.K ≤ j.deg
    omega

end ArtinGaloisProofs.depthResZ
