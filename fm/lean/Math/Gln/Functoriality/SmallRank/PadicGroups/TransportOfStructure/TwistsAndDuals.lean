import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.Classes
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card good_cl IsQuotientOfProduct₂)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso gm pψ gm_gm gm_surj)
variable {x y : Pt} {ι : Type} [Fintype ι] [DecidableEq ι] {c : y.K ≃+* x.K}
abbrev cU (c : y.K ≃+* x.K) (χ : Chr x) : Chr y := χ.comp (Units.map c.toRingHom.toMonoidHom)
theorem det_gm (g : GLv ι y.v) :
    GeneralLinearGroup.det (gm c g) = Units.map c.toRingHom.toMonoidHom (GeneralLinearGroup.det g) :=
  Units.ext (AutomorphicRepresentationsGL.Ld.gm_det g)
theorem pull_twist_det_iso (ρ : Rp (GLv ι x.v)) (χ : Chr x) : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.Ld.pull c (twC ρ (χ.comp GeneralLinearGroup.det)))
    (twC (AutomorphicRepresentationsGL.Ld.pull c ρ) ((cU c χ).comp GeneralLinearGroup.det)) :=
  ⟨LinearEquiv.refl ℂ _, fun g u => by
    change ((χ (GeneralLinearGroup.det (gm c g)) : ℂ) • ρ.π (gm c g)) u =
      ((χ (Units.map c.toRingHom.toMonoidHom (GeneralLinearGroup.det g)) : ℂ) • ρ.π (gm c g)) u
    rw [det_gm]⟩
theorem cl_of_iso {ρ ρ' : Rp (GLv ι y.v)} (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : cl ρ = cl ρ' := cl_eq.2 ⟨Equiv.refl _, tr (reidx_perm_iso _ _) e⟩
theorem tw_pull (χ : Chr x) (a : Cl x) : pull c.toRingHom (tw χ a) = tw (cU c χ) (pull c.toRingHom a) := by
  show pull c.toRingHom (cl (twC a.out.2 (χ.comp GeneralLinearGroup.det))) = tw (cU c χ) (cl (pR c.toRingHom a.out.2))
  rw [pull_cl, tw_cl]; exact cl_of_iso (pull_twist_det_iso _ χ)
theorem pull_character_class (χ : Chr x) : pull c.toRingHom (ch χ) = ch (cU c χ) := by
  show pull c.toRingHom (cl (LocalCoefficients.chr x χ)) = cl (LocalCoefficients.chr y (cU c χ))
  rw [pull_cl]; exact cl_of_iso (pull_twist_det_iso _ χ)
theorem od_units_map_eq (h : IsNormPreservingLocalIso c) (b : y.Kˣ) : E.F.od (Units.map c.toRingHom.toMonoidHom b) = E.F.od b := by
  have e1 : ‖(b : y.K)‖ = SymplecticTransfer.qv y.v ^ (-E.F.od b) := SymplecticTransfer.norm_of_val _ (E.F.valued_eq_exp_neg_ord₂ b)
  have e2 : ‖((Units.map c.toRingHom.toMonoidHom b : x.Kˣ) : x.K)‖ = SymplecticTransfer.qv x.v ^ (-E.F.od (Units.map c.toRingHom.toMonoidHom b)) :=
    SymplecticTransfer.norm_of_val _ (E.F.valued_eq_exp_neg_ord₂ _)
  have e3 : ‖((Units.map c.toRingHom.toMonoidHom b : x.Kˣ) : x.K)‖ = ‖(b : y.K)‖ := h.nrm b
  rw [e2, e1, ← h.q] at e3
  have := (zpow_right_inj₀ (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne').1 e3
  linarith
theorem q_pull (h : IsNormPreservingLocalIso c) : x.q = y.q := by
  have := h.q; simp only [SymplecticTransfer.qv] at this
  rw [q_pt, q_pt]; exact_mod_cast this.symm
theorem nu_pull (h : IsNormPreservingLocalIso c) (z : ℂ) : cU c (nu x z) = nu y z := by
  ext b
  simp only [MonoidHom.comp_apply, nu, WeilDeligneTheory.E.coe_normQuasicharacter]
  rw [od_units_map_eq h b, q_pull h]
theorem pull_du_iso_du_pull (ρ : Rp (GLv ι x.v)) : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.Ld.pull c (AutomorphicRepresentationsGL.Red.du ρ)) (AutomorphicRepresentationsGL.Red.du (AutomorphicRepresentationsGL.Ld.pull c ρ)) :=
  ⟨LinearEquiv.refl ℂ _, fun g u => by
    change ρ.π (AutomorphicRepresentationsGL.Red.it (gm c g)) u = ρ.π (gm c (AutomorphicRepresentationsGL.Red.it g)) u
    congr 2⟩
theorem pull_classDual (a : Cl x) : pull c.toRingHom (mirrorClass a) = mirrorClass (pull c.toRingHom a) := by
  show pull c.toRingHom (cl (AutomorphicRepresentationsGL.Red.du a.out.2)) = mirrorClass (cl (pR c.toRingHom a.out.2))
  rw [pull_cl, mirrorClass_cl]; exact cl_of_iso (pull_du_iso_du_pull _)
theorem cc_pull (h : IsNormPreservingLocalIso c) {a : Cl x} (ha : 0 < dm a) : cc (pull c.toRingHom a) = cU c (cc a) := by
  have g := (out_good ha).1
  have k := cc_spec g
  rw [cl_out] at k
  rw [pull_def, pullbackRep_eq_pull]
  refine cc_cl (h.good g) fun z => ?_
  show a.out.2.π (gm c (GeneralLinearGroup.scalar _ z)) = _
  rw [AutomorphicRepresentationsGL.Ld.gm_sc, k]; rfl
theorem scalarProduct_map_of_injective {S T : Multiset (Cl x)} {f : Cl x → Cl y} (hf : Function.Injective f) : ip (S.map f) (T.map f) = ip S T := by
  simp only [ip, Multiset.map_map, Function.comp_def, Multiset.count_map_eq_count' f T hf]
theorem scalarProduct_map_pull {S T : Multiset (Cl x)} : ip (S.map (pull c.toRingHom)) (T.map (pull c.toRingHom)) = ip S T :=
  scalarProduct_map_of_injective (pull_inj c)
theorem twistDualCount_map_pull (h : IsNormPreservingLocalIso c) {S T : Multiset (Cl x)} (s : ℂ) : FF (S.map (pull c.toRingHom)) (T.map (pull c.toRingHom)) s = FF S T s := by
  have e1 : (S.map (pull c.toRingHom)).map (tw (nu y s)) = (S.map (tw (nu x s))).map (pull c.toRingHom) := by
    simp only [Multiset.map_map, Function.comp_def, tw_pull, nu_pull h]
  have e2 : (T.map (pull c.toRingHom)).map mirrorClass = (T.map mirrorClass).map (pull c.toRingHom) := by
    simp only [Multiset.map_map, Function.comp_def, pull_classDual]
  rw [FF, FF, e1, e2, scalarProduct_map_pull]
end BaseChangeAndInduction
