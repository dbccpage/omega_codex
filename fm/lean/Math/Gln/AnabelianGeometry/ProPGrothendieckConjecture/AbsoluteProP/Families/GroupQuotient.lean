import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EquivariantFixedFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup

theorem auxiliary_group_statement_holds : GaloisGroupStatement := by
  rintro p hp K Ω E _ _ _ _ _ L _ _ _ _ j p2 ⟨e⟩ ⟨⟨C, c, k⟩, jc, -, x, x1, y, y1, n⟩
  have := algebraicClosure.isAlgClosure K Ω
  have := IsAlgClosure.isAlgClosed K (K := algebraicClosure K Ω)
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have ι : Nonempty (algebraicClosure K Ω →+* Qb p) := by
    let _ := e.toAlgebra
    exact ⟨(IsAlgClosed.lift : algebraicClosure K Ω →ₐ[K] Qb p).toRingHom⟩
  let h := j.subgroupMap (Ge L)
  have h1 : Continuous h := (jc.comp continuous_subtype_val).subtype_mk _
  have h2 : Function.Surjective h := j.subgroupMap_surjective _
  have h3 : h.ker = NuS L C {p} := by
    rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L C hp.out]
    ext s
    rw [MonoidHom.mem_ker, Subtype.ext_iff, ← mem_map_iff_mem (Ge L).subtype_injective, ← k]
    rfl
  obtain ⟨⟨_, _, pp⟩, ⟨T, r, hr⟩, -⟩ := ProSigmaSurfaceGroups.res_main K Ω L C c {p} _ h h1 h2 h3.ge
  obtain ⟨⟨s, hs⟩, ce⟩ := TowerLevels₃.tg_top_and_center_trivial_of_ty ((TowerLevels₃.curveTower_F0 p {p} K Ω _ L C h p2 rfl ι c h1 h2 h3.ge T r hr).1 _ ⟨c, h1, h2, h3, ⟨⟨x, x1⟩, ⟨y, y1⟩, fun o => n (by
    have : j (x * y * x⁻¹ * y⁻¹) = 1 := congrArg Subtype.val (h3.ge o)
    rw [← one_mul (j (y * x)), ← this, ← map_mul]
    congr 1
    group)⟩, rfl⟩).1
  refine ⟨⟨(map_eq_bot_iff_of_injective _ (subtype_injective _)).2 (eq_bot_iff.2 fun z m => by_contra fun o => ?_), ?_⟩, eq_bot_iff.2 fun z m => ?_⟩
  · obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {z}ᶜ) isOpen_compl_singleton fun q => o (Eq.symm q)
    have := finiteIndex_of_finite_quotient (H := U.toSubgroup)
    exact u (mem_sInf.1 m U.toSubgroup ⟨U.isNormal', U.isOpen', _, Nat.eq_prime_pow_of_unique_prime_dvd this.1 fun a b => pp U _ a b⟩) rfl
  · have : Finite {f : (Ge L).map j →* Multiplicative (ZMod p) // IsLocallyConstant f} := Finite.of_injective (fun t (x : s) => t.1 x) fun t t' q => Subtype.ext (MonoidHom.ext fun z =>
      topologicalClosure_minimal _ ((closure_le (t.1.eqLocus t'.1)).2 fun w m => congrFun q ⟨w, m⟩) ⟨(t.2.prodMk t'.2) {a | a.1 = a.2}ᶜ⟩ (hs.le (mem_top z)))
    rw [CharacterKernelMod, subgroupOf, comap_map_eq_self_of_injective (subtype_injective _), coe_iInf]
    exact isOpen_iInter_of_finite fun f => f.2 {1}
  · exact congrArg Subtype.val (ce ⟨z, m.1⟩ fun v => Subtype.ext (m.2 _ v.2).symm)

theorem auxiliary_group_statement_of (_ : BU) : GaloisGroupStatement := auxiliary_group_statement_holds

end ProPGrothendieck.ForallProSigmaSurfaceQuotients
