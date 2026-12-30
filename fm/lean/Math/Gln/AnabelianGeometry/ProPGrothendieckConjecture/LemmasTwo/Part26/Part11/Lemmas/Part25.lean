import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part33
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part24.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Filter Topology ProPGrothendieck.CurveTowers Function
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem openPartSuffices_of_localExtension (lc : LC) (lo : LocalExtensionStatement) : OpenPartSuffices := by
  intro p _ g K κ P E _ _ _ _ _ _ _ _ _ _ _ j π a b p2 x g2 pre lm μ ι hb ev
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 ev)
  let R := U.toOpenSubgroup.comap π x.2.2.1
  have : Pf R := CuspidalExtension.profinite_openSubgroup R
  obtain ⟨k, φ, fd, cφ, sφ, aφ⟩ := sq_gal (π.comp (SubgroupClass.subtype R)) (x.2.2.1.comp continuous_subtype_val) (by
    convert U.isOpen using 1
    exact Set.ext (x.2.2.2.1.forall.2 fun e => ⟨fun ⟨r, o⟩ => o ▸ r.2, fun o => ⟨⟨e, o⟩, rfl⟩⟩))
  have jR : ∀ q, j q ∈ R := fun q => show π (j q) ∈ U from (x.2.2.2.2.ge ⟨q, rfl⟩ : π (j q) = 1) ▸ one_mem _
  let j' : P →* R := j.codRestrict R jR
  have x' : IsGaloisExtensionByGroup j' φ := ⟨x.1.subtype_mk _, fun u v o => x.2.1 (congrArg Subtype.val o), cφ, sφ, Subgroup.ext fun e => (show φ e = 1 ↔ π e = 1 by simp only [AlgEquiv.ext_iff, aφ]; rfl).trans
    ((Subgroup.ext_iff.1 x.2.2.2.2 e.1).trans (exists_congr fun q => (Subtype.ext_iff (a1 := ⟨_, jR q⟩)).symm))⟩
  have cy' : ActsOnSecondHomologyCyclotomic p j' φ a b := fun e c hc l m cl cm => by
    rw [hb.2 e.1 c (fun q => congrArg Subtype.val (hc q)) l m cl cm, show μ (π e) = cy p K κ (π e) from (interior_subset (hU e.2) :), ← cyclotomic_eq_of_algEquiv_apply_eq p k (φ e) (π e) (aφ e)]
  have : NumberField k := .of_module_finite K k
  have : IsAlgClosure k κ := ⟨IsAlgClosure.isAlgClosed K, (IsAlgClosure.isAlgebraic (R := K)).tower_top k⟩
  have lm' : LayerCohomologyPowerIsMotivic p {{1}} j' φ := fun O N' Δ' _ H' ϖ' η' a1 a2 a3 a4 a5 ne => by
    obtain ⟨N, Δ, _, H, ϖ, θ, b1, b2, b3, b4, b5⟩ := k_dat (p := p) x O
    obtain rfl : H' = H := SetLike.coe_injective (a3.trans b3.symm)
    let u : N' →* N := ((SubgroupClass.subtype R).comp N'.subtype).codRestrict N fun e => (b1 _).2 fun x => ((a1 _).1 e.2 x).imp fun _ => congrArg Subtype.val
    let w := QuotientGroup.map Δ' Δ u fun e o => (b2 _).2 (((a2 e).1 o).imp fun _ => congrArg Subtype.val)
    rw [show ϖ' = fun e => ϖ (w e) from funext (QuotientGroup.mk_surjective.forall.2 fun e => (a4 e).trans ((funext (aφ e)).trans (b4 (u e)).symm)), show η' = θ.comp w from QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun e => LinearMap.ext fun l =>
      Subtype.ext (funext fun y => ((a1 _).1 (inv_mem e.2) y).elim fun x o => have c : j' y = e * j' x * e.1⁻¹ := by rw [show j' x = _ from o]; simp [mul_assoc]
        (a5 e l x y c).trans (b5 (u e) l x y (congrArg Subtype.val c)).symm))]
    exact pw_comp_of_continuous w ((QuotientGroup.isQuotientMap_mk Δ').continuous_iff.2 (QuotientGroup.continuous_mk.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))) (lm O N Δ _ ϖ θ b1 b2 b3 b4 b5 ne)
  obtain ⟨kk, hk, -⟩ := k_act x'
  let k' := kk.comp ((MonoidHom.fst _ _).comp (pairsOverEmbedding φ ι).subtype)
  obtain ⟨Ω, _, _, _, M, h, gn, mc, S, hS⟩ := lo p g k κ P R j' φ a b p2 x' g2 pre ι _ k' rfl (fun z => hk _) (lc p g k κ P R j' φ a b p2 x' g2 pre ι _ k' rfl (fun z => hk _) cy' lm')
  exact ⟨Ω, _, _, ‹_›, M, h, gn, mc, S, fun γ f1 f2 => (hS γ f1 f2).elim fun e ⟨⟨gg, q1, q2⟩, xr⟩ => ⟨e.1, ⟨gg, q1, fun y => (congrArg ι (aφ e y)).symm.trans (q2 y)⟩, fun u => (xr u).imp fun v o => ⟨o.1, congrArg Subtype.val o.2⟩⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
