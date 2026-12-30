import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Complements.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Combination
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part33

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers Function
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem local_statement_of_multiplier_weight_and_extension (hw : MultiplierWeightStatement) (wv : MultiplierSizeStatement) (xa : MotivicMarkedExtensions.X.EtaNormClaim) (lc : LC) (lo : LocalExtensionStatement) : LA := by
  intro p _ g K κ P E _ _ _ _ _ _ _ _ _ _ _ j π a b p2 x g2 pre ab mt ι
  obtain ⟨μ, hb, i⟩ := hw p g K κ P E j π a b p2 x g2 pre ab
  have ev := xa p K κ μ p2 hb.1 i (wv p g K κ P E j π a b p2 x g2 pre ab μ hb)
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
  obtain ⟨kk, hk, -⟩ := k_act x'
  let k' := kk.comp ((MonoidHom.fst _ _).comp (pairsOverEmbedding φ ι).subtype)
  obtain ⟨Ω, _, _, _, M, h, gn, mc, S, hS⟩ := lo p g k κ P R j' φ a b p2 x' g2 pre ι _ k' rfl (fun z => hk _) (lc p g k κ P R j' φ a b p2 x' g2 pre (layerCohomologyFromCurves_open_part (fun _ => rfl) aφ ab) ⟨cyclotomicCharacter.continuous p k κ, cy'⟩
    (isMotivicExtension_open_part (fun _ => rfl) aφ x mt) ι _ k' rfl fun z => hk _)
  exact ⟨Ω, _, _, ‹_›, M, h, gn, mc, S, fun γ f1 f2 => (hS γ f1 f2).elim fun e ⟨⟨gg, q1, q2⟩, xr⟩ => ⟨e.1, ⟨gg, q1, fun y => (congrArg ι (aφ e y)).symm.trans (q2 y)⟩, fun u => (xr u).imp fun v o => ⟨o.1, congrArg Subtype.val o.2⟩⟩⟩
theorem cm_of (c1 : C1) (la : LA) (ul : SecondUnramifiedConsequence) (ui : InertiaActionStatement) (g0 : G0) (nc : NecessityAuxiliaryStatement) : SurfaceGroupNumberFieldStatement := by
  intro K κ P E _ _ _ _ _ _ _ _ _ _ j π x nf g a b g2 pre
  refine ⟨fun ⟨l, _, gm⟩ => (Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)).mono fun p o => ?_, fun s => c1 K κ P E j π x g ?_⟩
  · have : Fact p.Prime := ⟨o.1⟩
    have := IsAlgClosure.isAlgClosed K (K := κ)
    have lm := nc p g K κ P E j π a b o.2 x g2 pre l gm
    refine ⟨‹_›, layerCohomologyFromCurves_of_motivic x lm, fun O ψ Γ H η q _ h1 h2 => lm_main x.1 x.2.1 x.2.2.2.2 (by simp) lm O ψ Γ H η q h1 fun f => (h2 f).trans (and_congr_left' ?_)⟩
    exact ⟨fun w => ⟨w.1, w.2.1, fun y v => by rw [show y = 1 by simpa using v]; exact lq_one w⟩, fun w => ⟨w.1, w.2.1, nofun⟩⟩
  classical
  have := IsAlgClosure.isAlgClosed K (K := κ)
  obtain ⟨l, ⟨_, m, -⟩, b1⟩ := s.exists_gt (g + 1)
  obtain ⟨l', ⟨_, m', -⟩, b2⟩ := s.exists_gt (l * (g + 1))
  obtain ⟨c, u⟩ := ul l g K κ P E j π a b (by omega) x g2 pre m ⊤
  choose c' u' using ul l' g K κ P E j π a b (by nlinarith) x g2 pre m'
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 ((c.eventually_all.2 fun z _ => eventually_norm_le_one_of_isAlgebraic (isAlgebraic_int_of_algebraic_closure K z)).and (((k_fin pre l).eventually_all.2 fun O _ => (c' O).eventually_all.2 fun z _ => eventually_norm_le_one_of_isAlgebraic (isAlgebraic_int_of_algebraic_closure K z)).and (Filter.eventually_gt_atTop (l + l'))))
  refine (s.sdiff (Set.finite_lt_nat B)).mono ?_
  rintro p ⟨⟨hp, lm, mt⟩, o⟩
  obtain ⟨i1, i2, i3⟩ := hB p (not_lt.1 o)
  have p2 : p ≠ 2 := by omega
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : Algebra.IsAlgebraic ℚ κ := .trans ℚ K κ
  let ι := (IsAlgClosed.lift : κ →ₐ[ℚ] Qb p).toRingHom
  obtain ⟨Ω, _, _, _, M, h, gn, mc, loc⟩ := la p g K κ P E j π a b p2 x g2 pre lm mt ι
  have ui := ui p g Ω P M h p2 gn mc K κ E ι j π x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 loc
  exact ⟨hp, Ω, _, _, ‹_›, M, h, ι, gn, mc, loc, g0 p g Ω P M h p2 gn mc l l' (by omega) (by omega) b1 b2 (ui l ⊤ c M u (fun z w => i1 z w hp ι) ⟨le_rfl, fun s => iff_of_true trivial fun z o => s.1.commutes ⟨z, o⟩⟩)
    fun O L w y => ui l' O _ L (u' O) (fun z v => i2 O w z v hp ι) y, mt⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
