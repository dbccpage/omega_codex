import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CharacteristicLayerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.InnerOnDeeperLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CyclotomicCharacter.InfiniteImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem exists_not_isOfFinOrder_cyclotomicCharacter_subPadic {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω] [IsAlgClosed Ω] [IsGalois F Ω] (hF : IsSubPadic p F) :
    ∃ s : Ω ≃ₐ[F] Ω, ¬ IsOfFinOrder (cyclotomicCharacter Ω p s.toRingEquiv) := by
  by_contra! h
  have : NeZero (p - 1) := ⟨(Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'⟩
  refine MarkedSurfaceGroups.infinite_range_cyclotomicCharacter_of_subPadic (Ω := Ω) hF (Set.Finite.subset (s := (rootsOfUnity (p - 1) ℤ_[p] : Set ℤ_[p]ˣ)) (inferInstance : Finite (rootsOfUnity (p - 1) ℤ_[p])) ?_)
  rintro _ ⟨s, rfl⟩
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 (h s)
  exact by_contra fun h' => (FinitelyGeneratedFields.ab p ℂ _ hp h').1 n n0.ne' hn
theorem hyperbolicCriterionOneLayer_of (og : ProPGrothendieck.IR.OneLayerGivesAllLayers) (ik : ProPGrothendieck.IR.IK) : ProPGrothendieck.IR.HyperbolicCriterionOneLayer := by
  intro p _ P K _ hp hP sK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π a1 a2 cj ij cπ sπ hk ur 𝓘 rf kp
  rw [← propext (ik p P K hp hP sK Ω Q E F A R j π a1 a2 cj ij cπ sπ hk ur 𝓘 rf kp)]
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := sK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := .of_injective_continuous ij cj
  have := isGalois_of_isAlgClosed_of_charZero F
  have := Ge_normal₃ F
  obtain ⟨s, hs⟩ := exists_not_isOfFinOrder_cyclotomicCharacter_subPadic (Ω := Ω) hp (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K F sK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, a1.symm⟩)))
  obtain ⟨e₀, rfl⟩ := sπ s
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  have kq : IsStableUnderAction κ (⋃₀ 𝓘) := fun e x hx => by
    obtain ⟨y, a, b⟩ := kp e x hx
    exact ij (b.trans (hκ e x).symm) ▸ a
  have k2 : Continuous fun z : E × Q => κ z.1 z.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  have kc : ∀ e, Continuous (κ e) := fun e => k2.comp (Continuous.prodMk_right e)
  have : CompactSpace ((Ge F).comap π) := isCompact_iff_compactSpace.1 ((isClosed_Ge F).preimage cπ).isCompact
  refine forall_congr' fun U => exists_congr fun l => and_congr_right fun _ => and_congr_right fun cr => and_comm.trans (and_congr_right fun hx => ?_)
  have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
  obtain ⟨α, a⟩ := exists_action_on_level₂ l kc kq ko
  have ad : ∀ e c, InducesOnLevel j l e c ↔ c = α e := fun e d => (inducesOnLevel_iff ij hκ e d).trans ((a e).2 d)
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have c1 : Continuous (Prod.map id l.q : E × _ → E × _) := continuous_id.prodMap l.con
  have a2 : Continuous fun z : E × l.Y.Q => α z.1 z.2 := (c1.isClosedMap.isQuotientMap c1 (Function.surjective_id.prodMap l.sur)).continuous_iff.2
    ((l.con.comp ((k2.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk fun z => ko z.1 _ z.2.2)).congr fun z => ((a z.1).2 _).2 rfl z.2 _ rfl)
  have eG : {c | ∃ e, π e ∈ Ge F ∧ InducesOnLevel j l e c} = cs (((Ge F).comap π).map α) := Set.ext fun c =>
    ⟨fun ⟨e, a, b⟩ => ⟨_, ⟨e, a, rfl⟩, ((ad e c).1 b).symm⟩, by rintro ⟨_, ⟨e, a, rfl⟩, rfl⟩; exact ⟨e, a, (ad e _).2 rfl⟩⟩
  have H := og p l.Y ((Ge F).comap π) (α.comp (Subgroup.subtype _)) (a2.comp (continuous_subtype_val.prodMap continuous_id))
  rw [MonoidHom.range_comp, Subgroup.range_subtype] at H
  obtain ⟨h1, h2⟩ := H (by
    rintro _ ⟨y, rfl⟩
    obtain ⟨o, rfl⟩ := l.sur y
    refine ⟨j o, Subgroup.ker_le_comap _ _ (hk.ge ⟨o, rfl⟩), DFunLike.coe_injective ((ad _ _).1 fun u v b => ?_).symm⟩
    rw [show v = o * u * o⁻¹ from Subtype.ext (ij (by simpa using b))]
    simp)
  rw [eG]
  exact ⟨h2 (α e₀) (Subgroup.le_normalizer_map α ⟨e₀, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩) _ (a e₀).1 hs (hx e₀ _ ((ad _ _).2 rfl)), h1⟩
end ProPGrothendieck.IR
