import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem onePunctureCurves_NC_of_CP_NB_FL_GR : LoopAndCapProperties → CompleteFibreNoFiniteOrbit → SurfaceActionLimitTower.OpenImageCriterion → CurveFamilyReduction.FamilyHasCurveFibres → CappedClassesNoFiniteOrbit := by
  intro cp nb fl gr p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ j π V hp hC hpro hj hi hπ ho hk hu hV g a b u f1 cu u1 hl ⟨n, op⟩ x hx U
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  obtain ⟨-, ur, -, hom, R, _, _, _, _, _, _, q, cq, sq, kq, pr, sf, lf, H⟩ := cp p Q g a b u hp (fun N o _ => hpro ⟨N, o⟩) f1 cu u1
  have ck : Continuous fun z : E × Q => κ z.1 z.2 := (hj.isClosedEmbedding hi).isEmbedding.continuous_iff.2 (by
    simp only [Function.comp_def, hκ]; fun_prop)
  have hl' := fun e => (hl e).imp fun d h => hi ((hκ e _).trans h)
  have cy : ∀ c, Cyc c ≤ (Cyc (q c)).comap q := fun c => Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))) ((Subgroup.isClosed_topologicalClosure _).preimage cq)
  obtain ⟨κ', -, hκ'⟩ := H E κ ck fun e => by
    obtain ⟨d, h⟩ := hl' e
    rw [h]
    refine q.normal_ker.conj_mem _ (kq.ge ?_) d
    have : Cyc (rel a b) ≤ Kx (rel a b) := Subgroup.topologicalClosure_mono (Subgroup.zpowers_le.2 (Subgroup.subset_normalClosure rfl))
    exact this (ur.le ⟨_, rfl⟩)
  let N := q.ker.map j
  have : N.Normal := ⟨by
    rintro _ ⟨y, hy, rfl⟩ e
    exact ⟨κ e y, (hκ' e y).trans (by rw [hy, map_one]), hκ e y⟩⟩
  have : IsClosed (N : Set E) := hj.isClosedMap _ (isClosed_singleton.preimage cq)
  let m := QuotientGroup.mk' N
  have sm : Function.Surjective m := QuotientGroup.mk'_surjective N
  let j' : R →* E ⧸ N := q.liftOfSurjective sq ⟨m.comp j, fun y hy => (QuotientGroup.eq_one_iff _).2 ⟨y, hy, rfl⟩⟩
  have hm : ∀ y, j' (q y) = m (j y) := fun y => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ y
  let π' := QuotientGroup.lift N π fun _ ⟨y, _, h⟩ => hk.ge ⟨y, h⟩
  have cj : Continuous j' := (cq.isClosedMap.isQuotientMap cq sq).continuous_iff.2 ((QuotientGroup.continuous_mk.comp hj).congr fun y => (hm y).symm)
  have ij : Function.Injective j' := (injective_iff_map_eq_one _).2 (sq.forall.2 fun y h =>
    (Subgroup.mem_map_iff_mem (K := q.ker) hi).1 ((QuotientGroup.eq_one_iff _).1 ((hm y).symm.trans h)))
  have cπ : Continuous π' := (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 hπ
  have sπ : Function.Surjective π' := fun s => (ho s).elim fun e h => ⟨m e, h⟩
  have kπ : π'.ker = j'.range := le_antisymm (sm.forall.2 fun e h => (hk.le h).elim fun y h => ⟨q y, h ▸ hm y⟩) (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := sq z
    exact hm y ▸ hk.ge ⟨y, rfl⟩)
  have hu' : ∀ U, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D U → ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ U, U.valuation (s y - y) < 1) → ∃ e, π' e = s ∧ ∀ y, e * j' y = j' y * e := fun W hW s h =>
    (hu W hW s h).elim fun e h => ⟨m e, h.1, sq.forall.2 fun y => by rw [hm, ← map_mul, h.2, map_mul]⟩
  have hj' : ∀ e y, j' (κ' e y) = m e * j' y * (m e)⁻¹ := fun e => sq.forall.2 fun y => by rw [← hκ', hm, hm, hκ, map_mul, map_mul, map_inv]
  have gc := fl p K Ω R _ F D g _ _ j' π' hp hC sf pr cj ij cπ sπ kπ hu' (sm.forall.2 fun e c hc l l' cl cl' => by
    obtain rfl : c = κ' e := funext fun y => ij ((hc y).trans (hj' e y).symm)
    obtain ⟨d, h⟩ := hl' e
    have := (hom (κ e).toMonoidHom d _ (ck.comp (Continuous.prodMk_right e)) h).2 (l.comp q) (l'.comp q) (cl.comp cq) (cl'.comp cq)
    simpa [om, hκ', show π' (m e) = π e from rfl] using this) ⟨n, fun v w h1 h2 => by
    obtain ⟨v, rfl⟩ := sq.comp_left v
    obtain ⟨w, rfl⟩ := sq.comp_left w
    obtain ⟨e, c, h3, h4, h5⟩ := op v w (fun l l' cl cl' => by
      obtain ⟨l, dl, rfl⟩ := lf l cl
      obtain ⟨l', dl', rfl⟩ := lf l' cl'
      exact h1 l l' dl dl') fun l cl i => by
      obtain ⟨l, dl, rfl⟩ := lf l cl
      simpa using h2 l dl i
    obtain rfl : c = κ e := funext fun y => hi ((h4 y).trans (hκ e y).symm)
    exact ⟨m e, κ' e, h3, hj' e, fun l cl i => by simpa [hκ'] using h5 (l.comp q) (cl.comp cq) i⟩⟩
  obtain ⟨_, ⟨e, he, rfl⟩, h1, h2⟩ := nb p K Ω R _ F D j' π' V hp hC pr cj ij cπ sπ kπ hu' hV g _ _ sf
    (gr p K Ω R _ F D g _ _ j' π' hp hC sf pr cj ij cπ sπ kπ hu' gc V hV) (q x) (fun h => hx (kq.le h)) ⟨U.toSubgroup.map m, QuotientGroup.isOpenMap_coe _ U.isOpen⟩
  refine ⟨e, he, h1, fun d ⟨y, h3, h4⟩ => h2 (q d) ⟨q y, by simpa using cy _ h3, ?_⟩⟩
  rw [hm, hm, h4, map_mul, map_mul, map_inv]
end ProPGrothendieck.SurfaceGroupOuterActions.K
