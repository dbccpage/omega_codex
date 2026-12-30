import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.NormalSubgroupDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CyclotomicCharacter.InfiniteImage

noncomputable section
namespace ProPGrothendieck.SO.W
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.IR ProPGrothendieck.SO.M IntermediateField
theorem w_if (lu : LevelsCofinal₂) (dn : InfiniteOnLevelDescends) (hi : InfiniteLevelOfNoFiniteOrbit) (gn : DeepGraphsGiveFiniteOrbit) : ForallExtensionsForPrimeSets fun p _ Q E _ _ _ _ _ j => ∀ G : Subgroup E, IsClosed (G : Set E) → j.range ≤ G → HasNoFiniteProcyclicOrbit p j G →
    (∀ l₀ l : UnmarkedLevel p Q, l.O ≤ l₀.O → IsInfiniteOnLevel j G l₀ → IsInfiniteOnLevel j G l → ¬ NoFiniteCyclicOrbitOnLevel j l₀ → ¬ NoFiniteCyclicOrbitOnLevel j l → HasStableGraphOnLevels j l₀ l) → ∀ U : OpenSubgroup Q, ∃ l : UnmarkedLevel p Q, l.O.toOpenSubgroup ≤ U ∧ IsInfiniteOnLevel j G l ∧ NoFiniteCyclicOrbitOnLevel j l := by
  intro p _ P Q E _ _ _ _ _ _ j o hP rf cj ij n G c le ng nv U
  by_contra! z
  obtain ⟨l₁, i₁⟩ := hi p P Q E j o hP rf cj ij n G c le ng
  replace lu := fun U => (lu p P Q E j o hP rf cj ij n U).2
  replace dn := fun l₀ l => dn p P Q E j o hP rf cj ij n G l₀ l le
  obtain ⟨l₀, a, cr⟩ := lu (U ⊓ l₁.O.toOpenSubgroup)
  have i₀ := dn l₁ l₀ i₁ (fun y m => (a m).2) cr
  refine gn p P Q E j o hP rf cj ij n l₀ cr (fun V => ?_) fun x u t V => (ng x u t V).imp fun e w => ⟨w.1, trivial, w.2.2⟩
  obtain ⟨l, b, cl⟩ := lu (V ⊓ l₀.O.toOpenSubgroup)
  have i := dn l₀ l i₀ (fun y m => (b m).2) cl
  exact ⟨l, b.trans inf_le_left, cl, nv l₀ l (fun y m => (b m).2) i₀ i (z l₀ (a.trans inf_le_left) i₀) (z l (fun y m => (a (b m).2).1) i)⟩
theorem movingCurveCriterion_of_nodesOnTwoLevels (lu : LevelsCofinal₂) (dn : InfiniteOnLevelDescends) (hi : InfiniteLevelOfNoFiniteOrbit) (gn : DeepGraphsGiveFiniteOrbit) (up : FiniteOrbitOnDeepLevels) (nv : NodesOnTwoLevels) (pa : M.ArithmeticImageStatement) (pk : GeometricOrbitsForPrimeSet) (ng : SurfaceGraphMultiplier.FiniteOrbitFamilyNormalizer) (sp : M.ForallCharZeroBaseFields fun p _ K _ => IsSubPadic p K) : MovingCurveCriterion := by
  rintro p _ K _ _ o pt P hP Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 cj ij cπ sπ hk ur rf
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := .of_injective_continuous ij cj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π cj ij cπ hk
  have : MeasureValuedCocycles.Pf Q := {}
  have : MeasureValuedCocycles.Pf E := {}
  have n : j.range.Normal := hk ▸ inferInstance
  have c : IsClosed (((Ge F).comap π : Subgroup E) : Set E) := (isClosed_Ge _).preimage cπ
  have le : j.range ≤ (Ge F).comap π := hk ▸ π.ker_le_comap _
  refine ⟨fun h => by_contra fun z => ?_, fun h => (pa p K o pt P hP Ω Q E F A R j π h1 h2 cj ij cπ sπ hk ur _ rf (by simp)).1
    (w_if lu dn hi gn p P Q E j o hP rf cj ij n _ c le h (nv p K o pt P hP Ω Q E F A R j π h1 h2 cj ij cπ sπ hk ur rf))⟩
  obtain ⟨N, hN⟩ := up p P Q E j o hP rf cj ij n _ c le z
  obtain ⟨l, a, iv, hm, nl⟩ := (pk p P K o hP (sp p K o pt) Ω Q E F A R j π h1 h2 cj ij cπ sπ hk ur _ rf (by simp)).2 h N
  obtain ⟨x, x1, V, v⟩ := hN l a iv.1
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij n
  obtain ⟨α, cα, ad, cn, iw⟩ := w_act ij hκ (OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding cj ij hκ) l iv.1
  have gm : ∀ e, e ∈ (Ge F).comap π ↔ ∀ s, IsAlgebraic K s → π e s = s := fun e => mem_Ge_iff_fixes_algebraic _ _
  have : ((Ge F).comap π).Normal := ⟨fun e m d => (gm _).2 fun s c => by simp [(gm e).1 m ((π d).symm s) (c.algHom ((π d).symm.restrictScalars K).toAlgHom)]⟩
  obtain ⟨y, y1, W, w⟩ := exists_invariant_class_of_normal ng cα c (by rintro _ ⟨q, rfl⟩; obtain ⟨q, rfl⟩ := l.sur q; exact ⟨_, le ⟨_, rfl⟩, cn q⟩) ((iw _).1 iv)
    (fun e m => ⟨cα.comp (.prodMk_right e), (MarkedSurfaceGroups.cyclotomicCharacter_eq_one_iff (π e).toRingEquiv).2 (fun k s d => (gm e).1 m s (.of_pow (pow_pos (Fact.out : p.Prime).pos k) (d ▸ isAlgebraic_one))) ▸ hm e _ ((ad _ _).2 rfl)⟩) x1 fun e m g => v e m g _ ((ad _ _).2 rfl)
  obtain ⟨e, m, d, u, t⟩ := nl y y1 W
  exact (w e m).elim fun q s => t q ((ad _ _).1 u ▸ s)
theorem wd_of (lu : LevelsCofinal₂) (dn : InfiniteOnLevelDescends) (hi : InfiniteLevelOfNoFiniteOrbit) (gn : DeepGraphsGiveFiniteOrbit) (up : FiniteOrbitOnDeepLevels) (nw : NodesOnTwoLevelsComplexBase) (p1 : M.P1) : MovingCurveCriterionComplexBase := by
  rintro p _ K _ _ _ o ck P hP Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 cj ij cπ sπ hk ur rf
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := .of_injective_continuous ij cj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π cj ij cπ hk
  have : MeasureValuedCocycles.Pf Q := {}
  have : MeasureValuedCocycles.Pf E := {}
  have n : j.range.Normal := hk ▸ inferInstance
  have g : (Ge F).comap π = ⊤ := eq_top_iff.2 fun e _ => (mem_Ge_iff_fixes_algebraic _ _).2 fun x u => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one K x (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible u.isIntegral))
    exact ((π e).restrictScalars K).commutes c
  replace p1 := p1 p K o ck P hP Ω Q E F A R j π h1 h2 cj ij cπ sπ hk ur _ rf (by simp)
  refine ⟨fun h => ⟨(p1.2 h).1.imp fun S a s σ u v => (a s σ u v).imp fun _ w => w.1, by_contra fun z => ?_⟩, fun h => p1.1 ⟨h.1.imp fun S a s σ u v => (a s σ u v).imp fun _ w => ⟨w, by simp⟩,
    w_if lu dn hi gn p P Q E j o hP rf cj ij n ((Ge F).comap π) ((isClosed_Ge _).preimage cπ) (g ▸ le_top) (g ▸ h.2) (nw p K o ck P hP Ω Q E F A R j π h1 h2 cj ij cπ sπ hk ur rf h.1)⟩⟩
  obtain ⟨N, hN⟩ := up p P Q E j o hP rf cj ij n _ isClosed_univ le_top z
  obtain ⟨l, a, iv, nl⟩ := (p1.2 h).2 N
  obtain ⟨x, x1, V, v⟩ := hN l a iv.1
  obtain ⟨e, m, d, u, t⟩ := nl x x1 V
  exact (v e m trivial d u).elim t
end ProPGrothendieck.SO.W
