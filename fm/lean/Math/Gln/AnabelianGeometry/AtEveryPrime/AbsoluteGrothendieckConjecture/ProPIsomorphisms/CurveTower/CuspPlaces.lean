import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.CurveTower.CuspPlaces
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.CurveTower.TowerFromActions

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.CurveTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {K : Type} [Field K] [Algebra (RatFunc (Qb p)) K] [Algebra (Qb p) K]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) K] [Algebra M K] [IsScalarTower (RatFunc (Qb p)) M K]
  [IsScalarTower (Qb p) M K]

structure cuspPlaceStabilizersAtEveryPrime (ac : X.F →* RingAut K) (b : Fin X.n → Place (Qb p) M) : Prop where
  ex : ∀ c : Fin X.n, ∃ O : Place (Qb p) K, O.1.comap (algebraMap M K) = (b c).1
  tr : ∀ O O' : Place (Qb p) K, O.1.comap (algebraMap M K) = O'.1.comap (algebraMap M K) →
    ∃ d : X.F, ∀ z : K, z ∈ O.1 ↔ ac d z ∈ O'.1
  alt : ∀ O : Place (Qb p) K, (∀ d : X.F, (∀ z : K, z ∈ O.1 ↔ ac d z ∈ O.1) → d = 1) ∨
    ∃ c : Fin X.n, O.1.comap (algebraMap M K) = (b c).1
  st : ∀ (O : Place (Qb p) K) (c : Fin X.n), O.1.comap (algebraMap M K) = (b c).1 →
    ∃ t : X.F, ∀ d : X.F, (∀ z : K, z ∈ O.1 ↔ ac d z ∈ O.1) ↔ d ∈ Cyc (t * X.x c * t⁻¹)
variable {ac : X.F →* RingAut K} {r : A.G1 →* RingAut K} {b : Fin X.n → Place (Qb p) M}

theorem exists_place_image_of_compatibleActions_atEveryPrime (h : compatibleActionsAtEveryPrime M ac r) (O : Place (Qb p) K) (g : X.F) :
    ∃ O' : Place (Qb p) K, ∀ z : K, z ∈ O.1 ↔ ac g z ∈ O'.1 := by
  have key : ∀ z : K, z ∈ O.1 ↔ ac g z ∈ O.1.comap (ac g).symm.toRingHom := fun z => by
    show _ ↔ (ac g).symm (ac g z) ∈ O.1
    rw [RingEquiv.symm_apply_apply]
  refine ⟨⟨O.1.comap (ac g).symm.toRingHom, fun c => ?_, fun e => O.2.2 (eq_top_iff.2 fun z _ => ?_)⟩, key⟩
  · rw [← compatibleActions_apply_algebraMap_atEveryPrime h g, ← key]
    exact O.2.1 c
  · rw [key, e]
    exact ValuationSubring.mem_top _

theorem stabilizes_iff_conj_stabilizes_atEveryPrime {O O' : ValuationSubring K} {g : X.F} (hg : ∀ z : K, z ∈ O ↔ ac g z ∈ O') (d : X.F) :
    (∀ z : K, z ∈ O' ↔ ac d z ∈ O') ↔ ∀ z : K, z ∈ O ↔ ac (g⁻¹ * d * g) z ∈ O := by
  rw [(ac g).surjective.forall]
  refine forall_congr' fun z => ?_
  rw [← hg z, hg (ac _ z), ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel, one_mul]

theorem existsUnique_place_stabilizer_eq_cyc_atEveryPrime (h : compatibleActionsAtEveryPrime M ac r) (hP : cuspPlaceStabilizersAtEveryPrime ac b) (hx : ∀ c : Fin X.n, X.x c ≠ 1)
    (hC : ∀ (c c' : Fin X.n) (t t' d : X.F), d ≠ 1 → d ∈ Cyc (t * X.x c * t⁻¹) → d ∈ Cyc (t' * X.x c' * t'⁻¹) →
      c = c' ∧ t⁻¹ * t' ∈ Cyc (X.x c)) (c : Fin X.n) (t : X.F) :
    ∃! O : Place (Qb p) K, ∀ d : X.F, (∀ z : K, z ∈ O.1 ↔ ac d z ∈ O.1) ↔ d ∈ Cyc (t * X.x c * t⁻¹) := by
  have hy := GM.mem_procyclic_self₃ (t * X.x c * t⁻¹)
  have hy1 : t * X.x c * t⁻¹ ≠ 1 := fun e => hx c (by simpa using e)
  have hov : ∀ O : Place (Qb p) K, (∀ d : X.F, (∀ z : K, z ∈ O.1 ↔ ac d z ∈ O.1) ↔ d ∈ Cyc (t * X.x c * t⁻¹)) →
      O.1.comap (algebraMap M K) = (b c).1 := fun O hO => by
    obtain ⟨c', hc⟩ := (hP.alt O).resolve_left fun e => hy1 (e _ ((hO _).2 hy))
    obtain ⟨t', ht⟩ := hP.st O c' hc
    rwa [(hC c c' t t' _ hy1 hy ((ht _).1 ((hO _).2 hy))).1]
  refine existsUnique_of_exists_of_unique ?_ fun O O' hO hO' => ?_
  · obtain ⟨O, hO⟩ := hP.ex c
    obtain ⟨t0, ht⟩ := hP.st O c hO
    obtain ⟨O', hO'⟩ := exists_place_image_of_compatibleActions_atEveryPrime h O (t * t0⁻¹)
    refine ⟨O', fun d => ?_⟩
    rw [stabilizes_iff_conj_stabilizes_atEveryPrime hO', ht, mem_cyc_conj_iff₄, mem_cyc_conj_iff₄]
    simp [mul_assoc]
  · obtain ⟨g, hg⟩ := hP.tr O O' ((hov O hO).trans (hov O' hO').symm)
    have h1 := (hO _).1 ((stabilizes_iff_conj_stabilizes_atEveryPrime hg _).1 ((hO' _).2 hy))
    have h2 : t * X.x c * t⁻¹ ∈ Cyc (g * t * X.x c * (g * t)⁻¹) := by
      rw [mem_cyc_conj_iff₄] at h1 ⊢
      simpa [mul_assoc] using h1
    have h3 : g ∈ Cyc (t * X.x c * t⁻¹) := by
      rw [mem_cyc_conj_iff₄, mul_assoc]
      exact (hC c c t (g * t) _ hy1 hy h2).2
    refine Subtype.ext (ValuationSubring.ext _ _ fun z => ?_)
    obtain ⟨z, rfl⟩ := (ac g).surjective z
    exact ((hO g).2 h3 z).symm.trans (hg z)

def compatibleActionsRamifiedTowerAtEveryPrime (h : compatibleActionsAtEveryPrime M ac r) (hP : cuspPlaceStabilizersAtEveryPrime ac b) : PreAtEveryPrime A where
  toPre0AtEveryPrime := compatibleActionsTowerAtEveryPrime h
  ram := by
    classical
    choose O0 h0 using hP.ex
    refine ⟨Finset.univ.image O0, fun O e he h1 h2 => ?_⟩
    obtain ⟨c, hc⟩ := (hP.alt O).resolve_left fun e' => h1 (Subtype.ext (SemidirectProduct.ext
      (e' _ fun z => (h2 z).trans (iff_of_eq (congrArg (· ∈ O.1) (compatibleSemidirectAction_apply_of_right_eq_one_atEveryPrime h e he z)))) he))
    obtain ⟨d, hd⟩ := hP.tr (O0 c) O ((h0 c).trans hc.symm)
    exact ⟨O0 c, Finset.mem_image_of_mem _ (Finset.mem_univ c), ⟨SemidirectProduct.inl d, trivial⟩, rfl, fun z =>
      (hd z).trans (iff_of_eq (congrArg (· ∈ O.1) (compatibleSemidirectAction_apply_of_right_eq_one_atEveryPrime h ⟨SemidirectProduct.inl d, trivial⟩ rfl z).symm))⟩
  cusp := fun O => by
    have key : ∀ e : (⊤ : Subgroup (ArithSemidirectProduct₂AtEveryPrime A)), (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → (∀ z : K, z ∈ O.1 ↔ compatibleSemidirectActionAtEveryPrime h e z ∈ O.1) →
        ∀ z : K, z ∈ O.1 ↔ ac (e : ArithSemidirectProduct₂AtEveryPrime A).left z ∈ O.1 :=
      fun e he h2 z => (h2 z).trans (iff_of_eq (congrArg (· ∈ O.1) (compatibleSemidirectAction_apply_of_right_eq_one_atEveryPrime h e he z)))
    rcases hP.alt O with h1 | ⟨c, hc⟩
    · refine ⟨⟨0, X.hyp.2.1.1⟩, 1, fun e he h2 => ?_⟩
      rw [h1 _ (key e he h2)]
      exact Subgroup.one_mem _
    · obtain ⟨t, ht⟩ := hP.st O c hc
      exact ⟨c, t, fun e he h2 => (ht _).1 (key e he h2)⟩

theorem isFullTower_compatibleActionsTower_atEveryPrime (h : compatibleActionsAtEveryPrime M ac r) (hP : cuspPlaceStabilizersAtEveryPrime ac b) (hx : ∀ c : Fin X.n, X.x c ≠ 1)
    (hC : ∀ (c c' : Fin X.n) (t t' d : X.F), d ≠ 1 → d ∈ Cyc (t * X.x c * t⁻¹) → d ∈ Cyc (t' * X.x c' * t'⁻¹) →
      c = c' ∧ t⁻¹ * t' ∈ Cyc (X.x c)) : IsFullTowerAtEveryPrime (compatibleActionsTowerAtEveryPrime h) := by
  refine ⟨rfl, fun c t => ?_, fun O => ?_⟩
  · exact (existsUnique_congr fun O => forall_congr' fun d => iff_congr (compatibleActionsTower_moves_iff_atEveryPrime h d O O) Iff.rfl).2
      (existsUnique_place_stabilizer_eq_cyc_atEveryPrime h hP hx hC c t)
  · rcases hP.alt O with h1 | ⟨c, hc⟩
    · exact Or.inl fun d hd => h1 d ((compatibleActionsTower_moves_iff_atEveryPrime h d O O).1 hd)
    · obtain ⟨t, ht⟩ := hP.st O c hc
      exact Or.inr ⟨c, t, fun d => (compatibleActionsTower_moves_iff_atEveryPrime h d O O).trans (ht d)⟩

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.CurveTower
