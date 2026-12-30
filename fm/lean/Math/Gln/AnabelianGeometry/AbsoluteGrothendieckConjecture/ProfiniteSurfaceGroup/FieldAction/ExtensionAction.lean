import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.FieldAction.OpenNormalSubgroup

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.FieldAction₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {k : Type} [Field k] [CharZero k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {KK : Type} [Field KK] [Algebra k KK] {af : G →* RingAut KK}

theorem ac_mv (h : Lin k af) (O : Place k KK) (t : G) : ∃ O' : Place k KK, ∀ z : KK, z ∈ O'.1 ↔ af t z ∈ O.1 := by
  refine ⟨⟨O.1.comap (af t : KK ≃+* KK).toRingHom, fun s => ?_, fun h => O.2.2 (eq_top_iff.2 fun z _ => ?_)⟩,
    fun _ => Iff.rfl⟩
  · change af t _ ∈ O.1
    rw [h.1]
    exact O.2.1 s
  · obtain ⟨w, rfl⟩ := (af t).surjective z
    have h1 : w ∈ O.1.comap (af t : KK ≃+* KK).toRingHom := by rw [h]; exact ValuationSubring.mem_top w
    exact h1

theorem ac_st [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {O O' : Place k KK} {t y : G}
    (h1 : ∀ z : KK, z ∈ O'.1 ↔ af t z ∈ O.1)
    (ht : ∀ d : G, (∀ z : KK, z ∈ O.1 ↔ af d z ∈ O.1) ↔ d ∈ Cyc (t * y * t⁻¹)) (f : G) :
    MapsPlaceTo af f O' O' ↔ f ∈ Cyc y ⊔ ⊥ := by
  have h := ht (t * f * t⁻¹)
  rw [CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc, show t⁻¹ * (t * f * t⁻¹) * t = f by group] at h
  rw [sup_bot_eq, ← h]
  refine ((af t).surjective.forall.trans (forall_congr' fun w => ?_)).symm
  rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, h1, h1]
  rfl
end

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}
  {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1]
  [T2Space F1] [TotallyDisconnectedSpace F1] {U : Subgroup π.ker} {q : U →* F1} {EU : Subgroup E}

theorem ac_core (hUp : Up_Cut) (malnormal_quotientKernel : Mal_Cut p) (hTr : Tr_Cut p) (hp : p ≠ 2) (hπ : Continuous π) {n g1 n1 : ℕ}
    {x : Fin n → π.ker} {α1 β1 : Fin g1 → F1} {y : Fin n1 → F1} {cb : Fin n1 → Fin n} {tb : Fin n1 → π.ker}
    (hK : ∀ e : E, PreservesCuspClasses₂ x (MulAut.conjNormal e)) (hN : IsOpenNormalInExtension p π U) (hE : IsOpen (EU : Set E))
    (hm : ∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U) (hq : Up p U q) (hL : ListsCuspDoubleCosets x U cb tb) (hI : Img x q cb tb y)
    (hM : MarkSys p α1 β1 y) (ho : IsOpen ((subgroupGaloisProjection p π EU).range : Set (padicAbsGaloisGroup p))) {KK : Type} [Field KK]
    [Algebra (Qb p) KK] {af : F1 →* RingAut KK} (hG : IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g1) (Φ : EU →* RingAut KK)
    (s1 : ∀ d : EU, ProPCurveIsomorphisms.Semi p (π d : padicAbsGaloisGroup p) (Φ d : KK ≃+* KK)) (s2 : ∀ z : KK, IsOpen {d : EU | Φ d z = z})
    (a1 : ∀ u : U, Φ ⟨_, (hm u).2 u.2⟩ = af (q u)) :
    ∃ ac : E →* RingAut KK, (∀ e : E, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (ac e : KK ≃+* KK)) ∧
      (∀ z : KK, IsOpen {e : E | ac e z = z}) ∧ ∀ u : U, ac ((u : π.ker) : E) = af (q u) := by
  have := TowerChain.as_cpt p hπ
  have : CompactSpace EU := isCompact_iff_compactSpace.1 (EU.isClosed_of_isOpen hE).isCompact
  obtain ⟨-, -, m3⟩ := malnormal_quotientKernel hp π.ker n x U F1 q g1 n1 α1 β1 y cb tb hN.1 (TowerChain.as_normal p hN) hq hL hI hM
  obtain ⟨κ, hκ⟩ := ac_kap p hUp hπ hN hq
  have hAr := action_compatible_subgroupGaloisProjection p hπ hq.2.1 hm ho s1 s2 a1
  have hcj := extendedAction_conj_eq p hq.2.1 hm (fun e => (hκ e).2) a1
  have T := fun e : E => hTr hp F1 g1 n1 α1 β1 y _ af _ af EU (subgroupGaloisProjection p π EU) Φ
    Φ (κ.comp EU.subtype) (π e : padicAbsGaloisGroup p) (κ e) ((hUp p π.ker U hN.1).2 _ q hq).1 hM hG hG hAr hAr
    (fun d f => ⟨hcj d f, hcj d f⟩)
    (hκ e).1 (m3 _ _ (TowerChain.as_cont p π e) (TowerChain.as_iff p hN e) (hK e) (hκ e).2) (ac_germ p hπ hN hE hm ho κ e)
  choose θ hθ using fun e : E => (T e).exists
  let ac : E →* RingAut (KK) := MonoidHom.mk' θ fun e e' => (T (e * e')).unique (hθ _)
    ⟨fun s => by
      change θ e (θ e' _) = _
      rw [(hθ e').1 s, (hθ e).1, map_mul]
      rfl, fun f z => by
      change θ e (θ e' _) = af _ (θ e (θ e' z))
      rw [(hθ e').2, (hθ e).2, map_mul κ]
      rfl⟩
  have hE' : ∀ d : EU, ac d = Φ d := fun d => (T d).unique (hθ _) ⟨s1 d, fun f z => by
    have h := hcj d f
    rw [mul_inv_eq_iff_eq_mul] at h
    exact DFunLike.congr_fun h z⟩
  refine ⟨ac, fun e => (hθ e).1, fun z => ?_, fun u => (hE' ⟨_, (hm u).2 u.2⟩).trans (a1 u)⟩
  refine Subgroup.isOpen_of_mem_nhds ((MulAction.stabilizer (RingAut (KK)) z).comap ac) (g := 1)
    (Filter.mem_of_superset ((hE.isOpenEmbedding_subtypeVal.isOpenMap _ (hAr.2.2.2.1 z)).mem_nhds
      ⟨1, by simp, rfl⟩) ?_)
  rintro _ ⟨d, hd, rfl⟩
  change ac d z = z
  rw [hE']
  exact hd

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.FieldAction₂
