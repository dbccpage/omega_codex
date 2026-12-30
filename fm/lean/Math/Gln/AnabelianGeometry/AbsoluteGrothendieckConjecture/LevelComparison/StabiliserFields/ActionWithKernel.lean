import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.FaithfulAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension

namespace AbsoluteGrothendieck.LevelTreeComparison.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
variable (p : ℕ) [Fact p.Prime]

theorem fd_B (hI : fd_In p) (hp : p ≠ 2) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {KK : Type} [Field KK] [Algebra (Qb p) KK] {af : G →* RingAut KK} (hLin : Lin (Qb p) af) {K : Subgroup G}
    (hK : ∀ f : G, af f = 1 ↔ f ∈ K) {U : Subgroup G} (hU : IsOpen (U : Set G)) (hUn : U.Normal)
    {M1 : Type} [Field M1] [Algebra (RatFunc (Qb p)) M1] [FiniteDimensional (RatFunc (Qb p)) M1] [Algebra (Qb p) M1] [IsScalarTower (Qb p) (RatFunc (Qb p)) M1]
    (j1 : M1 →ₐ[Qb p] KK) (hF1 : Fix (af.comp U.subtype) j1) {m n1 : ℕ} (O : Fin m → Place (Qb p) KK)
    (O1 : Fin n1 → Place (Qb p) KK) (hm : 1 ≤ m)
    (hinj : ∀ (c c' : Fin m) (f : G), MapsPlaceTo af f (O c) (O c') → c = c')
    (hov : ∀ (c : Fin m) (f : G) (P : Place (Qb p) KK), MapsPlaceTo af f (O c) P → ∃ (b : Fin n1) (u : U), MapsPlaceTo af u (O1 b) P)
    (hfree : ∀ P : Place (Qb p) KK, (∃ (c : Fin m) (f : G), MapsPlaceTo af f (O c) P) ∨ ∀ u ∈ U, MapsPlaceTo af u P P → u ∈ K)
    (hT : ∀ (f : G) (n : ℕ), n ≠ 0 → f ^ n ∈ K → ∃ b : ℕ, Nat.Coprime p b ∧ f ^ b ∈ K)
    (hrk : Nat.card {χ : U →* Multiplicative (ZMod p) // IsLocallyConstant χ ∧ ∀ u : U, (u : G) ∈ K → χ u = 1} =
      p ^ (2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M1 + n1 - 1)) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc (Qb p)) M) (_ : FiniteDimensional (RatFunc (Qb p)) M)
      (_ : Algebra (Qb p) M) (_ : IsScalarTower (Qb p) (RatFunc (Qb p)) M) (j : M →ₐ[Qb p] KK),
      Fix af j ∧ Nat.card {χ : G →* Multiplicative (ZMod p) // IsLocallyConstant χ ∧ ∀ f ∈ K, χ f = 1} =
        p ^ (2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + m - 1) ∧
      ((U ⊔ K).index : ℤ) * (2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) M : ℤ) - 2 + m) ≤ 2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) M1 : ℤ) - 2 + n1 ∧
      (((U ⊔ K).index : ℤ) * (2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) M : ℤ) - 2 + m) = 2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) M1 : ℤ) - 2 + n1 →
        (∀ P : Place (Qb p) KK, (∃ (c : Fin m) (f : G), MapsPlaceTo af f (O c) P) ∨ ∀ f : G, MapsPlaceTo af f P P → f ∈ K) ∧
        ∃ y : Fin (2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + m - 1) → G,
          (Subgroup.closure (Set.range y) ⊔ K).topologicalClosure = ⊤) := by
  have eK : K = af.ker := Subgroup.ext fun f => (hK f).symm
  subst eK
  have hc : IsClosed (af.ker : Set G) := by
    have : (af.ker : Set G) = ⋂ z : KK, (CompactGroupGalois.ringAutStabiliser af z : Set G) := Set.ext fun f => by
      rw [Set.mem_iInter]
      exact ⟨fun h z => by show af f z = z; rw [MonoidHom.mem_ker.1 h]; rfl, fun h => RingEquiv.ext h⟩
    rw [this]
    exact isClosed_iInter fun z => Subgroup.isClosed_of_isOpen _ (hLin.2 z)
  have := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ af.ker hc
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  let mk := QuotientGroup.mk' af.ker
  have hs : Function.Surjective mk := QuotientGroup.mk'_surjective _
  have hmc : Continuous mk := QuotientGroup.continuous_mk
  have h1 : ∀ f : G, mk f = 1 ↔ f ∈ af.ker := fun f => QuotientGroup.eq_one_iff f
  let ab : G ⧸ af.ker →* RingAut KK := QuotientGroup.kerLift af
  have hab : ∀ f : G, ab (mk f) = af f := fun _ => rfl
  have hLb : Lin (Qb p) ab := ⟨fun f c => by obtain ⟨f, rfl⟩ := hs f; exact hLin.1 f c, fun z =>
    (QuotientGroup.isQuotientMap_mk af.ker).isOpen_preimage.1 (hLin.2 z)⟩
  let qU : U →* U.map mk := mk.subgroupMap U
  have hqs : Function.Surjective qU := mk.subgroupMap_surjective U
  have hqc : Continuous qU := (hmc.comp continuous_subtype_val).subtype_mk _
  obtain ⟨M, _, _, _, _, _, j, hFix, hch, hle, heq⟩ := fd_A p hI hp hLb
    (fun f h => QuotientGroup.kerLift_injective af (h.trans (map_one _).symm)) (U := U.map mk)
    (QuotientGroup.isOpenMap_coe _ hU) (hUn.map mk hs) j1
    (fun z => Iff.trans ⟨fun h u => h (qU u), fun h u => by obtain ⟨u, rfl⟩ := hqs u; exact h u⟩ (hF1 z)) O O1 hm
    (fun c c' f h => by obtain ⟨f, rfl⟩ := hs f; exact hinj c c' f h)
    (fun c f P h => by
      obtain ⟨f, rfl⟩ := hs f
      obtain ⟨b, u, hu⟩ := hov c f P h
      exact ⟨b, qU u, hu⟩)
    (fun P => (hfree P).imp (fun ⟨c, f, h⟩ => ⟨c, mk f, h⟩) fun h => by
      rintro _ ⟨u, hu, rfl⟩ h2
      exact (h1 u).2 (h u hu h2))
    (fun f n hn h => by
      obtain ⟨f, rfl⟩ := hs f
      obtain ⟨b, hb, h2⟩ := hT f n hn ((h1 _).1 (by rw [map_pow]; exact h))
      exact ⟨b, hb, by rw [← map_pow]; exact (h1 _).2 h2⟩)
    (by
      rw [← hrk]
      exact (fd_card_q p qU hqc hqs _ fun χ _ => forall_congr' fun u => imp_congr_left
        ((h1 u).symm.trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)).symm)
  have hidx : (U.map mk).index = (U ⊔ af.ker).index := by
    rw [Subgroup.index_map, MonoidHom.range_eq_top.2 hs, Subgroup.index_top, mul_one, QuotientGroup.ker_mk']
  rw [hidx] at hle heq
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j,
    fun z => Iff.trans ⟨fun h f => by obtain ⟨f, rfl⟩ := hs f; exact h f, fun h f => h (mk f)⟩ (hFix z), ?_, hle,
    fun he => ⟨fun P => ((heq he).1 P).imp (fun ⟨c, f, h⟩ => by obtain ⟨f, rfl⟩ := hs f; exact ⟨c, f, h⟩)
      fun h f hf => (h1 f).1 (h (mk f) hf), ?_⟩⟩
  · rw [← hch]
    exact fd_card_q p mk hmc hs _ fun χ _ => forall_congr' fun u => imp_congr_left (h1 u).symm
  · obtain ⟨y, hy⟩ := (heq he).2
    choose y' hy' using fun i => hs (y i)
    refine ⟨y', ?_⟩
    set T := (Subgroup.closure (Set.range y') ⊔ af.ker).topologicalClosure
    have hT1 : af.ker ≤ T := le_sup_right.trans (Subgroup.le_topologicalClosure _)
    have h2 : (Subgroup.closure (Set.range y)).topologicalClosure ≤ T.map mk :=
      Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by
        rintro _ ⟨i, rfl⟩
        exact ⟨y' i, Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)),
          hy' i⟩)) (hmc.isClosedMap _ (Subgroup.isClosed_topologicalClosure _))
    rw [eq_top_iff]
    intro f _
    obtain ⟨t, ht, htf⟩ := h2 (hy ▸ Subgroup.mem_top (mk f))
    have : t⁻¹ * f ∈ af.ker := (h1 _).1 (by rw [map_mul, map_inv, htf, inv_mul_cancel])
    simpa using T.mul_mem ht (hT1 this)

end
end AbsoluteGrothendieck.LevelTreeComparison.Fd
