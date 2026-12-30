import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.ActionWithKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.FlagsAndPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel

namespace AbsoluteGrothendieck.LevelTreeComparison.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison AbsoluteGrothendieck.LevelTreeComparison.Ba

theorem fd_cyc {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {A K : Subgroup F}
    [CompactSpace A] (hK : K ≤ A) (z f : A) : f ∈ Cyc z ⊔ K.subgroupOf A ↔ (f : F) ∈ Cyc (z : F) ⊔ K := by
  have e : (Cyc z ⊔ K.subgroupOf A).map A.subtype = Cyc (z : F) ⊔ K := by
    rw [Subgroup.map_sup, Malnormality.procyclic_map_of_continuous A.subtype continuous_subtype_val, Subgroup.subgroupOf_map_subtype,
      inf_eq_left.2 hK]; rfl
  rw [← e]; exact (Subgroup.mem_map_iff_mem A.subtype_injective).symm

variable (p : ℕ) [Fact p.Prime]

theorem fd_E1 (hI : fd_In p) (hp : p ≠ 2) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {KK : Type} [Field KK] [Algebra (Qb p) KK] {St V O' K : Subgroup F} (ac : St →* RingAut KK)
    (hSc : IsClosed (St : Set F)) (hVc : IsClosed (V : Set F)) (hVS : V ≤ St) (hSV : St ≤ nz V) (hSO : St ≤ nz O')
    (hU : IsOpen (V.subgroupOf St : Set St)) (hKS : K ≤ St) (hKV : V ⊓ K = O') (hLin : Lin (Qb p) ac)
    (hK : ∀ f : St, ac f = 1 ↔ (f : F) ∈ K)
    (hT : ∀ (f : F) (n : ℕ), f ∈ St → n ≠ 0 → f ^ n ∈ K → ∃ b : ℕ, Nat.Coprime p b ∧ f ^ b ∈ O')
    (Fl : Set (Subgroup F)) (hF : ∀ Y ∈ Fl, Y ≤ V ∧ V ⊓ nz Y = Y ∧ ¬ Y ≤ O') (hne : Fl.Nonempty)
    (hcyc : ∀ Y ∈ Fl, ∃ ν : St, St ⊓ nz Y = Cyc (ν : F) ⊔ K)
    {g1 n1 : ℕ} (z' : Fin n1 → V) (X' : Fin n1 → Subgroup F)
    (hX : ∀ b : Fin n1, X' b ∈ Fl ∧ V ⊓ nz (X' b) = Cyc (z' b : F) ⊔ O')
    (hL : ∀ Y ∈ Fl, ∃! b : Fin n1, ∃ a ∈ V, Y = cj a (X' b))
    (hGT : IsGaloisTowerRamifiedAtCusps (Qb p) (ac.comp (Subgroup.inclusion hVS)) (O'.subgroupOf V) z' g1) (hrk : HasCharacterRank p O' V (2 * g1 + n1 - 1)) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc (Qb p)) M) (_ : FiniteDimensional (RatFunc (Qb p)) M)
      (_ : Algebra (Qb p) M) (_ : IsScalarTower (Qb p) (RatFunc (Qb p)) M) (j : M →ₐ[Qb p] KK) (γ m : ℕ)
      (z : Fin m → St) (X : Fin m → Subgroup F) (O : Fin m → Place (Qb p) KK), FunctionFieldAdelesRiemannRoch.gen (Qb p) M = γ ∧ Fix ac j ∧
      (∀ c : Fin m, X c ∈ Fl ∧ St ⊓ nz (X c) = Cyc (z c : F) ⊔ K) ∧
      (∀ Y ∈ Fl, ∃! c : Fin m, ∃ a ∈ St, Y = cj a (X c)) ∧ 1 ≤ m ∧ HasCharacterRank p O' St (2 * γ + m - 1) ∧
      (∀ de' : ℕ, HasCharacterRank p O' V (de' + 1) → (V.relIndex St : ℤ) * (2 * γ - 2 + m) ≤ O'.relIndex K * de' ∧
        ((V.relIndex St : ℤ) * (2 * γ - 2 + m) = O'.relIndex K * de' →
          GenBy St K (2 * γ + m - 1) ∧ IsGaloisTowerRamifiedAtCusps (Qb p) ac (K.subgroupOf St) z γ)) ∧
      (∀ (c : Fin m) (f : St), MapsPlaceTo ac f (O c) (O c) ↔ f ∈ Cyc (z c) ⊔ K.subgroupOf St) ∧
      (∀ (c c' : Fin m) (f : St), MapsPlaceTo ac f (O c) (O c') → c = c') ∧
      ∀ P : Place (Qb p) KK, (∃ (c : Fin m) (f : St), MapsPlaceTo ac f (O c) P) ∨
        ∀ f : St, MapsPlaceTo ac f P P → ∃ b : ℕ, Nat.Coprime p b ∧ (f : F) ^ b ∈ O' := by
  have : CompactSpace St := isCompact_iff_compactSpace.1 hSc.isCompact
  have : CompactSpace V := isCompact_iff_compactSpace.1 hVc.isCompact
  have hOV : O' ≤ V := hKV ▸ inf_le_left
  have hOK : O' ≤ K := hKV ▸ inf_le_right
  obtain ⟨-, -, ⟨M1, _, _, _, _, _, j1, hF1, hg1⟩, O1, hP⟩ := hGT
  obtain ⟨m, X, O, hXF, hLs, hs1, hs2, hinj, hov, hfr⟩ := fd_C ac hVS hSV hSO Fl
    (fun Y hY => ⟨(hF Y hY).1, (hF Y hY).2.1.le, (hF Y hY).2.2⟩) X' O1 (fun b => (hX b).1) hL
    (fun b v hv => (hP.1 b ⟨v, hv⟩).trans ((fd_cyc hOV _ _).trans (by rw [← (hX b).2, (hF _ (hX b).1).2.1])))
    (fun P => (hP.2 P).imp (fun ⟨b, v, h⟩ => ⟨b, ⟨v, hVS v.2⟩, v.2, h⟩) fun h v hv h2 => h ⟨v, hv⟩ h2)
  replace hfr := hfr fun f P => ⟨_, cm_Mv_self hLin.1 f P⟩
  choose z hz using fun c => hcyc _ (hXF c)
  have hst : ∀ (c : Fin m) (f : St), MapsPlaceTo ac f (O c) (O c) ↔ f ∈ Cyc (z c) ⊔ K.subgroupOf St := fun c f => by
    rw [fd_cyc hKS, ← hz]
    refine ⟨fun h => ⟨f.2, hs1 c f h⟩, fun h => ?_⟩
    have h2 := cm_Mv_self hLin.1 f (O c)
    rwa [hs2 c f _ h.2 h2] at h2
  have hm : 1 ≤ m := by
    obtain ⟨Y, hY⟩ := hne
    obtain ⟨c, -⟩ := hLs Y hY
    exact c.pos
  have hUn : (V.subgroupOf St).Normal := ⟨fun a ha g => Subgroup.mem_subgroupOf.2 (conj_mem_of_mem_normaliser₂ (hSV g.2) (Subgroup.mem_subgroupOf.1 ha))⟩
  let φ : V →* V.subgroupOf St := (Subgroup.inclusion hVS).codRestrict _ fun v => v.2
  have hφs : Function.Surjective φ := fun u => ⟨⟨u.1, u.2⟩, rfl⟩
  have hφc : Continuous φ := (continuous_subtype_val.subtype_mk _).subtype_mk _
  obtain ⟨M, _, _, _, _, _, j, hFix, hch, hle, heq⟩ := fd_B p hI hp hLin (K := K.subgroupOf St) hK hU hUn j1
    (fun z => Iff.trans ⟨fun h u => h (φ u), fun h u => h ⟨u.1, u.2⟩⟩ (hF1 z)) O O1 hm hinj
    (fun c f P h => by
      obtain ⟨b, v, hv, h2⟩ := hov c f P h
      exact ⟨b, ⟨v, hv⟩, h2⟩)
    (fun P => (hfr P).imp_right fun h u hu h2 => hOK (h u hu h2))
    (fun f n hn h => (hT f n f.2 hn h).imp fun b hb => ⟨hb.1, hOK hb.2⟩)
    (by
      rw [hg1, ← hrk]
      exact Nat.card_congr
        { toFun := fun χ => ⟨χ.1.comp φ, χ.2.1.comp_continuous hφc, fun d hd => χ.2.2 _ (hOK hd)⟩
          invFun := fun χ => ⟨χ.1.comp (Subgroup.subgroupOfEquivOfLe hVS).toMonoidHom, χ.2.1.comp_continuous
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _),
            fun u hu => χ.2.2 _ (hKV ▸ ⟨u.2, hu⟩)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
  have hi : (V.subgroupOf St).index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen _ hU; exact Subgroup.index_ne_zero_of_finite
  have hidx : V.relIndex St = O'.relIndex K * (V.subgroupOf St ⊔ K.subgroupOf St).index := by
    rw [← hKV, Subgroup.inf_relIndex_right, ← Subgroup.relIndex_subgroupOf (H := V) hKS,
      ← Subgroup.relIndex_sup_left (K.subgroupOf St) (V.subgroupOf St), Subgroup.relIndex_mul_index le_sup_left]
    rfl
  have hκ : (0 : ℤ) < O'.relIndex K := by
    exact_mod_cast Nat.pos_of_ne_zero fun h => hi (hidx.trans (by rw [h, zero_mul]))
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j, _, m, z, X, O, rfl, hFix,
    fun c => ⟨hXF c, hz c⟩, hLs, hm, ?_, fun de' hde => ?_, hst, hinj, fun P => (hfr P).imp_right fun h f hf =>
      hT f _ f.2 hi (hOK (h (f ^ (V.subgroupOf St).index) ((V.subgroupOf St).pow_index_mem f) (cm_pow_st hLin.1 hf _)))⟩
  · rw [HasCharacterRank, ← hch]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun χ => and_congr_right fun _ =>
      ⟨fun h f hf => ?_, fun h d hd => h d (hOK hd)⟩)
    obtain ⟨b, hb, h2⟩ := hT f 1 f.2 one_ne_zero (by rwa [pow_one])
    exact fd_kill p χ hb (h _ h2)
  · have e1 : de' + 1 = 2 * g1 + n1 - 1 := Nat.pow_right_injective (Fact.out : p.Prime).two_le (hde.symm.trans hrk)
    have e2 : (2 * g1 - 2 + n1 : ℤ) = de' := by omega
    rw [hg1, e2] at hle heq
    rw [hidx, Nat.cast_mul, mul_assoc]
    refine ⟨mul_le_mul_of_nonneg_left hle hκ.le, fun he => ?_⟩
    obtain ⟨h1, y, hy⟩ := heq (mul_left_cancel₀ hκ.ne' he)
    refine ⟨⟨fun i => y i, le_antisymm (Subgroup.topologicalClosure_minimal _ (sup_le ((Subgroup.closure_le _).2 (by
      rintro _ ⟨i, rfl⟩; exact (y i).2)) hKS) hSc) fun f hf => ?_⟩, hLin, hK,
      ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j, hFix, rfl⟩, O, hst, h1⟩
    set T := (Subgroup.closure (Set.range fun i => (y i : F)) ⊔ K).topologicalClosure
    have h2 : (Subgroup.closure (Set.range y) ⊔ K.subgroupOf St).topologicalClosure ≤ T.subgroupOf St :=
      Subgroup.topologicalClosure_minimal _ (sup_le ((Subgroup.closure_le _).2 (by
        rintro _ ⟨i, rfl⟩
        exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩))))
        fun a ha => Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right ha))
        ((Subgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val)
    exact h2 (hy ▸ Subgroup.mem_top (⟨f, hf⟩ : St))

end
end AbsoluteGrothendieck.LevelTreeComparison.Fd
