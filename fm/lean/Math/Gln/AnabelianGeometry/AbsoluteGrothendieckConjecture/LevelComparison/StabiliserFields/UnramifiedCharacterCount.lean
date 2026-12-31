import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.SchreierFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.GenusLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements

namespace AbsoluteGrothendieck.LevelTreeComparison.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure fd_In : Prop where
  grp : CurveSurfaceGroup.CurveGroupExists p
  free : CurveSurfaceGroup.FreenessStatement p
  rank : CurveSurfaceGroup.RankFormula p
  rhi : ProPCurveIsomorphisms.RiemannHurwitzWithPoints
  gen : CurveFundamentalGroupGenerators.PuncturedCurveGeneratorBound
  card : CurveFundamentalGroupGenerators.PadicAlgClCardContinuum

theorem fd_desc {G H A : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group H] [TopologicalSpace H]
    [T2Space H] [Group A] (q : G →* H) (hq : Continuous q) (hs : Function.Surjective q) (t : G →* A)
    (ht : IsLocallyConstant t) (hk : ∀ u : G, q u = 1 → t u = 1) :
    ∃ t' : H →* A, IsLocallyConstant t' ∧ ∀ u : G, t' (q u) = t u := by
  obtain ⟨t', ht'⟩ := ProLQuotients.gr_lift q hs t hk
  refine ⟨t', fun s => ?_, ht'⟩
  rw [← (hq.isClosedMap.isQuotientMap hq hs).isOpen_preimage]
  have e : q ⁻¹' (t' ⁻¹' s) = t ⁻¹' s := Set.ext fun u => by simp [ht']
  rw [e]; exact ht s

theorem fd_card_q {G H : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group H] [TopologicalSpace H]
    [T2Space H] (q : G →* H) (hq : Continuous q) (hs : Function.Surjective q)
    (Q : (G →* Multiplicative (ZMod p)) → Prop)
    (hQ : ∀ χ : G →* Multiplicative (ZMod p), IsLocallyConstant χ → (Q χ ↔ ∀ u : G, q u = 1 → χ u = 1)) :
    Nat.card {χ : G →* Multiplicative (ZMod p) // IsLocallyConstant χ ∧ Q χ} = Nat.card (LocallyConstantCharacterModP p H) := by
  symm
  have hl : ∀ χ : LocallyConstantCharacterModP p H, IsLocallyConstant (χ.1.comp q) := fun χ => χ.2.comp_continuous hq
  refine Nat.card_congr (Equiv.ofBijective (fun χ => ⟨χ.1.comp q, hl χ, (hQ _ (hl χ)).2 fun u hu => by
    simp [hu]⟩) ⟨fun χ χ' h => ?_, fun ψ => ?_⟩)
  · refine Subtype.ext (MonoidHom.ext fun y => ?_)
    obtain ⟨u, rfl⟩ := hs y
    exact DFunLike.congr_fun (congrArg Subtype.val h) u
  · obtain ⟨t, ht, htq⟩ := fd_desc q hq hs ψ.1 ψ.2.1 ((hQ _ ψ.2.1).1 ψ.2.2)
    exact ⟨⟨t, ht⟩, Subtype.ext (MonoidHom.ext fun u => htq u)⟩

theorem fd_fin : Finite (Multiplicative (ZMod p)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact Finite.of_equiv _ Multiplicative.ofAdd

theorem fd_card_free {F : Type} [Group F] [TopologicalSpace F] {m : ℕ} {e : Fin m → (⊤ : Subgroup F)}
    (h : FreeSys p ⊤ m e) : Nat.card (LocallyConstantCharacterModP p F) = p ^ m := by
  have := fd_fin p
  have e1 : Nat.card (LocallyConstantCharacterModP p (⊤ : Subgroup F)) = p ^ m := by
    rw [show p ^ m = Nat.card (Fin m → Multiplicative (ZMod p)) by rw [Nat.card_fun, ProLQuotients.gr_card_A, Nat.card_fin]]
    refine Nat.card_congr (Equiv.ofBijective (fun χ i => χ.1 (e i)) ⟨fun χ χ' hh => ?_, fun a => ?_⟩)
    · exact Subtype.ext ((h _ (ProLQuotients.isPGroup_multiplicative_zmod_prime p) fun i => χ.1 (e i)).unique ⟨χ.2, fun _ => rfl⟩
        ⟨χ'.2, fun i => (congrFun hh i).symm⟩)
    · obtain ⟨t, ht, -⟩ := h _ (ProLQuotients.isPGroup_multiplicative_zmod_prime p) a
      exact ⟨⟨t, ht.1⟩, funext ht.2⟩
  rw [← e1]
  have hct : Continuous (QuotientComparison.cm_top : F →* (⊤ : Subgroup F)) := by
    show Continuous fun f : F => (⟨f, Subgroup.mem_top f⟩ : (⊤ : Subgroup F))
    exact continuous_id.subtype_mk _
  exact Nat.card_congr
    { toFun := fun χ => ⟨χ.1.comp (⊤ : Subgroup F).subtype, χ.2.comp_continuous continuous_subtype_val⟩
      invFun := fun χ => ⟨χ.1.comp QuotientComparison.cm_top, χ.2.comp_continuous hct⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def IsHomUnramifiedOutside {k M Ω A : Type} [Field k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] [Group A]
    (S : Finset (Place k M)) (φ : (Ω ≃ₐ[M] Ω) →* A) : Prop :=
  ∀ (V : Place k M) (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω), V ∉ S → CurveSurfaceGroup.Ine V O δ → φ δ = 1

theorem fd_cnt (hI : fd_In p) (hp : p ≠ 2) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (S : Finset (Place (Qb p) M)) (hS : S.Nonempty) :
    Nat.card {χ : (Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod p) // IsLocallyConstant χ ∧ IsHomUnramifiedOutside S χ} =
      p ^ (2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + S.card - 1) := by
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  haveI : IsSepClosure M Ω := IsSepClosure.of_isAlgClosure_of_perfectField M Ω
  haveI : IsGalois M Ω := inferInstance
  obtain ⟨-, ⟨F, _, _, _, _, _, _, π, hπ⟩, -⟩ := hI.grp (Qb p) M Ω S
  obtain ⟨m, e, he, -⟩ := hI.free (Qb p) M Ω F π S hπ hS
  have hm := hI.rank hp M Ω F π S m e hπ hS he
  rw [← hm, Nat.add_sub_cancel, ← fd_card_free p he]
  refine fd_card_q p π hπ.1 hπ.2.1 _ fun χ hχ => ⟨fun h u hu => ?_, fun h V O δ hV hI => h δ ?_⟩
  · have := fd_fin p
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 ((ProLQuotients.isPGroup_multiplicative_zmod_prime p).to_subgroup χ.range)
    exact (hπ.2.2 u).1 hu χ.ker inferInstance (hχ.isOpen_fiber 1) ⟨n, by rw [Subgroup.index_ker, hn]⟩ h
  · exact (hπ.2.2 δ).2 fun N _ _ _ hN => hN V O δ hV hI

end
end AbsoluteGrothendieck.LevelTreeComparison.Fd
