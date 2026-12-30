import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenformRestriction.FunctionalExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.Differences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.DenseSubmonoid
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality

namespace AbsoluteGrothendieck.UniformWeights.EigenformRestriction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem freeSys_top_of_basis_free {U : Type} [Group U] [TopologicalSpace U] {R : ℕ} {a : Fin R → U} (ha : basis_Free p U R a) :
    FreeSys p (⊤ : Subgroup U) R fun j => Subgroup.topEquiv.symm (a j) :=
  basis_free_map p (Subgroup.topEquiv (G := U)).symm (continuous_id.subtype_mk _) continuous_subtype_val a ha

theorem exists_continuous_magnus_coordinates (hp : p ≠ 2) {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [CompactSpace U] [T2Space U] [TotallyDisconnectedSpace U] (hU : ProP p U) {R : ℕ}
    (b : Fin R → (⊤ : Subgroup U)) (hb : FreeSys p ⊤ R b) : ∃ c : U → List (Fin R) → ℂ_[p],
      (∀ w, Continuous fun y => c y w) ∧ (∀ y, c y [] = 1) ∧ (∀ w, w ≠ [] → c 1 w = 0) ∧
      ∀ r y, c ((b r : U) * y) = fun w => c y w + 1 * letterMulSeries r (c y) w := by
  have hA : FreeProPHodgeTateWeights.isJointlyContinuousAction p ⊤ U 1 := by
    unfold FreeProPHodgeTateWeights.isJointlyContinuousAction
    simpa using continuous_snd
  obtain ⟨μ, hμ⟩ := MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p ⊤ U 1 R b ⟨hp, by simp, hU, hb, hA⟩
  refine ⟨fun z s => padicIntToComplexPadic p (μ z s), fun s => (SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp (hμ.1 s),
    fun z => by simp [hμ.2.1], fun s hs => ?_, fun s z => ?_⟩
  · simp [TruncatedMagnusSeries.TruncatedDerivation.der_mu_one p hμ, wordSeriesOne, hs]
  · funext t
    cases t with
    | nil => simp [hμ.2.1, letterMulSeries]
    | cons i t =>
      have := SenOperatorTraceBound.MagnusExpansion₂.magnus_generator_mul_sub p hμ s z i t
      rw [sub_eq_iff_eq_add'] at this
      simp only [this, letterMulSeries, map_add, one_mul]
      split_ifs <;> simp

theorem exists_isLeafJetFunctional_extend_of_retract (hI : Ind_Cut p) (hp : p ≠ 2) {U V : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [CompactSpace U] [T2Space U] [TotallyDisconnectedSpace U]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    (hU : ProP p U) (hV : ProP p V) {R k m j : ℕ} {a : Fin R → U} (ha : basis_Free p U R a)
    {y : Fin k → V} (hy : basis_Free p V k y) (ι : V →* U) (hι : Continuous ι) (r : U →* V) (hrc : Continuous r)
    (hri : ∀ v, r (ι v) = v) (ψ : Fin m → U → ℂ_[p]) (hψc : ∀ i, Continuous (ψ i))
    (hψ : ∀ i u v, ψ i (u * v) = ψ i u + ψ i v) (φ : Fin m → V → ℂ_[p]) (hr : ∀ i v, ψ i (ι v) = φ i v)
    (hl : LinearIndependent ℂ_[p] φ) (f : V → ℂ_[p]) (hf : IsLeafJetFunctional p φ j f) :
    ∃ g : U → ℂ_[p], IsLeafJetFunctional p ψ j g ∧ ∀ v, g (ι v) = f v := by
  have hind : ∀ ξ : Fin k → ZMod p, ∃ l ∈ locallyConstantHomsZMod p U, ∀ e, l (ι (y e)) = ξ e := by
    intro ξ
    obtain ⟨t, ⟨ht, hty⟩, -⟩ := hy (Multiplicative (ZMod p)) (CuspedSurfaceGroupWeights.CuspGroups₂.grp_zmod_pgroup p)
      fun e => Multiplicative.ofAdd (ξ e)
    refine ⟨fun u => Multiplicative.toAdd (t (r u)),
      ⟨(ht.comp_continuous hrc).comp Multiplicative.toAdd, fun u v => by simp⟩, fun e => ?_⟩
    simp [hri, hty]
  have hB := basis_main p U hU R _ (freeSys_top_of_basis_free p ha)
  obtain ⟨h, u, hhm, hsep⟩ := hB.2 k (fun e => ι (y e)) hind
  let w : Fin (h + k) → U := Fin.append u fun e => ι (y e)
  let b : Fin R → (⊤ : Subgroup U) := fun s => ⟨w (Fin.cast hhm.symm s), Subgroup.mem_top _⟩
  have hb : FreeSys p ⊤ R b := hB.1 b (by
    intro l hl hl0
    apply hsep l hl
    · intro s
      have h1 := hl0 (Fin.cast hhm (Fin.castAdd k s))
      simpa [b, w] using h1
    · intro e
      have h1 := hl0 (Fin.cast hhm (Fin.natAdd h e))
      simpa [b, w] using h1)
  obtain ⟨c, c1, c2, c3, c4⟩ := exists_continuous_magnus_coordinates p hp hU b hb
  have hdy : Dense ((Submonoid.closure (Set.range y) : Submonoid V) : Set V) :=
    SenOperatorTraceBound.MagnusExpansion₂.dense_submonoid_closure_freeProPBasis p (fun s => (Subgroup.topEquiv (G := V)).symm (y s)) hV (freeSys_top_of_basis_free p hy)
  have hinj : Function.Injective fun e : Fin k => Fin.cast hhm (Fin.natAdd h e) :=
    fun e e' he => by simpa [Fin.ext_iff] using he
  have hey : ∀ e : Fin k, (b (Fin.cast hhm (Fin.natAdd h e)) : U) = ι (y e) := fun e => by simp [b, w]
  exact isLeafJetFunctional_extend_free_basis p hI (fun s => (b s : U)) (SenOperatorTraceBound.MagnusExpansion₂.dense_submonoid_closure_freeProPBasis p b hU hb) c c1 c2 c3 c4 y hdy ι hι _ hinj hey
    ψ hψc hψ φ hr hl f hf

end
end AbsoluteGrothendieck.UniformWeights.EigenformRestriction
