import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FixedWeightOneVectors.AbelianisationCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FixedWeightOneVectors.CrossedHomomorphismTrace

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem hc_m (hP : ProP p F) (hS : Surf p (⊤ : Subgroup F)) (V0 V S : Subgroup F) (hV0 : IsOpen (V0 : Set F))
    (hV : IsOpen (V : Set F)) (h1 : V ≤ S) (h2 : S ≤ V0) (k : ℕ) (hn : ∀ g ∈ V0, ∀ v ∈ V, g * v * g⁻¹ ∈ V)
    (hc : ∀ a ∈ V0, ∀ b ∈ V0, (a * b)⁻¹ * (b * a) ∈ V) (hk : ∀ a ∈ V0, a ^ p ^ k ∈ V) (l : F → ℤ_[p])
    (hl : IsHom p V0 l) : ∃ (ι : Type) (_ : Fintype ι) (s : ι → S) (e : ℕ), Fintype.card ι = p ^ e ∧
      V.relIndex S = p ^ e ∧ ∃ m ∈ ContinuousPadicComplexHoms p V, (∀ v, ‖m v‖ ≤ 1) ∧ ∀ u : V, (p : ℂ_[p]) ^ k * padicIntToComplexPadic p (l u) =
        ∑ i, m ⟨(s i : F) * u * (s i : F)⁻¹, hn _ (h2 (s i).2) _ u.2⟩ := by
  classical
  have : CompactSpace V0 := isCompact_iff_compactSpace.mp (V0.isClosed_of_isOpen hV0).isCompact
  obtain ⟨g, a, b, hs⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP hS V0 hV0
  let N : Subgroup V0 := V.subgroupOf V0
  have : N.Normal := ⟨fun v hv g => hn _ g.2 _ hv⟩
  have hNo : IsOpen (N : Set V0) := hV.preimage continuous_subtype_val
  have : Finite (V0 ⧸ N) := N.quotient_finite_of_isOpen hNo
  have : DiscreteTopology (V0 ⧸ N) := QuotientGroup.discreteTopology hNo
  letI : CommGroup (V0 ⧸ N) := { (inferInstance : Group (V0 ⧸ N)) with
    mul_comm := fun a b => QuotientGroup.induction_on a fun a => QuotientGroup.induction_on b fun b =>
      QuotientGroup.eq.2 (hc _ a.2 _ b.2) }
  have hq : ∀ q : V0 ⧸ N, q ^ p ^ k = 1 := fun q => QuotientGroup.induction_on q fun a =>
    (QuotientGroup.eq_one_iff (a ^ p ^ k)).2 (hk _ a.2)
  let π : V0 →* V0 ⧸ N := QuotientGroup.mk' N
  let Sb : Subgroup (V0 ⧸ N) := (S.subgroupOf V0).map π
  letI : Fintype Sb := Fintype.ofFinite _
  obtain ⟨D, Dc, Dm, sm⟩ := hc_cross (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hV0) (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p V0 a b hs) π
    QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective N) k hq Sb (fun x => l x) hl.1.domRestrict
    fun x y => hl.2 _ x.2 _ y.2
  choose s hs1 hs2 using fun t : Sb => Subgroup.mem_map.1 t.2
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 (show IsPGroup p Sb from fun t => ⟨k, Subtype.ext (hq t)⟩)
  have D1 : ∀ q, D 1 q = 0 := fun q => by
    have := Dm 1 1 q
    rw [mul_one, map_one, mul_one] at this
    linear_combination -this
  let j : V → V0 := fun v => ⟨v, h2 (h1 v.2)⟩
  have one : ∀ v : V, π (j v) = 1 := fun v => (QuotientGroup.eq_one_iff _).2 v.2
  refine ⟨Sb, inferInstance, fun t => ⟨s t, hs1 t⟩, e, Nat.card_eq_fintype_card.symm.trans he, ?_,
    fun v => padicIntToComplexPadic p (D (j v) 1), ⟨hc_ioc.comp ((continuous_apply 1).comp (Dc.comp
      (continuous_subtype_val.subtype_mk _))), fun u v => ?_⟩, fun v => ?_, fun u => ?_⟩
  · rw [← he, ← Subgroup.relIndex_subgroupOf h2, ← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  · show padicIntToComplexPadic p (D (j u * j v) 1) = _
    rw [Dm, one, mul_one, AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds.padicIntToComplexPadic_add]
  · rw [AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds.norm_padicIntToComplexPadic]
    exact PadicInt.norm_le_one _
  · have := congrArg (padicIntToComplexPadic p) (sm (j u) 1)
    simp only [padicIntToComplexPadic, map_mul, map_pow, map_natCast, map_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i _ => congrArg (padicIntToComplexPadic p) ?_)
    have h := Dm (s i) (s i)⁻¹ 1
    rw [mul_inv_cancel, D1] at h
    show _ = D (s i * j u * (s i)⁻¹) 1
    rw [Dm, Dm, map_mul, one, hs2] at *
    simp only [mul_one, one_mul] at h ⊢
    linear_combination h
end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Hi
