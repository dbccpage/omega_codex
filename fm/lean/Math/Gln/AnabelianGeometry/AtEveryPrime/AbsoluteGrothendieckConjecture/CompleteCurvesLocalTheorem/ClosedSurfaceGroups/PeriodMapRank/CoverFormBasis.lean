import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.CoverFormBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.LatticeMapPullback

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.S0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem linearIndependent_pullbackFormCoords₂_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B)
    (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) :
    LinearIndependent ℂ_[p] (fun j => pullbackFormCoords π (z.c j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 : ∀ a', ∑ j, g j * form (z.c j) (π a') = 0 := by
    intro a'
    have := congrArg (fun c => form c a') hg
    simp only [form_lin_c, form_pullbackFormCoords] at this
    rw [this]
    simp [form]
  have hq : GaussFieldAbelConverse.zc p ((p ^ k' : ℕ) : ℤ_[p]) ≠ 0 := by
    rw [map_natCast]
    exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h2 : ∀ a : M.B, ∑ j, g j * form (z.c j) a = 0 := by
    intro a
    obtain ⟨w, hw, hwa⟩ := r1_onto_atEveryPrime M (((p ^ k' : ℕ) : ℤ_[p]) • a)
    have hw' : w ∈ M'.V := (hV w).2 ⟨hw, fun i => by
      rw [hwa, Pi.smul_apply, smul_eq_mul, Nat.cast_pow]
      exact dvd_mul_right _ _⟩
    have h3 := h1 (M'.ab w)
    rw [← hπ w hw', hwa] at h3
    simp only [form_smul_lattice] at h3
    have h4 : GaussFieldAbelConverse.zc p ((p ^ k' : ℕ) : ℤ_[p]) * ∑ j, g j * form (z.c j) a = 0 := by
      rw [Finset.mul_sum, ← h3]
      exact Finset.sum_congr rfl fun j _ => by ring
    exact (mul_eq_zero.1 h4).resolve_left hq
  have h5 : ∑ j, g j • z.c j = 0 := by
    funext i
    have := h2 (Pi.single i 1)
    simp only [form_single_one₂] at this
    simpa [Finset.sum_apply] using this
  exact Fintype.linearIndependent_iff.1 z.c_ind g h5

theorem r1_pt_forms_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B)
    (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) :
    ∃ (c' : Fin (M'.d + 1) → Fin M'.h → ℂ_[p]) (ι : Fin (M.d + 1) ↪ Fin (M'.d + 1)),
      (∀ l, M'.MarkedFormHasWeight₂ 1 (c' l)) ∧ LinearIndependent ℂ_[p] c' ∧ ∀ j, c' (ι j) = pullbackFormCoords π (z.c j) := by
  classical
  have hle : M'.V ≤ M.V := fun w hw => ((hV w).1 hw).1
  have hE := (hEx.2.2.2 X).2.2 M'
  let z0 : PtAtEveryPrime M' := hE.2.1.some
  have hspan := (hE.2.2.2.2 z0).1
  have hind := linearIndependent_pullbackFormCoords₂_atEveryPrime z k' π hV hπ
  set s : Set (Fin M'.h → ℂ_[p]) := Set.range fun j => pullbackFormCoords π (z.c j) with hs_def
  set t : Set (Fin M'.h → ℂ_[p]) := s ∪ Set.range z0.c with ht_def
  obtain ⟨b, hbt, hsb, htb, hbi0⟩ := exists_linearIndepOn_extension (K := ℂ_[p]) (v := id)
    ((linearIndepOn_id_range_iff hind.injective).2 hind) (Set.subset_union_left : s ⊆ t)
  rw [Set.image_id, Set.image_id] at htb
  have hbi : LinearIndependent ℂ_[p] ((↑) : b → Fin M'.h → ℂ_[p]) := hbi0
  have hwt : ∀ c ∈ b, M'.MarkedFormHasWeight₂ 1 c := by
    intro c hc
    rcases hbt hc with ⟨j, rfl⟩ | ⟨l, rfl⟩
    · exact weight_one_pullbackFormCoords_atEveryPrime π hle hπ _ (z.c_wt j)
    · exact z0.c_wt l
  have hsp : Submodule.span ℂ_[p] b = Submodule.span ℂ_[p] (Set.range z0.c) := by
    apply le_antisymm
    · exact Submodule.span_le.2 fun c hc => hspan c (hwt c hc)
    · exact Submodule.span_le.2 fun c hc => htb (Set.subset_union_right hc)
  have hfin : b.Finite := hbi.set_finite_of_isNoetherian
  let _ : Fintype b := hfin.fintype
  have hcard : Fintype.card b = M'.d + 1 := by
    have h1 := (linearIndependent_iff_card_eq_finrank_span.1 hbi)
    have h2 := (linearIndependent_iff_card_eq_finrank_span.1 z0.c_ind)
    rw [Fintype.card_fin] at h2
    rw [h1, h2]
    simp only [Set.finrank]
    rw [Subtype.range_coe, hsp]
  let e : Fin (M'.d + 1) ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ j, pullbackFormCoords π (z.c j) ∈ b := fun j => hsb ⟨j, rfl⟩
  refine ⟨fun l => (e l : Fin M'.h → ℂ_[p]),
    ⟨fun j => e.symm ⟨pullbackFormCoords π (z.c j), hmem j⟩, fun j j' hjj => ?_⟩,
    fun l => hwt _ (e l).2, hbi.comp e e.injective,
    fun j => congrArg Subtype.val (e.apply_symm_apply ⟨pullbackFormCoords π (z.c j), hmem j⟩)⟩
  have h3 := congrArg (fun q => ((e q : b) : Fin M'.h → ℂ_[p])) hjj
  simp only [Equiv.apply_symm_apply] at h3
  exact hind.injective h3

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
