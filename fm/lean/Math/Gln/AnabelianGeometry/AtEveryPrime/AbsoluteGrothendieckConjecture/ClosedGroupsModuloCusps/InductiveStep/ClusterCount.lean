import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClusterCount
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClusterSeparation

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology
open AbsoluteGrothendieck.L0 (BaseChangeStatement Conv Eig EigBasis EmbeddingStatement Eqv EtaBoundByIndex FunAuxiliaryStatement GaussField₂ Hol IsHolomorphicOverRadius EtaEmbeddingNaturality EtaExistsUnique IndependenceStatement IsEig KK
  RestrictionToSigmaRingHom SplittingProperty Split ThetaConnection Tors beta chi dZ dd eps es expSeries_add₅ expSeries_zero₅ form onS onZ shift toV val)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0 IsSublatticeBasisIso)
open AbsoluteGrothendieck.W72.Step (st_card st_dim map_restriction_eq st_notin st_rank_map st_rk_ge st_rk_le st_sup)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Clusters₂ (cl_dim cl_notin)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}

open Classical in
theorem cluster_count_of_step_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (s : StepAtEveryPrime z z') {μ : ℝ} (hμ : 0 ≤ μ) (hs : z.Sep s.k μ)
    (hl : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ)
    (hr : ∀ y, (∃ a', y = z.β (s.π a')) ↔ ∃ a, Cong s.k a 0 ∧ y = z.β a)
    {T0 : Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z.G.CC)} {x0 : Fin M'.R → z.G.CC}
    {w0 : Fin M'.R → Fin M'.R → PowerSeries z.G.CC} {i0 : Fin M'.R}
    (hE0 : EigBasis p (fun a => z.β (s.π a)) T0 x0 w0) (hx0 : x0 i0 = 0)
    (h00 : dd (fun a => z.β (s.π a)) (fun r => M'.ab (M'.b r)) (w0 i0) = PowerSeries.X)
    (h01 : ∀ i, i ≠ i0 → dd (fun a => z.β (s.π a)) (fun r => M'.ab (M'.b r)) (w0 i) = 0)
    (L : Matrix (Fin M'.R) (Fin M'.R) z.G.CC) (jb : z.G.CC → ℕ) (Q : Prop)
    (hL : Q → ∀ v, L.mulVec v = 0 → ∑ r, v r * z.β (s.π (M'.ab (M'.b r))) = 0)
    (hiso : ∀ κ, Module.finrank z.G.CC (KK (fun a => z.β (s.π a)) T0 (fun r => M'.ab (M'.b r)) κ) = z.m κ ∧ (Q →
      Module.finrank z.G.CC (AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ClosedEigensectionsKilledAtZero p (fun a => z.β (s.π a)) T0 (fun r => M'.ab (M'.b r)) L κ) ≤ jb κ))
    (hcmp : ∀ x1 w1, EigBasis p z'.β z'.T x1 w1 → ∀ y : z'.G.CC,
      (Finset.univ.filter fun i => IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (x1 i)).card =
        (Finset.univ.filter fun i => IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (s.φ (x0 i))).card ∧ (Q →
      Module.finrank z'.G.CC (Submodule.span z'.G.CC {v : Fin M'.R → z'.G.CC |
          ∃ i, IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (s.φ (x0 i)) ∧ 
            v = (L.map s.φ).mulVec (ev0 fun r => PowerSeries.map s.φ (w0 i r))}) ≤
        Module.finrank z'.G.CC (Submodule.span z'.G.CC {v : Fin M'.R → z'.G.CC |
          ∃ i, IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y (x1 i) ∧ v = (L.map s.φ).mulVec (ev0 (w1 i))}))) :
    (∀ x', z'.RepresentsMarkedClass₂ x' → ∃ κ, s.Near x' κ ∧ ‖x' - s.φ κ‖ ≤ μ) ∧
    ∀ XX', z'.Reps XX' → ∀ κ, z.RepresentsMarkedClass₂ κ →
      ∑ x' ∈ XX'.filter (fun x' => s.Clu x' κ), z'.m x' = z.m κ ∧ (Q →
      ∑ x' ∈ XX'.filter (fun x' => s.Clu x' κ), Module.finrank z'.G.CC (AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ClosedEigensectionsKilledAtZero p z'.β z'.T (fun r => M'.ab (M'.b r)) (L.map s.φ) x') ≤
        jb κ) := by
  obtain ⟨x1, w1, i1, hE1, hx1, h10, h11⟩ := (hC X M' z').1
  have d0 := cl_dim L hE0 h00 h01
  have d1 := cl_dim (L.map s.φ) hE1 h10 h11
  set B : M'.B → z'.G.CC := fun a => s.φ (z.β (s.π a)) with hB
  have hB0 : B 0 = 0 := by simp [hB, beta_zero₂_atEveryPrime]
  have hind : ∀ y, IsNearModLattice B μ y (x1 i1) ↔ IsNearModLattice B μ y (s.φ (x0 i0)) := fun y => by rw [hx0, hx1, map_zero]
  have hcard : ∀ y, (Finset.univ.filter fun i => i ≠ i1 ∧ IsNearModLattice B μ y (x1 i)).card =
      (Finset.univ.filter fun i => i ≠ i0 ∧ IsNearModLattice B μ y (s.φ (x0 i))).card := fun y => by
    have h := (hcmp x1 w1 hE1 y).1
    rw [st_card _ i1, st_card _ i0, hind y] at h
    exact Nat.add_right_cancel h
  have cl0 : ∀ i, i ≠ i0 → z.RepresentsMarkedClass₂ (x0 i) := fun i hi => by
    unfold PtAtEveryPrime.RepresentsMarkedClass₂
    rw [← (hiso _).1, (d0 _).1]
    exact Finset.card_pos.mpr ⟨i, by simpa [hi] using ⟨0, by simp [beta_zero₂_atEveryPrime]⟩⟩
  have cl1 : ∀ i, i ≠ i1 → z'.RepresentsMarkedClass₂ (x1 i) := fun i hi => by
    unfold PtAtEveryPrime.RepresentsMarkedClass₂ PtAtEveryPrime.m PtAtEveryPrime.K
    rw [(d1 _).1]
    exact Finset.card_pos.mpr ⟨i, by simpa [hi] using eqv_beta_refl_atEveryPrime z' _⟩
  have hN : ∀ x', z'.RepresentsMarkedClass₂ x' → ∃ κ, s.Near x' κ ∧ ‖x' - s.φ κ‖ ≤ μ := by
    intro x' hx'
    unfold PtAtEveryPrime.RepresentsMarkedClass₂ PtAtEveryPrime.m PtAtEveryPrime.K at hx'
    rw [(d1 _).1] at hx'
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hx'
    have hi' : i ≠ i1 ∧ Eqv z'.β (x1 i) x' := by simpa using hi
    have h2 : IsNearModLattice B μ x' (x1 i) := nr_of_eqv_atEveryPrime s hμ hl ⟨0, by simpa [hB0, beta_zero₂_atEveryPrime] using hμ⟩ (eqv_beta_symm_atEveryPrime z' hi'.2)
    have h3 : 0 < (Finset.univ.filter fun i => i ≠ i0 ∧ IsNearModLattice B μ x' (s.φ (x0 i))).card := by
      rw [← hcard]
      exact Finset.card_pos.mpr ⟨i, by simp [hi'.1, h2]⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h3
    obtain ⟨hj0, a, ha⟩ : j ≠ i0 ∧ IsNearModLattice B μ x' (s.φ (x0 j)) := by simpa using hj
    have h4 : z.RepresentsMarkedClass₂ (x0 j + z.β (s.π (-a))) := cuspClasses_of_eqv_atEveryPrime hC z ⟨_, rfl⟩ (cl0 j hj0)
    obtain ⟨κ, hκ⟩ := exists_near₂_atEveryPrime hC s x' h4
    refine ⟨κ, hκ, (hκ.2 _ h4).trans ?_⟩
    rw [← norm_neg]
    refine le_trans (le_of_eq (congrArg norm ?_)) ha
    simp only [hB, map_neg, beta_neg_atEveryPrime, map_add]
    ring
  refine ⟨hN, fun XX' hX κ hκ => ?_⟩
  set S := XX'.filter (fun x' => s.Clu x' κ) with hS
  have hA0 : ∀ i, (i ≠ i0 ∧ IsNearModLattice B μ (s.φ κ) (s.φ (x0 i))) ↔ (i ≠ i0 ∧ Eqv (fun a => z.β (s.π a)) (x0 i) κ) :=
    fun i => and_congr_right fun hi => nr_iff_eqv_of_Cl_atEveryPrime s hC hμ hs hr (cl0 i hi) hκ
  have hA1 : ∀ i, (i ≠ i1 ∧ IsNearModLattice B μ (s.φ κ) (x1 i)) ↔ ∃ x' ∈ S, i ≠ i1 ∧ Eqv z'.β (x1 i) x' := by
    intro i
    constructor
    · rintro ⟨hi, hn⟩
      obtain ⟨x', hx', he⟩ := hX.2.2 _ (cl1 i hi)
      exact ⟨x', Finset.mem_filter.mpr ⟨hx', (clu_iff_nr_atEveryPrime s hC hs hr (hN x' (hX.1 x' hx')) hκ).mpr
        (nr_of_eqv_atEveryPrime s hμ hl hn (eqv_beta_symm_atEveryPrime z' he))⟩, hi, eqv_beta_symm_atEveryPrime z' he⟩
    · rintro ⟨x', hx', hi, he⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx'
      exact ⟨hi, nr_of_eqv_atEveryPrime s hμ hl ((clu_iff_nr_atEveryPrime s hC hs hr (hN x' (hX.1 x' h1)) hκ).mp h2) (eqv_beta_symm_atEveryPrime z' he)⟩
  have hsum : ∑ x' ∈ S, (Finset.univ.filter fun i => i ≠ i1 ∧ Eqv z'.β (x1 i) x').card =
      (Finset.univ.filter fun i => i ≠ i0 ∧ Eqv (fun a => z.β (s.π a)) (x0 i) κ).card := by
    rw [← Finset.card_biUnion, ← Finset.filter_congr fun i _ => hA0 i, ← hcard]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hA1]
    · intro a ha b hb hab
      refine Finset.disjoint_left.mpr fun i hi hi' => hab ?_
      exact hX.2.1 a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        (eqv_beta_trans_atEveryPrime z' (eqv_beta_symm_atEveryPrime z' (Finset.mem_filter.mp hi).2.2) (Finset.mem_filter.mp hi').2.2)
  refine ⟨?_, fun hQ => ?_⟩
  · rw [← (hiso κ).1, (d0 κ).1, ← hsum]
    exact Finset.sum_congr rfl fun x' _ => (d1 x').1
  refine le_trans ?_ ((hiso κ).2 hQ)
  have r1 := (hcmp x1 w1 hE1 (s.φ κ)).2 hQ
  have r2 := st_rk_le (fun i => IsNearModLattice B μ (s.φ κ) (x1 i)) i1 fun i => (L.map s.φ).mulVec (ev0 (w1 i))
  have r3 := st_rk_ge (fun i => IsNearModLattice B μ (s.φ κ) (s.φ (x0 i))) i0 (fun i => L.mulVec (ev0 (w0 i)))
    (cl_notin L (hL hQ) h00 h01 _ fun i hi => hi.1)
  have r4 := st_rank_map s.φ {v | ∃ i, IsNearModLattice B μ (s.φ κ) (s.φ (x0 i)) ∧ v = L.mulVec (ev0 (w0 i))}
  have e4 : (fun (v : Fin M'.R → z.G.CC) r => s.φ (v r)) '' {v | ∃ i, IsNearModLattice B μ (s.φ κ) (s.φ (x0 i)) ∧ v = L.mulVec (ev0 (w0 i))} =
      {v | ∃ i, IsNearModLattice B μ (s.φ κ) (s.φ (x0 i)) ∧ 
            v = (L.map s.φ).mulVec (ev0 fun r => PowerSeries.map s.φ (w0 i r))} := by
    have : ∀ i, (fun r => s.φ (L.mulVec (ev0 (w0 i)) r)) =
        (L.map s.φ).mulVec (ev0 fun r => PowerSeries.map s.φ (w0 i r)) := fun i => by
      funext r
      simp only [ev0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, Matrix.mulVec,
        dotProduct, map_sum, map_mul, Matrix.map_apply]
    ext v
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, this i⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, this i⟩
  rw [e4] at r4
  have r5 : Module.finrank z'.G.CC (Submodule.span z'.G.CC
      {v | ∃ i, (i ≠ i1 ∧ IsNearModLattice B μ (s.φ κ) (x1 i)) ∧ v = (L.map s.φ).mulVec (ev0 (w1 i))}) ≤ ∑ x' ∈ S, Module.finrank z'.G.CC
        (Submodule.span z'.G.CC {v | ∃ i, (i ≠ i1 ∧ Eqv z'.β (x1 i) x') ∧ v = (L.map s.φ).mulVec (ev0 (w1 i))}) := by
    refine le_trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_)) (st_sup S _)
    rintro v ⟨i, hi, rfl⟩
    obtain ⟨x', hx', h⟩ := (hA1 i).mp hi
    exact Finset.le_sup (f := fun x' => Submodule.span z'.G.CC
      {v | ∃ i, (i ≠ i1 ∧ Eqv z'.β (x1 i) x') ∧ v = (L.map s.φ).mulVec (ev0 (w1 i))}) hx' (Submodule.subset_span ⟨i, h, rfl⟩)
  have r6 : ∑ x' ∈ S, Module.finrank z'.G.CC (AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ClosedEigensectionsKilledAtZero p z'.β z'.T (fun r => M'.ab (M'.b r)) (L.map s.φ) x') + ∑ x' ∈ S, Module.finrank z'.G.CC
        (Submodule.span z'.G.CC {v | ∃ i, (i ≠ i1 ∧ Eqv z'.β (x1 i) x') ∧ v = (L.map s.φ).mulVec (ev0 (w1 i))}) =
      (Finset.univ.filter fun i => i ≠ i0 ∧ Eqv (fun a => z.β (s.π a)) (x0 i) κ).card := by
    rw [← hsum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x' _ => (d1 x').2
  have r7 := (d0 κ).2
  rw [show {v | ∃ i, (i ≠ i0 ∧ IsNearModLattice B μ (s.φ κ) (s.φ (x0 i))) ∧ v = L.mulVec (ev0 (w0 i))} =
    {v | ∃ i, (i ≠ i0 ∧ Eqv (fun a => z.β (s.π a)) (x0 i) κ) ∧ v = L.mulVec (ev0 (w0 i))} from
      Set.ext fun v => exists_congr fun i => and_congr_left fun _ => hA0 i] at r3
  rw [hind (s.φ κ)] at r2
  omega

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
