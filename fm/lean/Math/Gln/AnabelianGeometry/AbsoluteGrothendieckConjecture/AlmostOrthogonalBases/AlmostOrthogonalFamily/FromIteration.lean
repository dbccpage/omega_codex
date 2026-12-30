import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostOrthogonalFamily.Iteration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostOrthogonalFamily.LowerBoundStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostOrthogonalFamily.Generation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostOrthogonalFamily.BorderedMinors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.DistanceToSpan.CommonDenominator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Generation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Bounded
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.LatticeSeparationMain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.TaylorSeries

namespace AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def mulVecAddHom {S : W4Base p Cp G} {q : ℕ} (M : Matrix (Fin q) (Fin q) S.Ainf) :
    (Fin q → S.Ainf) →+ (Fin q → S.Ainf) where
  toFun := M.mulVec
  map_zero' := Matrix.mulVec_zero M
  map_add' := Matrix.mulVec_add M

theorem mulVecAddHom_apply {S : W4Base p Cp G} {q : ℕ} (M : Matrix (Fin q) (Fin q) S.Ainf)
    (v : Fin q → S.Ainf) : mulVecAddHom M v = M.mulVec v := rfl

end

theorem almost_orthogonal_eigenfamily_of_iteration (hI : orthogonalizationTerminates) (hL : connectionLowerBoundOtherClasses) : almostOrthogonalEigenfamily := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW L Y D C C' N eqv hRe XX E mx hLC C0 hC0
  have hLC' := hLC
  obtain ⟨hsep, -, -, hEx, -, -, -, -, -⟩ := hLC'
  obtain ⟨la0, nnb, hnb⟩ := connection_uniformly_bounded p Cp G S hW L Y D C C' N eqv hRe C0 hC0
  obtain ⟨ngen, hgen⟩ := eigenvectorGeneration_holds p Cp G S hW L Y N XX E mx hLC
  set la := max la0 0 with hla
  set C0' := max C0 0 with hC0'
  set cx := ∑ x ∈ XX, ‖x‖ with hcx
  have hcxle : ∀ x ∈ XX, ‖x‖ ≤ cx := fun x hx =>
    Finset.single_le_sum (f := fun x => ‖x‖) (fun _ _ => norm_nonneg _) hx
  have hpair : ∀ x x' : Cp, ∃ c : ℝ, 0 < c ∧ ∃ n1 : ℕ, (x ∈ XX → x' ∈ XX → x' ≠ x →
      ∀ n, n1 ≤ n → ∀ F ∈ S.A n ⊤, ∀ w ∈ S.A n ⊤, w ≠ 0 →
        c * (S.snorm F * S.snorm w) ≤
          S.snorm (Y.dA n F * w - F * Y.dA n w + S.mono 0 (MvPowerSeries.C (x' - x)) * (F * w))) := by
    intro x x'
    by_cases h : x ∈ XX ∧ x' ∈ XX ∧ x' ≠ x
    · obtain ⟨hx, hx', hne⟩ := h
      have hz : ∀ b ∈ S.lat 0, x' - x ≠ S.be b := fun b hb he =>
        hsep x' hx' x hx hne ⟨b, hb, he.symm⟩
      obtain ⟨δ, hδ, hδb⟩ := positive_distance_from_lattice_image p Cp G S (x' - x) hz
      obtain ⟨c, hc, n1, h1⟩ := quotient_derivation_lower_bound p Cp G S hW L Y C0 hC0 (x' - x) δ hδ hδb
      exact ⟨c, hc, n1, fun _ _ _ n hn F hF w hw hw0 => h1 n hn F hF w hw hw0⟩
    · exact ⟨1, one_pos, 0, fun a b c => absurd ⟨a, b, c⟩ h⟩
  choose cf hcf nf hnf using hpair
  set cmin := (1 + ∑ pr ∈ XX ×ˢ XX, (cf pr.1 pr.2)⁻¹)⁻¹ with hcmin
  have hsum0 : 0 ≤ ∑ pr ∈ XX ×ˢ XX, (cf pr.1 pr.2)⁻¹ :=
    Finset.sum_nonneg fun pr _ => (inv_pos.2 (hcf _ _)).le
  have hcmin0 : 0 < cmin := inv_pos.2 (by linarith)
  have hcminle : ∀ x ∈ XX, ∀ x' ∈ XX, cmin ≤ cf x x' := by
    intro x hx x' hx'
    have h1 : (cf x x')⁻¹ ≤ 1 + ∑ pr ∈ XX ×ˢ XX, (cf pr.1 pr.2)⁻¹ := by
      have := Finset.single_le_sum (f := fun pr : Cp × Cp => (cf pr.1 pr.2)⁻¹)
        (fun pr _ => (inv_pos.2 (hcf _ _)).le)
        (show (x, x') ∈ XX ×ˢ XX from Finset.mem_product.2 ⟨hx, hx'⟩)
      simp only at this
      linarith
    have h2 := inv_anti₀ (inv_pos.2 (hcf x x')) h1
    rwa [inv_inv] at h2
  set nmax := ∑ pr ∈ XX ×ˢ XX, nf pr.1 pr.2 with hnmax
  have hnmaxle : ∀ x ∈ XX, ∀ x' ∈ XX, nf x x' ≤ nmax := fun x hx x' hx' =>
    Finset.single_le_sum (f := fun pr : Cp × Cp => nf pr.1 pr.2) (fun _ _ => Nat.zero_le _)
      (show (x, x') ∈ XX ×ˢ XX from Finset.mem_product.2 ⟨hx, hx'⟩)
  obtain ⟨c', hc'pos, hLB⟩ := hL p Cp G S hW cmin N.B.n hcmin0
  obtain ⟨Kf, hKf1, hIt⟩ := hI p Cp G S hW la C0' cx c' N.B.n (le_max_right _ _) (le_max_right _ _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) hc'pos
  refine ⟨Kf, max (max nnb ngen) (max L.n0 nmax), ?_⟩
  intro n hn naA hNa
  have hn0 : L.n0 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnb' : nnb ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hng : ngen ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnm : nmax ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.small_subset_lat L hn0
  have hr := Y.rho_mem n
  obtain ⟨hA, hB⟩ := hgen n hng naA hNa
  set W := subbundleTowerSections N n (N.B.e (Y.rho n)) with hWdef
  set P : Cp → (Fin N.B.n → S.Ainf) →+ (Fin N.B.n → S.Ainf) :=
    fun x => mulVecAddHom ((E x (Y.rho n)).map (Y.jt n)) with hPdef
  have hEm : ∀ x ∈ XX, ∀ i j, E x (Y.rho n) i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
    fun x hx => (hEx _ hr x hx).1
  have hPself : ∀ x ∈ XX, ∀ u ∈ subbundleTowerSections N n (E x (Y.rho n)), P x u = u := fun x _ u hu => hu.2
  have hPother : ∀ x ∈ XX, ∀ y ∈ XX, x ≠ y → ∀ u ∈ subbundleTowerSections N n (E y (Y.rho n)), P x u = 0 := by
    intro x hx y hy hxy u hu
    rw [hPdef, mulVecAddHom_apply, ← hu.2, Matrix.mulVec_mulVec,
      map_jt_mul_map_jt N n hn0 _ _ (hEm x hx) (hEm y hy), (hEx _ hr x hx).2.2.2.2.1 y hy (Ne.symm hxy),
      Matrix.map_zero _ (jt_map_zero n hn0), Matrix.zero_mulVec]
  have hPmem : ∀ x ∈ XX, ∀ u ∈ W, P x u ∈ subbundleTowerSections N n (E x (Y.rho n)) :=
    fun x hx u hu => (hA u hu).1 x hx
  have hsub : ∀ x ∈ XX, ∀ u ∈ subbundleTowerSections N n (E x (Y.rho n)), u ∈ W := fun x hx u hu => ((hB x hx).1 u hu).1
  have hPsum : ∀ u ∈ W, ∑ x ∈ XX, P x u = u := fun u hu => ((hA u hu).2).symm
  have hPna : ∀ x ∈ XX, ∀ u ∈ W, P x (naA u) = naA (P x u) := by
    intro x hx u hu
    have h1 : naA u = ∑ y ∈ XX, naA (P y u) := by
      conv_lhs => rw [← hPsum u hu]
      rw [map_sum]
    rw [h1, map_sum, Finset.sum_eq_single x]
    · exact hPself x hx _ ((hB x hx).1 _ (hPmem x hx u hu)).2
    · intro y hy hyx
      exact hPother x hx y hy (Ne.symm hyx) _ ((hB y hy).1 _ (hPmem y hy u hu)).2
    · intro h; exact absurd hx h
  have hg : ∀ x : XX, ∃ k : ℕ, ∃ ws : Fin k → Fin N.B.n → S.Ainf,
      (∀ j, ws j ∈ subbundleTowerSections N n (E x.1 (Y.rho n)) ∧
        naA (ws j) = S.mono 0 (MvPowerSeries.C x.1) • ws j) ∧
      ∀ u ∈ subbundleTowerSections N n (E x.1 (Y.rho n)), ∃ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) ∧
        u = ∑ j, g j • ws j := fun x => (hB x.1 x.2).2
  choose kf wsf hwsf hgenf using hg
  set eqι := Fintype.equivFin (Σ x : XX, Fin (kf x)) with heqι
  set ws : Fin (Fintype.card (Σ x : XX, Fin (kf x))) → Fin N.B.n → S.Ainf :=
    fun l => wsf (eqι.symm l).1 (eqι.symm l).2 with hws
  set wcl : Fin (Fintype.card (Σ x : XX, Fin (kf x))) → Cp := fun l => ((eqι.symm l).1 : Cp) with hwcl
  obtain ⟨k, b, cls, hSt, hstop⟩ := hIt L Y n hT W naA XX P _ ws wcl
    (fun u hu => hu.1) (fun u hu u' hu' => AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂.add_mem_subbundleTowerSections N hu hu')
    (fun f hf u hu => AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂.smul_mem_subbundleTowerSections N hf hu) (fun u hu => hNa.1 u hu)
    (fun f hf u hu => hNa.2.1 f hf u hu)
    (fun u hu => (hnb n hnb' naA hNa u hu).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.iSup_nonneg fun i => AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S (u i))))
    (fun f hf => (hC0 n hn0 f hf).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S f)))
    (fun x hx u hu => ⟨hsub x hx _ (hPmem x hx u hu), hPna x hx u hu⟩)
    (fun x hx f hf u hu => by rw [hPdef, mulVecAddHom_apply, mulVecAddHom_apply, Matrix.mulVec_smul])
    hPsum
    (fun x hx u hu => hPself x hx _ (hPmem x hx u hu))
    (fun x hx x' hx' hne u hu => hPother x hx x' hx' hne _ (hPmem x' hx' u hu))
    hcxle
    (fun K hK k b cls hst x hx x' hx' hne h hh hsupp D hD =>
      hLB L Y n hT W naA XX P (fun u hu => hu.1) (fun u hu => hNa.1 u hu)
        (fun f hf u hu => hNa.2.1 f hf u hu)
        (fun y hy y' hy' hne' F hF w hw hw0 =>
          (mul_le_mul_of_nonneg_right (hcminle y hy y' hy')
            (mul_nonneg (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S F)
              (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S w))).trans
          (hnf y y' hy hy' hne' n ((hnmaxle y hy y' hy').trans hnm) F hF w hw hw0))
        K hK k b cls hst x hx x' hx' hne h hh hsupp D hD)
    (fun l => ⟨(eqι.symm l).1.2, hsub _ (eqι.symm l).1.2 _ ((hwsf _ _).1),
      hPself _ (eqι.symm l).1.2 _ ((hwsf _ _).1),
      fun x' hx' hne => hPother x' hx' _ (eqι.symm l).1.2 hne _ ((hwsf _ _).1),
      (hwsf _ _).2⟩)
  obtain ⟨R, hR⟩ := hSt.2.2.2.2
  refine ⟨k, b, cls, fun j => ⟨(hSt.1 j).2, ⟨((hSt.1 j).1).1,
    ((hSt.2.1 j (cls j) (hSt.1 j).2).1 rfl)⟩⟩, ?_, hSt.2.2.1⟩
  intro v hv
  have hbm : ∀ j a, b j a ∈ S.A n ⊤ := fun j a => ((hSt.1 j).1).1 a
  have hwsm : ∀ l a, ws l a ∈ S.A n ⊤ := fun l a => ((hwsf _ _).1).1 a
  have hpart : ∀ x : XX, ∃ g : Fin (kf x) → S.Ainf, (∀ j, g j ∈ S.A n ⊤) ∧
      P x.1 v = ∑ j, g j • wsf x j := fun x => hgenf x _ (hPmem x.1 x.2 v hv)
  choose gf hgf hgfe using hpart
  set h : Fin (Fintype.card (Σ x : XX, Fin (kf x))) → S.Ainf :=
    fun l => gf (eqι.symm l).1 (eqι.symm l).2 with hh
  have hvsum : ∑ l, h l • ws l = v := by
    have e1 : ∑ l, h l • ws l = ∑ i : (Σ x : XX, Fin (kf x)), gf i.1 i.2 • wsf i.1 i.2 :=
      Fintype.sum_equiv eqι.symm _ _ (fun l => rfl)
    rw [e1, Fintype.sum_sigma]
    simp only [← hgfe]
    conv_rhs => rw [← hPsum v hv]
    exact (Finset.sum_coe_sort XX (fun x => P x v))
  obtain ⟨g, hg, hgeq⟩ := AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.commonDenominatorSpan_holds p Cp G S hW n hT N.B.n k _ b R ws hbm hwsm hR
    (fun l a => hstop l (Fin.snoc (α := fun _ => Fin N.B.n) R a)) h
    (fun l => hgf _ _)
  refine ⟨_, det_mem_level_of_entries_mem S n _ (fun a j => hbm j (R a)), hR, g, hg, ?_⟩
  rw [← hgeq, hvsum]
  rfl

end AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂
