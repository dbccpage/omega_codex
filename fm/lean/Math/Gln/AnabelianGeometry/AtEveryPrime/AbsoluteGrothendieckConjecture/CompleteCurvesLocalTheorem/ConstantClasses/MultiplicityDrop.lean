import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.MultiplicityDrop
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem point_beta_neg₃_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a : M.B) : z.β (-a) = -z.β a := by
  simp only [PtAtEveryPrime.β, form, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

theorem point_eqv_symm₂_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, by rw [point_beta_neg₃_atEveryPrime]; ring⟩

theorem jk_add_beta₂_atEveryPrime (hX : ClosedGroupDataExist₂AtEveryPrime p) (hP : TransportsAndPairsExistAtEveryPrime p) (hK : TransportMatrixModCuspsAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (k : ℕ)
    (x : z.G.CC) (a : M.B) : z.jk k (x + z.β a) = z.jk k x := by
  obtain ⟨act, -, -, -, hp, -⟩ := (((hX.2.2.2 X).2.2 M).2.2.2.2 z).2
  obtain ⟨v, hv, rfl⟩ := hp.2.2.2.1 a
  obtain ⟨t, -, -, -, ht⟩ := ((hP.2 X M).2.2 z).1 v hv 1
  have h := ((hK X X M M z z t).1 x).2 k
  rw [ht x] at h
  exact h

theorem multiplicityDrops_of_constantClassDimensionBound_atEveryPrime (hX : ClosedGroupDataExist₂AtEveryPrime p) (hP : TransportsAndPairsExistAtEveryPrime p) (hK : TransportMatrixModCuspsAtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hS : StepPropertiesAtEveryPrime p) (hE : ConstantClassDimensionBoundAtEveryPrime p) : MultiplicityDropsAtEveryPrime p := by
  classical
  intro X M z hD
  have hc := hC X M z
  obtain ⟨XX, hXX⟩ := hc.2.2.2.1
  have h1 : ∀ x : z.G.CC, ∃ k0 : ℕ, z.Cl x → z.eta x = 0 → ∀ k, k0 ≤ k →
      2 * z.jk k x < z.m x := fun x => by
    by_cases h : z.Cl x ∧ z.eta x = 0
    · obtain ⟨k0, hk⟩ := (hE X M z x hD h.1 h.2).2
      exact ⟨k0, fun _ _ => hk⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose k0 hk0 using h1
  have h2 : ∃ μ1 : ℝ, 0 < μ1 ∧ ∀ x ∈ XX, (∀ i j, ‖z.eta x i j‖ ≤ μ1) → z.eta x = 0 := by
    have : ∀ᶠ μ : ℝ in 𝓝[>] 0, ∀ x ∈ XX, (∀ i j, ‖z.eta x i j‖ ≤ μ) → z.eta x = 0 := by
      rw [Filter.eventually_all_finset]
      intro x _
      by_cases h : z.eta x = 0
      · exact Eventually.of_forall fun _ _ => h
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
        have hp : 0 < ‖z.eta x i j‖ := norm_pos_iff.mpr hj
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with μ hμ hle
        exact absurd (hle i j) (not_le.mpr hμ)
    obtain ⟨μ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨μ, h2, h1⟩
  obtain ⟨μ1, hμ1, hη⟩ := h2
  refine ⟨XX.sup k0 + 1, fun M' z' s hfull hk _ => ?_⟩
  obtain ⟨⟨μ0, hμ0, hsep⟩, ⟨C, hC'⟩, -⟩ := hS X M M' z z' s
  have hsep' : z.Sep s.k (min μ0 μ1) := fun κ κ' a b c => hsep κ κ' a b (c.trans (min_le_left _ _))
  filter_upwards [hC' (min μ0 μ1) (lt_min hμ0 hμ1) hsep'] with N hN x' hx' hη'
  obtain ⟨-, -, -, hnear, hsum, hpar⟩ := hN
  have hc' := hC X M' (s.pt N)
  obtain ⟨XX', hXX'⟩ := hc'.2.2.2.1
  obtain ⟨y, hy, hyx⟩ := hXX'.2.2 x' hx'
  obtain ⟨hm, he⟩ := (hc'.2.2.2.2.2.2.1 y).2.2.2.1 x' hyx
  have hycl := hXX'.1 y hy
  obtain ⟨κ, hκ, -⟩ := hnear y hycl
  obtain ⟨x0, hx0, hx0κ⟩ := hXX.2.2 κ hκ.1
  obtain ⟨hm0, he0⟩ := (hc.2.2.2.2.2.2.1 x0).2.2.2.1 κ hx0κ
  have hη0 : z.eta x0 = 0 := by
    refine hη x0 hx0 fun i j => ?_
    have h := (hpar y x0 hycl ⟨κ, hκ, point_eqv_symm₂_atEveryPrime z hx0κ⟩).1 i j
    rw [← he, hη'] at h
    simp only [StepAtEveryPrime.πC, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub, norm_neg] at h
    rw [(s.scale N).φ_norm] at h
    exact h.trans (min_le_right _ _)
  refine ⟨x0, hXX.1 x0 hx0, hη0, ?_⟩
  obtain ⟨hs1, hs2⟩ := hsum XX' hXX' κ hκ.1
  have hyF : y ∈ XX'.filter (fun x' => (s.scale N).Clu x' κ) :=
    Finset.mem_filter.mpr ⟨hy, κ, 0, hκ, by
      have : z.β 0 = 0 := by simp [PtAtEveryPrime.β, form]
      rw [smul_zero, this, add_zero]⟩
  have hle1 := Finset.single_le_sum (f := fun x' => (s.pt N).m x') (fun _ _ => Nat.zero_le _) hyF
  have hle2 := Finset.single_le_sum (f := fun x' => (s.pt N).ky x')
    (fun _ _ => Nat.zero_le _) hyF
  have hcy := (hE X M' (s.pt N) y ⟨hfull, fun _ _ h => h.elim fun c => c.elim0, M, s.k, hD.1, by omega, s.hV⟩ hycl (he ▸ hη')).1
  have hJ := hk0 x0 (hXX.1 x0 hx0) hη0 s.k ((Finset.le_sup hx0).trans (by omega))
  obtain ⟨a, ha⟩ := point_eqv_symm₂_atEveryPrime z hx0κ
  have hJ' := jk_add_beta₂_atEveryPrime hX hP hK z s.k κ a
  rw [← ha] at hJ'
  have hk' : (s.scale N).k = s.k := rfl
  rw [hk'] at hs2
  omega

theorem familyContainsLevel_of_multiplicityDrops₃_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (hD : MultiplicityDropsAtEveryPrime p) : FamilyContainsLevelAtEveryPrime p := by
  intro X Q hQ
  have key : ∀ (n : ℕ) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), Q M z → (∀ x, z.Cl x → z.eta x = 0 → z.m x ≤ n) →
      ∃ (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M'), Q M' z' ∧ z'.Level := by
    intro n
    induction n with
    | zero => exact fun M z hz h => ⟨M, z, hz, fun x hx h0 => absurd (h x hx h0) (not_le.mpr hx)⟩
    | succ n ih =>
      intro M z hz h
      obtain ⟨hd, hev⟩ := hQ M z hz
      obtain ⟨k0, hk0⟩ := hD X M z hd
      obtain ⟨k, ⟨M', z', s, hk, hf, hst, hN⟩, hk'⟩ := (hev.and (eventually_ge_atTop k0)).exists
      obtain ⟨N, h1, h2⟩ := (hN.and (hk0 M' z' s hf (hk ▸ hk') hst)).exists
      refine ih M' (s.pt N) h1 fun x' a b => ?_
      obtain ⟨x, c, d, e⟩ := h2 x' a b
      have := h x c d
      omega
  intro M z hz
  have hc := hC X M z
  obtain ⟨XX, hXX⟩ := hc.2.2.2.1
  refine key M.R M z hz fun x hx _ => ?_
  obtain ⟨x0, h0, h1⟩ := hXX.2.2 x hx
  have h2 := hc.2.2.2.2.1 XX hXX
  have h3 := Finset.single_le_sum (f := fun x => z.m x) (fun _ _ => Nat.zero_le _) h0
  rw [((hc.2.2.2.2.2.2.1 x0).2.2.2.1 x h1).1]
  omega

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
