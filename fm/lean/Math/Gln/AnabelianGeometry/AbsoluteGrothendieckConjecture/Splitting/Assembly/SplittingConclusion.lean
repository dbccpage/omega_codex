import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Assembly.Transfer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.RankLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.GaloisStability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.TwistRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Abelianisation.Forms

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_form_zero {h : ℕ} (c : Fin h → ℂ_[p]) : form c (0 : Fin h → ℤ_[p]) = 0 := by simp [form]
theorem as_form_single {h : ℕ} (c : Fin h → ℂ_[p]) (j : Fin h) : form c (Pi.single j (1 : ℤ_[p])) = c j := by
  simp [form, Pi.single_apply, apply_ite (GaussFieldAbelConverse.zc p)]

theorem as_neg_mul (f : ℕ) (s : ℤ → ℕ) (hs : {k | s k ≠ 0}.Finite) : neg (fun k => f * s k) = neg s * f := by
  unfold UniformWeightSurfaceGroups.neg
  rw [finsum_mul' _ _ (hs.subset fun k hk => by
    intro h0
    exact hk (by simp [h0]))]
  exact finsum_congr fun k => by split_ifs <;> ring

variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {W : Subgroup F}

def as_Y (L : UniformWeightSurfaceGroups.SurfaceTowerFloor p ρ W) : Submodule ℂ_[p] (ContinuousPadicComplexHoms p W) where
  carrier := {φ | ∀ v : W, L.ab v = 0 → (φ : W → ℂ_[p]) v = 0}
  add_mem' := fun hf hg v hv => by simp [hf v hv, hg v hv]
  zero_mem' := fun v _ => rfl
  smul_mem' := fun c f hf v hv => by simp [hf v hv]

theorem as_Y_rat (hG : GalHypS p H0 F ρ) (hW : IsOpen (W : Set F)) (L : UniformWeightSurfaceGroups.SurfaceTowerFloor p ρ W) : as_Y L ≤
    Submodule.span ℂ_[p] {φ | φ ∈ as_Y L ∧ ∃ l, IsHom p W l ∧ ∀ v : W, (φ : W → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)} := by
  intro φ hφ
  choose u hu hue using fun i : Fin L.h => L.onto (Pi.single i 1)
  have hf : ∀ (i : Fin L.h) (a : Fin L.h → ℤ_[p]), form (Pi.single i (1 : ℂ_[p])) a = GaussFieldAbelConverse.zc p (a i) := by
    intro i a
    simp [form, Pi.single_apply]
  let e : Fin L.h → ContinuousPadicComplexHoms p W := fun i => ⟨fun v => form (Pi.single i 1) (L.ab v), OpenSubgroupModule.OpenSubgroupAbelianisation.ab_form_hom L.hom _⟩
  have : φ = ∑ i, (φ : W → ℂ_[p]) ⟨u i, hu i⟩ • e i := by
    apply Subtype.ext
    funext v
    rw [SplittingTower₂.tw_fac hG hW L u hu hue φ φ.2 hφ v]
    simp [e, hf, mul_comm]
  rw [this]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun v hv => ?_,
    fun y => L.ab y i, L.hom i, fun v => hf i _⟩)
  show form _ (L.ab v) = 0
  rw [hv, hf]; simp

theorem as_nofix (hp : p ≠ 2) {h : ℕ} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]} (hP : Pair p ρ W act ab)
    (hk : ∀ v : W, (∀ φ ∈ HomsOfWeight₂ p ρ W 1, φ v = 0) → ab v = 0) (H : Subgroup (padicInertiaSubgroup p)) (a : Fin h → ℤ_[p])
    (hf : ∀ φ ∈ HomsOfWeight₂ p ρ W 1, ∃ c, ∀ v : W, φ v = form c (ab v))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hfix : ∀ σ ∈ H, acZ p act σ a = a) : a = 0 := by
  obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
  refine hk ⟨v, hv⟩ fun φ hφ => ?_
  obtain ⟨c, hc⟩ := hf φ hφ
  have hw : WtF p act 1 c := (OpenSubgroupModule.OpenSubgroupAbelianisation.ab_wt hP 1 c).2 (by rwa [← funext hc])
  obtain ⟨K, hKo, -, hK⟩ := hw
  rw [hc]
  refine SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds hp (H ⊓ K) 1 _ (hH.inter hKo) one_ne_zero fun σ hσ => ?_
  have := hK σ hσ.2 (ab v)
  rw [hfix σ hσ.1] at this
  rw [W71.Ex.cyclotomicCharPow_eq_chi_zpow]
  exact this.symm

def SplittingAnyWeights (p : ℕ) [Fact p.Prime] : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), UniformWeightSurfaceGroups.Hyp p ρ g a b s → NoNeg p ρ →
    ∀ V : Subgroup F, IsOpen (V : Set F) → UniformWeightSurfaceGroups.SplAt p ρ s V

theorem as_spl_of (h : SplittingAnyWeights p) : UniformWeightSurfaceGroups.SplittingProperty p := fun H0 F _ _ _ _ _ _ ρ g a b s hH hN _ =>
  h H0 F ρ g a b s hH hN

theorem as_fin (hSym : UniformWeightSurfaceGroups.SymAuxiliaryStatement p) (hTow : UniformWeightSurfaceGroups.TowerProperty p) (hQuo : Quo_Cut p) (hOk : FloorSatisfiesDuality p)
    (hReal : Real_Cut p) (hPt : TorsionPointWeightsExist p) (hElv : Elv_Cut p) (h12 : Twelve_Cut p) : SplittingAnyWeights p := by
  intro H0 F _ _ _ _ _ _ ρ g a b s hH hN V hV
  obtain ⟨i0, hi⟩ := hElv H0 F ρ g a b s hH hN V hV
  refine ⟨i0, fun i hi' => ?_⟩
  obtain ⟨hT, -, ⟨H1, hH1, hH10, hk1⟩, hU⟩ := hTow H0 F ρ g a b s hH V hV
  obtain ⟨hW, -, -, ⟨L0⟩, hL⟩ := hT i
  have hWV : tow p ρ V i ≤ V := by
    clear hi' hW hL L0
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (hT i).2.1.le.trans ih
  obtain ⟨H2, hH2, hH20, hk2⟩ := ClosedSurfaceGroups.VertexGaloisAction.keeps_open p ρ hH.1.2.1 hH.1.2.2.2.2.1 _ hW
  obtain ⟨h, act, Nm, ab, ψ, hLat, hP, hG, hC, -, hY, hWt⟩ := hQuo H0 F ρ g a b s hH _ (as_Y L0) (H1 ⊓ H2) hW
    (hH1.inter hH2) (inf_le_left.trans hH10) (fun σ hσ => hk2 σ hσ.2) (as_Y_rat hH.1 hW L0)
    (fun σ hσ l _ φ φ' e e' hφ v hv => by
      rw [e', ← e ⟨ρ σ v, (hk2 σ hσ.2 v).2 v.2⟩]
      exact hφ _ (SplittingTower₂.tw_ab_gal hH.1 L0 σ (hk2 σ hσ.2) v.2 hv))
  have hf : ∀ φ ∈ HomsOfWeight₂ p ρ (tow p ρ V i) 1, ∃ c, ∀ v : tow p ρ V i, φ v = form c (ab v) := fun φ hφ =>
    (hY ⟨φ, hφ.choose_spec.2.2.1⟩).1 fun v hv => (L0.ker v).1 hv φ hφ
  have hker : ∀ v : tow p ρ V i, ab v = 0 ↔ ∀ φ ∈ HomsOfWeight₂ p ρ (tow p ρ V i) 1, φ v = 0 := by
    refine fun v => ⟨fun hv φ hφ => ?_, fun hv => funext fun j => SplittingTower₂.padicInt_eq_zero_of_coe_complex_eq_zero ?_⟩
    · obtain ⟨c, hc⟩ := hf φ hφ
      rw [hc, hv]; simp [form]
    · have := ((hY ⟨_, OpenSubgroupModule.OpenSubgroupAbelianisation.ab_form_hom hC.1 (Pi.single j 1)⟩).2 ⟨_, fun _ => rfl⟩) v ((L0.ker v).2 hv)
      simpa [form, Pi.single_apply] using this
  obtain ⟨g', s', hs', hR⟩ := hReal H0 F ρ g a b s hH _ hW
  let L : UniformWeightSurfaceGroups.SurfaceTowerFloor p ρ (tow p ρ V i) := ⟨g', s', hs', h, ab, hC.1, hC.2.1, hker, ψ, hC.2.2⟩
  obtain ⟨h4, hr⟩ := hi i hi' L
  have h2 : 2 ≤ h := le_trans (by norm_num) h4
  have hkN : ∀ y ∈ TowerIntersection p ρ V, ab y = 0 := (hL L).2.2.1
  obtain ⟨U, T, hA, hch⟩ := hR (TowerIntersection p ρ V) h act Nm ab ψ h2 hLat hP hC (fun y _ hy => hkN y hy)
    fun σ hσ => hk1 σ (hG hσ).1
  have hNW : TowerIntersection p ρ V ≤ tow p ρ V i := iInf_le _ i
  obtain ⟨hpt, heig⟩ := hPt H0 F ρ g a b s hH hN V _ hV hW hNW hWV g' s' h act ab ψ U h2 hs' hP hC hkN hch
  obtain ⟨hfin, hsym, -, h0, -⟩ := hSym H0 F ρ g a b s hH
  have hidx : (tow p ρ V i).index ≠ 0 := by
    have : Finite (F ⧸ tow p ρ V i) := Subgroup.quotient_finite_of_isOpen _ hW
    exact Subgroup.index_ne_zero_of_finite
  have hO := (hOk F _ (TowerIntersection p ρ V) g' h s' ab ψ hH.1.2.2.1 hW hs' hC fun y _ hy => hkN y hy).1
  have hS := h12 (al p s' ab ψ (TowerIntersection p ρ V)) act U Nm T (fun k => (tow p ρ V i).index * s k)
    ⟨hO, hA, hfin.subset fun k hk h => hk (by simp [h]), fun k => congrArg _ (hsym k),
      Nat.one_le_iff_ne_zero.2 (mul_ne_zero hidx (by omega)), hpt⟩ ⟨fun w c hw hc => ?_, fun x hx => ?_,
      fun H y ho _ hy => as_nofix hH.1.1 hP (fun v => (hker v).2) H y hf ho hy⟩ h4 hr
  · refine ⟨L, as_tr H0 F ρ _ _ L _ ?_⟩
    rw [as_neg_mul _ s hfin, ← mul_assoc] at hS
    exact hS
  · by_contra hneg
    have := hN V _ hV hW hNW hWV w _ (not_le.1 hneg) ((hWt w c).1 hw) fun u hu => by
      show form c (ab (u : F)) = 0
      rw [hkN u hu]
      exact as_form_zero (h := h) c
    refine hc (funext fun j => ?_)
    obtain ⟨v, hv, e⟩ := hC.2.1 (Pi.single j 1)
    have h1 : form c (ab v) = 0 := congrFun this ⟨v, hv⟩
    rw [e] at h1
    exact (as_form_single (h := h) c j).symm.trans h1
  · obtain ⟨φ, hφ, rfl⟩ := (heig 1 x).1 hx
    obtain ⟨c, hc⟩ := hf φ hφ
    exact ⟨c, funext fun r => hc _⟩

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly
