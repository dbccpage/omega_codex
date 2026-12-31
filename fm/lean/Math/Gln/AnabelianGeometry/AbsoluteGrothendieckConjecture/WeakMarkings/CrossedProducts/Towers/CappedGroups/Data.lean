import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure GmDat where
  X : Ctx p
  A : Arith X
  U : Subgroup X.F
  hU : IsOpen (U : Set X.F)
  y0 : X.F
  gU : ℕ
  m : ℕ
  αU : Fin gU → U
  βU : Fin gU → U
  y : Fin (m + 1) → U
  hM : MarkSys p αU βU y
  hCO : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x U y
  v : X.F
  hv : v ∈ U
  hlast : Cyc (y (Fin.last m) : X.F) = Cyc (v * y0 * v⁻¹)
  hy0 : y0 ∈ U
  hm : 3 ≤ m
  c0 : Fin X.n
  hAt0 : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0)
  e1 : Fin m
  he1 : (y e1.castSucc : X.F) ∈ Cyc (X.x c0)
  H1 : Subgroup (padicInertiaSubgroup p)
  hH1 : H1 ≤ X.H0
  ρU : H1 →* MulAut U
  hρU : ∀ (σ : H1) (u : U), ((ρU σ u : U) : X.F) = X.ρ ⟨σ, hH1 σ.2⟩ u
  hMU : MarkedGaloisHypotheses p H1 U ρU αU βU y
  hWU : OnlyWeightsZeroOne p ρU
  G2 : Subgroup (padicAbsGaloisGroup p)
  galoisSubgroup_isOpen : IsOpen (G2 : Set (padicAbsGaloisGroup p))
  galoisSubgroup_le : G2 ≤ A.G1
  mem_inertiaSubgroup_of_mem : ∀ τ : padicInertiaSubgroup p, (τ : padicAbsGaloisGroup p) ∈ G2 → τ ∈ H1
  action_mem_openSubgroup : ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ G2 → ∀ u ∈ U, A.ρ1 σ u ∈ U
  factorSystem_mem_openSubgroup : ∀ s t : A.G1, (s : padicAbsGaloisGroup p) ∈ G2 → (t : padicAbsGaloisGroup p) ∈ G2 → A.co s t ∈ U
  ye : Fin (m + 1) → Multiplicative ℤ_[p] →* U
  continuous_family₂ : ∀ e, Continuous (ye e)
  cuspParam_one : ∀ e, ye e (Multiplicative.ofAdd 1) = y e
  hkeep : ∀ e (σ : A.G1), (σ : padicAbsGaloisGroup p) ∈ G2 → ∃ w ∈ U,
    A.ρ1 σ (y e) = w * (ye e (Multiplicative.ofAdd ((A.u σ : ℤ_[p]ˣ) : ℤ_[p])) : X.F) * w⁻¹

section
variable {G T : Type} [Group T]

def restrictAutToSubgroup (U : Subgroup T) (e : MulAut T) (h : ∀ u ∈ U, e u ∈ U) (h' : ∀ u ∈ U, e.symm u ∈ U) :
    MulAut U where
  toFun u := ⟨e (u : T), h u u.2⟩
  invFun u := ⟨e.symm (u : T), h' u u.2⟩
  left_inv u := Subtype.ext (e.symm_apply_apply (u : T))
  right_inv u := Subtype.ext (e.apply_symm_apply (u : T))
  map_mul' u u' := Subtype.ext (map_mul e (u : T) u')

theorem subgroup_map_mulAut_eq_self (N : Subgroup T) (e : MulAut T) (h : ∀ z ∈ N, e z ∈ N) (h' : ∀ z ∈ N, e.symm z ∈ N) :
    N.map ((e : T ≃* T) : T →* T) = N := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact h z hz
  · intro z hz
    exact ⟨e.symm z, h' z hz, e.apply_symm_apply z⟩

def quotientInducedAut (N : Subgroup T) [N.Normal] (e : MulAut T) (h : ∀ z ∈ N, e z ∈ N)
    (h' : ∀ z ∈ N, e.symm z ∈ N) : MulAut (T ⧸ N) :=
  QuotientGroup.congr N N e (subgroup_map_mulAut_eq_self N e h h')

theorem quotientInducedAut_mk (N : Subgroup T) [N.Normal] (e : MulAut T) (h : ∀ z ∈ N, e z ∈ N)
    (h' : ∀ z ∈ N, e.symm z ∈ N) (z : T) : quotientInducedAut N e h h' (z : T ⧸ N) = ((e z : T) : T ⧸ N) :=
  QuotientGroup.congr_mk _ _ _ (subgroup_map_mulAut_eq_self N e h h') _

theorem quotientInducedAut_cont [TopologicalSpace G] [TopologicalSpace T] [IsTopologicalGroup T] (N : Subgroup T)
    [N.Normal] (ρ : G → MulAut T) (h : ∀ g, ∀ z ∈ N, ρ g z ∈ N) (h' : ∀ g, ∀ z ∈ N, (ρ g).symm z ∈ N)
    (hc : Continuous fun q : G × T => ρ q.1 q.2) :
    Continuous fun q : G × (T ⧸ N) => quotientInducedAut N (ρ q.1) (h q.1) (h' q.1) q.2 := by
  have hq : IsOpenQuotientMap (Prod.map id ((↑) : T → T ⧸ N) : G × T → G × (T ⧸ N)) :=
    IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk
  rw [hq.isQuotientMap.continuous_iff]
  have : (fun q : G × (T ⧸ N) => quotientInducedAut N (ρ q.1) (h q.1) (h' q.1) q.2) ∘ (Prod.map id ((↑) : T → T ⧸ N)) =
      fun q : G × T => ((ρ q.1 q.2 : T) : T ⧸ N) := by
    funext q
    exact quotientInducedAut_mk N (ρ q.1) (h q.1) (h' q.1) q.2
  rw [this]
  exact QuotientGroup.continuous_mk.comp hc

end

namespace GmDat
variable {p}
variable (D : GmDat p)

instance cappedData_compactSpace : CompactSpace D.U :=
  isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ D.hU).isCompact

def gm_S : Set (Fin (D.m + 1)) := (Set.range (Fin.castSucc : Fin D.m → Fin (D.m + 1)))ᶜ

def gm_K : Subgroup D.U := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_N D.y D.gm_S

instance gm_iN : D.gm_K.Normal := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_N_normal _ _

abbrev gm_Q : Type := D.U ⧸ D.gm_K

instance gm_iT2 : T2Space D.gm_Q := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_t2 _ _
instance gm_iTD : TotallyDisconnectedSpace D.gm_Q := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.instTotallyDisconnectedCuspQuotient _ _

def cappedInertiaSubgroup : Subgroup (padicInertiaSubgroup p) := D.G2.comap (padicInertiaSubgroup p).subtype

theorem cappedInertiaSubgroup_le : D.cappedInertiaSubgroup ≤ D.H1 := fun τ hτ => D.mem_inertiaSubgroup_of_mem τ hτ

theorem isOpen_cappedInertiaSubgroup : IsOpen (D.cappedInertiaSubgroup : Set (padicInertiaSubgroup p)) :=
  D.galoisSubgroup_isOpen.preimage continuous_subtype_val

def restrictedInertiaAction : D.cappedInertiaSubgroup →* MulAut D.U := D.ρU.comp (Subgroup.inclusion D.cappedInertiaSubgroup_le)

theorem marking_hypotheses_restrictedInertiaAction : MarkedGaloisHypotheses p D.cappedInertiaSubgroup D.U D.restrictedInertiaAction D.αU D.βU D.y := marked_hypotheses_restrict_open_subgroup D.cappedInertiaSubgroup_le D.ρU D.isOpen_cappedInertiaSubgroup D.hMU

def gm_ρY : D.cappedInertiaSubgroup →* MulAut D.gm_Q :=
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_rho D.restrictedInertiaAction D.marking_hypotheses_restrictedInertiaAction.1.2.2.2.2.1 D.y D.marking_hypotheses_restrictedInertiaAction.2.2 D.gm_S

def gm_inc : D.G2 →* D.A.G1 := Subgroup.inclusion D.galoisSubgroup_le

theorem gm_inc_cont : Continuous D.gm_inc := by
  show Continuous fun x : D.G2 => (⟨(x : padicAbsGaloisGroup p), D.galoisSubgroup_le x.2⟩ : D.A.G1)
  exact continuous_subtype_val.subtype_mk _

theorem arithmetic_action_mem_open_subgroup (σ : D.G2) (u : D.X.F) (hu : u ∈ D.U) : D.A.ρ1 (D.gm_inc σ) u ∈ D.U :=
  D.action_mem_openSubgroup (D.gm_inc σ) σ.2 u hu

theorem gm_co_mem (σ τ : D.G2) : D.A.co (D.gm_inc σ) (D.gm_inc τ) ∈ D.U :=
  D.factorSystem_mem_openSubgroup (D.gm_inc σ) (D.gm_inc τ) σ.2 τ.2

def gm_co (σ τ : D.G2) : D.U := ⟨D.A.co (D.gm_inc σ) (D.gm_inc τ), D.gm_co_mem σ τ⟩

theorem gm_symm (σ : D.G2) (u : D.X.F) : (D.A.ρ1 (D.gm_inc σ)).symm u =
    D.A.ρ1 (D.gm_inc σ⁻¹) ((D.A.co (D.gm_inc σ) (D.gm_inc σ⁻¹))⁻¹ * u * D.A.co (D.gm_inc σ) (D.gm_inc σ⁻¹)) := by
  rw [MulEquiv.symm_apply_eq, show D.gm_inc σ⁻¹ = (D.gm_inc σ)⁻¹ from map_inv _ _, D.A.ρ_ρ_inv]
  group

theorem arithmetic_action_symm_mem_open_subgroup (σ : D.G2) (u : D.X.F) (hu : u ∈ D.U) : (D.A.ρ1 (D.gm_inc σ)).symm u ∈ D.U := by
  rw [D.gm_symm]
  have hc := D.gm_co_mem σ σ⁻¹
  exact D.arithmetic_action_mem_open_subgroup σ⁻¹ _ (D.U.mul_mem (D.U.mul_mem (D.U.inv_mem hc) hu) hc)

def gm_ρG (σ : D.G2) : MulAut D.U := restrictAutToSubgroup D.U (D.A.ρ1 (D.gm_inc σ)) (D.arithmetic_action_mem_open_subgroup σ) (D.arithmetic_action_symm_mem_open_subgroup σ)

theorem gm_ρG_apply (σ : D.G2) (u : D.U) : ((D.gm_ρG σ u : D.U) : D.X.F) = D.A.ρ1 (D.gm_inc σ) u := rfl

theorem gm_ρG_contσ (σ : D.G2) : Continuous (D.gm_ρG σ) := by
  show Continuous fun u : D.U => (⟨D.A.ρ1 (D.gm_inc σ) u, D.arithmetic_action_mem_open_subgroup σ u u.2⟩ : D.U)
  exact ((D.A.cont.comp (continuous_const.prodMk continuous_id)).comp continuous_subtype_val).subtype_mk _

theorem galois_action_mem_capping_kernel (σ : D.G2) (z : D.U) (hz : z ∈ D.gm_K) : D.gm_ρG σ z ∈ D.gm_K := by
  rw [gm_K, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_N_mem] at hz ⊢
  intro W hWo hWn hWy
  have hc : Continuous (D.gm_ρG σ) := D.gm_ρG_contσ σ
  refine hz (W.comap (D.gm_ρG σ).toMonoidHom) (hWo.preimage hc) (hWn.comap _) fun b hb => ?_
  obtain ⟨w, hw, hwe⟩ := D.hkeep b (D.gm_inc σ) σ.2
  show D.gm_ρG σ (D.y b) ∈ W
  have h1 : D.gm_ρG σ (D.y b) = ⟨w, hw⟩ * D.ye b (Multiplicative.ofAdd
      ((D.A.u (D.gm_inc σ) : ℤ_[p]ˣ) : ℤ_[p])) * ⟨w, hw⟩⁻¹ := by
    apply Subtype.ext
    rw [gm_ρG_apply, hwe]
    rfl
  rw [h1]
  exact hWn.conj_mem _ (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_e_mem (D.ye b) (D.continuous_family₂ b) W (Subgroup.isClosed_of_isOpen _ hWo)
    (by rw [D.cuspParam_one]; exact hWy b hb) _) _

theorem gm_ρG_symm (σ : D.G2) (z : D.U) :
    (D.gm_ρG σ).symm z = D.gm_ρG σ⁻¹ ((D.gm_co σ σ⁻¹)⁻¹ * z * D.gm_co σ σ⁻¹) :=
  Subtype.ext (D.gm_symm σ z)

theorem galois_action_symm_mem_capping_kernel (σ : D.G2) (z : D.U) (hz : z ∈ D.gm_K) : (D.gm_ρG σ).symm z ∈ D.gm_K := by
  rw [D.gm_ρG_symm]
  refine D.galois_action_mem_capping_kernel σ⁻¹ _ ?_
  simpa using D.gm_iN.conj_mem z hz (D.gm_co σ σ⁻¹)⁻¹

def gm_ρQ (σ : D.G2) : MulAut D.gm_Q := quotientInducedAut D.gm_K (D.gm_ρG σ) (D.galois_action_mem_capping_kernel σ) (D.galois_action_symm_mem_capping_kernel σ)

open Classical in
def cappedQuotientProjection : D.X.F → D.gm_Q := fun u => if h : u ∈ D.U then ((⟨u, h⟩ : D.U) : D.gm_Q) else 1

theorem cappedQuotientProjection_coe (u : D.U) : D.cappedQuotientProjection u = (u : D.gm_Q) := by
  classical
  simp only [cappedQuotientProjection, dif_pos u.2]

end GmDat
end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hodgeTate_of_surjective_equivariant {G1 : Subgroup (padicAbsGaloisGroup p)} (hG : IsOpen (G1 : Set (padicAbsGaloisGroup p))) {F : Type} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] {E : Type} [Group E] [TopologicalSpace E]
    [T2Space E] (ρ : G1 → MulAut F) (ρ' : G1 → MulAut E) (π : F →* E) (hπ : Continuous π)
    (hs : Function.Surjective π) (he : ∀ σ z, π (ρ σ z) = ρ' σ (π z)) (hp : p ≠ 2)
    (hHT : HasHodgeTateOpenHomology ρ) : HasHodgeTateOpenHomology ρ' := by
  classical
  intro U' hU' φ hφ
  have hUo : IsOpen ((U'.comap π : Subgroup F) : Set F) := hU'.preimage hπ
  have hφ0 : isContinuousHomToCp p (U'.comap π) (fun u => φ ⟨π u, u.2⟩) :=
    ⟨hφ.1.comp ((hπ.comp continuous_subtype_val).subtype_mk _), fun u v => by
      have e : (⟨π ((u * v : U'.comap π) : F), (u * v).2⟩ : U') = ⟨π u, u.2⟩ * ⟨π v, v.2⟩ :=
        Subtype.ext (map_mul π _ _)
      exact (congrArg φ e).trans (hφ.2 _ _)⟩
  obtain ⟨n, c, ψ0, hφψ0⟩ := Submodule.mem_span_set'.1 (hHT _ hUo _ hφ0)
  have hψ0 := fun i => (ψ0 i).2.2
  choose k Hi hHio hHi using hψ0
  let ψ : Fin n → U'.comap π → ℂ_[p] := fun i => (ψ0 i).1
  have hψh : ∀ i, isContinuousHomToCp p _ (ψ i) := fun i => (ψ0 i).2.1
  have hφψ : ∀ u : U'.comap π, φ ⟨π u, u.2⟩ = ∑ i, c i * ψ i u := by
    intro u
    have := congrFun hφψ0 u
    rw [Finset.sum_apply] at this
    exact this.symm
  have hsur : ∀ u' : U', ∃ u : U'.comap π, u' = ⟨π u, u.2⟩ := by
    intro u'
    obtain ⟨u, hu⟩ := hs u'
    exact ⟨⟨u, by rw [Subgroup.mem_comap, hu]; exact u'.2⟩, Subtype.ext hu.symm⟩
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i1⟩⟩
  · have : φ = 0 := by
      funext u'
      obtain ⟨u, rfl⟩ := hsur u'
      rw [hφψ, Finset.univ_eq_empty, Finset.sum_empty]
      rfl
    rw [this]
    exact Submodule.zero_mem _
  let H : Subgroup (padicAbsGaloisGroup p) := G1 ⊓ ⨅ i, Hi i
  have hHo : IsOpen (H : Set (padicAbsGaloisGroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hG.inter (isOpen_iInter_of_finite hHio)
  have hE : ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ H → ∀ (u : U'.comap π) (hu : ρ σ (u : F) ∈ U'.comap π) (i : Fin n),
      ψ i ⟨ρ σ (u : F), hu⟩ = chi p σ ^ (k i) * (σ : padicAbsGaloisGroup p) • ψ i u := fun σ hσ u _ i =>
    (hHi i σ (Subgroup.mem_iInf.1 hσ.2 i) u).2
  have hK : ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ H → ∀ u : U'.comap π, ρ σ (u : F) ∈ U'.comap π := fun σ hσ u =>
    (hHi i1 σ (Subgroup.mem_iInf.1 hσ.2 i1) u).1
  have hcore := relation_mem_span_invariant_relations hp H hHo (X := {u : U'.comap π // π u = 1}) k (fun i x => ψ i x.1)
    (by
      intro σ hσ x
      have hu := hK ⟨σ, hσ.1⟩ hσ x.1
      refine ⟨⟨⟨_, hu⟩, ?_⟩, fun i => hE ⟨σ, hσ.1⟩ hσ x.1 hu i⟩
      show π (ρ ⟨σ, hσ.1⟩ (x.1 : F)) = 1
      rw [he, x.2, map_one]) _ c le_rfl
    (by
      intro x
      rw [← hφψ x.1]
      have h2 : (⟨π x.1, x.1.2⟩ : U') = 1 := Subtype.ext x.2
      rw [h2]
      have h3 := hφ.2 1 1
      rw [mul_one] at h3
      exact left_eq_add.1 h3)
  obtain ⟨m, f, gg, hsum⟩ := Submodule.mem_span_set'.1 hcore
  have hΨ : ∀ j : Fin m, isContinuousHomToCp p (U'.comap π) (fun u => ∑ i, (gg j).1 i * ψ i u) := by
    intro j
    refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (hψh i).1, fun u v => ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hψh i).2, mul_add]
  have hdesc := fun j : Fin m => AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.exists_isHom_descend_of_vanishes_on_ker π hπ hs U' hU' _ (hΨ j)
    (fun u hu => (gg j).2.1 ⟨u, hu⟩)
  choose ψ' hψ'1 hψ'2 using hdesc
  have hk0 := fun j : Fin m => (gg j).2.2
  choose k0 hk01 hk02 using hk0
  have hφs : φ = ∑ j, f j • ψ' j := by
    funext u'
    obtain ⟨u, rfl⟩ := hsur u'
    rw [hφψ, Finset.sum_apply]
    have h3 : ∀ i, c i = ∑ j, f j * (gg j).1 i := by
      intro i
      rw [← hsum, Finset.sum_apply]
      rfl
    simp only [h3, Pi.smul_apply, smul_eq_mul, hψ'2, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hφs]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨hψ'1 j, k0 j, H, hHo, fun σ hσ u' => ?_⟩)
  obtain ⟨u, rfl⟩ := hsur u'
  have hρu := hK σ hσ u
  have h : ρ' σ (π u) ∈ U' := by rw [← he]; exact hρu
  refine ⟨h, ?_⟩
  have e1 : (⟨ρ' σ (π u), h⟩ : U') = ⟨π ((⟨ρ σ u, hρu⟩ : U'.comap π) : F), hρu⟩ :=
    Subtype.ext (he σ u).symm
  show ψ' j ⟨ρ' σ (π u), h⟩ = _
  rw [e1, hψ'2 j ⟨ρ σ u, hρu⟩, hψ'2 j u, absGalois_smul_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [absGalois_smul_mul₂, hk02 j σ hσ i, hE σ hσ u hρu i]
  by_cases hi : (gg j).1 i = 0
  · rw [hi, zero_mul, zero_mul, mul_zero]
  · rw [hk01 j i hi]
    ring

theorem hodgeTate_restrict_subgroup {G1 G2 : Subgroup (padicAbsGaloisGroup p)} (h : G2 ≤ G1) {F : Type} [Group F] [TopologicalSpace F]
    (U : Subgroup F) (hU : IsOpen (U : Set F)) (ρ : G1 → MulAut F) (ρ' : G2 → MulAut U)
    (he : ∀ (σ : G2) (u : U), ((ρ' σ u : U) : F) = ρ (Subgroup.inclusion h σ) u) (hHT : HasHodgeTateOpenHomology ρ) : HasHodgeTateOpenHomology ρ' := by
  intro V hV φ hφ
  have hVo : IsOpen ((V.map U.subtype : Subgroup F) : Set F) := by
    rw [Subgroup.coe_map]
    exact hU.isOpenMap_subtype_val _ hV
  have hm : ∀ v : V.map U.subtype, ∃ hu : (v : F) ∈ U, (⟨v, hu⟩ : U) ∈ V := by
    rintro ⟨_, w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  let b : V.map U.subtype → V := fun v => ⟨⟨v, (hm v).1⟩, (hm v).2⟩
  let a : V → V.map U.subtype := fun v => ⟨(v : U), ⟨v, v.2, rfl⟩⟩
  have hb : Continuous b := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have ha : Continuous a := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have h0 := hHT _ hVo (φ ∘ b) ⟨hφ.1.comp hb, fun u v => hφ.2 (b u) (b v)⟩
  have h1 := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] a) h0
  rw [Submodule.map_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨ψ, ⟨hψ, k, H, hH, hE⟩, rfl⟩
  refine ⟨⟨hψ.1.comp ha, fun u v => hψ.2 (a u) (a v)⟩, k, H, hH, fun σ hσ u => ?_⟩
  obtain ⟨hu, e⟩ := hE (Subgroup.inclusion h σ) hσ (a u)
  have hu' : ρ' σ (u : U) ∈ V := by
    obtain ⟨w, hw, hwe⟩ := hu
    have : w = ρ' σ (u : U) := Subtype.ext (hwe.trans (he σ u).symm)
    exact this ▸ hw
  refine ⟨hu', ?_⟩
  have e2 : a ⟨ρ' σ (u : U), hu'⟩ = ⟨_, hu⟩ := Subtype.ext (he σ u)
  show ψ (a ⟨ρ' σ (u : U), hu'⟩) = _
  rw [e2]
  exact e

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} (A : Arith X)

def gmE (c : Fin X.n) : Multiplicative ℤ_[p] →* X.F := Classical.choose (A.marked c)

theorem continuous_cuspPadicPower (c : Fin X.n) : Continuous (gmE A c) := (Classical.choose_spec (A.marked c)).1
theorem cuspPadicPower_one (c : Fin X.n) : gmE A c (Multiplicative.ofAdd 1) = X.x c :=
  (Classical.choose_spec (A.marked c)).2.1

theorem continuous_arithmetic_action_apply (σ : A.G1) : Continuous (A.ρ1 σ) :=
  A.cont.comp (continuous_const.prodMk continuous_id : Continuous fun z : X.F => ((σ, z) : A.G1 × X.F))

theorem exists_act_cuspPadicPower_eq_conj (σ : A.G1) (c : Fin X.n) : ∃ t : X.F, ∀ μ : ℤ_[p],
    A.ρ1 σ (gmE A c (Multiplicative.ofAdd μ)) =
      t * gmE A c (Multiplicative.ofAdd (μ * ((A.u σ : ℤ_[p]ˣ) : ℤ_[p]))) * t⁻¹ := by
  obtain ⟨t, ht⟩ := (Classical.choose_spec (A.marked c)).2.2 σ
  refine ⟨t, fun μ => ?_⟩
  let χ : ℤ_[p] := ((A.u σ : ℤ_[p]ˣ) : ℤ_[p])
  let m : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p] := AddMonoidHom.toMultiplicative (AddMonoidHom.mulRight χ)
  have hm : Continuous m := continuous_ofAdd.comp ((continuous_id.mul continuous_const).comp continuous_toAdd)
  have := padicHom_eq_of_apply_one_eq ((A.ρ1 σ).toMonoidHom.comp (gmE A c))
    ((MulAut.conj t).toMonoidHom.comp ((gmE A c).comp m)) ((continuous_arithmetic_action_apply A σ).comp (continuous_cuspPadicPower A c))
    (((continuous_const.mul continuous_id).mul continuous_const).comp ((continuous_cuspPadicPower A c).comp hm)) (by
      show A.ρ1 σ (gmE A c (Multiplicative.ofAdd 1)) = t * gmE A c (m (Multiplicative.ofAdd 1)) * t⁻¹
      rw [cuspPadicPower_one, ht]
      show _ = t * gmE A c (Multiplicative.ofAdd (1 * χ)) * t⁻¹
      rw [one_mul]
      rfl) μ
  exact this

theorem exists_open_nhds_one_of_eventually {P : A.G1 → Prop} (hP : ∀ᶠ σ in 𝓝 (1 : A.G1), P σ) :
    ∃ O : Set (padicAbsGaloisGroup p), IsOpen O ∧ (1 : padicAbsGaloisGroup p) ∈ O ∧ ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ O → P σ := by
  obtain ⟨O', hO'P, hO'o, hO'1⟩ := eventually_nhds_iff.1 hP
  refine ⟨Subtype.val '' O', A.G1_open.isOpenMap_subtype_val O' hO'o, ⟨1, hO'1, rfl⟩, ?_⟩
  rintro σ ⟨σ', hσ', he⟩
  have : σ' = σ := Subtype.ext he
  exact this ▸ hO'P σ' hσ'

theorem exists_open_nhds_one_action_preserves (U : Subgroup X.F) (hU : IsOpen (U : Set X.F)) :
    ∃ O : Set (padicAbsGaloisGroup p), IsOpen O ∧ (1 : padicAbsGaloisGroup p) ∈ O ∧ ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ O →
      ∀ u ∈ U, A.ρ1 σ u ∈ U := by
  apply exists_open_nhds_one_of_eventually A
  have hK : IsCompact (U : Set X.F) := (Subgroup.isClosed_of_isOpen _ hU).isCompact
  refine hK.eventually_forall_of_forall_eventually fun u hu => ?_
  have hc : ContinuousAt (fun q : A.G1 × X.F => A.ρ1 q.1 q.2) ((1 : A.G1), u) := A.cont.continuousAt
  have h1 : A.ρ1 (1 : A.G1) u ∈ (U : Set X.F) := by rw [A.ρ_one]; exact hu
  exact hc.preimage_mem_nhds (hU.mem_nhds h1)

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace GmDat
variable (D : GmDat p)

def cappedQuotientHom : D.U →* D.gm_Q := QuotientGroup.mk' D.gm_K

theorem continuous_cappedQuotientHom : Continuous D.cappedQuotientHom := QuotientGroup.continuous_mk
theorem cappedQuotientHom_surjective : Function.Surjective D.cappedQuotientHom := QuotientGroup.mk'_surjective _

theorem cappedQuotientHom_inertia_action (σ : D.cappedInertiaSubgroup) (z : D.U) : D.cappedQuotientHom (D.restrictedInertiaAction σ z) = D.gm_ρY σ (D.cappedQuotientHom z) :=
  (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_rho_mk D.restrictedInertiaAction _ D.y _ D.gm_S σ z).symm

theorem capped_quotient_action_hypotheses_and_weights : openSubgroupHomologyHodgeTate p D.cappedInertiaSubgroup D.gm_Q D.gm_ρY ∧ (∀ d ∈ GaloisEigenclassElements p D.restrictedInertiaAction, D.cappedQuotientHom d ∈ GaloisEigenclassElements p D.gm_ρY) ∧
    (OnlyWeightsZeroOne p D.restrictedInertiaAction → OnlyWeightsZeroOne p D.gm_ρY) := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.g1q_main D.cappedInertiaSubgroup D.U D.restrictedInertiaAction D.gm_Q D.gm_ρY D.cappedQuotientHom D.continuous_cappedQuotientHom D.cappedQuotientHom_surjective D.cappedQuotientHom_inertia_action D.marking_hypotheses_restrictedInertiaAction.1

theorem gm_hkill : ∀ b, b ∉ Set.range (Fin.castSucc : Fin D.m → Fin (D.m + 1)) → D.cappedQuotientHom (D.y b) = 1 := by
  intro b hb
  exact (QuotientGroup.eq_one_iff _).2 ((AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_N_mem D.y D.gm_S _).2 fun W _ _ hW => hW b hb)

theorem marking_hypotheses_capped_quotient : MarkedGaloisHypotheses p D.cappedInertiaSubgroup D.gm_Q D.gm_ρY (fun j => D.cappedQuotientHom (D.αU j)) (fun j => D.cappedQuotientHom (D.βU j))
    (fun a => D.cappedQuotientHom (D.y (Fin.castSucc a))) := by
  refine AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_transfer D.restrictedInertiaAction D.gm_ρY D.cappedQuotientHom D.continuous_cappedQuotientHom D.cappedQuotientHom_surjective D.cappedQuotientHom_inertia_action D.αU D.βU D.y Fin.castSucc
    (Fin.strictMono_castSucc) (by have := D.hm; omega) (by have := D.hm; omega) D.marking_hypotheses_restrictedInertiaAction D.capped_quotient_action_hypotheses_and_weights.1
    (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_rho_act D.restrictedInertiaAction _ D.y _ D.gm_S) D.gm_hkill ?_
  intro P _ _ _ t0 h00 h0x z hz
  have hz' : z ∈ D.gm_K := (QuotientGroup.eq_one_iff z).1 hz
  exact (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_N_mem D.y D.gm_S z).1 hz' t0.ker (h00 {1}) inferInstance fun b hb => h0x b hb

theorem gm_hWY : OnlyWeightsZeroOne p D.gm_ρY := D.capped_quotient_action_hypotheses_and_weights.2.2 (weights_zero_one_restrict_action D.cappedInertiaSubgroup_le D.ρU D.hWU)

theorem atCusp_capped_quotient : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p D.gm_ρY (D.cappedQuotientHom (D.y D.e1.castSucc)) := by
  obtain ⟨e, hec, he1, heσ⟩ := D.hAt0
  obtain ⟨a, ha⟩ := exists_padicHom_eq_of_mem_procyclic e hec _ he1 D.he1
  have hmem : ∀ b, (e.comp (padicMulLeftHom a)) b ∈ D.U := by
    intro b
    have h1 : (e.comp (padicMulLeftHom a)) (Multiplicative.ofAdd 1) = (D.y D.e1.castSucc : D.X.F) := by
      simp [padicMulLeftHom, ha]
    have := padicHom_apply_mem_procyclic (e.comp (padicMulLeftHom a)) (hec.comp (continuous_padicMulLeftHom a)) _ h1 (Multiplicative.toAdd b)
    exact procyclic_le_of_isClosed₂ (Subgroup.isClosed_of_isOpen _ D.hU) (D.y D.e1.castSucc).2 this
  let eU : Multiplicative ℤ_[p] →* D.U := (e.comp (padicMulLeftHom a)).codRestrict D.U hmem
  have heU : Continuous eU := (hec.comp (continuous_padicMulLeftHom a)).subtype_mk _
  refine ⟨D.cappedQuotientHom.comp eU, D.continuous_cappedQuotientHom.comp heU, ?_, fun τ => ?_⟩
  · show D.cappedQuotientHom (eU (Multiplicative.ofAdd 1)) = _
    congr 1
    apply Subtype.ext
    simp [eU, padicMulLeftHom, ha]
  · rw [← D.cappedQuotientHom_inertia_action]
    show D.cappedQuotientHom _ = D.cappedQuotientHom (eU _)
    congr 1
    apply Subtype.ext
    have hX : ∀ σ : D.X.H0, Continuous (D.X.ρ σ) := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_cont D.X.ρ D.X.hyp.1.2.2.2.2.1
    let τ' : D.X.H0 := ⟨τ, D.hH1 (D.cappedInertiaSubgroup_le τ.2)⟩
    have hh := padicHom_eq_of_apply_one_eq ((D.X.ρ τ').toMonoidHom.comp e) (e.comp (padicMulLeftHom (inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p))))
      ((hX τ').comp hec) (hec.comp (continuous_padicMulLeftHom _)) (by
        show D.X.ρ τ' (e (Multiplicative.ofAdd 1)) = e (padicMulLeftHom _ (Multiplicative.ofAdd 1))
        rw [he1, heσ τ']
        simp [padicMulLeftHom]
        rfl) a
    show ((D.ρU (Subgroup.inclusion D.cappedInertiaSubgroup_le τ) (D.y D.e1.castSucc) : D.U) : D.X.F) = e (padicMulLeftHom a _)
    rw [D.hρU]
    change D.X.ρ τ' _ = _
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hh
    rw [← ha, hh]
    show e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p) * a)) = e (Multiplicative.ofAdd (a * inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p)))
    rw [mul_comm]

end GmDat
end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM
end
