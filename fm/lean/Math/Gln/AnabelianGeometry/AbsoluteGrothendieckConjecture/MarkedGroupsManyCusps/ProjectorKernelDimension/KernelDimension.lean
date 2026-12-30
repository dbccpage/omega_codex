import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.FreeBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.KernelDimensionTorsion

namespace AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem le_finrank_ker_of_linearIndependent_vecMul {K : Type} [Field K] {R n : ℕ} (N : Matrix (Fin R) (Fin R) K)
    (w : Fin n → Fin R → K) (hw : LinearIndependent K w)
    (hN : ∀ j, Matrix.vecMul (w j) N = 0) :
    n ≤ Module.finrank K (LinearMap.ker (Matrix.toLin' N)) := by
  have hmem : ∀ j, w j ∈ LinearMap.ker (Matrix.toLin' Nᵀ) := fun j => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_transpose, hN j]
  let w' : Fin n → LinearMap.ker (Matrix.toLin' Nᵀ) := fun j => ⟨w j, hmem j⟩
  have hli : LinearIndependent K w' :=
    LinearIndependent.of_comp (LinearMap.ker (Matrix.toLin' Nᵀ)).subtype hw
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' N)
  have h3 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' Nᵀ)
  have h4 : Module.finrank K (LinearMap.range (Matrix.toLin' N)) = N.rank := rfl
  have h5 : Module.finrank K (LinearMap.range (Matrix.toLin' Nᵀ)) = Nᵀ.rank := rfl
  rw [Matrix.rank_transpose] at h5
  rw [Module.finrank_fin_fun] at h2 h3
  omega

theorem mul_mul_inv_mul_inv_eq_one_of_commGroup {G : Type} [CommGroup G] (a b : G) : a * b * a⁻¹ * b⁻¹ = 1 := by
  rw [mul_inv_eq_one, mul_right_comm, mul_inv_cancel, one_mul]

theorem char_last_cusp_eq_one {V : Type} [Group V] {g m : ℕ} (α β : Fin g → V) (x : Fin (m + 1) → V)
    (hrel : rel α β x = 1) (ψ : (⊤ : Subgroup V) →* ℂ_[p]ˣ)
    (h : ∀ c : Fin m, ψ ⟨x c.castSucc, Subgroup.mem_top _⟩ = 1) :
    ψ ⟨x (Fin.last m), Subgroup.mem_top _⟩ = 1 := by
  let ι : V →* (⊤ : Subgroup V) :=
    MonoidHom.codRestrict (MonoidHom.id V) ⊤ fun _ => Subgroup.mem_top _
  have hι : ∀ v : V, ι v = ⟨v, Subgroup.mem_top _⟩ := fun _ => rfl
  have hr := congrArg (ψ.comp ι) hrel
  rw [map_surface_relator, map_one] at hr
  have hl := last_cusp_eq_inv_of_relator_eq_one _ _ _ hr
  simp only [MonoidHom.coe_comp, Function.comp_apply, hι] at hl
  rw [hl]
  simp [h]

theorem genus_add_le_finrank_ker_at_torsion_point {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    (ρ : H0 →* MulAut V) {g m : ℕ} (α β : Fin g → V) (x : Fin (m + 1) → V)
    (hF : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2 + m) (bs α β x)) (hrel : rel α β x = 1)
    (hTw : TwistN p H0 V ρ x (g + m)) (hp2 : p ≠ 2)
    (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) (padicIntMvPowerSeries p (g * 2 + m)))
    (hMod : isSemilinearModuleData p H a U) (hHH0 : H ≤ H0)
    (hFU : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ ψ : (⊤ : Subgroup V) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ →
      (∀ c, ψ ⟨x c, Subgroup.mem_top _⟩ = 1) → ∀ φ ∈ crossedHomSubmodule p ⊤ ψ, ∀ j,
        φ ⟨ρ σ (bs α β x j : V), Subgroup.mem_top _⟩ =
          ∑ i, φ (bs α β x i) * evalPadicIntSeries p (fun k => (ψ (bs α β x k) : ℂ_[p]) - 1) (U σ i j))
    (k : ℕ) (Th : Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → ℂ_[p])
    (hIsMat : isNullColMatrix Th) (hDer : isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th)
    (z : Fin (g * 2 + m) → ℂ_[p]) (hz : isLevelTorsionPoint p k z) (hcut : zeroCuspCoords p z = z) (hz0 : z ≠ 0) :
    g + m ≤ Module.finrank ℂ_[p]
      (LinearMap.ker (Matrix.toLin' (seriesMatrixEval p z (oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th)))) := by
  classical
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hHo : IsOpen (H : Set (padicInertiaSubgroup p)) := hMod.1
  set b := bs α β x with hbdef
  have hzc : ∀ c : Fin m, z (cu g c) = 0 := by
    intro c
    rw [← hcut]
    simp [zeroCuspCoords]
  obtain ⟨ψ, hψb⟩ := char_exists p hF k (fun j => 1 + z j) hz
  have hcusp : ∀ c, ψ.1 ⟨x c, Subgroup.mem_top _⟩ = 1 := by
    have h1 : ∀ c : Fin m, ψ.1 ⟨x c.castSucc, Subgroup.mem_top _⟩ = 1 := by
      intro c
      have h := hψb (cu g c)
      simp only [hbdef, bs, Fin.append_right, hzc c, add_zero] at h
      exact Units.val_eq_one.1 h
    intro c
    refine Fin.lastCases ?_ (fun c => h1 c) c
    exact char_last_cusp_eq_one p α β x hrel ψ.1 h1
  have hzψ : z = fun j => (ψ.1 (b j) : ℂ_[p]) - 1 := by
    funext j
    rw [hψb j]
    ring
  clear_value b
  subst hzψ
  set e := fun j => (ψ.1 (b j) : ℂ_[p]) - 1 with he
  have hψ1 : ψ.1 ≠ 1 := by
    intro h1
    apply hz0
    funext j
    simp [he, h1]
  have hIsChar : IsPPowerOrderChar p ⊤ ψ.1 := ⟨ψ.2.1, k, ψ.2.2⟩
  obtain ⟨H1, hH1o, -, hK1, φ, hφZ, hφB, hφtw⟩ := hTw ψ.1 hIsChar hψ1 hcusp
  obtain ⟨ha1, hac⟩ := mod_cong p hMod k
  set Hz := torsionPointFixingSubgroup p H a k ha1 hMod.2.1 ⊓ H1 with hHzdef
  have hHzH : Hz ≤ H := fun σ hσ => torsionPointFixingSubgroup_le p H a k ha1 hMod.2.1 hσ.1
  have hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p)) := by
    rw [hHzdef, Subgroup.coe_inf]
    exact (torsionPointFixingSubgroup_open p hHo k ha1 hMod.2.1 hac).inter hH1o
  have hHzF : ∀ σ ∈ Hz, isTrivialModPow p a k σ := fun σ hσ =>
    torsionPointFixingSubgroup_fixes p H a k ha1 hMod.2.1 σ hσ.1
  have hKz : actionPreservesSubgroup p ρ Hz (⊤ : Subgroup V) := fun σ _ u => by simp
  have hDz := (senMatrix_at_torsion_point p hp3 H Hz a U k e Th hMod hz hHzo hHzH hHzF hIsMat hDer).1
  have hrows := vecMul_fibreMatrix_rows ρ (⊤ : Subgroup V) b ψ.1 ψ.2.1 k ψ.2.2 Hz (hHzH.trans hHH0) hKz U
    (fun σ hσ φ' hφ' j => hFU σ (hHzH hσ) ψ.1 hIsChar hcusp φ' hφ' j)
    (fun σ hσ => (hHzF σ hσ).1)
    (fun σ hσ v h => hK1.2 σ hσ.2 v h)
  set c := sharpRootEpsilonSubOne p hp2 k
  set M := Matrix.of (senMatrixAt p c e Th)
  have hj : ∀ j, Matrix.vecMul e M = 0 ∧
      ∃ β : ℂ_[p], Matrix.vecMul (fun i => φ j (b i)) M = (fun i => φ j (b i)) + β • e := by
    intro j
    obtain ⟨cc, hcc⟩ := hrows.2 (φ j) 1 H1 (hφZ j) (fun σ hσ => hφtw σ hσ j)
    have hH2 : IsOpen ((Hz ⊓ H1 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
      rw [Subgroup.coe_inf]
      exact hHzo.inter hH1o
    obtain ⟨h0, β, hβ⟩ := vecMul_derivative_of_weight_row p hp3 hHzo hDz e (fun i => φ j (b i)) 1 hH2 cc hrows.1 hcc
    refine ⟨h0, β, ?_⟩
    rw [hβ]
    simp
  choose he0 β hβ using hj
  set w : Fin (g + m) → Fin (g * 2 + m) → ℂ_[p] := fun j => (fun i => φ j (b i)) + β j • e with hw
  have hwN : ∀ j, Matrix.vecMul (w j) (1 - M) = 0 := by
    intro j
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, hw]
    simp only
    rw [Matrix.add_vecMul, Matrix.smul_vecMul, hβ j, he0 j, smul_zero, add_zero, sub_self]
  have hli : LinearIndependent ℂ_[p] w := by
    refine Fintype.linearIndependent_iff.2 fun cf hcf => ?_
    set Φ := ∑ j, cf j • φ j with hΦ
    set s := ∑ j, cf j * β j with hs
    have hpsi := AbsoluteGrothendieck.FreeProPHodgeTateWeights.locallyConstant_char_sub_one_mem_crossedHomSubmodule (⊤ : Subgroup V) ψ.1 ψ.2.1
    have hΦZ : Φ ∈ crossedHomSubmodule p ⊤ ψ.1 :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hφZ j)
    have hβZ : ((-s) • fun v => (ψ.1 v : ℂ_[p]) - 1) ∈ crossedHomSubmodule p ⊤ ψ.1 :=
      Submodule.smul_mem _ _ hpsi
    have hvals : ∀ i, Φ (b i) = ((-s) • fun v => (ψ.1 v : ℂ_[p]) - 1) (b i) := by
      intro i
      have h := congrFun hcf i
      simp only [hw, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Pi.zero_apply] at h
      simp only [hΦ, hs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h' : ∑ x, cf x * (φ x (b i) + β x * e i) =
          ∑ x, cf x * φ x (b i) + (∑ j, cf j * β j) * e i := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h'] at h
      show _ = (-_) * e i
      linear_combination h
    have hopen : IsOpen ((⊤ : Subgroup V) : Set V) := by simp
    have huniq := ((free_basis_exists_homs p V (⊤ : Subgroup V) (g * 2 + m) b hopen hF).2.2 ψ.1 hIsChar
      (fun i => Φ (b i))).unique ⟨hΦZ, fun i => rfl⟩ ⟨hβZ, fun i => (hvals i).symm⟩
    have hΦB : Φ ∈ coboundarySubmodule p ⊤ ψ.1 := by
      rw [huniq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    intro i
    exact congrFun (hφB cf hΦB) i
  rw [seriesMatrixEval_oneSubSenMatrix p hp3 hp2 k Th hIsMat e hz]
  exact le_finrank_ker_of_linearIndependent_vecMul (1 - M) w hli hwN

end

end AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector
