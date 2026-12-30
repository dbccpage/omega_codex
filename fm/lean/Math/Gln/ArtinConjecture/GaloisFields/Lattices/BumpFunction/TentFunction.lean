import Gln.ArtinConjecture.GaloisFields.Lattices.BumpFunction.FundamentalDomain
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix ArtinGalois.Z IsDedekindDomain Filter Topology Metric MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z4bump
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
open ArtinGaloisProofs.StabilizerFiniteness (mv mv_mul)

def psi {X : Setup K N} (x : X.H) (r : ℝ) (y : X.H) : ℝ := max 0 (r - dist y x)

theorem psi_cont {X : Setup K N} (x : X.H) (r : ℝ) : Continuous (psi (X := X) x r) :=
  continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))

theorem psi_nonneg {X : Setup K N} (x : X.H) (r : ℝ) (y : X.H) : 0 ≤ psi (X := X) x r y := le_max_left _ _

theorem psi_ne {X : Setup K N} {x : X.H} {r : ℝ} {y : X.H} (h : psi (X := X) x r y ≠ 0) : y ∈ ball x r := by
  rw [mem_ball]
  by_contra h'
  exact h (max_eq_left (by linarith [not_lt.1 h']))

theorem psi_pos {X : Setup K N} {x : X.H} {r : ℝ} {y : X.H} (h : y ∈ ball x r) : 0 < psi (X := X) x r y := by
  rw [mem_ball] at h
  exact lt_max_of_lt_right (by linarith)

variable {X : Setup K N} {c : ℝ} {bx : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → X.H} {br : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → ℝ}

def phi (X : Setup K N) (bx : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → X.H) (br : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → ℝ) (b₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (z : X.Z) : ℝ :=
  if z.2 = b₀ then psi (bx b₀) (br b₀) z.1 else 0

theorem phi_nonneg (b₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (z : X.Z) : 0 ≤ phi X bx br b₀ z := by
  unfold phi; split_ifs
  · exact psi_nonneg _ _ _
  · exact le_rfl

theorem phi_ne {b₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} {z : X.Z} (h : phi X bx br b₀ z ≠ 0) :
    z.2 = b₀ ∧ z.1 ∈ ball (bx b₀) (br b₀) := by
  unfold phi at h
  split_ifs at h with h2
  · exact ⟨h2, psi_ne h⟩
  · exact absurd rfl h

theorem phi_cont (b₀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (g : GL (Fin N) K) :
    Continuous fun y : X.H => phi X bx br b₀ (mv X g (y, q)) := by
  simp only [phi, ArtinGaloisProofs.StabilizerFiniteness.mv]
  by_cases h : iK K N g • q = b₀
  · simp only [h, if_true]; exact (psi_cont _ _).comp (ArtinGaloisProofs.StabilizerFiniteness.act_cont X g)
  · simp only [h, if_false]; exact continuous_const

def BumpOrbitSum (X : Setup K N) (bx : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → X.H) (br : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → ℝ) (b₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (z : X.Z) : ℝ :=
  ∑ᶠ g : GL (Fin N) K, phi X bx br b₀ (mv X g z)

theorem Fs_inv (b₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (h : GL (Fin N) K) (z : X.Z) :
    BumpOrbitSum X bx br b₀ (mv X h z) = BumpOrbitSum X bx br b₀ z := by
  unfold BumpOrbitSum
  simp_rw [← mv_mul]
  exact finsum_comp_equiv (Equiv.mulRight h) (f := fun g => phi X bx br b₀ (mv X g z))

theorem Fs_short (hB : IsComponentBallChoice X c bx br) (hS : X.Std) (b₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) {z : X.Z} (hz : X.Short c z) :
    BumpOrbitSum X bx br b₀ z = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun g => ?_
  by_contra hne
  obtain ⟨h2, h1⟩ := phi_ne hne
  have hs := short_mv X hS g hz
  have e : mv X g z = ((mv X g z).1, b₀) := Prod.ext rfl h2
  rw [e] at hs
  exact ((hB b₀).2.1 _ h1).2.1 hs

theorem Fs_D (hB : IsComponentBallChoice X c bx br) {D₁ : Set X.Z} (hD₁ : X.IsStrictFundamentalDomain D₁) {b₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U}
    (hb₀ : rep X b₀ = b₀) {z : X.Z} (hz : z ∈ FundamentalDomainWithBalls X bx br D₁) : BumpOrbitSum X bx br b₀ z = phi X bx br b₀ z := by
  have hD := D_FD hB hD₁
  have hzc : z.1 ∈ X.cone := hD.2.1 z hz
  have h1 : ∀ g, phi X bx br b₀ (mv X g z) ≠ 0 → g = 1 := by
    intro g hg
    obtain ⟨h2, h3⟩ := phi_ne hg
    have hm : mv X g z ∈ FundamentalDomainWithBalls X bx br D₁ := Or.inl ⟨by rw [h2, hb₀], by rw [h2]; exact ball_subset_closedBall h3⟩
    have hz' : (X.act 1 z.1, iK K N 1 • z.2) ∈ FundamentalDomainWithBalls X bx br D₁ := by
      show mv X 1 z ∈ _; rw [mv_one]; exact hz
    exact (hD.2.2 z hzc).unique hm hz'
  rw [BumpOrbitSum, finsum_eq_single _ 1 (fun g hg => by_contra fun h => hg (h1 g h)), mv_one]

theorem Fs_cont (hB : IsComponentBallChoice X c bx br) (b₀ q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ContinuousOn (fun y : X.H => BumpOrbitSum X bx br b₀ (y, q)) X.cone := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  by_cases h0 : ∃ g₀ : GL (Fin N) K, iK K N g₀ • q = b₀
  · obtain ⟨g₀, hg₀⟩ := h0
    obtain ⟨C, hC, hxC, hCc⟩ := exists_compact_subset (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) hx
    have hCb : IsCompact (closedBall (bx b₀) (br b₀)) := isCompact_closedBall _ _
    have hC' : IsCompact (C ∪ X.act g₀⁻¹ '' closedBall (bx b₀) (br b₀)) :=
      hC.union (hCb.image (ArtinGaloisProofs.StabilizerFiniteness.act_cont X _))
    have hC'c : C ∪ X.act g₀⁻¹ '' closedBall (bx b₀) (br b₀) ⊆ X.cone := Set.union_subset hCc (by
      rintro _ ⟨y, hy, rfl⟩; exact ArtinGaloisProofs.StabilizerFiniteness.act_cone X _ ((hB b₀).2.2.1 hy))
    have hfin := ArtinGaloisProofs.StabilizerFiniteness.stab_finite X hC' hC'c q.out
    set G := (hfin.image (g₀ * ·)).toFinset
    have hsupp : ∀ y ∈ C, ∀ g, phi X bx br b₀ (mv X g (y, q)) ≠ 0 → g ∈ G := by
      intro y hy g hg
      obtain ⟨h2, h1⟩ := phi_ne hg
      rw [Set.Finite.mem_toFinset]
      refine ⟨g₀⁻¹ * g, ⟨?_, y, Or.inl hy, Or.inr ⟨X.act g y, ball_subset_closedBall h1, ?_⟩⟩, mul_inv_cancel_left _ _⟩
      · have : iK K N (g₀⁻¹ * g) • q = q := by
          have h2' : iK K N g • q = b₀ := h2
          rw [map_mul, mul_smul, h2', map_inv, inv_smul_eq_iff, hg₀]
        exact (ArtinGaloisProofs.StabilizerFiniteness.stab_mem X).1 this
      · exact (ArtinGaloisProofs.StabilizerFiniteness.act_mul X _ _ _).symm
    have heq : ∀ᶠ y in 𝓝 x, BumpOrbitSum X bx br b₀ (y, q) = ∑ g ∈ G, phi X bx br b₀ (mv X g (y, q)) :=
      Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hxC) fun y hy =>
        finsum_eq_sum_of_support_subset _ fun g hg => Finset.mem_coe.2 (hsupp y hy g hg)
    refine ContinuousAt.congr ?_ (heq.mono fun y hy => hy.symm)
    exact (continuous_finsetSum _ fun g _ => phi_cont b₀ q g).continuousAt
  · have : ∀ y, BumpOrbitSum X bx br b₀ (y, q) = 0 := fun y => finsum_eq_zero_of_forall_eq_zero fun g => by
      by_contra hne
      exact h0 ⟨g, (phi_ne hne).1⟩
    simp only [this]
    exact continuousAt_const

end ArtinGaloisProofs.z4bump
