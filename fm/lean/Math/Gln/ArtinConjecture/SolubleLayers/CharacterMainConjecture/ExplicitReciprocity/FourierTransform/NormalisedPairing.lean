import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.FourierTransform.CriticalWeights
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.FourierTransform.Isometry
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.PointEstimates
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.FT.FourierWeights
open scoped Symb
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ ν X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] {z : P.Roots p} {Ψ : K → ℂ_[p]}
  [Nonempty ι] [Nonempty κ]

theorem pair_of {G : Cover p K ι} {G' : Cover p K κ} {H : Cover p K ν} (m : Rec.Mul G G' H) {w c} (hH : H.IsMult w c)
    (z : P.Roots p) {I I' v v'} (h : Function.Bijective (Sum.elim I I')) (hv : G.IsBase I v) (hv' : G'.IsBase I' v')
    {a : K} (a0 : a ≠ 0) (hu : ∀ b : K, w (b • a • m.map v v') = psi z b) :
    ∃ n b a' b', ∃ (E : Pair z ⟨G, I, v, hv, G.per z v, n, b⟩ ⟨G', I', v', hv', G'.per z v', a', b'⟩), E.w = fun x => w (a • m.map x.1 x.2) := by
  have per τ : τ a * (G.per z v τ * G'.per z v' τ) = (c τ)⁻¹ := by
    rw [← hH.per hu τ, H.per_smul z a0, m.per_map z (((@not_and_or (τ ∈ Set.range I) (τ ∈ Set.range I')).1 fun ⟨⟨i, e⟩, j, k⟩ => ?_).imp (hv.ne τ) (hv'.ne τ))]
    exact h.1.ne (Sum.inl_ne_inr (a := i) (b := j)) (e.trans k.symm)
  have ne τ := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((per τ).trans_ne (inv_ne_zero (hH.c_ne τ))))
  refine ⟨fun τ => (ne τ).1, fun τ h => G.per_of_ne (hv.ne τ h), fun τ => (ne τ).2, fun τ h => G'.per_of_ne (hv'.ne τ h),
    ⟨h, fun x => w (a • m.map x.1 x.2), ((H.smul_mor a).comp m.mor).comp_mem hH.mem, by simp [w.map_add_eq_mul], by simp [w.map_add_eq_mul], by simp,
    fun x y => (hH.log _).trans (Finset.sum_congr rfl fun τ _ => ?_), fun b => by simpa [smul_comm b a] using hu b⟩, rfl⟩
  rw [← inv_inv (c τ), ← per]
  have := (map_ne_zero τ).2 a0
  simp only [H.q_smul, m.q_map, Side.q, Pi.smul_apply, smul_eq_mul]; field_simp

theorem exists_pair {G : Cover p K ι} {G' : Cover p K κ} {H : Cover p K ν} (m : Rec.Mul G G' H) {w c} (hH : H.IsMult w c)
    (z : P.Roots p) {I I' v v'} (h : Function.Bijective (Sum.elim I I')) (hv : G.IsBase I v) (hv' : G'.IsBase I' v') :
    ∃ a b a' b', Nonempty (Pair z ⟨G, I, v, hv, G.per z v, a, b⟩ ⟨G', I', v', hv', G'.per z v', a', b'⟩) := by
  have q0 {ι : Type} [Fintype ι] {G : Cover p K ι} {I v} (h : G.IsBase I v) i : G.q (I i) v = 0 := by simpa using h.zeros.zero i 1
  have pos {ι : Type} [Fintype ι] {G : Cover p K ι} {I v} (h : G.IsBase I v) : 0 < G.size v := Tower₄.sz_pos (by
    rw [Tower₄.rad_eq, norm_pos_iff, ← Tower₄.co_zero G]; exact Tower₄.co_inj.ne (by simpa using h.zeros.inj.ne one_ne_zero)) (G.D.rad_lt v)
  have m0 : m.map v v' ≠ 0 := fun e => by
    obtain ⟨B, -, hB⟩ := m.size_map
    exact (hB v v').1.not_gt (by simpa [e, MultiplicativeGroup.size_eq hH, H.rad_zero] using mul_pos (pos hv) (pos hv'))
  obtain ⟨b, -⟩ := hH.coord
  have J : ν ≃ Emb p K := Fintype.equivOfCardEq (by rw [card_emb, Module.finrank_eq_card_basis b])
  obtain ⟨u, u0, uq, hu⟩ := hH.exists_psi z
  obtain ⟨a, a0, rfl⟩ := (hH.isBase J.injective m0 fun τ => by
    obtain ⟨i | i, rfl⟩ := h.2 τ <;> simp [m.q_map, q0 hv, q0 hv']).exists_smul (hH.isBase J.injective u0 uq)
  obtain ⟨_, _, _, _, E, -⟩ := pair_of m hH z h hv hv' a0 hu
  exact ⟨_, _, _, _, ⟨E⟩⟩

variable {A : Side p K ι} {B : Side p K κ} (E : Pair z A B)
include E

theorem exists_normal : ∃ (F : M p ι →L[ℂ_[p]] M p κ) (C : ℂ_[p]), ‖C‖ * rootDisc p K = 1 ∧ (∀ α, ‖F α‖ = ‖α‖) ∧ M.IsOver (CompletedUnramifiedIntegers p K) F ∧
    ∀ Ψ, IsSchwartz Ψ → F (A.S Ψ) = C • B.S (fourier z Ψ) := by
  obtain ⟨F, hF, n⟩ := E.exists_transform
  have a : Pole p ι := Symb.onePole
  have n1 : ‖F (.single a)‖ = rootDisc p K := by
    rw [n, (Symb.norm_single a).antisymm (by simpa [M.single_apply] using Symb.apply_le (.single a) a), mul_one]
  obtain ⟨b, hb⟩ : ∃ b, ‖F (.single a) b‖ = rootDisc p K := by
    obtain ⟨x, hx, h⟩ := (M.tendsto (F (.single a))).isCompact_insert_range_of_cofinite.exists_isMaxOn (Set.insert_nonempty ..) continuous_norm.continuousOn
    have : ‖F (.single a)‖ ≤ ‖x‖ := M.norm_le_iff.2 fun b => h (.inr ⟨b, rfl⟩)
    obtain rfl | ⟨b, rfl⟩ := hx
    · rw [n1, norm_zero] at this; exact (this.not_gt rootDisc_pos).elim
    · exact ⟨b, ((Symb.apply_le _ _).antisymm this).trans n1⟩
  obtain ⟨C, hC⟩ : ∃ C, C * F (.single a) b = 1 := ⟨_, inv_mul_cancel₀ (norm_pos_iff.1 (hb ▸ rootDisc_pos))⟩
  have h1 : ‖C‖ * rootDisc p K = 1 := by rw [← hb, ← norm_mul, hC, norm_one]
  have h2 α : ‖(C • F) α‖ = ‖α‖ := by rw [ContinuousLinearMap.smul_apply, norm_smul, n, ← mul_assoc, h1, one_mul]
  have h3 Ψ (h : IsSchwartz Ψ) : (C • F) (A.S Ψ) = C • B.S (fourier z Ψ) := congrArg (C • ·) (hF Ψ h)
  exact ⟨_, C, h1, h2, (inter E h3).isOver h2 (a := a) (b := b) hC, h3⟩

theorem act_eq (U : Unif p K) {F : M p ι →L[ℂ_[p]] M p κ} {C : ℂ_[p]} (hF : ∀ Ψ, IsSchwartz Ψ → F (A.S Ψ) = C • B.S (fourier z Ψ))
    {a : K} {j : ℤ} (ha : ‖a‖ = ‖U.π‖ ^ j) : ∀ α, B.G.act a (F (A.G.act a α)) = (((p : ℂ_[p]) ^ U.f) ^ j / algChar 1 a) • F α := by
  refine A.ext (B.G.act a ∘L F ∘L A.G.act a) ((((p : ℂ_[p]) ^ U.f) ^ j / algChar 1 a) • F) fun Ψ h => ?_
  have a0 : a ≠ 0 := norm_pos_iff.1 (ha ▸ LF.rad_pos U j)
  have d := LF.isSchwartz_dilate h a0
  have : (fun y => fourier z (fun x => Ψ (a * x)) (a * y)) = ((p : ℂ_[p]) ^ U.f) ^ j • fourier z Ψ := funext fun y =>
    (congrArg (haar p K) (funext fun x => by ring_nf)).trans
      (IsSchwartz.haar_affine (Ψ := fun x => Ψ x * psi z (-(x * y))) (by simpa [mul_comm] using isSchwartz_psi_mul z h (-y)) U ha 0)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, A.act_S h a0, map_smul, hF _ h, hF _ d, B.act_S d.fourier a0, this,
    smul_smul, algChar, prod_split E, Pi.one_apply, zpow_one]
  exact congrArg (· • _) (by ring)
end ArtinSoluble.C.Rec.FT.FourierWeights
