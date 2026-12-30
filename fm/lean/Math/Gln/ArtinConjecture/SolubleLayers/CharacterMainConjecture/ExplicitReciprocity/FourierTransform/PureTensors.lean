import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.FourierTransform.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.FourierTransform.RulesOnDiscs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Dense
noncomputable section
open Filter Topology
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.FT
open scoped Symb
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ψ Φ Φ' Γ Γ' : K → ℂ_[p]} {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ_[p] N]

theorem exists_lift [IsUltrametricDist N] [CompleteSpace N] (b : M p ι → M p κ → N) {C : ℝ}
    (hl : ∀ β, ∃ L : M p ι →L[ℂ_[p]] N, ∀ α, L α = b α β) (hr : ∀ α, ∃ L : M p κ →L[ℂ_[p]] N, ∀ β, L β = b α β)
    (h : ∀ α β, ‖α‖ ≤ 1 → ‖β‖ ≤ 1 → ‖b α β‖ ≤ C) : ∃ L : M p (ι ⊕ κ) →L[ℂ_[p]] N, ∀ α β, L (α.tmul β) = b α β := by
  obtain ⟨L, hL, -⟩ := M.exists_clm (fun a => b (.single (Symb.poleEquiv a).1) (.single (Symb.poleEquiv a).2))
    fun a => h _ _ (Symb.norm_single _) (Symb.norm_single _)
  choose l hl using hl
  choose r hr using hr
  refine ⟨L, fun α β => (Symb.clm_ext (L.comp (Symb.tmulRightFactor β)) (l β) (fun a => ?_) α).trans (hl _ _)⟩
  rw [hl, ← hr]
  exact Symb.clm_ext (L.comp (Symb.tmulLeftFactor (.single a))) _ (fun c => by simp [Symb.single_tmul, hL, hr]) β

namespace Side
variable (A : Side p K ι) (B : Side p K κ)

theorem S_ne (h : IsSchwartz Ψ) {a : K} (ha : Ψ a ≠ 0) : A.S Ψ ≠ 0 := A.S_eq h ▸ Disc.ReciprocityFractions.frac_ne (A.ok h) ha
theorem act_S (h : IsSchwartz Ψ) {a : K} (ha : a ≠ 0) : A.G.act a (A.S Ψ) = (∏ i, A.I i a)⁻¹ • A.S fun x => Ψ (a * x) := by
  have k := LF.isSchwartz_dilate h ha
  rw [A.S_eq h, A.S_eq k, Cover.act, Disc.ReciprocityFractions.pull_iso (A.ok h) (A.ok k) (A.G.smul_mor a) (A.G.smul_mor a⁻¹) (a * ·)
    (.diagonal fun i _ => (A.I i a)⁻¹) (inv_smul_smul₀ ha) (mul_left_surjective₀ ha) (fun _ => smul_smul _ _ _)
    (Symb.diag_mem fun _ => Disc.ReciprocityFractions.cmem _) (by ext; simp [Matrix.mulVec_diagonal, q_smul, ha]) rfl,
    Matrix.det_diagonal, Finset.prod_fn, Disc.mul_const, Finset.prod_inv_distrib]
theorem shear_mor (a : K) : (A.G.D.prod A.G.D).IsMor (A.G.D.prod A.G.D) (CompletedUnramifiedIntegers p K) fun x => (x.1 + a • x.2, x.2) :=
  (A.G.add_mor.comp (Disc.isMor_fst.prod ((A.G.smul_mor a).comp Disc.isMor_snd))).prod Disc.isMor_snd
theorem shear_adic (a : K) : (A.G.D.prod A.G.D).IsAdic (A.G.D.prod A.G.D) fun x => (x.1 + a • x.2, x.2) :=
  (A.shear_mor a).isAdic (A.shear_mor (-a)) (by simp)

theorem shear_frac {f f' g : ι → A.G.X → ℂ_[p]} (h : A.G.D.FractionHypotheses f (fun a : K => a • A.v) Φ 1 1)
    (h' : A.G.D.FractionHypotheses f' (fun a : K => a • A.v) Φ' 1 1) (k : A.G.D.FractionHypotheses g (fun a : K => a • A.v) Γ 1 1) {a : K}
    {c d : ι → A.G.X × A.G.X → ℂ_[p]} (hc : ∀ i, c i ∈ (A.G.D.prod A.G.D).hol) (hd : ∀ i, d i ∈ (A.G.D.prod A.G.D).hol)
    (ef : ∀ i x, f' i x.1 = c i x * f i (x.1 + a • x.2) + d i x * g i x.2) (e : ∀ x y, Γ y ≠ 0 → Φ (x + a * y) = Φ' x) :
    A.shear a ((A.G.D.frac f (fun a : K => a • A.v) Φ 1 1).tmul (A.G.D.frac g (fun a : K => a • A.v) Γ 1 1)) =
      (A.G.D.prod A.G.D).mul (∏ i, c i)
        ((A.G.D.frac f' (fun a : K => a • A.v) Φ' 1 1).tmul (A.G.D.frac g (fun a : K => a • A.v) Γ 1 1)) := by
  obtain ⟨o, q⟩ := Disc.ReciprocityFractions.prod_one h k
  obtain ⟨o', q'⟩ := Disc.ReciprocityFractions.prod_one h' k
  rw [q, q', shear, Disc.ReciprocityFractions.pull_iso o o' (A.shear_mor a) (A.shear_mor (-a)) (fun x => (x.1 + a * x.2, x.2))
    (.fromBlocks (.diagonal c) (.diagonal d) 0 1) (by simp) (fun x => ⟨(x.1 - a * x.2, x.2), by simp⟩) (by simp [add_smul, mul_smul]),
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_diagonal]
  · rintro (i | i) (j | j)
    exacts [Symb.diag_mem hc i j, Symb.diag_mem hd i j, zero_mem _, Symb.diag_mem (fun _ => one_mem _) i j]
  · ext (i | i) x <;> simp [Matrix.fromBlocks_mulVec, Matrix.mulVec_diagonal, ef]
  · exact funext fun x => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 (e x.1 x.2))

theorem shear_S (h : IsSchwartz Φ) (h' : IsSchwartz Φ') (k : IsSchwartz Γ) {a : K} (e : ∀ x y, Γ y ≠ 0 → Φ (x + a * y) = Φ' x) :
    A.shear a ((A.S Φ).tmul (A.S Γ)) = (A.S Φ').tmul (A.S Γ) := by
  rw [A.S_eq h, A.S_eq h', A.S_eq k, A.shear_frac (A.ok h) (A.ok h') (A.ok k) (fun _ => one_mem _) (fun i => Disc.ReciprocityFractions.cmem (-A.I i a))
    (by simp [q_add, q_smul]) e, Finset.prod_const_one]
  exact (Disc.mul_const 1 _).trans (one_smul _ _)

theorem S_frac (h : IsSchwartz Ψ) : A.S Ψ = (∏ i, A.ω (A.I i)) • A.G.frac A.I A.v Ψ ((Set.range A.I).indicator 1) := by
  rw [A.S_eq h]
  refine (CoverLemmas.frac_scale (d := ∏ i, A.ω (A.I i)) (Disc.ReciprocityFractions.fractionHypotheses_one A.base.zeros h.1 h.2) (A.ok h)
    (by simp [Finset.prod_eq_zero_iff, A.ω_ne])).trans (congrArg _ ?_)
  rw [Cover.frac, Finset.prod_eq_one, Finset.prod_eq_one]
  · simp
  · intro τ h; rw [Set.indicator_of_notMem (by simpa using h)]; simp
  · intro τ _; rw [Set.indicator_apply]; split_ifs <;> simp

theorem dense [Nonempty ι] : DenseRange (A.S.domRestrict (schwartzFunctions p K)) := A.base.dense.mono <| by
  rintro _ ⟨Ψ, h, -, rfl⟩
  refine ⟨(∏ i, A.ω (A.I i))⁻¹ • ⟨Ψ, h⟩, ?_⟩
  rw [map_smul, LinearMap.domRestrict_apply, A.S_frac h, inv_smul_smul₀ (Finset.prod_ne_zero_iff.2 fun _ _ => A.ω_ne _)]

theorem ext_ball [Nonempty ι] (L L' : M p ι →L[ℂ_[p]] N) (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, L (A.S (LF.ind p b r)) = L' (A.S (LF.ind p b r))) (α) :
    L α = L' α := congrFun (A.dense.equalizer L.2 L'.2 (funext fun Ψ => by
  obtain ⟨r, h, s, -, e⟩ := (h.and (LF.exists_sum Ψ.2)).exists
  show L (A.S Ψ.1) = L' (A.S Ψ.1)
  rw [e]; simp only [map_sum, map_smul, h])) α
theorem ext [Nonempty ι] (L L' : M p ι →L[ℂ_[p]] N) (h : ∀ Ψ, IsSchwartz Ψ → L (A.S Ψ) = L' (A.S Ψ)) (α) : L α = L' α :=
  A.ext_ball L L' (eventually_mem_nhdsWithin.mono fun _ r b => h _ (LF.isSchwartz_indicator_ball b r)) α
theorem ext₂ [Nonempty ι] [Nonempty κ] (L L' : M p (ι ⊕ κ) →L[ℂ_[p]] N) (h : ∀ Ψ, IsSchwartz Ψ → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b,
    L ((A.S Ψ).tmul (B.S (LF.ind p b r))) = L' ((A.S Ψ).tmul (B.S (LF.ind p b r)))) (γ) : L γ = L' γ := by
  have k (α : M p ι) (β : M p κ) : L (α.tmul β) = L' (α.tmul β) := A.ext (L.comp (Symb.tmulRightFactor β)) (L'.comp (Symb.tmulRightFactor β))
    (fun Ψ k => B.ext_ball (L.comp (Symb.tmulLeftFactor (A.S Ψ))) (L'.comp (Symb.tmulLeftFactor (A.S Ψ))) (h Ψ k) β) α
  exact Symb.clm_ext L L' (Symb.poleEquiv.symm.surjective.forall.2 fun (a, b) => by rw [← Symb.single_tmul, k]) γ
end Side

namespace Pair
variable {z : P.Roots p} {A : Side p K ι} {B : Side p K κ} (E : Pair z A B)

theorem near (x) : ‖E.w x - 1‖ < 1 :=
  have k := Disc.mem_radical_iff ⟨_, sub_mem E.mem (one_mem _)⟩
  (k x).1 ((k (A.v, (0 : K) • B.v)).2 (by show ‖E.w _ - 1‖ < 1; rw [E.val, psi_eq_one] <;> simp))
theorem w_zero (x) : E.w (x, 0) = 1 :=
  (mul_eq_left₀ (a := E.w (x, 0)) fun h => by simpa [h] using E.near (x, 0)).1 (by rw [← E.add_right, add_zero])
theorem w_base (a b : K) : E.w (a • A.v, b • B.v) = psi z (a * b) := by rw [E.smul, smul_smul, E.val]
theorem w_nsmul (n : ℕ) (x y) : E.w (x, n • y) = E.w (x, y) ^ n := by
  induction n with
  | zero => simp [w_zero]
  | succ n ih => rw [succ_nsmul, E.add_right, ih, pow_succ]
theorem W_S (h : IsSchwartz Φ) (h' : IsSchwartz Φ') (k : IsSchwartz Γ) (k' : IsSchwartz Γ') {a : K}
    (e : ∀ x y, psi z (x * (a * y)) * (Φ x * Γ y) = Φ' x * Γ' y) : E.W a ((A.S Φ).tmul (B.S Γ)) = (A.S Φ').tmul (B.S Γ') := by
  obtain ⟨o, q⟩ := Disc.ReciprocityFractions.prod_one (A.ok h) (B.ok k)
  rw [A.S_eq h, A.S_eq h', B.S_eq k, B.S_eq k', q, (Disc.ReciprocityFractions.prod_one (A.ok h') (B.ok k')).2]
  have v : (fun x : A.G.X × B.G.X => E.w (x.1, a • x.2)) ∘ Prod.map (fun a : K => a • A.v) (fun a : K => a • B.v) =
      psi z ∘ fun x => x.1 * (a * x.2) := by ext; simp [smul_smul, w_base]
  refine (Disc.ReciprocityFractions.mul_log o (Disc.mem_hol (E.mem_smul a)) (fun _ => E.near _) ?_ ?_).trans ?_
  · refine Disc.ReciprocityFractions.ofEq (u := ∑ τ, fun x => A.q τ x.1 * B.q τ (a • x.2)) (sum_mem fun τ _ => ?_) (by ext; simp [E.log])
    obtain ⟨i | i, rfl⟩ := E.bij.2 τ
    · exact Disc.ReciprocityFractions.ofEq (Disc.ReciprocityFractions.lmul (Disc.isMor_snd.comp_mem (CoverLemmas.smul_hol (A.I i a) (B.q_mem (A.I i)))) (Disc.ReciprocityFractions.gen (.inl i)))
        (by ext; simp [Side.q_smul]; ring)
    · exact Disc.ReciprocityFractions.ofEq (Disc.ReciprocityFractions.lmul (Disc.isMor_fst.comp_mem (CoverLemmas.smul_hol (B.I i a) (A.q_mem (B.I i)))) (Disc.ReciprocityFractions.gen (.inr i)))
        (by ext; simp [Side.q_smul]; ring)
  · rw [v]; exact (LF.isLocallyConstant_psi z).comp_continuous (by fun_prop)
  · rw [v]; congr 1; exact funext fun x => e x.1 x.2
end Pair
end ArtinSoluble.C.Rec.FT
