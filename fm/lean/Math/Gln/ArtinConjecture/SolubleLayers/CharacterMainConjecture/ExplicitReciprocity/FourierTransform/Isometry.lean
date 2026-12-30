import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.FourierTransform.PureTensors
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.FourierTransform.Lattice
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.FourierTransform.BoxVolume
noncomputable section
open Filter Topology
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.FT
open scoped Symb
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {z : P.Roots p} {A : Side p K ι} {B : Side p K κ} {Ψ : K → ℂ_[p]} {r : ℝ}
open LF (ind)

theorem slice_le {σ : Type} (s : Finset σ) (L : M p (ι ⊕ κ) →L[ℂ_[p]] M p (ι ⊕ κ)) (hL : ∀ α, ‖L α‖ ≤ ‖α‖) {β : M p ι} {δ : σ → M p κ}
    {γ : σ → M p ι} (h : ∀ x, L (β.tmul (δ x)) = (γ x).tmul (δ x)) (c : σ → ℂ_[p]) (a) :
    ‖∑ x ∈ s, (c x * γ x a) • δ x‖ ≤ ‖β‖ * ‖∑ x ∈ s, c x • δ x‖ := M.norm_le_iff.2 fun b => by
  refine le_of_eq_of_le (congrArg _ ?_) ((Symb.apply_le _ (Symb.poleEquiv.symm (a, b))).trans ((hL _).trans (Symb.norm_tmul _ _)))
  rw [← Symb.tmulLeftFactor_apply]
  simp only [map_sum, map_smul]
  simp [h, Symb.sum_apply, Symb.tmul_apply, mul_assoc]

theorem ind_centre {b c : K} (h : ‖b - c‖ ≤ r) : ind p b r = ind p c r := by
  have := LF.ultra p K
  exact congrArg (Set.indicator · 1) (Set.ext fun x => ⟨fun k => (LF.norm_sub_le_max _ b _).trans (max_le k h),
    fun k => (LF.norm_sub_le_max _ c _).trans (max_le k (by rwa [norm_sub_rev]))⟩)

variable (A) in
theorem Side.sum_le (hr : 0 < r) {s : Finset K} (hs : (s : Set K).Pairwise (r < ‖· - ·‖)) (c : K → ℂ_[p]) :
    ‖∑ x ∈ s, c x‖ * ‖A.S (ind p 0 r)‖ ≤ ‖∑ x ∈ s, c x • A.S (ind p x r)‖ := by
  classical
  obtain ⟨a, ha⟩ := Disc.ReciprocityFractions.attained (A.S (ind p 0 r))
  have sc (b : K) := LF.isSchwartz_indicator_ball (p := p) b hr
  rw [← ha, ← norm_mul, Finset.sum_mul, ← s.sum_coe_sort, ← s.sum_coe_sort]
  refine le_of_eq_of_le (by simp [Matrix.trace]) (trace_le (.of fun x y : s => c x * A.S (ind p (y - x : K) r) a) (norm_nonneg _) fun l u u0 e => ?_)
  have sh (x y : K) := A.shear_S (sc y) (sc (y - x)) (sc x) (a := 1) fun w t ht => by
    rw [ind_centre (b := y - x) (c := y - t) (by rw [sub_sub_sub_cancel_left]; exact (Set.mem_of_indicator_ne_zero ht).out),
      LF.ind_apply, LF.ind_apply, one_mul, sub_sub_eq_add_sub]
  have := slice_le .univ (A.shear 1) (A.shear_adic 1).norm_pull_le (β := ∑ y, u y • A.S (ind p y.1 r)) (δ := fun x : s => A.S (ind p x.1 r))
    (γ := fun x => ∑ y, u y • A.S (ind p (y - x : K) r)) (fun x => by
      rw [← Symb.tmulRightFactor_apply, ← Symb.tmulRightFactor_apply]; simp only [map_sum, map_smul]; simp only [Symb.tmulRightFactor_apply, sh]) (c ·) a
  have k (x : s) : c x * (∑ y, u y • A.S (ind p (y - x : K) r)) a = l * u x := by
    rw [Symb.sum_apply, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun y _ => by simp; ring).trans (congrFun e x)
  simp only [k, mul_smul, ← Finset.smul_sum, norm_smul] at this
  rw [mul_comm] at this
  refine le_of_mul_le_mul_left this (norm_pos_iff.2 ?_)
  obtain ⟨x, hx⟩ := Function.ne_iff.1 u0
  simp only [← map_smul, ← map_sum]
  refine A.S_ne ((schwartzFunctions p K).sum_mem fun y _ => LF.isSchwartz_smul _ (sc _)) (a := x) ?_
  rw [Finset.sum_apply, Fintype.sum_eq_single x fun y h => by simp [LF.ind_apply, (hs x.2 y.2 (Subtype.val_injective.ne h.symm)).not_ge]]
  simpa [LF.ind_apply, hr.le] using hx

variable (A) in
theorem Side.norm_dilate (h : IsSchwartz Ψ) {a : K} (ha : a ≠ 0) : ‖A.S fun x => Ψ (a * x)‖ = ‖a‖ ^ Fintype.card ι * ‖A.S Ψ‖ := by
  rw [← A.G.norm_act ha (A.S Ψ), A.act_S h ha, norm_smul]; simp [norm_emb, ha]

variable (A) in
theorem Side.ball_pos (hr : 0 < r) : 0 < ‖A.S (ind p 0 r)‖ := norm_pos_iff.2 (A.S_ne (LF.isSchwartz_indicator_ball 0 hr) (a := 0) (by simp [LF.ind_apply, hr.le]))

namespace Pair
theorem ball_le (E : Pair z A B) (h : IsSchwartz Ψ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖B.S (fourier z Ψ)‖ ≤ ‖B.S (fourier z (ind p 0 r))‖ / ‖A.S (ind p 0 r)‖ * ‖A.S Ψ‖ := by
  filter_upwards [eventually_mem_nhdsWithin, LF.exists_sum h] with r (hr : 0 < r) ⟨s, hs, e⟩
  have sc (b : K) := LF.isSchwartz_indicator_ball (p := p) b hr
  have W (b : K) := E.symm.W_S ((sc 0).fourier (z := z)) ((sc b).fourier (z := z)) (sc b) (sc b) (a := -1) fun y x => by
    rw [← mul_assoc _ _ (ind p b r x)]
    refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun hx => ?_)
    rw [← ind_centre (Set.mem_of_indicator_ne_zero hx).out, fourier_shift z (sc x) x y]
    congr 2
    · ring
    · ext; simp [LF.ind_apply]
  obtain ⟨F, hF⟩ : ∃ F : (K → ℂ_[p]) →ₗ[ℂ_[p]] K → ℂ_[p], fourier z = F := ⟨⟨⟨_, LF.fourier_add z⟩, LF.fourier_smul z⟩, rfl⟩
  refine M.norm_le_iff.2 fun a => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (A.ball_pos hr), e]
  simp only [hF, map_sum, map_smul, Symb.sum_apply] at W ⊢
  exact (A.sum_le hr hs _).trans (slice_le s (E.symm.W (-1)) (Symb.norm_mul_int (Disc.holIn_mono IsRingOfIntegersOfClosed.le (E.symm.mem_smul _))) W Ψ a)

theorem exists_norm (E : Pair z A B) (U : Unif p K) : ∃ C ≥ 0, (∀ Ψ, IsSchwartz Ψ → ‖B.S (fourier z Ψ)‖ ≤ C * ‖A.S Ψ‖) ∧
    ∀ j : ℤ, ‖B.S (fourier z (ind p 0 (‖U.π‖ ^ j)))‖ / ‖A.S (ind p 0 (‖U.π‖ ^ j))‖ = C := by
  have π0 := norm_pos_iff.2 U.ne
  have dil {Ψ : K → ℂ_[p]} (h : IsSchwartz Ψ) : ‖B.S (fourier z fun x => Ψ (U.π * x))‖ = ‖U.π‖ ^ Fintype.card ι * ‖B.S (fourier z Ψ)‖ := by
    have e : (fun y => fourier z (fun x => Ψ (U.π * x)) (U.π * y)) = (p : ℂ_[p]) ^ U.f • fourier z Ψ := by
      ext y
      have := LF.haar_affine U (Ψ := fun x => Ψ x * psi z (-(x * y)))
        ⟨h.1.mul ((LF.isLocallyConstant_psi z).comp_continuous (f := fun x => -(x * y)) (by fun_prop)), h.2.mul_right⟩ (zpow_one ‖U.π‖).symm 0
      simpa [fourier, mul_assoc, mul_left_comm U.π] using this
    refine mul_left_cancel₀ (pow_pos π0 (Fintype.card κ)).ne' ?_
    rw [← B.norm_dilate (LF.isSchwartz_dilate h U.ne).fourier U.ne, e, map_smul, norm_smul, ← mul_assoc, ← pow_add, add_comm, ← Fintype.card_sum,
      Fintype.card_of_bijective E.bij, card_emb, eq_inv_of_mul_eq_one_left U.norm_pow, norm_pow, LF.norm_p, inv_pow]
  have per : Function.Periodic (fun j : ℤ => ‖B.S (fourier z (ind p 0 (‖U.π‖ ^ j)))‖ / ‖A.S (ind p 0 (‖U.π‖ ^ j))‖) 1 := fun j => by
    have : ind p 0 (‖U.π‖ ^ j) = fun x => ind p 0 (‖U.π‖ ^ (j + 1)) (U.π * x) := by
      ext; simp [LF.ind_apply, zpow_add_one₀ π0.ne', mul_comm ‖U.π‖, U.ne]
    have sc := LF.isSchwartz_indicator_ball (p := p) (0 : K) (LF.rad_pos U (j + 1))
    dsimp only
    rw [this, dil sc, A.norm_dilate sc U.ne, mul_div_mul_left _ _ (pow_pos π0 _).ne']
  have per := per.int_mul_eq
  simp only [Int.cast_id, mul_one] at per
  refine ⟨_, by positivity, fun Ψ h => ?_, per⟩
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhdsWithin_zero_of_lt_one π0 U.lt).eventually (E.ball_le h)).exists
  rwa [← zpow_natCast, per] at hn

theorem chars (E : Pair z A B) (a : ι → K) : Disc.ReciprocityFractions.Chars A.G.D (fun i => A.q (A.I i)) (fun a : K => a • A.v)
    (fun i x => E.w (x, a i • B.v)) (.of fun i j => A.I j (a i)) where
  mem i := (Disc.isMor_id.prod (ψ := fun _ => a i • B.v) fun _ _ => Disc.ReciprocityFractions.cmem _).comp_mem (Disc.mem_hol E.mem)
  near _ _ := E.near _
  log i := by
    have h0 j : B.q (B.I j) B.v = 0 := by simpa using B.zeros.zero j 1
    have h1 j : B.q (A.I j) B.v = 1 :=
      (inv_mul_eq_one₀ (B.ω_ne _)).2 (B.ω_eq _ fun ⟨k, h⟩ => Sum.inr_ne_inl (@E.bij.1 (.inr k) (.inl j) h))
    ext x
    rw [Function.comp_apply, E.log, ← E.bij.sum_comp]; simp [Side.q_smul, h0, h1, mul_comm]
  lc i := by
    simp only [Function.comp_def, w_base]
    exact (LF.isLocallyConstant_psi z).comp_continuous (f := (· * a i)) (by fun_prop)
  sys t h := by
    have := Disc.ReciprocityFractions.sys_family (Disc.holIn_mono IsRingOfIntegersOfClosed.le E.mem) (a · • B.v) 0 h
    simp only [w_zero] at this; exact this

theorem disc_le (E : Pair z A B) {C : ℝ} (C0 : 0 ≤ C) (h : ∀ Ψ, IsSchwartz Ψ → ‖B.S (fourier z Ψ)‖ ≤ C * ‖A.S Ψ‖) : rootDisc p K ≤ C := by
  classical
  obtain ⟨b, a, hb, ha, J0, jac⟩ := exists_frame E.bij
  set J : Matrix ι ι ℂ_[p] := .of fun i j => A.I j (a i)
  have p0 := LF.p_ne p ℂ_[p]
  let L (k : ℕ) := box b (Sum.elim (fun _ => k) fun _ => 0)
  have sc k : IsSchwartz ((L k).indicator (1 : K → ℂ_[p])) := isSchwartz_box_indicator b _
  have low k : rootDisc p K ≤ C * (‖A.S ((L k).indicator 1)‖ / ‖(((p : ℂ_[p]) ^ k)⁻¹ • J).det‖) := by
    have := (E.symm.chars fun j => -b (.inr j)).lower (B.ok ((sc k).fourier (z := z))) (fun j y hy => by
      have e := fourier_shift z (sc k) (b (.inr j)) y
      rw [show (fun x => (L k).indicator (1 : K → ℂ_[p]) (x + b (.inr j))) = (L k).indicator 1 from funext fun x => by
        have m : b (.inr j) ∈ L k := by rintro (i | i) <;> simp [Finsupp.single_apply]; split_ifs <;> simp
        have : x + b (.inr j) ∈ L k ↔ x ∈ L k := forall_congr' fun t => by
          rw [map_add, Finsupp.add_apply]
          exact ⟨fun h => by simpa only [add_sub_cancel_right] using Symb.ultra_sub h (m t), fun h => Symb.ultra h (m t)⟩
        simp only [Set.indicator_apply, this, Pi.one_apply]] at e
      rw [w_base, mul_neg, mul_comm]; exact (right_eq_mul₀ hy).1 e) 0
    rw [← B.S_eq (sc k).fourier, show (Matrix.of fun i j => B.I j (-b (.inr i))) = -.of fun i j => B.I j (b (.inr i)) by ext; simp] at this
    have f0 : fourier z ((L k).indicator 1) 0 = haar p K ((L k).indicator 1) := by simp [fourier, psi_eq_one]
    rw [← mul_div_assoc, le_div_iff₀' (by simp [J0, hp.out.pos, LF.norm_p])]
    refine le_of_eq_of_le ?_ (this.trans (h _ (sc k)))
    rw [f0, haar_box b hb, Matrix.det_neg]
    simp [← jac, mul_assoc]
  have C0 : 0 < C := C0.lt_of_ne' fun h => (rootDisc_pos (p := p) (K := K)).not_ge (by simpa only [h, zero_mul] using low 0)
  refine (div_le_one C0).1 (inf_le_one (p := p) (LF.norm_p_lt p ℂ_[p]) (fun k => ?_) fun k => (div_le_iff₀' C0).2 (low k))
  obtain ⟨G, ch, pw, one⟩ : ∃ G : ℕ → ι → A.G.X → ℂ_[p],
      (∀ k, Disc.ReciprocityFractions.Chars A.G.D (fun i => A.q (A.I i)) (fun a : K => a • A.v) (G k) (((p : ℂ_[p]) ^ k)⁻¹ • J)) ∧
      (∀ i, G (k + 1) i ^ p = G k i) ∧ ∀ k i (x : K), G k i (x • A.v) = 1 ↔ ‖b.repr x (.inl i)‖ ≤ ‖(p ^ k : ℚ_[p])‖ := by
    refine ⟨fun k i x => E.w (x, (((p : ℚ_[p]) ^ k)⁻¹ • a i) • B.v), fun k => ?_, fun i => funext fun x => ?_, fun k i x => ?_⟩
    · convert E.chars fun i => ((p : ℚ_[p]) ^ k)⁻¹ • a i using 1
      ext; simp [J, Algebra.smul_def]
    · rw [Pi.pow_apply, ← w_nsmul, ← smul_assoc, ← smul_assoc, nsmul_eq_mul, pow_succ', mul_inv, mul_inv_cancel_left₀ (LF.p_ne p _)]
    · dsimp only
      rw [w_base, LF.psi_eq, LF.standardAddChar_eq_one_iff, mul_smul_comm, map_smul, ha, norm_smul, norm_inv,
        inv_mul_le_one₀ (norm_pos_iff.2 (pow_ne_zero _ (LF.p_ne p _)))]
  have eJ : (p : ℂ_[p]) • ((p : ℂ_[p]) ^ (k + 1))⁻¹ • J = ((p : ℂ_[p]) ^ k)⁻¹ • J := by
    rw [smul_smul, pow_succ', mul_inv, mul_inv_cancel_left₀ p0]
  have eL : L (k + 1) = {x ∈ L k | ∀ i, G (k + 1) i (x • A.v) = 1} := by
    simp only [one]
    refine Set.ext fun x => ⟨fun h => ⟨Sum.rec (fun i => (h (.inl i)).trans ?_) fun j => h (.inr j), fun i => h (.inl i)⟩,
      fun h => Sum.rec h.2 fun j => h.1 (.inr j)⟩
    rw [norm_pow, norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) (LF.norm_p_lt p _).le k.le_succ
  rw [A.S_eq (sc _), A.S_eq (sc _), eL]
  exact (ch (k + 1)).upper (by simpa only [eJ, pw] using ch k) (by simp [J0, p0]) (A.ok (sc k))
    ⟨0, fun t => by rw [map_zero, Finsupp.zero_apply, norm_zero]; exact norm_nonneg _⟩
    (fun i x hx => (congrFun (pw i) _).trans ((one k i x).2 (hx (.inl i)))) (by rw [eJ])

theorem norm_le (E : Pair z A B) (h : IsSchwartz Ψ) : ‖B.S (fourier z Ψ)‖ ≤ rootDisc p K * ‖A.S Ψ‖ := by
  obtain ⟨U⟩ := LF.nonempty_unif p K
  obtain ⟨C, C0, le, eq⟩ := E.exists_norm U
  obtain ⟨C', C0', le', eq'⟩ := E.symm.exists_norm U
  obtain ⟨m, hm, F⟩ := LF.exists_fourier_ball U z
  have : (fun y : K => psi z (-(0 * y))) = 1 := by ext; simp [psi_eq_one]
  have e : C * C' = rootDisc p K ^ 2 := by
    have a := (A.ball_pos (LF.rad_pos U 0)).ne'
    have b := (B.ball_pos (LF.rad_pos U (-m))).ne'
    rw [← eq 0, ← eq' (-m), F, F, this, eq_inv_of_mul_eq_one_left hm]
    simp only [one_mul, map_smul, norm_smul, add_zero, add_neg_cancel, neg_zero, neg_neg]
    rw [zpow_zero] at a
    field_simp
    simp [LF.norm_p]
  have D0 := rootDisc_pos (p := p) (K := K)
  refine (le Ψ h).trans (mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right ?_ D0) (norm_nonneg _))
  rw [← sq, ← e]; gcongr; exact E.symm.disc_le C0' le'

theorem norm_eq (E : Pair z A B) (h : IsSchwartz Ψ) : ‖B.S (fourier z Ψ)‖ = rootDisc p K * ‖A.S Ψ‖ := by
  obtain ⟨c, hc, F⟩ := exists_fourier_fourier K z
  have := E.symm.norm_le (h.fourier (z := z))
  rw [show fourier z (fourier z Ψ) = c • fun x => Ψ (-1 * x) by ext; simp [F Ψ h], map_smul, norm_smul, A.norm_dilate h (by simp), hc,
    norm_neg, norm_one, one_pow, one_mul, sq, mul_assoc] at this
  exact (E.norm_le h).antisymm (le_of_mul_le_mul_left this rootDisc_pos)

theorem exists_transform [Nonempty ι] [Nonempty κ] (E : Pair z A B) : ∃ 𝔉 : M p ι →L[ℂ_[p]] M p κ,
    (∀ Ψ, IsSchwartz Ψ → 𝔉 (A.S Ψ) = B.S (fourier z Ψ)) ∧ ∀ α, ‖𝔉 α‖ = rootDisc p K * ‖α‖ := by
  obtain ⟨F, hF⟩ : ∃ F : M p ι →L[ℂ_[p]] M p κ, ∀ Ψ : schwartzFunctions p K, F (A.S Ψ.1) = B.S (fourier z Ψ.1) :=
    ⟨_, LinearMap.extendOfNorm_eq (f := (B.S ∘ₗ ⟨⟨fourier z, LF.fourier_add z⟩, LF.fourier_smul z⟩).domRestrict (schwartzFunctions p K)) A.dense
      ⟨_, fun Ψ => E.norm_le Ψ.2⟩⟩
  exact ⟨F, fun Ψ h => hF ⟨Ψ, h⟩, fun α => A.dense.induction_on α (isClosed_eq (by fun_prop) (by fun_prop))
    fun Ψ => (congrArg norm (hF Ψ)).trans (E.norm_eq Ψ.2)⟩

end Pair
end ArtinSoluble.C.Rec.FT
