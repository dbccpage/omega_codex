import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.FourierTransform.Uniqueness
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.LogarithmLimit
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Logarithm
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.FT.FourierWeights
open scoped Symb
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ ν X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] {z : P.Roots p} {Ψ : K → ℂ_[p]}
open scoped Nat
open Disc

def HasDirectionalDeriv (τ : Emb p K) (f : K → M p ι) (d : M p ι) : Prop := ∃ c : Emb p K → M p ι, c τ = d ∧
  ∀ a, Tendsto (fun n : ℕ => (n ! : ℂ_[p])⁻¹ • (f (n ! * a) - f 0)) atTop (𝓝 (∑ σ : Emb p K, σ a • c σ))

namespace HasDirectionalDeriv
variable {τ : Emb p K} {f g : K → M p ι} {d e : M p ι}

theorem const (α : M p ι) : HasDirectionalDeriv τ (fun _ => α) 0 := ⟨0, rfl, by simp⟩

theorem add (h : HasDirectionalDeriv τ f d) (k : HasDirectionalDeriv τ g e) : HasDirectionalDeriv τ (fun a => f a + g a) (d + e) := by
  obtain ⟨c, rfl, h⟩ := h
  obtain ⟨b, rfl, k⟩ := k
  exact ⟨c + b, rfl, fun a => by simpa only [Pi.add_apply, add_sub_add_comm, smul_add, Finset.sum_add_distrib] using (h a).add (k a)⟩

theorem map (h : HasDirectionalDeriv τ f d) (L : M p ι →L[ℂ_[p]] M p κ) : HasDirectionalDeriv τ (fun a => L (f a)) (L d) := by
  obtain ⟨c, rfl, h⟩ := h
  exact ⟨L ∘ c, rfl, fun a => by simpa only [Function.comp_def, map_sum, map_smul, map_sub] using (L.continuous.tendsto _).comp (h a)⟩

theorem neg (h : HasDirectionalDeriv τ f d) : HasDirectionalDeriv τ (fun a => f (-a)) (-d) := by
  obtain ⟨c, rfl, h⟩ := h
  exact ⟨-c, rfl, fun a => by simpa using h (-a)⟩

theorem smul (h : HasDirectionalDeriv τ f d) (σ : Emb p K) : HasDirectionalDeriv τ (fun a => σ a • f a) (if τ = σ then f 0 else 0) := by
  obtain ⟨c, -, h⟩ := h
  exact ⟨fun τ => if τ = σ then f 0 else 0, rfl, fun a => by
    simpa [smul_smul, Nat.factorial_ne_zero] using (((MultiplicativeGroup.tendsto_factorial (p := p)).smul (h a)).add_const (f 0)).const_smul (σ a)⟩

theorem congr (h : HasDirectionalDeriv τ f d) (k : f =ᶠ[𝓝 0] g) (q : d = e) : HasDirectionalDeriv τ g e := h.imp fun c h => ⟨h.1.trans q, fun a => (h.2 a).congr' (by
  have : Tendsto (fun n : ℕ => (n ! : K) * a) atTop (𝓝 0) := squeeze_zero_norm (fun _ => (norm_emb τ _).ge)
    (by simpa using (MultiplicativeGroup.tendsto_factorial.mul_const (τ a)).norm)
  filter_upwards [this.eventually k] with n hn
  rw [hn, k.self_of_nhds])⟩

theorem unique (h : HasDirectionalDeriv τ f d) (k : HasDirectionalDeriv τ f e) : d = e := by
  obtain ⟨c, rfl, h⟩ := h
  obtain ⟨b, rfl, k⟩ := k
  refine DFunLike.ext _ _ fun x => Fintype.linearIndependent_iffₛ.1 (linearIndependent_algHom_toLinearMap ℚ_[p] K ℂ_[p]) (c · x) (b · x) (LinearMap.ext fun a => ?_) τ
  simpa [Symb.sum_apply, mul_comm] using DFunLike.congr_fun (tendsto_nhds_unique (h a) (k a)) x
end HasDirectionalDeriv

theorem fin_tmul {D : Disc p ι X} {E : Disc p κ Y} {α β} (h : D.IsFin α) (k : E.IsFin β) : (D.prod E).IsFin (α.tmul β) := by
  have t := @fun g g' => (Div.dec h).mul_tmul (g := g) (g' := g') (Div.dec k)
  obtain ⟨P, hP, h⟩ := h
  obtain ⟨Q, hQ, k⟩ := k
  refine ⟨_, hP.prod hQ, Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩⟩
  · simpa [Function.comp_def] using (t _ _ (Div.sys_hol hP i) (one_mem _)).trans (c := 0) (by ext; simp [M.tmul_apply, h])
  · simpa [Function.comp_def] using (t _ _ (one_mem _) (Div.sys_hol hQ i)).trans (c := 0) (by ext; simp [M.tmul_apply, k])

theorem hol_mul {D : Disc p ι X} {E : Disc p κ Y} {f g} (h : f ∈ D.hol) (k : g ∈ E.hol) : (fun x => f x.1 * g x.2) ∈ (D.prod E).hol :=
  mul_mem (isMor_fst.comp_mem h) (isMor_snd.comp_mem k)

theorem hasDirectionalDeriv_W {A : Side p K ι} {B : Side p K κ} (E : Pair z A B) {α β} (h : A.G.D.IsFin α) (k : B.G.D.IsFin β) (τ) :
    HasDirectionalDeriv τ (E.W · (α.tmul β)) ((A.G.D.mul (A.q τ) α).tmul (B.G.D.mul (B.q τ) β)) := by
  refine ⟨fun τ => (A.G.D.prod B.G.D).mul (fun x => A.q τ x.1 * B.q τ x.2) (α.tmul β), (Div.dec h).mul_tmul (Div.dec k) (A.q_mem τ) (B.q_mem τ), fun a => ?_⟩
  have f := fin_tmul h k
  let V : Submodule ℂ_[p] (A.G.X × B.G.X → ℂ_[p]) := ⟨(A.G.D.prod B.G.D).hol.toAddSubmonoid, fun c _ h => CoverLemmas.smul_hol c h⟩
  let L : V →ₗ[ℂ_[p]] M p (ι ⊕ κ) := ⟨⟨fun g => (A.G.D.prod B.G.D).mul g (α.tmul β), fun g h => f.add_mul g.2 h.2⟩, fun c g => (Div.dec f).smul_mul c g.2⟩
  let w a : V := ⟨_, mem_hol (E.mem_smul a)⟩
  let q τ : V := ⟨_, hol_mul (A.q_mem τ) (B.q_mem τ)⟩
  change Tendsto (fun n : ℕ => (n ! : ℂ_[p])⁻¹ • (L (w (n ! * a)) - L (w 0))) atTop (𝓝 (∑ σ : Emb p K, σ a • L (q σ)))
  obtain ⟨ρ, hρ, C, hC⟩ := f.norm_mul_le
  obtain ⟨r, r1, hr⟩ := exists_bound_lt (x₀ := 0) (sub_mem (holIn_mono IsRingOfIntegersOfClosed.le (E.mem_smul a)) (one_mem _)) (E.near _) hρ
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, d0, hδ⟩ := exists_pos_mul_lt hε C
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (ReciprocityPeriods.tendstoUniformlyOn_padicLog (p := p) r1) δ d0] with n hn
  simp only [dist_eq_norm', ← L.map_sub, ← L.map_smul, ← map_sum L]
  refine (hC _ (Submodule.coe_mem (p := V) _) δ fun x hx => le_of_eq_of_le ?_ (hn (E.w (x.1, a • x.2)) (hr x hx)).le).trans_lt hδ
  have w0 : E.w (x.1, 0) = 1 := by simpa using E.w_nsmul 0 x.1 0
  rw [dist_eq_norm, E.log, ← E.w_nsmul, ← Nat.cast_smul_eq_nsmul K, div_eq_inv_mul]
  simp [w, q, w0, B.q_smul, mul_smul, mul_left_comm (A.q _ _)]

variable (A : Side p K ι)

def Fr (Ψ : K → ℂ_[p]) (n : ι → ℕ) : M p ι := A.G.D.frac (fun i => A.q (A.I i) ^ (n i + 1)) (fun a : K => a • A.v) Ψ 1 1

theorem okU (h : IsSchwartz Ψ) (n : ι → ℕ) {u} (hu : u ∈ A.G.D.hol) : A.G.D.FractionHypotheses (fun i => A.q (A.I i) ^ (n i + 1)) (fun a : K => a • A.v) Ψ u 1 :=
  ⟨A.zeros.pow fun _ => Nat.succ_ne_zero _, h.1, h.2, hu, one_mem _, fun _ _ => one_ne_zero⟩

theorem Fr_fin (h : IsSchwartz Ψ) (n) : A.G.D.IsFin (Fr A Ψ n) := (okU A h n (one_mem _)).isFin

theorem mul_Fr (h : IsSchwartz Ψ) (i) : A.G.D.mul (A.q (A.I i)) (Fr A Ψ (Pi.single i 1)) = A.S Ψ := by
  let n : ι → ℕ := Pi.single i 1
  have e : (fun j => A.q (A.I j) ^ (n j + 1)) = (Matrix.diagonal fun j => A.q (A.I j) ^ n j).mulVec fun j => A.q (A.I j) :=
    funext fun j => by rw [Matrix.mulVec_diagonal, pow_succ]
  rw [Fr, (okU A h _ (one_mem _)).mul_frac (A.q_mem _), A.S_eq h, mul_one, e]
  exact FractionHypotheses.frac_congr (fun j k => by rw [Matrix.diagonal_apply]; split_ifs; exacts [pow_mem (A.q_mem _) _, zero_mem _]) (A.ok h)
    (e ▸ okU A h n (A.q_mem _)) (by simp [n, Pi.single_apply])

def gam (i : ι) : M p ι := Fr A (LF.ind p 0 1) (Pi.single i 1)
theorem gam_fin (i) : A.G.D.IsFin (gam A i) := Fr_fin A (LF.isSchwartz_indicator_ball _ one_pos) _
theorem gam_ne (i) : A.G.D.mul (A.q (A.I i)) (gam A i) ≠ 0 :=
  (mul_Fr A (LF.isSchwartz_indicator_ball _ one_pos) i).trans_ne (A.S_ne (LF.isSchwartz_indicator_ball _ one_pos) (a := 0) (by simp [LF.ind_apply]))

theorem hasDirectionalDeriv_shear (h : IsSchwartz Ψ) (n : ι → ℕ) (i : ι) {u} (hu : u ∈ Submonoid.closure (A.q '' {σ | A.I i ≠ σ})) :
    HasDirectionalDeriv (A.I i) (A.shear · ((A.G.D.mul u (Fr A Ψ n)).tmul (gam A i)))
      (-(n i + 1 : ℂ_[p]) • (A.G.D.mul u (Fr A Ψ (n + Pi.single i 1))).tmul (A.G.D.mul (A.q (A.I i)) (gam A i))) := by
  let D := A.G.D.prod A.G.D
  have hol : Submonoid.closure (A.q '' {σ | A.I i ≠ σ}) ≤ A.G.D.hol.toSubmonoid := Submonoid.closure_le.2 (by rintro _ ⟨σ, -, rfl⟩; exact A.q_mem σ)
  let Y σ : D.hol := ⟨fun x => A.q σ x.1, isMor_fst.comp_mem (A.q_mem σ)⟩
  let Z σ : D.hol := ⟨fun x => A.q σ x.2, isMor_snd.comp_mem (A.q_mem σ)⟩
  let s (a : K) (x : A.G.X × A.G.X) := x.1 + a • x.2
  have hs {u} (hu : u ∈ A.G.D.hol) a : u ∘ s a ∈ D.hol := ((isMor_fst.comp (A.shear_mor a)).mono le_top).comp_mem hu
  have lin {g θ} (hg : g ∈ D.hol) (f : D.IsFin θ) (y z : D.hol) (c : ℂ_[p]) :
      D.mul (g * (y.1 + c • z.1)) θ = D.mul g (D.mul y θ) + c • D.mul g (D.mul z θ) := by
    rw [mul_add, mul_smul_comm, f.add_mul (mul_mem hg y.2) (CoverLemmas.smul_hol _ (mul_mem hg z.2)), (Div.dec f).smul_mul _ (mul_mem hg z.2), f.mul_mul hg y.2, f.mul_mul hg z.2]
  have h0 {θ} (f : D.IsFin θ) : HasDirectionalDeriv (A.I i) (fun a => D.mul (u ∘ s a) θ) 0 := by
    induction hu using Submonoid.closure_induction_right generalizing θ with
    | one => exact HasDirectionalDeriv.const (D.mul 1 θ)
    | mul_right u hu _ hq ih =>
      obtain ⟨σ, (hσ : _ ≠ _), rfl⟩ := hq
      refine ((ih (f.mul (Y σ).2)).add ((ih (f.mul (Z σ).2)).smul σ)).congr (.of_forall fun a => ?_) (by rw [if_neg hσ, add_zero])
      exact (lin (hs (hol hu) a) f _ _ _).symm.trans (congrArg (D.mul · θ) (by ext; simp [Y, Z, s, A.q_add, A.q_smul]))
  replace hu : u ∈ A.G.D.hol := hol hu
  have f n : D.IsFin _ := fin_tmul (Fr_fin A h n) (gam_fin A i)
  have t n {g} := (Div.dec (Fr_fin A h n)).mul_tmul (g' := g) (Div.dec (gam_fin A i)) hu
  let Z' : D.hol := ⟨_, CoverLemmas.smul_hol (-(n i + 1)) (Z (A.I i)).2⟩
  refine ((h0 ((f (n + Pi.single i 1)).mul (Y (A.I i)).2)).add ((h0 ((f (n + Pi.single i 1)).mul Z'.2)).smul (A.I i))).congr ?_ ?_; swap
  · rw [if_pos rfl, zero_add, ← (f _).mul_mul (hs hu 0) Z'.2, ← t _ (A.q_mem _), ← (Div.dec (f _)).smul_mul _ (hol_mul hu (A.q_mem _))]
    exact congrArg (D.mul · _) (by ext; simp [Z', Z, s]; try ring)
  obtain ⟨δ, d0, hδ⟩ := LF.isSchwartz_uniformly_locally_constant h
  filter_upwards [Metric.ball_mem_nhds 0 d0] with a ha
  let t' : D.hol := ⟨_, ReciprocityFractions.cmem (A.I i a)⟩
  have id {R : Type} [CommRing R] (y z : R) (n : ℕ) : ∃ d, y ^ (n + 1) = (y - n * z) * (y + z) ^ n + d * z ^ 2 := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih => exact ih.elim fun d e => ⟨d * y + (n + 1) * (y + z) ^ n, by push_cast; linear_combination y * e⟩
  obtain ⟨d, hd⟩ := id (Y (A.I i)) (t' * Z (A.I i)) (n i + 1)
  have dv {R : Type} [CommRing R] (y z t : R) (n : ℕ) : z ∣ y ^ n - (y + t * z) ^ n := Dvd.dvd.trans (by simp) (sub_dvd_pow_sub_pow ..)
  choose d' hd' using fun j => dv (Y (A.I j)) (Z (A.I j)) ⟨_, ReciprocityFractions.cmem (A.I j a)⟩ (n j + 1)
  have hc := add_mem (Y (A.I i)).2 (CoverLemmas.smul_hol (A.I i a) Z'.2)
  have e := A.shear_frac (okU A h n (one_mem _)) (okU A h (n + Pi.single i 1) (one_mem _)) (okU A (LF.isSchwartz_indicator_ball 0 one_pos) (Pi.single i 1) (one_mem _)) (a := a)
    (c := fun j => if j = i then (Y (A.I i)).1 + A.I i a • Z'.1 else 1) (d := fun j => (if j = i then d * t' ^ 2 else d' j).1)
    (fun j => by split_ifs; exacts [hc, one_mem _]) (fun _ => Subtype.property _) (fun j x => by
      by_cases hj : j = i
      · have := congrArg (·.1 x) hd
        simp [hj, Y, Z, Z', t', A.q_add, A.q_smul] at this ⊢
        linear_combination this
      · have := congrArg (·.1 x) (hd' j)
        simp [hj, Y, Z, A.q_add, A.q_smul] at this ⊢
        linear_combination this)
    fun x y hy => hδ _ _ (by
      rw [add_sub_cancel_left, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (by simpa using ind_le hy)).trans_lt (mem_ball_zero_iff.1 ha))
  rw [Fintype.prod_ite_eq'] at e
  have k := (f n).pull_mul (A.shear_adic a) (hol_mul hu (one_mem _))
  rw [t n (one_mem _), Div.unit_mul] at k
  rw [← lin (hs hu a) (f _), (f _).mul_mul (hs hu a) hc]
  exact (k.trans (congrArg₂ D.mul (funext fun _ => mul_one _) e)).symm

variable (B : Side p K κ)

def Br (Ψ : K → ℂ_[p]) (n : ι → ℕ) (m : κ → ℕ) : M p ι := (∏ i, ((n i)! : ℂ_[p])) • A.G.D.mul (∏ j, A.q (B.I j) ^ m j) (Fr A Ψ n)

theorem num_mem (m : κ → ℕ) : ∏ j, A.q (B.I j) ^ m j ∈ A.G.D.hol := prod_mem fun _ _ => pow_mem (A.q_mem _) _

variable {A B} (E : Pair z A B)
include E

theorem hasD_W_Br_tmul (h : IsSchwartz Ψ) (n m j) : HasDirectionalDeriv (B.I j) (E.W · ((Br A B Ψ n m).tmul (gam B j)))
    ((Br A B Ψ n (m + Pi.single j 1)).tmul (B.G.D.mul (B.q (B.I j)) (gam B j))) := by
  have := (hasDirectionalDeriv_W E ((Fr_fin A h n).mul (num_mem A B m)) (gam_fin B j) (B.I j)).map ((∏ i, ((n i)! : ℂ_[p])) • .id _ _)
  rw [← (Fr_fin A h n).mul_mul (A.q_mem _) (num_mem A B m), mul_comm] at this
  simpa [Br, smul_tmul, pow_add, Finset.prod_mul_distrib, Pi.single_apply, -mul_ite] using this

theorem hasD_shear_Br_tmul (h : IsSchwartz Ψ) (n m i) : HasDirectionalDeriv (A.I i) (A.shear · ((Br A B Ψ n m).tmul (gam A i)))
    (-(Br A B Ψ (n + Pi.single i 1) m).tmul (A.G.D.mul (A.q (A.I i)) (gam A i))) := by
  have := (hasDirectionalDeriv_shear A h n i (u := ∏ j, A.q (B.I j) ^ m j) (prod_mem fun j _ => pow_mem (Submonoid.subset_closure
    (Set.mem_image_of_mem _ (E.bij.1.ne (Sum.inl_ne_inr (a := i) (b := j))))) _)).map ((∏ i, ((n i)! : ℂ_[p])) • .id _ _)
  have e j : (((n + Pi.single i 1 : ι → ℕ) j)! : ℂ_[p]) = (n j)! * if j = i then (n j + 1 : ℂ_[p]) else 1 := by
    split_ifs with h <;> simp [h, Nat.factorial_succ, mul_comm]
  simpa only [Br, e, Finset.prod_mul_distrib, Fintype.prod_ite_eq', smul_tmul, map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    smul_smul, mul_neg, neg_mul, neg_smul, smul_neg, mul_comm] using this

theorem map_weightBracket [Nonempty ι] [Nonempty κ] {F : M p ι →L[ℂ_[p]] M p κ} {C : ℂ_[p]} (hF : ∀ Ψ, IsSchwartz Ψ → F (A.S Ψ) = C • B.S (fourier z Ψ))
    (h : IsSchwartz Ψ) : ∀ n m, F (Br A B Ψ n m) = ((-1) ^ (∑ i, n i) * C) • Br B A (fourier z Ψ) m n := by
  have ind {ι : Type} [Fintype ι] [DecidableEq ι] {P : (ι → ℕ) → Prop} (h0 : P 0) (h : ∀ n i, P n → P (n + Pi.single i 1)) n : P n := by
    simpa using Pi.single_induction (fun m : ι → ℕ => ∀ n, P n → P (n + m)) n (by simp) (fun _ _ a b n h => add_assoc n _ _ ▸ b _ (a n h))
      (fun i m n k => by induction m with | zero => simpa | succ m ih => rw [Pi.single_add, ← add_assoc]; exact h _ _ ih) 0 h0
  have h' := h.fourier (z := z)
  refine ind (ind ?_ fun m j ih => tmul_cancel (gam_ne B j) ?_) fun n i ih m => tmul_cancel (gam_ne A i) ?_
  · simpa [Br, Fr, A.S_eq h, B.S_eq h'] using hF Ψ h
  · have a := (hasD_W_Br_tmul E h 0 m j).map (lT F)
    have b := (hasD_shear_Br_tmul E.symm h' m 0 j).neg.map (C • .id _ _)
    simpa [smul_tmul] using a.unique (b.congr (.of_forall fun _ => by simp [(inter E hF).W, ih, smul_tmul]) rfl)
  · have a := (hasD_shear_Br_tmul E h n m i).map (lT F)
    have b := (hasD_W_Br_tmul E.symm h' m n i).map (((-1) ^ (∑ i, n i) * C) • .id _ _)
    have ng (α : M p κ) (β : M p ι) : (-α).tmul β = -α.tmul β := (Symb.tmulRightFactor β).map_neg α
    simpa [ng, smul_tmul, Finset.sum_add_distrib, pow_succ, neg_eq_iff_eq_neg] using
      a.unique (b.congr (.of_forall fun _ => by simp [(inter E hF).shear, ih, smul_tmul]) rfl)

theorem prod_split (f : Emb p K → ℂ_[p]) : ∏ τ, f τ = (∏ i, f (A.I i)) * ∏ j, f (B.I j) := by rw [← E.bij.prod_comp]; simp

theorem weightBracket_eq_smul_frac (h : IsSchwartz Ψ) {k : Emb p K → ℤ} {n : ι → ℕ} {m : κ → ℕ} (hn : ∀ i, k (A.I i) = (n i + 1 : ℕ)) (hm : ∀ j, k (B.I j) = -m j) :
    Br A B Ψ n m = (∏ τ, (k τ - 1).toNat ! * A.ω τ ^ k τ) • A.G.frac A.I A.v Ψ k := by
  have off τ (h : τ ∉ Set.range A.I) : k τ ≤ 0 := by obtain ⟨i | j, rfl⟩ := E.bij.2 τ <;> simp [hm] at h ⊢
  have ok : A.G.FractionHypotheses A.I A.v Ψ k := ⟨A.base, h, by simp [hn], .inr off⟩
  have e : (fun i => A.q (A.I i) ^ (n i + 1)) = fun i => (A.ω (A.I i) ^ (n i + 1))⁻¹ • A.G.q (A.I i) ^ (k (A.I i)).toNat := by
    simp only [hn, Int.toNat_natCast, Side.q, smul_pow, inv_pow]
  rw [Br, Fr, (okU A h n (one_mem _)).mul_frac (num_mem A B m), mul_one, e,
    CoverLemmas.frac_scale (d := ∏ τ, A.ω τ ^ k τ) ok.toDisc (e ▸ okU A h n (num_mem A B m)) fun x => ?_, smul_smul, Finset.prod_mul_distrib]
  · have : ∀ j, (-m j - 1 : ℤ).toNat = 0 := fun _ => by omega
    refine congrArg (fun c : ℂ_[p] => (c * _) • A.G.frac A.I A.v Ψ k) ?_
    simp [prod_split E, hn, hm, this]
  · rw [Finset.prod_eq_one (s := (_)ᶜ) fun τ h => by rw [Int.toNat_of_nonpos (off τ (by simpa using h)), pow_zero]]
    have : ∏ i, A.ω (A.I i) ^ (n i + 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (A.ω_ne _)
    simp only [Finset.prod_apply, prod_split E, hn, hm, zpow_natCast, Int.toNat_neg_natCast]
    simp [Side.q, mul_pow, Finset.prod_mul_distrib, mul_assoc, this]
end ArtinSoluble.C.Rec.FT.FourierWeights
