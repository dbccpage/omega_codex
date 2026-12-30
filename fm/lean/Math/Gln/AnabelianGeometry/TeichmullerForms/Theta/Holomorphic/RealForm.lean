import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Kernels
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.ThetaConstants
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.SymplecticForm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
open Filter Topology Nil Siegel Siegel.Theta

variable {p : ℕ} [Fact p.Prime] {U m I : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]

section near
variable {M N : ℕ} {x y : ℚ_[p]} {r s : ℚ}

theorem isNear_one : IsNear 1 x r ↔ r ∈ awayInt p ∧ ‖x - r‖ ≤ 1 := by simp [IsNear]

theorem isNear_iff : IsNear N x r ↔ IsNear 1 (x / N : ℚ_[p]) (r / N) := by simp [IsNear, sub_div]

theorem IsNear.add (h : IsNear N x r) (h' : IsNear N y s) : IsNear N (x + y) (r + s) := by
  rw [IsNear, Rat.cast_add, add_sub_add_comm, add_div, add_div]
  exact ⟨add_mem h.1 h'.1, (Padic.nonarchimedean _ _).trans (max_le h.2 h'.2)⟩

theorem IsNear.int_mul (h : IsNear N x r) (k : ℤ) : IsNear N (k * x : ℚ_[p]) (k * r) := by
  rw [IsNear, Rat.cast_mul, Rat.cast_intCast, ← mul_sub, mul_div_assoc, mul_div_assoc]
  exact ⟨mul_mem (intCast_mem _ _) h.1, (norm_mul_le_of_le (Padic.norm_int_le_one k) h.2).trans_eq (one_mul _)⟩

theorem IsNear.of_dvd (h : IsNear N x r) (hN : 0 < N) (hM : M ∣ N) : IsNear M x r := by
  obtain ⟨k, rfl⟩ := hM
  have hk := right_ne_zero_of_mul hN.ne'
  rw [isNear_iff] at h ⊢
  convert h.int_mul k using 1 <;> push_cast <;> rw [← div_div, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hk)]

theorem isNear_natCast_mul (hN : 0 < N) : IsNear N x (N * r) ↔ r ∈ awayInt p ∧ ‖x / N - r‖ ≤ 1 := by
  rw [isNear_iff, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hN.ne'), isNear_one]

theorem exists_isNear (N : ℕ) (x : ℚ_[p]) : ∃ r, IsNear N x r := by
  obtain rfl | hN := N.eq_zero_or_pos
  · simp [IsNear]
  · exact ⟨_, (isNear_natCast_mul hN).2 ⟨fract_mem _, norm_sub_fract _⟩⟩

theorem isNear_zero_iff (hN : 0 < N) : IsNear N (0 : ℚ_[p]) r ↔ ∃ k : ℤ, r = N * k := by
  refine ⟨fun h => (exists_int_of_norm_le_one h.1 (by simpa using h.2)).imp fun k hk => ?_, ?_⟩
  · rw [← hk, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne')]
  · rintro ⟨k, rfl⟩
    exact (isNear_natCast_mul hN).2 ⟨intCast_mem _ _, by simpa using Padic.norm_int_le_one k⟩

theorem exists_awayInt_eq_add_arg (x : ℚ_[p]) (t : ℝ) :
    ∃ r ∈ awayInt p, ‖x - r‖ ≤ 1 ∧ (r : ℝ) = t + (e (-t) * stdChar p x).arg / (2 * Real.pi) := by
  have := Complex.norm_mul_exp_arg_mul_I (e (-t) * stdChar p x)
  rw [show ‖e (-t) * stdChar p x‖ = 1 by simp [norm_e], Complex.ofReal_one, one_mul] at this
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (this.trans (e_add _ _).symm)
  refine ⟨fract x + k, add_mem (fract_mem x) (intCast_mem _ _), ?_, ?_⟩
  · convert (Padic.nonarchimedean _ _).trans (max_le (norm_sub_fract x) (Padic.norm_int_le_one (-k))) using 2
    push_cast; ring
  · rw [← sub_eq_iff_eq_add', eq_div_iff (by positivity)]
    refine Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ?_)
    rw [hk]; push_cast; ring

end near

theorem exists_linearMap_of_independent {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {ξ : m → V} (h : LinearIndependent ℚ ξ) (x : m → W) : ∃ v : V →ₗ[ℚ] W, ∀ i, v (ξ i) = x i := by
  refine ((Module.Basis.span h).constr ℚ x).exists_extend.imp fun v hv i => ?_
  simpa using (LinearMap.congr_fun hv (Module.Basis.span h i)).trans (Module.Basis.constr_basis ..)

section filters
variable (ι : U →ₗ[ℚ_[p]] m → ℚ_[p])

def near (N : ℕ) : AddSubgroup (U × (m → ℚ)) where
  carrier := {n | ∀ i, IsNear N (ι n.1 i) (n.2 i)}
  zero_mem' := by simp [IsNear]
  add_mem' h h' i := by simpa using (h i).add (h' i)
  neg_mem' h i := by simpa using (h i).int_mul (-1)

def deep : Filter (U × (m → ℚ)) := ⨅ N : ℕ, 𝓟 (near ι N)

def realCoord : U × (m → ℚ) →+ m → ℝ := .mk' (fun n i => n.2 i) fun _ _ => by ext; simp

theorem eventually_near (N : ℕ) : ∀ᶠ n in deep ι, n ∈ near ι N := mem_iInf_of_mem N (mem_principal_self _)

theorem near_mul_le {M N : ℕ} (hM : 0 < M) (hN : 0 < N) : near ι (M * N) ≤ near ι M ⊓ near ι N := fun _ h =>
  ⟨fun i => (h i).of_dvd (mul_pos hM hN) (dvd_mul_right ..), fun i => (h i).of_dvd (mul_pos hM hN) (dvd_mul_left ..)⟩

theorem hasBasis_deep : (deep ι).HasBasis (0 < ·) fun N => near ι N := by
  convert hasBasis_biInf_principal' (p := (0 < ·)) (s := fun N => (near ι N : Set (U × (m → ℚ))))
    (fun M hM N hN => ⟨M * N, mul_pos hM hN, le_inf_iff.1 (near_mul_le ι hM hN)⟩) ⟨1, one_pos⟩
  refine iInf_congr fun N => ?_
  obtain rfl | hN := N.eq_zero_or_pos
  · simp [near, IsNear]
  · simp [hN]

theorem approach_le (x : m → ℝ) : approach ι x ≤ deep ι := inf_le_right

theorem tendsto_realCoord (x : m → ℝ) : Tendsto realCoord (approach ι x) (𝓝 x) := tendsto_inf_left tendsto_comap

theorem eventually_isNear_mul (i : m) (q : ℚ) : ∀ᶠ n in deep ι, IsNear 1 (q * ι n.1 i : ℚ_[p]) (q * n.2 i) :=
  (eventually_near ι q.den).mono fun n hn => by
    convert (isNear_iff.1 (hn i)).int_mul q.num using 1
    · rw [Rat.cast_def]; ring
    · linear_combination -n.2 i * q.num_div_den

variable {ι} {l : Filter I} {f g : I → U × (m → ℚ)} {x y : m → ℝ}

theorem tendsto_deep : Tendsto f l (deep ι) ↔ ∀ N, ∀ᶠ i in l, f i ∈ near ι N := by
  simp only [deep, tendsto_iInf, tendsto_principal, SetLike.mem_coe]

theorem tendsto_approach : Tendsto f l (approach ι x) ↔
    Tendsto (fun i => realCoord (f i)) l (𝓝 x) ∧ ∀ N, ∀ᶠ i in l, f i ∈ near ι N :=
  tendsto_inf.trans (tendsto_comap_iff.and tendsto_deep)

theorem tendsto_zero_approach : Tendsto (fun _ => 0) l (approach ι 0) := by
  simp [tendsto_approach, tendsto_const_nhds]

theorem tendsto_sub_approach (hf : Tendsto f l (approach ι x)) (hg : Tendsto g l (approach ι y)) :
    Tendsto (fun i => f i - g i) l (approach ι (x - y)) := by
  rw [tendsto_approach] at *
  exact ⟨by simpa using hf.1.sub hg.1, fun N => ((hf.2 N).and (hg.2 N)).mono fun _ h => sub_mem h.1 h.2⟩

theorem hasBasis_approach : (approach ι x).HasBasis (fun q : Set _ × ℕ => (x ∈ q.1 ∧ IsOpen q.1) ∧ 0 < q.2)
    fun q => realCoord ⁻¹' q.1 ∩ near ι q.2 := ((nhds_basis_opens x).comap _).inf (hasBasis_deep ι)

theorem eventually_eventually_approach {P : U × (m → ℚ) → Prop} (h : ∀ᶠ n in approach ι x, P n) {v : I → m → ℝ}
    (hf : Tendsto f l (deep ι)) (hv : Tendsto (fun i => realCoord (f i) + v i) l (𝓝 x)) :
    ∀ᶠ i in l, ∀ᶠ n in approach ι (v i), P (f i + n) := by
  obtain ⟨⟨s, N⟩, ⟨⟨hx, hs⟩, -⟩, h⟩ := hasBasis_approach.eventually_iff.1 h
  filter_upwards [tendsto_deep.1 hf N, hv (hs.mem_nhds hx)] with i h₁ h₂
  filter_upwards [approach_le ι _ (eventually_near ι N),
    (tendsto_realCoord ι _).const_add (realCoord (f i)) (hs.mem_nhds h₂)] with n h₃ h₄
  exact h ⟨by simpa using h₄, add_mem h₁ h₃⟩

instance instNeBotForallRatComapProdMkDeep (y : U) : (comap (Prod.mk y) (deep ι)).NeBot :=
  ((hasBasis_deep ι).comap _).neBot_iff.2 fun {N} _ => Classical.skolem.1 fun i => exists_isNear N (ι y i)

theorem frequently_of_approach {P : U → Prop} (a : U) (h : ∀ᶠ n in approach ι 0, P (a + n.1)) [Finite m] :
    ∃ᶠ y in conull U, P y := fun h0 => by
  have : Tendsto (fun n => (n.1, fun i => n.2 (LinearMap.proj i ∘ₗ ι))) (bohr ⊤) (approach ι 0) :=
    tendsto_approach.2 ⟨tendsto_pi_nhds.2 fun i => bohr_real trivial, fun N => eventually_all.2 fun i =>
      (bohr_integral (ξ := (N : ℚ)⁻¹ • LinearMap.proj i ∘ₗ ι) Submodule.mem_top).mono fun n hn => by
        simpa [IsNear, Rat.smul_def, div_eq_inv_mul, mul_sub] using hn⟩
  obtain ⟨N, t, ht⟩ := bohr_syndetic (this.eventually h)
  obtain ⟨y, hy⟩ := (eventually_all.2 fun i => (tendsto_add_conull (a - t i)).eventually h0).exists
  obtain ⟨i, _, hi⟩ := ht y
  exact hy i (by convert hi using 1; dsimp only; abel)

variable [Fintype m]

instance instIsCountablyGeneratedProdForallRatApproach (ι : U →ₗ[ℚ_[p]] m → ℚ_[p]) (x : m → ℝ) : (approach ι x).IsCountablyGenerated := by
  unfold approach; infer_instance

theorem approach_neBot (hι : LinearIndependent ℚ fun i => LinearMap.proj i ∘ₗ ι) (x : m → ℝ) :
    (approach ι x).NeBot := hasBasis_approach.neBot_iff.2 <| by
  classical
  rintro ⟨s, N⟩ ⟨⟨hx, hs⟩, hN : 0 < N⟩
  obtain ⟨v, hv⟩ := exists_linearMap_of_independent hι x
  choose y hy using fun k : ℕ => exists_character_near ⟨fun ξ => e (v ξ), by simp, by simp [e_add]⟩ (by simp [norm_e])
    (Finset.univ.image fun i => (N : ℚ)⁻¹ • LinearMap.proj i ∘ₗ ι) (Nat.one_div_pos_of_nat (n := k))
  have h₁ (i) : Tendsto (fun k => e (-(x i / N : ℝ)) * stdChar p (ι (y k) i / N)) atTop (𝓝 1) :=
    tendsto_sub_nhds_zero_iff.1 <| squeeze_zero_norm (fun k => by
      simpa [character, hv, Rat.smul_def, inv_mul_eq_div] using hy k _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose r hr hr' harg using fun k i => exists_awayInt_eq_add_arg (ι (y k) i / N : ℚ_[p]) (x i / N)
  have h₂ : Tendsto (fun k i => ((N * r k i : ℚ) : ℝ)) atTop (𝓝 x) := tendsto_pi_nhds.2 fun i => by
    simpa [harg, mul_div_cancel₀, hN.ne'] using ((((Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp
      (h₁ i)).div_const (2 * Real.pi)).const_add (x i / N)).const_mul (N : ℝ)
  obtain ⟨k, hk⟩ := (h₂.eventually (hs.mem_nhds hx)).exists
  exact ⟨(y k, fun i => N * r k i), hk, fun i => (isNear_natCast_mul hN).2 ⟨hr k i, hr' k i⟩⟩

end filters

variable [Fintype m] {ι : U →ₗ[ℚ_[p]] m ⊕ m → ℚ_[p]} {F : U → ℂ} {n n' : U × (m ⊕ m → ℚ)} {l : Filter I}

@[simp] theorem norm_automorphy : ‖automorphy ι n‖ = 1 := norm_stdChar_eq_one _

@[simp] theorem automorphy_neg : automorphy ι (-n) = automorphy ι n := by simp [automorphy, pairing]

theorem automorphy_of_fst_eq_zero (h : n.1 = 0) : automorphy ι n = 1 := by simp [automorphy, pairing, h]

theorem tendsto_e_pairing {u v : I → m ⊕ m → ℝ} {a b : m ⊕ m → ℝ} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun i => e (-pairing (u i) (v i) / 2 : ℝ)) l (𝓝 (e (-pairing a b / 2 : ℝ))) :=
  have : Continuous fun q : (m ⊕ m → ℝ) × _ => e (-pairing q.1 q.2 / 2 : ℝ) := by unfold pairing; fun_prop
  (this.tendsto (a, b)).comp (f := fun i => (u i, v i)) (hu.prodMk_nhds hv)

section isotropic
variable (hι : ∀ y z, pairing (ι y) (ι z) = 0)
include hι

theorem eventually_stdChar_pairing (y : U) (c : ℚ_[p]) :
    ∀ᶠ n in deep ι, stdChar p (-pairing (fun i => (n.2 i : ℚ_[p])) (ι y) / c) = 1 := by
  classical
  have h : Tendsto (fun n => ι n.1 - fun i => (n.2 i : ℚ_[p])) (deep ι) (𝓝 0) := tendsto_pi_nhds.2 fun i =>
    tendsto_of_rat_mul fun q => (eventually_isNear_mul ι i q).mono fun n hn => by simpa [mul_sub] using hn.2
  have hc : Continuous fun t => pairing t (ι y) / c := by unfold pairing; fun_prop
  simpa [pairing_sub_left, hι] using
    ((hc.tendsto' 0 0 (by simp [pairing])).comp h).eventually (eventually_stdChar_eq 0)

theorem automorphy_add (h : n ∈ near ι 2) (h' : n' ∈ near ι 1) : automorphy ι (n + n') =
    automorphy ι n * e (-pairing (realCoord n) (realCoord n') / 2 : ℝ) *
      (stdChar p (-pairing (fun i => (n'.2 i : ℚ_[p])) (ι n.1)) * automorphy ι n') := by
  have h₁ : -pairing (fun i => n.2 i / (2 : ℕ)) (fun i => n'.2 i / (1 : ℕ)) ∈ awayInt p :=
    neg_mem (sum_mem fun i _ => sub_mem (mul_mem (h _).1 (h' _).1) (mul_mem (h _).1 (h' _).1))
  have h₂ : pairing (fun i => (ι n.1 i - n.2 i) / (2 : ℕ)) (fun i => (ι n'.1 i - n'.2 i) / (1 : ℕ)) ∈ PadicInt.subring p :=
    sum_mem fun i _ => sub_mem (mul_mem (h _).2 (h' _).2) (mul_mem (h _).2 (h' _).2)
  rw [(_ : e _ = e _).trans (stdChar_ratCast h₁).symm]
  · simp only [automorphy, ← AddChar.map_add_eq_mul]
    refine stdChar_congr (le_of_eq_of_le (congrArg norm ?_) h₂)
    rw [← sub_zero (pairing (fun i => (ι n.1 i - n.2 i) / (2 : ℕ)) _), ← zero_div 2, ← hι n.1 n'.1]
    simp only [pairing, Rat.cast_sum, ← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  · simp only [pairing, realCoord, AddMonoidHom.mk'_apply, Rat.cast_sum, ← Finset.sum_neg_distrib, Finset.sum_div,
      Complex.ofReal_sum]
    exact congrArg e (Finset.sum_congr rfl fun i _ => by push_cast; ring)

end isotropic

namespace IsSection
variable (h : IsSection ι F)
include h

theorem translate (y : U) : IsSection ι fun z => F (y + z) := by
  classical
  simp only [add_comm y]
  exact ⟨h.1, h.2, h.3.translate y, h.4.translate h.3 support_thetaCurvature_le y⟩

theorem eventually_norm_sub_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in approach ι 0, ∀ y,
    ‖stdChar p (-pairing (fun i => (n.2 i : ℚ_[p])) (ι y)) * automorphy ι n * F (y + n.1) - F y‖ ≤ ε := by
  classical
  choose γ hγ using exists_linearMap_of_independent (W := ℚ) h.independent
  have : Tendsto (fun n => (n.1, γ n.2)) (approach ι 0) (bohr (coordSpan ι)) := tendsto_bohr.2 fun ξ hξ => by
    simp only [← isNear_one]
    induction hξ using Submodule.closure_induction with
    | zero => simp [IsNear, tendsto_const_nhds]
    | add _ _ _ _ h₁ h₂ =>
      exact ⟨by simpa using h₁.1.add h₂.1, (h₁.2.and h₂.2).mono fun _ h => by simpa using h.1.add h.2⟩
    | smul_mem q _ hi =>
      obtain ⟨i, rfl⟩ := hi
      exact ⟨by simpa [hγ, realCoord] using (tendsto_pi_nhds.1 (tendsto_realCoord ι 0) i).const_mul (q : ℝ),
        by simpa [hγ, Rat.smul_def] using (eventually_isNear_mul ι i q).filter_mono (approach_le ι 0)⟩
  simpa only [weyl, contract_thetaCurvature, hγ, automorphy, neg_add, neg_div, AddChar.map_add_eq_mul] using
    this.eventually (hasBase_iff.1 h.hasBase ε hε)

theorem hasRealForm : HasRealForm ι F (realForm ι F) := fun x => by
  have := approach_neBot h.independent x
  refine tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.1 (cauchy_map_iff'.2 ?_))
  have hs := tendsto_sub_approach (tendsto_snd (f := approach ι x) (g := approach ι x)) tendsto_fst
  rw [sub_self] at hs
  have h₁ : Tendsto (fun q => automorphy ι q.2 * F q.2.1 - automorphy ι q.1 * F q.1.1 *
      e (-pairing (realCoord q.1) (realCoord (q.2 - q.1)) / 2 : ℝ)) (approach ι x ×ˢ approach ι x) (𝓝 0) := by
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
    filter_upwards [hs.eventually (h.eventually_norm_sub_le hε), (tendsto_approach.1 hs).2 1,
      (tendsto_approach.1 tendsto_fst).2 2] with ⟨n, n'⟩ h₁ h₂ h₃
    obtain ⟨n', rfl⟩ := add_left_surjective n n'
    simp only [add_sub_cancel_left] at h₁ h₂ ⊢
    rw [automorphy_add h.1 h₃ h₂, mul_right_comm _ (F n.1), mul_assoc _ _ (F (n + n').1), ← mul_sub]
    simpa [norm_e] using h₁ n.1
  have h₂ := tendsto_e_pairing (tendsto_approach.1 tendsto_fst).1 (tendsto_approach.1 hs).1
  rw [show e (-pairing x 0 / 2 : ℝ) = 1 by simp [pairing], ← tendsto_sub_nhds_zero_iff] at h₂
  have hb : Nil.Bounded fun n => automorphy ι n * F n.1 := h.isNilsequence.bounded.imp fun C hC n => by simpa using hC _
  rw [uniformity_eq_comap_nhds_zero, tendsto_comap_iff, ← add_zero 0]
  exact (h₁.add ((hb.comp Prod.fst).mul_tendsto h₂)).congr fun q => by simp only [Function.comp]; ring

theorem realForm_zero : realForm ι F 0 = F 0 := by
  simpa [automorphy_of_fst_eq_zero] using
    tendsto_nhds_unique ((h.hasRealForm 0).comp (tendsto_zero_approach (l := pure ()))) (tendsto_pure_nhds _ _)

theorem norm_realForm_le {C : ℝ} (hC : ∀ y, ‖F y‖ ≤ C) (x : m ⊕ m → ℝ) : ‖realForm ι F x‖ ≤ C :=
  have := approach_neBot h.independent x
  le_of_tendsto' (h.hasRealForm x).norm fun n => by simpa using hC _

theorem realForm_neg (he : ∀ y, F (-y) = F y) (x : m ⊕ m → ℝ) : realForm ι F (-x) = realForm ι F x := by
  have := approach_neBot h.independent x
  refine tendsto_nhds_unique ?_ (h.hasRealForm x)
  simpa [Function.comp_def, he] using
    (h.hasRealForm _).comp (tendsto_sub_approach tendsto_zero_approach (tendsto_id (x := approach ι x)))

theorem tendsto_translate (y : U) (x : m ⊕ m → ℝ) :
    Tendsto (fun n => stdChar p (-pairing (fun i => (n.2 i : ℚ_[p])) (ι y)) * automorphy ι n * F (y + n.1))
      (approach ι x) (𝓝 (realForm ι (fun z => F (y + z)) x)) :=
  ((h.translate y).hasRealForm x).congr' <| approach_le ι x <| (eventually_stdChar_pairing h.1 y 1).mono fun n hn => by
    rw [div_one] at hn; simp [hn]

theorem tendsto_realForm {n : I → U × (m ⊕ m → ℚ)} {v : I → m ⊕ m → ℝ} {x : m ⊕ m → ℝ} (hn : Tendsto n l (deep ι))
    (hv : Tendsto (fun i => realCoord (n i) + v i) l (𝓝 x)) :
    Tendsto (fun i => automorphy ι (n i) * e (-pairing (realCoord (n i)) (v i) / 2 : ℝ) *
      realForm ι (fun z => F ((n i).1 + z)) (v i)) l (𝓝 (realForm ι F x)) := by
  refine (closed_nhds_basis _).tendsto_right_iff.2 fun s hs => ?_
  filter_upwards [eventually_eventually_approach ((h.hasRealForm x).eventually_mem hs.1) hn hv, tendsto_deep.1 hn 2]
    with i h₁ h₂
  have := approach_neBot h.independent (v i)
  refine hs.2.mem_of_tendsto ((((tendsto_e_pairing tendsto_const_nhds (tendsto_realCoord ι _)).const_mul _).mul
    (h.tendsto_translate _ _))) ?_
  filter_upwards [h₁, approach_le ι _ (eventually_near ι 1)] with n' h₃ h₄
  rwa [automorphy_add h.1 h₂ h₄, mul_assoc] at h₃

theorem continuous_realForm : Continuous (realForm ι F) := continuous_iff_continuousAt.2 fun x => by
  simpa [ContinuousAt, automorphy_of_fst_eq_zero, pairing] using
    h.tendsto_realForm (l := 𝓝 x) (v := id) (x := x) (tendsto_zero_approach.mono_right (approach_le ι 0))
      (by simpa using continuous_id'.tendsto x)

theorem tendsto_weylReal {n : I → U × (m ⊕ m → ℚ)} {v : I → m ⊕ m → ℝ} {a x : m ⊕ m → ℝ}
    (hn : Tendsto n l (approach ι a)) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => automorphy ι (n i) * realForm ι (fun z => F ((n i).1 + z)) (v i)) l
      (𝓝 (weylReal a (realForm ι F) x)) := by
  have hr := (tendsto_approach.1 hn).1
  rw [weylReal, add_comm x]
  refine ((tendsto_e_pairing hv hr).mul (h.tendsto_realForm (hn.mono_right (approach_le ι a)) (hr.add hv))).congr
    fun i => ?_
  rw [← mul_assoc, mul_left_comm, ← e_add, pairing_swap]
  simp [neg_div]

theorem tendstoUniformly : TendstoUniformly (fun x a => weylReal a (realForm ι F) x) (realForm ι F) (𝓝 0) := by
  have := approach_neBot h.independent
  simp only [Metric.uniformity_basis_dist_le.tendstoUniformly_iff_of_uniformity, Set.mem_ofPred_eq, dist_eq_norm']
  intro ε hε
  filter_upwards [eventually_eventually_approach (l := 𝓝 0) (v := id) (h.eventually_norm_sub_le hε)
    (tendsto_zero_approach.mono_right (approach_le ι 0)) (by simpa using continuous_id'.tendsto _)] with x hx a
  refine le_of_tendsto' ((h.tendsto_weylReal tendsto_id tendsto_const_nhds).sub (h.hasRealForm a)).norm fun n => ?_
  simp only [id, zero_add, ← mul_sub, norm_mul, norm_automorphy, one_mul] at hx ⊢
  exact le_of_tendsto ((h.tendsto_translate n.1 x).sub_const _).norm (hx.mono fun _ h => h _)

theorem exists_le_norm_realForm (h0 : F ≠ 0) :
    ∃ c > 0, ∃ (N : ℕ) (t : Fin N → U), ∀ x, ∃ i, c ≤ ‖realForm ι (fun z => F (t i + z)) x‖ := by
  obtain ⟨c, hc, N, t, ht⟩ := h.isNilsequence.exists_translates h0
  refine ⟨c, hc, N, t, fun x => ?_⟩
  have := approach_neBot h.independent x
  by_contra! hx
  obtain ⟨n, hn⟩ := (eventually_all.2 fun i => ((h.translate (t i)).hasRealForm x).norm.eventually_lt_const (hx i)).exists
  obtain ⟨i, hi⟩ := ht n.1
  exact hi.not_gt (by simpa [add_comm] using hn i)

theorem eventually_automorphy (y : U) : ∀ᶠ r in comap (Prod.mk y) (deep ι), automorphy ι (y, r) = 1 :=
  (eventually_stdChar_pairing h.1 y 2).comap (Prod.mk y)

theorem tendsto_realForm_apply (y : U) :
    Tendsto (fun r => realForm ι F (realCoord (y, r))) (comap (Prod.mk y) (deep ι)) (𝓝 (F y)) := by
  have := (h.translate y).tendsto_realForm (n := fun r => -(y, r)) (v := fun r => realCoord (y, r)) (x := 0)
    (tendsto_deep.2 fun N => ((eventually_near ι N).comap (Prod.mk y)).mono fun _ => neg_mem)
    (by simp only [map_neg, neg_add_cancel, tendsto_const_nhds])
  rw [(h.translate y).realForm_zero, add_zero] at this
  refine this.congr' ((h.eventually_automorphy y).mono fun r hr => ?_)
  simp only [automorphy_neg, hr, map_neg]
  simp [pairing, mul_comm]

theorem eq_zero (h0 : HasRealForm ι F 0) : F = 0 := funext fun y =>
  have := approach_neBot h.independent
  tendsto_nhds_unique (h.tendsto_realForm_apply y) <| tendsto_const_nhds.congr fun _ =>
    tendsto_nhds_unique (h0 _) (h.hasRealForm _)

theorem eq_of_hasLevel {N : ℕ} (hN : 0 < N) (hl : HasLevel N (realForm ι F)) (hn : n ∈ near ι (2 * N)) :
    automorphy ι n * F n.1 = realForm ι F (realCoord n) := by
  refine tendsto_nhds_unique ((h.tendsto_realForm_apply n.1).const_mul _) (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [h.eventually_automorphy n.1, (eventually_near ι (2 * N)).comap (Prod.mk n.1)] with r h₁ h₂
  obtain ⟨h₃, h₄⟩ := near_mul_le ι two_pos hN (sub_mem h₂ hn)
  choose k hk using fun i => (isNear_zero_iff (p := p) (r := r i - n.2 i) hN).1 (by simpa using h₄ i)
  have h₅ : realCoord ((n.1, r) - n) = fun i => (N * k i : ℝ) := funext fun i =>
    (congrArg Rat.cast (hk i)).trans (by simp)
  have h₆ := automorphy_add h.1 h₃ (n' := n) fun i => (hn i).of_dvd (by omega) (one_dvd _)
  rw [sub_add_cancel, h₁, automorphy_of_fst_eq_zero (sub_self _), show pairing _ (ι ((n.1, r) - n).1) = 0 by
    simp [pairing], neg_zero, AddChar.map_zero_eq_one, one_mul, one_mul] at h₆
  rw [← congrFun (hl k) (realCoord n), weylReal, ← h₅, ← map_add, add_sub_cancel]
  congr 1
  refine mul_left_cancel₀ (e_ne_zero _) (h₆.symm.trans ?_)
  rw [← e_add, pairing_swap]
  simp [neg_div]

end IsSection

end MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
