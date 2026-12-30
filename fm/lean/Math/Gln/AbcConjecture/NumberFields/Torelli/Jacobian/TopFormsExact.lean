import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

variable {S : Surf}

private def IsExact (S : Surf) (ν : S.C → ℂ) : Prop :=
  ∃ a b, S.IsSmoothEverywhere 1 0 a ∧ S.IsSmoothEverywhere 0 1 b ∧ ν = S.delBar₂ 1 a + S.del 1 b

private lemma delBar_zero_apply (p : ℤ) (P : S.C) : S.delBar₂ p (fun _ => 0) P = 0 :=
  Surf.HolAt.zero.delBar_eq_zero_of_holAt

private lemma del_zero_fun (q : ℤ) (P : S.C) : S.del q (fun _ => 0) P = 0 := by
  simpa using Surf.del_const_mul (S := S) (P := P) (q := q) (a := fun _ => (0 : ℂ)) 0

private lemma IsExact.add {ν μ : S.C → ℂ} (h : IsExact S ν) (h' : IsExact S μ) :
    IsExact S (ν + μ) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  obtain ⟨a', b', ha', hb', rfl⟩ := h'
  refine ⟨fun P => a P + a' P, fun P => b P + b' P, fun P => (ha P).add (ha' P),
    fun P => (hb P).add (hb' P), ?_⟩
  funext P
  simp only [Pi.add_apply]
  rw [Surf.delBar_add ((ha P).surfaceContDiffAt_of_smoothAt 1) ((ha' P).surfaceContDiffAt_of_smoothAt 1), Surf.del_add ((hb P).surfaceContDiffAt_of_smoothAt 1) ((hb' P).surfaceContDiffAt_of_smoothAt 1)]
  ring

private lemma IsExact.const_mul {ν : S.C → ℂ} (h : IsExact S ν) (r : ℂ) :
    IsExact S fun P => r * ν P := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  refine ⟨fun P => r * a P, fun P => r * b P, fun P => (ha P).const_mul r,
    fun P => (hb P).const_mul r, ?_⟩
  funext P
  simp only [Pi.add_apply]
  rw [Surf.delBar_const_mul, Surf.del_const_mul]
  ring

private lemma isExact_sum {ι : Type} (s : Finset ι) (F : ι → S.C → ℂ)
    (h : ∀ i ∈ s, IsExact S (F i)) : IsExact S fun P => ∑ i ∈ s, F i P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => Surf.SmoothAt.zero, fun _ => Surf.SmoothAt.zero, ?_⟩
    funext P
    simp [delBar_zero_apply, del_zero_fun]
  | insert i s hi ih =>
    have := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    convert this using 1
    funext P
    simp [Finset.sum_insert hi]

private def carry (P : S.C) (x : S.C → ℂ) (f : ℂ → ℂ) (e : S.C → ℂ) : S.C → ℂ :=
  open Classical in fun R => if R ∈ S.loc P '' (chartAt ℂ P).target then f (x R) * e R else 0

private lemma support_carry {P : S.C} {x : S.C → ℂ}
    (hx : ∀ z ∈ (chartAt ℂ P).target, x (S.loc P z) = z) (f : ℂ → ℂ) (e : S.C → ℂ) :
    Function.support (carry P x f e) ⊆ S.loc P '' tsupport f := by
  intro R hR
  simp only [carry, Function.mem_support] at hR
  split_ifs at hR with h
  · obtain ⟨z, hz, rfl⟩ := h
    refine ⟨z, subset_tsupport _ fun h0 => hR ?_, rfl⟩
    rw [hx z hz, h0, zero_mul]
  · exact absurd rfl hR

private lemma isCompact_image_loc {P : S.C} {K : Set ℂ} (hK : IsCompact K)
    (hs : K ⊆ (chartAt ℂ P).target) : IsCompact (S.loc P '' K) :=
  hK.image_of_continuousOn ((S.param_loc P).cont.mono hs)

private lemma carry_near {P : S.C} {x : S.C → ℂ}
    (hx : ∀ z ∈ (chartAt ℂ P).target, x (S.loc P z) = z) {f : ℂ → ℂ}
    (hc : IsCompact (tsupport f)) (hs : tsupport f ⊆ (chartAt ℂ P).target) (e : S.C → ℂ)
    (R : S.C) :
    (R ∈ S.loc P '' (chartAt ℂ P).target → carry P x f e =ᶠ[𝓝 R] fun Q => f (x Q) * e Q) ∧
    (R ∉ S.loc P '' (chartAt ℂ P).target → carry P x f e =ᶠ[𝓝 R] fun _ => 0) := by
  refine ⟨fun hR => ?_, fun hR => ?_⟩
  · exact eventually_of_mem ((S.param_loc P).isOpen_image.mem_nhds hR) fun Q hQ => by simp [carry, hQ]
  · have hK := isCompact_image_loc hc hs
    have hRK : R ∉ S.loc P '' tsupport f := fun h => hR (image_mono hs h)
    refine eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hRK) fun Q hQ => ?_
    by_contra h0
    exact hQ (support_carry hx f e h0)

private lemma carry_smooth {P : S.C} {x : S.C → ℂ}
    (hx : ∀ z ∈ (chartAt ℂ P).target, x (S.loc P z) = z ∧ S.HolAt 0 x (S.loc P z)) {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : IsCompact (tsupport f)) (hs : tsupport f ⊆ (chartAt ℂ P).target)
    {p q : ℤ} {e : S.C → ℂ} (he : ∀ R ∈ S.loc P '' (chartAt ℂ P).target, S.SmoothAt p q e R) :
    S.IsSmoothEverywhere p q (carry P x f e) := by
  intro R
  have hx1 : ∀ z ∈ (chartAt ℂ P).target, x (S.loc P z) = z := fun z hz => (hx z hz).1
  by_cases hR : R ∈ S.loc P '' (chartAt ℂ P).target
  · refine Surf.SmoothAt.congr ?_ ((carry_near hx1 hc hs e R).1 hR).symm
    refine Surf.SmoothAt.fun_mul (Surf.smoothAt_of_surfaceContDiffAt ?_) (he R hR)
    refine eventually_of_mem ((S.param_loc P).isOpen_image.mem_nhds hR) fun Q hQ n => ?_
    obtain ⟨z, hz, rfl⟩ := hQ
    exact Surf.SurfaceContDiffAt.comp (contDiff_infty.1 hf n).contDiffAt (((hx z hz).2.smoothAt).surfaceContDiffAt_of_smoothAt n)
  · exact Surf.SmoothAt.zero.congr ((carry_near hx1 hc hs e R).2 hR).symm

private lemma exists_coord (P : S.C) : ∃ x : S.C → ℂ, ∀ z ∈ (chartAt ℂ P).target,
    x (S.loc P z) = z ∧ S.HolAt 0 x (S.loc P z) ∧ S.del 0 x (S.loc P z) * S.jac (S.loc P) z = 1 :=
  (S.param_loc P).exists_coord

private lemma delBar_comp_mul_del_chart {P : S.C} {x : S.C → ℂ}
    (hx : ∀ z ∈ (chartAt ℂ P).target, x (S.loc P z) = z ∧ S.HolAt 0 x (S.loc P z)) {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : IsCompact (tsupport f)) (hs : tsupport f ⊆ (chartAt ℂ P).target)
    {z : ℂ} (hz : z ∈ (chartAt ℂ P).target) :
    S.delBar₂ 1 (carry P x f (S.del 0 x)) (S.loc P z) =
      dzBar f z * conj (S.del 0 x (S.loc P z)) * S.del 0 x (S.loc P z) := by
  obtain ⟨hxz, hh⟩ := hx z hz
  rw [Surf.delBar_congr₂ ((carry_near (fun w hw => (hx w hw).1) hc hs _ _).1 (mem_image_of_mem _ hz))]
  have h := Surf.delBar_mul₂ (p := 0) (p' := 1) (a := fun R => f (x R)) (b := S.del 0 x)
    (Surf.SurfaceContDiffAt.comp (contDiff_infty.1 hf 1).contDiffAt (hh.smoothAt.surfaceContDiffAt_of_smoothAt 1))
    (hh.del.smoothAt.surfaceContDiffAt_of_smoothAt 1)
  rw [zero_add] at h
  rw [h, Surf.delBar_comp ((hf.differentiable (by simp)).differentiableAt) hh, hh.del.delBar_eq_zero_of_holAt,
    hxz]
  ring

private lemma del_carry {P : S.C} {x : S.C → ℂ}
    (hx : ∀ z ∈ (chartAt ℂ P).target, x (S.loc P z) = z ∧ S.HolAt 0 x (S.loc P z)) {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : IsCompact (tsupport f)) (hs : tsupport f ⊆ (chartAt ℂ P).target)
    {z : ℂ} (hz : z ∈ (chartAt ℂ P).target) :
    S.del 1 (carry P x f fun R => conj (S.del 0 x R)) (S.loc P z) =
      dz f z * S.del 0 x (S.loc P z) * conj (S.del 0 x (S.loc P z)) := by
  obtain ⟨hxz, hh⟩ := hx z hz
  rw [Surf.del_congr ((carry_near (fun w hw => (hx w hw).1) hc hs _ _).1 (mem_image_of_mem _ hz))]
  have h := Surf.del_mul (q := 0) (q' := 1) (a := fun R => f (x R))
    (b := fun R => conj (S.del 0 x R))
    (Surf.SurfaceContDiffAt.comp (contDiff_infty.1 hf 1).contDiffAt (hh.smoothAt.surfaceContDiffAt_of_smoothAt 1))
    ((hh.del.smoothAt.conj).surfaceContDiffAt_of_smoothAt 1)
  rw [zero_add] at h
  rw [h, Surf.del_comp ((hf.differentiable (by simp)).differentiableAt) hh, Surf.del_conj,
    hh.del.delBar_eq_zero_of_holAt, hxz]
  simp

private lemma carry_off {P : S.C} {x : S.C → ℂ}
    (hx : ∀ z ∈ (chartAt ℂ P).target, x (S.loc P z) = z) {f : ℂ → ℂ}
    (hc : IsCompact (tsupport f)) (hs : tsupport f ⊆ (chartAt ℂ P).target) (e : S.C → ℂ)
    {R : S.C} (hR : R ∉ S.loc P '' (chartAt ℂ P).target) :
    S.delBar₂ 1 (carry P x f e) R = 0 ∧ S.del 1 (carry P x f e) R = 0 := by
  have h := (carry_near hx hc hs e R).2 hR
  rw [Surf.delBar_congr₂ h, Surf.del_congr h]
  exact ⟨delBar_zero_apply 1 R, del_zero_fun 1 R⟩

private lemma local_exact (hD : Divergence) (P : S.C) : ∃ O : Set S.C, IsOpen O ∧ P ∈ O ∧
    ∀ μ, S.IsSmoothEverywhere 1 1 μ → tsupport μ ⊆ O → S.int μ = 0 → IsExact S μ := by
  have hψ : S.Param (S.loc P) (chartAt ℂ P).target := S.param_loc P
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hψ.isOpen (S.pt P) (S.pt_mem P)
  set U := (chartAt ℂ P).target with hU
  set c := S.pt P with hc
  set Sq : Set ℂ := {z | |(z - c).re| < ε / 2 ∧ |(z - c).im| < ε / 2} with hSq
  have hSqball : Sq ⊆ ball c ε := fun z hz => by
    rw [mem_ball, dist_eq_norm]
    have := Complex.norm_le_abs_re_add_abs_im (z - c)
    linarith [hz.1, hz.2]
  have hSqU : Sq ⊆ U := hSqball.trans hball
  have hSqopen : IsOpen Sq := by
    show IsOpen ({z : ℂ | |(z - c).re| < ε / 2} ∩ {z : ℂ | |(z - c).im| < ε / 2})
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
  refine ⟨S.loc P '' Sq, (hψ.mono hSqopen hSqU).isOpen_image,
    ⟨c, by simp [hSq, hε], S.loc_pt P⟩, ?_⟩
  intro μ hμ hsupp hint
  obtain ⟨x, hx⟩ := exists_coord P
  have hx2 : ∀ z ∈ U, x (S.loc P z) = z ∧ S.HolAt 0 x (S.loc P z) := fun z hz =>
    ⟨(hx z hz).1, (hx z hz).2.1⟩
  classical
  set f : ℂ → ℂ := fun z => if z ∈ U then S.pull 1 1 μ (S.loc P) z else 0 with hfdef
  have hsrc : tsupport μ ⊆ (chartAt ℂ P).source := hsupp.trans
    (image_subset_iff.2 fun z hz => (chartAt ℂ P).map_target (hSqU hz))
  have hKc : IsCompact (chartAt ℂ P '' tsupport μ) :=
    (isClosed_tsupport μ).isCompact.image_of_continuousOn ((chartAt ℂ P).continuousOn.mono hsrc)
  have hKSq : chartAt ℂ P '' tsupport μ ⊆ Sq := by
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hsupp hQ
    rw [show chartAt ℂ P (S.loc P z) = z from (chartAt ℂ P).right_inv (hSqU hz)]
    exact hz
  have hfK : Function.support f ⊆ chartAt ℂ P '' tsupport μ := by
    intro z hz
    simp only [hfdef, Function.mem_support] at hz
    split_ifs at hz with hzU
    · refine ⟨S.loc P z, subset_tsupport _ fun h0 => hz (by simp [Surf.pull, h0]), ?_⟩
      exact (chartAt ℂ P).right_inv hzU
    · exact absurd rfl hz
  have htf : tsupport f ⊆ Sq := (closure_minimal hfK hKc.isClosed).trans hKSq
  have hf : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · have e : f =ᶠ[𝓝 z] S.pull 1 1 μ (S.loc P) :=
        eventually_of_mem (hψ.isOpen.mem_nhds hz) fun w hw => by simp [hfdef, hw]
      exact ((hψ.smoothAt_iff hz).1 (hμ _)).self_of_nhds.congr_of_eventuallyEq e
    · have : z ∉ tsupport f := fun h => hz (hSqU (htf h))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 this)
  have hμ0 : ∀ Q ∉ S.loc P '' U, μ Q = 0 := fun Q hQ => by
    by_contra h0
    exact hQ (image_mono hSqU (hsupp (subset_tsupport _ h0)))
  have hint' : ∫ z, f z = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz => by simp [hfdef, hz],
      setIntegral_congr_fun (g := S.pull 1 1 μ (S.loc P)) hψ.isOpen.measurableSet fun z hz => by simp [hfdef, hz],
      ← hψ.int_eq hμ0, hint]
  obtain ⟨a, b, ha, hb, hab, hfab⟩ := hD c (ε / 2) f hf htf hint'
  have hcpt : ∀ g : ℂ → ℂ, tsupport g ⊆ Sq → IsCompact (tsupport g) := fun g hg =>
    (isCompact_closedBall c ε).of_isClosed_subset (isClosed_tsupport g)
      (hg.trans (hSqball.trans ball_subset_closedBall))
  have hta : tsupport a ⊆ Sq := subset_union_left.trans hab
  have htb : tsupport b ⊆ Sq := subset_union_right.trans hab
  refine ⟨carry P x a (S.del 0 x), carry P x b fun R => conj (S.del 0 x R),
    carry_smooth hx2 ha (hcpt a hta) (hta.trans hSqU) ?_,
    carry_smooth hx2 hb (hcpt b htb) (htb.trans hSqU) ?_, funext fun Q => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hx2 z hz).2.del.smoothAt
  · rintro _ ⟨z, hz, rfl⟩
    exact (hx2 z hz).2.del.smoothAt.conj
  by_cases hQ : Q ∈ S.loc P '' U
  · obtain ⟨z, hz, rfl⟩ := hQ
    rw [Pi.add_apply, delBar_comp_mul_del_chart hx2 ha (hcpt a hta) (hta.trans hSqU) hz,
      del_carry hx2 hb (hcpt b htb) (htb.trans hSqU) hz]
    have h1 := (hx z hz).2.2
    have h2 : conj (S.del 0 x (S.loc P z)) * conj (S.jac (S.loc P) z) = 1 := by
      rw [← map_mul, h1, map_one]
    have hfz : f z = μ (S.loc P z) * S.jac (S.loc P) z * conj (S.jac (S.loc P) z) := by
      simp [hfdef, hz, Surf.pull]
    have := hfab z
    rw [hfz] at this
    linear_combination (-(μ (S.loc P z)) * conj (S.del 0 x (S.loc P z)) *
      conj (S.jac (S.loc P) z)) * h1 - μ (S.loc P z) * h2 +
      S.del 0 x (S.loc P z) * conj (S.del 0 x (S.loc P z)) * this
  · rw [Pi.add_apply, hμ0 Q hQ,
      (carry_off (fun w hw => (hx w hw).1) (hcpt a hta) (hta.trans hSqU) _ hQ).1,
      (carry_off (fun w hw => (hx w hw).1) (hcpt b htb) (htb.trans hSqU) _ hQ).2, add_zero]

private lemma exists_bump_form {V : Set S.C} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ μ, S.IsSmoothEverywhere 1 1 μ ∧ tsupport μ ⊆ V ∧ S.int μ = 1 := by
  obtain ⟨P, hP⟩ := hne
  have hψ : S.Param (S.loc P) (chartAt ℂ P).target := S.param_loc P
  obtain ⟨x, hx⟩ := exists_coord P
  have hx2 : ∀ z ∈ (chartAt ℂ P).target, x (S.loc P z) = z ∧ S.HolAt 0 x (S.loc P z) :=
    fun z hz => ⟨(hx z hz).1, (hx z hz).2.1⟩
  have hpre : S.loc P ⁻¹' V ∩ (chartAt ℂ P).target ∈ 𝓝 (S.pt P) := by
    refine inter_mem ?_ (hψ.isOpen.mem_nhds (S.pt_mem P))
    rw [← Filter.mem_map, S.map_loc_nhds P]
    exact hV.mem_nhds hP
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  let φ : ContDiffBump (S.pt P) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set g : ℂ → ℂ := fun z => (φ.normed volume z : ℂ) with hgdef
  have hg : ContDiff ℝ ∞ g := ofRealCLM.contDiff.comp φ.contDiff_normed
  have hgs : tsupport g ⊆ closedBall (S.pt P) (ε / 2) := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    have : φ.normed volume z ≠ 0 := fun h0 => hz (by simp [hgdef, h0])
    have hz' : z ∈ Function.support (φ.normed volume) := this
    rw [φ.support_normed_eq] at hz'
    exact ball_subset_closedBall hz'
  have hgb : tsupport g ⊆ ball (S.pt P) ε := hgs.trans (closedBall_subset_ball (by linarith))
  have hgc : IsCompact (tsupport g) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport g) hgs
  have hgU : tsupport g ⊆ (chartAt ℂ P).target := fun z hz => (hball (hgb hz)).2
  refine ⟨carry P x g fun R => S.del 0 x R * conj (S.del 0 x R), ?_, ?_, ?_⟩
  · refine carry_smooth hx2 hg hgc hgU ?_
    rintro _ ⟨z, hz, rfl⟩
    have h := (hx2 z hz).2.del.smoothAt.mul (hx2 z hz).2.del.smoothAt.conj
    rwa [add_zero, zero_add] at h
  · refine closure_minimal ((support_carry (fun z hz => (hx z hz).1) g _).trans ?_)
      (isCompact_image_loc hgc hgU).isClosed |>.trans ?_
    · exact subset_rfl
    · rintro _ ⟨z, hz, rfl⟩
      exact (hball (hgb hz)).1
  · have h0 : ∀ R ∉ S.loc P '' (chartAt ℂ P).target,
        carry P x g (fun R => S.del 0 x R * conj (S.del 0 x R)) R = 0 := fun R hR => by
      simp [carry, hR]
    rw [hψ.int_eq h0, setIntegral_congr_fun (g := g) hψ.isOpen.measurableSet fun z hz => ?_,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_]
    · simp only [hgdef]
      rw [integral_complex_ofReal, φ.integral_normed, ofReal_one]
    · exact image_eq_zero_of_notMem_tsupport fun h => hz (hgU h)
    · obtain ⟨h1, -, h3⟩ := hx z hz
      have h4 : conj (S.del 0 x (S.loc P z)) * conj (S.jac (S.loc P) z) = 1 := by
        rw [← map_mul, h3, map_one]
      simp only [Surf.pull, carry, mem_image_of_mem _ hz, ↓reduceIte, h1, zpow_one]
      linear_combination (g z * S.del 0 x (S.loc P z) * S.jac (S.loc P) z) * h4 + g z * h3

private lemma exists_base {O : S.C → Set S.C}
    (hO : ∀ P, IsOpen (O P) ∧ P ∈ O P ∧
      ∀ μ, S.IsSmoothEverywhere 1 1 μ → tsupport μ ⊆ O P → S.int μ = 0 → IsExact S μ) :
    ∃ β, S.IsSmoothEverywhere 1 1 β ∧
      ∀ P μ, S.IsSmoothEverywhere 1 1 μ → tsupport μ ⊆ O P → S.int μ = 1 → IsExact S (μ - β) := by
  obtain ⟨P₀⟩ := (inferInstance : Nonempty S.C)
  obtain ⟨β, hβ, hβs, hβi⟩ := exists_bump_form (hO P₀).1 ⟨P₀, (hO P₀).2.1⟩
  have hsub : ∀ {P : S.C} {μ ρ : S.C → ℂ}, S.IsSmoothEverywhere 1 1 μ → S.IsSmoothEverywhere 1 1 ρ → tsupport μ ⊆ O P →
      tsupport ρ ⊆ O P → S.int μ = 1 → S.int ρ = 1 → IsExact S (μ - ρ) := by
    intro P μ ρ hμ hρ hμs hρs hμi hρi
    refine (hO P).2.2 _ (fun Q => (hμ Q).sub (hρ Q))
      ((tsupport_sub μ ρ).trans (union_subset hμs hρs)) ?_
    rw [show μ - ρ = fun Q => μ Q - ρ Q from rfl,
      Surf.int_sub (Surf.areaIntegrable_of_surfaceContDiffAt fun Q => (hμ Q).surfaceContDiffAt_of_smoothAt 0)
        (Surf.areaIntegrable_of_surfaceContDiffAt fun Q => (hρ Q).surfaceContDiffAt_of_smoothAt 0), hμi, hρi, sub_self]
  set G := {P | ∀ μ, S.IsSmoothEverywhere 1 1 μ → tsupport μ ⊆ O P → S.int μ = 1 → IsExact S (μ - β)} with hG
  have key : ∀ P P', (O P ∩ O P').Nonempty → P ∈ G → P' ∈ G := by
    intro P P' hne hP μ hμ hμs hμi
    obtain ⟨ρ, hρ, hρs, hρi⟩ := exists_bump_form ((hO P).1.inter (hO P').1) hne
    have h1 := hsub hμ hρ hμs (hρs.trans inter_subset_right) hμi hρi
    have h2 := hP ρ hρ (hρs.trans inter_subset_left) hρi
    convert h1.add h2 using 1
    abel
  have hG0 : P₀ ∈ G := fun μ hμ hμs hμi => hsub hμ hβ hμs hβs hμi hβi
  have hopen : IsOpen G := isOpen_iff_forall_mem_open.2 fun P hP =>
    ⟨O P, fun P' hP' => key P P' ⟨P', hP', (hO P').2.1⟩ hP, (hO P).1, (hO P).2.1⟩
  have hclosed : IsClosed G := isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun P hP =>
    ⟨O P, fun P' hP' hG' => hP (key P' P ⟨P', (hO P').2.1, hP'⟩ hG'), (hO P).1, (hO P).2.1⟩)
  have hall : G = univ := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨P₀, hG0⟩)
  exact ⟨β, hβ, fun P => Set.eq_univ_iff_forall.1 hall P⟩

theorem Abel.topExact_proof [UptoEnergy] : Divergence → TopExact := by
  intro hD S ν hν h0
  choose O hO using fun P : S.C => local_exact hD P
  obtain ⟨β, -, hβG⟩ := exists_base hO
  obtain ⟨T, χ, hχs, -, hχ1, hχO⟩ :=
    S.exists_partition O fun P => (hO P).1.mem_nhds (hO P).2.1
  choose μ hμ using fun R => exists_bump_form (hO R).1 ⟨R, (hO R).2.1⟩
  have hsm : ∀ R, S.IsSmoothEverywhere 1 1 fun Q => (χ R Q : ℂ) * ν Q := fun R Q => (hχs R Q).fun_mul (hν Q)
  have hint : ∀ {h : S.C → ℂ}, S.IsSmoothEverywhere 1 1 h → S.AreaIntegrable h := fun h =>
    Surf.areaIntegrable_of_surfaceContDiffAt fun Q => (h Q).surfaceContDiffAt_of_smoothAt 0
  set c : S.C → ℂ := fun R => S.int fun Q => (χ R Q : ℂ) * ν Q with hc
  have exists_opens_agree_mem : ∀ R ∈ T, IsExact S fun Q => (χ R Q : ℂ) * ν Q - c R * β Q := by
    intro R _
    obtain ⟨hμs, hμt, hμi⟩ := hμ R
    have hts : tsupport (fun Q => (χ R Q : ℂ) * ν Q) ⊆ O R :=
      (tsupport_mul_subset_left.trans (tsupport_comp_subset ofReal_zero (χ R))).trans (hχO R)
    have e1 : IsExact S fun Q => (χ R Q : ℂ) * ν Q - c R * μ R Q := by
      refine (hO R).2.2 _ (fun Q => (hsm R Q).sub ((hμs Q).const_mul _)) ?_ ?_
      · exact (tsupport_sub _ _).trans (union_subset hts (tsupport_mul_subset_right.trans hμt))
      · rw [Surf.int_sub (hint (hsm R)) (hint fun Q => (hμs Q).const_mul _), Surf.int_const_mul,
          hμi, mul_one, sub_self]
    have e2 := (hβG R (μ R) hμs hμt hμi).const_mul (c R)
    convert e1.add e2 using 1
    funext Q
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hν' : (fun Q => ∑ R ∈ T, (χ R Q : ℂ) * ν Q) = ν := funext fun Q => by
    rw [← Finset.sum_mul, ← ofReal_sum, hχ1, ofReal_one, one_mul]
  have hsum : ∑ R ∈ T, c R = 0 := by
    calc ∑ R ∈ T, c R = S.int fun Q => ∑ R ∈ T, (χ R Q : ℂ) * ν Q :=
          (Surf.int_sum T (fun R Q => (χ R Q : ℂ) * ν Q) fun R _ => hint (hsm R)).symm
      _ = 0 := by rw [hν', h0]
  obtain ⟨a, b, ha, hb, e⟩ := isExact_sum T _ exists_opens_agree_mem
  refine ⟨a, b, ha, hb, ?_⟩
  rw [← e]
  funext Q
  show ν Q = ∑ R ∈ T, ((χ R Q : ℂ) * ν Q - c R * β Q)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum, ← ofReal_sum, hχ1]
  simp

end AbcNumberFields.Torelli
