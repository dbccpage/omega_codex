import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.VirtualRestriction.PrincipalIdealValues
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical Pointwise ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InvariantMultiplierVirtual
open ArtinGaloisProofs.HeckeCharacterOfForm

section inf
variable {K : Type} [Field K] [NumberField K]

def wt (w : InfinitePlace K) : ℝ := 2 * (Fintype.equivFin (InfinitePlace K) w : ℕ) + 1

def phase (w : InfinitePlace K) (z : ℂ) : ℂ := if w.IsComplex then z / (‖z‖ : ℂ) else 1

def ArchimedeanTestValue (V : InfinitePlace K → ℂ) : ℂ := ∏ w, exp ((wt w * Real.log ‖V w‖ : ℝ) * I) * phase w (V w)

theorem Xi_mul {V W : InfinitePlace K → ℂ} (hV : ∀ w, V w ≠ 0) (hW : ∀ w, W w ≠ 0) :
    ArchimedeanTestValue (fun w => V w * W w) = ArchimedeanTestValue V * ArchimedeanTestValue W := by
  rw [ArchimedeanTestValue, ArchimedeanTestValue, ArchimedeanTestValue, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : phase w (V w * W w) = phase w (V w) * phase w (W w) := by
    by_cases h : w.IsComplex
    · simp only [phase, if_pos h, norm_mul, ofReal_mul]; rw [mul_div_mul_comm]
    · simp [phase, if_neg h]
  rw [e, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hV w)) (norm_ne_zero_iff.2 (hW w)), mul_mul_mul_comm,
    ← Complex.exp_add]
  push_cast
  ring_nf

theorem Xi_norm {V : InfinitePlace K → ℂ} (hV : ∀ w, V w ≠ 0) : ‖ArchimedeanTestValue V‖ = 1 := by
  rw [ArchimedeanTestValue, norm_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, phase]
  split_ifs
  · simp [norm_ne_zero_iff.2 (hV w)]
  · exact norm_one

theorem Xi_cont {V : InfinitePlace K → ℂ} (hV : ∀ w, V w ≠ 0) : ContinuousAt (ArchimedeanTestValue (K := K)) V := by
  refine tendsto_finsetProd _ fun w _ => ?_
  have a : ContinuousAt (fun W : InfinitePlace K → ℂ => W w) V := (continuous_apply w).continuousAt
  have n : ContinuousAt (fun W : InfinitePlace K → ℂ => ‖W w‖) V := a.norm
  have e : ContinuousAt (fun W : InfinitePlace K → ℂ => exp ((wt w * Real.log ‖W w‖ : ℝ) * I)) V :=
    Complex.continuous_exp.continuousAt.comp
      (((continuous_ofReal.continuousAt.comp ((n.log (norm_ne_zero_iff.2 (hV w))).const_mul _))).mul continuousAt_const)
  have p : ContinuousAt (fun W : InfinitePlace K → ℂ => phase w (W w)) V := by
    by_cases h : w.IsComplex
    · simp only [phase, if_pos h]
      exact a.div (continuous_ofReal.continuousAt.comp n) (by simpa using hV w)
    · simp only [phase, if_neg h]
      exact continuousAt_const
  exact e.mul p

def emb (Y : InfiniteAdeleRing K) (w : InfinitePlace K) : ℂ := InfinitePlace.Completion.extensionEmbedding w (Y w)

theorem emb_cont : Continuous (emb (K := K)) :=
  continuous_pi fun w => (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp (continuous_apply w)

theorem emb_ne (Y : (InfiniteAdeleRing K)ˣ) (w : InfinitePlace K) : emb Y.val w ≠ 0 := by
  have h : Y.val w * (Y⁻¹).val w = 1 := congrFun Y.mul_inv w
  have := congrArg (InfinitePlace.Completion.extensionEmbedding w) h
  rw [map_mul, map_one] at this
  exact left_ne_zero_of_mul_eq_one this

theorem emb_atInf (y : Kˣ) : emb (atInf y).val = fun w => w.embedding y := by
  funext w
  exact InfinitePlace.Completion.extensionEmbedding_coe w _

def XiU : (InfiniteAdeleRing K)ˣ →* Circle where
  toFun Y := ⟨ArchimedeanTestValue (emb Y.val), mem_sphere_zero_iff_norm.2 (Xi_norm (emb_ne Y))⟩
  map_one' := Circle.ext (by
    show ArchimedeanTestValue (emb (1 : InfiniteAdeleRing K)) = 1
    refine Finset.prod_eq_one fun w _ => ?_
    have : emb (1 : InfiniteAdeleRing K) w = 1 := map_one _
    simp [this, phase])
  map_mul' Y Z := Circle.ext (by
    show ArchimedeanTestValue (emb (Y.val * Z.val)) = ArchimedeanTestValue (emb Y.val) * ArchimedeanTestValue (emb Z.val)
    rw [← Xi_mul (emb_ne Y) (emb_ne Z)]
    exact congrArg ArchimedeanTestValue (funext fun w => map_mul _ _ _))

theorem XiU_cont : Continuous (XiU (K := K)) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_iff_continuousAt.2 fun Y =>
    (Xi_cont (emb_ne Y)).comp (f := fun Y : (InfiniteAdeleRing K)ˣ => emb Y.val) (emb_cont.comp Units.continuous_val).continuousAt

theorem near_one (χ : (InfiniteAdeleRing K)ˣ →* Circle) (hc : Continuous χ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∀ y : Kˣ, (∀ w : InfinitePlace K, ‖w.embedding y - 1‖ < η) → ‖(χ (atInf y) : ℂ) - 1‖ < δ := by
  have hc' : Continuous fun Y => (χ Y : ℂ) := continuous_subtype_val.comp hc
  have hN : (fun Y => (χ Y : ℂ)) ⁻¹' Metric.ball 1 δ ∈ 𝓝 1 :=
    hc'.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (1 : ℂ) hδ)
  rw [Units.isInducing_embedProduct.nhds_eq_comap, mem_comap] at hN
  obtain ⟨t, ht, hs⟩ := hN
  rw [map_one, Prod.one_eq_mk, nhds_prod_eq, mem_prod_iff] at ht
  obtain ⟨A, hA, B, hB, hAB⟩ := ht
  have hN' : A ∩ MulOpposite.op ⁻¹' B ∈ 𝓝 (1 : InfiniteAdeleRing K) :=
    inter_mem hA (MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hB)
  replace hN' : A ∩ MulOpposite.op ⁻¹' B ∈ 𝓝 (fun w : InfinitePlace K => (1 : w.Completion)) := hN'
  obtain ⟨J, hJ, T, hT, hTs⟩ := Filter.mem_pi.1 (nhds_pi.ge hN')
  have hr : ∀ w : InfinitePlace K, ∃ r > (0 : ℝ), ∀ z : w.Completion,
      ‖InfinitePlace.Completion.extensionEmbedding w z - 1‖ < r → z ∈ T w := by
    intro w
    obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 (hT w)
    refine ⟨r, r0, fun z hz => hr ?_⟩
    show z ∈ Metric.ball (1 : w.Completion) r
    rw [Metric.mem_ball, ← (InfinitePlace.Completion.isometry_extensionEmbedding w).dist_eq, map_one, dist_eq_norm]
    exact hz
  choose r r0 hr using hr
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ > (0 : ℝ), ∀ w, ρ ≤ r w :=
    ⟨Finset.univ.inf' Finset.univ_nonempty r, (Finset.lt_inf'_iff _).2 fun w _ => r0 w,
      fun w => Finset.inf'_le _ (Finset.mem_univ w)⟩
  refine ⟨min (ρ / 2) (1 / 2), by positivity, fun y hy => ?_⟩
  have m1 : (atInf y).val ∈ A ∩ MulOpposite.op ⁻¹' B := hTs fun w _ => hr w _ (by
    rw [show InfinitePlace.Completion.extensionEmbedding w ((atInf y).val w) = _ from congrFun (emb_atInf y) w]
    linarith [hy w, hρ w, min_le_left (ρ / 2) (1 / 2)])
  have m2 : ((atInf y)⁻¹).val ∈ A ∩ MulOpposite.op ⁻¹' B := hTs fun w _ => hr w _ (by
    rw [← map_inv, show InfinitePlace.Completion.extensionEmbedding w ((atInf y⁻¹).val w) = _ from congrFun (emb_atInf y⁻¹) w]
    show ‖w.embedding ((y⁻¹ : Kˣ) : K) - 1‖ < _
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    set z := w.embedding (y : K)
    have hz : 1 / 2 ≤ ‖z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, norm_sub_rev] at this
      linarith [hy w, min_le_right (ρ / 2) (1 / 2)]
    have z0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; linarith
    rw [show z⁻¹ - 1 = -(z - 1) / z by field_simp; ring, norm_div, norm_neg, div_lt_iff₀ (by linarith)]
    have : ‖z - 1‖ < ρ / 2 := (hy w).trans_le (min_le_left _ _)
    nlinarith [hρ w, r0 w])
  have := hs (show Units.embedProduct _ (atInf y) ∈ t from hAB ⟨m1.1, m2.2⟩)
  rwa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at this

end inf

section above
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

def prodAt (ι : K →+* ℂ) (T : (M →+* ℂ) → ℂ) : ℂ :=
  ∏ s ∈ Finset.univ.filter (fun s : M →+* ℂ => s.comp (algebraMap K M) = ι), T s

theorem norm_emb (ι : K →+* ℂ) (x : M) : ι (Algebra.norm K x) = prodAt (K := K) ι (fun s => s x) := by
  let _ : Algebra K ℂ := ι.toAlgebra
  refine (Algebra.norm_eq_prod_embeddings K ℂ x).trans ?_
  refine Finset.prod_bij (fun s _ => s.toRingHom) ?_ ?_ ?_ ?_
  · intro s _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact RingHom.ext s.commutes
  · intro a _ b _ h; exact AlgHom.ext fun z => RingHom.congr_fun h z
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨{ b with commutes' := fun z => RingHom.congr_fun hb z }, Finset.mem_univ _, RingHom.ext fun _ => rfl⟩
  · intro s _; rfl

theorem prodAt_ne (ι : K →+* ℂ) {T : (M →+* ℂ) → ℂ} (h : ∀ s, T s ≠ 0) : prodAt (K := K) ι T ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun s _ => h s

theorem prodAt_cont (ι : K →+* ℂ) : Continuous (prodAt (K := K) (M := M) ι) :=
  continuous_finsetProd _ fun s _ => continuous_apply s

end above

section dense
variable {M : Type} [Field M] [NumberField M]

theorem approx {T : (M →+* ℂ) → ℂ} (hT : ∀ s, T (ComplexEmbedding.conjugate s) = conj (T s))
    {U : Set ((M →+* ℂ) → ℂ)} (hU : U ∈ 𝓝 T) : ∃ x : M, (fun s : M →+* ℂ => s x) ∈ U := by
  let L : InfiniteAdeleRing M → (M →+* ℂ) → ℂ := fun Y s =>
    if (InfinitePlace.mk s).embedding = s then emb Y (InfinitePlace.mk s) else conj (emb Y (InfinitePlace.mk s))
  have Lc : Continuous L := by
    refine continuous_pi fun s => ?_
    have c := (continuous_apply (InfinitePlace.mk s)).comp (emb_cont (K := M))
    by_cases h : (InfinitePlace.mk s).embedding = s
    · simp only [L, if_pos h]; exact c
    · simp only [L, if_neg h]; exact continuous_conj.comp c
  have La : ∀ x : M, L (algebraMap M (InfiniteAdeleRing M) x) = fun s => s x := by
    intro x; funext s
    have e : emb (algebraMap M (InfiniteAdeleRing M) x) (InfinitePlace.mk s) = (InfinitePlace.mk s).embedding x :=
      InfinitePlace.Completion.extensionEmbedding_coe _ _
    by_cases h : (InfinitePlace.mk s).embedding = s
    · simp only [L, if_pos h, e]; rw [h]
    · simp only [L, if_neg h, e]
      rcases InfinitePlace.embedding_mk_eq s with h' | h'
      · exact absurd h' h
      · rw [h', ComplexEmbedding.conjugate_coe_eq, Complex.conj_conj]
  have ht : ∀ w : InfinitePlace M, ∃ z : w.Completion, InfinitePlace.Completion.extensionEmbedding w z = T w.embedding := by
    intro w
    by_cases hw : w.IsComplex
    · exact InfinitePlace.Completion.surjective_extensionEmbedding_of_isComplex hw _
    · have hr : w.IsReal := InfinitePlace.not_isComplex_iff_isReal.1 hw
      have hre : conj (T w.embedding) = T w.embedding := by
        rw [← hT, ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hr)]
      obtain ⟨z, hz⟩ := (InfinitePlace.Completion.ringEquivRealOfIsReal hr).surjective (T w.embedding).re
      refine ⟨z, ?_⟩
      rw [← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hr, ← Complex.conj_eq_iff_re.1 hre]
      exact congrArg _ hz
  choose t ht using ht
  have Lt : L t = T := by
    funext s
    have e : emb t (InfinitePlace.mk s) = T (InfinitePlace.mk s).embedding := ht _
    by_cases h : (InfinitePlace.mk s).embedding = s
    · simp only [L, if_pos h, e]; rw [h]
    · simp only [L, if_neg h, e]
      rcases InfinitePlace.embedding_mk_eq s with h' | h'
      · exact absurd h' h
      · rw [h', hT, Complex.conj_conj]
  obtain ⟨O, hO, Oo, Ot⟩ := mem_nhds_iff.1 (Lc.continuousAt.preimage_mem_nhds (Lt.symm ▸ hU))
  obtain ⟨x, hx⟩ := (InfiniteAdeleRing.denseRange_algebraMap M).exists_mem_open Oo ⟨t, Ot⟩
  exact ⟨x, La x ▸ hO hx⟩

theorem vanish (G : Mˣ →* Circle)
    (hc : ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ y : Mˣ, (∀ s : M →+* ℂ, ‖s y - 1‖ < ε) → ‖(G y : ℂ) - 1‖ < δ)
    {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hG : ∀ y : Mˣ, ∀ y₀ : 𝓞 M, (y₀ : M) = y → (m : 𝓞 M) ∣ y₀ - 1 → G y ^ N = 1) :
    ∀ x : Mˣ, (∀ s : M →+* ℂ, ‖s x - 1‖ < 1 / 2) → G x = 1 := by
  have hP : ∀ (j : ℕ) (z : ℂ), ‖z‖ = 1 → ‖z ^ j - 1‖ ≤ j * ‖z - 1‖ := by
    intro j z hz
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show z ^ (j + 1) - 1 = z * (z ^ j - 1) + (z - 1) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hz, one_mul]; push_cast; linarith
  have all : ∀ x : Mˣ, G x ^ N = 1 := by
    intro x
    obtain ⟨⟨b, ⟨d, hd⟩⟩, hbd⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 M) (nonZeroDivisors ℤ)) (x : M)
    obtain ⟨d', hd', rfl⟩ := hd
    have d0 : (d' : M) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hd')
    replace hbd : (x : M) * (d' : M) = (b : M) := by simpa using hbd
    refine Circle.ext (eq_of_sub_eq_zero (norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun δ hδ => ?_)))
    obtain ⟨ε, ε0, hε⟩ := hc (δ / (N + 1)) (by positivity)
    have lim : ∀ᶠ j : ℕ in atTop, ∀ s : M →+* ℂ, 1 + (m * j * s b) ≠ 0 ∧ 1 + (m * j * (d' : ℂ)) ≠ 0 ∧
        ‖((d' : ℂ) - s b) / ((1 + m * j * (d' : ℂ)) * s b)‖ < ε := by
      refine eventually_all.2 fun s => ?_
      have d1 : (1 : ℝ) ≤ ‖(d' : ℂ)‖ := by
        rw [Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs (by exact_mod_cast d0)
      have sb : s b ≠ 0 := by rw [← hbd]; exact (map_ne_zero s).2 (mul_ne_zero x.ne_zero d0)
      obtain ⟨J, hJ⟩ := exists_nat_gt (max (max 1 ‖s b‖⁻¹) (‖(d' : ℂ) - s b‖ / (ε * ‖s b‖) + 1))
      filter_upwards [Ioi_mem_atTop J] with j hj
      have hj' : max (max 1 ‖s b‖⁻¹) (‖(d' : ℂ) - s b‖ / (ε * ‖s b‖) + 1) < (j : ℝ) :=
        hJ.trans (by exact_mod_cast hj)
      simp only [max_lt_iff] at hj'
      have sb' := norm_pos_iff.2 sb
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have big : ∀ z : ℂ, (m : ℝ) * j * ‖z‖ - 1 ≤ ‖1 + m * j * z‖ := fun z => by
        have := norm_sub_norm_le ((m : ℂ) * j * z) (-1)
        simp only [norm_mul, Complex.norm_natCast, norm_neg, norm_one, sub_neg_eq_add, add_comm _ (1 : ℂ)] at this
        exact this
      have a1 : 1 < (m : ℝ) * j * ‖s b‖ := by
        have h := mul_lt_mul_of_pos_right hj'.1.2 sb'
        rw [inv_mul_cancel₀ sb'.ne'] at h
        nlinarith
      have a2 : (j : ℝ) - 1 ≤ ‖1 + m * j * (d' : ℂ)‖ := by
        have h1 := big (d' : ℂ)
        have h2 : (j : ℝ) ≤ m * j := by nlinarith [hj'.1.1]
        nlinarith
      refine ⟨fun h => ?_, fun h => ?_, ?_⟩
      · have := big (s b); rw [h, norm_zero] at this; linarith
      · rw [h, norm_zero] at a2; linarith [hj'.1.1]
      · have hb2 := hj'.2
        rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)] at hb2
        have p : 0 < ‖1 + m * j * (d' : ℂ)‖ := lt_of_lt_of_le (by linarith [hj'.1.1]) a2
        rw [norm_div, norm_mul, div_lt_iff₀ (by positivity)]
        nlinarith [mul_pos ε0 sb']
    obtain ⟨j, hj⟩ := lim.exists
    obtain ⟨s₀⟩ : Nonempty (M →+* ℂ) := inferInstance
    have u1 : (1 : M) + m * j * b ≠ 0 := fun h => (hj s₀).1 (by simpa using congrArg s₀ h)
    have u2 : (1 : M) + m * j * d' ≠ 0 := fun h => (hj s₀).2.1 (by simpa using congrArg s₀ h)
    have g1 := hG (Units.mk0 _ u1) (1 + m * (j * b)) (by simp [mul_assoc]) ⟨j * b, by ring⟩
    have g2 := hG (Units.mk0 _ u2) (1 + m * (j * d')) (by simp [mul_assoc]) ⟨j * d', by ring⟩
    set q : Mˣ := Units.mk0 _ u1 / Units.mk0 _ u2 / x with hq
    have gx : ((G x : ℂ) ^ N) = ((G q : ℂ) ^ N)⁻¹ := by
      have : G q ^ N = (G x ^ N)⁻¹ := by rw [hq, map_div, map_div, div_pow, div_pow, g1, g2, div_one, one_div]
      rw [← Circle.coe_pow, ← Circle.coe_pow, ← Circle.coe_inv, this, inv_inv]
    have hq' : ‖(G q : ℂ) - 1‖ < δ / (N + 1) := by
      refine hε q fun s => ?_
      have sx : s x * (d' : ℂ) = s b := by rw [← hbd, map_mul, map_intCast]
      have d2 : (d' : ℂ) ≠ 0 := by exact_mod_cast (Int.cast_ne_zero (α := M)).1 d0
      have sb : s b ≠ 0 := by rw [← sx]; exact mul_ne_zero ((map_ne_zero s).2 x.ne_zero) d2
      refine lt_of_eq_of_lt (congrArg _ ?_) (hj s).2.2
      simp only [hq, Units.val_div_eq_div_val, Units.val_mk0, map_div₀, map_add, map_one, map_mul, map_natCast,
        map_intCast, show s x = s b / d' by rw [← sx, mul_div_assoc, div_self d2, mul_one]]
      have := (hj s).2.1
      field_simp
      ring
    rw [Circle.coe_pow, Circle.coe_one, gx, zero_add]
    have e : ‖((G q : ℂ) ^ N)⁻¹ - 1‖ = ‖(G q : ℂ) ^ N - 1‖ := by
      have h0 : (G q : ℂ) ^ N ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
      rw [show ((G q : ℂ) ^ N)⁻¹ - 1 = -((G q : ℂ) ^ N - 1) / (G q : ℂ) ^ N by field_simp; ring]
      rw [norm_div, norm_neg, norm_pow, Circle.norm_coe, one_pow, div_one]
    rw [e]
    refine (hP N _ (Circle.norm_coe _)).trans_lt ?_
    calc (N : ℝ) * ‖(G q : ℂ) - 1‖ ≤ N * (δ / (N + 1)) := by gcongr
      _ < δ := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨ε, ε0, hε⟩ := hc (1 / (2 * N)) (by positivity)
  have small : ∀ y : Mˣ, (∀ s : M →+* ℂ, ‖s y - 1‖ < ε) → G y = 1 := by
    intro y hy
    refine Circle.ext (nss fun j => ?_)
    have e : (G y : ℂ) ^ j = (G y : ℂ) ^ (j % N) := by
      conv_lhs => rw [← Nat.div_add_mod j N, pow_add, pow_mul, ← Circle.coe_pow _ N, all y, Circle.coe_one, one_pow, one_mul]
    rw [e]
    refine (hP _ _ (Circle.norm_coe _)).trans_lt ?_
    calc ((j % N : ℕ) : ℝ) * ‖(G y : ℂ) - 1‖ ≤ N * ‖(G y : ℂ) - 1‖ := by
          gcongr; exact (Nat.mod_lt _ hN).le
      _ < N * (1 / (2 * N)) := by gcongr; exact hε y hy
      _ = 1 / 2 := by field_simp
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ε⁻¹)
  simp only [max_lt_iff] at hn
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < n by linarith).ne'
  have n0' : (0 : ℝ) < n := by linarith
  have key : ∀ i : ℕ, i ≤ n → ∀ (h : (1 : M) + (i / n : M) * ((x : M) - 1) ≠ 0), G (Units.mk0 _ h) = 1 := by
    intro i
    induction i with
    | zero =>
      intro _ h
      rw [show Units.mk0 _ h = 1 from Units.ext (by simp), map_one]
    | succ i ih =>
      intro hi h
      have b1 : ∀ s : M →+* ℂ, 1 / 2 ≤ ‖1 + (i / n : ℂ) * (s x - 1)‖ := fun s => by
        have h1 := norm_sub_norm_le (1 : ℂ) (-((i / n : ℂ) * (s x - 1)))
        rw [norm_one, norm_neg, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, sub_neg_eq_add] at h1
        have : (i : ℝ) / n ≤ 1 := (div_le_one n0').2 (by exact_mod_cast (Nat.le_of_succ_le hi))
        nlinarith [hx s, norm_nonneg (s x - 1)]
      obtain ⟨s₀⟩ : Nonempty (M →+* ℂ) := inferInstance
      have h' : (1 : M) + (i / n : M) * ((x : M) - 1) ≠ 0 := fun e => by
        have := congrArg (fun z => ‖s₀ z‖) e
        simp only [map_add, map_mul, map_div₀, map_natCast, map_sub, map_one, map_zero, norm_zero] at this
        linarith [b1 s₀]
      rw [show Units.mk0 _ h = Units.mk0 _ h / Units.mk0 _ h' * Units.mk0 _ h' by simp, map_mul,
        ih (Nat.le_of_succ_le hi) h', mul_one]
      refine small _ fun s => ?_
      simp only [Units.val_div_eq_div_val, Units.val_mk0, map_div₀, map_add, map_mul, map_natCast, map_sub, map_one]
      have p := b1 s
      have nz : 1 + (i / n : ℂ) * (s x - 1) ≠ 0 := fun e => by rw [e, norm_zero] at p; linarith
      rw [div_sub_one nz, show (1 : ℂ) + ((i + 1 : ℕ) : ℂ) / n * (s x - 1) - (1 + (i / n : ℂ) * (s x - 1)) = (s x - 1) / n by
        push_cast; ring, norm_div, norm_div, Complex.norm_natCast, div_lt_iff₀ (by linarith), div_lt_iff₀ n0']
      have : 1 < ε * n := by
        have := mul_lt_mul_of_pos_left hn.2 ε0
        rwa [mul_inv_cancel₀ ε0.ne'] at this
      nlinarith [hx s]
  have hn' : (n : M) ≠ 0 := by
    intro e; apply n0; obtain ⟨s₀⟩ : Nonempty (M →+* ℂ) := inferInstance; simpa using congrArg s₀ e
  have h1 : (1 : M) + ((n : ℕ) / n : M) * ((x : M) - 1) = x := by rw [div_self hn']; ring
  have := key n le_rfl (by rw [h1]; exact x.ne_zero)
  rwa [show Units.mk0 _ _ = x from Units.ext h1] at this

end dense
end ArtinGaloisProofs.InvariantMultiplierVirtual
