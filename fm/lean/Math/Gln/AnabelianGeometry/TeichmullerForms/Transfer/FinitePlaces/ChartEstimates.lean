import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.PeakFunctions
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.LargeJacobians
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.VanishingOrder

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Level
open Filter Topology
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {d ℓ m : ℕ} {v : AbsoluteValue Qbar ℝ} {u : Set F} {z : Point F}
  {R : ℝ} {K Z : IntermediateField Qbar F}

theorem dominated_monomials_mono {C : Coordinates F d} {f : F} {c : ℝ} {k : ℕ}
    (h : Dominated v (monomials C ^ m) c f) (hk : m ≤ k) : Dominated v (monomials C ^ k) c f :=
  h.mono_set (Set.pow_subset_pow_right (Set.mem_insert _ _) hk)

theorem exists_dominated_monomials (C : Coordinates F d) (hu : u.Finite) (h : u ⊆ regular C.x) :
    ∃ (m n : ℕ), n ≠ 0 ∧ ∀ v : AbsoluteValue Qbar ℝ, IsNonarchimedean v →
      ∀ f ∈ u, Dominated v (monomials C ^ m) (v n)⁻¹ f := by
  induction u, hu using Set.Finite.induction_on with
  | empty => exact ⟨0, 1, by simp⟩
  | @insert f u _ _ ih =>
    obtain ⟨m, n, hn, hu⟩ := ih ((Set.subset_insert _ _).trans h)
    obtain ⟨m', hm'⟩ := (mem_regular_iff C).1 (h (Set.mem_insert _ _))
    obtain ⟨n', hn', hf⟩ := exists_dominated (finite_pow ((Set.finite_range C.x).insert 1) m')
      (Set.insert_nonempty _ _).pow hm'
    refine ⟨m + m', n * n', by positivity, fun v hv => ?_⟩
    have h₀ : 0 < v (n * n' : ℕ) := v.pos (Nat.cast_ne_zero.2 (by positivity))
    have h₁ (k : ℕ) : v k ≤ 1 := by
      simpa using abs_sum_le hv (s := Finset.range k) (f := fun _ => 1) zero_le_one (by simp)
    refine Set.forall_mem_insert.2 ⟨(dominated_monomials_mono ((hf v).1 hv) (by omega)).mono (inv_anti₀ h₀ ?_),
      fun g hg => (dominated_monomials_mono (hu v hv g hg) (by omega)).mono (inv_anti₀ h₀ ?_)⟩ <;>
      rw [Nat.cast_mul, map_mul]
    exacts [mul_le_of_le_one_left (v.nonneg _) (h₁ n), mul_le_of_le_one_right (v.nonneg _) (h₁ n')]

theorem exists_exponent (C : Coordinates F d) (hv : IsAbove v ℓ) (hu : u.Finite) (h : u ⊆ regular C.x) (c : ℝ)
    {β : Qbar} (hβ : β ≠ 0) {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < 1) : ∃ k > 0, ∃ a : Qbar, θ ^ k < v (a * β) ∧
      ∀ G, Dominated v u c G → Dominated v (monomials C ^ k) 1 (a • G) := by
  obtain ⟨m, n, -, hm⟩ := exists_dominated_monomials C hu h
  obtain ⟨M, hM, hM₁⟩ := exists_ge_ge (c * (v n)⁻¹) 1
  obtain ⟨a, ha₀, ha⟩ := hv.exists_btwn le_rfl (show 0 < 1 / M by positivity)
  obtain ⟨k, hk, hkm⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀.le hθ).eventually_lt_const
    (mul_pos ha₀ (v.pos hβ))).and (eventually_gt_atTop m)).exists
  exact ⟨k, by omega, a, by rwa [map_mul], fun G hG => dominated_monomials_mono
    ((((hG.trans (hm v hv.isNonarchimedean)).mono hM).smul a).mono ((le_div_iff₀ (by positivity)).1 ha.le)) hkm.le⟩

theorem dominated_of_translation (hv : IsNonarchimedean v) {C C' : Coordinates F d} {a : Fin d → Qbar}
    (hR : 1 ≤ R) (ha : ∀ i, v (a i) ≤ R) (h : ∀ i, C.x i = C'.x i + algebraMap Qbar F (a i)) :
    ∀ s ∈ monomials C, Dominated v (monomials C') R s := by
  have h₁ : Dominated v (monomials C') 1 1 := .of_mem (Set.mem_insert _ _)
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact h₁.mono hR
  rw [h, Algebra.algebraMap_eq_smul_one]
  exact ((Dominated.of_mem (Set.mem_insert_of_mem _ (Set.mem_range_self i))).mono hR).add_of_isNonarchimedean hv
    ((h₁.smul _).mono (by simpa using ha i))

namespace NoetherChart
variable {p : ℕ} [Fact p.Prime] {A : PeriodMap p F} {U : Set (Point F)} {z₀ : Point F} (N : NoetherChart A U z₀)

def centred (z : Point F) : Coordinates F N.d := translate N.C fun i => z (N.C.x i)

theorem centred_mem (hX : A.X ≤ Z) (z : Point F) : ∀ i, (N.centred z).x i ∈ Z :=
  translate_mem N.C (fun i => hX (N.x_mem i)) _

theorem mem_regular_centred {f : F} (hf : f ∈ chart K A.t N.s) (z : Point F) : f ∈ regular (N.centred z).x := by
  rw [centred, regular_translate]
  exact (N.chart_le hf).2

def Bound (v : AbsoluteValue Qbar ℝ) (z : Point F) (hX : A.X ≤ Z) (B : ℝ) : Prop :=
  TraceBound v (restrict (N.centred z) (N.centred_mem hX z)).x (AlgebraicClosure Z) B

structure IsSize (m : ℕ) (u : Set F) : Prop where
  finite : u.Finite
  mem_domain : z₀ ∈ A.domain u
  monomials_subset : monomials N.C ⊆ u
  inv_mem : N.Δ⁻¹ ∈ u
  isEtaleAt : ∀ z ∈ A.domain u, N.C.IsEtaleAt A.X A.t z
  dominated : ∃ c, algebraMap Qbar F c ∈ u ∧ ∀ v : AbsoluteValue Qbar ℝ, IsNonarchimedean v →
    ∀ f ∈ insert N.Δ ((· / N.s) '' A.t), Dominated v (monomials N.C ^ m) (v c) f

theorem exists_isSize {u₁ : Set F} (h₁ : u₁.Finite) (hz : z₀ ∈ A.domain u₁) : ∃ m u, u₁ ⊆ u ∧ N.IsSize m u := by
  have ht := A.isLinearSystem
  obtain ⟨m, n, -, h⟩ := exists_dominated_monomials N.C ((ht.finite.image (· / N.s)).insert N.Δ)
    (Set.insert_subset (N.chart_le N.Δ_mem).2
      (Set.image_subset_iff.2 fun s hs => (N.chart_le (div_mem_chart ht N.inChart₀.1 hs)).2))
  obtain ⟨u₂, h₂, hz₂, he⟩ := N.isEtaleAt.exists_finite ht A.fg
  refine ⟨m, (u₁ ∪ u₂) ∪ insert N.Δ⁻¹ (insert (algebraMap Qbar F (n : Qbar)⁻¹) (monomials N.C)),
    fun _ h => .inl (.inl h), (h₁.union h₂).union ((((Set.finite_range _).insert _).insert _).insert _), ?_,
    fun _ h => .inr (.inr (.inr h)), .inr (.inl rfl), fun z hz => he z fun _ h => hz (.inl (.inr h)), _,
    .inr (.inr (.inl rfl)), fun v hv => by rw [map_inv₀]; exact h v hv⟩
  exact Set.union_subset (Set.union_subset hz hz₂) (Set.insert_subset
    (Point.inv_mem_stalk (N.inChart₀.mem_stalk N.Δ_mem) N.value_ne_zero)
    (Set.insert_subset ((z₀.localRing ht).algebraMap_mem _)
      (Set.insert_subset (z₀.localRing ht).one_mem (Set.range_subset_iff.2 N.isEtaleAt.x_mem))))

namespace IsSize
variable {N} (hu : N.IsSize m u)
include hu

theorem one_mem : 1 ∈ u := hu.monomials_subset (Set.mem_insert _ _)

theorem x_mem (i) : N.C.x i ∈ u := hu.monomials_subset (.inr ⟨i, rfl⟩)

theorem x_mem_ring (hz : z ∈ A.domain u) (i) : N.C.x i ∈ z.ring := Point.mem_ring_of_mem_stalk (hz (hu.x_mem i))

theorem inChart (hz : z ∈ A.domain u) : z.InChart A.t N.s := N.inChart z (hu.x_mem_ring hz)

theorem isEtaleAt_of_le (hz : z ∈ A.domain u) (hX : A.X ≤ K) (he : A.IsEtaleOn K U) : N.C.IsEtaleAt K A.t z :=
  Point.IsUnramified.isEtaleAt (he z (N.mem z (hu.x_mem_ring hz))) A.isLinearSystem hX (hu.isEtaleAt z hz)

theorem value_ne_zero (hz : z ∈ A.domain u) : z N.Δ ≠ 0 :=
  z.value_ne_zero_iff.2 ⟨z₀.ne_zero_of_value_ne_zero N.value_ne_zero, (hu.inChart hz).chart_le N.Δ_mem,
    Point.mem_ring_of_mem_stalk (hz hu.inv_mem)⟩

theorem one_le (hR : ∀ ρ ∈ u, v (z ρ) ≤ R) : 1 ≤ R := by simpa using hR 1 hu.one_mem

theorem absorb (hX : A.X ≤ K) {S : Set (Point F)} (hS : S ⊆ A.domain u) {j k : ℕ} {c : ℝ}
    (h : ∀ R, (∀ ρ ∈ u, v (z ρ) ≤ R) → Separates v (u ^ j) (c * R ^ k) K z S) :
    Separates v (u ^ (j + k)) c K z S :=
  separates_absorb hu.finite hu.one_mem (fun _ h => hX (Point.mem_of_mem_stalk (hu.mem_domain h)))
    (fun _ hz' _ h => Point.mem_ring_of_mem_stalk (hS hz' h)) h

variable (hv : IsAbove v ℓ)
include hv

theorem exists_hasRadius (hz : z ∈ A.domain u) : ∃ κ > 0, ∀ Z : IntermediateField Qbar F, Z.FG → A.X ≤ Z →
    A.IsEtaleOn Z U → ∀ r > 0, (∀ w, IsGauss v (N.centred z).x w → ∀ b ∈ Z, HasRadius N.C w r b) →
      ∀ b ∈ Z, ∀ n, N.Δ ^ n * b ∈ regular N.C.x → HasRadius N.C (v ∘ z) (r * κ) b := by
  obtain ⟨a, ha, hint⟩ := exists_smul_mem_integers hv (N.mem_regular_centred N.Δ_mem z)
  have h₀ : z (a • N.Δ) ≠ 0 := by simp [ha, hu.value_ne_zero hz]
  refine ⟨v (z (a • N.Δ)) ^ 2, pow_pos (v.pos h₀) 2, fun Z hZ hX he r hr h b hb n hn => ?_⟩
  have := essFiniteType hZ
  have hx := N.centred_mem hX z
  have hΔ := InDifferent.mul (restrict _ hx) (N.inDifferent hZ hX he _) (algebraMap_mem _ a)
  rw [← Algebra.smul_def] at hΔ
  have := hasRadius_point (restrict _ hx) hv hr (hasRadius_restrict _ hx h) (b := ⟨b, hb⟩) (k := n) hΔ
    ((gaussLE_restrict _ hx).2 ((mem_integers_iff _ hv).1 hint).2)
    ((inPolydisc_restrict _ hx).2 (inPolydisc_translate N.C (hu.x_mem_ring hz))) (by rwa [Point.value_comap]) (by
      rw [smul_pow, smul_mul_assoc]
      refine Subalgebra.smul_mem _ ((mem_regular_restrict _ hx).2 ?_) _
      rwa [centred, regular_translate])
  rwa [hasRadius_comap, Point.value_comap] at this

variable (hR : ∀ ρ ∈ u, v (z ρ) ≤ R)
include hR

theorem dominated_centred {f : F} (hf : f ∈ insert N.Δ ((· / N.s) '' A.t)) :
    Dominated v (monomials (N.centred z) ^ m) (R ^ (m + 1)) f := by
  obtain ⟨c, hc, h⟩ := hu.dominated
  rw [pow_succ']
  exact dominated_pow_trans (dominated_of_translation hv.isNonarchimedean (C' := N.centred z) (hu.one_le hR)
    (fun i => hR _ (hu.x_mem i)) fun i => (sub_add_cancel _ _).symm)
    ((h v hv.isNonarchimedean f hf).mono (by simpa using hR _ hc))

variable (hz : z ∈ A.domain u)
include hz

theorem dominated_normalize {f : F} {j : ℕ} {B c : ℝ} (hc : 0 < c)
    (h : Dominated v (monomials (N.centred z) ^ j) (R ^ (m + 1) * B) f) (hf : v (z N.Δ) * c ≤ v (z f)) :
    z ((z f)⁻¹ • f) = 1 ∧ Dominated v (u ^ j) (B / c * R ^ (m + 2 + j)) ((z f)⁻¹ • f) := by
  have hpos := mul_pos (v.pos (hu.value_ne_zero hz)) hc
  have hd := dominated_pow_trans (fun s hs => (dominated_of_translation hv.isNonarchimedean (C := N.centred z)
    (C' := N.C) (a := fun i => -z (N.C.x i)) (hu.one_le hR) (fun i => by simpa using hR _ (hu.x_mem i))
    (fun i => by rw [map_neg]; exact sub_eq_add_neg _ _) s hs).mono_set hu.monomials_subset) h
  refine ⟨by rw [z.value_smul, inv_mul_cancel₀ (v.pos_iff.1 (hpos.trans_le hf))], (hd.smul _).mono ?_⟩
  have : v (z f)⁻¹ ≤ R * c⁻¹ := by
    rw [map_inv₀]
    refine (inv_anti₀ hpos hf).trans ?_
    rw [mul_inv]
    gcongr
    simpa using hR _ hu.inv_mem
  exact (mul_le_mul_of_nonneg_right this hd.nonneg).trans_eq (by ring)

theorem separates_fibre (hZ : Z.FG) (hX : A.X ≤ Z) (he : A.IsEtaleOn Z U) {B θ : ℝ} (hB : N.Bound v z hX B)
    (hθ₀ : 0 < θ) (hθ : θ < 1) : Separates v (u ^ (m + 1)) (B / θ * R ^ (m + 2 + (m + 1))) Z z
      {z' | Point.SameCentre A.X A.t z z' ∧ ¬ Point.SameCentre Z A.t z z'} := by
  have := essFiniteType hZ
  have hx := N.centred_mem hX z
  obtain ⟨π, hπ₀, hπ⟩ := hv.exists_btwn hθ₀.le hθ
  obtain ⟨f, hd, hzf, h⟩ := exists_fibre_function (restrict _ hx) hv (N.inDifferent hZ hX he _)
    ((dominated_restrict _ hx).2 (hu.dominated_centred hv hR (.inl rfl))) hB
    ((inPolydisc_restrict _ hx).2 (inPolydisc_translate N.C (hu.x_mem_ring hz)))
    (by rw [Point.value_comap]; exact hu.value_ne_zero hz) hπ
  have hzf : z f = z N.Δ * π := by simpa using hzf
  obtain ⟨h₁, h₂⟩ := hu.dominated_normalize hv hR hz hθ₀ ((dominated_restrict _ hx).1 hd)
    (by rw [hzf, map_mul]; gcongr)
  refine ⟨_, Z.smul_mem f.2, h₂, h₁, fun z' ⟨h₃, h₄⟩ => ?_⟩
  have hz' : z' ∈ A.domain u := Set.Subset.trans hz (h₃.stalk_eq A.isLinearSystem).subset
  obtain ⟨b, hb, hne⟩ : ∃ b ∈ chart Z A.t N.s, z b ≠ z' b := by
    by_contra! h
    exact h₄ ⟨_, hu.inChart hz, hu.inChart hz', h⟩
  have := h (z'.comap Z.val)
  simp only [Point.value_comap] at this
  rw [z'.value_smul]
  exact mul_eq_zero_of_right _ (this (fun i => (translate_mem_ring N.C (fun i => z (N.C.x i)) z' i).2 (hu.x_mem_ring hz' i))
    (fun i => (h₃.value_eq A.isLinearSystem ((z.localRing A.isLinearSystem).sub_mem (hz (hu.x_mem i))
      (Subalgebra.algebraMap_mem _ _))).symm) (hu.value_ne_zero hz') ⟨b, hb.1⟩
    ((mem_regular_restrict _ hx).2 (N.mem_regular_centred hb z)) hne)

theorem separates_of_root {P B c θ : ℝ} (hP : 1 < P) (hB₀ : 0 < B) (hc : 0 < c) (hθ : 0 < θ) {e e' : ℕ}
    (hd : e + e' = N.d) {Z : ℕ → IntermediateField Qbar F} (hZ : ∀ n, (Z n).FG) (hX : ∀ n, A.X ≤ Z n)
    (hK : ∀ n, Z n ≤ K) (he : A.IsEtaleOn K U) (hB : ∀ᶠ n in atTop, N.Bound v z (hX n) (B * (P ^ n) ^ e'))
    (hy : ∀ n, ∃ y : Fin N.d → F, (∀ i, y i ∈ Z n ∧ y i ∈ integers v (N.centred z).x) ∧
      c * (P ^ n) ^ e' ≤ v (z (N.C.jacobian y)))
    (hr : ∀ z', ∃ r > 0, ∀ᶠ n in atTop, ∀ w, IsGauss v (N.centred z').x w →
      ∀ b ∈ Z n, HasRadius N.C w (r / P ^ n) b)
    {G : F} {k : ℕ} (hk : 0 < k) (hGZ : ∀ᶠ n in atTop, G ∈ Z n)
    (hG : Dominated v (monomials (N.centred z) ^ k) 1 G) (hGz : θ ^ k < v (z G)) {S : Set (Point F)}
    (hfin : S.Finite) (hS : S ⊆ A.domain u) (hGS : ∀ z' ∈ S, VanishesTo N.C z' (e * k + 1) G) :
    Separates v (u ^ (m + 2)) (B / (θ * c) * R ^ (m + 2 + (m + 2))) K z S := by
  have hR₁ := hu.one_le hR
  have hring {z : Point F} (hz : z ∈ A.domain u) : u ^ (m + 2) ⊆ z.ring :=
    pow_subset (B := z.subalgebra) (fun _ h => Point.mem_ring_of_mem_stalk (hz h)) _
  have he (n) : A.IsEtaleOn (Z n) U := fun z hz σ hσ f hf => he z hz σ hσ f (hK n hf)
  have hreg : regular (N.centred z).x = regular N.C.x := regular_translate _ _
  have := hfin.to_subtype
  refine separates_of_small hv.isNonarchimedean (finite_pow hu.finite _) (by positivity) hfin (hring hz)
    (fun _ h => hring (hS h)) fun ε hε => ?_
  have hΔ := v.pos (hu.value_ne_zero hz)
  let ε' (z' : S) := ε * v (z N.Δ) * (θ * c) / v (z'.1 N.Δ)
  have hsmall (z' : S) : ∀ᶠ n in atTop, ∃ R r η : ℝ, 1 ≤ R ∧ InPolydisc v (N.centred z).x R z'.1 ∧ 0 < r ∧ r ≤ 1 ∧
      (∀ b ∈ Z n, ∀ j, N.Δ ^ j * b ∈ regular N.C.x → HasRadius N.C (v ∘ z'.1) r b) ∧ 0 ≤ η ∧
      (∀ α, v (z'.1 (taylorCoeff N.C α G)) * r ^ α.degree ≤ η ^ k) ∧
      R ^ (2 * N.d) * η < ε' z' * (P ^ n) ^ e' * r ^ N.d := by
    have hΔ' := v.pos (hu.value_ne_zero (hS z'.2))
    obtain ⟨R', hR', hx⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (eventually_all.2 fun i => eventually_ge_atTop (v (z'.1 ((N.centred z).x i))))).exists
    obtain ⟨r, hr₀, hr⟩ := hr z'
    obtain ⟨κ, hκ, hrad⟩ := hu.exists_hasRadius hv (hS z'.2)
    have hr := hr.mono fun n => hrad (Z n) (hZ n) (hX n) (he n) (r / P ^ n) (by positivity)
    obtain ⟨n₁, h₁, h₂⟩ := (hr.and hGZ).exists
    obtain ⟨η, hη, hηε⟩ := exists_pos_mul_lt (show 0 < ε' z' * (r * κ) ^ e' by positivity) (R' ^ (2 * N.d))
    have hlim : Tendsto (fun n : ℕ => r / P ^ n * κ) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hP)).mul_const κ
    filter_upwards [hr, hlim.eventually_le_const one_pos, hlim.eventually ((hGS _ z'.2).eventually_le (by positivity)
      (h₁ G h₂ 0 (by simpa [hreg] using mem_regular_of_dominated _ hG)) (pow_pos hη k))] with n h₃ h₄ h₅
    refine ⟨R', _, η * (r / P ^ n * κ) ^ e, hR', fun i => ⟨(translate_mem_ring N.C _ _ i).2
      (hu.x_mem_ring (hS z'.2) i), hx i⟩, by positivity, h₄, h₃, by positivity, ?_, ?_⟩
    · rw [mul_pow η, ← pow_mul]
      exact h₅ (by positivity)
    · rw [← mul_assoc]
      refine (mul_lt_mul_of_pos_right hηε (by positivity)).trans_eq ?_
      rw [← hd, pow_add, show r * κ = P ^ n * (r / P ^ n * κ) by field_simp, mul_pow]
      ring
  obtain ⟨n, hB, hGZ, hsmall⟩ := (hB.and (hGZ.and (eventually_all.2 hsmall))).exists
  obtain ⟨y, hy, hJ⟩ := hy n
  have := essFiniteType (hZ n)
  have hx := N.centred_mem (hX n) z
  have hval (z : Point F) (b : Z n) : z.comap (Z n).val b = z b := z.value_comap _ b
  obtain ⟨f, hf, hzf, hfS⟩ := exists_peak_function (restrict _ hx) hv (N.inDifferent (hZ n) (hX n) (he n) _)
    ((dominated_restrict _ hx).2 (hu.dominated_centred hv hR (.inl rfl))) hB
    ((inPolydisc_restrict _ hx).2 (inPolydisc_translate N.C (hu.x_mem_ring hz)))
    (by rw [hval]; exact hu.value_ne_zero hz) (y := fun i => ⟨y i, (hy i).1⟩)
    (fun i => (mem_integers_restrict _ hx hv).2 (hy i).2) (G := ⟨G, hGZ⟩) hk ((dominated_restrict _ hx).2 hG)
    (c := θ * (c * (P ^ n) ^ e')) (by
      rw [hval, hval, coe_jacobian, mul_pow]
      exact mul_lt_mul hGz (pow_le_pow_left₀ (by positivity) hJ k) (by positivity) (v.nonneg _))
    (fun z' : S => z'.1.comap (Z n).val) (fun z' => ε' z' * (P ^ n) ^ e') fun z' => by
      obtain ⟨R, r, η, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hsmall z'
      simp only [hval, hasRadius_comap, coe_taylorCoeff, inPolydisc_restrict, mem_regular_restrict, hreg]
      exact ⟨hu.value_ne_zero (hS z'.2), R, r, η, h₁, h₂, h₃, h₄, fun b => h₅ b b.2, h₆, h₇, h₈⟩
  simp only [hval] at hzf hfS
  obtain ⟨h₁, h₂⟩ := hu.dominated_normalize hv hR hz (by positivity) ((dominated_restrict _ hx).1 hf) hzf
  refine ⟨_, K.smul_mem (hK n f.2), h₂.mono (le_of_eq (by field_simp)), h₁, fun z' hz' => ?_⟩
  have hΔ' := v.pos (hu.value_ne_zero (hS hz'))
  rw [z'.value_smul, map_mul, map_inv₀]
  refine (mul_le_mul (inv_anti₀ (by positivity) hzf) (hfS ⟨z', hz'⟩) (v.nonneg _) (by positivity)).trans_eq ?_
  simp only [ε']
  field_simp

end IsSize

theorem exists_large_jacobian (hA : A.IsEtaleOn A.tower Set.univ) (h : A.LargeDerivatives) :
    ∃ m u, N.IsSize m u ∧ ∃ c > 0, ∃ κ : ℕ, ∀ v, IsAbove v p → ∀ z ∈ A.domain u, ∀ R : ℝ,
      (∀ ρ ∈ u, v (z ρ) ≤ R) → ∀ n, ∃ y : Fin N.d → F,
        (∀ i, y i ∈ A.level n ∧ y i ∈ integers v (N.centred z).x) ∧
          1 ≤ (c * R ^ κ / p ^ n) ^ N.d * v (z (N.C.jacobian y)) := by
  have ht := A.isLinearSystem
  have hs := N.inChart₀.1
  have := ht.finite.to_subtype
  obtain ⟨C', hC', hx'⟩ := A.exists_isEtaleAt N.C N.inChart₀
  obtain ⟨m, u, hsub, hu⟩ := N.exists_isSize (Set.finite_range fun i : Fin N.d × Fin N.d => C'.D i.1 (N.C.x i.2))
    (Set.range_subset_iff.2 fun i => hC'.D_mem _ _ (N.isEtaleAt.x_mem _))
  obtain ⟨a, I, c, hc, h⟩ := exists_stretching hA h
  refine ⟨m, u, hu, 2 * c ^ 3, by positivity, (m + 1) * (3 * a + 3) + 1, fun v hv z hz R hR n => ?_⟩
  obtain ⟨f, hf, -, h⟩ := h n v hv
  have hR₁ := hu.one_le hR
  have hp : (0 : ℝ) < p := mod_cast hv.prime.pos
  have hR₂ : 1 ≤ R ^ (m + 1) := one_le_pow₀ hR₁
  have hdisc (z') (hz' : InPolydisc v (N.centred z).x 1 z') (s') (hs' : s' ∈ A.t) :
      v (z' (s' / N.s)) ≤ R ^ (m + 1) :=
    have hd := hu.dominated_centred hv hR (.inr ⟨s', hs', rfl⟩)
    (gaussLE_iff _ hv (mem_regular_of_dominated _ hd)).1 ((Nonarch.dominated_iff _ hv).1 hd).2 z' hz'
  let g : Fin I ⊕ A.t → F := Sum.elim (f · / N.s ^ a) (·.1 / N.s)
  have hg : ∀ i, g i ∈ chart (A.level n) A.t N.s :=
    Sum.rec (fun i => hf i _ hs) fun s' => div_mem_chart (ht.mono (A.le_level n)) hs s'.2
  obtain ⟨L, hL⟩ : ∃ L, L = c * (R ^ (m + 1)) ^ a * R ^ (m + 1) := ⟨_, rfl⟩
  have hL₀ : 0 < L := by rw [hL]; positivity
  obtain ⟨π, hπ₀, hπ⟩ := hv.exists_btwn (a := 1 / L / 2) (by positivity) (half_lt_self (by positivity))
  have hint (i) : π • g i ∈ integers v (N.centred z).x := by
    have hreg := Subalgebra.smul_mem _ (N.mem_regular_centred (hg i) z) π
    refine (mem_integers_iff _ hv).2 ⟨hreg, (gaussLE_iff _ hv hreg).2 fun z' hz' => ?_⟩
    rw [z'.value_smul, map_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (v.nonneg _)) ((le_div_iff₀ hL₀).1 hπ.le)
    rw [hL]
    rcases i with i | s'
    · exact ((h z' _ _ (N.inChart z' fun i => (translate_mem_ring N.C _ _ i).1 (hz' i).1) (hdisc z' hz')).1 i).trans
        (le_mul_of_one_le_right (by positivity) hR₂)
    · exact (hdisc z' hz' _ s'.2).trans
        (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hR₂)))
  have hD (j i) : N.C.D j (π • g i) ∈ z.ring := Point.mem_ring_of_mem_stalk
    ((hu.isEtaleAt_of_le hz A.le_tower fun z _ => hA z trivial).D_mem j _ ((hu.inChart hz).mem_stalk
      (chart_mono (A.level_le_tower n) (Subalgebra.smul_mem _ (hg i) π))))
  obtain ⟨J, hJ⟩ := exists_large_det hv.isNonarchimedean (fun i j => z (N.C.D j (π • g i)))
    (L := 2 * c ^ 3 * R ^ ((m + 1) * (3 * a + 3) + 1) / p ^ n) (by positivity) fun ξ M hM hξ j => by
      let D : Derivation Qbar F F := ∑ j, ξ j • N.C.D j
      have e (b) : D b = ∑ j, ξ j • N.C.D j b :=
        map_sum (AddMonoidHom.mk' (fun D : Derivation Qbar F F => D b) fun _ _ => rfl) (fun j => ξ j • N.C.D j) _
      have hst (b) (hb : b ∈ z.stalk A.X A.t) : D b ∈ z.stalk A.X A.t :=
        e b ▸ (z.localRing ht).sum_mem fun j _ => Subalgebra.smul_mem _ ((hu.isEtaleAt z hz).D_mem j b hb) _
      have hle (i) : v (z (D (g i))) ≤ M / (1 / L / 2) := by
        rw [le_div_iff₀' (by positivity)]
        refine (mul_le_mul_of_nonneg_right hπ₀.le (v.nonneg _)).trans (le_of_eq_of_le ?_ (hξ i))
        rw [← map_mul, ← z.value_smul, ← D.map_smul, e, z.value_sum _ fun j _ => z.smul_mem _ (hD j i), dotProduct_comm]
        simp only [z.value_smul, dotProduct]
      have key := (h z _ _ (hu.inChart hz) (hdisc z (inPolydisc_translate N.C (hu.x_mem_ring hz)))).2 D hst _
        (fun i => hle (.inl i)) fun s' hs' => hle (.inr ⟨s', hs'⟩)
      have hcan (i) : C'.x i * N.s / N.s = C'.x i := mul_div_cancel_right₀ _ (ht.ne_zero hs)
      have h₁ (i) : D (C'.x i) ∈ z.ring := Point.mem_ring_of_mem_stalk
        (hst _ ((hu.inChart hz).mem_stalk (hcan i ▸ div_mem_chart ht hs (hx' i))))
      have h₂ (i) : C'.D i (N.C.x j) ∈ z.ring := Point.mem_ring_of_mem_stalk (hz (hsub ⟨(i, j), rfl⟩))
      rw [show ξ j = z (D (N.C.x j)) by simp [e, N.C.D_x], C'.derivation_apply D,
        z.value_sum _ fun i _ => mul_mem (h₁ i) (h₂ i)]
      refine abs_sum_le hv.isNonarchimedean (by positivity) fun i _ => ?_
      rw [z.value_mul (h₁ i) (h₂ i), map_mul]
      refine (mul_le_mul (hcan i ▸ key _ (hx' i)) (hR _ (hsub ⟨(i, j), rfl⟩)) (v.nonneg _) (by positivity)).trans_eq ?_
      rw [show M / (1 / L / 2) = 2 * L * M by field_simp, hL]
      ring
  refine ⟨fun i => π • g (J i), fun i => ⟨(A.level n).smul_mem (hg _).1, hint _⟩, hJ.trans_eq ?_⟩
  let B : Matrix _ _ z.subalgebra := .of fun j i => ⟨_, hD j (J i)⟩
  rw [← Matrix.det_transpose]
  congr 2
  exact ((z.eval _ le_rfl).map_det B).symm.trans (congrArg z (z.subalgebra.val.map_det B))

end NoetherChart
end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Level
