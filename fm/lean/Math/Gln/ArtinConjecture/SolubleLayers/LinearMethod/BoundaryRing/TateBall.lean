import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Logarithm
import Gln.ArtinConjecture.SolubleLayers.Algebra.TateAlgebras.WeierstrassPreparation
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Chars.Tate
set_option linter.unusedSectionVars false
open TateAlg (Good)
variable {p : ℕ} [hp : Fact p.Prime] {ι G C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [NormedField C]
  [NormedAlgebra ℚ_[p] C] {f g : Chars G C → C} {X U : Set (Chars G C)} {r : ℝ}

section
variable {Z A : Type} [CommRing A] [Algebra C A] {e : Z → A →ₐ[C] C} {X : Set Z}

variable (e X) in
def Big : Prop := ∀ π : A, (Ideal.span {π}).IsPrime → ∃ d, ¬ π ∣ d ∧ ∀ z ∉ X, e z d = 0

theorem Big.of_relPrime (s : Finset ι) (u v : ι → A) (h : ∀ z ∉ X, ∃ i ∈ s, IsRelPrime (u i) (v i) ∧ e z (u i) = 0 ∧ e z (v i) = 0) :
    Big e X := fun π hπ => by
  classical
  refine ⟨∏ i ∈ s with IsRelPrime (u i) (v i), if π ∣ u i then v i else u i, fun n => ?_, fun z hz => ?_⟩
  · obtain ⟨i, hi, k⟩ := Ideal.IsPrime.prod_mem_iff.1 (Ideal.mem_span_singleton.2 n)
    rw [Ideal.mem_span_singleton] at k
    split_ifs at k with l
    exacts [hπ.ne_top (Ideal.span_singleton_eq_top.2 ((Finset.mem_filter.1 hi).2 l k)), l k]
  · obtain ⟨i, hi, c, _, _⟩ := h z hz
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨hi, c⟩) (by split_ifs <;> assumption)

theorem Big.exists_mem (hX : Big e X) (h : Good e) {π a : A} (hπ : (Ideal.span {π}).IsPrime) (ha : ¬ π ∣ a) :
    ∃ z ∈ X, e z π = 0 ∧ e z a ≠ 0 := by
  obtain ⟨d, hd, k⟩ := hX π hπ
  rw [← Ideal.mem_span_singleton] at ha hd
  obtain ⟨z, h1, h2⟩ := h.null _ hπ _ (hπ.mul_notMem hd ha)
  rw [map_mul, mul_ne_zero_iff] at h2
  exact ⟨z, not_imp_comm.1 (k z) h2.1, h1 _ (Ideal.mem_span_singleton_self _), h2.2⟩

theorem isPrime_zero [IsDomain A] : (Ideal.span {(0 : A)}).IsPrime := by simpa using Ideal.isPrime_bot

theorem Big.hartogs (hX : Big e X) (h : Good e) {f : Z → C} (hf : ∀ z ∈ X, ∃ a b, e z b ≠ 0 ∧ ∀ w ∈ X, e w b * f w = e w a) :
    ∃ q, ∀ z ∈ X, e z q = f z := by
  have := h.domain; have := h.ufd
  obtain ⟨z, hz, -⟩ := hX.exists_mem h isPrime_zero (a := 1) (by simp)
  obtain ⟨a, b, hb, k⟩ := hf z hz
  obtain ⟨b, a, c, co, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors b (ne_zero_of_map hb) a
  obtain ⟨c0, b0⟩ := mul_ne_zero_iff.1 (ne_zero_of_map hb)
  have key (w) (hw : w ∈ X) : e w b ≠ 0 ∧ e w b * f w = e w a := by
    obtain ⟨a', b', hb', k'⟩ := hf w hw
    have : a * b' = b * a' := by
      by_contra n
      obtain ⟨y, hy, -, l⟩ := hX.exists_mem h isPrime_zero (mt zero_dvd_iff.1 (mul_ne_zero c0 (sub_ne_zero.2 n)))
      simp only [map_mul, map_sub] at k l
      exact l (by linear_combination e y c * e y b * k' y hy - e y b' * k y hy)
    refine ⟨ne_zero_of_dvd_ne_zero hb' (map_dvd _ (co.dvd_of_dvd_mul_left ⟨_, this⟩)), mul_right_cancel₀ hb' ?_⟩
    rw [← map_mul, this, map_mul, ← k' w hw]; ring
  obtain ⟨q, rfl⟩ : b ∣ a := IsUnit.dvd <| by_contra fun n => by
    obtain ⟨π, hπ, t, rfl⟩ := WfDvdMonoid.exists_irreducible_factor n b0
    obtain ⟨y, hy, l, -⟩ := hX.exists_mem h ((Ideal.span_singleton_prime hπ.ne_zero).2 hπ.prime) hπ.not_dvd_one
    exact (key y hy).1 (by simp [l])
  exact ⟨q, fun w hw => mul_left_cancel₀ (key w hw).1 (by rw [(key w hw).2, map_mul])⟩

theorem dvd_of_zeros (h : Good e) {a b : A} (b0 : b ≠ 0) (k : ∀ c u v, c ≠ 0 → c * u = a → c * v = b → ∀ z, e z v = 0 → e z u = 0) :
    b ∣ a := by
  have := h.domain; have := h.ufd
  obtain ⟨b, a, c, co, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors b b0 a
  obtain ⟨n, hn⟩ := h.dvd_pow (k c a b (left_ne_zero_of_mul b0) rfl rfl)
  exact mul_dvd_mul_left _ (co.pow_right dvd_rfl hn).dvd

theorem isIntegrallyClosed_of {R : Type} [CommRing R] [IsDomain R]
    (h : ∀ a b : R, (∀ (A : Type) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] (φ : R →+* A),
      Function.Injective φ → φ b ∣ φ a) → b ∣ a) : IsIntegrallyClosed R := by
  refine (isIntegrallyClosed_iff (FractionRing R)).2 fun {x} hx => ?_
  obtain ⟨⟨a, b⟩, k⟩ := IsLocalization.surj (nonZeroDivisors R) x
  obtain ⟨q, rfl⟩ := h a b fun A _ _ _ φ hφ => by
    let ψ : FractionRing R →+* FractionRing A := IsFractionRing.map hφ
    have hψ (a) : ψ (algebraMap R _ a) = algebraMap A _ (φ a) := IsLocalization.map_eq _ _
    obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.map_of_comp_eq φ ψ (RingHom.ext hψ).symm)
    exact ⟨q, IsFractionRing.injective A (FractionRing A) (by rw [map_mul, hq, ← hψ, ← hψ, ← map_mul, mul_comm, k])⟩
  exact ⟨q, (IsLocalization.map_units _ b).mul_right_cancel (by rw [k, map_mul, mul_comm])⟩

end

def res (h : Approx U f) : tateAlg U := ⟨fun χ => f χ, Algebra.subset_adjoin ⟨f, h, fun _ => rfl⟩⟩

def pt (χ : U) : tateAlg U →ₐ[C] C := (Pi.evalAlgHom C _ χ).comp (tateAlg U).val

@[simp] theorem pt_res (h : Approx U f) (χ : U) : pt χ (res h) = f χ := rfl

theorem mem_iff (hU : Affinoid U) {f : U → C} : f ∈ tateAlg U ↔ ∃ F : Chars G C → C, Approx U F ∧ ∀ χ : U, f χ = F χ := by
  refine ⟨fun h => ?_, fun h => Algebra.subset_adjoin h⟩
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact h
  | algebraMap c => exact ⟨_, .const c, fun _ => rfl⟩
  | add _ _ _ _ h k => obtain ⟨_, h, e⟩ := h; obtain ⟨_, k, e'⟩ := k; exact ⟨_, h.add k, by simp [e, e']⟩
  | mul _ _ _ _ h k => obtain ⟨_, h, e⟩ := h; obtain ⟨_, k, e'⟩ := k; exact ⟨_, h.mul hU k, by simp [e, e']⟩

theorem exists_res (hU : Affinoid U) (a : tateAlg U) : ∃ f, ∃ h : Approx U f, a = res h :=
  ((mem_iff hU).1 a.2).imp fun _ h => ⟨h.1, Subtype.ext (funext h.2)⟩

theorem of_dvd (hU : Affinoid U) {hf : Approx U f} {hg : Approx U g} (h : res hg ∣ res hf) :
    ∃ q : Chars G C → C, Approx U q ∧ ∀ χ ∈ U, f χ = g χ * q χ := by
  obtain ⟨q, h⟩ := h
  obtain ⟨q, hq, rfl⟩ := exists_res hU q
  exact ⟨q, hq, fun χ hχ => congrArg (pt ⟨χ, hχ⟩) h⟩

def resHom (hU : Affinoid U) : holAlg G C C →+* tateAlg U where
  toFun f := res (f.2 U hU)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable (C r) in
class IsRad : Prop where
  pos : 0 < r
  lt : r < 1
  ex : ∃ ϖ : C, ‖ϖ‖ = r

theorem isRad {ϖ : C} (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1) : IsRad C ‖ϖ‖ := ⟨norm_pos_iff.2 h0, h1, _, rfl⟩

variable [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
include hp

variable (p C) in
theorem exists_isRad (h : r < 1) : ∃ s, IsRad C s ∧ r ≤ s := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (Pow.inv_p_pos p) h
  have n0 : n ≠ 0 := fun e => by simpa [e] using hn.trans (Pow.inv_p_lt p)
  obtain ⟨ϖ, k⟩ := IsAlgClosed.exists_pow_nat_eq (p : C) (Nat.pos_of_ne_zero n0)
  have : ‖ϖ‖ ^ n = (p : ℝ)⁻¹ := by rw [← norm_pow, k, Pow.norm_p]
  exact ⟨‖ϖ‖, isRad (norm_ne_zero_iff.1 (ne_zero_pow n0 (this.trans_ne (Pow.inv_p_pos p).ne')))
    ((pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 (this.trans_lt (Pow.inv_p_lt p))),
    le_of_pow_le_pow_left₀ n0 (norm_nonneg _) (hn.le.trans this.ge)⟩

theorem exists_subset (hU : Affinoid U) : ∃ r, IsRad C r ∧ U ⊆ ball C .univ r := by
  obtain ⟨r, -, h, k⟩ := hU.subset_ball
  exact (exists_isRad p C h).imp fun s hs => ⟨hs.1, k.trans (ball_mono hs.2)⟩

variable [IsMulTorsionFree G]

section Ball
variable [hr : IsRad C r]
local notation "𝔹" => ball C (Set.univ : Set G) r

variable (G C r) in
theorem aff : Affinoid 𝔹 := affinoid_ball hr.lt

variable (G C r) in
theorem main : Good (pt (U := 𝔹)) ∧ (∀ {ι : Type} [Finite ι] (f : ι → tateAlg 𝔹), ∃ χ, ∀ i ψ, ‖pt ψ (f i)‖ ≤ ‖pt χ (f i)‖) ∧
    ∀ f : tateAlg 𝔹, ∃ M : ℝ, ∀ δ > 0, ∀ (χ ψ : 𝔹), ∀ η ∈ ball C .univ δ, ψ.1 = χ.1 * η → ‖pt ψ f - pt χ f‖ ≤ M * δ := by
  obtain ⟨ϖ, hϖ⟩ := hr.ex
  have h0 : ϖ ≠ 0 := norm_pos_iff.1 (hr.pos.trans_eq hϖ.symm)
  letI := NontriviallyNormedField.ofNormNeOne ⟨ϖ, h0, hϖ.trans_ne hr.lt.ne⟩
  obtain ⟨n, g, hg⟩ := exists_torusBasis G
  have hU := aff G C r
  have bdd (f : tateAlg 𝔹) : ∃ M : ℝ, ∀ χ, ‖pt χ f‖ ≤ M := by
    obtain ⟨f, h, rfl⟩ := exists_res hU f
    exact (h.unif.bdd hU.unif).imp fun _ h χ => h _ χ.2
  refine (TateAlg.main (pt (U := 𝔹)) (fun i => res ((Approx.const ϖ⁻¹).mul hU ((Approx.apply (g i)).sub (.const 1))))
    (fun f h => Subtype.ext (funext h)) bdd (fun χ i => ?_) (fun t ht => ?_) (fun f ε hε => ?_) fun F hF => ?_).imp_right
    (And.imp_right fun H f => ?_)
  · rw [pt_res, norm_mul, norm_inv, hϖ]
    exact inv_mul_le_one_of_le₀ (χ.2 _ trivial) hr.pos.le
  · have le (i) : ‖ϖ * t i‖ ≤ r := (norm_mul_le_of_le hϖ.le (ht i)).trans_eq (mul_one r)
    obtain ⟨χ, h, -⟩ := hg.existsUnique _ fun i => (le i).trans_lt hr.lt
    exact ⟨⟨χ, (hg.mem_ball hr.pos.le).2 fun i => h i ▸ le i⟩, fun i => by simp [h, h0]⟩
  · obtain ⟨f, h, rfl⟩ := exists_res hU f
    obtain ⟨a, ha, k⟩ := (hg.approx_iff hr.pos hr.lt).1 h
    have fin := eventually_cofinite.1 (ha.eventually_le_const hε)
    refine ⟨∑ m ∈ fin.toFinset, .C (a m) * ∏ i, (.C ϖ * .X i) ^ m i, fun χ => ?_⟩
    suffices ‖f χ - ∑ m ∈ fin.toFinset, a m * mon g m χ.1‖ ≤ ε by rw [MvPolynomial.comp_aeval_apply]; simpa [h0, mon] using this
    rw [← (fin.toFinset.hasSum_iff_compl.1 (k _ χ.2)).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hε.le fun m => le_trans ?_ (not_not.1 (mt fin.mem_toFinset.2 m.2))
    simp only [norm_mul, mon, norm_prod, norm_pow, ← Finset.prod_pow_eq_pow_sum]
    gcongr
    exact χ.2 _ trivial
  · obtain ⟨F, rfl⟩ := Subtype.val_injective.surjective_comp_right F
    refine ⟨res (f := F) (UnifLim.approx (.of_approx 1 fun ε hε => ?_)), fun _ => rfl⟩
    obtain ⟨f, k⟩ := hF ε hε
    obtain ⟨f, h, rfl⟩ := exists_res hU f
    exact ⟨f, h.unif, fun χ hχ => (k ⟨χ, hχ⟩).trans (one_mul ε).ge⟩
  · obtain ⟨M, hM⟩ := bdd f
    refine ⟨M * r⁻¹, fun δ hδ χ ψ η hη k => (H f M hM ψ χ _ (mul_pos (inv_pos.2 hr.pos) hδ) fun i => ?_).trans (mul_assoc _ _ _).ge⟩
    rw [pt_res, pt_res, k, ← mul_sub, sub_sub_sub_cancel_right, Chars.mul_apply, Units.val_mul, ← mul_sub_one, norm_mul, norm_mul,
      Chars.norm_eq_one, one_mul, norm_inv, hϖ]
    exact mul_le_mul_of_nonneg_left (hη _ trivial) (inv_pos.2 hr.pos).le

variable (G C r) in
theorem good : Good (pt (U := 𝔹)) := (main G C r).1

instance : IsDomain (tateAlg 𝔹) := (good G C r).domain
instance : IsNoetherianRing (tateAlg 𝔹) := (good G C r).noetherian
instance : UniqueFactorizationMonoid (tateAlg 𝔹) := (good G C r).ufd

theorem dvd_of_norm_le {a b : tateAlg 𝔹} {M : ℝ} (h : ∀ χ, ‖pt χ a‖ ≤ M * ‖pt χ b‖) : b ∣ a := by
  obtain rfl | b0 := eq_or_ne b 0
  · exact zero_dvd_iff.2 (Subtype.ext (funext fun χ => show pt χ a = 0 by simpa using h χ))
  refine dvd_of_zeros (good G C r) b0 ?_
  rintro c u v c0 rfl rfl χ hv
  obtain ⟨δ, -, hδ, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ex (n) : ∃ ψ : 𝔹, ∃ η ∈ ball C .univ (δ n), ψ.1 = χ.1 * η ∧ pt ψ c ≠ 0 := by
    obtain ⟨c, hc, rfl⟩ := exists_res (aff G C r) c
    by_contra! k
    exact c0 (Subtype.ext (funext fun ψ => hc.eq_zero hr.pos (.ball (hδ n)) χ.2
      (fun η h1 h2 => k ⟨_, mul_mem_ball hr.lt χ.2 h2⟩ η h1 rfl) _ ψ.2))
  choose ψ η h1 h2 h3 using ex
  have T (f : tateAlg 𝔹) : Tendsto (fun n => pt (ψ n) f) atTop (𝓝 (pt χ f)) := by
    obtain ⟨M, hM⟩ := (main G C r).2.2 f
    exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => hM _ (hδ n) _ _ _ (h1 n) (h2 n)) (by simpa using lim.const_mul M))
  have := le_of_tendsto_of_tendsto' (T u).norm ((T v).norm.const_mul M) fun n =>
    le_of_mul_le_mul_left (by simpa [mul_left_comm] using h (ψ n)) (norm_pos_iff.2 (h3 n))
  simpa [hv] using this

variable (r) in
def form (c : G →₀ C) (k : C) : tateAlg 𝔹 := res ((hol_logForm p c).sub (.const k) _ (aff G C r))

theorem pt_form (c : G →₀ C) (k : C) (χ : 𝔹) : pt χ (form r c k) = logForm c χ - k := rfl

theorem exists_path (χ : 𝔹) (η : Chars G C) : ∃ (ψ : ℕ → 𝔹) (t : ℕ → C), (∀ n, t n ≠ 0) ∧
    (∀ c k n, pt (ψ n) (form r c k) = pt χ (form r c k) + t n * logForm c η) ∧
    ∀ f, Tendsto (fun n => pt (ψ n) f) atTop (𝓝 (pt χ f)) ∧ ∃ M : ℝ, ∀ n, ‖pt (ψ n) f - pt χ f‖ ≤ M * ‖t n‖ := by
  obtain ⟨s, -, hs, hη⟩ := exists_ball η
  have p0 := Pow.inv_p_pos p
  obtain ⟨m, hm⟩ := (eventually_pow_mem_ball p C (.univ : Set G) hs (lt_min hr.pos p0)).exists
  have h1 := mem_ball_univ.1 (ball_mono (min_le_right _ _) (hm η hη))
  let ψ (n : ℕ) : 𝔹 := ⟨_, mul_mem_ball hr.lt χ.2 (pow_mem_ball hr.lt (ball_mono (min_le_left _ _) (hm η hη)) (p ^ n))⟩
  have pC : (p : C) ≠ 0 := by rwa [← norm_pos_iff, Pow.norm_p]
  refine ⟨ψ, fun n => (p : C) ^ m * (p : C) ^ n, by simp [pC], fun c k n => ?_, fun f => ?_⟩
  · simp only [pt_form, ψ, logForm_mul p, logForm_pow p, Nat.cast_pow]; ring
  obtain ⟨M, hM⟩ := (main G C r).2.2 f
  have le (n : ℕ) := hM _ (pow_pos p0 n) χ (ψ n) ((η ^ p ^ m) ^ p ^ n) (fun g _ => by
    rw [Chars.pow_apply, Units.val_pow_eq_pow_val]
    exact (Pow.pow_p_pow_le p le_rfl (Pow.inv_p_lt p).le (h1 g) n).trans
      (mul_le_of_le_one_right (pow_pos p0 n).le ((h1 g).trans (Pow.inv_p_lt p).le))) rfl
  refine ⟨tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm le ?_), M / ‖(p : C) ^ m‖, fun n => (le n).trans_eq ?_⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one p0.le (Pow.inv_p_lt p)).const_mul M
  · rw [norm_mul, ← mul_assoc, div_mul_cancel₀ _ (by simp [pC]), norm_pow, Pow.norm_p]

variable {c c' : G →₀ C} {η η' : Chars G C}

theorem simple (hη : logForm c η ≠ 0) {k : C} {u v : tateAlg 𝔹} (h : form r c k = u * v) {χ} (hu : pt χ u = 0) : pt χ v ≠ 0 := by
  obtain ⟨ψ, t, t0, e, H⟩ := exists_path χ η
  obtain ⟨-, M, hM⟩ := H u
  have : ‖logForm c η‖ ≤ M * ‖pt χ v‖ := ge_of_tendsto' ((H v).1.norm.const_mul M) fun n => by
    have := congrArg norm (e c k n)
    simp only [h, map_mul, hu, zero_mul, zero_add, norm_mul, sub_zero] at this hM
    refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 (t0 n))
    linear_combination hM n * ‖pt (ψ n) v‖ - this
  exact fun n => hη (by simpa [n] using this)

theorem squarefree_form (hη : logForm c η ≠ 0) (k : C) : Squarefree (form r c k) := fun u ⟨v, h⟩ =>
  (good G C r).isUnit fun χ n => simple hη (h.trans (mul_assoc _ _ _)) n (by simp [n])

theorem isRelPrime_form (h1 : logForm c η ≠ 0) (h2 : logForm c' η = 0) (h3 : logForm c' η' ≠ 0) (k k' : C) :
    IsRelPrime (form r c k) (form r c' k') := fun d ⟨u, hu⟩ ⟨v, hv⟩ => (good G C r).isUnit fun χ hd => by
  obtain ⟨ψ, t, t0, e, H⟩ := exists_path χ η
  refine simple h3 hv hd (tendsto_nhds_unique ((H v).1.congr fun n => ?_) tendsto_const_nhds)
  have : pt (ψ n) d ≠ 0 := fun z => by simpa [hu, hd, z, t0, h1] using e c k n
  simpa [hv, hd, h2, this] using e c' k' n

end Ball

theorem germDense_ne {χ₀ : Chars G C} (hg : Approx (ball C .univ r) g) (h0 : 0 < r) (hχ : χ₀ ∈ ball C .univ r) (ne : g χ₀ ≠ 0)
    (h : ∀ χ ∈ ball C .univ r, g χ ≠ 0 → χ ∈ X) : GermDense X := fun ε hε f hf k => by
  obtain ⟨χ, h1, h2⟩ : ∃ χ ∈ ball C .univ (min ε r), g χ ≠ 0 := by
    by_contra! n
    exact ne (hg.eq_zero h0 (.ball (lt_min hε h0)) (one_mem_ball h0.le) (fun η h _ => by rw [one_mul, n η h]) _ hχ)
  exact ⟨_, lt_min hε h0, (hf.mono (ball_mono (min_le_left _ _))).eq_zero_of_mul (hg.mono (ball_mono (min_le_right _ _)))
    (lt_min hε h0) h1 h2 fun ψ a b => k ψ (h ψ (ball_mono (min_le_right _ _) a) b) (ball_mono (min_le_left _ _) a)⟩

theorem glue (hX : GermDense X) (h : ∀ r, IsRad C r → ∃ q, Approx (ball C .univ r) q ∧ ∀ χ ∈ ball C .univ r, χ ∈ X → q χ = f χ) :
    ∃ F : Chars G C → C, Hol F ∧ ∀ χ ∈ X, F χ = f χ := by
  choose! q hq e using h
  choose s hs m using fun χ : Chars G C => exists_subset (.singleton χ)
  refine ⟨fun χ => q (s χ) χ, fun U hU => ?_, fun χ => e _ (hs χ) χ (m χ rfl)⟩
  obtain ⟨r, hr, k⟩ := exists_subset hU
  have eq {r s} (hr : IsRad C r) (hs : IsRad C s) (l : r ≤ s) := ((hq r hr).sub ((hq s hs).mono (ball_mono l))).eq_zero hr.pos hX
    (one_mem_ball hr.pos.le) fun η a b => by rw [one_mul, e r hr η b a, e s hs η (ball_mono l b) a, sub_self]
  exact ((hq r hr).mono k).congr fun χ hχ => (le_total r (s χ)).elim (fun l => sub_eq_zero.1 (eq hr (hs χ) l χ (k hχ)))
    fun l => (sub_eq_zero.1 (eq (hs χ) hr l χ (m χ rfl))).symm

theorem dvd_of_balls (hf : Hol f) (hg : Hol g) (h : ∀ r [IsRad C r], res (hg _ (aff G C r)) ∣ res (hf _ (aff G C r))) :
    ∃ q : Chars G C → C, Hol q ∧ ∀ χ, f χ = g χ * q χ := by
  have z (χ) (k : g χ = 0) : f χ = 0 := by
    obtain ⟨r, _, m⟩ := exists_subset (.singleton χ)
    simpa [k] using map_dvd (pt ⟨χ, m rfl⟩) (h r)
  by_cases! n : ∀ χ, g χ = 0
  · exact ⟨_, .const 0, by simp [z, n]⟩
  obtain ⟨χ, n⟩ := n
  obtain ⟨r, hr, m⟩ := exists_subset (.singleton χ)
  obtain ⟨q, hq, e⟩ := glue (f := f / g) (X := {χ | g χ ≠ 0}) (germDense_ne (hg _ (aff G C r)) hr.pos (m rfl) n fun _ _ => id)
    fun r _ => (of_dvd (aff G C r) (h r)).imp fun q k => ⟨k.1, fun χ a b => by rw [Pi.div_apply, k.2 χ a, mul_div_cancel_left₀ _ b]⟩
  refine ⟨q, hq, fun χ => ?_⟩
  by_cases k : g χ = 0
  · rw [z χ k, k, zero_mul]
  · rw [e χ k, Pi.div_apply, mul_div_cancel₀ _ k]

variable (G C r) in
theorem resHom_injective [hr : IsRad C r] : Function.Injective (resHom (aff G C r)) := (injective_iff_map_eq_zero _).2 fun f h =>
  Subtype.ext (funext (Hol.eq_zero f.2 (.ball hr.pos) 1 fun η k => by rw [one_mul]; exact congrArg (pt ⟨η, k⟩) h))

theorem hartogs (hf : HolOn X f) (h : ∀ r, IsRad C r → Big (pt (U := ball C .univ r)) (Subtype.val ⁻¹' X)) :
    ∃ F : Chars G C → C, Hol F ∧ ∀ χ ∈ X, F χ = f χ := by
  refine glue ?_ fun r hr => ?_
  · obtain ⟨r, hr, -⟩ := exists_isRad p C zero_lt_one
    obtain ⟨d, d0, k⟩ := h r hr 0 isPrime_zero
    obtain ⟨χ, -, -, n⟩ := (h r hr).exists_mem (good G C r) isPrime_zero d0
    obtain ⟨d, hd, rfl⟩ := exists_res (aff G C r) d
    exact germDense_ne hd hr.pos χ.2 n fun χ a => not_imp_comm.1 (k ⟨χ, a⟩)
  obtain ⟨q, k⟩ := (h r hr).hartogs (good G C r) (f := fun χ => f χ) fun χ hχ => by
    obtain ⟨a, b, ha, hb, n, e⟩ := hf _ (aff G C r) χ ⟨hχ, χ.2⟩
    exact ⟨res ha, res hb, n, fun ψ hψ => e ψ ⟨hψ, ψ.2⟩⟩
  obtain ⟨q, hq, rfl⟩ := exists_res (aff G C r) q
  exact ⟨q, hq, fun χ a => k ⟨χ, a⟩⟩

end ArtinSoluble.L.Chars.Tate
