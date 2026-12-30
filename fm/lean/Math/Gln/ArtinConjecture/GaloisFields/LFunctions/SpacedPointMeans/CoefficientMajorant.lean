import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Monomials
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PairingTailMeanProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGaloisProofs.A6Mono

abbrev ExtendedPlaces (B : Places) : Places :=
  { V := B.V ⊕ ℕ, q := Sum.elim B.q (fun n => n + 2), split := Sum.elim B.split (fun _ => False) }

variable {B : Places}

def jx : B.P ⊕ ℕ → (ExtendedPlaces B).P
  | .inl p => ⟨(.inl p.1.1, p.1.2), p.2⟩
  | .inr n => ⟨(.inr n, false, 1), fun h => Bool.noConfusion h⟩

theorem index_map_injective : Function.Injective (jx (B := B)) := by
  rintro (⟨⟨v, b⟩, hp⟩ | n) (⟨⟨v', b'⟩, hp'⟩ | n') h <;> have h' := congrArg Subtype.val h <;>
    simp [jx] at h'
  · obtain ⟨rfl, rfl⟩ := h'
    rfl
  · subst h'
    rfl

theorem nm_jx_inl (p : B.P) : nm (jx (.inl p)) = nm p := rfl
theorem nm_jx_inr (n : ℕ) : nm (jx (B := B) (.inr n)) = n + 2 := by
  simp [jx, nm, pl, deg, ExtendedPlaces]

theorem q_pos (hB : ∀ v, 2 ≤ B.q v) : ∀ v, 2 ≤ (ExtendedPlaces B).q v := by
  rintro (v | n)
  · exact hB v
  · simp

theorem placeNorm_pos_of_two_le (hB : ∀ v, 2 ≤ B.q v) (p : B.P) : 0 < nm p := pow_pos (by have := hB (pl p); omega) _

theorem len_pos (hB : ∀ v, 2 ≤ B.q v) (μ : B.P →₀ ℕ) : 0 < len μ :=
  Finset.prod_pos fun p _ => pow_pos (placeNorm_pos_of_two_le hB p) _

def lengthPNat (hB : ∀ v, 2 ≤ B.q v) (μ : B.P →₀ ℕ) : ℕ+ := ⟨len μ, len_pos hB μ⟩

def cf (hB : ∀ v, 2 ≤ B.q v) (l : B.P → ℂ) (m : ℕ+) : ℂ :=
  ∑' μ : {μ : B.P →₀ ℕ // lengthPNat hB μ = m}, term l μ.1

theorem term_sh (l : B.P → ℂ) (u : ℂ) (μ : B.P →₀ ℕ) :
    term (sh l u) μ = term l μ * (len μ : ℂ) ^ (-u) := by
  simp only [term, mono_sh μ l u]
  ring

theorem hasSum_fib (hB : ∀ v, 2 ≤ B.q v) {l : B.P → ℂ} (hl : Summable fun p => ‖l p‖) (w : ℕ+ → ℂ)
    {M : ℝ} (hw : ∀ m, ‖w m‖ ≤ M) :
    HasSum (fun m => w m * cf hB l m) (∑' μ, w (lengthPNat hB μ) * term l μ) := by
  have hn : Summable fun μ => ‖term l μ‖ := (hasSum_term l hl).2.summable
  have hs : Summable fun μ => w (lengthPNat hB μ) * term l μ := by
    refine Summable.of_norm_bounded (hn.mul_left M) fun μ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)
  have h1 := (Equiv.sigmaFiberEquiv (lengthPNat hB)).hasSum_iff.2 hs.hasSum
  refine h1.sigma fun m => ?_
  have hf : Summable fun μ : {μ : B.P →₀ ℕ // lengthPNat hB μ = m} => term l μ.1 :=
    hn.of_norm.subtype _
  have e : (fun μ : {μ : B.P →₀ ℕ // lengthPNat hB μ = m} =>
      ((fun μ => w (lengthPNat hB μ) * term l μ) ∘ Equiv.sigmaFiberEquiv (lengthPNat hB)) ⟨m, μ⟩) =
      fun μ => w m * term l μ.1 := by
    funext μ
    simp [Equiv.sigmaFiberEquiv, μ.2]
  rw [e]
  exact hf.hasSum.mul_left (w m)

theorem cf_sh_eq_mul_cpow (hB : ∀ v, 2 ≤ B.q v) (l : B.P → ℂ) (u : ℂ) (m : ℕ+) :
    cf hB (sh l u) m = cf hB l m * ((m : ℕ) : ℂ) ^ (-u) := by
  unfold cf
  rw [← tsum_mul_right]
  congr 1
  funext μ
  have h : len μ.1 = (m : ℕ) := congrArg PNat.val μ.2
  rw [term_sh, h]

def MajorantData (c : B.P → ℝ) (e : ℕ → ℝ) : (ExtendedPlaces B).P → ℂ :=
  Function.extend jx (fun s => ((Sum.elim c e s : ℝ) : ℂ)) 0

def dd (hB : ∀ v, 2 ≤ B.q v) (c : B.P → ℝ) (e : ℕ → ℝ) (m : ℕ+) : ℝ :=
  ∑' μ : {μ : (ExtendedPlaces B).P →₀ ℕ // lengthPNat (q_pos hB) μ = m}, ‖term (MajorantData c e) μ.1‖

theorem majorantCoeff_nonneg (hB : ∀ v, 2 ≤ B.q v) (c : B.P → ℝ) (e : ℕ → ℝ) (m : ℕ+) : 0 ≤ dd hB c e m :=
  tsum_nonneg fun _ => norm_nonneg _

theorem norm_npow (n : ℕ) (hn : 0 < n) (z : ℂ) : ‖(n : ℂ) ^ (-z)‖ = (n : ℝ) ^ (-z.re) := by
  rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]

structure IsMajorantPair (c : B.P → ℝ) (e : ℕ → ℝ) : Prop where
  c0 : ∀ p, 0 ≤ c p
  e0 : ∀ n, 0 ≤ e n
  cs : ∀ x : ℝ, 0 < x → Summable fun p => c p * (nm p : ℝ) ^ (-x)
  es : ∀ x : ℝ, 0 < x → Summable fun n : ℕ => e n * ((n + 2 : ℕ) : ℝ) ^ (-x)

def expo (c : B.P → ℝ) (e : ℕ → ℝ) (z : ℂ) : ℂ :=
  (∑' p, (c p : ℂ) * (nm p : ℂ) ^ (-z)) + ∑' n : ℕ, (e n : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-z)

theorem hasSum_majorantCoeff_exp (hB : ∀ v, 2 ≤ B.q v) {c : B.P → ℝ} {e : ℕ → ℝ} (hM : IsMajorantPair c e) {z : ℂ} (hz : 0 < z.re) :
    HasSum (fun m => (dd hB c e m : ℂ) * ((m : ℕ) : ℂ) ^ (-z)) (exp (expo c e z)) := by
  have hval : ∀ q, ((‖MajorantData c e q‖ : ℝ) : ℂ) = MajorantData c e q := by
    intro q
    by_cases hq : ∃ s, jx s = q
    · obtain ⟨s, rfl⟩ := hq
      rw [MajorantData, index_map_injective.extend_apply]
      rcases s with p | n
      · simp [abs_of_nonneg (hM.c0 p)]
      · simp [abs_of_nonneg (hM.e0 n)]
    · simp [MajorantData, Function.extend_apply' _ _ _ hq]
  have h0 : ∀ q, q ∉ Set.range (jx (B := B)) → sh (MajorantData c e) z q = 0 := fun q hq => by
    simp [sh, MajorantData, Function.extend_apply' _ _ _ hq]
  have e1 : (fun p => sh (MajorantData c e) z (jx (.inl p))) = fun p => (c p : ℂ) * (nm p : ℂ) ^ (-z) := by
    funext p
    simp only [sh, MajorantData, index_map_injective.extend_apply, Sum.elim_inl, nm_jx_inl]
  have e2 : (fun n => sh (MajorantData c e) z (jx (B := B) (.inr n))) = fun n : ℕ => (e n : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-z) := by
    funext n
    simp only [sh, MajorantData, index_map_injective.extend_apply, Sum.elim_inr, nm_jx_inr]
  have s1 : Summable fun p => ‖(c p : ℂ) * (nm p : ℂ) ^ (-z)‖ :=
    (hM.cs _ hz).congr fun p => by
      rw [norm_mul, norm_npow _ (placeNorm_pos_of_two_le hB p), Complex.norm_real, Real.norm_of_nonneg (hM.c0 p)]
  have s2 : Summable fun n : ℕ => ‖(e n : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-z)‖ :=
    (hM.es _ hz).congr fun n => by
      rw [norm_mul, norm_npow _ (by omega), Complex.norm_real, Real.norm_of_nonneg (hM.e0 n)]
  have hs : HasSum (sh (MajorantData c e) z) (expo c e z) :=
    (index_map_injective.hasSum_iff h0).1 (HasSum.sum (f := sh (MajorantData c e) z ∘ jx)
      (by simpa [Function.comp_def, e1] using s1.of_norm.hasSum)
      (by simpa [Function.comp_def, e2] using s2.of_norm.hasSum))
  have hn : Summable fun q => ‖sh (MajorantData c e) z q‖ := summable_norm_iff.2 hs.summable
  have h := hasSum_fib (q_pos hB) hn (fun _ => 1) (M := 1) (fun _ => by simp)
  simp only [one_mul, cf_sh_eq_mul_cpow] at h
  rw [(hasSum_term _ hn).1.tsum_eq, hs.tsum_eq] at h
  refine h.congr_fun fun m => ?_
  congr 1
  simp only [dd, cf, Complex.ofReal_tsum]
  congr 1
  funext μ
  rw [norm_term_eq]
  simp only [hval]

theorem norm_term_le (hB : ∀ v, 2 ≤ B.q v) {c : B.P → ℝ} (e : ℕ → ℝ) {x : ℝ} {l : B.P → ℂ}
    (hl : ∀ p, ‖l p‖ ≤ c p * (nm p : ℝ) ^ (-x)) (μ : B.P →₀ ℕ) :
    ‖term l μ‖ ≤ ‖term (MajorantData c e) (μ.mapDomain fun p => jx (.inl p))‖ * (len μ : ℝ) ^ (-x) := by
  have hi : Function.Injective fun p : B.P => jx (B := B) (.inl p) := index_map_injective.comp Sum.inl_injective
  have hf : fact (μ.mapDomain fun p => jx (B := B) (.inl p)) = fact μ :=
    Finsupp.prod_mapDomain_index_inj hi
  rw [norm_term, norm_term, hf, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [mono, mono, Finsupp.prod_mapDomain_index_inj hi, len]
  simp only [Finsupp.prod, norm_prod, norm_pow, Nat.cast_prod, Nat.cast_pow]
  rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity), ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p _ => ?_
  have h := hl p
  rw [MajorantData, index_map_injective.extend_apply, Sum.elim_inl, Complex.norm_real, Real.norm_eq_abs,
    ← Real.rpow_natCast ((nm p : ℝ)) (μ p), ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm ((μ p : ℕ) : ℝ) (-x),
    Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) _

theorem norm_coeff_le_majorantCoeff_mul_rpow (hB : ∀ v, 2 ≤ B.q v) {c : B.P → ℝ} {e : ℕ → ℝ} (hM : IsMajorantPair c e) {x : ℝ} (hx : 0 < x) {l : B.P → ℂ}
    (hl : ∀ p, ‖l p‖ ≤ c p * (nm p : ℝ) ^ (-x)) (m : ℕ+) :
    ‖cf hB l m‖ ≤ dd hB c e m * ((m : ℕ) : ℝ) ^ (-x) := by
  have hls : Summable fun p => ‖l p‖ := (hM.cs x hx).of_nonneg_of_le (fun _ => norm_nonneg _) hl
  have hs : Summable fun μ : {μ : B.P →₀ ℕ // lengthPNat hB μ = m} => ‖term l μ.1‖ :=
    (hasSum_term l hls).2.summable.subtype _
  have hL : Summable fun μ : {μ : (ExtendedPlaces B).P →₀ ℕ // lengthPNat (q_pos hB) μ = m} => ‖term (MajorantData c e) μ.1‖ := by
    have hzero : ∀ q, q ∉ Set.range (jx (B := B)) → ‖sh (MajorantData c e) (x : ℂ) q‖ = 0 := fun q hq => by
      simp [sh, MajorantData, Function.extend_apply' _ _ _ hq]
    have hsh : Summable fun q => ‖sh (MajorantData c e) (x : ℂ) q‖ := by
      refine (index_map_injective.summable_iff hzero).1 ((Summable.sum (f := (fun q => ‖sh (MajorantData c e) (x : ℂ) q‖) ∘ jx) ?_ ?_))
      · refine (hM.cs x hx).congr fun p => ?_
        simp only [Function.comp_apply, sh, MajorantData, index_map_injective.extend_apply, Sum.elim_inl, nm_jx_inl, norm_mul,
          norm_npow _ (placeNorm_pos_of_two_le hB p), Complex.norm_real, Real.norm_of_nonneg (hM.c0 p), Complex.ofReal_re]
      · refine (hM.es x hx).congr fun n => ?_
        simp only [Function.comp_apply, sh, MajorantData, index_map_injective.extend_apply, Sum.elim_inr, nm_jx_inr, norm_mul,
          norm_npow _ (Nat.succ_pos (n + 1)), Complex.norm_real, Real.norm_of_nonneg (hM.e0 n), Complex.ofReal_re]
    have h := ((hasSum_term _ hsh).2.summable.subtype {μ | lengthPNat (q_pos hB) μ = m})
    refine (h.mul_right (((m : ℕ) : ℝ) ^ x)).congr fun μ => ?_
    have h' : len μ.1 = (m : ℕ) := congrArg PNat.val μ.2
    simp only [Function.comp_apply, term_sh, h', norm_mul, norm_npow _ m.pos, Complex.ofReal_re]
    rw [mul_assoc, ← Real.rpow_add (by exact_mod_cast m.pos), neg_add_cancel, Real.rpow_zero, mul_one]
  have hi : Function.Injective fun p : B.P => jx (B := B) (.inl p) := index_map_injective.comp Sum.inl_injective
  have hlen : ∀ μ : B.P →₀ ℕ, len (μ.mapDomain fun p => jx (B := B) (.inl p)) = len μ := fun μ =>
    Finsupp.prod_mapDomain_index_inj hi
  let emb : {μ : B.P →₀ ℕ // lengthPNat hB μ = m} → {μ : (ExtendedPlaces B).P →₀ ℕ // lengthPNat (q_pos hB) μ = m} :=
    fun μ => ⟨μ.1.mapDomain fun p => jx (.inl p), PNat.eq ((hlen μ.1).trans (congrArg PNat.val μ.2))⟩
  have hemb : Function.Injective emb := fun a b h =>
    Subtype.ext (Finsupp.mapDomain_injective hi (congrArg Subtype.val h))
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [dd, ← tsum_mul_right]
  refine Summable.tsum_le_tsum_of_inj emb hemb (fun _ _ => by positivity) (fun μ => ?_) hs (hL.mul_right _)
  have h' : len μ.1 = (m : ℕ) := congrArg PNat.val μ.2
  have := norm_term_le hB e hl μ.1
  rw [h'] at this
  exact this

section cuts
variable {B : Base}
def tail (l : B.P → ℂ) (Y : ℝ) : ℂ := exp (∑' p, l p) - ArtinGalois.A6.lengthTruncatedExponential l Y

def tailCutoffWeight (Y : ℝ) (m : ℕ+) : ℂ := 1 - (η₀ (Real.log ((m : ℕ) / Y)) : ℂ)

theorem η₀_mem (ν : ℝ) : 0 ≤ η₀ ν ∧ η₀ ν ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem norm_cutoffWeight_le_one (Y : ℝ) (m : ℕ+) : ‖tailCutoffWeight Y m‖ ≤ 1 := by
  have h := η₀_mem (Real.log ((m : ℕ) / Y))
  rw [tailCutoffWeight, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem lt_of_wY_ne_zero {Y : ℝ} (hY : 0 < Y) {m : ℕ+} (h : tailCutoffWeight Y m ≠ 0) : Y < (m : ℕ) := by
  by_contra hc
  have hm : (0 : ℝ) < (m : ℕ) := by exact_mod_cast m.pos
  have : Real.log ((m : ℕ) / Y) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one hY).2 (not_lt.1 hc))
  exact h (by simp [tailCutoffWeight, η₀, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 1 - Real.log ((m : ℕ) / Y) by linarith)])

theorem hasSum_cutExp (hA : B.toPlaces.HasBoundedNormMultiplicity) {l : B.P → ℂ} {Y : ℝ} (hY : 0 < Y) :
    HasSum (fun μ => (η₀ (Real.log (len μ / Y)) : ℂ) * term l μ) (ArtinGalois.A6.lengthTruncatedExponential l Y) := by
  have hsupp : (Function.support fun μ : B.P →₀ ℕ => (η₀ (Real.log (len μ / Y)) : ℂ) * term l μ).Finite := by
    refine ((finite_le hA (Y * Real.exp 1)).2).subset fun μ hμ => ?_
    show (len μ : ℝ) ≤ _
    by_contra hc
    have hl : 1 ≤ Real.log (len μ / Y) := by
      rw [Real.le_log_iff_exp_le (div_pos (by exact_mod_cast len_pos hA.1 μ) hY), le_div_iff₀ hY]
      linarith [not_le.1 hc]
    exact hμ (by simp [η₀, Real.smoothTransition.zero_of_nonpos (show 1 - Real.log (len μ / Y) ≤ 0 by linarith)])
  have he : ArtinGalois.A6.lengthTruncatedExponential l Y = ∑ᶠ μ : B.P →₀ ℕ, (η₀ (Real.log (len μ / Y)) : ℂ) * term l μ := by
    simp only [ArtinGalois.A6.lengthTruncatedExponential, term, mul_div_assoc]
  rw [he, finsum_eq_sum _ hsupp]
  exact hasSum_sum_of_ne_finset_zero fun μ hμ => by
    simpa [or_iff_not_imp_left] using hμ

theorem hasSum_tail (hA : B.toPlaces.HasBoundedNormMultiplicity) {l : B.P → ℂ} (hl : Summable fun p => ‖l p‖) {Y : ℝ} (hY : 0 < Y) :
    HasSum (fun m => tailCutoffWeight Y m * cf hA.1 l m) (tail l Y) := by
  have h := (hasSum_term l hl).1.sub (hasSum_cutExp hA (l := l) hY)
  have e : ∀ μ, tailCutoffWeight Y (lengthPNat hA.1 μ) * term l μ = term l μ - (η₀ (Real.log (len μ / Y)) : ℂ) * term l μ :=
    fun μ => by simp only [tailCutoffWeight, lengthPNat, PNat.mk_coe]; ring
  have h2 := hasSum_fib hA.1 hl (tailCutoffWeight Y) (norm_cutoffWeight_le_one Y)
  rwa [tsum_congr e, h.tsum_eq] at h2

theorem norm_cutExp_le_exp_tsum (hA : B.toPlaces.HasBoundedNormMultiplicity) {l : B.P → ℂ} (hl : Summable fun p => ‖l p‖) {Y : ℝ} (hY : 0 < Y) :
    ‖ArtinGalois.A6.lengthTruncatedExponential l Y‖ ≤ Real.exp (∑' p, ‖l p‖) := by
  rw [← (hasSum_cutExp hA hY).tsum_eq]
  refine tsum_of_norm_bounded (hasSum_term l hl).2 fun μ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (η₀_mem _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (η₀_mem _).2

end cuts
end ArtinGaloisProofs.PairingTailMeanProof
