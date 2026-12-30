import Gln.GaussianModel.AllRanks.Growth.FirstFamily
import Gln.GaussianModel.AllRanks.Growth.Stepanov
import Gln.GaussianModel.AllRanks.Heights.FarHeight.Flow
import Gln.GaussianModel.AllRanks.DegreeOnePrimes.Mertens
import Gln.GaussianModel.AllRanks.DegreeOnePrimes.PrimeDivisor

noncomputable section

namespace Grand.Growth

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far Finset Real
open GaussianFoundations.Integers (constants)
open FPrime (mem_window)
open scoped NumberField

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] (H : FarHeight (matrices L) n) {ι κ I : Type} [Finite ι] [Finite κ] [Fintype I] {θ θ' ξ C ε ε' w ρ : ℝ}

def primesAt (θ ξ : ℝ) (k : ℕ) : Finset (FPrime (Fld n)) := FPrime.window _ θ (log (H.side k ^ n) - (ξ + θ))

variable (L) in
def depthAt (θ ξ : ℝ) (p : FPrime (Fld n)) : L.Div := (θ * exp ξ * log (p.p : ℕ)) • (FPrime.divisors (matrices L) (embeddingInAlgebraicClosure₂ n)).div p

def window (θ ξ : ℝ) : H.world.Div := Classical.epsilon fun V => ∀ k, H.limit.term k V = ∑ p ∈ primesAt H θ ξ k, depthAt L θ ξ p

omit [Arith L] in
theorem prime_mono {P : Type} (D : PrimeDivisors L P) (p) {a b : ℝ} (l : a ≤ b) : a • D.div p ≤ b • D.div p :=
  sub_nonneg.1 (sub_smul b a (D.div p) ▸ Reduction.prime_nonneg D p (sub_nonneg.2 l))

theorem log_prime_pos (p : Nat.Primes) : 0 < log (p : ℕ) := log_pos (mod_cast p.2.one_lt)

theorem posDiv_depthAt (z : 0 < θ) (ξ) (p : FPrime (Fld n)) : PosDiv (depthAt L θ ξ p) := Reduction.posDiv_prime _ p (by have := log_prime_pos p.p; positivity)

theorem ddeg_depthAt_eq_mul_log (θ ξ) (p : FPrime (Fld n)) : ddeg (depthAt L θ ξ p) = θ * exp ξ * log (p.p : ℕ) := by rw [depthAt, map_smul, PrimeDivisors.divisorDegree_div, smul_eq_mul, mul_one]

theorem depthAt_le {c} (l : fdeg n * θ * exp ξ ≤ c) (p : FPrime (Fld n)) : depthAt L θ ξ p ≤ (c * log (p.p : ℕ)) • p.div (matrices L) (embeddingInAlgebraicClosure₂ n) := by
  rw [p.smul_div_eq]
  exact prime_mono _ p ((le_div_iff₀' (mod_cast fieldDegree_pos n)).2 (by rw [← mul_assoc, ← mul_assoc]; gcongr))

theorem tendsto_depthAt (z : 0 < θ) (ξ) : Tendsto (fun p : FPrime (Fld n) => ddeg (depthAt L θ ξ p)) cofinite atTop := by
  simpa only [ddeg_depthAt_eq_mul_log] using (FPrime.tendsto_log (F := Fld n)).const_mul_atTop (by positivity)

theorem ddeg_sum_primes_mem (z : 0 < θ) (ξ k) : letI m := θ * ∑ p ∈ primesAt H θ ξ k, log (p.p : ℕ) / (p.p : ℕ)
    ddeg (∑ p ∈ primesAt H θ ξ k, depthAt L θ ξ p) / H.side k ^ n ∈ Set.Icc (exp (-θ) * m) m := by
  have e (p : FPrime (Fld n)) : ddeg (depthAt L θ ξ p) / H.side k ^ n = exp (ξ + log (p.p : ℕ) - log (H.side k ^ n)) * (θ * (log (p.p : ℕ) / (p.p : ℕ))) := by
    have ⟨_, _⟩ := And.intro p.p.2.pos (H.side_pos k)
    rw [ddeg_depthAt_eq_mul_log, exp_sub, exp_add, exp_log (by positivity), exp_log (by positivity)]; field_simp
  simp only [map_sum, sum_div, mul_sum, e]
  exact ⟨sum_le_sum fun p m => by gcongr; linarith [(mem_window.1 m).1],
    sum_le_sum fun p m => mul_le_of_le_one_left (by positivity) (exp_le_one_iff.2 (by linarith [(mem_window.1 m).2]))⟩

variable [NeZero n]

theorem tendsto_start (c : ℝ) : Tendsto (fun k => log (H.side k ^ n) - c) H.𝒰 atTop :=
  (tendsto_log_atTop.comp ((tendsto_pow_atTop (NeZero.ne n)).comp H.tendsto_side)).atTop_add tendsto_const_nhds

theorem eventually_primesAt {P : FPrime (Fld n) → Prop} (h : ∀ᶠ p in cofinite, P p) (θ ξ) : ∀ᶠ k in H.𝒰, ∀ p ∈ primesAt H θ ξ k, P p :=
  ((Set.Finite.eventually_all h).2 fun p _ => (tendsto_start H (ξ + θ)).eventually_gt_atTop (log (p.p : ℕ))).mono
    fun _ h p m => by_contra fun no => (h p no).not_ge (mem_window.1 m).1

theorem term_window (z : 0 < θ) (ξ) : ∀ k, H.limit.term k (window H θ ξ) = ∑ p ∈ primesAt H θ ξ k, depthAt L θ ξ p := by
  refine Classical.epsilon_spec (H.limit.exists_div (fun k => ∑ p ∈ primesAt H θ ξ k, depthAt L θ ξ p) (C := θ * (θ + 1)) ?_)
  filter_upwards [((FPrime.tendsto_sum (Fld n) z.le).comp (tendsto_start H (ξ + θ))).eventually_le_const (lt_add_one θ)] with k le
  have nn := sum_nonneg fun p (_ : p ∈ primesAt H θ ξ k) => (posDiv_depthAt (L := L) z ξ p).nonneg
  rw [abs_of_nonneg nn]
  exact (div_le_div_of_nonneg_left (divisor_degree_nonneg nn) (pow_pos (H.side_pos k) n) (H.le_unit k)).trans ((ddeg_sum_primes_mem H z ξ k).2.trans (mul_le_mul_of_nonneg_left le z.le))

theorem window_nonneg (z : 0 < θ) (ξ) : 0 ≤ window H θ ξ :=
  H.limit.div_nonneg_iff.2 fun k => term_window H z ξ k ▸ sum_nonneg fun p _ => (posDiv_depthAt z ξ p).nonneg

class IsSmall : Prop where
  excess_eq (k) : H.excess k = H.excess 0

variable [IsSmall H]

theorem exp_mul_sq_div_le_ddeg_window (z : 0 < θ) (ξ) : exp (-θ) * (θ * θ) / H.excess 0 ≤ ddeg (window H θ ξ) :=
  le_of_tendsto_of_tendsto' (((((FPrime.tendsto_sum (Fld n) z.le).comp (tendsto_start H (ξ + θ))).const_mul θ).const_mul _).div_const _)
    (H.limit.tendsto_divisorDegree _) fun k => by
      rw [term_window H z, FarHeight.unit, ← div_div, IsSmall.excess_eq k]; exact div_le_div_of_nonneg_right (ddeg_sum_primes_mem H z ξ k).1 (H.excess_pos 0).le

theorem posDiv_window (z : 0 < θ) (ξ) : PosDiv (window H θ ξ) := ⟨window_nonneg H z ξ, (exp_mul_sq_div_le_ddeg_window H z ξ).trans_lt' (by have := H.excess_pos 0; positivity)⟩

theorem windows (z : 0 < θ) (o : θ ≤ 2⁻¹) {ξ : ℕ → ℝ} (far : Pairwise fun b c => 1 ≤ |ξ b - ξ c|) : Windows (fun b => window H θ (ξ b)) (2⁻¹ * (θ * θ) / H.excess 0) := by
  have := H.excess_pos 0
  refine ⟨by positivity, fun _ => window_nonneg H z _, fun b => (exp_mul_sq_div_le_ddeg_window H z _).trans' (by gcongr; linarith [add_one_le_exp (-θ)]),
    fun b c ne => H.limit.div_ext fun k => ?_⟩
  have nn (ξ p) := (posDiv_depthAt (L := L) (n := n) z ξ p).nonneg
  rw [H.limit.term_inf, term_window H z, term_window H z, map_zero]
  refine Reduction.inf_sum_eq_zero (sum_nonneg fun p _ => nn _ p) fun p m => (inf_comm ..).trans (Reduction.inf_sum_eq_zero (nn _ p) fun q m' =>
    Reduction.prime_inf _ (by positivity) (by positivity) ?_)
  rintro rfl
  have ⟨⟨_, _⟩, _, _⟩ := And.intro (mem_window.1 m) (mem_window.1 m')
  exact (far ne).not_gt (abs_lt.2 ⟨by linarith, by linarith⟩)

section
variable {H} {X X' : ℕ → L.Sub ι} {Z Z' : H.world.Sub ι} (z : 0 < θ) (x : H.limit.To X Z) (x' : H.limit.To X' Z')
include z x x'

theorem distAt_window_le {e : ℕ → ℝ} (lim : Tendsto e H.𝒰 (𝓝 ε)) (h : ∀ᶠ k in H.𝒰, ∀ p ∈ primesAt H θ ξ k, distAt (depthAt L θ ξ p) (X k) (X' k) ≤ e k) :
    distAt (window H θ ξ) Z Z' ≤ ε := by
  refine le_of_tendsto_of_tendsto (x.tendsto_distAt x' (posDiv_window H z ξ).pos.ne') lim ?_
  filter_upwards [h, (H.limit.tendsto_divisorDegree _).eventually_const_lt (posDiv_window H z ξ).pos] with k h pos
  refine le_of_mul_le_mul_left ?_ ((div_pos_iff_of_pos_right (H.unit_pos k)).1 pos)
  rw [term_window H z, mul_distAt_sum _ _ (fun p _ => (posDiv_depthAt z ξ p).nonneg) fun _ _ _ _ => Reduction.prime_inf _ (by positivity) (by positivity), map_sum, sum_mul]
  exact sum_le_sum fun p m => mul_le_mul_of_nonneg_left (h p m) (posDiv_depthAt z ξ p).pos.le

theorem rankExcess_red_window_le (h : ∀ᶠ k in H.𝒰, ∀ p ∈ primesAt H θ ξ k, exc (red (depthAt L θ ξ p) (X k)) (red _ (X' k)) ≤ ε) : exc (red (window H θ ξ) Z) (red _ Z') ≤ ε := by
  have := distAt_window_le z x x' ((x'.tendsto_rk.sub x.tendsto_rk).const_add (2 * ε)) <| h.mono fun k h p m => by
    rw [distAt_eq (posDiv_depthAt z ξ p), dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq]; linarith [h p m]
  rw [distAt_eq (posDiv_window H z ξ), dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq] at this; linarith

end

section Values
omit [IsSmall H] [NeZero n]
variable {Y : FarRule L n ι} (x : FarPoint n)

theorem Rule.invariant_scale (Y : FarRule L n ι) (ξ) : invariants (constants L).incl (x.model (matrices L)) (Y.val (constants L).incl ((x.model (matrices L)).scale ξ)) :=
  invariants_relabel_le (Pos.exp ξ * ·) (fun _ l => Real.exp ξ • l) (Y.invariants_val _ _)

theorem Rule.frob_val (Y : FarRule L n ι) (t ξ) :
    frob L t (Y.val (constants L).incl ((x.model (matrices L)).scale ξ)) = Y.val (constants L).incl ((x.model (matrices L)).scale (t + ξ)) := by
  have inv := Y.invariants_val (constants L).incl (x.model (matrices L))
  have key (ξ) : frob L ξ (Y.val (constants L).incl (x.model (matrices L))) = Y.val (constants L).incl ((x.model (matrices L)).scale ξ) :=
    Rule.eq_val fun _ _ A => (FarPoint.gap_frob inv _ ξ).trans_le (A.gap_le ..)
  rw [← key, ← key, (closedFlow L).add _ _ (FarPoint.intClosure_invariant inv)]

theorem Rule.Gives.to_flow {A : (Sht (matrices L) n).Sub ι} (h : Y.Gives A) (ξ) :
    H.limit.To (fun k => Y.val (constants L).incl (((H.pt k).model (matrices L)).scale ξ)) (H.emb (Sht.flow _ n ξ A)) := by
  rw [FarHeight.to_emb_iff, Y.ultralimit_val_eq_val_comp, IsGeneric.emb_flow]; exact h _

end Values

variable (L n) in
def frobOn (t : ℝ) : SitedFieldEmbedding (legField L n).lin L := (frob L t).after (legField L n).incl fun _ _ Z => legField_le_closure L n ((legField L n).incl_mem Z)

def upper (t : ℝ) : SitedFieldEmbedding (legField L n).lin H.world := H.emb.comp ((Sht.flow _ n t).comp (Sht.leg₂ L n).toSitedFieldEmbedding)

def Thick (Z : (legField L n).lin.Sub ι) (ε θ : ℝ) : Prop :=
  ∀ θ' ∈ Set.Ioc 0 θ, ∀ ξ, ∀ t ≥ 0, dist (red (window H θ' ξ) (upper H t Z)) (red _ (H.diag (frobOn L n (ξ + t) Z))) ≤ ε

namespace Thick

variable {H} {Z Z' : (legField L n).lin.Sub ι}

omit [IsSmall H]

theorem mono (h : Thick H Z ε θ) (l : ε ≤ ε') (l' : θ' ≤ θ) : Thick H Z ε' θ' := fun _ m ξ t z => (h _ ⟨m.1, m.2.trans l'⟩ ξ t z).trans l

protected theorem top : Thick H (⊤ : (legField L n).lin.Sub ι) 0 θ := by simp [Thick]

theorem _root_.Grand.Growth.dist_le_of_le {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {X X' Z : α} (r : rk X = rk Z) (l : X ≤ X' ∨ X' ≤ X) : dist X Z ≤ 2 * dist X' Z := by
  have := abs_le.1 (abs_rk_sub_le X' Z)
  obtain l | l := l <;> linarith [dist_of_le l, dist_triangle X X' Z, dist_comm X X']

protected theorem inf (h : Thick H Z ε θ) (h' : Thick H Z' ε' θ) : Thick H (Z ⊓ Z') (ε + ε') θ := fun c m ξ t z => by
  have ⟨a, b⟩ := And.intro (h c m ξ t z) (h' c m ξ t z)
  simp only [dist_eq_two_mul_excess, Spec.rk_eq, Emb.rk_eq] at a b ⊢
  simp only [Hom.map_inf]
  grw [red_inf (H.neutral_diag _) (H.neutral_diag _), le_inf ((red _).mono (inf_le_left (a := upper H t Z) (b := upper H t Z'))) ((red (window H c ξ)).mono inf_le_right), excess_inf_inf]; linarith

protected theorem finsetInf {α : Type*} {s : Finset α} {Z : α → (legField L n).lin.Sub ι} (h : ∀ b, Thick H (Z b) ε θ) : Thick H (s.inf Z) (#s * ε) θ := by
  induction s using Finset.cons_induction with
  | empty => simpa using .top
  | cons a s n ih => rw [inf_cons, card_cons]; exact ((h a).inf ih).mono (by push_cast; linarith) le_rfl

end Thick

def thick : SubField (legField L n).lin where
  Mem Z := ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, Thick H Z ε θ
  top _ p := .of_forall fun _ => Thick.top.mono p.le le_rfl
  inf h h' ε p := ((h _ (half_pos p)).and (h' _ (half_pos p))).mono fun _ h => add_halves ε ▸ h.1.inf h.2
  map {_ _ _ _ f Z} h ε p := (h _ (half_pos p)).mono fun _ h c m ξ t z => by
    grw [dist_le_of_le (X' := (red _ (upper H t Z)).map f) (by simp only [Spec.rk_eq, Emb.rk_eq]) (.inr (by rw [Hom.map_map]; exact (red _).map_le _ f))]
    grw [Hom.map_map, Hom.map_map, red_map f (H.neutral_diag _), dist_map_le, h c m ξ t z]; linarith
  comap {_ _ _ _ f Z} h ε p := (h _ (half_pos p)).mono fun _ h c m ξ t z => by
    grw [dist_le_of_le (X' := (red _ (upper H t Z)).comap f) (by simp only [Spec.rk_eq, Emb.rk_eq]) (.inl (by rw [Hom.map_comap]; exact (red _).comap_le _ f))]
    grw [Hom.map_comap, Hom.map_comap, red_comap f (H.neutral_diag _), dist_comap_le, h c m ξ t z]; linarith
  closed ι _ := isClosed_of_closure_subset fun Z h ε p => by
    obtain ⟨Z', k, d⟩ := Metric.mem_closure_iff.1 h (ε / 3) (by positivity)
    filter_upwards [k (ε / 3) (by positivity)] with θ k c m ξ t z
    grw [dist_triangle4 _ (red _ (upper H t Z')) (red _ (H.diag (frobOn L n (ξ + t) Z'))), k c m ξ t z, Spec.dist_le, Spec.dist_le]
    simp only [Emb.dist_eq]; linarith [dist_comm Z Z']
  perm_mem g _ h ε p := (h ε p).mono fun _ h c m ξ t z => by simpa only [SitedFieldEmbedding.map_perm, ← distAt_eq (posDiv_window H m.1 ξ), distAt_perm] using h c m ξ t z

theorem Rule.exists_thick (Y : FarRule L n Unit) : ∃ K > (0 : ℝ), ∀ {ε w} (_ : Approx Y ε w) {X g} {α : Fin n → 𝓞 (Fld n)} {η θ Z}, 0 < ε → Shaped X g → 0 ≤ η → K * w * θ ≤ ε →
    (legField L n).incl Z = Y.val (constants L).incl ((FarPoint.model (matrices L) ⟨g, intDir α⟩).scale η) → Thick H Z (7 * ε) θ := by
  obtain ⟨N, K, ne, K1, box⟩ := exists_boxed Y.labels
  refine ⟨8 + 6 * K ^ 2 * fdeg n, by positivity, fun {ε w} A {X g α η θ Z} e s η0 small eq c m ξ t t0 => ?_⟩
  set x : FarPoint n := ⟨g, intDir α⟩
  have c0 := m.1
  have mem := (legField L n).incl_mem Z
  rw [← distAt_eq (posDiv_window H c0 ξ), show upper H t Z = H.emb (Sht.leg₂ L n (frob L t ((legField L n).incl Z))) from congrArg _ (Sht.flow_leg₂ mem t)]
  refine distAt_window_le c0 (H.to_values (Sht.hasValues_leg₂ n (legField_frob mem t))) (H.to_diag _) tendsto_const_nhds ?_
  let T (s : ℝ) := (x.model (matrices L)).scale s
  have neutral : IsNeutral (constants L).incl := fun _ _ => (constants L).incl_mem
  obtain ⟨B, B0, size⟩ := exists_size_model (matrices L) Y.labels x (ξ + t + η)
  filter_upwards [eventually_primesAt H (((tendsto_depthAt (L := L) c0 ξ).eventually_ge_atTop (2 * (w * B) / ε)).and
    (FPrime.tendsto_p.eventually_gt_atTop N)) c ξ] with k big p win
  have v := posDiv_depthAt (L := L) c0 ξ p
  have loss := A.loss_le neutral v B0 size e (big p win).1
  have lucas := lucas_model (matrices L) box ne s α (big p win).2 v (θ := fdeg n * c) (by positivity) (ξ := ξ + t + η)
    ((depthAt_le (by gcongr; linarith) p).trans (p.smul_div_le _ _ (by positivity))) fun c => FPrime.fermat v.nonneg (depthAt_le le_rfl p) (p.coe_mem c)
  have close := A.dist_le_of_close (constants L).incl (h := 2 * c) (T := T (log (H.side k ^ n) + (t + η))) (T' := T (ξ + t + η + (1 : ℕ) * log (p.p : ℕ)))
    (Close.of_akin fun w => (x.akin_model_scale _ _ _ w).mono (by
      have ⟨_, _⟩ := mem_window.1 win
      gcongr; exact abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)) (by positivity)
  rw [show frobOn L n (ξ + t) Z = frob L (ξ + t) ((legField L n).incl Z) from rfl, eq, H.density_eq]
  simp only [Rule.frob_val]
  grw [distAt_triangle v _ (Y.val (constants L).incl (T (ξ + t + η + (1 : ℕ) * log (p.p : ℕ)))), distAt_le_dist v, close, distAt_comm v, A.distAt_le neutral v (by positivity) (lucas 1)]
  have := abs_le.1 (A.test_add_loss_le (constants L).incl v (by positivity) (lucas 1))
  have w0 := A.uses.nonneg
  grw [← m.2] at small
  linarith [A.test_scale (W := matrices L) x (ξ + t + η) (ξ + t + η + (1 : ℕ) * log (p.p : ℕ))]

end Grand.Growth
