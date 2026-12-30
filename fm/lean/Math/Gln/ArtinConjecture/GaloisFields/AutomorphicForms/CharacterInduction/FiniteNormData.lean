import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AutomorphicInductionCharacters
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate
variable {F : Type} [Field F] [NumberField F]

theorem ae_refl (a : Dat F) : EqAtAlmostAllPlaces a a := Filter.Eventually.of_forall fun _ _ _ => rfl

theorem ae_symm {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces b a := h.mono fun _ hv m hm => (hv m hm).symm

theorem ae_trans {a b c : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c :=
  (h.and h').mono fun _ hv m hm => (hv.1 m hm).trans (hv.2 m hm)

theorem ae_mul {a b c d : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces c d) : EqAtAlmostAllPlaces (a * c) (b * d) :=
  (h.and h').mono fun v hv m hm => by simp only [Pi.mul_apply, hv.1 m hm, hv.2 m hm]

theorem ae_sub {a b c d : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces c d) : EqAtAlmostAllPlaces (a - c) (b - d) :=
  (h.and h').mono fun v hv m hm => by simp only [Pi.sub_apply, hv.1 m hm, hv.2 m hm]

theorem ae_star {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (star a) (star b) :=
  h.mono fun v hv m hm => by simp only [Pi.star_apply, hv m hm]

theorem bd_of_le {a : Dat F} {C : ℝ} (h : ∀ v m, 0 < m → ‖a v m‖ ≤ C) : Bd (1 / 2) a :=
  ⟨C, fun v m hm => (h v m hm).trans (by simp)⟩

theorem bd_mono {ϑ ϑ' : ℝ} (hle : ϑ' ≤ ϑ) {a : Dat F} (h : Bd ϑ a) : Bd ϑ' a := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun v m hm => (hC v m hm).trans ?_⟩
  have hq := ArtinGaloisProofs.e_adj.one_lt_residueCard₁₈ v
  refine (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (zero_le_one.trans hq.le) _)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq.le ?_) (le_max_right C 0)
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)

def HasPositiveBound (a : Dat F) : Prop := ∃ ϑ : ℝ, 0 < ϑ ∧ Bd ϑ a

theorem exists_common_bound_of_HB {a b : Dat F} (ha : HasPositiveBound a) (hb : HasPositiveBound b) : ∃ ϑ : ℝ, 0 < ϑ ∧ Bd ϑ a ∧ Bd ϑ b := by
  obtain ⟨s, hs, ha⟩ := ha
  obtain ⟨t, ht, hb⟩ := hb
  exact ⟨min s t, lt_min hs ht, bd_mono (min_le_left _ _) ha, bd_mono (min_le_right _ _) hb⟩

theorem HB_add_of_HB {a b : Dat F} (ha : HasPositiveBound a) (hb : HasPositiveBound b) : HasPositiveBound (a + b) := by
  obtain ⟨ϑ, h0, ⟨A, hA⟩, B, hB⟩ := exists_common_bound_of_HB ha hb
  refine ⟨ϑ, h0, A + B, fun v m hm => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hA v m hm) (hB v m hm))

theorem finiteNormBounded_smul (z : ℂ) {a : Dat F} (ha : HasPositiveBound a) : HasPositiveBound (z • a) := by
  obtain ⟨ϑ, h0, A, hA⟩ := ha
  refine ⟨ϑ, h0, ‖z‖ * A, fun v m hm => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA v m hm) (norm_nonneg _)

def G (a : Dat F) : Prop := HasFiniteNorm a ∧ HasPositiveBound a

variable (hI : IsSemidefiniteInnerProduct)
include hI

theorem g_add {a b : Dat F} (ha : G a) (hb : G b) : G (a + b) :=
  ⟨((hI F F).1 a b a 1 ha.1 hb.1 ha.1).1, HB_add_of_HB ha.2 hb.2⟩

theorem g_smul (z : ℂ) {a : Dat F} (ha : G a) : G (z • a) :=
  ⟨((hI F F).1 a a a z ha.1 ha.1 ha.1).2.1, finiteNormBounded_smul z ha.2⟩

theorem g_sub {a b : Dat F} (ha : G a) (hb : G b) : G (a - b) := by
  have e : a - b = a + (-1 : ℂ) • b := by
    funext v m; simp [sub_eq_add_neg]
  rw [e]; exact g_add hI ha (g_smul hI _ hb)

theorem g_pair {a : Dat F} {c : ℂ} (h : Pair a a c) (hb : HasPositiveBound a) : G a := ⟨((hI F F).2.1 a a c h).2 rfl, hb⟩

theorem ip_eq_of_pair {a b : Dat F} {c : ℂ} (h : Pair a b c) : ip a b = c := ((hI F F).2.1 a b c h).1

theorem innerProduct_add_left {a b c : Dat F} (ha : G a) (hb : G b) (hc : G c) : ip (a + b) c = ip a c + ip b c :=
  ((hI F F).1 a b c 1 ha.1 hb.1 hc.1).2.2.1

theorem ip_smul_left₂ {a b : Dat F} (z : ℂ) (ha : G a) (hb : G b) : ip (z • a) b = z * ip a b :=
  ((hI F F).1 a b a z ha.1 hb.1 ha.1).2.2.2.1

theorem ip_conj_symm {a b : Dat F} (ha : G a) (hb : G b) : ip b a = star (ip a b) :=
  ((hI F F).1 a b a 1 ha.1 hb.1 ha.1).2.2.2.2.1

theorem innerProduct_self_re_nonneg {a : Dat F} (ha : G a) : 0 ≤ (ip a a).re := ((hI F F).1 a a a 1 ha.1 ha.1 ha.1).2.2.2.2.2.1

theorem ip_sub_left₂ {a b c : Dat F} (ha : G a) (hb : G b) (hc : G c) : ip (a - b) c = ip a c - ip b c := by
  have e : a - b = a + (-1 : ℂ) • b := by
    funext v m; simp [sub_eq_add_neg]
  rw [e, innerProduct_add_left hI ha (g_smul hI _ hb) hc, ip_smul_left₂ hI _ hb hc]; ring

theorem ip_sub_right₂ {a b c : Dat F} (ha : G a) (hb : G b) (hc : G c) : ip a (b - c) = ip a b - ip a c := by
  rw [ip_conj_symm hI (g_sub hI hb hc) ha, ip_sub_left₂ hI hb hc ha, star_sub, ← ip_conj_symm hI hb ha, ← ip_conj_symm hI hc ha]

theorem g_zero {a : Dat F} (ha : G a) : G (0 : Dat F) := by
  simpa using g_smul hI 0 ha

theorem g_sum {ι : Type} (s : Finset ι) (f : ι → Dat F) {a : Dat F} (ha : G a) (h : ∀ i ∈ s, G (f i)) :
    G (∑ i ∈ s, f i) :=
  Finset.sum_induction f G (fun _ _ => g_add hI) (g_zero hI ha) h

theorem ip_sum_left₂ {ι : Type} (s : Finset ι) (f : ι → Dat F) {c : Dat F} (hc : G c) (h : ∀ i ∈ s, G (f i)) :
    ip (∑ i ∈ s, f i) c = ∑ i ∈ s, ip (f i) c := by
  induction s using Finset.induction_on with
  | empty =>
    have := ip_smul_left₂ hI 0 hc hc
    simpa using this
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, G (f j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      innerProduct_add_left hI (h i (Finset.mem_insert_self i s)) (g_sum hI s f hc hs) hc, ih hs]

theorem ip_sum_right₂ {ι : Type} (s : Finset ι) (f : ι → Dat F) {c : Dat F} (hc : G c) (h : ∀ i ∈ s, G (f i)) :
    ip c (∑ i ∈ s, f i) = ∑ i ∈ s, ip c (f i) := by
  rw [ip_conj_symm hI (g_sum hI s f hc h) hc, ip_sum_left₂ hI s f hc h, star_sum]
  exact Finset.sum_congr rfl fun i hi => (ip_conj_symm hI (h i hi) hc).symm

theorem g_ae {a b : Dat F} (ha : G a) (hb : HasPositiveBound b) (h : EqAtAlmostAllPlaces a b) : G b := by
  obtain ⟨ϑ, h0, h1, h2⟩ := exists_common_bound_of_HB ha.2 hb
  exact ⟨((hI F F).2.2.1 a b a ϑ h0 h1 h2 h ha.1 ha.1 h1).1, hb⟩

theorem ip_congr_ae_left {a b c : Dat F} (ha : G a) (hb : HasPositiveBound b) (h : EqAtAlmostAllPlaces a b) (hc : G c) : ip b c = ip a c := by
  obtain ⟨ϑ, h0, h1, h2⟩ := exists_common_bound_of_HB ha.2 hb
  obtain ⟨t, t0, h3⟩ := hc.2
  exact ((hI F F).2.2.1 a b c (min ϑ t) (lt_min h0 t0) (bd_mono (min_le_left _ _) h1) (bd_mono (min_le_left _ _) h2)
    h ha.1 hc.1 (bd_mono (min_le_right _ _) h3)).2

theorem ip_congr_ae_right {a b c : Dat F} (ha : G a) (hb : HasPositiveBound b) (h : EqAtAlmostAllPlaces a b) (hc : G c) : ip c b = ip c a := by
  rw [ip_conj_symm hI (g_ae hI ha hb h) hc, ip_congr_ae_left hI ha hb h hc, ← ip_conj_symm hI ha hc]

omit hI

theorem term_star (a b : Dat F) (x : ℝ) (p : RamanujanSelberg.Pl F × ℕ) : term b a x p = star (term a b x p) := by
  have e : ((RamanujanSelberg.q p.1 : ℝ) : ℂ) ^ ((p.2 + 1 : ℂ) * (1 + (x : ℂ))) =
      ((RamanujanSelberg.q p.1 ^ ((p.2 + 1 : ℝ) * (1 + x)) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_cpow (ArtinGaloisProofs.e_adj.qpos p.1).le]
    rfl
  have e' : (p.2 + 1 : ℂ) = ((p.2 + 1 : ℝ) : ℂ) := by push_cast; rfl
  simp only [term, e]
  rw [e', star_div₀, star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    mul_comm (b p.1 (p.2 + 1))]

theorem pair_symm {a b : Dat F} {c : ℂ} (h : Pair a b c) : Pair b a (star c) := by
  refine ⟨h.2.1, h.1, ?_⟩
  have e : ∀ x : ℝ, Z b a x / (Real.log (1 / x) : ℂ) = star (Z a b x / (Real.log (1 / x) : ℂ)) := by
    intro x
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, Z, Z, ← Complex.star_def, tsum_star]
    simp only [term_star a b]
  simp only [e]
  exact (continuous_star.tendsto c).comp h.2.2

theorem pair_comb {a b c : Dat F} {x y : ℂ} (z : ℂ) (hab : Conv (a + z • b)) (h : Pair a c x) (h' : Pair b c y) :
    Pair (a + z • b) c (x + z * y) := by
  refine ⟨hab, h.2.1, ?_⟩
  refine Tendsto.congr' ?_ (h.2.2.add (h'.2.2.const_mul z))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hs : 0 < ((t : ℂ)).re := by simpa using ht
  have e : Z (a + z • b) c t = Z a c t + z * Z b c t := by
    rw [Z, Z, Z, ← tsum_mul_left, ← (ArtinGaloisProofs.e_adj.summable_term h.1 h.2.1 hs).tsum_add
      ((ArtinGaloisProofs.e_adj.summable_term h'.1 h.2.1 hs).mul_left z)]
    refine tsum_congr fun p => ?_
    simp only [term, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]; ring

end ArtinGaloisProofs.AutomorphicInductionCharacters
