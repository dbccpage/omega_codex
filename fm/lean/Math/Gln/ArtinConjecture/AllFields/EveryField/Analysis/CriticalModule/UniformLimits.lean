import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.CritCl
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N]

theorem np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
theorem p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
theorem p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)
theorem tend : Tendsto (fun n : ℕ => (p : ℝ)⁻¹ ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) p1
theorem norm_embedding₂ (σ : Emb p K) (a : K) : ‖embIn ℂ_[p] σ a‖ = ‖a‖ := (norm_algebraMap' ℂ_[p] (σ a)).trans <| by
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p] a, NormedAlgebra.norm_eq_spectralNorm ℚ_[p] (σ a), spectralNorm, spectralNorm, minpoly.algHom_eq σ σ.injective]
theorem add_le {a b : ℂ_[p]} {r : ℝ} (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) : ‖a + b‖ ≤ r := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
theorem eq_one {a : ℂ_[p]} (h : ‖a - 1‖ < 1) : ‖a‖ = 1 := by
  simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - 1) (y := 1) (by simpa using h.ne)
theorem div_near {a b : ℂ_[p]} {r : ℝ} (hr : r < 1) (h : ‖a - 1‖ ≤ r) (k : ‖b - 1‖ ≤ r) : ‖a / b - 1‖ ≤ r := by
  have e := eq_one (k.trans_lt hr)
  rw [div_sub_one (by rintro rfl; simp at e), norm_div, e, div_one]
  simpa using add_le h ((norm_sub_rev _ _).trans_le k)

variable (K) in
def NormalClosureCoefficientField : Subfield ℂ_[p] := (IntermediateField.normalClosure ℚ_[p] K (PadicAlgCl p)).toSubfield.map (algebraMap _ ℂ_[p])

theorem emb_mem (σ : Emb p K) (a : K) : embIn ℂ_[p] σ a ∈ NormalClosureCoefficientField K := ⟨σ a, σ.fieldRange_le_normalClosure ⟨a, rfl⟩, rfl⟩
theorem algebraMap_normalClosureIntegers_mem (a : NormalClosureIntegers K) : algebraMap _ ℂ_[p] a ∈ NormalClosureCoefficientField K := ⟨a.1, a.2.1, rfl⟩
theorem norm_algebraMap_OK (a : NormalClosureIntegers K) : ‖algebraMap _ ℂ_[p] a‖ = ‖a.1‖ := norm_algebraMap' ℂ_[p] a.1
theorem algebraMap_integralEmbedding (σ : Emb p K) {z : K} (h : ‖z‖ ≤ 1) : algebraMap _ ℂ_[p] (integralEmbedding σ z) = embIn ℂ_[p] σ z :=
  congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (coe_integralEmbedding σ h)

theorem exists_eq_algebraMap_mul_inv_prime_pow {a : ℂ_[p]} (h : a ∈ NormalClosureCoefficientField K) : ∃ (k : ℕ) (b : NormalClosureIntegers K), a = algebraMap _ ℂ_[p] b * (p : ℂ_[p])⁻¹ ^ k := by
  obtain ⟨k, hk⟩ := (((tend (p := p)).const_mul ‖a‖).eventually_le_const (u := 1) (by simp)).exists
  obtain ⟨b, hb, e⟩ := mul_mem h (pow_mem (natCast_mem (NormalClosureCoefficientField K) p) k)
  refine ⟨k, ⟨b, hb, ?_⟩, ?_⟩
  · show ‖algebraMap _ ℂ_[p] b‖ ≤ 1
    rwa [e, norm_mul, norm_pow, np]
  · show a = algebraMap _ ℂ_[p] b * _
    rw [e, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ p0)]

theorem norm_aeval (Q : (NormalClosureIntegers K)[X]) {w : ℂ_[p]} (h : ‖w‖ ≤ 1) : ‖Q.aeval w‖ ≤ 1 := by
  induction Q using Polynomial.induction_on' with
  | add a b h k => rw [map_add]; exact add_le h k
  | monomial n a => rw [Polynomial.aeval_monomial]; exact (C.Rec.padicComplexIntegers₄ p).mul_mem a.2.2 ((C.Rec.padicComplexIntegers₄ p).pow_mem h n)

def cc (σ : Emb p K) (i : Fin N) (ω : AffinoidPoint K N) : ℂ_[p] := ω.y σ i 0 / ω.y σ 0 0

theorem y_spec (ω : AffinoidPoint K N) (σ) : ω.y σ 0 0 ≠ 0 ∧ ∀ i j, ‖ω.y σ i j‖ ≤ ‖ω.y σ 0 0‖ := by
  obtain ⟨z, -, h, k⟩ := ω.mem
  have e := norm_small (k 0) σ
  rw [if_pos rfl] at e
  replace e := eq_one e
  refine ⟨fun h => by simp [h] at e, ?_⟩
  rw [norm_div, norm_embedding₂] at e
  rw [eq_of_div_eq_one e]; exact h σ
theorem y_le (ω : AffinoidPoint K N) (σ i j) : ‖ω.y σ i j‖ ≤ 1 := by obtain ⟨z, l, h, -⟩ := ω.mem; exact (h σ i j).trans l
theorem cc_le (σ i) (ω : AffinoidPoint K N) : ‖cc σ i ω‖ ≤ 1 := by rw [cc, norm_div]; exact div_le_one_of_le₀ ((y_spec ω σ).2 _ _) (norm_nonneg _)

variable (s : Bool) (𝒱 : Weight N) (S : Finset (Emb p K)) (D : AffinoidPoint K N → Prop)

def IsUniformLimitOn (φ : AffinoidPoint K N → ℂ_[p]) : Prop := ∀ ε > (0 : ℝ), ∃ g ∈ polys s 𝒱 S, ∀ ω, D ω → ‖φ ω - g ω‖ ≤ ε

variable {s 𝒱 S D} {φ ψ h : AffinoidPoint K N → ℂ_[p]}

theorem gen_eq (u m) (ω : AffinoidPoint K N) : gen s 𝒱 u m ω.w ω.y = (∏ σ, ∏ i, cc σ i ω ^ m σ i) * gen s 𝒱 u 0 ω.w ω.y := by
  simp only [gen, cc, Finset.prod_mul_distrib, Pi.zero_apply, pow_zero, Finset.prod_const_one]; ring

theorem ind {P : (AffinoidPoint K N → ℂ_[p]) → Prop} {g : Fn K N} (hg : g ∈ polys s 𝒱 S)
    (G : ∀ (k : ℕ) u m, (∀ σ ∉ S, m σ = 0) → P fun ω => gen s 𝒱 u m ω.w ω.y / (p : ℂ_[p]) ^ k) (Z : P fun _ => 0)
    (A : ∀ a b, P a → P b → P fun ω => a ω + b ω) (M : ∀ (Q : (NormalClosureIntegers K)[X]) a, P a → P fun ω => Q.aeval ω.w * a ω) : P g := by
  induction hg using Submodule.span_induction with
  | mem g h => obtain ⟨k, u, m, h, e⟩ := h; exact (congrArg P (funext e)).mpr (G k u m h)
  | zero => exact Z
  | add a b _ _ h k => exact A a b h k
  | smul Q a _ h => exact M Q a h

theorem IsUniformLimitOn.of {g : Fn K N} (h : g ∈ polys s 𝒱 S) : IsUniformLimitOn s 𝒱 S D g := fun ε e => ⟨g, h, fun ω _ => by simpa using e.le⟩
theorem cl_gen (u) {m} (h : ∀ σ ∉ S, m σ = 0) : IsUniformLimitOn s 𝒱 S D fun ω => gen s 𝒱 u m ω.w ω.y :=
  .of (Submodule.subset_span ⟨0, u, m, h, fun ω => by simp⟩)
theorem IsUniformLimitOn.zero : IsUniformLimitOn s 𝒱 S D fun _ => 0 := .of (zero_mem (polys s 𝒱 S))
theorem IsUniformLimitOn.congr (a : IsUniformLimitOn s 𝒱 S D φ) (e : ∀ ω, D ω → φ ω = ψ ω) : IsUniformLimitOn s 𝒱 S D ψ := fun ε h =>
  (a ε h).imp fun _ k => ⟨k.1, fun ω d => e ω d ▸ k.2 ω d⟩
theorem IsUniformLimitOn.add (a : IsUniformLimitOn s 𝒱 S D φ) (b : IsUniformLimitOn s 𝒱 S D ψ) : IsUniformLimitOn s 𝒱 S D fun ω => φ ω + ψ ω := fun ε e => by
  obtain ⟨g, m, h⟩ := a ε e
  obtain ⟨g', m', h'⟩ := b ε e
  refine ⟨g + g', add_mem m m', fun ω d => ?_⟩
  show ‖φ ω + ψ ω - (g ω + g' ω)‖ ≤ ε
  rw [add_sub_add_comm]; exact add_le (h ω d) (h' ω d)
theorem IsUniformLimitOn.sum {ι : Type} (t : Finset ι) {φ : ι → AffinoidPoint K N → ℂ_[p]} (a : ∀ i, IsUniformLimitOn s 𝒱 S D (φ i)) : IsUniformLimitOn s 𝒱 S D fun ω => ∑ i ∈ t, φ i ω :=
  (Finset.sum_induction (s := t) φ (IsUniformLimitOn s 𝒱 S D) (fun _ _ => IsUniformLimitOn.add) IsUniformLimitOn.zero fun i _ => a i).congr (by simp)
theorem IsUniformLimitOn.lim (a : ∀ ε > (0 : ℝ), ∃ ψ, IsUniformLimitOn s 𝒱 S D ψ ∧ ∀ ω, D ω → ‖φ ω - ψ ω‖ ≤ ε) : IsUniformLimitOn s 𝒱 S D φ := fun ε e => by
  obtain ⟨ψ, b, h⟩ := a ε e
  obtain ⟨g, m, k⟩ := b ε e
  exact ⟨g, m, fun ω d => by simpa using add_le (h ω d) (k ω d)⟩
theorem IsUniformLimitOn.mul (a : IsUniformLimitOn s 𝒱 S D φ) (h : Fn K N) (l : ∀ ω, ‖h ω‖ ≤ 1) (k : ∀ g ∈ polys s 𝒱 S, h * g ∈ polys s 𝒱 S) :
    IsUniformLimitOn s 𝒱 S D fun ω => h ω * φ ω := fun ε e => by
  obtain ⟨g, m, b⟩ := a ε e
  refine ⟨_, k g m, fun ω d => ?_⟩
  show ‖h ω * φ ω - h ω * g ω‖ ≤ ε
  rw [← mul_sub, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (l ω)).trans (b ω d)
theorem IsUniformLimitOn.smul (a : IsUniformLimitOn s 𝒱 S D φ) (Q : (NormalClosureIntegers K)[X]) : IsUniformLimitOn s 𝒱 S D fun ω => Q.aeval ω.w * φ ω :=
  a.mul (algebraMap _ (Fn K N) Q) (fun ω => norm_aeval Q ω.le) fun _ m => (polys s 𝒱 S).smul_mem Q m

variable (s 𝒱 S D) in
def multiplierSubring : Subring (AffinoidPoint K N → ℂ_[p]) where
  carrier := {h | ∀ φ, IsUniformLimitOn s 𝒱 S D φ → IsUniformLimitOn s 𝒱 S D fun ω => h ω * φ ω}
  zero_mem' _ _ := IsUniformLimitOn.zero.congr (by simp)
  one_mem' _ a := a.congr (by simp)
  add_mem' h k _ a := ((h _ a).add (k _ a)).congr (by simp [add_mul])
  mul_mem' h k _ a := (h _ (k _ a)).congr (by simp [mul_assoc])
  neg_mem' h _ a := ((h _ a).smul (-1)).congr (by simp)

theorem multiplierSubring_congr (a : φ ∈ multiplierSubring s 𝒱 S D) (e : ∀ ω, D ω → φ ω = ψ ω) : ψ ∈ multiplierSubring s 𝒱 S D := fun _ b => (a _ b).congr fun ω d => by rw [e ω d]
theorem w_mem : AffinoidPoint.w ∈ multiplierSubring s 𝒱 S D := fun _ a => (a.smul .X).congr (by simp)

theorem mem_of_gen (l : ∀ ω, ‖h ω‖ ≤ 1) (G : ∀ (k : ℕ) u m, (∀ σ ∉ S, m σ = 0) → ∃ (k' : ℕ) (m' : _), (∀ σ ∉ S, m' σ = 0) ∧
    ∀ ω, h ω * (gen s 𝒱 u m ω.w ω.y / (p : ℂ_[p]) ^ k) = gen s 𝒱 u m' ω.w ω.y / (p : ℂ_[p]) ^ k') : h ∈ multiplierSubring s 𝒱 S D := by
  have : polys s 𝒱 S ≤ (polys s 𝒱 S).comap (LinearMap.mulLeft (NormalClosureIntegers K)[X] (A := Fn K N) h) := Submodule.span_le.2 fun g ⟨k, u, m, hm, e⟩ => by
    obtain ⟨k', m', a, b⟩ := G k u m hm
    exact Submodule.subset_span ⟨k', u, m', a, fun ω => (congrArg (h ω * ·) (e ω)).trans (b ω)⟩
  exact fun φ a => a.mul h l fun g m => this m

theorem const_mem {a : ℂ_[p]} (h : a ∈ NormalClosureCoefficientField K) : (fun _ => a) ∈ multiplierSubring s 𝒱 S D := by
  obtain ⟨k, b, rfl⟩ := exists_eq_algebraMap_mul_inv_prime_pow h
  let c : Fn K N := fun _ => (p : ℂ_[p])⁻¹ ^ k
  have : polys s 𝒱 S ≤ (polys s 𝒱 S).comap (LinearMap.mulLeft (NormalClosureIntegers K)[X] c) := Submodule.span_le.2 fun g ⟨j, u, m, hm, e⟩ =>
    Submodule.subset_span ⟨j + k, u, m, hm, fun ω => by show (p : ℂ_[p])⁻¹ ^ k * g ω = _; rw [e]; ring⟩
  intro φ a
  have pos : 0 < ‖(p : ℂ_[p])⁻¹ ^ k‖ := norm_pos_iff.2 (pow_ne_zero _ (inv_ne_zero p0))
  refine (IsUniformLimitOn.smul (φ := fun ω => (p : ℂ_[p])⁻¹ ^ k * φ ω) (fun ε e => ?_) (.C b)).congr (by simp [mul_assoc])
  obtain ⟨g, m, l⟩ := a _ (div_pos e pos)
  refine ⟨c * g, this m, fun ω d => ?_⟩
  show ‖(p : ℂ_[p])⁻¹ ^ k * φ ω - (p : ℂ_[p])⁻¹ ^ k * g ω‖ ≤ ε
  rw [← mul_sub, norm_mul]; exact (le_div_iff₀' pos).1 (l ω d)

theorem cc_mem {σ} (h : σ ∈ S) (i) : cc σ i ∈ multiplierSubring s 𝒱 S D := mem_of_gen (cc_le σ i) fun k u m hm => by
  refine ⟨k, fun τ j => m τ j + if j = i then if τ = σ then 1 else 0 else 0, fun τ n => ?_, fun ω => ?_⟩
  · ext j; simp [hm τ n, (ne_of_mem_of_not_mem h n).symm]
  · rw [gen_eq u m]; conv_rhs => rw [gen_eq]
    simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, if_true]; ring

theorem ρ_mem (T : Subring ℂ_[p]) {y : Matrix (Fin N) (Fin N) ℂ_[p]} (h : ∀ i j, y i j ∈ T) (u v) : 𝒱.ρ y u v ∈ T := by
  rw [show y = (Matrix.of fun i j => (⟨_, h i j⟩ : T)).map T.subtype from rfl, ← 𝒱.map_ρ]; exact Subtype.prop _

theorem expand (A : Emb p K → 𝒱.d → ℂ_[p]) (w) (y : Mats K N) :
    ∑ u : Emb p K → 𝒱.d, (∏ σ, A σ (u σ)) * gen s 𝒱 u 0 w y = pw w (∏ σ ∈ cmType K !s, y σ 0 0) * ∏ σ, A σ ⬝ᵥ (𝒱.ρ (y σ)).mulVec (𝒱.vec ·) := by
  simp only [dotProduct]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [gen, Finset.prod_mul_distrib, Pi.zero_apply, pow_zero, Finset.prod_const_one]; ring

theorem cl_row (A : Emb p K → 𝒱.d → ℂ_[p]) (h : ∀ σ u, A σ u ∈ NormalClosureCoefficientField K) :
    IsUniformLimitOn s 𝒱 S D fun ω => pw ω.w (∏ σ ∈ cmType K !s, ω.y σ 0 0) * ∏ σ, A σ ⬝ᵥ (𝒱.ρ (ω.y σ)).mulVec (𝒱.vec ·) := by
  simp only [← expand]
  exact .sum _ fun u => const_mem (prod_mem fun _ _ => h _ _) _ (cl_gen u fun _ _ => rfl)

theorem pw0 (u : ℂ_[p]) : pw 0 u = 1 := by simp [pw]

theorem isPw_div_of_isPw {a b : ℂ_[p]} (h : IsInPowerDomain a) (k : IsInPowerDomain b) : IsInPowerDomain (a / b) := by
  obtain ⟨m, h⟩ := h
  obtain ⟨n, k⟩ := k
  exact ⟨m - n, by rw [zpow_sub₀ p0, div_mul_div_comm, div_pow]; exact div_near p1 h k⟩

theorem norm_weightPow_le_one (hp : 2 < p) {w u : ℂ_[p]} (hw : ‖w‖ ≤ 1) (h : IsInPowerDomain u) : ‖pw w u‖ ≤ 1 := by
  have := norm_weightPow_sub_le hp hw (w' := 0) (by simp) h
  rw [pw0, sub_zero] at this
  simpa using add_le (this.trans (mul_le_one₀ hw (by positivity) p1.le)) (norm_one (α := ℂ_[p])).le

variable [HasQuad K] (hp : 2 < p)
include hp

theorem gen_le (u m) (ω : AffinoidPoint K N) : ‖gen s 𝒱 u m ω.w ω.y‖ ≤ 1 :=
  (C.Rec.padicComplexIntegers₄ p).mul_mem (norm_weightPow_le_one hp ω.le (ω.isPw_prod_entry_zero_zero _)) <| prod_mem fun σ _ => mul_mem
    (Subring.sum_mem _ fun _ _ => mul_mem (ρ_mem (C.Rec.padicComplexIntegers₄ p) (y_le ω σ) _ _) (intCast_mem _ _))
    (prod_mem fun i _ => (C.Rec.padicComplexIntegers₄ p).pow_mem (cc_le σ i ω) _)

theorem IsUniformLimitOn.bdd (a : IsUniformLimitOn s 𝒱 S D φ) : ∃ B, ∀ ω, D ω → ‖φ ω‖ ≤ B := by
  obtain ⟨g, m, l⟩ := a 1 one_pos
  obtain ⟨B, b⟩ : ∃ B, ∀ ω, ‖g ω‖ ≤ B := by
    refine ind (P := fun g => ∃ B, ∀ ω, ‖g ω‖ ≤ B) m (fun k u m _ => ⟨1 / ‖(p : ℂ_[p]) ^ k‖, fun ω => ?_⟩) ⟨0, by simp⟩
      (fun _ _ ⟨A, a⟩ ⟨B, b⟩ => ⟨A + B, fun ω => norm_add_le_of_le (a ω) (b ω)⟩)
      fun Q _ ⟨A, a⟩ => ⟨1 * A, fun ω => norm_mul_le_of_le (norm_aeval Q ω.le) (a ω)⟩
    rw [norm_div]; gcongr; exact gen_le hp u m ω
  exact ⟨1 + B, fun ω d => by simpa using norm_add_le_of_le (l ω d) (b ω)⟩

theorem series_mem {t : ℕ → AffinoidPoint K N → ℂ_[p]} (m : ∀ k, t k ∈ multiplierSubring s 𝒱 S D) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (l : ∀ k ω, ‖t k ω‖ ≤ r ^ k)
    (e : ∀ ω, HasSum (t · ω) (h ω)) : h ∈ multiplierSubring s 𝒱 S D := fun φ a => .lim fun ε pos => by
  obtain ⟨B, b⟩ := a.bdd hp
  obtain ⟨n, hn⟩ := ((((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).div_const (1 - r)).mul_const B).eventually_le_const (u := ε) (by simpa using pos)).exists
  refine ⟨_, (multiplierSubring s 𝒱 S D).sum_mem (t := Finset.range n) (fun k _ => m k) φ a, fun ω d => ?_⟩
  rw [norm_sub_rev, ← sub_mul]
  refine (norm_mul_le_of_le ?_ (b ω d)).trans hn
  simpa using norm_sub_le_of_geometric_bound_of_hasSum (C := 1) r1 (by simpa using fun k => l k ω) (e ω) n

theorem IsUniformLimitOn.apply_mul (a : IsUniformLimitOn s 𝒱 S (fun _ => True) φ) {ω ω' : AffinoidPoint K N} {b : Mats K N} (hb : ∀ σ, (b σ).BlockTriangular id) (hw : ω'.w = ω.w)
    (hy : ω'.y = ω.y * b) : φ ω' = pw ω.w (∏ σ ∈ cmType K !s, b σ 0 0) * (∏ σ, ∏ i, b σ i i ^ 𝒱.hw i) * φ ω := by
  have e (σ i) : ω'.y σ i 0 = ω.y σ i 0 * b σ 0 0 := by
    rw [hy, Pi.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_eq_single 0 fun j n => by rw [hb σ (show id 0 < id j from (Fin.pos_iff_ne_zero).2 n), mul_zero]
  have ec (σ i) : cc σ i ω' = cc σ i ω := by
    rw [cc, e, e]; exact mul_div_mul_right _ _ (right_ne_zero_of_mul (e σ 0 ▸ (y_spec ω' σ).1))
  have ip : IsInPowerDomain (∏ σ ∈ cmType K !s, b σ 0 0) := by
    have := isPw_div_of_isPw (ω'.isPw_prod_entry_zero_zero !s) (ω.isPw_prod_entry_zero_zero !s)
    simpa only [← Finset.prod_div_distrib, e, mul_div_cancel_left₀ _ (y_spec ω _).1] using this
  have ev (σ) : (𝒱.ρ (ω'.y σ)).mulVec (𝒱.vec ·) = (∏ i, b σ i i ^ 𝒱.hw i) • (𝒱.ρ (ω.y σ)).mulVec (𝒱.vec ·) := by
    rw [hy, Pi.mul_apply, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    exact congrArg _ (𝒱.poly_vec _ _ (hb σ))
  generalize hc : pw ω.w (∏ σ ∈ cmType K !s, b σ 0 0) * (∏ σ, ∏ i, b σ i i ^ 𝒱.hw i) = c
  refine eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨g, m, l⟩ := a (ε / (1 + ‖c‖)) (by positivity)
  have : g ω' = c * g ω := by
    refine ind (P := fun g => g ω' = c * g ω) m (fun k u m _ => ?_) (by simp) (fun _ _ h k => by simp only [h, k, mul_add])
      fun Q _ h => by simp only [h, hw]; ring
    beta_reduce
    rw [gen_eq u m, gen_eq u m, ← hc]
    simp only [ec, gen, e, ev, hw, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Pi.zero_apply, pow_zero, Finset.prod_const_one,
      weightPow_mul hp ω.le (ω.isPw_prod_entry_zero_zero _) ip]
    ring
  rw [dist_eq_norm, show φ ω' - c * φ ω = φ ω' - g ω' - c * (φ ω - g ω) by rw [this]; ring]
  refine (norm_sub_le_of_le (l ω' trivial) (norm_mul_le_of_le le_rfl (l ω trivial))).trans_eq ?_
  field_simp

end ArtinAllFields.EF.An.CritCl
