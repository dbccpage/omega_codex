import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ThreeCircles.LUDecomposition
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.FarTwists
noncomputable section
namespace ArtinAllFields.EF.An.Circ
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc IsUltrametricDist Filter Topology
variable {p N : ℕ} [Fact p.Prime] {K : PField p} {ι : Type} {Y Y' : (ι → ℂ_[p]) → Mats K N} {y u : Mats K N} {w : ℂ_[p]}

def MatrixAnalytic (Y : (ι → ℂ_[p]) → Mats K N) : Prop := ∀ σ i j, IsPolydiscAnalytic (Y · σ i j)

def cj (g u : Mats K N) : Mats K N := fun σ => g σ * u σ * (g σ)⁻¹

theorem MatrixAnalytic.const (y : Mats K N) : MatrixAnalytic fun _ : ι → _ => y := fun _ _ _ => .const _
theorem MatrixAnalytic.mul (h : MatrixAnalytic Y) (k : MatrixAnalytic Y') : MatrixAnalytic fun x => Y x * Y' x := fun σ i j => IsPolydiscAnalytic.sum (S := .univ) fun m _ => (h σ i m).mul (k σ m j)
theorem MatrixAnalytic.cj (h : MatrixAnalytic Y) (k : MatrixAnalytic Y') (d : ∀ x σ, (Y x σ).det = 1) : MatrixAnalytic fun x => cj (Y x) (Y' x) := by
  refine (h.mul k).mul (Y' := fun x σ => (Y x σ)⁻¹) fun σ i j => ?_
  simp only [Matrix.inv_def, d, Ring.inverse_one, one_smul, Matrix.adjugate_apply]
  refine .det fun a b => ?_
  simp only [Matrix.updateRow_apply]
  exact .ite _ (.const _) (h σ a b)

theorem mats_mul (a b : Matrix (Fin N) (Fin N) K) : mats (a * b) = mats a * mats b := funext fun _ => Matrix.map_mul
theorem mats_one : mats (1 : Matrix (Fin N) (Fin N) K) = 1 := funext fun _ => Matrix.map_one _ (map_zero _) (map_one _)

theorem weightPow_one (hp : 2 < p) (hw : ‖w‖ ≤ 1) : pw w 1 = 1 := by
  simpa using (hasSum_binomial_weightPow (u := 0) hp hw (by simp)).unique (hasSum_single 0 fun k h => by simp [h])

theorem IsPolydiscAnalytic.pw (hp : 2 < p) (hw : ‖w‖ ≤ 1) {φ : (ι → ℂ_[p]) → ℂ_[p]} (h : IsPolydiscAnalytic φ) (le : ∀ x, (∀ i, ‖x i‖ ≤ 1) → ‖φ x - 1‖ ≤ (p : ℝ)⁻¹) :
    IsPolydiscAnalytic fun x => pw w (φ x) := by
  refine (h.sub (.const 1)).series (c := fun k => (descPochhammer ℂ_[p] k).eval w / k.factorial) le ?_ fun x hx => by simpa using hasSum_binomial_weightPow hp hw (le x hx)
  refine squeeze_zero (fun _ => by positivity) (fun k => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (q0 (p := p)).le q1).comp (Nat.tendsto_div_const_atTop two_ne_zero))
  obtain ⟨v, hv, e⟩ := norm_fact (p := p) k
  have : 2 * v ≤ k := (Nat.mul_le_mul_right _ (by omega)).trans hv
  rw [norm_div, e, div_mul_eq_mul_div, div_le_iff₀ (qe _), Function.comp, ← pow_add, descPochhammer_eval_eq_prod_range, norm_prod]
  exact (mul_le_of_le_one_left (qe _).le (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => sub_le hw (norm_natCast_le_one _ i))).trans (qle (by omega))

variable [FiniteDimensional ℚ_[p] K] [NeZero N]

variable (K) in
def deep : ℕ := (exists_small K).choose

theorem mem_small {c : Emb p K → ℂ_[p]} (h : ∀ σ, ‖c σ‖ ≤ (p : ℝ)⁻¹ ^ deep K) : c ∈ small K := (exists_small K).choose_spec c h

variable (K) in
theorem small_le : ∃ r < 1, ∀ c ∈ small K, ∀ σ, ‖c σ‖ ≤ r := by
  obtain ⟨ϖ, _, h⟩ := exists_isUnif K
  refine ⟨‖(ϖ : K)‖, (h.lt _).2 le_rfl, fun c hc σ => ?_⟩
  induction hc using Submodule.span_induction with
  | mem c hc => obtain ⟨z, hz, rfl⟩ := hc; exact (Vec.FarTwistSite.norm_embIn σ z).trans_le ((h.lt z).1 hz)
  | zero => simp
  | add _ _ _ _ a b => exact add_le a b
  | smul a _ _ b => exact mul_le a.2 b

structure InIdentityComponent (y : Mats K N) : Prop where
  bd : ∀ σ, Bd 1 (y σ)
  mem : ∀ i, (fun σ => y σ i 0 - if i = 0 then 1 else 0) ∈ small K

theorem InIdentityComponent.one : InIdentityComponent (1 : Mats K N) := ⟨fun _ => .one, fun i => mem_small fun σ => by simp [Matrix.one_apply]⟩

theorem InIdentityComponent.mul (h : InIdentityComponent y) (k : ∀ σ, Bd ((p : ℝ)⁻¹ ^ deep K) (u σ - 1)) : InIdentityComponent (u * y) := by
  refine ⟨fun σ => (((k σ).of_sub (qe1 _)).mul (h.bd σ)).mono (one_mul 1).le, fun i => ?_⟩
  convert add_mem (mem_small fun σ => ((k σ).mul (h.bd σ) i 0).trans (mul_one _).le) (h.mem i) using 1
  ext σ; simp [sub_mul]

def InIdentityComponent.om (h : InIdentityComponent y) (hw : ‖w‖ ≤ 1) : AffinoidPoint K N :=
  ⟨w, y, hw, 1, by simp, fun σ i j => by simpa using h.bd σ i j, fun i => by simpa using h.mem i⟩

variable (s : Bool) (𝒱 : Weight N)

def chi (w : ℂ_[p]) (b : Mats K N) : ℂ_[p] := pw w (∏ σ ∈ cmType K !s, b σ 0 0) * ∏ σ, ∏ i, b σ i i ^ 𝒱.hw i

structure Nice (w : ℂ_[p]) (φ : Mats K N → ℂ_[p]) : Prop where
  le : ∀ y, ‖φ y‖ ≤ 1
  an : ∀ {ι : Type} {Y : (ι → ℂ_[p]) → Mats K N}, MatrixAnalytic Y → (∀ x, (∀ i, ‖x i‖ ≤ 1) → InIdentityComponent (Y x)) → IsPolydiscAnalytic fun x => φ (Y x)
  mul : ∀ {y b : Mats K N}, InIdentityComponent y → InIdentityComponent (y * b) → (∀ σ, (b σ).BlockTriangular id) → φ (y * b) = chi s 𝒱 w b * φ y

variable {s 𝒱}

theorem Nice.smul {φ : Mats K N → ℂ_[p]} (h : Nice s 𝒱 w φ) {c : ℂ_[p]} (k : ‖c‖ ≤ 1) : Nice s 𝒱 w fun y => c * φ y :=
  ⟨fun y => mul_le k (h.le y), fun a b => (IsPolydiscAnalytic.const c).mul (h.an a b), fun a b d => by rw [h.mul a b d, mul_left_comm]⟩

theorem Nice.sum {T : Finset ι} {φ : ι → Mats K N → ℂ_[p]} (h : ∀ x ∈ T, Nice s 𝒱 w (φ x)) : Nice s 𝒱 w fun y => ∑ x ∈ T, φ x y :=
  ⟨fun y => norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x m => (h x m).le y, fun a b => .sum fun x m => (h x m).an a b,
    fun a b d => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x m => (h x m).mul a b d⟩

open Classical in
def sl (f : AffinoidPoint K N → ℂ_[p]) (hw : ‖w‖ ≤ 1) (y : Mats K N) : ℂ_[p] := if h : InIdentityComponent y then f (h.om hw) else 0

variable [HasQuad K] (hp : 2 < p) (hw : ‖w‖ ≤ 1)
include hp hw

theorem isAn_gen_of_matrixAnalytic (a : MatrixAnalytic Y) (h : ∀ x, (∀ i, ‖x i‖ ≤ 1) → InIdentityComponent (Y x)) (u m) : IsPolydiscAnalytic fun x => gen s 𝒱 u m w (Y x) := by
  obtain ⟨r, r1, hr⟩ := small_le K
  refine .mul (.pw hp hw (.prod fun σ => a σ 0 0) fun x hx => by simpa using norm_prod_small ((h x hx).mem 0) !s) (.prod fun σ => .mul ?_ (.prod fun i => .pow ?_ _))
  · exact .sum fun v _ => .mul (.eval₂ (fun t : Fin N × Fin N => a σ t.1 t.2) _ (𝒱.poly (u σ) v)) (.const _)
  · simp only [div_eq_mul_inv]
    exact (a σ i 0).mul ((a σ 0 0).inv r1 fun x hx => by rw [norm_sub_rev]; simpa using hr _ ((h x hx).mem 0) σ)

theorem nice (f : Crit K s 𝒱) : Nice s 𝒱 w (sl f hw) := by
  obtain ⟨le, ap⟩ := Crit.exists_iff.1 ⟨f, rfl⟩
  refine ⟨fun y => ?_, fun {ι Y} a h => .closed fun ε e => ?_, fun a b d => ?_⟩
  · unfold sl; split_ifs; exacts [le _, by simp]
  · obtain ⟨g, hg, n⟩ := ap ε e
    refine ⟨fun x => sl g hw (Y x), ?_, fun x hx => by simpa only [sl, dif_pos (h x hx)] using n _⟩
    clear n
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, u, m, -, hg⟩ := hg
      exact ((isAn_gen_of_matrixAnalytic (s := s) hp hw a h u m).mul (.const ((p : ℂ_[p]) ^ k)⁻¹)).congr fun x hx => (dif_pos (h x hx)).trans ((hg _).trans (div_eq_mul_inv _ _))
    | zero => exact (IsPolydiscAnalytic.const 0).congr fun x hx => dif_pos (h x hx)
    | add _ _ _ _ i j => exact (i.add j).congr fun x hx => by simp only [sl, dif_pos (h x hx)]; rfl
    | smul Q _ _ i => exact ((IsPolydiscAnalytic.const (Q.aeval w)).mul i).congr fun x hx => by simp only [sl, dif_pos (h x hx)]; rfl
  · simp only [sl, dif_pos a, dif_pos b]
    exact Crit.apply_mul (ω := a.om hw) hp f d rfl rfl

theorem norm_top (h : InIdentityComponent y) : ‖top s 𝒱 w y‖ ≤ 1 :=
  (congrArg norm (Crit.of_top (s := s) (𝒱 := 𝒱) (ω := h.om hw) hp)).ge.trans ((Crit.exists_iff.1 ⟨_, rfl⟩).1 _)

theorem top_eq_chi_of_isLU {l b : Mats K N} {r} (h : InIdentityComponent u) (k : InIdentityComponent l) (e : ∀ σ, IsLUDecomposition r (u σ) (l σ) (b σ)) : top s 𝒱 w u = chi s 𝒱 w b := by
  have := Crit.apply_mul (ω := k.om hw) (ω' := h.om hw) hp (Crit.of s 𝒱 (top s 𝒱)) (fun σ => (e σ).up) rfl (funext fun σ => (e σ).eq)
  rw [Crit.of_top hp, Crit.of_top hp] at this
  have d (σ) (i : Fin N) : ((l σ).submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det = 1 := Low.det fun a c ac => by
    simpa using (e σ).low (Fin.castLE i.2 a) (Fin.castLE i.2 c) ac
  have t : top s 𝒱 w l = 1 := by simp only [top, d, fun σ => (e σ).low 0 0 le_rfl, if_true, one_pow, Finset.prod_const_one, weightPow_one hp hw, mul_one]
  exact this.trans ((congrArg _ t).trans (mul_one _))

end ArtinAllFields.EF.An.Circ
