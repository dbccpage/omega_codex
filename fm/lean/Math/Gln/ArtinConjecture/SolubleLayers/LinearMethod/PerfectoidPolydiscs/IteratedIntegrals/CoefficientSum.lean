import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.RadialIntegrands
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
open C.Rec Loc
open PuncturedDisc₂ (Fn)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K} {Λ : Legs F}
  {J R V : Type} [NormedCommRing R] [NormedAlgebra ℂ_[p] R] [Fintype J] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]

def len (k : J → ℤ) : ℕ := ∑ j, (k j).natAbs

theorem summable_len : Summable fun k : J → ℤ => (2⁻¹ : ℝ) ^ len k := by
  classical
  have g : Summable fun n : ℤ => (2⁻¹ : ℝ) ^ n.natAbs := by apply Summable.of_nat_of_neg <;> simpa using summable_geometric_two
  refine summable_of_sum_le (c := ∏ _ : J, ∑' n : ℤ, (2⁻¹ : ℝ) ^ n.natAbs) (fun _ => by positivity) fun u => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun j => u.image (· j))
    (fun k m => Fintype.mem_piFinset.2 fun j => Finset.mem_image_of_mem _ m) fun _ _ _ => by positivity).trans ?_
  simp only [len, ← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_univ_sum _ fun _ (n : ℤ) => (2⁻¹ : ℝ) ^ n.natAbs]
  gcongr
  exact g.sum_le_tsum _ fun _ _ => by positivity

variable [LinearOrder J] (I : (Node Λ J → ℂ_[p]) →ₗ[ℂ_[p]] V) (w : Emb p K → ℕ)

def integ (k : J → ℤ) : (Node Λ J → ℂ_[p]) →ₗ[ℂ_[p]] V :=
  I ∘ₗ ⟨⟨move w k, fun _ _ => funext fun _ => add_div ..⟩, fun _ _ => funext fun _ => mul_div_assoc ..⟩

def Grows (L : ℝ) : Prop := 1 ≤ L ∧ ∀ w, ∀ s > 0, ∃ r > 0, ∃ c > 0, ∀ k Φ, ∀ B > 0, IsInt s Φ → (∀ ω ∈ box Λ r, ‖Φ ω‖ ≤ B) → ‖integ I w k Φ‖ ≤ c * L ^ len k * B

theorem Adm.isInt {Φ : Node Λ J → ℂ_[p]} (a : Adm .univ Φ) : IsInt 2⁻¹ Φ := fun r h => by
  obtain ⟨ι, _, m, x, t, l⟩ := a.approx ∅ (by simp) h h
  exact ⟨∑ a, x a • m a, sum_mem fun a _ => Submodule.smul_mem _ _ (let ⟨_, _, _, c, _, e⟩ := t a; Submodule.subset_span ⟨_, _, _, c, e⟩),
    by simpa [mul_comm] using l⟩

variable {I} {L : ℝ} {Φ : Node Λ J → R} {ε : J → Kˣ →ₜ* ℂ_[p]ˣ} {v : (Kˣ →ₜ* ℂ_[p]ˣ) → (J → Emb p K) → (J → Kˣ) → V}

variable (R) in
theorem Grows.dual (h : Grows I L) : ∃ r > 0, ∃ c > 0, ∀ k (Φ : Node Λ J → R) (l : R →L[ℂ_[p]] ℂ_[p]), ∀ B > 0, IsInt 2⁻¹ (l ∘ Φ) →
    (∀ ω ∈ box Λ r, ‖Φ ω‖ ≤ B) → ‖integ I w k (l ∘ Φ)‖ ≤ c * B * (L ^ len k * ‖l‖) := by
  obtain ⟨r, r0, c, c0, h⟩ := h.2 w 2⁻¹ (by norm_num)
  refine ⟨r, r0, c, c0, fun k Φ l B B0 i b => ?_⟩
  obtain rfl | n := eq_or_ne l 0
  · simp
  · exact (h k _ _ (mul_pos (norm_pos_iff.2 n) B0) i fun ω m => l.le_opNorm_of_le (b ω m)).trans_eq (by ring)

theorem Grows.le (h : Grows I L) (a : Adm .univ Φ) : ∃ C > 0, ∀ k (l : R →L[ℂ_[p]] ℂ_[p]), ‖integ I w k (l ∘ Φ)‖ ≤ C * (L ^ len k * ‖l‖) := by
  obtain ⟨r, r0, c, c0, h⟩ := h.dual R w
  obtain ⟨B, b⟩ := (a.lim r r0).bdd (bdd_mons_box r0)
  exact ⟨c * max B 1, by positivity, fun k l => h k Φ l _ (by positivity) (a.map l).isInt fun ω m => le_max_of_le_left (b ω m)⟩

theorem IsIntegral.finiteRank (h : IsIntegral ε v I) (a : Adm .univ Φ) (T : Set J) (hT : ∀ ω, ∀ j ∈ T, ω.tip j ≠ .root → Φ ω = 0) (k) {e : ℝ} (e0 : 0 < e) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → R) (y : ι → V), (T.Nonempty → y = 0) ∧ ∀ l : R →L[ℂ_[p]] ℂ_[p], ‖integ I 0 k (l ∘ Φ) - ∑ a, l (x a) • y a‖ ≤ e * ‖l‖ := by
  obtain ⟨L, g⟩ : ∃ L, Grows I L := h.bound
  obtain ⟨r, r0, c, c0, b⟩ := g.dual R 0
  have := g.1
  have pos : 0 < e / c / L ^ len k := by positivity
  obtain ⟨ι, _, m, x, t, le⟩ := a.approx T hT r0 pos
  choose Ψ f n con z q using t
  refine ⟨ι, ‹_›, x, fun a => integ I 0 k (m a), fun ⟨j, t⟩ => funext fun a => ?_, fun l => ?_⟩
  · rw [← q]; exact h.regular _ (by norm_num) _ _ _ k (con a) ⟨j, z a j t⟩
  have := (b k _ l _ pos · le)
  rw [show (l ∘ fun ω => Φ ω - ∑ a, m a ω • x a) = l ∘ Φ - ∑ a, l (x a) • m a by ext; simp [mul_comm]] at this
  simp only [map_sub, map_sum, map_smul] at this
  refine (this fun r r0 => ?_).trans_eq (by field_simp)
  obtain ⟨Θ, s, le⟩ := (a.map l).isInt r r0
  exact ⟨Θ - ∑ a, l (x a) • m a, sub_mem s (sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, _, con a, q a⟩)), by simpa using le⟩

theorem IsIntegral.cauchy (h : IsIntegral ε v I) (k) (s : Finset J) {Φ : Node Λ J → ℂ_[p]} (a : Adm .univ Φ) (z : ∀ ω, (∀ j ∈ s, ω.tip j ≠ .root) → Φ ω = 0) :
    integ I 0 k Φ = 0 := by
  induction s using Finset.induction generalizing Φ with
  | empty => rw [show Φ = 0 from funext fun ω => z ω (by simp), map_zero]
  | insert j s _ ih =>
    obtain ⟨Θ, b, b0, b1⟩ : ∃ Θ : Node Λ J → ℂ_[p], Adm (insert j .univ) Θ ∧ (∀ ω, ω.tip j ≠ .root → Θ ω = 0) ∧ ∀ ω, ω.tip j = .root → Θ ω = Φ ω :=
      ⟨_, (Adm.tip j (Kind.rec 0 1 0 0) (fun _ => continuous_const) rfl).mul a, fun ω => by beta_reduce; cases ω.tip j <;> simp, fun ω e => by simp [e]⟩
    rw [Finset.insert_eq_of_mem (by simp)] at b
    have := ih (Φ := Φ - Θ) (a.sub b) fun ω t => by
      by_cases e : ω.tip j = .root
      exacts [by simp [b1 ω e], by simp [b0 ω e, z ω (by simpa [e] using t)]]
    rw [map_sub, sub_eq_zero] at this
    refine this.trans (norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun e e0 => ?_))
    obtain ⟨ι, _, x, y, y0, l⟩ := h.finiteRank b {j} (by simpa using b0) k e0
    simpa [y0 (by simp)] using l (.id _ _)

variable [CompleteSpace V] {θ : J → Kˣ →ₜ* Rˣ} {l : (J → ℤ) → R →L[ℂ_[p]] ℂ_[p]}

variable (Λ L θ l) in
structure IsCoeff : Prop where
  sum : Summable fun k => L ^ len k * ‖l k‖
  shift : ∀ k n x, (∏ j, ∏ τ, cEmb τ (uniformiserPowers Λ n j) ^ w τ) * l (k + n) ((∏ j, (θ j (uniformiserPowers Λ n j) : R)) * x) = l k x

variable {w}
theorem Cob.hasSum (c : Cob .univ θ Φ) (g : Grows I L) (h : IsCoeff Λ w L θ l) : HasSum (fun k => integ I w k (l k ∘ Φ)) 0 := by
  induction c with
  | add _ _ e a b => exact add_zero (0 : V) ▸ (a.add b).congr_fun fun k => by rw [← map_add]; congr 1; ext; simp [e]
  | @single Φ Θ n a e =>
    obtain ⟨C, -, le⟩ := g.le w a
    obtain ⟨t, s⟩ := (h.sum.mul_left C).of_norm_bounded fun k => le k (l k)
    rw [← (Equiv.addRight n).hasSum_iff, ← sub_self t]
    refine (s.sub ((Equiv.addRight n).hasSum_iff.2 s)).congr_fun fun k => ?_
    refine (congrArg I (funext fun ω => ?_)).trans (map_sub I (move w k (l k ∘ Θ)) (move w (k + n) (l (k + n) ∘ Θ)))
    change move w (k + n) (l (k + n) ∘ Φ) ω = _
    have : uniformiserPowers Λ (-k) • ω = uniformiserPowers Λ n • uniformiserPowers Λ (-(k + n)) • ω := by rw [smul_smul, ← uniformiserPowers_add]; congr 2; abel
    simp only [Pi.sub_apply, move, this, Function.comp, e, map_sub, sub_div]
    generalize uniformiserPowers Λ (-(k + n)) • ω = ω
    simp only [← h.shift k n, smul_y, Legs.l, Cover.q_smul, mul_pow, Finset.prod_mul_distrib]
    rw [mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ ((map_ne_zero _).2 (Units.ne_zero _)))]

variable (R) in
theorem IsIntegral.hasSum (h : IsIntegral ε v I) (g : Grows I L) {χ} (alg : IsAlg χ) (hw : ∀ τ, integerWeights χ τ = w τ ∧ 1 ≤ w τ) : ∃ N, ∀ (θ : J → Kˣ →ₜ* Rˣ) (Φ : Node Λ J → R) c l t,
    (∀ j (u : Kˣ), ‖(u : K)‖ = 1 → (θ j u : R) = algebraMap ℂ_[p] R ((ε j * sm χ) u)) → HasRes N .univ θ Φ c → IsCoeff Λ w L θ l →
    HasSum (fun k => integ I w k (l k ∘ Φ)) t → HasSum (fun k => ∑ σ, (l k (c σ) * ∏ j, ∏ τ, Λ.per (σ j) τ ^ w τ) • v χ σ (uniformiserPowers Λ k)) t := by
  obtain ⟨N, res⟩ := h.residue χ w alg hw
  use N
  rintro θ Φ c l t un ⟨Ξ, Θ, a, e, b, x, rfl, z, o⟩ co s
  refine sub_zero t ▸ (s.sub (b.hasSum g co)).congr_fun fun k => ?_
  rw [← map_sub, show l k ∘ Φ - l k ∘ Θ = l k ∘ Ξ by ext; simp [e]]
  refine (res _ (by norm_num) _ (fun par σ => l k (a par σ)) (x.map (l k)).isInt (fun ω j n => by simp [z ω j (by simp) n]) (fun par σ γ u => ?_) k).symm
  refine (((l k).isBigO_comp _ _).trans (o par σ γ u)).congr_left fun ω => ?_
  rw [Finset.prod_congr rfl fun j _ => un j (γ j)⁻¹ (by rw [Units.val_inv_eq_inv_val, norm_inv, u, inv_one]), ← map_prod, mul_comm, ← Algebra.smul_def,
    map_sub, map_smul, smul_eq_mul, mul_comm]
  simp only [map_inv, Units.val_inv_eq_inv_val]
end ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
