import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.BoxDecomposition
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.Cell
noncomputable section
open Matrix NumberField Filter Topology Set
open NumberField.ComplexEmbedding (conjugate)
open scoped Real
namespace ArtinSoluble.Z.K.Katz
open Ad (ev)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {P : Set (Pl k)} {n : Type} [Fintype n] [DecidableEq n]
  {Z : Set (n → Af k)} {m : ℕ} (e : n → (k →+* ℂ) → ℕ)

theorem idem_compl : idem Pᶜ = 1 - idem P := Ad.ev_ext fun w => by by_cases h : w ∈ P <;> simp [Ad.ev_idem, h]

variable {X} in
theorem Tamely.padicEmbHom_idem_of_tamely (h : Tamely X P) (σ) : pe X σ (idem P) = pe X σ (idem X.conn) := by
  rw [← sub_eq_zero, ← _root_.map_sub, ← idem_diff h.le]
  refine (IsIdempotentElem.iff_eq_zero_or_one.1 (IsIdempotentElem.map (idem_mul_of le_rfl) (pe X σ))).resolve_right fun e => ?_
  obtain ⟨l, n, m⟩ := h.den (algebraMap k _ (p : k)⁻¹)
  have := norm_padicEmbHom_le_one X σ (idem_mul_mem.2 m)
  simp [e, padicEmbHom_algebraMap] at this
  rw [mul_inv_le_iff₀ (by simp [NeZero.ne]), one_mul] at this
  exact n (Ad.norm_nat.1 (this.trans_lt (Ad.norm_nat.2 dvd_rfl)))

theorem frac_sum {I : Type} (F : Finset I) (c : I → ℂ) (f : I → (n → k) → ℂ) {φ} (h : ∀ y, φ (X.co y) = ∑ a ∈ F, c a * f a y) :
    X.frac φ e = ∑ i ∈ F, c i • fun l u : n × X.Φ → ℂ =>
      Function.extend (emb X.Φ) (f i) 0 l * ∏ a, u a ^ e a.1 a.2 * star (l a) ^ e a.1 (conjugate a.2.1) := by
  funext l u
  simp only [CMTypeData.frac, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul, Function.extend]
  congr 1; split_ifs <;> simp [h]

def monom (y : n → Af k) : ℂ_[p] := ∏ a : n × X.Φ, pe X a.2 (y a.1) ^ e a.1 a.2 * pe X (conjugate a.2.1) (y a.1) ^ e a.1 (conjugate a.2.1)

theorem test_eq (hX : X.mixed = ∅) (x m) : X.test x m e = (box univ x (m : k)).indicator (monom X e) := by
  refine congrArg₂ Set.indicator (by simp [hX, box]) (funext fun y => ?_)
  classical
  rw [monom, Fintype.prod_prod_type, Finset.filter_true_of_mem (by simp [hX])]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← X.Φ.prod_mul_prod_compl, ← Finset.prod_bijective (s := X.Φ) (t := X.Φᶜ) conjugate star_involutive.bijective (by simp [X.type]) fun _ _ => rfl,
    ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort]
  simp only [padicEmb_eq_padicEmbHom]

def ratio : ℂ_[p] := ∏ a : n × X.Φ, (pe X a.2 X.b / X.Ω a.2) ^ e a.1 a.2 *
  (X.ι (2 * π * Complex.I) / (pe X (conjugate a.2.1) X.b * X.Ω a.2)) ^ e a.1 (conjugate a.2.1)

variable (Z) in
def mass (t : Frac (n × X.Φ) →ₛₗ[X.ι] ℂ_[p]) : ((n → Af k) → ℂ) →+ ℂ_[p] :=
  .mk' (fun φ => X.per e * t (X.frac (Z.indicator φ) e)) fun a b => by
    rw [← mul_add, ← _root_.map_add, indicator_add']
    congr 2; funext l u
    simp only [CMTypeData.frac, Pi.add_apply, ← add_mul, Function.extend]
    congr 1; split_ifs <;> simp

variable {X} (hX : X.mixed = ∅) (hZ : X.IsFin Z) (hP : Tamely X P)
include hX hZ hP

theorem exists_cells (t) (m0 : m ≠ 0) (x : n → Af k) {U V : _ → Prop} (hU : ∀ᶠ g in 𝓝 (idem X.conn * algebraMap k _ (m : k)⁻¹), U g)
    (hV : ∀ᶠ v in 𝓝 (idem X.conn • x), V v) : ∃ (γ : k) (u : n → k) (g : Af k) (F : Finset (n → k)) (c : _ → ℂ_[p]),
      U g ∧ (V fun i => X.b.1 * algebraMap k _ (u i)) ∧ (∀ σ : k →+* ℂ, X.ι (σ γ) = pe X σ X.b * pe X σ g) ∧ (∀ σ : X.Φ, ‖m * pe X σ g‖ = 1) ∧
      (∀ a ∈ F, IsCell X Z γ a u ∧ X.co a ∈ coset P x m ∧ c a ∈ Witt p) ∧
      ∀ e, (∏ a : n × X.Φ, m * pe X a.2 g) * mass X Z e t (schwartz P x m) = ∑ y ∈ F, c y * (ratio X e *
        ((∏ a : n × X.Φ, X.ι (a.2.1 γ) / X.Ω a.2) * t (cell X γ y u (fun a => e a.1 a.2) fun a => e a.1 (conjugate a.2.1)))) := by
  have one : ∀ᶠ g in 𝓝 (idem X.conn * algebraMap k _ (m : k)⁻¹), ∀ σ : X.Φ, m * pe X σ g ∈ Metric.sphere 0 1 := eventually_all.2 fun σ =>
    ((IsUltrametricDist.isOpen_sphere _ one_ne_zero).preimage (f := fun g => m * pe X σ g) (by fun_prop)).mem_nhds
      (by simp [padicEmbHom_idem_conn X hX, padicEmbHom_algebraMap, m0])
  obtain ⟨⟨γ, u⟩, f, ⟨a, one⟩, b⟩ := ((dense_units X.b⁻¹).prodMap (DenseRange.piMap fun _ : n => dense_units X.b)).mem_nhds
    ((eventually_fine hZ hP.le m0 x).and ((hU.and one).prod_nhds hV))
  obtain ⟨F, c, h, eq⟩ := Fine.cut (γ := γ.1) (u := fun i => u i) f γ.ne_zero (fun i => (u i).ne_zero) hZ hX hP m0
  have eg : ∀ σ : k →+* ℂ, X.ι (σ γ) = pe X σ X.b * pe X σ (X.b⁻¹.1 * algebraMap k _ γ.1) := fun σ => by
    rw [← _root_.map_mul, Units.mul_inv_cancel_left, padicEmbHom_algebraMap]
  refine ⟨γ, fun i => u i, X.b⁻¹.1 * algebraMap k _ γ.1, F, _, a, b, eg, fun σ => mem_sphere_zero_iff_norm.1 (one σ), h, fun e => ?_⟩
  generalize X.b⁻¹.1 * algebraMap k _ γ.1 = g at eg
  have : (∏ a : n × X.Φ, m * pe X a.2 g) * X.per e = (∏ _ : n × X.Φ, (m : ℂ_[p])) * ratio X e * ∏ a : n × X.Φ, X.ι (a.2.1 γ) / X.Ω a.2 := by
    simp only [CMTypeData.per, ratio, ← Finset.prod_mul_distrib, eg, padicEmb_eq_padicEmbHom]
    exact Finset.prod_congr rfl fun _ _ => by ring
  rw [mass, AddMonoidHom.mk'_apply, ← mul_assoc, this, show X.frac _ e = ∑ y ∈ F, c y • cell X γ y (fun i => u i) (fun a => e a.1 a.2)
    fun a => e a.1 (conjugate a.2.1) from frac_sum X e F c _ eq, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smulₛₗ, smul_eq_mul]; ring

omit hZ in
theorem etale (m0 : m ≠ 0) {x} {y : n → k} (co : X.co y ∈ coset P x m) {γ g} (eg : ∀ σ : k →+* ℂ, X.ι (σ γ) = pe X σ X.b * pe X σ g)
    (one : ∀ σ : X.Φ, ‖m * pe X σ g‖ = 1) (i σ) (s : σ ∈ X.Φ) : ‖X.ι (σ (y i))‖ ≤ ‖X.ι (σ γ)‖ := by
  have := norm_pe_le_one_of_psi_eq_one X σ (z := idem P * idem X.conn * m * X.co y i) fun o ho => by
    refine Eq.trans (congrArg _ (by rw [single_dotProduct]; ring)) (co.2 (Pi.single i (m * (idem X.conn * o))) (Ad.mem_box.2 fun j w _ => ?_))
    obtain rfl | ne := eq_or_ne j i
    · rw [Pi.single_eq_same, Pi.zero_apply, sub_zero, _root_.map_mul, Ad.val_nat]
      exact mul_le_of_le_one_right' (mul_mem (idem_mem X.conn) ho w)
    · simp [ne]
  rw [idem_mul_of hP.le, _root_.map_mul, _root_.map_mul, padicEmbHom_idem_conn X hX, if_pos s, one_mul, _root_.map_natCast, ← one ⟨σ, s⟩, norm_mul, norm_mul] at this
  rw [eg, ← padicEmbHom_algebraMap, ← X.b.mul_inv_cancel_left (algebraMap k _ (y i)), _root_.map_mul, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left this (by simpa)) (norm_nonneg _)

variable [Nonempty n] {μ : ((n → Af k) → ℂ_[p]) → (Fin (dim k n) → (n → Af k) → ℂ_[p]) → ℂ_[p]} {t : Frac (n × X.Φ) →ₛₗ[X.ι] ℂ_[p]}
  (hμ : X.IsResidue Z μ) (ht : X.HasValues Z μ t)
include hμ ht

theorem box_witt (m0 : m ≠ 0) (x) : mass X Z 0 t (schwartz P x m) ∈ Witt p := by
  by_contra no
  obtain ⟨γ, u, g, F, c, hU, -, eg, one, h, eq⟩ := exists_cells hX hZ hP t m0 x
    (((Subring.isClosed_topologicalClosure _ : IsClosed (Witt p : Set ℂ_[p])).isOpen_compl.preimage
      (f := fun g => (∏ a : n × X.Φ, m * pe X a.2 g) * mass X Z 0 t (schwartz P x m)) (by fun_prop)).eventually_mem
      (show _ ∉ Witt p by simpa [padicEmbHom_idem_conn X hX, padicEmbHom_algebraMap, m0] using no)) (eventually_true _)
  exact hU (show _ * _ ∈ Witt p from eq 0 ▸ sum_mem fun y hy => mul_mem (h y hy).2.2
    (mul_mem (by simp [ratio]) (cell_witt X hX hZ hμ ht (h y hy).1 (etale hX hP m0 (h y hy).2.1 eg one))))

theorem box_moment {B : Set (n → Af k)} (cB : IsCompact B) (oB : IsOpen B) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ x ∈ B,
    ‖mass X Z e t (schwartz P x j.factorial) - monom X e x * mass X Z 0 t (schwartz P x j.factorial)‖ ≤ ε := by
  obtain ⟨R, hR⟩ := cB.exists_bound_of_continuousOn (Continuous.continuousOn
    (f := fun y (a : n × X.Φ) => (pe X a.2 (y a.1) / pe X a.2 X.b, pe X (conjugate a.2.1) (y a.1) * pe X (conjugate a.2.1) X.b)) (by fun_prop))
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt pos ‖ratio X e‖
  obtain ⟨η, η0, H⟩ := cell_moment X hX hZ hμ ht (fun a => e a.1 a.2) (fun a => e a.1 (conjugate a.2.1)) R δ0
  filter_upwards [eventually_norm_sub_lt_on_box cB (f := monom X e) (by unfold monom; fun_prop) pos,
    eventually_forall_mem_box_of_isOpen cB (P := fun _ y => y ∈ B) (oB.preimage continuous_snd) fun _ => id,
    eventually_all.2 fun σ : X.Φ => Ad.tendsto_factorial.eventually_mem
      ((isOpen_lt (f := fun z => ‖pe X σ z‖ / ‖pe X σ X.b‖) (g := fun _ => η) (by fun_prop) continuous_const).mem_nhds (by simpa))]
    with j un sub sm x hx
  have m0 := j.factorial_ne_zero
  simp only [bx, mem_setOf, _root_.map_natCast] at un sub sm
  generalize j.factorial = m at *
  obtain ⟨γ, u, g, F, c, hU, hV, eg, one, h, eq⟩ := exists_cells hX hZ hP t m0 x
    (eventually_all.2 fun σ : X.Φ => (isOpen_lt (f := fun g => ‖pe X (conjugate σ.1) X.b * pe X (conjugate σ.1) g‖) (g := fun _ => η)
      (by fun_prop) continuous_const).eventually_mem (by simpa [padicEmbHom_idem_conn X hX, X.type]))
    ((isClopen_box X.conn x (Nat.cast_ne_zero.2 m0)).2.eventually_mem
      ((Ad.box_congr (l := x) fun i w h => by simp [Ad.ev_idem, h]).2 (Ad.mem_box_self _ _)))
  rw [← one_mul ‖_‖, ← show ‖∏ a : n × X.Φ, m * pe X a.2 g‖ = 1 by simp only [norm_prod, one, Finset.prod_const_one], ← norm_mul, mul_sub,
    mul_left_comm, eq, eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg pos.le fun a ha => ?_
  obtain ⟨cl, co, cw⟩ := h a ha
  obtain ⟨y, hy, e1, e2⟩ : ∃ y ∈ box univ x (m : k), (∀ b : n × X.Φ, X.ι (emb X.Φ u b) = pe X b.2 (y b.1) / pe X b.2 X.b) ∧
      ∀ b : n × X.Φ, X.ι (star (emb X.Φ a b)) = pe X (conjugate b.2.1) (y b.1) * pe X (conjugate b.2.1) X.b := by
    have := Ad.glue_mem.2 ⟨hV, Ad.mem_box_self x _⟩
    refine ⟨_, Ad.glue_mem.2 ⟨fun i w _ => this i w trivial, co.1⟩, fun b => ?_, fun b => ?_⟩ <;>
      simp [idem_compl, hP.padicEmbHom_idem_of_tamely, padicEmbHom_idem_conn X hX, X.type, co_eq, padicEmbHom_algebraMap, emb] <;> field_simp [padicEmbHom_unit_ne_zero]
  have h1 := H γ a u cl (fun σ s => ⟨by
      rw [eg, norm_mul, mul_inv, inv_eq_of_mul_eq_one_left ((norm_mul _ _).symm.trans (one ⟨σ, s⟩)), inv_mul_eq_div]; exact (sm ⟨σ, s⟩).le,
      (congrArg norm (eg (conjugate σ))).trans_le (le_of_lt (hU ⟨σ, s⟩))⟩)
    fun b => by rw [e1, e2]; exact norm_prod_le_iff.1 ((norm_le_pi_norm _ b).trans (hR y (sub x hx y hy)))
  have h0 := Witt.norm_le ⟨_, cell_witt X hX hZ hμ ht cl (etale hX hP m0 co eg one)⟩
  have key : ratio X e * (∏ b, (X.Ω b.2 * X.ι (emb X.Φ u b)) ^ e b.1 b.2 *
      (X.Ω b.2 / X.ι (2 * π * Complex.I) * X.ι (star (emb X.Φ a b))) ^ e b.1 (conjugate b.2.1)) * ∏ a : n × X.Φ, X.ι (a.2.1 γ) / X.Ω a.2 =
      monom X e y * ∏ a : n × X.Φ, X.ι (a.2.1 γ) / X.Ω a.2 := by
    simp only [ratio, monom, ← Finset.prod_mul_distrib, e1, e2]
    refine Finset.prod_congr rfl fun b _ => ?_
    by_cases z : X.Ω b.2 = 0; · simp only [z, div_zero, mul_zero]
    have := (map_ne_zero X.ι).2 Complex.two_pi_I_ne_zero
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow]
    congr 3 <;> field_simp [padicEmbHom_unit_ne_zero]
  refine le_of_eq_of_le (congrArg norm ?_) ((norm_mul_le_of_le (Witt.norm_le ⟨_, cw⟩) ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((norm_mul_le_of_le le_rfl h1).trans hδ.le) ((norm_mul_le_of_le (un x hx y hy).le h0).trans (mul_one ε).le)))).trans (one_mul ε).le)
  simp only [show ratio X (0 : n → _) = 1 by simp [ratio], Pi.zero_apply, ← Pi.zero_def]
  linear_combination c a * t (cell X γ a u 0 0) * key

theorem exists_measure : ∃ ν : AdelicDistribution k p n, IsDist ν ∧
    ∀ x m, m ≠ 0 → ∀ e, ν (X.test x m e) = X.per e * t (X.frac (Z.indicator (schwartz P x m)) e) := by
  obtain ⟨T, hT⟩ := exists_fourier (n := n) P
  choose N hN using fun e => exists_linear ((mass X Z e t).comp T.toAddMonoidHom)
  have k : ∀ e x {m : ℕ}, m ≠ 0 → N e ((box univ x (m : k)).indicator 1) = mass X Z e t (schwartz P x m) := fun e x m h =>
    (hN e _).trans (congrArg (mass X Z e t) (hT x m h))
  refine (exists_dist (N 0) fun j x => k 0 x j.factorial_ne_zero ▸ box_witt hX hZ hP hμ ht j.factorial_ne_zero x).imp fun ν h =>
    ⟨h.1, fun x m m0 e => ?_⟩
  have o := (isClopen_box univ x (Nat.cast_ne_zero.2 m0)).2
  rw [test_eq X e hX, h.2 _ _ (N e) (isCompact_box _ _) o fun ε pos => ?_, k e x m0]; · rfl
  simpa only [k _ _ (Nat.factorial_ne_zero _)] using box_moment e hX hZ hP hμ ht (isCompact_box _ _) o pos

end ArtinSoluble.Z.K.Katz
