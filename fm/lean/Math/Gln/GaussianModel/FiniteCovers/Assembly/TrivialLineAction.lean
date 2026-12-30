import Gln.GaussianModel.FiniteCovers.Assembly.Eigenvalues
import Gln.GaussianModel.Foundations.Galois.CompactGroups.Main

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Integers Automorphic FiniteCoverTheory.Statement
open QuaternionForms (WeilReal)
open Complex (I exp)
open scoped ComplexConjugate

variable {Z : Flow} {δ : Z → ℂ} {τ : ℝ} {ι : WeilReal →ₜ* Z} {H : Subgroup Z} {d a : ℕ}

theorem isProperMap_pos (Z : Flow) : IsProperMap Z.pos := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨Z.continuous_pos, fun K c => ?_⟩
  exact ((c.image Z.continuous_real).mul Z.isCompact_ker).of_isClosed_subset (c.isClosed.preimage Z.continuous_pos)
    fun z m => ⟨_, ⟨_, m, rfl⟩, _, Z.pos_phase z, Z.real_mul_phase z⟩

theorem exists_line (c : IsChar 1 δ) (real : ∀ t, δ (Z.real t) = exp (τ * t * I)) (ne : τ ≠ 0) :
    ∃ (Z' : Flow) (e : Z' ≃ₜ* Z), (∀ z, Z.pos (e z) = Z'.pos z) ∧ ((∀ t, ∃ z, δ z = 1 ∧ Z.pos z = t) → ∀ t, δ (e (Z'.real t)) = 1) := by
  by_cases onto : ∀ t, ∃ z, δ z = 1 ∧ Z.pos z = t
  swap; exact ⟨Z, .refl Z, fun _ => rfl, (absurd · onto)⟩
  let f : Z →* ℂ := ⟨⟨δ, by simpa using c.map_one⟩, c.map_mul⟩
  have proper : IsProperMap (Z.posHom.comp f.ker.subtype) := by
    exact (isProperMap_pos Z).comp (isClosed_eq c.continuous continuous_const).isProperMap_subtypeVal
  obtain ⟨s, cont, pos, central⟩ := Galois.exists_section _ proper fun t => have ⟨z, m, e⟩ := onto t.toAdd; ⟨⟨z, m⟩, e⟩
  let P : Flow.Pre Z := ⟨Z.pos, Z.pos_mul, Z.continuous_pos, Z.isCompact_ker, fun t => s (.ofAdd t), by simp, fun _ => pos _, fun t z => by
    obtain ⟨x, e⟩ := (Complex.norm_eq_one_iff _).1 (c.norm_eq z)
    have m : Z.real (-(x / τ)) * z ∈ f.ker := show δ _ = 1 by
      rw [c.map_mul, real, ← e, ← Complex.ofReal_mul, mul_neg, mul_div_cancel₀ _ ne, ← Complex.exp_add]; simp
    simpa [Z.real_neg] using (Commute.mul_right (Z.real_comm (x / τ) _).symm ((central (.ofAdd t) ⟨_, m⟩).map f.ker.subtype)).eq,
    continuous_subtype_val.comp (cont.comp continuous_ofAdd)⟩
  let ν : GroupSeminorm Z := ⟨(dist · 1), dist_self _, fun a b => by simpa using Z.dist_mul_mul_le a b 1 1, fun a => by simpa using dist_inv_inv a 1⟩
  have comm (a b : Z) : dist (a * b) 1 = dist (b * a) 1 := by rw [← dist_mul_right _ _ a, ← dist_mul_left a (b * a)]; simp only [mul_assoc, mul_one, one_mul]
  exact ⟨(P.isNorm_supNorm ν (fun _ _ => dist_eq_zero.1) comm (continuous_id.dist continuous_const)).flow, .refl Z, fun _ => rfl, fun _ _ => (s _).2⟩

theorem isConj_toWeil (u : ℂˣ) : IsConj (toWeil u) (toWeil (star u)) := by
  let j : WeilReal := ⟨.mk0 ⟨0, 0, 1, 0⟩ fun h => one_ne_zero (congrArg QuaternionAlgebra.imJ h), .inr ⟨rfl, rfl⟩⟩
  refine isConj_iff.2 ⟨j, mul_inv_eq_of_eq_mul (Subtype.ext (Units.ext ?_))⟩
  change j.1.1 * (u.1 : Quaternion ℝ) = ((conj u.1 : ℂ) : Quaternion ℝ) * j.1.1
  have : j.1.1.re = 0 ∧ j.1.1.imI = 0 ∧ j.1.1.imJ = 1 ∧ j.1.1.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  ext <;> simp [this]

variable (ι) in
def Stiff : Prop := ∀ (Z' : Flow) (e : Z' ≃ₜ* Z), (∀ z, Z.pos (e z) = Z'.pos z) → ∀ ρ : Unitary (⊤ : Subgroup Z') 1, Still ρ →
  HasWeight (.comp e.symm ι) ρ 0 → (Set.range ρ).Finite

theorem Stiff.frequency (h : Stiff ι) (pos : ∀ t, ∃ u, Z.pos (ι (toWeil u)) = t) (c : IsChar 1 δ) (real : ∀ t, δ (Z.real t) = exp (τ * t * I))
    (k : ∀ u, δ (ι (toWeil (u * star u))) = 1) : τ = 0 := by
  by_contra ne
  have one u : δ (ι (toWeil u)) = 1 := by
    obtain ⟨v, rfl⟩ := exists_units_pow u two_ne_zero
    have : δ (ι (toWeil v)) = δ (ι (toWeil (star v))) := c.eq_of_isConj (ι.1.map_isConj (isConj_toWeil v))
    simpa [sq, c.map_mul, ← this] using k v
  obtain ⟨Z', e, keeps, line⟩ := exists_line c real ne
  obtain ⟨ρ, cont, unitary, tr⟩ := c.comp (e.toMonoidHom.comp (⊤ : Subgroup Z').subtype) (e.continuous.comp continuous_subtype_val)
  replace tr x : (ρ x).trace = δ (e x.1) := tr x
  have fin := h Z' e keeps ⟨ρ.codRestrict _ unitary, cont.subtype_mk _⟩
    (fun t x m => eq_one_of_trace ((tr x).trans (by simpa [m] using line (fun t => have ⟨u, p⟩ := pos t; ⟨_, one u, p⟩) t)))
    ((hasWeight_zero isOpen_univ).2 fun g u x m => eq_one_of_trace ((tr x).trans (by simpa [m, c.map_conj] using one u)))
  have sub : Set.range (fun t => δ (Z.real t)) ⊆ (·.1.trace) '' Set.range (ρ.codRestrict _ unitary) := by
    rintro _ ⟨t, rfl⟩; exact ⟨_, ⟨⟨e.symm (Z.real t), trivial⟩, rfl⟩, (tr _).trans (by simp)⟩
  have := ((fin.image _).subset sub).countable.isTotallyDisconnected _ subset_rfl (isPreconnected_range (c.continuous.comp Z.continuous_real))
    ⟨Real.pi / τ, rfl⟩ ⟨0, rfl⟩
  simp only [real, ← Complex.ofReal_mul, mul_div_cancel₀ _ ne] at this
  norm_num at this

theorem eq_of_add_eq {x y : ℂ} {m n : ℕ} (a : ‖x‖ ≤ m) (b : ‖y‖ ≤ n) (e : x + y = m + n) : x = m := by
  have re : x.re + y.re = m + n := by simpa using congrArg Complex.re e
  have k : x.re = m := by linarith [x.re_le_norm, y.re_le_norm]
  exact Complex.ext k (Complex.abs_re_eq_norm.1 (x.abs_re_le_norm.antisymm (a.trans (k.ge.trans (le_abs_self _)))))

theorem ind_of_const (o : IsOpen (H : Set Z)) {f : H → ℂ} {z c} (h : ∀ g, ∃ m : g * z * g⁻¹ ∈ H, f ⟨_, m⟩ = c) : ind f z = H.index * c := by
  have := Curve.finite_cosets o
  let _ := Fintype.ofFinite (Z ⧸ H)
  rw [ind, finsum_congr (g := fun _ => c), finsum_eq_sum_of_fintype]
  · simp [Subgroup.index]
  · intro x
    obtain ⟨m, e⟩ := inv_inv x.out ▸ h x.out⁻¹
    simp_all

theorem isChar_det {G n : Type} [Group G] [TopologicalSpace G] [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n ℂ) (c : Continuous ρ)
    (u : ∀ g, ρ g ∈ Matrix.unitaryGroup n ℂ) : IsChar 1 fun g => (ρ g).det :=
  isChar_one_iff.2 ⟨c.matrix_det, fun g => CStarRing.norm_of_mem_unitary (E := ℂ) (Matrix.det_of_mem_unitary (α := ℂ) (u g)), by simp⟩

theorem isChar_exp (Z : Flow) (τ : ℝ) : IsChar 1 fun z : Z => exp (τ * Z.pos z * I) :=
  isChar_one_iff.2 ⟨by fun_prop, by simp [Complex.norm_exp], by simp [Z.pos_mul, mul_add, add_mul, Complex.exp_add]⟩

theorem Stiff.untwisted (h : Stiff ι) (pos : ∀ t, ∃ u, Z.pos (ι (toWeil u)) = t) (σ : Zeros.URep Z)
    (k : ∀ u z, z = ι (toWeil (u * star u)) → σ.char z * exp (τ * Z.pos z * I) = σ.dim) : σ.dim * τ = 0 := by
  have u z : σ.hom z ∈ Matrix.unitaryGroup σ.ι ℂ := by rw [Matrix.mem_unitaryGroup_iff, ← σ.unitary, ← map_mul, mul_inv_cancel, map_one]
  refine h.frequency pos ((isChar_exp Z (σ.dim * τ)).mul (isChar_det σ.hom σ.continuous u)) (by simp [σ.real]) fun v => ?_
  replace k := k v _ rfl
  generalize ι _ = z at k ⊢
  have un : exp (τ * Z.pos z * I) • σ.hom z ∈ Matrix.unitaryGroup σ.ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, (u z).2]
    simp [Complex.mul_conj', Complex.norm_exp]
  have one : exp (τ * Z.pos z * I) • σ.hom z = 1 :=
    congrArg Subtype.val (eq_one_of_trace_card (A := ⟨_, un⟩) ((Matrix.trace_smul ..).trans ((mul_comm ..).trans k)))
  simpa [← Complex.exp_nat_mul, mul_assoc, Zeros.URep.dim] using congrArg Matrix.det one

theorem trace_of_weight {ρ : Unitary H d} (w : HasWeight ι ρ a) {g u} {x : H} (h : x.1 = g * ι (toWeil (u * star u)) * g⁻¹) : (ρ x).1.trace = d := by
  obtain ⟨n, l, w⟩ := w g
  obtain ⟨y, k, e⟩ := w (u * star u)
  obtain rfl := Subtype.ext (h.trans k.symm)
  simp only [show (u * star u).1 = (‖u.1‖ ^ 2 : ℝ) by simp [Complex.mul_conj'], Complex.conj_ofReal, ← pow_add, Nat.add_sub_cancel' (l _)] at e
  simpa [mul_comm (d : ℂ)] using e

theorem isChar_unitary (ρ : Unitary H d) : IsChar d fun x => (ρ x).1.trace :=
  ⟨(Submonoid.subtype _).comp ρ.1, continuous_subtype_val.comp ρ.continuous, fun x => (ρ x).2, fun _ => rfl⟩

theorem Stiff.still (h : Stiff ι) (pos : ∀ t, ∃ u, Z.pos (ι (toWeil u)) = t) (o : IsOpen (H : Set Z)) {ρ : Unitary H d} (w : HasWeight ι ρ a) :
    Still ρ := by
  have mem := conj_mem o (ι.comp toWeil)
  rintro t ⟨_, m⟩ ⟨⟩
  refine eq_one_of_trace <| Curve.char_induction (P := fun d f => (∀ g u, f ⟨_, mem g (u * star u)⟩ = d) → f (⟨_, m⟩ : H) = d) (isChar_unitary ρ)
    (by simp) (fun a b i j k => ?_) (fun {d} ρ cont unitary irr k => ?_) fun _ _ => trace_of_weight w rfl
  · simp only [Pi.add_apply, Nat.cast_add] at k ⊢
    rw [i fun g u => eq_of_add_eq (a.norm_le _) (b.norm_le _) (k g u),
      j fun g u => eq_of_add_eq (b.norm_le _) (a.norm_le _) ((add_comm ..).trans ((k g u).trans (add_comm ..)))]
  obtain ⟨σ, τ, dim, e, -⟩ := Curve.exists_untwisted o ρ cont unitary irr
  have := Curve.finite_cosets o
  have index := H.index_ne_zero_of_finite
  have zero : σ.dim * τ = 0 := h.untwisted pos σ <| by
    rintro v _ rfl
    exact ((e _).symm.trans (ind_of_const o fun g => ⟨mem g (v * star v), k g v⟩)).trans (by simp [dim])
  obtain rfl : τ = 0 := (mul_eq_zero.1 zero).resolve_left (Nat.cast_ne_zero.2 (by simp [dim, index]))
  have := (e (Z.real t)).symm.trans (ind_of_const o (c := (ρ ⟨_, Curve.real_mem o t⟩).trace) fun g => by simp [← Z.real_comm, Curve.real_mem o t])
  show (ρ ⟨_, Curve.real_mem o t⟩).trace = _
  simpa [Zeros.URep.char, σ.real, show Fintype.card σ.ι = _ from dim, index] using this.symm

end FiniteCoverTheory.Join
