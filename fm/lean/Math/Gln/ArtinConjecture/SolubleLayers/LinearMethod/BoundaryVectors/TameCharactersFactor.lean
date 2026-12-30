import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec.GroupRingFactorisation
open C.Rec Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}

theorem pow_near {L : Type} [NormedField L] [IsUltrametricDist L] {x : L} (h : ‖x - 1‖ < 1) (m : ℕ) : ‖x ^ m - 1‖ < 1 := by
  obtain ⟨u, rfl⟩ := CoefficientExtension₂.lift h
  exact (u ^ m).2

theorem digit_pow {L : Type} [NormedField L] [IsUltrametricDist L] {t u : L} {m : ℕ} (e : t ^ m = t) (hu : ‖u‖ = 1) (h : ‖u - t‖ < 1) :
    ‖u ^ (m - 1) - 1‖ < 1 := by
  rcases m with _ | m; · simp
  have u0 := norm_ne_zero_iff.1 (ne_zero_of_eq_one hu)
  rw [pow_succ, mul_eq_right₀ (by rintro rfl; simp [hu] at h)] at e
  simpa only [div_pow, e, div_sub_one (pow_ne_zero _ u0), norm_div, norm_pow, hu, one_pow, div_one, norm_sub_rev, Nat.add_sub_cancel] using
    pow_near (x := t / u) (by rwa [div_sub_one u0, norm_div, hu, div_one, norm_sub_rev]) m

theorem root_eq_one {x : ℂ_[p]} {m : ℕ} (hm : p.Coprime m) (e : x ^ m = 1) (h : ‖x - 1‖ < 1) : x = 1 := by_contra fun n => by
  have : ‖∑ i ∈ .range m, (x ^ i - 1)‖ < 1 := Finset.sum_induction _ (‖·‖ < 1) (fun _ _ => C.Rec.Ser.add_lt') (by simp) fun i _ => pow_near h i
  have k : ‖(m : ℂ_[p])‖ = 1 := by rwa [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  simp [geom_sum_eq n, e, k] at this

theorem exists_inv {R A J : Type} [CommRing R] [IsLocalRing R] [CommRing A] [Fintype J] (h : ¬ IsUnit (p : R)) (φ : R →+* A) (B : Subring A)
    (hB : ∀ r, φ r ∈ B) {r : R} (hr : IsUnit r) (μ : J → R) (ζ : J → A) (m : ∀ j, ζ j ∈ B) (n : ℕ) (e : ∀ j, ζ j ^ p ^ n = 1) :
    ∃ v ∈ B, (φ r + ∑ j, φ (μ j) * (ζ j - 1)) * v = 1 := by
  let _ := φ.toAlgebra
  let C : Subalgebra R A := { B with algebraMap_mem' := hB } ⊓ integralClosure R A
  have : Algebra.IsIntegral R C := le_integralClosure_iff_isIntegral.1 inf_le_right
  let z (j) : C := ⟨ζ j, m j, IsIntegral.of_pow (pow_pos hp.out.pos n) (e j ▸ isIntegral_one)⟩
  have : IsUnit (algebraMap R C r + ∑ j, algebraMap R C (μ j) * (z j - 1)) := by_contra fun k => by
    obtain ⟨M, hM, k⟩ := exists_max_ideal_of_mem_nonunits k
    have := (IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) M)).ge h
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, map_natCast, ← CharP.charP_iff_prime_eq_zero hp.out] at this
    refine hM.ne_top (M.eq_top_of_isUnit_mem ((M.add_mem_iff_left (sum_mem fun j _ => M.mul_mem_left _
      (hM.isPrime.mem_of_pow_mem (p ^ n) ?_))).1 k) (hr.map _))
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub, sub_pow_char_pow, ← map_pow, show z j ^ p ^ n = 1 from Subtype.ext (e j)]; simp
  obtain ⟨v, e⟩ := this.exists_right_inv
  apply_fun C.val at e
  simp only [map_mul, map_add, map_sum] at e
  exact ⟨v, v.2.1, e⟩

def zq : (Z2 p)ˣ →* Q2 p := ⟨⟨fun z => ⟨z.1.1, z.1.2.1⟩, rfl⟩, fun _ _ => rfl⟩

theorem isUnit_iff {z : Z2 p} : IsUnit z ↔ ‖z.1‖ = 1 := by
  rw [← IsLocalRing.notMem_maximalIdeal, CoefficientExtension₂.mem_max, z.2.2.not_lt_iff_eq]

theorem norm_inc (z : Z2 p) : ‖inc z‖ = ‖z.1‖ := PadicComplex.norm_extends p _
theorem norm_unramifiedUnit_eq_one (z : (Z2 p)ˣ) : ‖zq z‖ = 1 := isUnit_iff.1 z.isUnit
theorem mem_unramifiedIntegers_iff {c : ℂ_[p]} : c ∈ W2 p ↔ ∃ z, inc z = c := ⟨fun ⟨z, h, e⟩ => ⟨⟨z, h⟩, e⟩, fun ⟨z, e⟩ => ⟨z, z.2, e⟩⟩

theorem isInducing_unramifiedUnit : IsInducing (zq (p := p)) :=
  (Continuous.isClosedEmbedding (f := zq (p := p)) ((continuous_subtype_val.comp Units.continuous_val).subtype_mk _)
    fun _ _ e => Units.ext (Subtype.ext (congrArg Subtype.val e :))).isInducing

variable (p) in
abbrev Ch : Type := (Z2 p)ˣ →* ℂ_[p]ˣ

theorem exists_tame (ϰ : Ch p) : ∃ τ : Ch p, (∀ z, τ z ^ (p ^ 2 - 1) = 1) ∧ (IsOfFinOrder ϰ → ∀ᶠ n in atTop, ∀ z, ϰ z ^ p ^ (2 * n) = τ z) := by
  by_cases h : IsOfFinOrder ϰ; swap; · exact ⟨1, by simp, (absurd · h)⟩
  have := CoefficientExtension₂.ultra (Q2 p)
  obtain ⟨ε, ε0, hε⟩ := (isInducing_unramifiedUnit.basis_nhds Metric.nhds_basis_closedBall).eventually_iff.1 ((isOfFinOrder_iff.1 h).eventually_eq 1)
  obtain ⟨k, hk⟩ := CoefficientExtension₂.exists_pow p (Q2 p) ε0
  have e : ∀ z, (ϰ z ^ p ^ (2 * k)) ^ (p ^ 2 - 1) = 1 := fun z => by
    obtain ⟨t, a, b⟩ := Q2.exists_digit (norm_unramifiedUnit_eq_one z).le
    have := @hε ((z ^ (p ^ 2 - 1)) ^ p ^ k) (mem_closedBall_iff_norm.2 (by
      simpa only [map_pow, map_one] using hk _ (digit_pow a (norm_unramifiedUnit_eq_one z) (b.trans_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))))))
    rw [pow_right_comm, two_mul, pow_add, pow_mul, ← map_pow, ← map_pow, this, map_one, one_pow]
  refine ⟨ϰ ^ p ^ (2 * k), e, fun _ => eventually_atTop.2 ⟨k, Nat.le_induction (fun _ => rfl) fun n _ ih z => ?_⟩⟩
  rw [Nat.mul_succ, pow_add, pow_mul, ih, ← pow_sub_one_mul (pow_ne_zero 2 hp.out.ne_zero), MonoidHom.pow_apply, e, one_mul]

def tame (ϰ : Ch p) : Ch p := (exists_tame ϰ).choose

variable (ϰ : Ch p)

theorem tame_pow (z) : tame ϰ z ^ (p ^ 2 - 1) = 1 := (exists_tame ϰ).choose_spec.1 z
theorem tame_lim {ϰ : Ch p} (h : IsOfFinOrder ϰ) : ∀ᶠ n in atTop, ∀ z, ϰ z ^ p ^ (2 * n) = tame ϰ z := (exists_tame ϰ).choose_spec.2 h
theorem ord_pos : 0 < p ^ 2 - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp.out.one_lt two_ne_zero)
theorem tame_fin : IsOfFinOrder (tame ϰ) := isOfFinOrder_iff_pow_eq_one.2 ⟨_, ord_pos (p := p), MonoidHom.ext (tame_pow ϰ)⟩

theorem tame_mem (z) : (tame ϰ z).1 ∈ W2 p := by
  have := NeZero.of_pos (ord_pos (p := p))
  obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ 2 - 1)
  obtain ⟨i, -, e⟩ := (hu.map_of_injective (algebraMap _ ℂ_[p]).injective).eq_pow_of_pow_eq_one (ξ := (tame ϰ z).1) (congrArg Units.val (tame_pow ϰ z))
  exact e ▸ (W2 p).pow_mem ⟨u, ⟨IntermediateField.subset_adjoin _ _ (hu.mem_nthRootsFinset ord_pos), (hu.isOfFinOrder ord_pos.ne').norm_eq_one.le⟩, rfl⟩ i

theorem tame_sep {ϰ ϰ' : Ch p} (h : tame ϰ ≠ tame ϰ') : ∃ z, ∃ c ∈ W2 p, ((tame ϰ z).1 - tame ϰ' z) * c = 1 := by
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 h
  obtain ⟨c, e⟩ := mem_unramifiedIntegers_iff.1 (sub_mem (tame_mem ϰ z) (tame_mem ϰ' z))
  have : IsUnit c := isUnit_iff.2 (c.2.2.eq_of_not_lt fun lt => hz (div_eq_one.1 (Units.ext (root_eq_one (m := p ^ 2 - 1)
    (((Nat.coprime_self_sub_right (pow_pos hp.out.pos 2)).2 (by simp)).of_dvd_left (dvd_pow_self p two_ne_zero))
    (by rw [← Units.val_pow_eq_pow_val, div_pow, tame_pow, tame_pow]; simp) (by
      rwa [Units.val_div_eq_div_val, div_sub_one (Units.ne_zero _), norm_div, ← e, norm_inc,
        IsOfFinOrder.norm_eq_one (a := (tame ϰ' z).1) (isOfFinOrder_iff_pow_eq_one.2 ⟨_, ord_pos, congrArg Units.val (tame_pow ϰ' z)⟩), div_one])))))
  obtain ⟨d, hd⟩ := this.exists_right_inv
  exact ⟨z, _, mem_unramifiedIntegers_iff.2 ⟨d, rfl⟩, by rw [← e, ← map_mul, hd, map_one]⟩

theorem exists_angle (ι L : Type) [Fintype ι] [Nonempty ι] [NormedField L] [IsUltrametricDist L] :
    ∃ f : (ι → L) → L, (∀ (z : L) v, ‖z‖ = 1 → f (z • v) = z * f v) ∧ ∀ v ≠ 0, ‖f v‖ = 1 ∧ ContinuousAt f v := by
  let s (v : ι → L) := Classical.epsilon fun x : ι × L => ‖v x.1‖ = ‖v‖ ∧ ‖x.2‖ = ‖v‖
  refine ⟨fun v => v (s v).1 / (s v).2, fun z v h => by simp [s, norm_smul, h, mul_div_assoc], fun v hv => ⟨?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := (IsGreatest.pi_norm v).1
    have := Classical.epsilon_spec (p := fun x : ι × L => ‖v x.1‖ = ‖v‖ ∧ ‖x.2‖ = ‖v‖) ⟨(i, v i), hi, hi⟩
    simp [s, this, hv]
  refine ((continuous_apply (s v).1).div_const (s v).2).continuousAt.congr ?_
  have k {A : Type} [NormedAddCommGroup A] [IsUltrametricDist A] {a b : A} {r} (h : ‖b - a‖ < r) (e : ‖a‖ = r) : ‖b‖ = r := by
    subst e; simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  filter_upwards [eventually_norm_sub_lt v (norm_pos_iff.2 hv)] with w hw
  have (i : ι) : ‖w i‖ = ‖v‖ ↔ ‖v i‖ = ‖v‖ :=
    have h : ‖w i - v i‖ < ‖v‖ := (norm_le_pi_norm (w - v) i).trans_lt hw
    ⟨k (by rwa [norm_sub_rev]), k h⟩
  simp only [s, k hw rfl, this]

variable (F : Model 𝔈 K)

theorem coe_cen (z) : (cen N F z).1 = ofUnramifiedQuadraticIntegers F z • 1 := Algebra.algebraMap_eq_smul_one (ofUnramifiedQuadraticIntegers F z)

theorem cen_mem (z) : cen N F z ∈ cpt K N := by
  refine ⟨fun r c => ?_, ?_⟩
  · rw [coe_cen, Matrix.smul_apply, smul_eq_mul, norm_mul, FarTwistSite.norm_ofUnramifiedQuadraticIntegers, Matrix.one_apply]; split <;> simp
  · rw [Matrix.GeneralLinearGroup.val_det_apply, coe_cen, Matrix.det_smul, Matrix.det_one, mul_one, norm_pow, FarTwistSite.norm_ofUnramifiedQuadraticIntegers, one_pow]

theorem exists_continuous_center_equivariant [Nonempty (Fin N)] : ∃ pr : GL (Fin N) K → (Z2 p)ˣ, Continuous pr ∧ ∀ z k, pr (cen N F z * k) = z * pr k := by
  have := CoefficientExtension₂.ultra (Q2 p)
  obtain ⟨f, sm, h⟩ := exists_angle (F.Idx N) (Q2 p)
  replace h := fun k : GL (Fin N) K => h (F.vec k.1) fun e => k.ne_zero (F.vec_bijective.1 (e.trans (by funext i; simp [Model.vec])))
  have (k : GL (Fin N) K) : ∃ z, zq z = f (F.vec k.1) := ⟨((isUnit_iff (z := ⟨_, (f (F.vec k.1)).2, (h k).1.le⟩)).2 (h k).1).unit, rfl⟩
  choose pr e using this
  refine ⟨pr, isInducing_unramifiedUnit.continuous_iff.2 ?_, fun z k => isInducing_unramifiedUnit.injective ?_⟩
  · simp only [comp_def, e]
    exact continuous_iff_continuousAt.2 fun k => (h k).2.comp (f := fun k : GL (Fin N) K => F.vec k.1)
      (F.vecHomeo.continuous.comp Units.continuous_val).continuousAt
  · rw [map_mul, e, e, ← sm _ _ (norm_unramifiedUnit_eq_one z), Units.val_mul, coe_cen, smul_one_mul]
    exact congrArg f (funext fun i => congrFun (F.repr_inclusion_mul (zq z) _) _)

end ArtinSoluble.L.Vec.GroupRingFactorisation
