import Gln.GaussianModel.ArthurParameters.Ramified.CouplingProduct
import Gln.GaussianModel.ArthurParameters.Ramified.BoundedOrderMoment
import Gln.GaussianModel.ArthurParameters.Ramified.DominantRays
import Gln.GaussianModel.ArthurParameters.Satake.Spherical
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Cartan Chevalley NumberField Filter Topology MeasureTheory Matrix
open Satake (around periodic fin reduced)
open Soergel (exists_isKazhdanLusztigElement)
open GaussianFoundations.Ideles (Place)
open scoped InnerProductSpace
variable {ι n E V Z : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field E] [NumberField E] {C : Cartan ι} {G : Chevalley C n} {w : C.AffWeyl}

set_option maxHeartbeats 800000 in
theorem exists_form {v : Place E} {g} (h : G.InSpectrum v g) : ∃ ξ, G.IsForm v g (Change.KatoIdentity.rep (ultra (forms G v))) ξ := by
  classical
  obtain ⟨m, f, _, _, wave, h⟩ := h
  obtain rfl := G.eq_measure m
  have := QuotientGroup.discreteTopology (G.isOpen_integral v)
  have : Countable (_ ⧸ G.integral v) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨S, all⟩ := exists_surjective_nat (_ ⧸ G.integral v)
  choose φ meas one fixed near using fun k : ℕ => h ((Finset.range k).image fun j => (S j).out) (k : ENNReal)⁻¹ (by simp)
  have mem (i) : MemLp (φ i) 2 (G.measure E) := by simp [MemLp, (meas i).aestronglyMeasurable, one]
  let x : Spectrum.boundedNets ℕ _ := ⟨fun i => (mem i).toLp, 1, by simp [one]⟩
  have small {J : Type} (s : Finset J) (γ : J → G.points (v.adicCompletion E)) (c : ℂ) (h : ∀ᶠ i : ℕ in atTop,
      eLpNorm (fun ω => ∑ j ∈ s, φ i (G.place v (γ j)⁻¹ • ω) - c * φ i ω) 2 (G.measure E) ≤ (i : ENNReal)⁻¹) : ∑ j ∈ s, ultra (forms G v) (γ j) (.mk x) = c • .mk x := by
    refine Eq.trans (by simp) (norm_sub_eq_zero_iff.1 (tendsto_nhds_unique (sum_ultra (forms G v) s 1 γ c x)
      ((tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_zero_iff_enorm_tendsto_zero.2 ?_)).mono_left Nat.hyperfilter_le_atTop)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero (by simp)
      (h.mono fun i h => (Spectrum.enorm_sum (mem i).coeFn_toLp s 1 (G.place v <| γ ·) c).trans_le (by simpa using h))
  refine ⟨.mk x, tendsto_nhds_unique (Ultra.tendsto_norm x) (by simp [x, one]), by simp, fun k hk => ?_, ⟨f, wave, fun y => ?_⟩, weak_ultra G v⟩
  · simpa using small {k} id 1 (.of_forall fun i => by simp [-map_inv, fixed i _ (inv_mem hk)])
  obtain ⟨j, e⟩ := all y
  rw [finsum_mem_eq_finite_toFinset_sum _ (G.finite_doubleCoset v _)]
  refine small _ _ _ ((eventually_gt_atTop j).mono fun i h => ?_)
  simpa only [Chevalley.hecke, finsum_mem_eq_finite_toFinset_sum _ (G.finite_doubleCoset v _), QuotientGroup.out_eq', e] using
    (near i _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 h))).le

theorem inner_kl [NormedAddCommGroup V] [InnerProductSpace ℂ V] {B : _ → Module.End ℂ V} {f : _ →+* ℂ} {Φ} (h : IsHecke f B Φ) (symm : ∀ s x y, ⟪x, B s y⟫_ℂ = ⟪B s x, y⟫_ℂ)
    (w : C.AffWeyl) (x y) : ⟪x, kl B w y⟫_ℂ = ⟪kl B w⁻¹ x, y⟫_ℂ := by
  have (u : List C.Node) : ⟪x, (u.map B).prod y⟫_ℂ = ⟪(u.reverse.map B).prod x, y⟫_ℂ := by induction u generalizing x <;> simp [*]
  rw [h.kl_eq (isKazhdanLusztigElement_rev (exists_isKazhdanLusztigElement w).choose_spec), kl]
  induction (exists_isKazhdanLusztigElement w).choose using Finsupp.induction_linear <;> simp [← Int.cast_smul_eq_zsmul ℂ, inner_smul_left, mul_comm, *]

def rays (q : ℂ) (s : C.Node) : Module.End ℂ (C.AffWeyl → ℂ) := .pi fun y => if (y • s.aff).root.Pos then .proj y + q • .proj (y * s.refl) else q • .proj y + .proj (y * s.refl)

def symbol (X : FreeAlgebra ℂ (Option C.Node)) (v : ℂ) (θ : ι → ℝ) : ℂ :=
  around (rays (C := C) (v⁻¹ ^ 2)) (subst v (v • rays (v⁻¹ ^ 2)) X fun y => ∏ i, (.exp (θ i * .I) * v ^ 2) ^ y.shift i) 1

theorem around_subst [AddCommGroup V] [Module ℂ V] {q : ℕ} {θ : ι → ℝ} {B f v} (h : Satake.IsForm (C := C) (F := V) q (fun i => .mk0 _ (Complex.exp_ne_zero (θ i * .I))) B f)
    (e : v⁻¹ ^ 2 = (q : ℂ)) (X) : around B (subst v (v • B) X f) = symbol X v θ • f := by
  let S : Submodule ℂ (V × (C.AffWeyl → ℂ)) := ⨅ u : List C.Node,
    (around B ∘ₗ (u.map B).prod ∘ₗ .fst ..).eqLocus (.toSpanSingleton ℂ V f ∘ₗ .proj 1 ∘ₗ around (periodic q) ∘ₗ (u.map (periodic q)).prod ∘ₗ .snd ..)
  have (x) (m : x ∈ S) : (subst v (v • B) X x.1, subst v (v • periodic q) X x.2) ∈ S := by
    induction X generalizing x with
    | grade0 c => simpa using! S.smul_mem c m
    | grade1 s =>
      obtain _ | s := s
      · simpa using! S.smul_mem (v + v⁻¹) m
      simpa using S.smul_mem v (x := (B s x.1, periodic q s x.2)) ((Submodule.mem_iInf _).2 fun u => by simpa using (Submodule.mem_iInf _).1 m (u ++ [s]))
    | mul _ _ p q => simpa using p _ (q x m)
    | add _ _ p q => simpa using S.add_mem (p x m) (q x m)
  refine ((Submodule.mem_iInf _).1 (this (f, Satake.shiftCharacter q _) ((Submodule.mem_iInf _).2 h.eigen)) []).trans ?_
  simp only [symbol, e]; simp only [show v ^ 2 = (q : ℂ)⁻¹ by simp [← e]]; rfl

theorem symbol_mem (S : Subalgebra ℂ (Z → ℂ)) {v : Z → ℂ} {θ : Z → ι → ℝ} (p : v ∈ S) (q : v⁻¹ ∈ S) (r : ∀ i (k : ℤ), (fun z => .exp (θ z i * .I) ^ k) ∈ S) (X) :
    (fun z => symbol (C := C) X (v z) (θ z)) ∈ S := by
  let T : Subalgebra ℂ (Z → Module.End ℂ (C.AffWeyl → ℂ)) :=
    { carrier := {A | ∀ φ : Z → C.AffWeyl → ℂ, (∀ y, (φ · y) ∈ S) → ∀ y, (fun z => A z (φ z) y) ∈ S}
      mul_mem' a b φ h := a _ (b φ h), add_mem' a b φ h y := S.add_mem (a φ h y) (b φ h y), algebraMap_mem' c φ h y := S.smul_mem (h y) c }
  have scalar {v : Z → ℂ} {A} (m : v ∈ S) (a : A ∈ T) : (fun z => v z • A z) ∈ T := fun φ h y => S.mul_mem m (a φ h y)
  suffices ∀ B : Z → C.Node → _, (∀ s, (B · s) ∈ T) → (fun z => around (B z) * subst (v z) (v z • B z) X) ∈ T by
    refine this (fun z => rays ((v z)⁻¹ ^ 2)) (fun s φ h y => ?_) (fun z y => ∏ i, (.exp (θ z i * .I) * v z ^ 2) ^ y.shift i) (fun y => ?_) 1
    · simp only [rays, LinearMap.pi_apply]; split_ifs
      exacts [S.add_mem (h _) (S.mul_mem (S.pow_mem q 2) (h _)), S.add_mem (S.mul_mem (S.pow_mem q 2) (h _)) (h _)]
    simp only [mul_zpow, ← Finset.prod_fn]
    refine S.prod_mem fun i _ => S.mul_mem (r i _) ?_
    obtain ⟨k, e | e⟩ := (y.shift i).eq_nat_or_neg
    exacts [by simpa [e] using! S.pow_mem (S.pow_mem p 2) k, by simpa [e] using! S.pow_mem (S.pow_mem q 2) k]
  refine fun B h => T.mul_mem ?_ ?_
  · simp only [around, ← Finset.sum_fn]
    exact T.sum_mem fun w _ => (reduced w).rec T.one_mem fun _ _ k => T.mul_mem (T.sub_mem (h _) T.one_mem) k
  induction X with
  | grade0 c => simp only [AlgHom.commutes]; exact T.algebraMap_mem c
  | grade1 s => obtain _ | s := s; exacts [by simpa using scalar (S.add_mem p q) T.one_mem, by simpa using scalar p (h s)]
  | mul _ _ p q => simpa using! T.mul_mem p q
  | add _ _ p q => simpa using! T.add_mem p q

def laurent : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | ∃ (k : ℕ) (P : Polynomial ℂ), ∀ v ≠ 0, P.eval v = f v * v ^ k}
  mul_mem' := fun ⟨j, P, p⟩ ⟨k, Q, q⟩ => ⟨j + k, P * Q, fun v ne => by simp [p v ne, q v ne]; ring⟩
  add_mem' := fun ⟨j, P, p⟩ ⟨k, Q, q⟩ => ⟨j + k, P * .X ^ k + Q * .X ^ j, fun v ne => by simp [p v ne, q v ne]; ring⟩
  algebraMap_mem' c := ⟨0, .C c, by simp⟩

theorem exists_power {f} (m : f ∈ laurent) (ne : f 1 ≠ 0) : ∃ k : ℕ, ∀ᶠ q : ℕ in atTop, 1 ≤ q ^ k * ‖f (√q : ℂ)⁻¹‖ := by
  obtain ⟨j, P, e⟩ := m
  obtain ⟨Q, h, no⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (fun z => ne (by simpa [z] using (e 1 one_ne_zero).symm)) 0
  generalize P.rootMultiplicity 0 = k at h
  have t := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.ofReal
  use k + 1
  replace no : Q.eval 0 ≠ 0 := fun e => no (Polynomial.dvd_iff_isRoot.2 e)
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_pos (norm_pos_iff.2 no) ((Q.continuous.tendsto _).comp t).norm).eventually_ge_atTop 1,
    eventually_ge_atTop 1] with q l one
  replace e := congrArg norm (e (√q : ℂ)⁻¹ (by simp; omega))
  have a : 1 ≤ √q := by simpa
  simp [h, abs_of_nonneg, field] at e l
  calc _ ≤ q * (‖Q.eval (√q : ℂ)⁻¹‖ * √q ^ j) := by grw [← one_le_pow₀ a]; simpa using l
    _ = q * (√q ^ k * ‖f (√q : ℂ)⁻¹‖) := by rw [e]
    _ ≤ _ := by rw [pow_succ', mul_assoc]; gcongr; exact Real.sqrt_le_self_iff.2 (.inr (mod_cast one))

theorem symbol_one (X) (θ : ι → ℝ) : symbol X 1 θ = ∑ u : C.Weyl, subst 1 flat X (fun y : C.AffWeyl => ∏ i, Complex.exp (θ i * .I) ^ y.shift i) (fin u) := by
  have e : periodic (C := C) 1 = flat := funext fun s => LinearMap.ext fun φ => by ext; simp [Satake.periodic_apply]
  have := Satake.around_periodic (C := C) (q := 1) (by simp)
  simp only [Nat.cast_one, _root_.one_zpow, one_mul] at this
  rw [← this, ← e, show periodic (C := C) 1 = rays (1 : ℕ) from rfl]; simp [symbol]

theorem exists_fourier (μ : ι → ℤ) : ∃ L : ((ι → ℝ) → ℂ) →ₗ[ℂ] ℂ, ∀ ν : ι → ℤ, L (fun θ => ∏ i, .exp (θ i * .I) ^ ν i) = if ν = μ then 1 else 0 := by
  let χ (ν : ι → ℤ) : Multiplicative (ι → ℝ) →* ℂ := ⟨⟨fun θ => ∏ i, .exp (θ.toAdd i * .I) ^ ν i, by simp⟩, by simp [add_mul, Complex.exp_add, mul_zpow, Finset.prod_mul_distrib]⟩
  have := (linearIndependent_monoidHom _ ℂ).comp χ fun a b e => funext fun i => by_contra fun ne => by
    have := congr($e (.ofAdd (Pi.single i (.pi / (a i - b i)))))
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk] at this
    rw [Fintype.prod_eq_single i (by simp +contextual), Fintype.prod_eq_single i (by simp +contextual), ← Complex.exp_int_mul, ← Complex.exp_int_mul,
      Complex.exp_eq_exp_iff_exp_sub_eq_one, ← sub_mul, ← mul_assoc] at this
    norm_num [mul_div_cancel₀ _ (sub_ne_zero.2 (mod_cast ne : (a i : ℂ) ≠ b i))] at this
  obtain ⟨g, e⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 this)
  exact ⟨Finsupp.lapply μ ∘ₗ g, fun ν => by simpa [Finsupp.single_apply] using! congr($e (.single ν 1) μ)⟩

theorem exists_ne (ne : w.shift ≠ 0) (c) : ∃ θ, symbol (kl (FreeAlgebra.ι ℂ ∘ some) w * kl (FreeAlgebra.ι ℂ ∘ some) w⁻¹) 1 θ ≠ c := by
  by_contra! all
  obtain ⟨L, e⟩ := exists_fourier w.shift
  have : L (∑ u : C.Weyl, ∑ y ∈ (mass w).support, mass w y • ∑ z ∈ (mass w⁻¹).support, mass w⁻¹ z • fun θ => ∏ i, .exp (θ i * .I) ^ (fin u * y * z).shift i) =
      L (c • fun θ => ∏ i, .exp (θ i * .I) ^ (0 : ι → ℤ) i) := congrArg L <| funext fun θ => by
    simpa [symbol_one, map_kl, Function.comp_def, kl_flat, Finsupp.sum] using all θ
  simp only [map_sum, map_zsmul, map_smul, e, ne.symm, ite_false, smul_zero, zsmul_eq_mul (α := ℂ)] at this
  replace this := congrArg Complex.re this
  have p (w y : C.AffWeyl) : (0 : ℝ) ≤ mass w y := mod_cast (mass_pos w y).1
  simp only [Finset.mul_sum, ← Finset.sum_product', Complex.re_sum, Complex.zero_re] at this
  rw [Finset.sum_eq_zero_iff_of_nonneg] at this
  · simpa [(mass_ends w).2.ne', (mass_ends w⁻¹).1.ne'] using this (1, w, 1)
  · intros; split_ifs <;> simp [mul_nonneg, p]

theorem exists_generic (w : C.AffWeyl) : ∃ X Y θ, symbol (X * kl (fun s => FreeAlgebra.ι ℂ none - .ι ℂ (some s)) w * Y) 1 θ ≠ 0 := by
  have move (y : C.AffWeyl) : ∃ X, ∀ (φ : _ → ℂ) z, subst 1 flat X φ z = φ (z * y) :=
    AffWeyl.induction ⟨1, by simp⟩ (fun _ s _ ⟨X, h⟩ => ⟨X * (.ι ℂ (some s) - 1), by simp [h, mul_assoc]⟩) y
  obtain ⟨M, far⟩ : ∃ M : ℤ, ∀ z ∈ (mass w).support, -(M • C.reg) + z.shift + z.lin.co (M • C.reg) = 0 → z = 1 := by
    obtain ⟨M, le⟩ := Finite.exists_le fun x : (mass w).support × ι => |C.A x.2 ⬝ᵥ x.1.1.shift| + 1
    refine ⟨M, fun z m e => ?_⟩
    have h (i) : |C.A i ⬝ᵥ z.shift| < M := le (⟨z, m⟩, i)
    suffices k : z.lin = 1 from AffWeyl.ext (by simpa [k] using e) k
    refine inv_eq_one.1 (Weyl.eq_one_of_pos _ fun i => ?_)
    have := congr(C.A i ⬝ᵥ $e)
    simp [-zsmul_eq_mul, Root.Pos, Weyl.dot_co] at this ⊢
    have := abs_lt.1 (h i); have := C.A_reg_pos i
    exact pos_of_mul_pos_right (a := M) (by nlinarith) (by omega)
  obtain ⟨⟨X, p⟩, ⟨Y, q⟩, L, e⟩ := And.intro (move ⟨-(M • C.reg), 1⟩) (And.intro (move ⟨M • C.reg, 1⟩) (exists_fourier (ι := ι) 0))
  have sign (φ : _ → ℂ) (y : C.AffWeyl) : kl (fun s => (1 + 1 : ℂ) • 1 - flat (R := ℂ) s) w φ y = (mass w).sum fun z m => m * Satake.sgn z.lin * φ (y * z) := by
    have := congr((Satake.sgn y.lin : ℂ) * $(map_comb (B := fun s => (1 + 1 : ℂ) • 1 - flat (R := ℂ) s) (B' := flat) (.mulLeft ℂ fun y : C.AffWeyl => (Satake.sgn y.lin : ℂ))
      (fun s φ => by ext; simp [Satake.sgn_mul]; ring) (exists_isKazhdanLusztigElement w).choose φ) y)
    have sq : (Satake.sgn y.lin * Satake.sgn y.lin : ℂ) = 1 := mod_cast (Satake.prod_smul _).1
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, ← mul_assoc, sq, one_mul] at this
    rw [kl, this, ← kl, kl_flat, Finsupp.mul_sum]
    exact Finsupp.sum_congr fun z _ => by simp [Satake.sgn_mul]; linear_combination mass w z * Satake.sgn z.lin * φ (y * z) * sq
  refine ⟨X, Y, not_forall.1 fun all => ?_⟩
  have : L (∑ u : C.Weyl, ∑ z ∈ (mass w).support, (mass w z * Satake.sgn z.lin) • fun θ => ∏ i, .exp (θ i * .I) ^ (fin u * ⟨-(M • C.reg), 1⟩ * z * ⟨M • C.reg, 1⟩).shift i) =
      L 0 := congrArg L <| funext fun θ => by simpa [symbol_one, map_kl, Function.comp_def, p, q, sign, Finsupp.sum] using all θ
  simp only [map_sum, map_zsmul, e] at this
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 1 (by simp [(mass_ends w).1.ne']) fun z m ne => Finset.sum_eq_zero fun u _ => smul_eq_zero_of_right _
    (ite_eq_right fun e => ne (far z m (u.co.injective (by simpa using e))))] at this
  simp [(mass_ends w).1.ne'] at this

theorem exists_maximal [Nonempty ι] (h : Connected C) : ∃ w : C.AffWeyl, Full w ∧ w.shift ≠ 0 ∧ ∀ i, ¬(w⁻¹ • Node.aff (.inl i : C.Node)).Pos := by
  have : Infinite C.AffWeyl := .of_injective (⟨·, 1⟩) fun _ _ e => congr(($e).shift)
  obtain ⟨y, (long : ¬y.length ≤ Nat.card C.Root + longest C)⟩ := (AffWeyl.finite_length_le (C := C) (Nat.card C.Root + longest C)).exists_notMem
  obtain ⟨u, max⟩ := Finite.exists_max fun u => (fin u * y).length
  have : y.length ≤ (fin u * y).length := by simpa using max 1
  refine ⟨fin u * y, fun l e s => by_contra fun no => by have := e ▸ h.length_le no; omega, fun e => ?_, fun i p => ?_⟩
  · have : _ ≤ longest C := Finset.le_sup (f := fun w : C.Weyl => (fin w).length) (Finset.mem_univ (fin u * y).lin)
    rw [show fin (fin u * y).lin = fin u * y from AffWeyl.ext e.symm rfl] at this; omega
  have := ((left_cases (.inl i) _).resolve_right (·.1 p)).2.2
  have := max (C.s i * u)
  rw [map_mul, mul_assoc, show fin (C.s i) = Node.refl (.inl i) by simpa using (Satake.fin_step (C := C) 1 i).1] at this; omega

theorem IsHecke.descent [AddCommGroup V] [Module ℂ V] {B : _ → Module.End ℂ V} {v Φ} (h : IsHecke (atV v) B Φ) {s : C.Node} (p : ¬(w⁻¹ • s.aff).Pos) (x) :
    B s (kl B w x) = (v + v.1⁻¹) • kl B w x := by
  rw [← Module.End.mul_apply, kl, h.comb_eq, ← h.expand_mulC, (exists_isKazhdanLusztigElement w).choose_spec.descent p, map_smulₛₗ]; simp

variable (G) in
@[reducible] def Host.self : Host G := ⟨G, fun _ _ => le_rfl⟩

theorem exists_interval {z : ℝ → ℝ} {N : ℝ → ℂ} (c : Continuous z) (a : AnalyticOnNhd ℝ N .univ) (ne : N 0 ≠ 0) (pos : ∀ t, 0 ≤ z t) (moves : z 1 ≠ z 0) :
    ∃ a b, |z 1 - z 0| / 2 ≤ a ∧ a < b ∧ Set.Ioo a b ⊆ z '' {t | N t ≠ 0} := by
  have fin : {t ∈ Set.uIcc 0 1 | N t = 0}.Finite := by_contra fun inf =>
    have ⟨x, _, h⟩ := Set.Infinite.exists_accPt_of_subset_isCompact inf isCompact_uIcc fun _ m => m.1
    ne (a.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ x) ((accPt_iff_frequently_nhdsNE.1 h).mono fun _ m => m.2) trivial)
  obtain ⟨a, b, lt, h⟩ := (isOpen_Ioo.sdiff (fin.image z).isClosed).exists_Ioo_subset
    ((Set.Ioo_infinite (a := (z 0 + z 1) / 2) (b := max (z 0) (z 1)) (by grind)).sdiff (fin.image z)).nonempty
  refine ⟨a, b, .trans (by have := pos 0; have := pos 1; grind) ((Set.Ioo_subset_Ioo_iff lt).1 (h.trans Set.sdiff_subset)).1, lt, fun x m => ?_⟩
  obtain ⟨t, k, rfl⟩ := intermediate_value_uIcc (a := 0) (b := 1) c.continuousOn (show x ∈ _ from ⟨by have := (h m).1.1; grind, (h m).1.2.le⟩)
  exact ⟨t, fun e => (h m).2 ⟨t, ⟨k, e⟩, rfl⟩, rfl⟩

variable (G) in
theorem exists_spherical (v : Place E) (θ : ι → ℝ) : ∃ f ≠ 0, Satake.IsForm (Satake.residues (Change.disc v)) (fun i => .mk0 _ (Complex.exp_ne_zero (θ i * .I)))
    ((√(Satake.residues (Change.disc v)) : ℂ) • cop (Change.disc v) ((Host.self G).rep v)) f := by
  obtain ⟨ξ, h⟩ := exists_form (G.inSpectrum_of_tempered v (g := fun i => .mk0 _ (Complex.exp_ne_zero (θ i * .I))) (by simp))
  suffices ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {π g} {ξ : V}, G.IsForm v g (Change.KatoIdentity.rep π) ξ →
    ∃ f ≠ 0, Satake.IsForm (Satake.residues (Change.disc v)) g ((√(Satake.residues (Change.disc v)) : ℂ) • cop (Change.disc v) π) f from this h
  intro V _ _ π g ξ h
  let f : Fix (Change.disc v) π := ⟨ξ, fun k m => have ⟨_, m, e⟩ := Spectrum.exists_integral G v (G.I_le_hyper _ m); Subtype.ext e ▸ h.fixed _ m⟩
  have form := Satake.isForm h (Change.disc v) (spread_mk _ π f)
  have inj : Function.Injective (spread (Change.disc v) π) := fun a b e => by simpa using congrFun e (QuotientGroup.mk 1)
  have e (s x) : spread _ π (((√(Satake.residues (Change.disc v)) : ℂ) • cop (Change.disc v) π) s x) = Bound.hop s (spread _ π x) := by
    simp only [Pi.smul_apply, LinearMap.smul_apply, map_smul, spread_cop, smul_inv_smul₀ (root_residues _).1]
  rw [← residues_disc] at form
  exact ⟨f, fun e => by simpa [show ξ = 0 from congr($e.1)] using h.norm, fun i => inj (by rw [e, form.fixed, map_smul]), fun u => inj <|
    (Satake.keeps_around (spread _ π · = ·) (by simp +contextual) (fun s a _ k => k ▸ e s a) rfl u).trans (by rw [form.eigen, map_smul])⟩

theorem couples_of_form [NormedAddCommGroup V] [InnerProductSpace ℂ V] {B : _ → Module.End ℂ V} {q : ℕ} {nz Φ f X Y d} {θ : ι → ℝ} (h : IsHecke (atV (.mk0 (√q : ℂ) nz)⁻¹) B Φ)
    (symm : ∀ s x y, ⟪x, B s y⟫_ℂ = ⟪B s x, y⟫_ℂ) (sq : (q : ℂ) = √q ^ 2) (max : ∀ i, ¬(w⁻¹ • Node.aff (.inl i : C.Node)).Pos)
    (form : Satake.IsForm q (fun i => .mk0 _ (Complex.exp_ne_zero (θ i * .I))) ((√q : ℂ) • B) f) (ne : f ≠ 0)
    (steps : ∀ x ∈ short B 0, subst (√q : ℂ)⁻¹ B ((∑ u : C.Weyl, ((reduced u).map fun i => (√q : ℂ) • FreeAlgebra.ι ℂ (some (.inl i)) - 1).prod) * X) x ∈ short B d) :
    ∃ b ≥ (0 : ℝ), symbol (kl (FreeAlgebra.ι ℂ ∘ some) w * kl (FreeAlgebra.ι ℂ ∘ some) w⁻¹) (√q : ℂ)⁻¹ θ = (b * ∑ u : C.Weyl, (q : ℝ) ^ (reduced u).length : ℝ) ∧
      (symbol (X * kl (fun s => FreeAlgebra.ι ℂ none - .ι ℂ (some s)) w * Y) (√q : ℂ)⁻¹ θ ≠ 0 → Couples B w d b) := by
  have val := around_subst (v := (√q : ℂ)⁻¹) form (by rw [inv_inv, sq])
  rw [inv_smul_smul₀ nz] at val
  have fix (x) : around ((√q : ℂ) • B) (kl B w x) = ((∑ u : C.Weyl, q ^ (reduced u).length : ℝ) : ℂ) • kl B w x := by
    push_cast; rw [around, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun u _ => (reduced u).rec (by simp) fun i l ih => ?_
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, map_smul, List.length_cons, pow_succ, mul_smul]; congr 1
    simp [h.descent (max i), -Complex.coe_smul]; rw [sq]; match_scalars; field
  have a := val (kl (FreeAlgebra.ι ℂ ∘ some) w * kl (FreeAlgebra.ι ℂ ∘ some) w⁻¹)
  simp only [map_mul, map_kl, Function.comp_def, FreeAlgebra.lift_ι_apply, Option.elim, Module.End.mul_apply, fix] at a
  have pos : ((∑ u : C.Weyl, q ^ (reduced u).length : ℝ) : ℂ) ≠ 0 := by have : q ≠ 0 := (by simpa using nz); exact Complex.ofReal_ne_zero.2 (by positivity)
  rw [← eq_inv_smul_iff₀ pos, smul_smul] at a
  have k := inner_kl h symm w f (kl B w⁻¹ f)
  rw [a, inner_smul_right, ← eq_div_iff (by simpa), inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at k
  refine ⟨‖kl B w⁻¹ f‖ ^ 2 / ‖f‖ ^ 2, by positivity, ((inv_mul_eq_iff_eq_mul₀ pos).1 k).trans (by simp [mul_comm]), fun n =>
    ⟨f, (Submodule.smul_mem_iff _ n).1 ?_, ne, by rw [a, k]; simp⟩⟩
  rw [← val]
  convert steps _ (mem_short fun i => by simpa using h.sign.choose_spec.descent (max i) (subst (√q : ℂ)⁻¹ B Y f)) using 1
  simp [around, map_list_prod, map_kl, Function.comp_def, -Complex.coe_smul]

set_option maxHeartbeats 1600000 in
variable (G) in
theorem exists_tuning [Nonempty ι] (h : Connected C) : ∃ (w : C.AffWeyl) (k : ℕ), Full w ∧ ∀ᶠ q : ℕ in atTop, ∃ d, ∀ (E : Type) [Field E] [NumberField E] (v : Place E),
    v.asIdeal.absNorm = q → ∃ a b : ℝ, 1 ≤ q ^ k * a ∧ a < b ∧ ∀ t ∈ Set.Ioo a b, Couples (cop (Change.disc v) ((Host.self G).rep v)) w d t := by
  obtain ⟨w, full, ne, max⟩ := exists_maximal h
  obtain ⟨X, Y, θ, generic⟩ := exists_generic w
  set A := kl (FreeAlgebra.ι ℂ ∘ some) w * kl (FreeAlgebra.ι ℂ ∘ some) w⁻¹
  set N := X * kl (fun s => FreeAlgebra.ι ℂ none - .ι ℂ (some s)) w * Y
  obtain ⟨θ', moves⟩ := exists_ne ne (symbol A 1 θ)
  have poly (X θ) := symbol_mem (C := C) laurent (v := id) (θ := fun _ => θ) ⟨0, .X, by simp⟩ ⟨1, 1, by simp +contextual⟩ (fun _ _ => laurent.algebraMap_mem _) X
  have smooth (X v) : AnalyticOnNhd ℝ (fun t : ℝ => symbol (C := C) X v (θ + t • (θ' - θ))) .univ :=
    symbol_mem { carrier := {f | AnalyticOnNhd ℝ f .univ}, mul_mem' := AnalyticOnNhd.mul, add_mem' := AnalyticOnNhd.add, algebraMap_mem' _ := analyticOnNhd_const } (v := fun _ => v)
      analyticOnNhd_const analyticOnNhd_const (fun i k t _ => by
        simp only [← Complex.exp_int_mul, Pi.add_apply, Pi.smul_apply]
        exact analyticAt_cexp.restrictScalars.comp (analyticAt_const.mul (((Complex.ofRealCLM.analyticAt _).comp (f := fun t : ℝ => θ i + t * (θ' - θ) i) (by fun_prop)).mul analyticAt_const))) X
  obtain ⟨⟨k, large⟩, _, nonzero⟩ := And.intro (exists_power (sub_mem (poly A θ') (poly A θ)) (sub_ne_zero.2 moves)) (exists_power (poly N θ) generic)
  obtain ⟨L, le⟩ := Finite.exists_le fun u : C.Weyl => (reduced u).length
  refine ⟨w, k + (L + 1), full, ?_⟩
  filter_upwards [large, nonzero, eventually_ge_atTop (2 * Fintype.card C.Weyl), eventually_ge_atTop 1] with q large nonzero big one
  obtain ⟨d, steps⟩ := exists_steps ((∑ u : C.Weyl, ((reduced u).map fun i => (√q : ℂ) • FreeAlgebra.ι ℂ (some (.inl i)) - 1).prod) * X)
  refine ⟨0 + d, fun E _ _ v e => ?_⟩
  obtain rfl := (residues_disc v).trans e
  set q := Satake.residues (Change.disc v)
  set P : ℝ := ∑ u : C.Weyl, q ^ (reduced u).length
  have posP : 0 < P := by positivity
  choose f ne form using exists_spherical G v
  choose z pos val couples using fun θ => couples_of_form (Y := Y) (exists_hecke (Change.disc v) ((Host.self G).rep v)).choose_spec.1 (inner_cop _ _) (root_residues _).2 max (form θ) (ne θ)
    fun _ m => steps _ m
  replace large : 1 ≤ q ^ k * (|z θ' - z θ| * P) := large.trans_eq <| congrArg _ <| (congrArg norm (congrArg₂ (· - ·) (val θ') (val θ))).trans (by
    rw [← Complex.ofReal_sub, Complex.norm_real, ← sub_mul, norm_mul]; exact congrArg _ (abs_of_pos posP))
  obtain ⟨a, b, l, lt, sub⟩ := exists_interval (z := fun t : ℝ => z (θ + t • (θ' - θ)))
    (((Complex.continuous_re.comp (smooth A (√q : ℂ)⁻¹).continuous).div_const P).congr fun _ => (div_eq_iff posP.ne').2 congr(($(val _)).re)) (smooth N (√q : ℂ)⁻¹)
    (by simpa using right_ne_zero_of_mul (one_pos.trans_le nonzero).ne') (fun _ => pos _) fun e => by norm_num [show z θ' = z θ by simpa using e] at large
  refine ⟨a, b, large.trans ?_, lt, fun t m => have ⟨_, n, e⟩ := sub m; e ▸ couples _ n⟩
  have : P ≤ Fintype.card C.Weyl * q ^ L := (Finset.sum_le_card_nsmul _ _ _ fun u _ => pow_le_pow_right₀ (mod_cast one) (le u)).trans_eq (nsmul_eq_mul ..)
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at l
  grw [← l, this, show (Fintype.card C.Weyl : ℝ) ≤ q / 2 from (le_div_iff₀' two_pos).2 (mod_cast big)]
  exact le_of_eq (by ring)

end ArthurParameters.Ramified
