import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.NeatLevels
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FullPrincipalSeries
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EulerProduct.LocalHeckeOperators
noncomputable section
namespace ArtinSoluble.L.Op.Tor
open Filter Topology Classical Cl
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ cpt finitePlaceInclusion₂)
variable {N e : ℕ}

theorem exists_series {F : Type} [NormedField F] (χ : Fin N → Fˣ →* ℂˣ) (J : Subgroup (GL (Fin N) F)) (o : IsOpen J.carrier)
    (h : ∀ g ∈ J, ∀ k (d : Fˣ), g.1 k k = d → ‖d.1‖ = 1 ∧ χ k d = 1) : ∃ f ≠ 0, Z.Form.InSeries χ f ∧ ∀ j ∈ J, ∀ g, f (g * j) = f g := by
  have dg {a b : Matrix (Fin N) (Fin N) F} (s : a.BlockTriangular id) (t : b.BlockTriangular id) (k) : (a * b) k k = a k k * b k k :=
    Fintype.sum_eq_single k fun j n => n.lt_or_gt.elim (fun l => mul_eq_zero_of_left (s l) _) fun l => mul_eq_zero_of_right _ (t l)
  let B : Subgroup (GL (Fin N) F × (Fin N → Fˣ)) :=
    { carrier := {b | b.1.1.BlockTriangular id ∧ ∀ k, b.1.1 k k = b.2 k}
      one_mem' := ⟨Matrix.blockTriangular_one, by simp⟩
      mul_mem' := fun s t => ⟨s.1.mul t.1, by simp [dg s.1 t.1, s.2, t.2]⟩
      inv_mem' := fun {b} s => by
        have := b.1.invertible
        have t : b.1⁻¹.1.BlockTriangular id := by simpa using Matrix.blockTriangular_inv_of_blockTriangular s.1
        exact ⟨t, fun k => (b.2 k).eq_inv_of_mul_eq_one_left (by simpa [s.2] using (dg s.1 t k).symm)⟩ }
  let ψ (b : B) : ℂ := ∏ k, (‖(b.1.2 k : F)‖ : ℂ) ^ ((N - 1) / 2 - k : ℂ) * χ k (b.1.2 k)
  have mul (a b) : ψ (a * b) = ψ a * ψ b := by simp [ψ, Complex.mul_cpow_ofReal_nonneg, Finset.prod_mul_distrib]; ring
  let m (x : B × J) := x.1.1.1 * x.2.1
  let f := m.extend (ψ ·.1) 0
  have val : ∀ x, f (m x) = ψ x.1 := Function.FactorsThrough.extend_apply (fun ⟨a, i⟩ ⟨b, j⟩ q => by
    obtain ⟨a, rfl⟩ := mul_left_surjective b a
    have : a.1.1 ∈ J := (J.mul_mem_cancel_right i.2).1 ((by simpa [m, mul_assoc] using q : a.1.1 * i = j) ▸ j.2)
    simp only [mul, show ψ a = 1 from Finset.prod_eq_one fun k _ => by simp [h _ this k _ (a.2.2 k)], mul_one]) _
  have eqv (b : B) (j : J) (g) : f (b.1.1 * g * j) = ψ b * f g := by
    by_cases k : ∃ x, m x = g
    · obtain ⟨x, rfl⟩ := k
      rw [val, ← mul, ← val (b * x.1, x.2 * j)]; simp [m, mul_assoc]
    · simp only [f]
      rw [Function.extend_apply' _ _ _ k, Function.extend_apply']; simp
      exact fun ⟨x, q⟩ => k ⟨(b⁻¹ * x.1, x.2 * j⁻¹), by simpa [m, mul_assoc] using congrArg (b.1.1⁻¹ * · * j.1⁻¹) q⟩
  have fix (j) (k : j ∈ J) (g) : f (g * j) = f g := by simpa [ψ] using eqv 1 ⟨j, k⟩ g
  refine ⟨f, fun z => by simpa [z, ψ] using val 1, ⟨isOpen_iff_mem_nhds.2 fun y k => ?_, fun b d s t g => ?_⟩, fix⟩
  · rw [← map_mul_left_nhds_one, mem_map]
    exact mem_of_superset (o.mem_nhds J.one_mem) fun j m g => by rw [← k g, ← fix j m (g * y), mul_assoc]
  · exact (congrArg f (mul_one _).symm).trans (eqv ⟨(b, d), s, t⟩ 1 g)

theorem deg_zero {x : LocalCorrespondence.LF} {n : ℤ} : (x.q : ℝ) ^ n = 1 ↔ n = 0 :=
  zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (by exact_mod_cast (Z.Form.FC.one_lt_q x).ne')

theorem exists_vector {f : Z.Form} {δ : Type} [Fintype δ] [DecidableEq δ] {V : _ →* Matrix δ δ ℂ} (C : Cusp f V) {v} (t : Fam.ToralAt f v e)
    {w} (hw : f.pl v = w) (J : Subgroup (GL (Fin f.f.n) (w.adicCompletion f.K))) (le : J ≤ RamanujanSelberg.KO w _) (o : IsOpen J.carrier)
    (h : ∀ g ∈ J, ∀ k, ∃ y, ‖y‖ = 1 ∧ g.1 k k = y ^ e) : ∃ y ≠ 0, ∀ g ∈ J, C.ρ (finitePlaceInclusion₂ w g) y = y := by
  subst hw
  rw [Fam.ToralAt] at t
  obtain ⟨W, par, N, d, pow⟩ := t
  obtain ⟨a, -, -, ha, -⟩ := Z.Form.FC.llc.2.2.1
  obtain ⟨χ, c, q⟩ := Z.Form.exists_chars ha d
  obtain ⟨σ, l⟩ := f.exists_locOf (f.pl v)
  obtain ⟨T, inj, act, im⟩ := par.full N ha c (fun u => (congrArg Matrix.trace (q u)).trans (Matrix.trace_diagonal _)) l
  obtain ⟨φ, ne, m, fix⟩ := exists_series χ J o fun g m k d r => by
    obtain ⟨y, n, s⟩ := h g m k
    obtain ⟨y, rfl⟩ := (norm_ne_zero_iff.1 (n.trans_ne one_ne_zero)).isUnit
    obtain rfl : d = y ^ e := Units.ext (r.symm.trans s)
    obtain ⟨u, rfl⟩ := (ha (LocalCorrespondence.lf (f.pl v))).1 y
    refine ⟨(norm_pow _ _).trans ((congrArg (· ^ e) n).trans (one_pow _)), Units.ext ?_⟩
    simpa [q, Matrix.diagonal_pow] using congrFun₂ (pow u (deg_zero.1 (((ha _).2.1 u).symm.trans n))) k k
  obtain ⟨y, rfl⟩ := (im _).1 m
  obtain ⟨S, S0, hS⟩ := C.loc (f.pl v) σ l
  have ker := (σ.irr.eq_bot_or_eq_top ⟨LinearMap.ker S, fun g y (m : S y = 0) => (smul_eq_zero.1 ((hS g y).symm.trans (by rw [m, map_zero]))).resolve_left
    (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 g.det_ne_zero) _).ne')⟩).resolve_right fun e => S0 (LinearMap.ext fun _ => e.ge trivial)
  refine ⟨S y, fun z => ne (by rw [show y = 0 from ker.le z, map_zero]), fun g m => ?_⟩
  rw [hS, inj (funext fun z => (act g y z).trans (fix g m z)), ZetaEulerProduct.norm_det, (ZetaEulerProduct.mem_KO_iff_isIntegralLocalMatrix.1 (le m)).2]; simp

variable (N) in
theorem exists_small (F : Type) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F] [CharZero F] (he : 0 < e) :
    ∃ J : OpenSubgroup (GL (Fin N) F), ∀ g ∈ J, ((∀ a b, ‖g a b‖ ≤ 1) ∧ (IsOfFinOrder g → g = 1)) ∧ ∀ k, ∃ y, ‖y‖ = 1 ∧ y ^ e = g.1 k k := by
  have := image_mem_map (m := (· ^ e)) ((IsUltrametricDist.isOpen_sphere (0 : F) one_ne_zero).mem_nhds (x := 1) (by simp))
  rw [(hasStrictDerivAt_pow e (1 : F)).map_nhds_eq (by simp [he.ne']), one_pow] at this
  obtain ⟨r, pos, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 this
  have add {a b : F} {r} (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) := (IsUltrametricDist.norm_add_le_max a b).trans (max_le h k)
  let M : Submonoid (Matrix (Fin N) (Fin N) F) :=
    { carrier := {x | ∀ a b, ‖(x - 1) a b‖ ≤ min r 1}
      one_mem' := by simp [pos.le]
      mul_mem' := fun {x y} h k a b => by
        rw [show x * y - 1 = x - 1 + (y - 1) + (x - 1) * (y - 1) by noncomm_ring]
        exact add (add (h a b) (k a b)) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .univ) (by positivity) fun c _ =>
          (norm_mul_le_of_le (h a c) (le_min_iff.1 (k c b)).2).trans_eq (mul_one _)) }
  obtain ⟨I, o, free⟩ := exists_torsionFree F N
  refine ⟨⟨I ⊓ M.units, o.inter (M.isOpen_units ?_)⟩, fun g m => ⟨⟨fun a b => ?_, free g m.1⟩, fun k => ?_⟩⟩
  · show IsOpen M.carrier
    simp only [M, Set.setOf_forall, ← mem_closedBall_zero_iff]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      (IsUltrametricDist.isOpen_closedBall _ (by positivity)).preimage (by fun_prop)
  · simpa using add (r := 1) (b := (1 : Matrix (Fin N) (Fin N) F) a b) (le_min_iff.1 (m.2.1 a b)).2 (by rw [Matrix.one_apply]; split_ifs <;> simp)
  · simpa using @sub (g.1 k k) (by simpa [dist_eq_norm] using (le_min_iff.1 (m.2.1 k k)).1)

theorem norm_le {F E : Type} [NormedField F] [NormedField E] (f : F ≃+* E) (c : Continuous f) {x} (h : ‖f x‖ ≤ 1) : ‖x‖ ≤ 1 := by
  by_contra! l
  have := (c.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := x⁻¹) (by simpa using inv_lt_one_of_one_lt₀ l))
  simp only [Function.comp_def, map_pow, map_zero, tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at this
  simp [inv_lt_one_iff₀, h.not_gt, norm_pos_iff.1 (one_pos.trans l)] at this

variable {K : IntermediateField ℚ Qb} [NumberField K] {H : Type} [AddCommGroup H] [Module ℂ H] {ρ : Representation ℂ (FiniteAdelicGeneralLinear₂ K N) H}
  (irr : ρ.IsIrreducible) (sm : ∀ x, IsOpen (stab ρ x : Set (FiniteAdelicGeneralLinear₂ K N)))
include irr sm

theorem exists_fixed (J : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin N) (w.adicCompletion K))) (le : ∀ w, J w ≤ RamanujanSelberg.KO w N) (o : ∀ w, IsOpen (J w).carrier) :
    ∃ x ≠ 0, ∀ w, (∃ y ≠ 0, ∀ g ∈ J w, ρ (finitePlaceInclusion₂ w g) y = y) → ∀ g ∈ J w, ρ (finitePlaceInclusion₂ w g) x = x := by
  suffices ∀ T : Set (RamanujanSelberg.Pl K), T.Finite → ∀ x ≠ 0,
      (∀ w ∉ T, (∃ y ≠ 0, ∀ g ∈ J w, ρ (finitePlaceInclusion₂ w g) y = y) → ∀ g ∈ J w, ρ (finitePlaceInclusion₂ w g) x = x) → _ from (exists_ne irr).elim fun x x0 =>
    this _ (eventually_cofinite.1 (eventually_jF_mem ((sm x).mem_nhds (one_mem _)))) x x0 fun _ h _ g m => not_not.1 h g (le _ m)
  intro T fin
  induction T, fin using Set.Finite.induction_on with
  | empty => exact fun x x0 h => ⟨x, x0, fun w => h w id⟩
  | @insert w T _ _ ih =>
  intro x x0 h
  obtain n | ⟨y, y0, hy⟩ := em' (∃ y ≠ 0, ∀ g ∈ J w, ρ (finitePlaceInclusion₂ w g) y = y)
  · exact ih x x0 fun v a b => h v (by rintro (rfl | k); exacts [n b, a k]) b
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (mem_of_irr irr (.span ℂ (.range (ρ · x)))
    (fun a => (Submodule.span_le (p := .comap (ρ a) (.span ℂ (.range (ρ · x))))).2 (Set.range_subset_iff.2 fun b => Submodule.subset_span ⟨a * b, by simp⟩))
    (Submodule.subset_span ⟨1, by simp⟩) x0 y)
  obtain ⟨I, _, _, g, hg⟩ := exists_mean (V := (⨅ a : c.support, stab ρ (ρ (finitePlaceInclusion₂ w (cpt w a.1)) x)).comap (jH w)) 
    (isCompact_maximalCompact₁₂.of_isClosed_subset ((J w).isClosed_of_isOpen (o w)) (le w))
    (by rw [Subgroup.coe_comap, Subgroup.coe_iInf]; exact (isOpen_iInter_of_finite fun _ => sm _).preimage (AdelicRules.continuous_localEmbedding₅ w))
  have : (∑ i, ρ (finitePlaceInclusion₂ w (g i).1)) y ≠ 0 := by simp [hy, ← Nat.cast_smul_eq_nsmul ℂ, y0]
  rw [← hc, Finsupp.sum, map_sum] at this
  obtain ⟨a, ha, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  refine ih (∑ i, ρ (finitePlaceInclusion₂ w (g i).1) (ρ (finitePlaceInclusion₂ w (cpt w a)) x)) (fun e => ne ?_) fun v m b k hk => ?_
  · have := congrArg (ρ (a * (finitePlaceInclusion₂ w (cpt w a))⁻¹)) e
    simp only [map_sum, apply_comm ρ (commute_localEmbedding₃ (a := a * (finitePlaceInclusion₂ w (cpt w a))⁻¹) (w := w) (by simp) (g _).1)] at this
    rw [map_smul]
    exact smul_eq_zero_of_right _ (by simpa using this)
  obtain rfl | n := eq_or_ne w v
  · simpa [AdelicRules.localEmbedding_mul₅] using hg (fun k => ρ (finitePlaceInclusion₂ w k.1) (ρ (finitePlaceInclusion₂ w (cpt w a)) x))
      (fun k b m => by rw [Subgroup.coe_mul, AdelicRules.localEmbedding_mul₅, map_mul]; exact congrArg (ρ _) (Subgroup.mem_iInf.1 m ⟨a, ha⟩)) ⟨k, hk⟩
  · simp only [map_sum, apply_comm ρ (commute_localEmbedding₃ (AdelicRules.cpt_jF_of_ne n k) _), h v (by simp [m, n.symm]) b k hk]

theorem exists_level (J : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin N) (w.adicCompletion K))) (le : ∀ w, J w ≤ RamanujanSelberg.KO w N) (o : ∀ w, IsOpen (J w).carrier)
    (ae : ∀ᶠ w in cofinite, RamanujanSelberg.KO w N ≤ J w) (v) (free : ∀ g ∈ J v, IsOfFinOrder g → g = 1) :
    ∃ x ≠ 0, ∃ U ≤ stab ρ x, IsNeat U ∧ ∃ I ≤ J, (∀ u, u ∈ U ↔ ∀ w, cpt w u ∈ I w) ∧ ∀ w, (∃ y ≠ 0, ∀ g ∈ J w, ρ (finitePlaceInclusion₂ w g) y = y) → J w ≤ I w := by
  obtain ⟨x, x0, h⟩ := exists_fixed irr sm J le o
  let I (w) := J w ⊓ (stab ρ x).comap (jH w)
  have m (u) : u ∈ ⨅ w, (I w).comap (cpt w) ↔ ∀ w, cpt w u ∈ I w := Subgroup.mem_iInf
  refine ⟨x, x0, _, fun u h => mem_of_parts (K := K) (Subgroup.isClosed_of_isOpen _ (sm x)) fun w => AdelicRules.localEmbedding_cpt_eq_part u ▸ ((m u).1 h w).2, ?_,
    I, fun _ => inf_le_left, m, fun w k g m => ⟨m, h w k g m⟩⟩
  have : ∀ᶠ w in cofinite, I w = RamanujanSelberg.KO w N := (ae.and (eventually_jF_mem ((sm x).mem_nhds (one_mem _)))).mono fun w h =>
    (inf_le_left.trans (le w)).antisymm (le_inf h.1 h.2)
  exact isNeat_of_isLevel (R := ℤ) (ϰ := 1) (eventually_cofinite.1 this)
    ⟨I, ⊤, fun w => ⟨(o w).inter ((sm x).preimage (AdelicRules.continuous_localEmbedding₅ w)), inf_le_left.trans (le w), isOpen_univ⟩,
      fun _ => not_not.1, ⟨v, fun g h => free g h.1⟩, m, fun _ _ => rfl⟩

end ArtinSoluble.L.Op.Tor
