import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.DegreeAndFrobenius
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.CompactModuloCentre

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open Automorphic (IsChar)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Cuspidal
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)
open BoundedParameterInverseRoots Module

namespace ParameterSlopeDecomposition
theorem isChar_of_bounded {Γ V : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V)
    (c : ∀ x (l : Dual ℂ V), Continuous fun g => l (ρ g x)) (bd : ∀ x (l : Dual ℂ V), ∃ C, ∀ g, ‖l (ρ g x)‖ ≤ C) : Eff fun g => LinearMap.trace ℂ V (ρ g) := by
  let b := finBasis ℂ V
  let r : Γ →* GL (Fin (finrank ℂ V)) ℂ := ((LinearMap.toMatrixAlgEquiv b : End ℂ V →* _).comp ρ).toHomUnits
  have e g i j : (r g).val i j = b.coord i (ρ g (b j)) := LinearMap.toMatrixAlgEquiv_apply b (ρ g) i j
  have cv : Continuous fun g => (r g).val := continuous_matrix fun i j => by simpa only [e] using c _ _
  have cr : Continuous r := Units.continuous_iff.2 ⟨cv, (cv.comp continuous_inv).congr fun g => congrArg Units.val (map_inv r g)⟩
  choose C hC using bd
  let Ω : Set (Matrix _ _ ℂ) := Set.univ.pi fun i => Set.univ.pi fun j => Metric.closedBall 0 (C (b j) (b.coord i))
  have cΩ : IsCompact Ω := isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_closedBall ..
  have m g : (r g).val ∈ Ω := fun i _ j _ => by rw [mem_closedBall_zero_iff, e]; exact hC ..
  have k := Units.isClosedEmbedding_embedProduct.isCompact_preimage (cΩ.prod (cΩ.image MulOpposite.continuous_op))
  have : CompactSpace r.range.topologicalClosure := isCompact_iff_compactSpace.1 <| k.closure_of_subset <| by
    rintro _ ⟨g, rfl⟩
    exact ⟨m g, _, m g⁻¹, by rw [map_inv]; rfl⟩
  have h := (ModelCorollaries.Statement.SatoTateLaw₂.isChar_and_mean (G := r.range.topologicalClosure) ⟨Subgroup.subtype _, continuous_subtype_val⟩).1
  exact ⟨_, (h.comp (r.codRestrict _ fun g => r.range.le_topologicalClosure ⟨g, rfl⟩) (cr.subtype_mk _)).of_eq rfl fun g => (LinearMap.trace_eq_matrix_trace ℂ b _).symm⟩

theorem trace_add {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (W : Submodule ℂ V) (f : End ℂ V) (h : W ≤ W.comap f) :
    LinearMap.trace ℂ V f = LinearMap.trace ℂ W (f.restrict h) + LinearMap.trace ℂ (V ⧸ W) (W.mapQ W f h) := by
  have e (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (f : End ℂ V) : LinearMap.trace ℂ V f = f.charpoly.roots.sum := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (finBasis ℂ V), trace_eq_sum_roots_charpoly, LinearMap.charpoly_toMatrix]
  rw [e, e, e, WeilForms.Unb.charpoly_mul W f h, Polynomial.roots_mul ((LinearMap.charpoly_monic _).mul (LinearMap.charpoly_monic _)).ne_zero, Multiset.sum_add]

variable {K : Type} [Field K] {p : Nat.Primes} {t : K →+* PadicAlgCl p} {φ ψ : CompletionLanglandsSubgroup t → ℂ} {S : Set ℝ} {n m : ℕ}

theorem slopes_zero : Slopes (0 : CompletionLanglandsSubgroup t → ℂ) S := ⟨0, by simp, fun _ => eff_zero, by simp⟩
theorem slopes_single {x : ℝ} (hx : x ∈ S) (h : Eff φ) : Slopes (nu x * φ) S :=
  ⟨.single x φ, (Finset.coe_subset.2 Finsupp.support_single_subset).trans (by simpa), fun y => by rw [Finsupp.single_apply]; split_ifs; exacts [h, eff_zero],
    by simp⟩
theorem slopes_add : Slopes φ S → Slopes ψ S → Slopes (φ + ψ) S := by
  rintro ⟨a, s, e, rfl⟩ ⟨b, s', e', rfl⟩
  exact ⟨a + b, (Finset.coe_subset.2 Finsupp.support_add).trans (by simp [s, s']), fun x => (e x).add (e' x),
    (Finsupp.sum_add_index' (fun _ => mul_zero _) fun _ => mul_add _).symm⟩

theorem param_one (h : IsParameter n φ) : φ 1 = n := by obtain ⟨r, -, e⟩ := h; simp [← e]
theorem param_of_isChar : IsChar n φ → IsParameter n φ := fun ⟨r, c, _, e⟩ => ⟨r, c, e⟩
theorem param_twist (s : ℂ) : IsParameter n φ → IsParameter n (nu s * φ) := fun ⟨r, c, e⟩ =>
  ⟨⟨⟨fun g => nu s g • r g, by simp [nu_one]⟩, fun g k => by simp [nu_mul, smul_smul, mul_comm]⟩, (continuous_nu s).smul c, fun g => by simp [e]⟩
theorem param_add : IsParameter n φ → IsParameter m ψ → IsParameter (n + m) (φ + ψ) := fun ⟨r, c, e⟩ ⟨r', c', e'⟩ =>
  ⟨⟨⟨fun g => (fromBlocks (r g) 0 0 (r' g)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, by simp⟩, fun g k => by simp [fromBlocks_multiply]⟩,
    (c.matrix_fromBlocks continuous_const continuous_const c').matrix_submatrix _ _, fun g => by simp [← e, ← e', trace, Fin.sum_univ_add]⟩

variable [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K}

theorem slopes_trace (hp : PlaceOf t v) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ (CompletionLanglandsSubgroup t) V) (hn : finrank ℂ V = n)
    (c : ∀ x (l : Dual ℂ V), Continuous fun g => l (ρ g x)) : Slopes (fun g => LinearMap.trace ℂ V (ρ g)) Set.univ := by
  induction n using Nat.strong_induction_on generalizing V with | _ n ih => ?_
  rcases subsingleton_or_nontrivial V with _ | _
  · simp only [Subsingleton.elim (ρ _) 0, map_zero]
    exact slopes_zero
  obtain ⟨F, -, d, gen⟩ := exists_frobenius hp
  obtain ⟨a, ha⟩ := End.exists_eigenvalue (ρ F)
  obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
  have a0 : a ≠ 0 := fun z => hw.2 (by rw [← ρ.inv_self_apply F w, hw.apply_eq_smul, z, zero_smul, map_zero])
  obtain ⟨x, hx⟩ : ∃ x : ℝ, ‖nu (-x) F * a‖ = 1 := ⟨-Real.log ‖a‖ / (primeDegreeK v * Real.log (p : ℕ)), by
    have := (log_pos (p := p)).ne'
    have : (primeDegreeK v : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (primeDegreeK_pos v).ne'
    rw [norm_mul, norm_nu, d, neg_re, neg_neg, ofReal_re, Int.cast_natCast, mul_assoc, div_mul_cancel₀ _ (by positivity), Real.exp_neg, Real.exp_log (norm_pos_iff.2 a0),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 a0)]⟩
  let τ : Representation ℂ (CompletionLanglandsSubgroup t) V := ⟨⟨fun g => nu (-x) g • ρ g, by simp [nu_one]⟩, fun g k => by simp [nu_mul, smul_smul, mul_comm]⟩
  have cτ y (l : Dual ℂ V) : Continuous fun g => l (τ g y) := ((continuous_nu (-x)).mul (c y l)).congr fun g => (map_smul l _ _).symm
  let W : Submodule ℂ V :=
    { carrier := {y | ∀ l : Dual ℂ V, ∃ C, ∀ g, ‖l (τ g y)‖ ≤ C}
      zero_mem' := fun l => ⟨0, by simp⟩
      add_mem' := fun h h' l => have ⟨C, h⟩ := h l; have ⟨C', h'⟩ := h' l
        ⟨C + C', fun g => by rw [map_add, map_add]; exact norm_add_le_of_le (h g) (h' g)⟩
      smul_mem' := fun z y h l => by simpa using h (z • l) }
  have sτ g : W ≤ W.comap (τ g) := fun y h l => (h l).imp fun C h k => by simpa using h (k * g)
  have back g : ρ g = nu x g • τ g := by
    change _ = _ • nu (-x) g • ρ g
    rw [smul_smul, ← Pi.mul_apply (nu x), ← nu_add, add_neg_cancel, nu_zero, Pi.one_apply, one_smul]
  have st g : W ≤ W.comap (ρ g) := fun y h => by rw [back]; exact W.smul_mem _ (sτ g h)
  let U : Subgroup (CompletionLanglandsSubgroup t) :=
    { carrier := {g | ∃ z : Circle, τ g w = z • w}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := fun ⟨z, h⟩ ⟨z', h'⟩ => ⟨z' * z, by simp [h, h', mul_smul, Circle.smul_def]⟩
      inv_mem' := fun {g} ⟨z, h⟩ => ⟨z⁻¹, by rw [eq_inv_smul_iff, Circle.smul_def, ← map_smul, ← Circle.smul_def, ← h, τ.inv_self_apply]⟩ }
  have wW : w ∈ W := fun l => by
    obtain ⟨C, h⟩ := isCompact_degreeZero.exists_bound_of_continuousOn (cτ w l).continuousOn
    refine ⟨C, fun g => ?_⟩
    obtain ⟨k, y, hy, rfl⟩ := gen g
    obtain ⟨z, e⟩ := U.zpow_mem (x := F) ⟨⟨_, mem_sphere_zero_iff_norm.2 hx⟩, (congrArg (nu (-x) F • ·) hw.apply_eq_smul).trans (smul_smul ..)⟩ k
    simpa [e, Circle.smul_def] using h y hy
  have sum := W.finrank_quotient_add_finrank
  have pos : finrank ℂ W ≠ 0 := fun e => hw.2 ((Submodule.eq_bot_iff W).1 (Submodule.finrank_eq_zero.1 e) _ wW)
  have A := isChar_of_bounded (τ.subrepresentation W sτ) (fun y l => by obtain ⟨l, rfl⟩ := l.exists_extend; exact cτ y l) fun y l => by
    obtain ⟨l, rfl⟩ := l.exists_extend
    exact y.2 l
  have B := ih _ (by omega) (V ⧸ W) (ρ.quotient W st) rfl fun y l => by
    obtain ⟨y, rfl⟩ := W.mkQ_surjective y
    exact c y (l.comp W.mkQ)
  convert slopes_add (slopes_single (Set.mem_univ x) A) B using 2 with g
  rw [trace_add W _ (st g), Pi.add_apply, Pi.mul_apply, ← smul_eq_mul, ← map_smul]
  congr 2
  ext y
  exact LinearMap.congr_fun (back g) y

omit [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] in
theorem eq_of_tendsto (a : Eff φ) (b : Eff ψ) (F g : CompletionLanglandsSubgroup t) (h : Tendsto (fun k : ℕ => (φ - ψ) (g * F ^ k)) atTop (𝓝 0)) : φ g = ψ g := by
  obtain ⟨_, ρ, rfl⟩ := a.rep
  obtain ⟨_, σ, rfl⟩ := b.rep
  have c : Continuous fun y : unitaryGroup _ ℂ × unitaryGroup _ ℂ => (ρ g * y.1).val.trace - (σ g * y.2).val.trace := by fun_prop
  have := ((mapClusterPt_one_atTop_pow (ρ F, σ F)).continuousAt_comp c.continuousAt).clusterPt.mono (h.congr fun k => by simp [trc])
  simpa [sub_eq_zero, trc] using eq_of_nhds_neBot this

theorem unique (hp : PlaceOf t v) (a b : ℝ → CompletionLanglandsSubgroup t → ℂ) (ha : ∀ x, Eff (a x)) (hb : ∀ x, Eff (b x)) (s : Finset ℝ) (h : ∑ x ∈ s, nu x * (a x - b x) = 0) : ∀ x ∈ s, a x = b x := by
  obtain ⟨F, -, d, -⟩ := exists_frobenius hp
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert x s lt ih =>
    rw [Finset.sum_insert fun m => (lt x m).false] at h
    have e : a x = b x := funext fun g => eq_of_tendsto (ha x) (hb x) F g <| by
      rw [← nu_neg_mul x (a x - b x), eq_neg_of_add_eq_zero_left h, mul_neg, Finset.mul_sum, ← neg_zero, ← Finset.sum_const_zero (s := s)]
      simp only [Pi.neg_apply, Finset.sum_apply, ← mul_assoc, ← nu_add, Pi.mul_apply, nu_mul, nu_pow]
      refine (tendsto_finsetSum _ fun y hy => ?_).neg
      obtain ⟨n, A⟩ := ha y
      obtain ⟨m, B⟩ := hb y
      refine Tendsto.zero_mul_isBoundedUnder_le ?_ (isBoundedUnder_of ⟨n + m, fun k => norm_sub_le_of_le (A.norm_le _) (B.norm_le _)⟩)
      rw [← mul_zero (nu (-x + y) g)]
      refine (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_).const_mul _
      have := mul_pos (mul_pos (sub_pos.2 (lt y hy)) (Nat.cast_pos.2 (primeDegreeK_pos v))) (log_pos (p := p))
      rw [norm_nu, Real.exp_lt_one_iff, d]
      simp only [add_re, neg_re, ofReal_re, Int.cast_natCast]
      linarith
    rw [e, sub_self, mul_zero, zero_add] at h
    exact (Finset.forall_mem_insert ..).2 ⟨e, ih h⟩
end ParameterSlopeDecomposition
open ParameterSlopeDecomposition

theorem s_slopes {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} (hp : PlaceOf t v) : St_slopes t := by
  refine ⟨fun n φ => ⟨fun h => ⟨param_one h, ?_⟩, ?_⟩, fun a ha b hb e => ?_⟩
  · obtain ⟨r, c, e⟩ := h
    have := slopes_trace hp (Fin n → ℂ) ((toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp r) rfl fun x l =>
      l.continuous_of_finiteDimensional.comp (c.matrix_mulVec continuous_const)
    convert this using 2 with g
    exact (e g).symm.trans (trace_toLin'_eq _).symm
  · rintro ⟨one, a, -, e, h⟩
    obtain ⟨d, k⟩ : ∃ d, IsParameter d φ := h ▸ Finset.sum_induction _ (fun φ => ∃ d, IsParameter d φ) (fun _ _ ⟨_, x⟩ ⟨_, y⟩ => ⟨_, param_add x y⟩)
      (eff_zero.imp fun _ => param_of_isChar) fun x _ => (e x).imp fun _ y => param_twist _ (param_of_isChar y)
    rwa [Nat.cast_injective (one.symm.trans (param_one k))]
  · have : (a - b).sum (fun x θ => nu x * θ) = 0 := by rw [Finsupp.sum_sub_index fun _ => mul_sub _]; exact sub_eq_zero.2 e
    exact Finsupp.ext fun x => by_contra fun h => h (unique hp a b ha hb _ this x (Finsupp.mem_support_iff.2 (sub_ne_zero.2 h)))

end GeneralLinearForms.LocalBijection
