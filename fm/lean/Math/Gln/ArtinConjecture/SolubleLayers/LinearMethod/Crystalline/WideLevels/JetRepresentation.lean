import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.JetDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevels.Tori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevels.Weights
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.FamilyExistence
noncomputable section
namespace ArtinSoluble.L.Crys.WideLevels
open Filter Topology
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {C A : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {R : Root p C A} {D D' : Setting p}

theorem continuous_of_isCont {R F T : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [NormedCommRing F] [TopologicalSpace T] {ι : R →+* F}
    (h : IsPoint ι) {f : T → R} (c : IsCont R f) : Continuous fun t => ι (f t) := by
  obtain ⟨M, ρ, h0, h1, h⟩ := h
  refine Metric.continuous_iff'.2 fun t ε hε => ?_
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul M).eventually_lt_const (u := ε) (by simpa)).exists
  filter_upwards [isCont_self_iff.1 c n t] with x m
  rw [dist_eq_norm, ← map_sub]; exact (h n _ m).trans_lt hn

theorem unit_iff {a : A} : IsUnit a ↔ IsUnit (IsJet.r (C := C) a) := ⟨(·.map _), fun u => by
  simpa using (IsJet.nil (C := C) (a - algebraMap C A (IsJet.r a)) (by simp)).isUnit_add_right_of_commute (u.map (algebraMap C A)) (.all _ _)⟩

variable (C D) in
def cyc : D.GK →ₜ* Cˣ :=
  ContinuousMonoidHom.comp ⟨Units.map ((algebraMap ℚ_[p] C).comp PadicInt.Coe.ringHom).toMonoidHom, .units_map _ ((continuous_algebraMap ℚ_[p] C).comp continuous_subtype_val)⟩
    ((eps p).comp ⟨Subgroup.subtype _, continuous_subtype_val⟩)

variable (h : R.Above D)
def vert (g : 𝔾 p) (j : ZMod p) : (D.B.fld D.K g).fixingSubgroup →ₜ* Cˣ :=
  ContinuousMonoidHom.comp ⟨Units.map (algebraMap (PadicAlgCl p) C).toMonoidHom, .units_map _ (continuous_algebraMap (PadicAlgCl p) C)⟩ (vertex R.seed D.B g h.le j)
theorem coe_vert (g j x) : (vert h g j x).1 = algebraMap _ C (R.seed.ψ j (D.B.dec g x)).1 := rfl
theorem dec_mem {g} (x : (D.B.fld D.K g).fixingSubgroup) (h : R.Above D) : D.B.dec g x ∈ (D.B.place g).D ⊓ R.D.K := ⟨D.B.mem_D.2 ⟨_, rfl⟩, h.le (D.B.loc _ g x).2⟩
theorem red_ψ {g} (j) (x : (D.B.fld D.K g).fixingSubgroup) : IsJet.r (C := C) (R.ψ (D.B.place g) j (D.B.dec g x)).1 = vert h g j x := R.ψ_red _ (D.B.place_mem g) j _ (dec_mem x h)
def red : MatRep D.GK (ZMod p) C := ((R.ρ.res h.le).map R.ι).map (IsJet.r (C := C)).toRingHom
theorem red_apply (g i j) : red h g i j = if i = R.D.act g j then algebraMap _ C (R.seed.ψ j g).1 else 0 := R.ρ_seed ⟨g, h.le g.2⟩ i j
theorem red_loc (g x) : red h (D.B.loc D.K g x) = .diagonal fun j => (vert h g j x).1 := by
  ext i j; rw [red_apply, D.B.coe_loc, R.D.act_K1 (dec_K1 h.le x)]; by_cases e : i = j <;> simp [e, coe_vert]
theorem wild_loc {c g x} : Wild c (red h (D.B.loc D.K g x)) ↔ ∀ j, ¬ IsOfFinOrder (c.1 * vert h g j x) := by
  rw [red_loc, Wild, spectrum_diagonal, Set.forall_mem_range]
theorem wild_red {c g} : Wild c (red h g) ↔ ∀ N > 0, IsUnit ((c.1 • (R.ρ.res h.le).map R.ι g) ^ N - 1) := wild_iff.trans (forall₂_congr fun N _ => by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, unit_iff (A := A) (C := C), AlgHom.map_det, map_sub, map_pow, map_one, _root_.map_smul]; rfl)

theorem spans : Submodule.span A (.range ((R.ρ.res h.le).map R.ι)) = ⊤ := by
  obtain ⟨x, d, e, inj⟩ : ∃ x d, red h x = .diagonal d ∧ Function.Injective d := by
    let u : (D.B.fld D.K 1)ˣ := .mk0 p (Nat.cast_ne_zero.2 hp.out.ne_zero)
    refine ⟨_, _, red_loc h 1 (art _ u), fun i j e => by_contra fun n => generic R.seed h.B_eq h.le (one_mem _) n u rfl 0 one_ne_zero ?_⟩
    simp only [coe_vert] at e; rw [RingHom.injective _ e]; simp
  have dg : ∀ i, Matrix.single i i 1 ∈ Algebra.adjoin C (.range (red h)) := fun i => by
    convert Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_range_self x)) (Polynomial.aeval_mem_adjoin_singleton C (red h x) (p := Lagrange.interpolate .univ d (Pi.single i 1)))
    rw [e, ← Matrix.diagonal_single]
    refine Eq.symm ((Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom C) d _).trans (congrArg Matrix.diagonal (funext fun j => ?_)))
    rw [Polynomial.aeval_fn_apply]; exact Lagrange.eval_interpolate_at_node _ inj.injOn (Finset.mem_univ j)
  have all : ∀ M, M ∈ Algebra.adjoin C (.range (red h)) := fun M => M.induction_on (fun _ _ => add_mem) fun i j c => by
    obtain ⟨g, m, o, r⟩ := h.rot
    have k := R.D.mem_Kω.2 ⟨h.le m, o⟩
    obtain ⟨g, n⟩ : ∃ g, red h g i j ≠ 0 := ⟨⟨g ^ ((i - j) / R.D.rot g).val, pow_mem m _⟩, by
      rw [red_apply]; simp [R.D.act_Kω (pow_mem k _), R.D.rot_pow k, r]⟩
    simpa [n] using Subalgebra.smul_mem _ (mul_mem (mul_mem (dg i) (Algebra.subset_adjoin ⟨g, rfl⟩)) (dg j)) (c / red h g i j)
  refine top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (I := RingHom.ker (IsJet.r (C := C) (A := A)))
    (fun a m => Ideal.mem_jacobson_bot.2 fun b => (unit_iff (C := C)).2 (by simp [RingHom.mem_ker.1 m])) fun M _ => ?_)
  have := all (M.map (IsJet.r (C := C)))
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq, MonoidHom.coe_mrange,
    show ⇑(red h) = (IsJet.r (C := C) (A := A)).toLinearMap.mapMatrix ∘ (R.ρ.res h.le).map R.ι from rfl, Set.range_comp, Submodule.span_image] at this
  obtain ⟨N, m, e⟩ := this
  refine Submodule.mem_sup.2 ⟨N, Submodule.span_subset_span C A _ m, M - N, ?_, by abel⟩
  rw [(M - N).matrix_eq_sum_single]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  rw [← mul_one ((M - N) i j), ← smul_eq_mul, ← Matrix.smul_single]
  exact Submodule.smul_mem_smul ((map_sub (IsJet.r (C := C)) (M i j) (N i j)).trans (sub_eq_zero.2 (congrFun₂ e i j).symm)) trivial

theorem line (R : Root p C A) {M : Matrix (ZMod p) (ZMod p) R.Λ} (e : M.charpoly = (R.ρ R.γ).charpoly) :
    ∃ ℓ : ZMod p → R.Λ, ∀ (B : Type) [CommRing B] (f : R.Λ →+* B), IsUnit (p : B) → IsLineMat 1 (M.map f) (f ∘ ℓ) 0 0 := by
  obtain ⟨d, b, c, k⟩ := R.basis
  have := Module.Finite.of_basis b
  have un {B : Type} [CommRing B] (f : R.W.Λ →+* B) (u : IsUnit (p : B)) {x} (n : x ≠ 0) : IsUnit (f x) := by
    obtain ⟨π, i⟩ := IsDiscreteValuationRing.exists_irreducible R.W.Λ
    obtain ⟨m, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible n i
    exact isUnit_of_dvd_unit (map_dvd f (a.dvd.trans (pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.1 (i.maximalIdeal_eq.le (PComplete.mem_maximalIdeal p _))) m)))
      (by rw [map_pow, map_natCast]; exact u.pow m)
  have inj : Function.Injective R.ι := (injective_iff_map_eq_zero _).2 fun x z => b.forall_coord_eq_zero_iff.1 fun i => by_contra fun n => by
    have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
    rw [← b.sum_repr x, map_sum] at z
    exact (un R.W.ι (by simp [hp.out.ne_zero]) n).ne_zero (Fintype.linearIndependent_iff.1 c.linearIndependent (fun i => R.W.ι (b.repr x i))
      (by simpa only [Algebra.smul_def, map_mul, R.ι_eq, k] using z) i)
  let S := Algebra.algebraMapSubmonoid R.Λ (nonZeroDivisors R.W.Λ)
  obtain ⟨F, _, _, _, _⟩ : ∃ (F : Type) (_ : CommRing F) (_ : Algebra R.Λ F), IsLocalization S F ∧ IsArtinianRing F :=
    ⟨Localization S, _, _, inferInstance, .of_finite (FractionRing R.W.Λ) _⟩
  obtain ⟨l, hl⟩ := ArtinSoluble.D.FamilyExistence₇.exists_line (M := M.map (algebraMap _ F)) (by rw [Matrix.charpoly_map, Polynomial.eval_one_map, e, R.root, map_zero]) (by
    rw [Matrix.charpoly_map, Polynomial.derivative_map, Polynomial.eval_one_map, e]
    exact IsArtinianRing.isUnit_of_mem_nonZeroDivisors (IsLocalization.nonZeroDivisors_le_comap S F (mem_nonZeroDivisors_of_injective inj R.simple.mem_nonZeroDivisors)))
  obtain ⟨s, q⟩ := IsLocalization.exist_integer_multiples_of_finite S l
  choose ℓ q using q
  refine ⟨ℓ, fun B _ f u => ?_⟩
  have hu : ∀ y : S, IsUnit (f y) := by rintro ⟨_, x, m, rfl⟩; exact un (f.comp (algebraMap _ _)) u (nonZeroDivisors.ne_zero m)
  simpa [Function.comp_def, ← q, IsLocalization.lift_eq hu] using (hl.smul (IsLocalization.map_units F s)).map (IsLocalization.lift hu)
end ArtinSoluble.L.Crys.WideLevels
