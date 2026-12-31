import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas

open NumberField Filter Matrix ComplexConjugate MeasureTheory
open ModelCorollaries.Statement (HasMean Rep Corresponds mat mat_inv mat_apply)
open FiniteCoverTheory.Statement (satake HasExponents)
open GaussianFoundations.Statement (Hecke)
open Automorphic (IsChar)
open SteinbergRankThree.Full.Input (Mean)

noncomputable section
namespace GeneralLinearForms.Link.ST

variable {K : Type} [Field K] [NumberField K] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow}
  {N : GaussianFoundations.Integers.Cover Θ Z} (Λ : LanglandsGroupTheory.Labels N K) (ι : QuaternionForms.WeilReal →ₜ* Z)

theorem st_law : St_law Λ := fun J _ n σ α h => by
  let φ : Λ.group →ₜ* UnitaryGroupProduct₂ n := ⟨MonoidHom.pi fun i => (σ i).1, continuous_pi fun i => (σ i).continuous⟩
  have flow (u : Λ.group) (t : ℝ) (e : u = Z.real t) : φ u = 1 := funext fun i => (h i).1 u t e
  have compact := ModelCorollaries.Statement.SatoTateLaw₂.compactSpace_range flow
  obtain ⟨u, frob⟩ := Λ.eventually_exists.choice
  refine ⟨φ.range, ⟨compact, fun v => ⟨_, u v, rfl⟩, ?_, (ModelCorollaries.Statement.SatoTateLaw₂.sharp flow (frob.mono fun _ f => ⟨_, f, rfl⟩)).equidistributed⟩,
    fun g => ⟨fun ⟨u, e⟩ => ⟨u, e.symm⟩, fun ⟨u, e⟩ => ⟨u, e.symm⟩⟩⟩
  exact eventually_all.2 fun i => ((h i).2.and frob).mono fun _ k => k.1.2 _ k.2

namespace CompactGroupLaw

theorem norm_tw (a : NumberFieldPrime K → Multiset ℂ) (t : ℝ) (v : NumberFieldPrime K) : ‖(tw a t v).sum‖ = ‖(a v).sum‖ := by
  rw [tw, Multiset.sum_map_mul_left, Multiset.map_id', norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {d : ℕ}

theorem isChar_det (ρ : Rep Γ d) : IsChar 1 fun u => (ρ u).1.det := Automorphic.isChar_one_iff.2
  ⟨(continuous_subtype_val.comp ρ.continuous).matrix_det, fun u => CStarRing.norm_of_mem_unitary (det_of_mem_unitary (ρ u).2), fun g h => by
    rw [map_mul, Submonoid.coe_mul, det_mul]⟩

theorem exists_smul (ρ : Rep Γ d) {η : Γ → ℂ} (c : IsChar 1 η) : ∃ σ : Rep Γ d, ∀ u, (σ u).1 = η u • (ρ u).1 := by
  obtain ⟨c, n, m⟩ := Automorphic.isChar_one_iff.1 c
  have mem u : η u • (ρ u).1 ∈ unitaryGroup (Fin d) ℂ := by
    have : η u * star (η u) = 1 := by rw [RCLike.star_def, Complex.mul_conj', n]; simp
    rw [mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, this, one_smul]
    exact (ρ u).2.2
  exact ⟨⟨MonoidHom.mk' (fun u => ⟨_, mem u⟩) fun g h => Subtype.ext (by simp [m, smul_smul, mul_comm]),
    (c.smul (continuous_subtype_val.comp ρ.continuous)).subtype_mk _⟩, fun _ => rfl⟩

end CompactGroupLaw

theorem st_norm : St_norm Λ := fun d ρ a irr k => by
  have := NeZero.of_pos irr.1
  obtain ⟨t, freq⟩ := Automorphic.Curve.exists_frequency Λ.isOpen (mat ρ) (continuous_subtype_val.comp ρ.continuous) (mat_inv ρ)
    (ModelCorollaries.Statement.IsIrreducible.schur (ρ := ρ) irr)
  have norm (u : Λ.group) : ‖Complex.exp (-(t * Z.pos u : ℝ) * Complex.I)‖ = 1 := by rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have cp : Continuous fun u : Λ.group => Z.pos u := Z.continuous_pos.comp continuous_subtype_val
  obtain ⟨σ, e⟩ := CompactGroupLaw.exists_smul ρ (η := fun u => Complex.exp (-(t * Z.pos u : ℝ) * Complex.I)) (Automorphic.isChar_one_iff.2
    ⟨by fun_prop, norm, fun g h => by rw [← Complex.exp_add, Subgroup.coe_mul, Z.pos_mul]; congr 1; push_cast; ring⟩)
  refine ⟨t, σ, fun u r f => Subtype.ext ?_, k.mono fun v k => ⟨k.1, fun u f => ?_⟩, fun u => ?_, fun ⟨m, pos, fin⟩ => ?_⟩
  · obtain ⟨u, mem⟩ := u
    obtain rfl : u = Z.real r := f
    rw [e, ← mat_apply, freq, smul_smul, ← Complex.exp_add, Z.pos_real]
    simp
  · rw [e, roots_smul, k.2 u f, f.pos]; rfl
  · rw [traceNormSq_eq_norm_trace_sq, traceNormSq_eq_norm_trace_sq, e, trace_smul, norm_smul, norm, one_mul]
  · obtain ⟨c, n, mul⟩ := Automorphic.isChar_one_iff.1 (CompactGroupLaw.isChar_det ρ)
    have one := ModelCorollaries.Statement.chebotarev (Λ := Λ) (n := 1) (d := 1) (f := fun u => (ρ u).1.det ^ m) (f' := fun _ => 1)
      (Automorphic.isChar_one_iff.2 ⟨c.pow m, fun u => by rw [norm_pow, n, one_pow], fun g h => by rw [mul, mul_pow]⟩)
      (Automorphic.isChar_one_iff.2 ⟨continuous_const, by simp, by simp⟩) <| by
        filter_upwards [k, fin] with v k fin u f
        rw [det_eq_prod_roots_charpoly, k.2 u f, fin]
    by_contra ne
    have := one ⟨Z.real (Real.pi / (t * d * m)), RayClassTheory.real_mem Λ.isOpen _⟩
    rw [← mat_apply, freq, det_smul, det_one, mul_one, Fintype.card_fin, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at this
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast irr.1.ne'
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    have ht : (t : ℂ) ≠ 0 := by exact_mod_cast ne
    rw [show (m : ℂ) * (d * (t * (Real.pi / (t * d * m) : ℝ) * Complex.I)) = Real.pi * Complex.I by push_cast; field_simp, Complex.exp_pi_mul_I] at this
    norm_num at this

theorem CompactGroupLaw.exists_group {d : ℕ} {ρ : Rep Λ.group d} {a} (irr : Irr ρ) (k : Corresponds Λ ρ a) :
    ∃ (G : Subgroup (UnitaryGroupProduct₂ fun _ : Unit => d)) (φ : Λ.group →* G), CompactSpace G ∧ Function.Surjective φ ∧ (∀ u, traceNormSq ((φ u).1 ()) = traceNormSq (ρ u)) ∧
      ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (F : ℂ → ℂ), Continuous F →
        HasMean (fun v => F ((‖(a v).sum‖ : ℂ) ^ 2)) (∫ g, F (traceNormSq (g.1 ())) ∂μ) := by
  obtain ⟨t, σ, flow, k', same, -⟩ := st_norm Λ d ρ a irr k
  obtain ⟨G, ⟨compact, g, e, law⟩, mem⟩ := st_law Λ Unit (fun _ => d) (fun _ => σ) (fun _ => tw a t) fun _ => ⟨flow, k'⟩
  refine ⟨G, (MonoidHom.pi fun _ => σ.1).codRestrict G fun u => (mem _).2 ⟨u, rfl⟩, compact, fun x => ?_, same, fun μ _ _ F c => ?_⟩
  · obtain ⟨u, e⟩ := (mem _).1 x.2
    exact ⟨u, Subtype.ext e.symm⟩
  · refine ModelCorollaries.Statement.SatoTateLaw₂.mean_congr (law.law μ (fun x => F (traceNormSq (x.1 ()))) (c.comp (continuous_traceNormSq.comp ((continuous_apply ()).comp continuous_subtype_val))) fun x y => ?_)
      (e.mono fun v e => ?_)
    · exact congrArg F (traceNormSq_conj (y.1 ()) (x.1 ()))
    · rw [eq_roots, e, CompactGroupLaw.norm_tw]

theorem satoTateMoments_holds : IrreducibleTraceMoments Λ := fun d ρ a irr k => ⟨irr.mean, fun j m mean => by
  obtain ⟨G, φ, compact, onto, same, law⟩ := CompactGroupLaw.exists_group Λ irr k
  borelize ↥G
  obtain ⟨μ, _, _⟩ := exists_haar G
  have := law μ (· ^ j) (by fun_prop)
  rw [ModelCorollaries.Statement.SatoTateLaw₂.integral_of_mean μ (m := m) (f := fun g => traceNormSq (g.1 ()) ^ j) ((continuous_traceNormSq.comp ((continuous_apply ()).comp continuous_subtype_val)).pow j)] at this
  · simpa only [pow_mul] using this
  · obtain ⟨I, s, c, g, one, h⟩ := mean
    refine ⟨I, s, c, fun i => φ (g i), one, onto.forall₂.2 fun x y => ?_⟩
    simpa only [← map_mul, Function.comp, same] using h x y⟩

end GeneralLinearForms.Link.ST
