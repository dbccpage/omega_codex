import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas

open NumberField Filter Matrix ComplexConjugate Topology
open ModelCorollaries.Statement (HasMean CuspFormAnyRank Rep Corresponds Forward)
open FiniteCoverTheory.Forms (atCoset unitExp)

noncomputable section
namespace GeneralLinearForms.Link.ST

variable {K : Type} [Field K] [NumberField K]

theorem norm_tw (a : NumberFieldPrime K → Multiset ℂ) (t : ℝ) (v : NumberFieldPrime K) : ‖(tw a t v).sum‖ = ‖(a v).sum‖ := by
  have := Multiset.sum_map_mul_left (s := a v) (a := Complex.exp (-(t * Real.log v.asIdeal.absNorm : ℝ) * Complex.I)) (f := id)
  simp only [id, Multiset.map_id'] at this
  rw [tw, this, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem hasMean_comb {a b c : NumberFieldPrime K → ℂ} {x y z : ℂ} (p : HasMean a x) (q : HasMean b y) (r : HasMean c z) :
    HasMean (fun v => a v + 2 * b v - c v) (x + 2 * y - z) := by
  rw [ModelCorollaries.Statement.SatoTateLaw₂.hasMean_iff] at *
  refine ((p.add (q.const_mul 2)).sub r).congr fun _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

theorem exists_ex {z w : ℂ} (h : z ≠ w) : ∃ ζ, LanglandsGroupStatements.ex z ζ ≠ LanglandsGroupStatements.ex w ζ := by
  have p : (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 ≠ 0 := fun e => h (Complex.ext (by nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)])
    (by nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)]))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 2 * c * ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) = Real.pi := ⟨Real.pi / (2 * ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2)), by field_simp⟩
  refine ⟨⟨-c * (z.im - w.im), c * (z.re - w.re)⟩, fun e => ?_⟩
  have : LanglandsGroupStatements.ex z ⟨-c * (z.im - w.im), c * (z.re - w.re)⟩ = LanglandsGroupStatements.ex w ⟨-c * (z.im - w.im), c * (z.re - w.re)⟩ * Complex.exp (Real.pi * Complex.I) := by
    simp only [LanglandsGroupStatements.ex, ← Complex.exp_add, ← hc]; congr 1; push_cast; ring
  rw [Complex.exp_pi_mul_I, e] at this
  exact Complex.exp_ne_zero _ (show LanglandsGroupStatements.ex w ⟨-c * (z.im - w.im), c * (z.re - w.re)⟩ = 0 by linear_combination this / 2)

section
variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
  (Λ : LanglandsGroupTheory.Labels N K) (ι : QuaternionForms.WeilReal →ₜ* Z)

theorem core_of (law : St_law Λ) (norm : St_norm Λ) (inf : St_inf Λ ι)
    (group : ∀ (J : Type) [Fintype J] (n : J → ℕ), JointFourthMomentBound n K ∧ LarsenAlternative n ∧ St_haar n K) : St_core Λ := by
  intro J _ n α h
  choose ρ irr cor using h
  choose t σ still cs sq fin using fun i => norm _ (ρ i) (α i) (irr i) (cor i)
  obtain ⟨G, lw, mem⟩ := law J n σ _ fun i => ⟨still i, cs i⟩
  obtain ⟨few, larsen, haar⟩ := group J n
  refine ⟨t, G, fin, lw, fun p q => ?_⟩
  have full : Full n G := by
    refine larsen G lw.1 (few _ G lw (fun i => ?_) fun i j ne => ?_) fun i => ?_
    · simpa only [Fourth, norm_tw] using (p i).1
    · simpa only [Apart, norm_tw] using q ne
    obtain ⟨g, z, ns⟩ := (inf _ (ρ i) _ (irr i) (cor i)).1 (p i).2
    have c : Continuous unitExp := Units.isEmbedding_val₀.continuous_iff.2 Complex.continuous_exp
    refine ⟨fun r j => σ j (atCoset Λ ι g (unitExp (r * z))), ⟨continuous_pi fun j => (σ j).continuous.comp ((atCoset Λ ι g).continuous.comp
      (c.comp (by fun_prop))), fun r s => funext fun j => ?_⟩, fun r => (mem _).2 ⟨_, rfl⟩, ?_⟩
    · have : unitExp ((r + s : ℝ) * z) = unitExp (r * z) * unitExp (s * z) := Units.ext (by simp [unitExp, add_mul, Complex.exp_add])
      simp only [this, map_mul, Pi.mul_apply]
    · rw [scalar_iff_traceNormSq_eq] at ns ⊢
      simpa only [Complex.ofReal_one, one_mul, sq] using ns
  exact ⟨full, haar _ G (fun i => (irr i).1) lw full⟩

variable [GaussianFoundations.Integers.Large L] (h : LanglandsGroupTheory.Equipped L) (a : LanglandsGroupTheory.IsAbsolute N)
include h a

theorem all_of (core : St_core Λ) (mom : IrreducibleTraceMoments Λ) : St_all K := fun forward => by
  refine ⟨fun π normal => ?_, fun J _ π => core J _ _ fun i => (forward.exists_rep Λ h a (π i)).imp fun _ => And.symm, fun π Ad e => ?_⟩
  · obtain ⟨ρ, c, i⟩ := forward.exists_rep Λ h a π
    exact ⟨_, c.isSatoTate ((ModelCorollaries.Statement.lemma42 Λ π ρ c i).1 normal)⟩
  have two (π : CuspFormAnyRank K) : HasMean (fun v => (‖(π.params v).sum‖ : ℂ) ^ (2 * 1)) 1 ∧ HasMean (fun v => (‖(π.params v).sum‖ : ℂ) ^ (2 * 0)) 1 := by
    obtain ⟨ρ, c, i⟩ := forward.exists_rep Λ h a π
    obtain ⟨x, y⟩ := mom _ ρ _ i c
    exact ⟨y 1 1 (by simpa only [pow_one] using x), y 0 1 (by simpa only [pow_zero] using SteinbergRankThree.Full.Input.mean_const 1)⟩
  have := hasMean_comb (two Ad).1 (two π).1 (two π).2
  rw [show (1 : ℂ) + 2 * 1 - 1 = 2 by norm_num] at this
  refine ModelCorollaries.Statement.SatoTateLaw₂.mean_congr this (e.mono fun v e => ?_)
  have k : (‖(Ad.params v).sum‖ : ℂ) ^ 2 = ((‖(π.params v).sum‖ : ℂ) ^ 2 - 1) ^ 2 := by
    rw [e]; norm_cast; exact sq_abs _
  simp only [mul_one, mul_zero, pow_zero, k]; ring

theorem exp_of (i : FiniteCoverTheory.IsInfinite N ι) (inf : St_inf Λ ι) : St_exp K := fun forward named π l hl => by
  obtain ⟨ρ, c, irr⟩ := forward.exists_rep Λ h a π
  obtain ⟨b, e⟩ := named h a i Λ
  replace e g ζ := e _ ρ _ l (c.mono fun _ => And.right) hl g ζ (atCoset Λ ι g (unitExp ζ)) rfl
  rw [inf _ ρ _ irr c]
  simp only [scalar_iff_roots, e, Multiset.forall_mem_map_iff]
  constructor
  · rintro ⟨g, ζ, k⟩
    by_contra! n
    exact k fun z hz w hw => by rw [n _ z hz w hw]
  · rintro ⟨τ, z, hz, w, hw, ne⟩
    obtain ⟨⟨g⟩, rfl⟩ := b.surjective τ
    obtain ⟨ζ, k⟩ := exists_ex ne
    exact ⟨g, ζ, fun x => k (x z hz w hw)⟩
end

end GeneralLinearForms.Link.ST
