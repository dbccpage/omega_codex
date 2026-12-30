import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.DiscApproximation

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem mem_cyclotomicSubfield_iff_mem_adjoin (ζ x : ℂ_[p]) :
    x ∈ cyclotomicSubfield p ζ ↔ x ∈ IntermediateField.adjoin ℚ_[p] ({ζ} : Set ℂ_[p]) := by
  rw [cyclotomicSubfield, ← IntermediateField.adjoin_toSubfield ℚ_[p] ({ζ} : Set ℂ_[p])]
  rfl

theorem finiteDimensional_adjoin_primitiveRoot_padic {n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({ζ} : Set ℂ_[p])) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hζint : IsIntegral ℚ_[p] ζ :=
    ⟨X ^ (p ^ n) - 1, monic_X_pow_sub_C _ (pow_ne_zero _ hp0), by simp [hζ.pow_eq_one]⟩
  exact IntermediateField.adjoin.finiteDimensional hζint

theorem isClosed_cyclotomicSubfield₂ {n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    IsClosed (cyclotomicSubfield p ζ : Set ℂ_[p]) := by
  have := finiteDimensional_adjoin_primitiveRoot_padic hζ
  have h := Submodule.closed_of_finiteDimensional
    (IntermediateField.adjoin ℚ_[p] ({ζ} : Set ℂ_[p])).toSubalgebra.toSubmodule
  convert h using 1
  ext x
  exact mem_cyclotomicSubfield_iff_mem_adjoin ζ x

theorem padicLogSeq_mem_subfield (K : Subfield ℂ_[p]) {x : ℂ_[p]} (hx : x ∈ K) (k : ℕ) :
    padicLogSeq x k ∈ K := by
  unfold padicLogSeq
  exact K.mul_mem (K.inv_mem (K.pow_mem (natCast_mem K p) k)) (K.sub_mem (K.pow_mem hx _) K.one_mem)

theorem padicLogLimit_mem (hp : p ≠ 2) {n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n))
    {x : ℂ_[p]} (hx : x ∈ cyclotomicSubfield p ζ) (hx1 : ‖x - 1‖ ≤ (p : ℝ)⁻¹) :
    padicLogLimit p x ∈ cyclotomicSubfield p ζ :=
  (isClosed_cyclotomicSubfield₂ hζ).mem_of_tendsto (tendsto_padicLogSeq hp x hx1)
    (Eventually.of_forall fun k => padicLogSeq_mem_subfield _ hx k)

def cyclotomicAlgHomOfRingHom {ζ : ℂ_[p]} (ι : cyclotomicSubfield p ζ →+* ℂ_[p])
    (hι : ∀ q : ℚ_[p], ι ⟨algebraMap ℚ_[p] ℂ_[p] q,
      Subfield.subset_closure (Or.inl ⟨q, rfl⟩)⟩ = algebraMap ℚ_[p] ℂ_[p] q) :
    IntermediateField.adjoin ℚ_[p] ({ζ} : Set ℂ_[p]) →ₐ[ℚ_[p]] ℂ_[p] where
  toFun x := ι ⟨x, (mem_cyclotomicSubfield_iff_mem_adjoin ζ x).2 x.2⟩
  map_one' := (congrArg ι (Subtype.ext rfl)).trans (map_one ι)
  map_mul' x y := (congrArg ι (Subtype.ext rfl)).trans (map_mul ι _ _)
  map_zero' := (congrArg ι (Subtype.ext rfl)).trans (map_zero ι)
  map_add' x y := (congrArg ι (Subtype.ext rfl)).trans (map_add ι _ _)
  commutes' q := (congrArg ι (Subtype.ext rfl)).trans (hι q)

theorem cyclotomicAlgHomOfRingHom_apply {ζ : ℂ_[p]} (ι : cyclotomicSubfield p ζ →+* ℂ_[p]) (hι) (x : cyclotomicSubfield p ζ) :
    cyclotomicAlgHomOfRingHom ι hι ⟨x, (mem_cyclotomicSubfield_iff_mem_adjoin ζ x).1 x.2⟩ = ι x := rfl

theorem continuous_of_extends_algebraMap_cyclotomic {n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (ι : cyclotomicSubfield p ζ →+* ℂ_[p]) (hι : ∀ q : ℚ_[p], ι ⟨algebraMap ℚ_[p] ℂ_[p] q,
      Subfield.subset_closure (Or.inl ⟨q, rfl⟩)⟩ = algebraMap ℚ_[p] ℂ_[p] q) :
    Continuous ι := by
  have := finiteDimensional_adjoin_primitiveRoot_padic hζ
  have hc : Continuous (cyclotomicAlgHomOfRingHom ι hι) :=
    (cyclotomicAlgHomOfRingHom ι hι).toLinearMap.continuous_of_finiteDimensional
  have he : Continuous fun x : cyclotomicSubfield p ζ =>
      (⟨x, (mem_cyclotomicSubfield_iff_mem_adjoin ζ x).1 x.2⟩ : IntermediateField.adjoin ℚ_[p] ({ζ} : Set ℂ_[p])) :=
    continuous_subtype_val.subtype_mk _
  exact (hc.comp he).congr fun x => rfl

theorem padicLogLimit_ι (hp : p ≠ 2) {n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (ι : cyclotomicSubfield p ζ →+* ℂ_[p]) (hι : ∀ q : ℚ_[p], ι ⟨algebraMap ℚ_[p] ℂ_[p] q,
      Subfield.subset_closure (Or.inl ⟨q, rfl⟩)⟩ = algebraMap ℚ_[p] ℂ_[p] q)
    (x : cyclotomicSubfield p ζ) (hx1 : ‖(x : ℂ_[p]) - 1‖ ≤ (p : ℝ)⁻¹) (hιx : ‖ι x - 1‖ ≤ (p : ℝ)⁻¹) :
    ι ⟨padicLogLimit p x, padicLogLimit_mem hp hζ x.2 hx1⟩ = padicLogLimit p (ι x) := by
  set s : ℕ → cyclotomicSubfield p ζ := fun k => ((p : cyclotomicSubfield p ζ) ^ k)⁻¹ * (x ^ (p ^ k) - 1) with hs
  have hs1 : Tendsto s atTop (𝓝 ⟨padicLogLimit p x, padicLogLimit_mem hp hζ x.2 hx1⟩) := by
    rw [tendsto_subtype_rng]
    refine (tendsto_padicLogSeq hp x hx1).congr fun k => ?_
    simp [hs, padicLogSeq]
  have h1 := ((continuous_of_extends_algebraMap_cyclotomic hζ ι hι).tendsto _).comp hs1
  refine tendsto_nhds_unique h1 ((tendsto_padicLogSeq hp _ hιx).congr fun k => ?_)
  simp [hs, padicLogSeq, map_mul, map_inv₀, map_pow, map_sub, map_one, map_natCast]

theorem fix_ι {n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (ι : cyclotomicSubfield p ζ →+* ℂ_[p]) (hι : ∀ q : ℚ_[p], ι ⟨algebraMap ℚ_[p] ℂ_[p] q,
      Subfield.subset_closure (Or.inl ⟨q, rfl⟩)⟩ = algebraMap ℚ_[p] ℂ_[p] q)
    (τ : padicInertiaSubgroup p) (hτ : τ • ζ = ζ) (a : cyclotomicSubfield p ζ) : τ • ι a = ι a := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set E := IntermediateField.adjoin ℚ_[p] ({ζ} : Set ℂ_[p]) with hE
  have hζE : ζ ∈ E := IntermediateField.mem_adjoin_simple_self _ _
  set σ := cyclotomicAlgHomOfRingHom ι hι
  have h1 : (σ ⟨ζ, hζE⟩) ^ (p ^ n) = 1 := by
    have h2 : (⟨ζ, hζE⟩ : E) ^ (p ^ n) = 1 := Subtype.ext (by simp [hζ.pow_eq_one])
    rw [← map_pow, h2, map_one]
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp0⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
  have hcomp : (galoisPadicAlgHom τ).comp σ = σ :=
    IntermediateField.algHom_ext_of_eq_adjoin ℚ_[p] hE fun x hx => by
      obtain rfl := Set.mem_singleton_iff.1 hx
      show τ • σ ⟨x, hζE⟩ = σ ⟨x, hζE⟩
      rw [← hi, inertia_smul_pow_padicComplex, hτ]
  have := congrArg (fun φ : E →ₐ[ℚ_[p]] ℂ_[p] => φ ⟨a, (mem_cyclotomicSubfield_iff_mem_adjoin ζ a).1 a.2⟩) hcomp
  exact this

def discSubgroup (H' : Subgroup (padicInertiaSubgroup p)) (c : padicInertiaSubgroup p → ℂ_[p])
    (hmul : ∀ σ ∈ H', ∀ τ ∈ H', c (σ * τ) = c σ * c τ) (h1 : c 1 = 1) : Subgroup (padicInertiaSubgroup p) where
  carrier := {σ | σ ∈ H' ∧ ‖c σ - 1‖ ≤ (p : ℝ)⁻¹}
  mul_mem' := by
    rintro σ τ ⟨hσ, h⟩ ⟨hτ, h'⟩
    exact ⟨H'.mul_mem hσ hτ, by rw [hmul _ hσ _ hτ]; exact norm_mul_sub_one_le_inv_prime h h'⟩
  one_mem' := ⟨H'.one_mem, by rw [h1, sub_self, norm_zero]; positivity⟩
  inv_mem' := by
    rintro σ ⟨hσ, h⟩
    refine ⟨H'.inv_mem hσ, ?_⟩
    have e : c σ⁻¹ = (c σ)⁻¹ := by
      have := hmul σ hσ σ⁻¹ (H'.inv_mem hσ)
      rw [mul_inv_cancel, h1] at this
      exact (inv_eq_of_mul_eq_one_right this.symm).symm
    rw [e]; exact norm_inv_sub_one_le_inv_prime h

theorem discSubgroup_open (H' : Subgroup (padicInertiaSubgroup p)) (hH' : IsOpen (H' : Set (padicInertiaSubgroup p)))
    (c : padicInertiaSubgroup p → ℂ_[p]) (hmul : ∀ σ ∈ H', ∀ τ ∈ H', c (σ * τ) = c σ * c τ) (h1 : c 1 = 1)
    (hc : ContinuousOn c H') : IsOpen (discSubgroup H' c hmul h1 : Set (padicInertiaSubgroup p)) := by
  have hb : IsOpen (Metric.closedBall (1 : ℂ_[p]) (p : ℝ)⁻¹) :=
    IsUltrametricDist.isOpen_closedBall _
      (inv_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have h := hc.isOpen_inter_preimage hH' hb
  convert h using 1
  ext σ
  simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
  rfl

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
