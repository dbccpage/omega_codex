import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Relations.Model
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnIndependence.IsotropicStiefelVarieties
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnsAndPeriodBound

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Columns
open Matrix ProP.Family ProP.Count ProP.Count.Relations

variable {U W : Type}

lemma exists_dual_evaluations {k : Type} [Field k] [Finite W] [DecidableEq W] {y : W → U → k}
    (hy : LinearIndependent k y) (s : W) :
    ∃ (F : Finset U) (c : U → k), ∀ t, ∑ u ∈ F, c u * y t u = if t = s then 1 else 0 := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    ((span_flip_eq_top_iff_linearIndependent.2 hy).ge (Submodule.mem_top (x := Pi.single s 1)))
  exact ⟨c.support, c, fun t => by simpa [Finsupp.sum, flip, Pi.single_apply] using congrFun hc t⟩

lemma eq_sum_of_dual {k : Type} [Field k] [Fintype W] [DecidableEq W] {y : W → U → k} {s : W} {F : Finset U}
    {c : U → k} (h : ∀ t, ∑ u ∈ F, c u * y t u = if t = s then 1 else 0) (a : W → k) :
    a s = ∑ u ∈ F, c u * ∑ t, a t * y t u := by
  simp only [Finset.mul_sum, mul_left_comm (c _)]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, h]

lemma linearIndependent_map {k k' : Type} [Field k] [Field k'] [Finite W] {y : W → U → k}
    (hy : LinearIndependent k y) (f : k →+* k') : LinearIndependent k' fun s u => f (y s u) := by
  classical
  have := Fintype.ofFinite W
  refine Fintype.linearIndependent_iff.2 fun a ha s => ?_
  obtain ⟨F, c, h⟩ := exists_dual_evaluations hy s
  rw [eq_sum_of_dual (y := fun s u => f (y s u)) (s := s) (F := F) (c := fun u => f (c u))
    (fun t => by simpa using congrArg f (h t)) a]
  exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (by simpa using congrFun ha u)

def AreAlgebraicallyIndependentOn (o : U → W → ℂ) (K : Finset W) : Prop :=
  ∀ N, LinearIndependent ℂ fun (μ : K → Fin (N + 1)) u => ∏ b : K, o u b ^ (μ b).val

variable {o : U → W → ℂ}

open MvPolynomial in
theorem areAlgebraicallyIndependentOn_of_algebraicIndependent (ho : ∀ u w, IsAlgebraic ℚ (o u w)) {x : W → ℂ} {K : Finset W}
    (hx : x ∈ zariskiClosure o) (hK : AlgebraicIndependent ℚ fun b : K => x b) : AreAlgebraicallyIndependentOn o K := fun N => by
  let L := algebraicClosure ℚ ℂ
  let y (b : K) (u : U) : L := ⟨o u b, mem_algebraicClosure_iff.2 (ho u b)⟩
  have free : AlgebraicIndependent L y := algebraicIndependent_iff.2 fun F hF => by
    have value (z : W → ℂ) : eval z (rename Subtype.val (F.map (algebraMap L ℂ))) = aeval (fun b : K => z b) F := by
      rw [eval_rename, eval_map]
      rfl
    refine hK.algebraicClosure.eq_zero_of_aeval_eq_zero F ((value x).symm.trans (hx _ fun u => ?_))
    have := congrArg ((Algebra.ofId L ℂ).comp (Pi.evalAlgHom L (fun _ => L) u)) hF
    rw [comp_aeval_apply, map_zero] at this
    exact (value _).trans this
  have monomials : LinearIndependent L fun μ : K → Fin (N + 1) =>
      monomial (Finsupp.equivFunOnFinite.symm fun b => (μ b).val) (1 : L) :=
    (basisMonomials K L).linearIndependent.comp _
      (Finsupp.equivFunOnFinite.symm.injective.comp Fin.val_injective.comp_left)
  convert linearIndependent_map (monomials.map_injOn (aeval y).toLinearMap (Function.Injective.injOn free))
    (algebraMap L ℂ) using 1
  ext μ u
  simp [aeval_monomial, y]

lemma exists_transcendenceBasis [Finite W] (x : W → ℂ) :
    ∃ K : Finset W, (AlgebraicIndependent ℚ fun b : K => x b) ∧ ∀ w, x w ∈ hull (x '' K) := by
  obtain ⟨K, hK, maximal⟩ := exists_maximal_of_wellFoundedGT (AlgebraicIndepOn ℚ x)
    ⟨∅, algebraicIndependent_empty_type⟩
  lift K to Finset W using K.toFinite
  refine ⟨K, hK, fun w => ?_⟩
  by_cases h : IsAlgebraic (Algebra.adjoin ℚ (x '' K)) (x w)
  · exact mem_hull.2 (IntermediateField.isAlgebraic_adjoin_iff.2 h)
  · exact subset_hull ⟨w, maximal (hK.insert h) (Set.subset_insert _ _) (Set.mem_insert _ _), rfl⟩

theorem exists_areAlgebraicallyIndependentOn [Finite W] (u : U) (ho : ∀ u w, IsAlgebraic ℚ (o u w)) :
    ∃ K, AreAlgebraicallyIndependentOn o K ∧ ∀ (c : ℂ ≃+* ℂ) (x : W → ℂ), c ∘ x ∈ zariskiClosure o →
      ∃ T : Finset ℂ, T.card ≤ K.card ∧ ∀ w, x w ∈ hull T := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨K, hK, largest⟩ := Set.exists_max_image {K | AreAlgebraicallyIndependentOn o K} Finset.card (Set.toFinite _)
    ⟨∅, areAlgebraicallyIndependentOn_of_algebraicIndependent ho (fun _ h => h u) algebraicIndependent_empty_type⟩
  refine ⟨K, hK, fun c x hx => ?_⟩
  obtain ⟨B, hB, mem⟩ := exists_transcendenceBasis x
  exact ⟨B.image x, Finset.card_image_le.trans (largest B (areAlgebraicallyIndependentOn_of_algebraicIndependent ho hx
    (hB.map' (f := (c : ℂ →+* ℂ).toRatAlgHom) c.injective))), by rwa [Finset.coe_image]⟩

variable {g r n : ℕ} {Ω : Mat g ℂ} {S : Set ℂ} {τ : ℂ ≃+* ℂ} {f : ℕ → Mat (g + g) ℂ}

lemma exists_mul_incl_eq {P : Mat (g + g) ℂ} (hP : IsPartnerEntry Ω P) (R : Summand Ω r) :
    ∃ (h : Mat (g + g) ℂ) (A : Mat r ℂ), HasMultiplier h 1 ∧ P * R.incl = h * R.incl * A := by
  obtain ⟨h, a, hh, ha, rfl⟩ := hP
  have commute : Commute a (R.incl * R.proj) :=
    Commute.span_right (Set.forall_mem_image.2 fun φ hφ => ha φ hφ) _ R.mem_span
  exact ⟨h, R.proj * a * R.incl, hh, by
    simpa only [Matrix.mul_assoc, R.proj_mul_incl, Matrix.mul_one] using congr(h * $commute.eq * R.incl)⟩

theorem exists_parameters {E : Type} [Finite E] {R : E → Summand Ω r} {P : E → Mat (g + g) ℂ}
    (hR : ∀ e, IsIsotropic (R e).incl) (hP : ∀ e, IsPartnerEntry Ω (P e)) (hf : AreFrames S Ω τ n f)
    (source : E → Fin (n + 1)) : ∃ K, AreAlgebraicallyIndependentOn (orbit fun e => (R e).incl) K ∧ ∀ (c : ℂ ≃+* ℂ) (z : E → ℂ),
      ∃ T : Finset ℂ, T.card ≤ K.card ∧ ∀ e, IsOver (hull (S ∪ T))
        (z e • (P e * (((R e).conj c).incl * ((R e).conj c).proj) * (f (source e))⁻¹)) := by
  obtain ⟨K, free, bound⟩ := exists_areAlgebraicallyIndependentOn (o := orbit fun e => (R e).incl) ⟨1, fun _ => .one⟩ fun u w =>
    (IsIntegral.sum (s := .univ) _ fun b _ => (isAlgebraic_intCast (R := ℚ) (u.1 w.1 w.2.1 b)).isIntegral.mul
      ((R w.1).isAlgebraic_incl b w.2.2).isIntegral).isAlgebraic
  refine ⟨K, free, fun c z => ?_⟩
  choose h A hh hA using fun e => exists_mul_incl_eq (hP e) ((R e).conj c)
  choose m model using fun e => exists_isModel hf (source e).is_le ((R e).conj c)
  obtain ⟨T, card, hT⟩ := bound c.symm (entries fun e => h e * ((R e).conj c).incl * (z e • (A e * (m e)⁻¹))) <| by
    have back (e) : ((R e).conj c).incl.map c.symm = (R e).incl := by ext; simp
    have := mul_mul_mem_zariskiClosure (h := fun e => (h e).map c.symm) hR
      (fun e => by simpa using (hh e).map (c.symm : ℂ →+* ℂ)) fun e => (z e • (A e * (m e)⁻¹)).map c.symm
    conv at this => enter [2, 1, e]; rw [← back, ← Matrix.map_mul, ← Matrix.map_mul]
    exact this
  refine ⟨T, card, fun e => ?_⟩
  have left : IsOver (hull T) (h e * ((R e).conj c).incl * (z e • (A e * (m e)⁻¹))) := fun a b => hT (e, a, b)
  rw [← Matrix.mul_assoc, hA]
  simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    nonsing_inv_mul_cancel_left _ _ (model e).isUnit] using
    (left.mono (hull_mono Set.subset_union_right)).mul ((model e).proj.mono (hull_mono Set.subset_union_left))

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Columns
