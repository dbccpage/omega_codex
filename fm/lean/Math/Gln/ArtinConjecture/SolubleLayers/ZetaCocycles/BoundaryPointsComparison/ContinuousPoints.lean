import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Setting

noncomputable section

namespace ArtinSoluble.Z.ZetaCocycleBoundary

open Filter Topology ArtinSoluble.D IsLocalRing
open PadicHodge (Qp)

section
variable {A R C ι : Type} [CommRing A] [IsLocalRing A]

def Cont [Norm R] (y : A → R) : Prop := ∀ r > 0, ∃ m : ℕ, ∀ a ∈ maximalIdeal A ^ m, ‖y a‖ ≤ r

theorem cont_of_bounded [IsNoetherianRing A] [NormedCommRing R] (x : A →+* R) {M : ℝ} (b : ∀ a, ‖x a‖ ≤ M)
    (h : maximalIdeal A ≤ Ideal.span {a | Tendsto (fun n : ℕ => x a ^ n) atTop (𝓝 0)}) : Cont x := fun r hr => by
  obtain ⟨s, hs, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A)
    {a | Tendsto (fun n : ℕ => x a ^ n) atTop (𝓝 0)}).1 (IsNoetherian.noetherian _)
  have t := tendsto_finsetSum Finset.univ fun (a : s) _ => (hs a.2).norm.const_mul M
  obtain ⟨n, hn⟩ := (t.eventually_le_const (u := r) (by simpa)).exists
  refine (Ideal.exists_pow_le_of_le_radical_of_fg (J := .span (.range fun a : s => a.1 ^ n)) (h.trans (e.trans_le
    (Ideal.span_le.2 fun a ha => ⟨n, Ideal.subset_span ⟨⟨a, ha⟩, rfl⟩⟩))) (IsNoetherian.noetherian _)).imp fun m le a ha => ?_
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (le ha)
  simp only [map_sum, map_mul, map_pow]
  exact (norm_sum_le_of_le _ fun a _ => norm_mul_le_of_le (b _) le_rfl).trans hn

open scoped Matrix.Norms.Operator
variable [NormedField C] [CommRing R] [Algebra C R] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι C R)

abbrev basisNorm : NormedCommRing R := .induced R (Matrix ι ι C) (Algebra.leftMulMatrix b) (Algebra.leftMulMatrix_injective b)

abbrev basisNormAlg : letI := basisNorm b; NormedAlgebra C R := .induced C R (Matrix ι ι C) (Algebra.leftMulMatrix b)
end

variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Fam D}

theorem isIntegral_of_norm_le {z : Qp p} (h : ‖z‖ ≤ 1) : IsIntegral ℤ_[p] z := by
  have m := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) z)
  obtain ⟨P, e, -, hP⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap ℤ_[p] ℚ_[p])
    ((Polynomial.lifts_iff_coeff_lifts (minpoly ℚ_[p] z)).2 fun n => ⟨⟨_, (spectralValue_le_one_iff m).1 h n⟩, rfl⟩) m
  exact ⟨P, hP, by rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ_[p], e, minpoly.aeval]⟩

theorem isUnit_of_inv {S k : Type} [CommRing S] [Field k] [Algebra S k] (inj : Function.Injective (algebraMap S k)) {a : S}
    (h : algebraMap S k a ≠ 0) (i : IsIntegral S (algebraMap S k a)⁻¹) : IsUnit a :=
  (RingHom.IsIntegral.isLocalHom (f := algebraMap S (integralClosure S k)) integralClosure.isIntegral
    fun _ _ e => inj (congrArg Subtype.val e)).1 a (isUnit_iff_exists_inv.2 ⟨⟨_, i⟩, Subtype.ext (mul_inv_cancel₀ h)⟩)

theorem norm_pt_lt (x : Y.Pt) {a} (ha : a ∈ maximalIdeal Y.𝕋) : ‖x a‖ < 1 := by
  by_contra! h
  obtain ⟨E, -, e⟩ := Y.O_range
  let S := x.toRingHom.range
  have i : IsIntegral S (x a)⁻¹ := (isIntegral_of_norm_le (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h)).map_of_comp_eq
    ((algebraMap ℤ_[p] (Qp p)).codRestrict S fun z =>
      (e.ge ⟨E.algebraMap_mem z, (norm_algebraMap' (Qp p) (z : ℚ_[p])).trans_le z.2⟩).elim fun o k => ⟨_, (x.commutes o).trans k⟩)
    (.id _) rfl (a := (x a)⁻¹)
  have u : IsUnit (x.toRingHom.rangeRestrict a) :=
    isUnit_of_inv (k := Qp p) Subtype.val_injective (norm_pos_iff.1 (one_pos.trans_le h)) i
  have := IsLocalHom.of_surjective _ x.toRingHom.rangeRestrict_surjective
  exact ha (isUnit_of_map_unit x.toRingHom.rangeRestrict _ u)

theorem norm_O (o : Y.O) : ‖algebraMap _ (Qp p) o‖ ≤ 1 := Y.O_range.elim fun _ e => (e.2.le ⟨o, rfl⟩).2

theorem x₀_sub (a : Y.𝕋) : Y.x₀ (a - algebraMap Y.O _ (Y.origin a)) = 0 := by rw [map_sub, AlgHom.commutes]; exact sub_self _

theorem norm_pt_le (x : Y.Pt) (a) : ‖x a‖ ≤ 1 := by
  rw [← sub_add_cancel a (algebraMap Y.O _ (Y.origin a)), map_add, x.commutes]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_pt_lt x fun u => (u.map Y.x₀).ne_zero (x₀_sub a)).le (norm_O _))

theorem cont_pt (x : Y.Pt) : Cont x := cont_of_bounded x.toRingHom (norm_pt_le x) fun _ ha =>
  Ideal.subset_span (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_pt_lt x ha))

theorem cont_jet {C R : Type} [NormedField C] [NormedAlgebra (Qp p) C] [NormedCommRing R] [NormedAlgebra C R] (J : Y.Jet)
    (f : J.A →+* R) (hO : ∀ a : Y.O, f.comp J.x (algebraMap _ _ a) = algebraMap C R (algebraMap (Qp p) _ (algebraMap _ _ a))) :
    Cont (f.comp J.x) := by
  have : IsArtinianRing J.A := .of_finite (Qp p) _
  have nil : ∀ a, Y.x₀ a = 0 → IsNilpotent (f.comp J.x a) := fun a h =>
    (Ring.KrullDimLE.isNilpotent_iff_mem_nonunits.2 fun u => (IsUnit.map J.r u).ne_zero ((J.r_x a).trans h)).map f
  generalize f.comp J.x = x at *
  obtain ⟨k, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (RingHom.ker Y.x₀))
  have b : ∀ (n : ℕ) r, (∀ a ∈ RingHom.ker Y.x₀ ^ n, x a * r = 0) → ∃ M, ∀ a, ‖x a * r‖ ≤ M := fun n => by
    induction n with
    | zero => exact fun r h => ⟨0, by simpa using h⟩
    | succ n ih =>
      intro r h
      choose M hM using fun i => ih (x (s i) * r) fun a ha => by
        rw [← mul_assoc, ← map_mul]; exact h _ (Ideal.mul_mem_mul ha (hs.le (Ideal.subset_span ⟨i, rfl⟩)))
      refine ⟨∑ i, M i + ‖r‖, fun a => ?_⟩
      obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hs.ge (x₀_sub a))
      rw [← eq_sub_iff_add_eq.1 e]
      simp only [map_add, map_sum, map_mul, add_mul, Finset.sum_mul, mul_assoc, hO, ← Algebra.smul_def]
      refine norm_add_le_of_le (norm_sum_le_of_le _ fun i _ => hM i _) ?_
      rw [norm_smul, norm_algebraMap']; exact mul_le_of_le_one_left (norm_nonneg _) (norm_O _)
  obtain ⟨n, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := RingHom.ker Y.x₀) (J := RingHom.ker x)
    (fun a ha => (nil a ha).imp fun n h => (map_pow x a n).trans h) (IsNoetherian.noetherian _)
  obtain ⟨M, hM⟩ := b n 1 fun a ha => (mul_one _).trans (le ha)
  refine cont_of_bounded x (M := M) (by simpa using hM) fun a ha => ?_
  rw [← sub_add_cancel a (algebraMap Y.O _ (Y.origin a))]
  refine add_mem (Ideal.subset_span (nil _ (x₀_sub a)).isTopologicallyNilpotent) (Ideal.subset_span ?_)
  rw [Set.mem_setOf, hO]
  exact (IsTopologicallyNilpotent.map (continuous_algebraMap (Qp p) C)
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_pt_lt Y.x₀ ha))).map (continuous_algebraMap C R)

end ArtinSoluble.Z.ZetaCocycleBoundary
