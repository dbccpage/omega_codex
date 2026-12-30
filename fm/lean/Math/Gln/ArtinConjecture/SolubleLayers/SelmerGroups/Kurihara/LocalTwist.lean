import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
noncomputable section
namespace ArtinSoluble.System
open Iwasawa Expansion IsLocalRing Lines Matrix MatRep
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : LimitField p} {A A' B ι ν : Type} [CommRing A] [CommRing A']
  [CommRing B] [Fintype ν] [DecidableEq ν] {S T : Set (Place p)}
  [IsLocalRing A'] [IsNoetherianRing A'] [IsAdicComplete (maximalIdeal A') A'] [IsLocalRing B] [Algebra A' B]
  [Fintype ι] [DecidableEq ι] {θ : System K.toSubgroup A} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν B} {ℓ : ι → ν → B}

variable (A' E T W Q) in
open MvPowerSeries in
def IsChartDet (r : MvPowerSeries (ι ⊕ ι) B) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : CA.IsCNL A) (_ : Algebra A (MvPowerSeries (ι ⊕ ι) B)) (j : A →+* A') (_ : IsLocalHom j)
    (V : MatRep K.toSubgroup ν (MvPowerSeries (ι ⊕ ι) B)),
    (∀ a, constantCoeff (algebraMap A (MvPowerSeries (ι ⊕ ι) B) a) = algebraMap A' B (j a)) ∧ V.IsRep A T ∧ V.map constantCoeff = W ∧
    (∀ i, V (inK K (Q i).τ) = (1 + X (.inl i) : MvPowerSeries (ι ⊕ ι) B) • (W (inK K (Q i).τ)).map C) ∧
    (∀ i, V (inK K (Q i).φ) = (1 - X (.inr i) : MvPowerSeries (ι ⊕ ι) B) • (W (inK K (Q i).φ)).map C) ∧
    V.selmerDetIdeal A T (T \ E.P) = .span {r}

open MvPowerSeries in
theorem IsChartDet.hasExpansion_aux {r} (h : IsChartDet E A' (S ∪ primes K Q) Q W r) (hl : W.Lined A' E S (S \ E.P) Q ℓ) :
    ∃ u : Bˣ, HasExpansion constantCoeff r (fun i => X (.inl i)) (fun i => X (.inr i))
      fun J => u * W.galVec A' S (S \ E.P) Q ℓ (Charts.sel J) := by
  obtain ⟨A, _, _, _, j, _, V, hF, hρ, hW, hτ, hφ, hr⟩ := h
  have hℓ : ∀ i, IsLineMat (V (inK K (Q i).τ)) (V (inK K (Q i).φ)) (C ∘ ℓ i) (X (.inl i)) (X (.inr i)) := fun i => by
    rw [hτ, hφ, hl.rep.unr _ ⟨_, hl.new.not_mem i, by rw [inK_of_mem (hl.new.deep i).isTau.1.2]; exact (hl.new.deep i).isTau.1.1⟩,
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact isLineMat_deform (hl.line i) _ _
  obtain ⟨M, hM⟩ := exists_isGalMat hl.odd hl.bal hρ hl.new hℓ
  have dj : Disjoint (primes K Q) E.P := Set.disjoint_iUnion_left.2 fun i =>
    ((disjoint_prime hl.bal.level.stable (hl.new.not_mem i)).mono_left (E.P_subset.trans hl.bal.level.pPlaces_subset)).symm
  rw [Set.union_diff_distrib, dj.sdiff_eq_left, hM.selIdeal_eq hl.bal hρ hl.new hℓ] at hr
  obtain ⟨v, rfl⟩ := Fitting.associated_of_span_eq hr
  have hM' := hM.map hl.bal hρ constantCoeff j hF
  simp only [hW, Function.comp_def, constantCoeff_C, constantCoeff_X] at hM'
  obtain ⟨u, hu⟩ := hl.galVec_eq hM'
  refine ⟨Units.map (constantCoeff (σ := ι ⊕ ι) (R := B)).toMonoidHom v * u⁻¹, ?_⟩
  rw [mul_comm]
  convert (HasExpansion.of_eq constantCoeff (c := fun J => M.vec (Charts.sel J)) (M.form_eq _ _)).mul_left v using 2
  rw [hu, GalMat.vec_map]; simp [mul_assoc]

open MvPowerSeries in
theorem IsChartDet.hasExpansion {r} (h : IsChartDet E A' T Q W r) (hT : IsLevel K T) (k0 : S ∪ primes K Q ⊆ T)
    (hl : W.Lined A' E S (S \ E.P) Q ℓ)
    (un : ∀ w ∈ T \ (S ∪ primes K Q), ∃ φ : K.toSubgroup, w.IsFrob K φ ∧ IsUnit (1 - W φ).det) :
    ∃ u : Bˣ, HasExpansion constantCoeff r (fun i => X (.inl i)) (fun i => X (.inr i))
      fun J => u * W.galVec A' S (S \ E.P) Q ℓ (Charts.sel J) := by
  have hS := hl.bal.level
  have t := hl.new
  have h0 : IsLevel K (S ∪ primes K Q) := hS.union (isPrimeSet_iUnion _)
  have hY := hT.toIsPrimeSet.diff h0.stable
  have hPS := E.P_subset.trans hS.pPlaces_subset
  obtain ⟨e1, e3⟩ : S ∪ T \ (S ∪ primes K Q) ∪ primes K Q = T ∧
      (S ∪ T \ (S ∪ primes K Q)) \ E.P = S \ E.P ∪ T \ (S ∪ primes K Q) := by
    clear * - k0 hPS
    generalize primes K Q = Y at *; generalize E.P = P at *
    constructor <;> grind
  obtain ⟨n, v, hv⟩ := hY.exists_reps
  choose φ hφ uφ using fun i => un _ (hv.mem i)
  obtain ⟨u2, hu2⟩ := hl.galVec_union hY.stable hv (fun i => (hv.mem i).2) hφ
  obtain ⟨u3, hu3⟩ := IsUnit.prod_univ_iff.2 uφ
  rw [← e1] at h
  obtain ⟨u4, ex⟩ := h.hasExpansion_aux ⟨hl.odd, Selmer.balanced_xi hl.bal.le (hS.union hY), hl.rep.mono Set.subset_union_left,
    ⟨t.deep, fun i h => h.elim (t.not_mem i) fun h => h.2 (mem_add i), t.inj⟩, hl.line⟩
  exact ⟨u4 * (u2 * u3), by simpa only [e3, hu2, hu3, Units.val_mul, mul_assoc] using ex⟩

theorem Through.kurihara_eq_galVec_of_charts [CA.IsCNL A] [PComplete p A] {f : Iwasawa A (Cl K.toSubgroup S) →+* B} (t : θ.Through S Q f)
    (hl : W.Lined A' E S (S \ E.P) Q ℓ) (Z : Set (Place p))
    (rich : IsRichPrimeClass K fun q => q.w.prime K ⊆ Z ∧ IsUnit (f (θ.euler S q.w q.φ)) ∧ IsUnit (1 - W (inK K q.φ)).det)
    (hθ : ∀ T (k : S ⊆ T), IsLevel K T → T ⊆ S ∪ primes K Q ∪ Z → ∀ F, IsChart Q f k F → IsChartDet E A' T Q W (F (θ.meas T))) :
    ∃ u : Bˣ, ∀ J, θ.kurihara S Q f J = u * W.galVec A' S (S \ E.P) Q ℓ (Charts.sel J) := by
  have h0 : IsLevel K (S ∪ primes K Q) := t.normRel.level.union (isPrimeSet_iUnion _)
  obtain ⟨T, hT, k0, aux, free⟩ := rich.exists_free t.odd t.complex h0
  have k : S ⊆ T := Set.subset_union_left.trans k0
  obtain ⟨u, hu⟩ := (IsUnit.prod_univ_iff.2 t.simple).mul (θ.isUnit_eul f fun w hw φ hφ => by
    obtain ⟨q, q1, q2, q3, -, q4, -⟩ := aux w hw
    rwa [t.normRel.euler_eq (q2 ∘ .inl) q1.isFrob q3 hφ] : IsUnit (f (θ.eul S (T \ (S ∪ primes K Q)))))
  obtain ⟨F, hF⟩ := (free Q t.deep mem_add t.inj).exists_chart f hT k
  obtain ⟨v, ex⟩ := (hθ T k hT (fun w hw => or_iff_not_imp_left.2 fun h => by
      obtain ⟨q, -, -, q3, q4, -⟩ := aux w ⟨hw, h⟩; exact q4 q3) F hF).hasExpansion hT k0 hl fun w hw => by
    obtain ⟨q, q1, -, ⟨g, hg, e⟩, -, -, q4⟩ := aux w hw
    refine ⟨⟨g, hg⟩ * inK K q.φ * ⟨g, hg⟩⁻¹, by rw [← e, inK_of_mem q1.isFrob.1]; exact q1.isFrob.smul hg, ?_⟩
    rwa [map_mul, det_one_sub_mul_comm, ← map_mul, inv_mul_cancel_left]
  have : (fun J => u * θ.kurihara S Q f J) = fun J => v * W.galVec A' S (S \ E.P) Q ℓ (Charts.sel J) := by
    refine form_injective fun x y => ?_
    obtain ⟨s, s1, s2, s3, s4⟩ := exists_ray x y
    have a := t.isKurihara.lead t hT (fun i => k0 (mem_add i)) (k := k) (F := s.comp F) (x := x) (y := y)
      ⟨fun r => (s1 _).trans (hF.const r), fun a => by simp [hF.alg, s2], fun i => by simp [hF.tau, s2, s3],
        fun i => by simp [hF.phi, s2, s3]⟩
    rw [← mul_form, hu]
    exact a.unique (s4 _ _ ex)
  exact ⟨u⁻¹ * v, fun J => by rw [Units.val_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq]; exact congrFun this J⟩

end ArtinSoluble.System
