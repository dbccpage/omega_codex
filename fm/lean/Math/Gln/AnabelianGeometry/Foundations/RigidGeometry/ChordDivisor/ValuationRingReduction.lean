import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.SeriesMap
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ResiduesIntegral
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.ChartFixed
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section U2MC3
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem norm_tsum_eq_one_of_unit_constant_term [IsUltrametricDist B] [CompleteSpace B] {g : ℕ → B} (hg : ∀ n, ‖g n‖ ≤ 1) (h0 : ‖g 0‖ = 1)
    {z : B} (hz : ‖z‖ < 1) : ‖∑' n : ℕ, g n * z ^ n‖ = 1 := by
  have hsum : Summable fun n : ℕ => g n * z ^ n :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hz) fun n => by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hg n)
  rw [hsum.tsum_eq_zero_add]
  have ht : ‖∑' n : ℕ, g (n + 1) * z ^ (n + 1)‖ ≤ ‖z‖ :=
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n => by
      rw [norm_mul, norm_pow, pow_succ]
      calc ‖g (n + 1)‖ * (‖z‖ ^ n * ‖z‖) ≤ 1 * (1 * ‖z‖) := by
            gcongr
            · exact hg _
            · exact pow_le_one₀ (norm_nonneg _) hz.le
        _ = ‖z‖ := by ring
  rw [pow_zero, mul_one, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h0]; exact (ht.trans_lt hz).ne'), h0]
  exact max_eq_left (ht.trans hz.le)

theorem valuation_eq_one_of_value_ne_zero₃ {K L : Type} [Field K] [Field L] [Algebra K L] (Q : HPlace K L) {f : L} {c : K} (h : Val Q f c)
    (hc : c ≠ 0) : Q.1.valuation f = 1 := by
  have h1 : Q.1.valuation (algebraMap K L c) = 1 := LtL_E2_A.cst_one Q hc
  have hv : Q.1.valuation (f - algebraMap K L c) < 1 := h
  have : f = algebraMap K L c + (f - algebraMap K L c) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left, h1]
  rw [h1]; exact hv

theorem norm_rd_le_one_and_eq_one (U : TiltedModelCover X Y) {c : ℂ_[l]} (hc : IsAlgebraic ℚ_[l] c) (h1 : ‖c‖ ≤ 1) :
    ‖U.rd c‖ ≤ 1 ∧ (‖c‖ = 1 → ‖U.rd c‖ = 1) := by
  obtain ⟨w, rfl⟩ := (b.ok.2.2.2 c).2 hc
  have hw : w ∈ b.O := (b.ok.2.2.1 w).2 h1
  have e1 := U.xt.2.1 ⟨w, hw⟩
  simp only at e1
  rw [e1]
  have hT := Y.tt.1
  have hd := (hT.ul.2.2.2.2 ⟨w, hw⟩).1
  have hn := (hT.iv.1 (algebraMap κ B (b.r ⟨w, hw⟩))).1
  simp only at hd
  rw [← hn]
  constructor
  · have : Y.sh (algebraMap κ B (b.r ⟨w, hw⟩)) = b.j w + (Y.sh (algebraMap κ B (b.r ⟨w, hw⟩)) - b.j w) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 hd.le)
  · intro h
    have hd' : ‖b.j w - Y.sh (algebraMap κ B (b.r ⟨w, hw⟩))‖ < 1 := by rw [norm_sub_rev]; exact hd
    exact norm_eq_one_of_close_to_unit hd' h

open Polynomial in
theorem isIntegral_red_adjoin (i : Fin M.n) {c : F} (hcV : c ∈ M.V i) {a : F}
    (ha : IsIntegral (Subring.closure (insert c (algebraMap Ω F '' (b.O : Set Ω)))) a) (haV : a ∈ M.V i) :
    IsIntegral (Algebra.adjoin κ {M.red i c}) (M.red i a) := by
  let S : Subring F :=
    { carrier := {z | z ∈ M.V i ∧ M.red i z ∈ Algebra.adjoin κ {M.red i c}}
      mul_mem' := fun {x y} hx hy => ⟨(M.V i).mul_mem _ _ hx.1 hy.1,
        by rw [gaussModel_red_mul₃ M i hx.1 hy.1]; exact Subalgebra.mul_mem _ hx.2 hy.2⟩
      one_mem' := ⟨(M.V i).one_mem, by
        rw [reduction_eq_residueMap M i (M.V i).one_mem]; rw [show (⟨1, _⟩ : M.V i) = 1 from rfl, map_one]
        exact Subalgebra.one_mem _⟩
      add_mem' := fun {x y} hx hy => ⟨(M.V i).add_mem _ _ hx.1 hy.1,
        by rw [gaussModel_red_add₂ M i hx.1 hy.1]; exact Subalgebra.add_mem _ hx.2 hy.2⟩
      zero_mem' := ⟨(M.V i).zero_mem, by rw [red_zero_eq_zero₂]; exact Subalgebra.zero_mem _⟩
      neg_mem' := fun {x} hx => ⟨(M.V i).neg_mem _ hx.1, by
        have h1 := gaussModel_red_add₂ M i hx.1 ((M.V i).neg_mem _ hx.1)
        rw [add_neg_cancel, red_zero_eq_zero₂] at h1
        rw [eq_neg_of_add_eq_zero_right h1.symm]; exact Subalgebra.neg_mem _ hx.2⟩ }
  have hTS : Subring.closure (insert c (algebraMap Ω F '' (b.O : Set Ω))) ≤ S := by
    refine Subring.closure_le.2 ?_
    rintro z (rfl | ⟨c', hc', rfl⟩)
    · exact ⟨hcV, Algebra.self_mem_adjoin_singleton κ _⟩
    · refine ⟨(algebraMap_mem_valuationRing_iff M i).2 hc', ?_⟩
      rw [reduction_eq_residueMap M i ((algebraMap_mem_valuationRing_iff M i).2 hc'), (M.rd i).2.2.2 ⟨c', hc'⟩]
      exact Subalgebra.algebraMap_mem _ _
  obtain ⟨p, hpm, hpa⟩ := ha
  have hl : p.map (algebraMap _ F) ∈ Polynomial.lifts (M.V i).subtype := by
    refine (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ?_
    rw [coeff_map]
    exact ⟨⟨_, (hTS (p.coeff n).2).1⟩, rfl⟩
  obtain ⟨p₁, hp₁, -, hp₁m⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hpm.map _)
  have h0 : p₁.eval ⟨a, haV⟩ = 0 := by
    apply Subtype.ext
    have : ((M.V i).subtype (p₁.eval ⟨a, haV⟩)) = (p₁.map (M.V i).subtype).eval a := by
      rw [eval_map, ← eval₂_hom]; rfl
    rw [show ((p₁.eval ⟨a, haV⟩ : M.V i) : F) = (M.V i).subtype (p₁.eval ⟨a, haV⟩) from rfl, this, hp₁,
      eval_map]
    exact hpa
  rw [reduction_eq_residueMap M i haV]
  refine isIntegral_of_monic_coeff_mem_range₂ (p := p₁.map (M.R i)) (hp₁m.map _) (fun n => ?_) ?_
  · rw [coeff_map]
    have hmem : ((p₁.coeff n : M.V i) : F) ∈ S := by
      have : ((p₁.coeff n : M.V i) : F) = (p.map (algebraMap _ F)).coeff n := by
        rw [← hp₁, coeff_map]; rfl
      rw [this, coeff_map]; exact hTS (p.coeff n).2
    have h2 := hmem.2
    rw [reduction_eq_residueMap M i hmem.1] at h2
    exact ⟨⟨_, h2⟩, rfl⟩
  · rw [eval_map, eval₂_hom, h0, map_zero]

open Polynomial in
theorem red_mem_valuationSubring_of_isIntegral (i : Fin M.n) (W : ValuationSubring (M.Fb i)) (hWk : ∀ c : κ, algebraMap κ (M.Fb i) c ∈ W)
    {c : F} (hcV : c ∈ M.V i) (hcW : M.red i c ∈ W) {a : F}
    (ha : IsIntegral (Subring.closure (insert c (algebraMap Ω F '' (b.O : Set Ω)))) a) (haV : a ∈ M.V i) :
    M.red i a ∈ W := by
  let S : Subring F :=
    { carrier := {z | z ∈ M.V i ∧ M.red i z ∈ W}
      mul_mem' := fun {x y} hx hy => ⟨(M.V i).mul_mem _ _ hx.1 hy.1,
        by rw [gaussModel_red_mul₃ M i hx.1 hy.1]; exact W.mul_mem _ _ hx.2 hy.2⟩
      one_mem' := ⟨(M.V i).one_mem, by
        rw [reduction_eq_residueMap M i (M.V i).one_mem]; rw [show (⟨1, _⟩ : M.V i) = 1 from rfl, map_one]
        exact W.one_mem⟩
      add_mem' := fun {x y} hx hy => ⟨(M.V i).add_mem _ _ hx.1 hy.1,
        by rw [gaussModel_red_add₂ M i hx.1 hy.1]; exact W.add_mem _ _ hx.2 hy.2⟩
      zero_mem' := ⟨(M.V i).zero_mem, by rw [red_zero_eq_zero₂]; exact W.zero_mem⟩
      neg_mem' := fun {x} hx => ⟨(M.V i).neg_mem _ hx.1, by
        have h1 := gaussModel_red_add₂ M i hx.1 ((M.V i).neg_mem _ hx.1)
        rw [add_neg_cancel, red_zero_eq_zero₂] at h1
        rw [eq_neg_of_add_eq_zero_right h1.symm]; exact W.neg_mem _ hx.2⟩ }
  have hTS : Subring.closure (insert c (algebraMap Ω F '' (b.O : Set Ω))) ≤ S := by
    refine Subring.closure_le.2 ?_
    rintro z (rfl | ⟨c', hc', rfl⟩)
    · exact ⟨hcV, hcW⟩
    · refine ⟨(algebraMap_mem_valuationRing_iff M i).2 hc', ?_⟩
      rw [reduction_eq_residueMap M i ((algebraMap_mem_valuationRing_iff M i).2 hc'), (M.rd i).2.2.2 ⟨c', hc'⟩]
      exact hWk _
  obtain ⟨p, hpm, hpa⟩ := ha
  have hl : p.map (algebraMap _ F) ∈ Polynomial.lifts (M.V i).subtype := by
    refine (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ?_
    rw [coeff_map]
    exact ⟨⟨_, (hTS (p.coeff n).2).1⟩, rfl⟩
  obtain ⟨p₁, hp₁, -, hp₁m⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hpm.map _)
  have h0 : p₁.eval ⟨a, haV⟩ = 0 := by
    apply Subtype.ext
    have : ((M.V i).subtype (p₁.eval ⟨a, haV⟩)) = (p₁.map (M.V i).subtype).eval a := by
      rw [eval_map, ← eval₂_hom]; rfl
    rw [show ((p₁.eval ⟨a, haV⟩ : M.V i) : F) = (M.V i).subtype (p₁.eval ⟨a, haV⟩) from rfl, this, hp₁,
      eval_map]
    exact hpa
  have hint : IsIntegral W (M.red i a) := by
    rw [reduction_eq_residueMap M i haV]
    refine isIntegral_of_monic_coeff_mem_range₂ (p := p₁.map (M.R i)) (hp₁m.map _) (fun n => ?_) ?_
    · rw [coeff_map]
      have hmem : ((p₁.coeff n : M.V i) : F) ∈ S := by
        have : ((p₁.coeff n : M.V i) : F) = (p.map (algebraMap _ F)).coeff n := by
          rw [← hp₁, coeff_map]; rfl
        rw [this, coeff_map]; exact hTS (p.coeff n).2
      have h2 := hmem.2
      rw [reduction_eq_residueMap M i hmem.1] at h2
      exact ⟨⟨_, h2⟩, rfl⟩
    · rw [eval_map, eval₂_hom, h0, map_zero]
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := M.Fb i)).1 hint
  rw [← hy]; exact y.2

theorem red_mem_of_integralOverChart (w : M.SpecialFibrePlace) {a : F} (ha : a ∈ IntegralOverChart b (M.ch w)) : M.red w.1 a ∈ w.2.1 := by
  have hchI : M.ch w ∈ IntegralOverChart b (M.ch w) := isIntegral_algebraMap (R := Subring.closure (insert (M.ch w)
    (algebraMap Ω F '' (b.O : Set Ω)))) (A := F) (x := ⟨_, Subring.subset_closure (Set.mem_insert _ _)⟩)
  have hchV := mem_V_of_mem_integralOverChart M w w.1 _ hchI
  have haV := mem_V_of_mem_integralOverChart M w w.1 _ ha
  refine red_mem_valuationSubring_of_isIntegral w.1 w.2.1 w.2.2.1 hchV ?_ ha haV
  unfold GaussModel.ch at hchV ⊢
  split_ifs with h
  · exact h
  · have htV : M.t ∈ M.V w.1 := coordinate_mem_valuationRing M w.1
    have hm := gaussModel_red_mul₃ M w.1 htV hchV
    rw [if_neg h] at hm
    rw [mul_inv_cancel₀ (fun h0 => by
      rw [h0, red_zero_eq_zero₂] at h; exact h w.2.1.zero_mem), reduction_eq_residueMap M w.1 (M.V w.1).one_mem,
      show (⟨1, _⟩ : M.V w.1) = 1 from rfl, map_one] at hm
    have hinv : M.red w.1 M.t⁻¹ = (M.red w.1 M.t)⁻¹ := (eq_inv_of_mul_eq_one_right hm.symm)
    rw [hinv]
    exact (w.2.1.mem_or_inv_mem (M.red w.1 M.t)).resolve_left h
end U2MC3
end PadicSections.G.LocalCurveModels
