import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.LiftReduction
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.FiniteOverRationalField
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Multiplication
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.UniquePointOverDisc
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace IntegralClosureFiniteness
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_generators_integralClosure {Ω F : Type} [Field Ω] [CharZero Ω] [Field F] [Algebra Ω F] (hF : PadicSections.B.IsFunField Ω F) (u : F)
    (hu : Transcendental Ω u) : ∃ (n : ℕ) (y : Fin n → F), (∀ i, IsIntegral (Algebra.adjoin Ω {u}) (y i)) ∧
      ∀ x : F, IsIntegral (Algebra.adjoin Ω {u}) x → ∃ Q : Fin n → Polynomial Ω, x = ∑ i, Polynomial.aeval u (Q i) * y i := by
  have : FiniteDimensional (IntermediateField.adjoin Ω ({u} : Set F)) F := PadicSections.Y.Fin_fd hF hu
  let e := Polynomial.algEquivOfTranscendental Ω u hu
  have : IsIntegrallyClosed (Algebra.adjoin Ω {u}) := IsIntegrallyClosed.of_equiv e.toRingEquiv
  have : IsNoetherianRing (Algebra.adjoin Ω {u}) := isNoetherianRing_of_ringEquiv _ e.toRingEquiv
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  have : CharZero (IntermediateField.adjoin Ω ({u} : Set F)) :=
    charZero_of_injective_algebraMap (algebraMap Ω (IntermediateField.adjoin Ω ({u} : Set F))).injective
  have hfin := IsIntegralClosure.finite (Algebra.adjoin Ω {u}) (IntermediateField.adjoin Ω ({u} : Set F)) F
    (integralClosure (Algebra.adjoin Ω {u}) F)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Algebra.adjoin Ω {u}) (M := integralClosure (Algebra.adjoin Ω {u}) F)
  refine ⟨n, fun i => (s i : F), fun i => (s i).2, fun x hx => ?_⟩
  have hmem : (⟨x, hx⟩ : integralClosure (Algebra.adjoin Ω {u}) F) ∈ Submodule.span (Algebra.adjoin Ω {u}) (Set.range s) := by
    rw [hs]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
  refine ⟨fun i => e.symm (c i), ?_⟩
  have h2 := congrArg Subtype.val hc
  rw [show x = ((∑ i, c i • s i : integralClosure (Algebra.adjoin Ω {u}) F) : F) from h2.symm]
  simp only [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : (Polynomial.aeval u (e.symm (c i)) : F) = (c i : F) := by
    have h4 : ((e (e.symm (c i)) : Algebra.adjoin Ω {u}) : F) = (c i : F) := by rw [e.apply_symm_apply]
    rw [← h4]
    simp only [e, Polynomial.algEquivOfTranscendental_apply, Polynomial.aeval_subalgebra_coe]
  rw [h3]
  rfl

section H
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem int_mono {S T : Subring F} (h : S ≤ T) {x : F} (hx : IsIntegral S x) : IsIntegral T x := by
  letI : Algebra S T := (Subring.inclusion h).toAlgebra
  haveI : IsScalarTower S T F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top

theorem adj_mem {u : F} {P : ValuationSubring F} (hc : ∀ c : Ω, algebraMap Ω F c ∈ P) (hu : u ∈ P) {x : F}
    (hx : x ∈ Algebra.adjoin Ω {u}) : x ∈ P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨q, rfl⟩ := hx
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_eq_sum_range]
  exact sum_mem fun k _ => by rw [Algebra.smul_def]; exact mul_mem (hc _) (pow_mem hu _)

theorem reg_of_int {u : F} {x : F} (hx : IsIntegral (Algebra.adjoin Ω {u}) x) (P : HPlace Ω F) (hu : u ∈ P.1) :
    x ∈ P.1 := by
  have hle : (Algebra.adjoin Ω {u}).toSubring ≤ P.1.toSubring := fun y hy => adj_mem P.2.1 hu hy
  have h1 : IsIntegral (Algebra.adjoin Ω {u}).toSubring x := hx
  have h2 := int_mono hle h1
  have h3 : IsIntegral P.1 x := h2
  have hI : P.1.valuation.Integers P.1 := ⟨Subtype.val_injective, fun x => P.1.valuation_le_one x,
    fun r hr => ⟨⟨r, (P.1.valuation_le_one_iff r).1 hr⟩, rfl⟩⟩
  exact (P.1.valuation_le_one_iff x).1 (hI.isIntegral_iff_v_le_one.1 h3)

theorem isIntegral_adjoin_of_mem_It {u a : F} (ha : a ∈ IntegralOverChart b u) : IsIntegral (Algebra.adjoin Ω {u}) a := by
  have hle : Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω))) ≤ (Algebra.adjoin Ω {u}).toSubring := by
    rw [Subring.closure_le]
    rintro y (rfl | ⟨c, -, rfl⟩)
    · exact Algebra.self_mem_adjoin_singleton Ω y
    · exact Subalgebra.algebraMap_mem _ c
  exact int_mono hle ha

theorem norm_lt_of_r {c : b.O} (hc : b.r c = 0) : ‖b.j c.1‖ < 1 := by
  have h1 : ‖b.j c.1‖ ≤ 1 := (b.ok.2.2.1 c.1).1 c.2
  rcases lt_or_eq_of_le h1 with h | h
  · exact h
  · exfalso
    have hc0 : c.1 ≠ 0 := fun h0 => by rw [h0, map_zero, norm_zero] at h; exact zero_ne_one h
    have hi : c.1⁻¹ ∈ b.O := (b.ok.2.2.1 _).2 (by rw [map_inv₀, norm_inv, h, inv_one])
    have : (⟨c.1⁻¹, hi⟩ : b.O) * c = 1 := Subtype.ext (inv_mul_cancel₀ hc0)
    have h2 := congrArg b.r this
    rw [map_mul, hc, mul_zero, map_one] at h2
    exact zero_ne_one h2

theorem mem_O_of_norm {c : Ω} (h : ‖b.j c‖ ≤ 1) : c ∈ b.O := (b.ok.2.2.1 c).2 h

theorem coeff_pow_le (P : Polynomial b.O) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hP : ∀ k, ‖b.j (P.coeff k).1‖ ≤ ρ) : ∀ m k, ‖b.j ((P ^ m).coeff k).1‖ ≤ ρ ^ m := by
  have := (ul_padicComplex l).1
  intro m
  induction m with
  | zero =>
    intro k
    rw [pow_zero, pow_zero, Polynomial.coeff_one]
    split_ifs
    · simp
    · simp
  | succ m ih =>
    intro k
    rw [pow_succ, Polynomial.coeff_mul]
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, map_sum, map_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg h0 _) fun x _ => ?_
    rw [norm_mul, pow_succ]
    exact mul_le_mul (ih _) (hP _) (norm_nonneg _) (pow_nonneg h0 _)
end H

section S
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem scale (h1 : M1) (M : GaussModel b F) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) {y : F}
    (hy : IsIntegral (Algebra.adjoin Ω {u}) y) : ∃ c : Ω, c ≠ 0 ∧ algebraMap Ω F c * y ∈ IntegralOverChart b u := by
  have hM := h1 l Ω κ F b M u hu
  have hIt : ∀ a, a ∈ IntegralOverChart b u ↔ M.IsIntegralOnAllComponents a ∧ ∀ P : HPlace Ω F, u ∈ P.1 → a ∈ P.1 := hM.1
  by_cases hy0 : y = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [hy0, mul_zero, hIt]
    exact ⟨fun i => (M.V i).zero_mem, fun P _ => P.1.zero_mem⟩
  have hc := fun i => hM.2.1 i y hy0
  choose cc hcc using hc
  have hcc0 : ∀ i, cc i ≠ 0 := fun i h => by
    have := hcc i
    rw [h, map_zero, zero_mul, map_zero] at this
    exact zero_ne_one this
  by_cases hn : Nonempty (Fin M.n)
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ (fun i => ‖b.j (cc i)‖) (Finset.univ_nonempty_iff.2 hn)
    refine ⟨cc i0, hcc0 i0, (hIt _).2 ⟨fun i => ?_, fun P hP => mul_mem (P.2.1 _) (reg_of_int hy P hP)⟩⟩
    have he : algebraMap Ω F (cc i0) * y = algebraMap Ω F (cc i0 / cc i) * (algebraMap Ω F (cc i) * y) := by
      rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ (hcc0 i)]
    rw [he]
    refine mul_mem ((LtL_D1_PtA.const_mem).2 (mem_O_of_norm ?_)) (((M.V i).valuation_le_one_iff _).1 (le_of_eq (hcc i)))
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (hi0 i (Finset.mem_univ _)) (norm_nonneg _)
  · refine ⟨1, one_ne_zero, (hIt _).2 ⟨fun i => absurd ⟨i⟩ hn, fun P hP => ?_⟩⟩
    rw [map_one, one_mul]
    exact reg_of_int hy P hP

theorem clear (T : Finset Ω) : ∃ la : Ω, la ≠ 0 ∧ la ∈ b.O ∧ ∀ c ∈ T, la * c ∈ b.O := by
  by_cases h : ∀ c ∈ T, c ∈ b.O
  · exact ⟨1, one_ne_zero, b.O.one_mem, fun c hc => by rw [one_mul]; exact h c hc⟩
  push_neg at h
  obtain ⟨c0, hc0T, hc0⟩ := h
  obtain ⟨cm, hcmT, hcm⟩ := Finset.exists_max_image T (fun c => ‖b.j c‖) ⟨c0, hc0T⟩
  have h1 : 1 < ‖b.j c0‖ := by
    by_contra hh
    push_neg at hh
    exact hc0 (mem_O_of_norm hh)
  have h2 : 1 < ‖b.j cm‖ := lt_of_lt_of_le h1 (hcm c0 hc0T)
  have hcm0 : cm ≠ 0 := fun h => by rw [h, map_zero, norm_zero] at h2; linarith
  refine ⟨cm⁻¹, inv_ne_zero hcm0, mem_O_of_norm ?_, fun c hc => mem_O_of_norm ?_⟩
  · rw [map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ h2.le
  · rw [map_mul, map_inv₀, norm_mul, norm_inv, inv_mul_le_iff₀ (by linarith)]
    linarith [hcm c hc]
end S

end IntegralClosureFiniteness

theorem integralClosureFinitelyGenerated_holds (h1 : M1) : IntegralClosureFinitelyGenerated := by
  intro l _ Ω κ F _ _ _ _ b M u hu
  haveI : CharZero Ω := b.j.charZero
  have htr : Transcendental Ω u := by
    rcases hu with rfl | rfl
    · exact M.ff.2.1
    · exact fun h => M.ff.2.1 (IsAlgebraic.inv_iff.1 h)
  obtain ⟨n, y', hy'I, hy'S⟩ := IntegralClosureFiniteness.exists_generators_integralClosure M.ff.1 u htr
  choose lam hlam0 hlamI using fun i => IntegralClosureFiniteness.scale h1 M hu (hy'I i)
  obtain ⟨N, e, heI, hd, -⟩ := (h1 l Ω κ F b M u hu).2.2
  let R0 : Subring F := (Polynomial.eval₂RingHom (ArtinSchreierPicard.up b.O) u).range
  let z : Fin (N + n) → F := Fin.append e (fun i => algebraMap Ω F (lam i) * y' i)
  have hzI : ∀ s, z s ∈ IntegralOverChart b u := Fin.addCases (fun s => by simp [z, heI s]) (fun i => by simp [z, hlamI i])
  refine ⟨N + n, z, hzI, fun a ha => ?_⟩
  let S : Submodule R0 F := Submodule.span R0 (Set.range z)
  have hR0c : ∀ c (hc : c ∈ b.O), algebraMap Ω F c ∈ R0 := fun c hc =>
    ⟨Polynomial.C ⟨c, hc⟩, by simp [ArtinSchreierPicard.up]⟩
  have hR0u : u ∈ R0 := ⟨Polynomial.X, by simp⟩
  have hR0p : ∀ q : Polynomial b.O, Polynomial.eval₂ (ArtinSchreierPicard.up b.O) u q ∈ R0 := fun q => ⟨q, rfl⟩
  have hsm : ∀ r ∈ R0, ∀ v ∈ S, r * v ∈ S := fun r hr v hv => S.smul_mem (⟨r, hr⟩ : R0) hv
  have hzS : ∀ s, z s ∈ S := fun s => Submodule.subset_span ⟨s, rfl⟩
  obtain ⟨p, d, hd1, hdeq⟩ := hd a ha
  have hda : Polynomial.eval₂ (ArtinSchreierPicard.up b.O) u d * a ∈ S := by
    rw [hdeq]
    refine sum_mem fun s _ => hsm _ (hR0p _) _ ?_
    have : z (Fin.castAdd n s) = e s := by simp [z]
    rw [← this]
    exact hzS _
  obtain ⟨Q, hQ⟩ := hy'S a (IntegralClosureFiniteness.isIntegral_adjoin_of_mem_It ha)
  let T : Finset Ω := Finset.univ.biUnion (fun i => (Finset.range ((Q i).natDegree + 1)).image
    (fun k => (Q i).coeff k * (lam i)⁻¹))
  obtain ⟨la, hla0, hlaO, hlaT⟩ := IntegralClosureFiniteness.clear (b := b) T
  have hlaa : algebraMap Ω F la * a ∈ S := by
    rw [hQ, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    have hl0 : algebraMap Ω F (lam i) ≠ 0 := (map_ne_zero _).2 (hlam0 i)
    have heq : algebraMap Ω F la * (Polynomial.aeval u (Q i) * y' i) =
        (∑ k ∈ Finset.range ((Q i).natDegree + 1), algebraMap Ω F (la * ((Q i).coeff k * (lam i)⁻¹)) * u ^ k) *
          (algebraMap Ω F (lam i) * y' i) := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, map_mul, map_mul, map_inv₀]
      field_simp
      try ring
    rw [heq]
    refine hsm _ (sum_mem fun k hk => mul_mem (hR0c _ (hlaT _ ?_)) (pow_mem hR0u k)) _ ?_
    · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨k, hk, rfl⟩⟩
    · have : z (Fin.natAdd N i) = algebraMap Ω F (lam i) * y' i := by simp [z]
      rw [← this]
      exact hzS _

  let D : Polynomial b.O := 1 - d
  have hDr : ∀ k, b.r (D.coeff k) = 0 := fun k => by
    have h' : D.map b.r = 0 := by simp only [D, Polynomial.map_sub, Polynomial.map_one, hd1, sub_self]
    have := congrArg (fun P => P.coeff k) h'
    simpa [Polynomial.coeff_map] using this
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k, ‖b.j (D.coeff k).1‖ ≤ ρ := by
    by_cases hD : D.support.Nonempty
    · obtain ⟨km, -, hkm⟩ := D.support.exists_max_image (fun k => ‖b.j (D.coeff k).1‖) hD
      refine ⟨‖b.j (D.coeff km).1‖, norm_nonneg _, IntegralClosureFiniteness.norm_lt_of_r (hDr km), fun k => ?_⟩
      by_cases hk : k ∈ D.support
      · exact hkm k hk
      · rw [Polynomial.notMem_support_iff.1 hk]; simp
    · refine ⟨0, le_rfl, zero_lt_one, fun k => ?_⟩
      have hk : k ∉ D.support := fun h => hD ⟨k, h⟩
      rw [Polynomial.notMem_support_iff.1 hk]; simp
  have hla1 : 0 < ‖b.j la‖ := norm_pos_iff.2 ((map_ne_zero b.j).2 hla0)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hla1 hρ1
  have hpow := IntegralClosureFiniteness.coeff_pow_le D ρ hρ0 hρ1.le hρ m
  set x := 1 - Polynomial.eval₂ (ArtinSchreierPicard.up b.O) u d with hx
  have hxD : x ^ m = Polynomial.eval₂ (ArtinSchreierPicard.up b.O) u (D ^ m) := by
    rw [Polynomial.eval₂_pow, hx]
    simp [D, Polynomial.eval₂_sub, Polynomial.eval₂_one]
  have hxm : x ^ m * a ∈ S := by
    rw [hxD, Polynomial.eval₂_eq_sum_range, Finset.sum_mul]
    refine sum_mem fun k _ => ?_
    have hq : ((D ^ m).coeff k).1 / la ∈ b.O := IntegralClosureFiniteness.mem_O_of_norm (by
      rw [map_div₀, norm_div, div_le_one hla1]
      exact (hpow k).trans hm.le)
    have heq : ArtinSchreierPicard.up b.O ((D ^ m).coeff k) * u ^ k * a =
        (algebraMap Ω F (((D ^ m).coeff k).1 / la) * u ^ k) * (algebraMap Ω F la * a) := by
      have hl : algebraMap Ω F la ≠ 0 := (map_ne_zero _).2 hla0
      have hup : ArtinSchreierPicard.up b.O ((D ^ m).coeff k) = algebraMap Ω F ((D ^ m).coeff k).1 := rfl
      rw [hup, map_div₀]
      field_simp
      try ring
    rw [heq]
    exact hsm _ (mul_mem (hR0c _ hq) (pow_mem hR0u k)) _ hlaa
  have hxR : x ∈ R0 := sub_mem (one_mem _) (hR0p d)
  have hG : (∑ i ∈ Finset.range m, x ^ i) ∈ R0 := sum_mem fun i _ => pow_mem hxR i
  have hgeo := geom_sum_mul x m
  have hsplit : a = (∑ i ∈ Finset.range m, x ^ i) * (Polynomial.eval₂ (ArtinSchreierPicard.up b.O) u d * a) + x ^ m * a := by
    have : Polynomial.eval₂ (ArtinSchreierPicard.up b.O) u d = 1 - x := by rw [hx]; ring
    rw [this]
    linear_combination a * hgeo
  have hS : a ∈ S := by
    rw [hsplit]
    exact add_mem (hsm _ hG _ hda) hxm
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R0).1 hS
  choose q hq using fun s => (c s).2
  refine ⟨q, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun s _ => ?_
  show (c s : F) * z s = _
  rw [← hq s]
  rfl
end PadicSections.G.LocalCurveModels
