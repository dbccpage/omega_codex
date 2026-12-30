import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Reduction

noncomputable section
open Classical
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B PadicSections.G PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
theorem mem_valuationSubring_of_mul_mem_of_add_mem (V : ValuationSubring F) {x y : F} (h1 : x * y ∈ V) (h2 : x + y ∈ V) : x ∈ V := by
  by_contra hx
  have h0 : x ≠ 0 := fun h => hx (h ▸ V.zero_mem)
  have h3 : x⁻¹ * (x * y) ∈ V := mul_mem ((V.mem_or_inv_mem x).resolve_left hx) h1
  rw [inv_mul_cancel_left₀ h0] at h3
  exact hx (by simpa using sub_mem h2 h3)
theorem mem_valuationSubring_of_mul_sub_one_pow_mem (V : ValuationSubring F) {u : F} {m : ℕ} (h : u * (u - 1) ^ m ∈ V) : u ∈ V := by
  by_contra hx
  have h1 : u - 1 ∉ V := fun h' => hx (by simpa using add_mem h' V.one_mem)
  have h0 : u - 1 ≠ 0 := fun h' => h1 (h' ▸ V.zero_mem)
  have h3 : u * (u - 1) ^ m * (u - 1)⁻¹ ^ m ∈ V := mul_mem h (pow_mem ((V.mem_or_inv_mem _).resolve_left h1) m)
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, mul_one] at h3
  exact hx h3
theorem exists_second_point_of_sum_ite_eq_zero {X : Type} (Z : Finset X) (S : X → Prop) (f : X → ℤ) (x0 : X) (h0 : S x0) (f0 : f x0 = -1)
    (hp : ∀ x, S x → x ≠ x0 → 0 < f x) (hm : ∀ x, f x ≠ 0 → x ∈ Z) (h : (∑ x ∈ Z, if S x then f x else 0) = 0) :
    ∃ x1, x1 ≠ x0 ∧ f x1 = 1 ∧ ∀ x, S x ↔ x = x0 ∨ x = x1 := by
  rw [← Finset.add_sum_erase Z _ (hm x0 (by omega)), if_pos h0, f0] at h
  have h1 : (∑ x ∈ Z.erase x0, if S x then f x else 0) = 1 := by omega
  have hn : ∀ x ∈ Z.erase x0, 0 ≤ (if S x then f x else 0) := fun x hx => by
    split_ifs with hs
    · exact (hp x hs (Finset.ne_of_mem_erase hx)).le
    · exact le_rfl
  obtain ⟨x1, hx1, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h1]; exact one_ne_zero : (∑ x ∈ Z.erase x0, if S x then f x else 0) ≠ 0)
  have hs1 : S x1 := by by_contra hc; exact hne (if_neg hc)
  have hn1 := Finset.ne_of_mem_erase hx1
  have p1 := hp x1 hs1 hn1
  refine ⟨x1, hn1, ?_, fun x => ⟨fun hs => ?_, ?_⟩⟩
  · have := Finset.single_le_sum hn hx1
    rw [if_pos hs1] at this; omega
  · by_contra hc
    push Not at hc
    have p2 := hp x hs hc.1
    have := Finset.add_le_sum hn hx1 (Finset.mem_erase.2 ⟨hc.1, hm x p2.ne'⟩) (Ne.symm hc.2)
    rw [if_pos hs1, if_pos hs] at this; omega
  · rintro (rfl | rfl)
    exacts [h0, hs1]
variable [IsAlgClosed K] (hF : IsFunField K F)
include hF
theorem exists_pole_of_valuation_lt_one {W : HPlace K F} {s : F} (h0 : s ≠ 0) (h : W.1.valuation s < 1) : ∃ P : HPlace K F, s ∉ P.1 := by
  obtain ⟨-, hu, hdv, -, -, hd, -⟩ := PadicSections.V.CBaseT_base K F hF
  obtain ⟨D, hD⟩ := hdv s h0
  by_contra hc
  push Not at hc
  have hz : D = 0 := LtL_E2_G.deg_zero hd (fun P => (hu P).elim fun _ hp => (DivisorOfZerosDegree.le_iff hD hp).1 (ZeroSetFiniteness.vle (hc P))) (deg_principalDivisor_eq_zero hF ⟨h0, hD⟩)
  obtain ⟨π, hπ⟩ := hu W
  have := (DivisorOfZerosDegree.lt_iff hD hπ).1 h
  rw [hz] at this; exact lt_irrefl _ this
theorem exists_val_one_val_zero_regular_off_place (Q P0 : HPlace K F) (Zs : Finset (HPlace K F)) (hQ : Q ∉ Zs) (hP0Q : P0 ≠ Q) (hP0Z : P0 ∉ Zs) :
    ∃ y : F, Val Q y 1 ∧ (∀ Z ∈ Zs, Val Z y 0) ∧ ∀ P : HPlace K F, P ≠ P0 → y ∈ P.1 := by
  obtain ⟨-, hu, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base K F hF
  obtain ⟨g, -, hsec⟩ := riemannRoch_exists_section_basePointFree hF
  set N : ℕ := 2 * g + Zs.card
  set D : HDiv K F := Finsupp.single P0 (N : ℤ) - ∑ Z ∈ Zs, Finsupp.single Z 1 with hD
  have hdeg : 2 * (g : ℤ) ≤ D.deg := by
    rw [hD, divisor_deg_sub₄, SimpleZeroInterpolation.deg_sum]
    have h1 : HDiv.deg (Finsupp.single P0 (N : ℤ)) = N := by
      rw [divisor_deg_single₃, hdeg1]; simp
    have h2 : ∀ Z ∈ Zs, HDiv.deg (Finsupp.single Z (1 : ℤ)) = 1 := fun Z _ => by
      rw [divisor_deg_single₃, hdeg1]; simp
    rw [h1, Finset.sum_congr rfl h2]; simp [N]
  obtain ⟨f, E, ⟨hf0, hfE⟩, hpos, hzero⟩ := hsec D hdeg Q
  have hD0 : ∀ P, P0 ≠ P → P ∉ Zs → D P = 0 := fun P h1 h2 => by
    rw [hD, Finsupp.sub_apply, Finsupp.single_apply, if_neg h1, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_zero fun Z hZ => by rw [Finsupp.single_apply, if_neg (fun h : Z = P => h2 (h ▸ hZ))]]; simp
  have hEQ : E Q = 0 := by
    have := hzero; rw [Finsupp.add_apply, hD0 Q hP0Q hQ, add_zero] at this; exact this
  obtain ⟨π, hπ⟩ := hu Q
  have hvf : Q.1.valuation f = 1 := by rw [hfE Q π hπ, hEQ, zpow_zero]
  have hfQ : f ∈ Q.1 := (Q.1.valuation_le_one_iff _).1 (le_of_eq hvf)
  obtain ⟨c, hc⟩ := ZeroSetFiniteness.val_ex hF Q hfQ
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := DivisorOfZerosDegree.val_zero_iff_valuation_lt_one.1 hc; rw [hvf] at this; exact lt_irrefl _ this
  have hZs : ∀ Z ∈ Zs, Z.1.valuation f < 1 := fun Z hZ => by
    have hZP : Z ≠ P0 := fun h => hP0Z (h ▸ hZ)
    have hDZ : D Z = -1 := by
      rw [hD, Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hZP),
        Finsupp.finsetSum_apply, Finset.sum_eq_single Z (fun Z' _ h => by rw [Finsupp.single_apply, if_neg h])
        (fun h => absurd hZ h), Finsupp.single_eq_same]; simp
    have hEZ : 0 < E Z := by
      have := hpos Z; rw [Finsupp.add_apply, hDZ, Finsupp.coe_zero, Pi.zero_apply] at this; omega
    obtain ⟨πZ, hπZ⟩ := hu Z
    exact SimpleZeroInterpolation.lt_of_pos hπZ hEZ (hfE Z πZ hπZ)
  refine ⟨algebraMap K F c⁻¹ * f, ?_, fun Z hZ => ?_, fun P hP => mul_mem (P.2.1 _) ?_⟩
  · have := ZeroSetFiniteness.val_mul (ValuationChartEvaluation.val_alg (W := Q) c⁻¹) hc hfQ
    rwa [inv_mul_cancel₀ hc0] at this
  · rw [mul_comm]
    exact ZeroSetFiniteness.val_mul_zero (DivisorOfZerosDegree.val_zero_iff_valuation_lt_one.2 (hZs Z hZ)) (Z.2.1 _)
  · rw [← ValuationSubring.valuation_le_one_iff]
    by_cases hZ : P ∈ Zs
    · exact (hZs P hZ).le
    · obtain ⟨p, hp⟩ := hu P
      have := hpos P
      rw [Finsupp.add_apply, hD0 P hP.symm hZ, add_zero] at this
      exact (DivisorOfZerosDegree.le_iff hfE hp).2 this
end
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem valuation_algebraMap_lt_one_iff_norm_lt_one {V : ValuationSubring F} (h : ∀ c, algebraMap Ω F c ∈ V ↔ c ∈ b.O) (c : Ω) :
    V.valuation (algebraMap Ω F c) < 1 ↔ ‖b.j c‖ < 1 := by
  by_cases h0 : c = 0
  · simp [h0]
  have h1 := h c⁻¹
  have h2 : 0 < V.valuation (algebraMap Ω F c) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 h0))
  have h3 : 0 < ‖b.j c‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 h0)
  rw [b.ok.2.2.1, ← ValuationSubring.valuation_le_one_iff, map_inv₀, map_inv₀, map_inv₀, norm_inv, inv_le_one₀ h2, inv_le_one₀ h3] at h1
  rw [← not_le, ← not_le, h1]
theorem mem_valuationSubring_of_mem_It {V : ValuationSubring F} (h : ∀ c ∈ b.O, algebraMap Ω F c ∈ V) {s a : F} (hs : s ∈ V) (ha : a ∈ IntegralOverChart b s) : a ∈ V := by
  refine ValuationChartEvaluation.int_mem V ?_ ha
  rw [Subring.closure_le]
  rintro z (rfl | ⟨c, hc, rfl⟩)
  exacts [hs, h c hc]
theorem red_ne_zero_of_valuation_eq_one (M : GaussModel b F) (i : Fin M.n) {x : F} (hv : (M.V i).valuation x = 1) : M.red i x ≠ 0 := by
  intro h0
  have hmem : x ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 (le_of_eq hv)
  have hu : IsUnit (⟨_, hmem⟩ : M.V i) := ((M.V i).valuation_eq_one_iff _).2 hv
  have := hu.map (M.R i); rw [IntegralClosureSubalgebra.red_of hmem] at h0; rw [h0] at this; exact not_isUnit_zero this
theorem valuation_lt_one_of_red_eq_zero (M : GaussModel b F) (i : Fin M.n) {x : F} (hx : x ∈ M.V i) (h : M.red i x = 0) : (M.V i).valuation x < 1 :=
  lt_of_le_of_ne (((M.V i).valuation_le_one_iff _).2 hx) fun hv => red_ne_zero_of_valuation_eq_one M i hv h
theorem exists_inv_mul_mem_It_of_forall_red_eq_zero (M : GaussModel b F) (i₀ : Fin M.n) {z : F} (hz : z ∈ IntegralOverChart b M.t) (h : ∀ i, M.red i z = 0) :
    ∃ d : Ω, d ≠ 0 ∧ ‖b.j d‖ < 1 ∧ algebraMap Ω F d⁻¹ * z ∈ IntegralOverChart b M.t := by
  obtain ⟨h1, h2, -⟩ := hM1 l Ω κ F b M M.t (Or.inl rfl)
  obtain ⟨hz1, hz2⟩ := (h1 z).1 hz
  have key : ∀ i, ∃ d : Ω, d ≠ 0 ∧ ‖b.j d‖ < 1 ∧ algebraMap Ω F d⁻¹ * z ∈ M.V i := by
    intro i
    by_cases h0 : z = 0
    · have : CharZero Ω := ModelPlaceValues.charZero b
      have : CharP κ l := ((hM0 l Ω F).2 κ b).1
      refine ⟨l, Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero, ?_, by simp [h0]⟩
      rw [← valuation_algebraMap_lt_one_iff_norm_lt_one (IntegralClosureSubalgebra.gs M i).1]
      refine valuation_lt_one_of_red_eq_zero M i (IntegralClosureSubalgebra.alg_mem i (l : b.O)) ?_
      have := ZeroSetFiniteness.red_alg M i (l : b.O)
      rw [map_natCast b.r, CharP.cast_eq_zero κ l, map_zero] at this
      exact this
    · obtain ⟨c, hc⟩ := h2 i z h0
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc
      refine ⟨c⁻¹, inv_ne_zero hc0, ?_, by rw [inv_inv]; exact ((M.V i).valuation_le_one_iff _).1 hc.le⟩
      rw [← valuation_algebraMap_lt_one_iff_norm_lt_one (IntegralClosureSubalgebra.gs M i).1, map_inv₀, map_inv₀]
      rw [map_mul] at hc
      rw [← eq_inv_of_mul_eq_one_right hc]
      exact valuation_lt_one_of_red_eq_zero M i (hz1 i) (h i)
  choose d d0 d1 d2 using key
  have : Nonempty (Fin M.n) := ⟨i₀⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => ‖b.j (d i)‖
  refine ⟨d k, d0 k, d1 k, (h1 _).2 ⟨fun i => ?_, fun P hP => mul_mem (P.2.1 _) (hz2 P hP)⟩⟩
  have e : algebraMap Ω F (d k)⁻¹ * z = algebraMap Ω F (d i / d k) * (algebraMap Ω F (d i)⁻¹ * z) := by
    rw [← mul_assoc, ← map_mul]; congr 2; have := d0 i; field_simp
  rw [e]
  refine mul_mem (((IntegralClosureSubalgebra.gs M i).1 _).2 ((b.ok.2.2.1 _).2 ?_)) (d2 i)
  rw [map_div₀, norm_div]
  exact div_le_one_of_le₀ (hk i) (norm_nonneg _)
theorem red_mem_val_isUnif_transfer (M M' : GaussModel b F) (w : M.SpecialFibrePlace) (i' : Fin M'.n) (h : M'.V i' = M.V w.1) : ∃ W' : HPlace κ (M'.Fb i'),
    ∀ x, (M'.red i' x ∈ W'.1 ↔ M.red w.1 x ∈ w.2.1) ∧ (∀ c, Val W' (M'.red i' x) c ↔ Val w.2 (M.red w.1 x) c) ∧
      (IsUnif W' (M'.red i' x) ↔ IsUnif w.2 (M.red w.1 x)) := by
  obtain ⟨e, he⟩ := LtL_XS3_B.part_e hM7 M' M i' w.1 h.symm
  refine ⟨LtL_XS3_A.pl e w.2, fun x => ?_⟩
  rw [he]
  refine ⟨LtL_XS3_A.map_mem_placeMap_iff e _ _, fun c => ?_, LtL_XS3_A.unif e _ _⟩
  have := LtL_XS3_A.val_lt e w.2 (M.red w.1 x - algebraMap κ _ c) 1
  rw [map_sub, AlgEquiv.commutes, map_one, map_one, map_one] at this
  exact this
theorem exists_mem_red_eq (M : GaussModel b F) (i : Fin M.n) (y : M.Fb i) : ∃ x ∈ M.V i, M.red i x = y := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := (M.rd i).2.2.1 y
  exact ⟨a, ha, IntegralClosureSubalgebra.red_of ha⟩
theorem place_eq_of_V_eq_of_red_mem_iff (M : GaussModel b F) (w w' : M.SpecialFibrePlace) (h : M.V w.1 = M.V w'.1) (h' : ∀ x, M.red w.1 x ∈ w.2.1 ↔ M.red w'.1 x ∈ w'.2.1) : w = w' := by
  obtain ⟨i, W⟩ := w
  obtain ⟨j, W'⟩ := w'
  obtain rfl : i = j := M.ff.2.2.1 h
  congr 1
  refine Subtype.ext (ValuationSubring.ext _ _ fun y => ?_)
  obtain ⟨x, -, rfl⟩ := exists_mem_red_eq M i y
  exact h' x
end ProPGrothendieck.PlaceModelReduction.L
