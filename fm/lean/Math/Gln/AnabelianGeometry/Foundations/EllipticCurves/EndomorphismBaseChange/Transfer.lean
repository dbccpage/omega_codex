import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.EndomorphismBaseChange.PlaceAbove
noncomputable section
open Classical
namespace PadicSections.G.LtL_T1_F
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.H PadicSections.G.LtL_TR_A PadicSections.G.LtL_T0_A PadicSections.G.LtL_T0_C PadicSections.G.LtL_T1_A PadicSections.G.LtL_T1_D
  PadicSections.G.LtL_T1_E
open PadicSections.G.ArtinSchreierPicard (Val)
open WeierstrassCurve.Affine

section C
variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L]
  [Algebra F L]

theorem compare (hE2 : E2) (hE3 : E3) (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    [IsAlgClosed κ] [IsAlgClosed K] (hF : IsFunField κ F) (hL : IsFunField K L) {a : κ} (ha : IsLegendreParameter a)
    (ha' : IsLegendreParameter (algebraMap κ K a)) (hup : ∀ W : HPlace κ F, ∃! W' : HPlace K L, W'.1.comap (algebraMap F L) = W.1)
    (hunif : ∀ (W : HPlace κ F) (W' : HPlace K L), W'.1.comap (algebraMap F L) = W.1 → ∀ t, IsUnif W t →
      IsUnif W' (algebraMap F L t))
    (uF vF : PtL a F) (hNc : IsNonconstantPoint a vF)
    (hNcL : IsNonconstantPoint (algebraMap κ K a) (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') vF))
    (P : Pt a) :
    pu (algebraMap κ K a) (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') uF)
      (pl (algebraMap κ K a) (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') vF)
        (ct a P : PtL a K)) = (ct a (pu a uF (pl a vF P)) : PtL a K) := by
  obtain ⟨hEF, hPlF, -⟩ := hE3 κ F a hF ha vF hNc
  obtain ⟨-, hPlL, -⟩ := hE3 K L _ hL ha' _ hNcL
  choose EF hEF' using fun P => (hEF P).exists
  have hPbL := fun P => pb_im_ct_mapDomain_lift hc hF hL ha ha' hup hunif hNc (hEF' P)
  have h0 := hPbL 0
  rw [constantPoint_zero₂] at h0
  rw [hPlL _ _ _ (hPbL P) h0, hPlF P _ _ (hEF' P) (hEF' 0), ← Finsupp.mapDomain_sub,
    pu_mapDomain_lift_eq_ct_pu hE2 hc hF hL ha ha' hup]

end C

theorem ev_map {κ K : Type} [Field κ] [Field K] (f : κ →+* K) (c d : κ) (p : MvPolynomial (Fin 2) κ) :
    MvPolynomial.eval ![f c, f d] (MvPolynomial.map f p) = f (MvPolynomial.eval ![c, d] p) := by
  have hv : ![f c, f d] = fun i => f (![c, d] i) := by funext i; fin_cases i <;> rfl
  rw [hv]
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, hp]


section T
variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]

theorem ratio_eq {K : Type} [Field K] {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d - c * b = 0) :
    a / b = c / d := by
  rw [div_eq_div_iff hb hd]; linear_combination h

theorem transfer (hKE : GenericPointStatement₄) (hT0 : T0) [IsAlgClosed κ] [IsAlgClosed K] {a : κ} (ha : IsLegendreParameter a)
    (ha' : IsLegendreParameter (algebraMap κ K a)) (δ : AddMonoid.End (Pt (algebraMap κ K a))) (δκ : AddMonoid.End (Pt a))
    (hq : IsRationalEndomorphism (algebraMap κ K a) ((⊤ : Subfield K) : Set K) δ) (hp : IsRationalEndomorphism a ((⊤ : Subfield κ) : Set κ) δκ)
    (hcmp : ∀ P, δ (ct a P : PtL a K) = ct a (δκ P)) : IsRationalEndomorphism (algebraMap κ K a) (Set.range (algebraMap κ K)) δ := by
  haveI := pt_infinite ha
  have hinj : Function.Injective (fun P : Pt a => (ct a P : PtL a K)) := pointBaseChange_injective₂ (algebraMap κ K) (b1 := a) rfl
  rcases hq with hq0 | ⟨q, -, hevq⟩
  · exact Or.inl hq0
  rcases hp with hp0 | ⟨p, -, hevp⟩
  · by_cases hδ : δ = 0
    · exact Or.inl hδ
    exfalso
    have hfin := (((hT0 K _ ⊤ ha' (Subfield.mem_top _)).2 δ δ (Or.inr ⟨q, fun _ _ => trivial, hevq⟩)
      (Or.inr ⟨q, fun _ _ => trivial, hevq⟩)).2.2 hδ).2
    apply Set.infinite_range_of_injective hinj
    refine hfin.subset ?_
    rintro _ ⟨P, rfl⟩
    show δ (ct a P : PtL a K) = 0
    rw [hcmp, hp0]; exact constantPoint_zero₂ a
  right
  obtain ⟨M, iM, iA, g0, hGn⟩ := (hKE K _ ha').1
  obtain ⟨-, hb, -, -⟩ := (hKE K _ ha').2 M g0 hGn
  obtain ⟨hM, x, y, hu0, -⟩ := hGn
  let pK : Fin 3 → MvPolynomial (Fin 2) K := fun i => MvPolynomial.map (algebraMap κ K) (p i)
  refine ⟨pK, fun i d => ⟨_, (MvPolynomial.coeff_map _ _ _).symm⟩, ?_⟩
  have hS := (hevp.and ((hinj.tendsto_cofinite).eventually hevq)).and (Filter.eventually_cofinite_ne 0)
  have hSinf := Filter.frequently_cofinite_iff_infinite.1 hS.frequently
  let G0 := MvPolynomial.aeval ![x, y] (pK 0) * MvPolynomial.aeval ![x, y] (q 2) -
    MvPolynomial.aeval ![x, y] (q 0) * MvPolynomial.aeval ![x, y] (pK 2)
  let G1 := MvPolynomial.aeval ![x, y] (pK 1) * MvPolynomial.aeval ![x, y] (q 2) -
    MvPolynomial.aeval ![x, y] (q 1) * MvPolynomial.aeval ![x, y] (pK 2)
  let H := MvPolynomial.aeval ![x, y] (pK 2)
  have hval : ∀ P, (((∀ x y, HasAffineCoordinates₂ P x y → MvPolynomial.eval ![x, y] (p 2) ≠ 0 ∧
      HasAffineCoordinates₂ (δκ P) (MvPolynomial.eval ![x, y] (p 0) / MvPolynomial.eval ![x, y] (p 2))
        (MvPolynomial.eval ![x, y] (p 1) / MvPolynomial.eval ![x, y] (p 2))) ∧
      (∀ x y, HasAffineCoordinates₂ (ct a P : PtL a K) x y → MvPolynomial.eval ![x, y] (q 2) ≠ 0 ∧
      HasAffineCoordinates₂ (δ (ct a P)) (MvPolynomial.eval ![x, y] (q 0) / MvPolynomial.eval ![x, y] (q 2))
        (MvPolynomial.eval ![x, y] (q 1) / MvPolynomial.eval ![x, y] (q 2)))) ∧ P ≠ 0) →
      Val ((Equiv.ofBijective _ hb).symm (ct a P)) G0 0 ∧ Val ((Equiv.ofBijective _ hb).symm (ct a P)) G1 0 ∧
      ∃ h, Val ((Equiv.ofBijective _ hb).symm (ct a P)) H h ∧ h ≠ 0 := by
    rintro P ⟨⟨hPp, hPq⟩, hP0⟩
    rcases co_cases P with h0 | ⟨c, d, hcd⟩
    · exact absurd h0 hP0
    have hct : HasAffineCoordinates₂ (ct a P : PtL a K) (algebraMap κ K c) (algebraMap κ K d) := coords_constantPoint hcd
    obtain ⟨hp2, hpco⟩ := hPp c d hcd
    obtain ⟨hq2, hqco⟩ := hPq _ _ hct
    rw [hcmp] at hqco
    obtain ⟨e0, e1⟩ := co_eq hqco (coords_constantPoint (L := K) hpco)
    have hQ := vp_ofBijective_symm_apply hb (ct a P : PtL a K)
    have hne : vp _ g0 ((Equiv.ofBijective _ hb).symm (ct a P)) ≠ 0 := by
      rw [hQ]; obtain ⟨h, hh⟩ := hct; rw [hh]; exact Point.some_ne_zero h
    obtain ⟨x1, y1, hx1, hy1, hc1⟩ := exists_coords_valueAtPlace_of_ne_zero _ hu0 hne
    rw [hQ] at hc1
    obtain ⟨ex, ey⟩ := co_eq hc1 hct
    subst ex ey
    have hv2 : ∀ i, Val ((Equiv.ofBijective _ hb).symm (ct a P)) (![x, y] i)
        (![algebraMap κ K c, algebraMap κ K d] i) := by
      intro i; fin_cases i
      · exact hx1
      · exact hy1
    have hpv : ∀ i, Val ((Equiv.ofBijective _ hb).symm (ct a P)) (MvPolynomial.aeval ![x, y] (pK i))
        (algebraMap κ K (MvPolynomial.eval ![c, d] (p i))) := by
      intro i; rw [← ev_map]; exact val_pol _ _ _ hv2 _
    have hqv := fun i => val_pol _ _ _ hv2 (q i)
    have hp2' : algebraMap κ K (MvPolynomial.eval ![c, d] (p 2)) ≠ 0 := (map_ne_zero_iff _ (algebraMap κ K).injective).2 hp2
    rw [map_div₀, div_eq_div_iff hq2 hp2'] at e0 e1
    refine ⟨?_, ?_, ⟨_, hpv 2, hp2'⟩⟩
    · have := val_sub _ (val_mul _ (hpv 0) (hqv 2)) (val_mul _ (hqv 0) (hpv 2))
      convert this using 1
      linear_combination e0
    · have := val_sub _ (val_mul _ (hpv 1) (hqv 2)) (val_mul _ (hqv 1) (hpv 2))
      convert this using 1
      linear_combination e1
  have hinj2 : Function.Injective (fun P : Pt a => (Equiv.ofBijective _ hb).symm (ct a P : PtL a K)) :=
    (Equiv.injective _).comp hinj
  have hG0 : G0 = 0 := by
    by_contra hne
    apply hSinf
    refine ((ZeroSetFiniteness.finite_valuation_ne_one₂ hM hne).preimage hinj2.injOn).subset fun P hP => ?_
    have := (val_def _).1 (hval P hP).1
    rw [map_zero, sub_zero] at this
    exact ne_of_lt this
  have hG1 : G1 = 0 := by
    by_contra hne
    apply hSinf
    refine ((ZeroSetFiniteness.finite_valuation_ne_one₂ hM hne).preimage hinj2.injOn).subset fun P hP => ?_
    have := (val_def _).1 (hval P hP).2.1
    rw [map_zero, sub_zero] at this
    exact ne_of_lt this
  have hH : H ≠ 0 := by
    intro h0
    obtain ⟨P, hP⟩ := hSinf.nonempty
    obtain ⟨h, hh, hh0⟩ := (hval P hP).2.2
    rw [h0] at hh
    exact hh0 (val_zero_c _ hh)
  have hfin2 : {P' | ¬ ((Equiv.ofBijective _ hb).symm P').1.valuation H = 1}.Finite :=
    (ZeroSetFiniteness.finite_valuation_ne_one₂ hM hH).preimage (Equiv.ofBijective _ hb).symm.injective.injOn
  refine (hevq.and (Filter.eventually_cofinite.2 hfin2)).mono fun P' hP' => ?_
  obtain ⟨hgq, hv1⟩ := hP'
  intro x1 y1 hxy1
  have hne : vp _ g0 ((Equiv.ofBijective _ hb).symm P') ≠ 0 := by
    rw [vp_ofBijective_symm_apply]; obtain ⟨h, hh⟩ := hxy1; rw [hh]; exact Point.some_ne_zero h
  obtain ⟨x2, y2, hx2, hy2, hc2⟩ := exists_coords_valueAtPlace_of_ne_zero _ hu0 hne
  rw [vp_ofBijective_symm_apply] at hc2
  obtain ⟨ex, ey⟩ := co_eq hc2 hxy1
  subst ex ey
  have hv2 : ∀ i, Val ((Equiv.ofBijective _ hb).symm P') (![x, y] i) (![x2, y2] i) := by
    intro i; fin_cases i
    · exact hx2
    · exact hy2
  have hH' := val_pol _ _ _ hv2 (pK 2)
  have hpK2 : MvPolynomial.eval ![x2, y2] (pK 2) ≠ 0 := by
    intro h0
    rw [h0] at hH'
    have := (val_def _).1 hH'
    rw [map_zero, sub_zero, hv1] at this
    exact lt_irrefl _ this
  obtain ⟨hq2, hqco⟩ := hgq x2 y2 hxy1
  have hz0 := val_sub _ (val_mul _ (val_pol _ _ _ hv2 (pK 0)) (val_pol _ _ _ hv2 (q 2)))
    (val_mul _ (val_pol _ _ _ hv2 (q 0)) (val_pol _ _ _ hv2 (pK 2)))
  have hz1 := val_sub _ (val_mul _ (val_pol _ _ _ hv2 (pK 1)) (val_pol _ _ _ hv2 (q 2)))
    (val_mul _ (val_pol _ _ _ hv2 (q 1)) (val_pol _ _ _ hv2 (pK 2)))
  have hz0' : Val ((Equiv.ofBijective _ hb).symm P') G0 _ := hz0
  have hz1' : Val ((Equiv.ofBijective _ hb).symm P') G1 _ := hz1
  rw [hG0] at hz0'
  rw [hG1] at hz1'
  refine ⟨hpK2, ?_⟩
  rw [ratio_eq hpK2 hq2 (val_zero_c _ hz0'), ratio_eq hpK2 hq2 (val_zero_c _ hz1')]
  exact hqco

end T
end PadicSections.G.LtL_T1_F
