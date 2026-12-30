import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.Openness

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

def CofiniteShiftIsParameterCharP : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F], p.Prime → IsFunField k F → ∀ t : F, dd (k := k) t ≠ 0 →
    {Q : HPlace k F | ¬ ∃ c : k, IsUnif Q (t - algebraMap k F c)}.Finite

def CramerMovingSectionCharP : Prop := ∀ (p n : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F], p.Prime → IsFunField k F →
  ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
  ∀ (N : ℕ) (z : Fin N → F →ₐ[k] K₁) (zP : Fin N → HPlace k K₁ → HPlace k F),
    (∀ j P, (zP j P).1 = P.1.comap (z j).toRingHom) →
  ∀ (E : HDiv k F) (t : F) (P₀ : HPlace k K₁), dd (k := k) t ≠ 0 → IsAdmissibleMovingPlace zP E t P₀ →
    (∃ g : ℤ, IsGenus k F g ∧ 2 * g - 1 ≤ (E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P₀).deg) →
  ∀ (a₀ : F) (X₀ : HDiv k F), a₀ ≠ 0 → IsDivOf k F a₀ X₀ →
    0 ≤ X₀ + E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P₀ →
  ∃ (r : ℕ) (a : Fin r → F) (si : Fin r → K₁), (∀ q, si q ∈ P₀.1) ∧
    LinearSystemMember a (fun q => PlaceValue P₀ (si q)) = a₀ ∧
    {P : HPlace k K₁ | ¬ ((∀ q, si q ∈ P.1) ∧ LinearSystemMember a (fun q => PlaceValue P (si q)) ≠ 0 ∧
      ∃ X : HDiv k F, IsDivOf k F (LinearSystemMember a (fun q => PlaceValue P (si q))) X ∧
        0 ≤ X + E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P)}.Finite

theorem cofiniteShiftIsParameterCharP_of (h : CofiniteShiftIsParameter) : CofiniteShiftIsParameterCharP :=
  fun _ k F _ _ _ _ _ _ hF => h k F hF

theorem cramerMovingSectionCharP_of (h : CramerMovingSection) : CramerMovingSectionCharP :=
  fun _ n k F _ _ _ _ _ _ hF => h n k F hF

theorem movingPointsOpenness_ofP (hJ : MovingPolynomialCondition) (hPar : CofiniteShiftIsParameterCharP) (hMv : CramerMovingSectionCharP) :
    MovingPointsOpenness := by
  intro p l n k F _ _ _ _ _ hp hp2 hl hlp hn hpn hFb hFF B hB hg K₁ _ _ hK N z zP hzP t D₀ P₀ i
    hi0 hin hli ht hadm hoff hdeg hGG
  have hq : ((p * i : ℕ) : ℤ) = (n : ℤ) * ((p * i / n : ℕ) : ℤ) + ((p * i % n : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod (p * i) n).symm
  have hep : p * i / n < p := Nat.div_lt_of_lt_mul (by nlinarith [hp.pos])
  obtain ⟨A₀, hA₀, ⟨a₀, ha₀, hdiv₀⟩, hex⟩ := hGG
  have hE0 : 0 ≤ (A₀ - B + (n : ℤ) • (D₀ + MovingPointsDivisor zP (fun _ => 1) P₀)) + (B - (n : ℤ) • D₀) -
      (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P₀ := by
    convert hA₀ using 1
    simp only [smul_add]; abel
  have hadmE : IsAdmissibleMovingPlace zP (B - (n : ℤ) • D₀) t P₀ :=
    ⟨hadm.1, fun j => by simp [hadm.2.1 j, hoff j], hadm.2.2⟩
  have hadmG : IsAdmissibleMovingPlace zP (((p * i % n : ℕ) : ℤ) • D₀ - B) t P₀ :=
    ⟨hadm.1, fun j => by simp [hadm.2.1 j, hoff j], hadm.2.2⟩
  have hgE : ∃ g : ℤ, IsGenus k F g ∧
      2 * g - 1 ≤ ((B - (n : ℤ) • D₀) - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P₀).deg := by
    obtain ⟨g, hgg, hgB⟩ := hg
    refine ⟨g, hgg, ?_⟩
    have he : (B - (n : ℤ) • D₀) - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P₀ =
        B - (n : ℤ) • (D₀ + MovingPointsDivisor zP (fun _ => 1) P₀) := by
      simp only [smul_add]; abel
    have h1 : degHom k F (B - (n : ℤ) • (D₀ + MovingPointsDivisor zP (fun _ => 1) P₀)) =
        degHom k F B - (n : ℤ) • degHom k F (D₀ + MovingPointsDivisor zP (fun _ => 1) P₀) := by
      rw [map_sub, map_zsmul]
    have h2 : degHom k F (D₀ + MovingPointsDivisor zP (fun _ => 1) P₀) = 0 := hdeg
    rw [h2, smul_zero, sub_zero] at h1
    rw [he]
    have h3 : HDiv.deg (B - (n : ℤ) • (D₀ + MovingPointsDivisor zP (fun _ => 1) P₀)) = HDiv.deg B := h1
    rw [h3]; omega
  obtain ⟨r, a, si, hsi0, hval0, hfin⟩ := hMv p n k F hp hFF K₁ hK N z zP hzP _ t P₀ ht hadmE hgE a₀ _
    ha₀ hdiv₀ hE0
  obtain ⟨HH, -, hHH⟩ := hJ p k F hp hp2 hFb hFF K₁ hK (((p * i % n : ℕ) : ℤ) • D₀ - B)
    (p * i / n) hep r 1 a (fun _ => 1) N z zP hzP (fun _ => p * i % n) t
  have hb1 : LinearSystemMember (k := k) (fun _ : Fin 1 => (1 : F)) (fun _ => (1 : k)) = 1 := by simp [LinearSystemMember]
  have hbdiv : IsDivOf k F (LinearSystemMember (k := k) (fun _ : Fin 1 => (1 : F)) (fun _ => (1 : k))) 0 := by
    rw [hb1]; intro V t _; simp
  have hb0 : LinearSystemMember (k := k) (fun _ : Fin 1 => (1 : F)) (fun _ => (1 : k)) ≠ 0 := by
    rw [hb1]; exact one_ne_zero
  obtain ⟨hc0, hiff0⟩ := hHH P₀ hadmG
  have hnot0 : ¬ HasExactFormDivisorGe ((((p * i % n : ℕ) : ℤ) • D₀ - B) + ((p * i / n : ℕ) : ℤ) •
      (A₀ - B + (n : ℤ) • (D₀ + MovingPointsDivisor zP (fun _ => 1) P₀)) - ((p * i / n + 1 : ℕ) : ℤ) • 0 +
      MovingPointsDivisor zP (fun _ => p * i % n) P₀) := by
    rw [movingPointsDivisor_const_eq_smul zP (p * i % n) P₀, ← divisor_linear_combination_identity D₀ (MovingPointsDivisor zP (fun _ => 1) P₀) _ B n _ _ _ hq]
    have hA : A₀ - B + (n : ℤ) • (D₀ + MovingPointsDivisor zP (fun _ => 1) P₀) + (B - (n : ℤ) • D₀) -
        (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P₀ = A₀ := by
      simp only [smul_add]; abel
    rw [hA]; exact hex
  have hnall : ¬ ∀ h ∈ HH, JRedZero P₀ h (fun q => PlaceValue P₀ (si q)) (fun _ => 1) := fun hall =>
    hnot0 ((hiff0 _ _ _ _ (by rw [hval0]; exact ha₀) hb0 (by rw [hval0]; exact hdiv₀) hbdiv).2 hall)
  push Not at hnall
  obtain ⟨h₀, hh₀, hnz⟩ := hnall
  have hcongP : ∀ P : HPlace k K₁, (∀ c ∈ h₀.coeffs, c ∈ P.1) → (∀ q, si q ∈ P.1) →
      P.1.valuation (MvPolynomial.eval (Sum.elim si (fun _ => (1 : K₁))) h₀ -
        MvPolynomial.eval (fun y => algebraMap k K₁
          (Sum.elim (fun q => PlaceValue P (si q)) (fun _ => (1 : k)) y)) h₀) < 1 := by
    intro P hc hs
    refine valuation_eval_sub_eval_lt_one₂ P.1 h₀ hc _ _ fun y => ?_
    cases y with
    | inl q =>
      simp only [Sum.elim_inl]
      exact ⟨hs q, P.2.1 _, fontaineMazurCompatibleSystem₂_value hK (hs q)⟩
    | inr q =>
      simp only [Sum.elim_inr, map_one]
      refine ⟨P.1.one_mem, P.1.one_mem, ?_⟩
      simp
  have hΦ0 : ¬ P₀.1.valuation (MvPolynomial.eval (Sum.elim si (fun _ => (1 : K₁))) h₀) < 1 := by
    intro hlt
    apply hnz
    have hc := hcongP P₀ (hc0 h₀ hh₀) hsi0
    unfold JRedZero
    rw [← sub_sub_cancel (MvPolynomial.eval (Sum.elim si (fun _ => (1 : K₁))) h₀)
      (MvPolynomial.eval _ h₀)]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hlt hc)
  have hΦ : MvPolynomial.eval (Sum.elim si (fun _ => (1 : K₁))) h₀ ≠ 0 := by
    intro h0; apply hΦ0; rw [h0, map_zero]; exact zero_lt_one
  refine (((finite_not_admissible_movingPoints hFF hK z zP hzP (((p * i % n : ℕ) : ℤ) • D₀ - B) t (hPar p k F hp hFF t ht) P₀ hadm.1).union hfin).union
    (finite_places_valuation_lt_one₅ hK hΦ)).subset fun P hP => ?_
  by_contra hno
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno
  obtain ⟨⟨hadmP, hsP, hne, X, hX, hX0⟩, hunit⟩ := hno
  apply hP
  have hXe : X + (B - (n : ℤ) • D₀) - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P - B +
      (n : ℤ) • (D₀ + MovingPointsDivisor zP (fun _ => 1) P) = X := by
    simp only [smul_add]; abel
  refine ⟨_, hX0, ⟨_, hne, by rw [hXe]; exact hX⟩, ?_⟩
  rw [divisor_linear_combination_identity D₀ (MovingPointsDivisor zP (fun _ => 1) P) X B n _ _ _ hq, ← movingPointsDivisor_const_eq_smul zP (p * i % n) P]
  intro hw
  obtain ⟨hcP, hiffP⟩ := hHH P hadmP
  have hall := (hiffP _ _ _ _ hne hb0 hX hbdiv).1 hw
  have hred := hall h₀ hh₀
  unfold JRedZero at hred
  apply hunit
  have hc := hcongP P (hcP h₀ hh₀) hsP
  rw [← sub_add_cancel (MvPolynomial.eval (Sum.elim si (fun _ => (1 : K₁))) h₀)
    (MvPolynomial.eval _ h₀)]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hc hred)

end G
end PadicSections
end
