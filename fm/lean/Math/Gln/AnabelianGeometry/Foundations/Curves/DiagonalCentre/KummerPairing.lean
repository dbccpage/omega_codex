import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.FieldOfPoints
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem kummerPairingTrivialOnDifference_of_s0b_s0c_s2_rc2 (hS0b : S0b) (hS0c : S0c) (hS2 : S2) (hRc2 : CurvePairSecondProperty) : KummerPairingTrivialOnDifference := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x a ha hperp V s s' hV hs h1 h2 hs' h1' h2'
  have hC0 : C.IsCurveModel := hC'.1
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hm : ¬ p ∣ S.m := hS'.2.2.2.2.1
  set X : T.M := S.rep x with hXd
  have htor := red_rep_mem_torsion_of_diagonal_centre hp hU hT' S hπ hS' x s V hs h1 h2
  have htor' := red_rep_mem_torsion_of_diagonal_centre hp hU hT' S hπ hS' x s' V hs' h1' h2'
  set t : T.M := T.red s' X - T.red s X with htd
  have ht : t ∈ T.TorsionPreimageSubgroup S.m := (T.TorsionPreimageSubgroup S.m).sub_mem htor' htor
  obtain ⟨-, hlamS, -⟩ := hS2 p K k Ω hp hU h T hT' S.m hm
  by_cases hm1 : S.m < 2
  · have hm0 : S.m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero p)
    have e1 : S.m = 1 := by omega
    have htΛ : t ∈ T.Λ := by
      have := ht; change S.m • t ∈ T.Λ at this; rwa [e1, one_smul] at this
    exact (hlamS a t ha htΛ).2
  push Not at hm1
  have hfla := PadicSections.G.PointFieldGenericSum.tors_le hT' hm ha (k0 K k Ω) hk0.1
  obtain ⟨y, hy, ha'F⟩ := hT'.o6b _ hk0 a hfla
  set a' : T.M := a + y with ha'd
  have hyT : y ∈ T.TorsionPreimageSubgroup S.m := T.Λ.nsmul_mem hy S.m
  have ha' : a' ∈ T.TorsionPreimageSubgroup S.m := (T.TorsionPreimageSubgroup S.m).add_mem ha hyT
  have hee : ∀ c ∈ T.TorsionPreimageSubgroup S.m, T.ee S.m c a' = T.ee S.m c a := fun c hc =>
    TorsionLifts.weilPairing_add_mem_Lambda_right hS2 hp hU hT' hm hc ha hy
  have hma' : S.m • a' ∈ T.Λ := ha'
  obtain ⟨b, hbF, hbne⟩ := hT'.o11 {S.m • X, 0, a'} {1} (fun n hn => by
    rw [Finset.mem_singleton] at hn; subst hn
    exact prime_not_dvd_one_neg_one hp 1 (by simp))
  have hb1 : ∀ Y ∈ ({S.m • X, 0, a'} : Finset T.M), T.ϑ (Y + b) ≠ 0 := fun Y hY => by
    simpa using hbne Y hY 1 (by simp)
  have hgt : ∀ Z ∈ T.TorsionPreimageSubgroup S.m, KummerFunctionDenominator T S.m b Z ≠ 0 := by
    intro Z hZ
    unfold KummerFunctionDenominator
    rw [add_comm, ThetaShiftCharacter.theta_shift T hT' _ _ hZ]
    exact mul_ne_zero (mul_ne_zero (ThetaShiftCharacter.cx_ne_zero T _) (ThetaShiftCharacter.chi_ne T _ _))
      (by simpa using hb1 0 (by simp))
  have hft : ∀ Z ∈ T.TorsionPreimageSubgroup S.m, KummerFunctionNumerator T S.m a' b Z ≠ 0 := by
    intro Z hZ
    unfold KummerFunctionNumerator
    refine div_ne_zero ?_ (ThetaShiftCharacter.chi_ne T _ _)
    rw [show S.m • Z + b + a' = (b + a') + S.m • Z by abel, ThetaShiftCharacter.theta_shift T hT' _ _ hZ]
    exact mul_ne_zero (mul_ne_zero (ThetaShiftCharacter.cx_ne_zero T _) (ThetaShiftCharacter.chi_ne T _ _))
      (by rw [add_comm]; exact hb1 a' (by simp))
  have hgX : KummerFunctionDenominator T S.m b X ≠ 0 := hb1 (S.m • X) (by simp)
  obtain ⟨hf, hg⟩ := kummerFunction_numerator_denominator_mem_sections hp hU hT' hS0c S.m hm1 hm a' b ha'F hbF hma'
  have hRg := (hS0b p K k Ω hp hU h T hT' _ hk0 (S.m ^ 2) (S.m • b) _ (by nlinarith)
    (fx_nsmul_of_fx _ hbF) hf).2.2.2 _ hg
  set κ : T.M → Ω := KummerFunctionNumerator T S.m a' b / KummerFunctionDenominator T S.m b with hκd
  have hval : ∀ s₀ : Sp Ω, s₀.IsSpecializationOver (k0 K k Ω) → PlaceSpecializesTo C (k0 K k Ω) s₀ S.P₁ V → PlaceSpecializesTo C (k0 K k Ω) s₀ S.P₂ V →
      s₀.SpecializesTo₂ (κ X) (κ (T.red s₀ X)) := fun s₀ h0 c1 c2 =>
    hRg.2 s₀ X h0 (hgt _ (red_rep_mem_torsion_of_diagonal_centre hp hU hT' S hπ hS' x s₀ V h0 c1 c2))
  have hk0E : (k0 K k Ω) ≤ S.E₀ (k0 K k Ω) := fun c hc =>
    le_sup_left (b := C.ptF (k0 K k Ω) S.P₂) (IntermediateField.subset_adjoin K _ (Or.inl hc))
  have hinv : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ S.E₀ (k0 K k Ω), σ c = c) → σ (κ X) = κ X := by
    intro σ hσ
    have hσk : ∀ c ∈ (k0 K k Ω), σ c = c := fun c hc => hσ c (hk0E hc)
    have e1 : κ (σ • X) = σ (κ X) := (hRg.1 X hgX).2.2 σ hσk
    have hc := galoisMovesByTorsionPoint_holds p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x σ hσ
    have e2 : κ (σ • X) = T.ee S.m (σ • X - X) a' * κ X := by
      have := kummerFunction_quotient_add hT' S.m a' b (σ • X - X) X hma' hc
      rw [show X + (σ • X - X) = σ • X by abel] at this
      exact this
    rw [← e1, e2, hee _ hc, hperp σ hσ, one_mul]
  have hflE : T.fl (S.m • X) ≤ S.E₀ (k0 K k Ω) := by
    set y₁ : T.M := Quotient.out (S.π₁ S.P₁) with hy₁d
    set y₂ : T.M := Quotient.out (S.π₂ S.P₂) with hy₂d
    have hy₁ : S.π₁ S.P₁ = ZarhinThetaJacobians.cl T y₁ := (QuotientAddGroup.out_eq' _).symm
    have hy₂ : S.π₂ S.P₂ = ZarhinThetaJacobians.cl T y₂ := (QuotientAddGroup.out_eq' _).symm
    have hX : S.m • X - (y₁ + y₂) ∈ T.Λ := by
      rw [← PadicSections.G.PointFieldHomFixed.cl_eq_iff]
      have e0 : ZarhinThetaJacobians.cl T X = x.1 := QuotientAddGroup.out_eq' _
      have := x.2
      rw [← e0] at this
      rw [show ZarhinThetaJacobians.cl T (y₁ + y₂) = ZarhinThetaJacobians.cl T y₁ + ZarhinThetaJacobians.cl T y₂ from rfl, ← hy₁, ← hy₂, ← this]
      rfl
    have e : S.m • X = (y₁ + y₂) + (S.m • X - (y₁ + y₂)) := by abel
    rw [e]
    refine (fl_add_le_of_mem_lattice hT' _ _ hX).trans ((fl_add_le_sup hT' y₁ y₂).trans (sup_le_sup ?_ ?_))
    · exact (hS'.2.2.1 S.P₁ y₁ hy₁).1
    · exact (hS'.2.2.2.1 S.P₂ y₂ hy₂).1
  have hsep : IsSeparable (S.E₀ (k0 K k Ω)) (κ X) := by
    refine sep_sup (S.E₀ (k0 K k Ω)) (k0 K k Ω) (T.fl X) hk0E (fun z hz => ?_) _ (hRg.1 X hgX).1
    exact isSeparable_of_intermediateField_le _ _ hflE z (hT'.o12 S.m hm X z hz)
  have hE0 : κ X ∈ S.E₀ (k0 K k Ω) := (c0_of p K k Ω hp hU).2.2.2 _ (κ X) hinv hsep
  have hG : G2 C C (k0 K k Ω) S.P₁ S.P₂ := hS'.2.2.2.2.2.1
  have hmemP : κ X ∈ C.ptF (C.ptF (k0 K k Ω) S.P₂) S.P₁ := pointField_sup_le_pointField_pointField C _ S.P₁ S.P₂ hE0
  obtain ⟨φ, ⟨hφ, hφv⟩, -⟩ :=
    (((genericValuesStatement_holds p K k Ω hp hU C hC0 (C.ptF (k0 K k Ω) S.P₂)).2 S.P₁).2.1 hG.2 _ hmemP).1
  obtain ⟨c, -, hc⟩ := (hRc2 p K k Ω hp hU C C hC0 hC0 S.P₁ V S.P₂ V hG hV hV φ hφ).2
    (fun s₀ ⟨h0, c1, c2⟩ => by rw [hφv]; exact (hval s₀ h0 c1 c2).1)
  have v1 : κ (T.red s X) = c := by
    have := hc s ⟨hs, h1, h2⟩; rw [hφv] at this
    exact SpecializationComposition.to_unique s (hval s hs h1 h2) this
  have v2 : κ (T.red s' X) = c := by
    have := hc s' ⟨hs', h1', h2'⟩; rw [hφv] at this
    exact SpecializationComposition.to_unique s' (hval s' hs' h1' h2') this
  have hne : κ (T.red s X) ≠ 0 := div_ne_zero (hft _ htor) (hgt _ htor)
  have e3 : κ (T.red s' X) = T.ee S.m t a' * κ (T.red s X) := by
    have := kummerFunction_quotient_add hT' S.m a' b t (T.red s X) hma' ht
    rw [show T.red s X + t = T.red s' X by rw [htd]; abel] at this
    exact this
  rw [v1, v2] at e3
  rw [← hee t ht]
  have hc0 : c ≠ 0 := v1 ▸ hne
  have : (T.ee S.m t a' - 1) * c = 0 := by rw [sub_mul, one_mul, ← e3, sub_self]
  rcases mul_eq_zero.1 this with h' | h'
  · exact sub_eq_zero.1 h'
  · exact absurd h' hc0

end PadicSections.G
