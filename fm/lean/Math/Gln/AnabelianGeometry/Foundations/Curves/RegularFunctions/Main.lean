import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularFunctions.ValueAtPlace
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem regularFunctions_of_specialFibre_aux (hM2 : M2) : M4 := by
  intro l _ Ω κ F _ _ _ _ b M S hS
  have : IsAlgClosed κ := b.ok.1.2.1
  have : IsAlgClosed Ω := LtL_algClosed b
  obtain ⟨hEq, -, hW⟩ := hM2 l Ω κ F b M
  by_contra hne
  push Not at hne
  obtain ⟨hS0, hSu⟩ := hne
  have hpl : ∀ i, Nonempty (HPlace κ (M.Fb i)) := fun i => by
    obtain ⟨-, -, -, -, hinf, -⟩ := PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1
    exact hinf.nonempty
  let Pp : Finset (Fin M.n) → Prop := fun X => (∀ j ∈ X, j ∉ S) ∧ X.Nonempty ∧
    ∀ w w' : M.SpecialFibrePlace, M.SameChartValues w w' → w.1 ∈ X → w'.1 ∈ X
  have hPc : Pp (Finset.univ.filter fun j => j ∉ S) := by
    refine ⟨fun j hj => (Finset.mem_filter.1 hj).2, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem S).1 hSu
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    · intro w w' h hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h' => ?_⟩
      exact (Finset.mem_filter.1 hw).2 (hS w' w (hEq.symm h) h')
  obtain ⟨S', hS'mem, hmin⟩ := Finset.exists_min_image (Finset.univ.filter Pp) Finset.card
    ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hPc⟩⟩
  obtain ⟨hS'S, ⟨j₁, hj₁⟩, hS'cl⟩ := (Finset.mem_filter.1 hS'mem).2
  obtain ⟨i₀, hi₀⟩ := hS0
  obtain ⟨P₀⟩ := hpl i₀
  obtain ⟨Q₀, hQ₀⟩ := (hW ⟨i₀, P₀⟩).1
  obtain ⟨P₁⟩ := hpl j₁
  obtain ⟨Q₁, hQ₁⟩ := (hW ⟨j₁, P₁⟩).1
  have hnot : ∀ w : M.SpecialFibrePlace, w.1 ∈ S' → ¬ M.PlaceReducesTo₂ Q₀ w := fun w hw h =>
    hS'S _ hw (hS ⟨i₀, P₀⟩ w (((hW ⟨i₀, P₀⟩).2.1 Q₀ w hQ₀).1 h) hi₀)
  have hQne : Q₁ ≠ Q₀ := fun h => hnot ⟨j₁, P₁⟩ hj₁ (h ▸ hQ₁)
  obtain ⟨-, hu, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base Ω F M.ff.1
  obtain ⟨g, hRR, -⟩ := riemannRoch_exists_section_basePointFree (K := Ω) M.ff.1
  obtain ⟨f, E, ⟨hf0, hfE⟩, hED⟩ :=
    hRR (Finsupp.single Q₀ ((g : ℤ) + 1) - Finsupp.single Q₁ 1) (by
      rw [divisor_deg_sub₄, divisor_deg_single₃, divisor_deg_single₃, hdeg1, hdeg1]; push_cast; linarith)
  have hEv : ∀ Q, Q ≠ Q₀ → 0 ≤ E Q ∧ (Q = Q₁ → 1 ≤ E Q) := by
    intro Q hQ
    have h := Finsupp.le_def.1 hED Q
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.coe_zero,
      Pi.zero_apply, Finsupp.single_apply, if_neg (Ne.symm hQ)] at h
    by_cases h1 : Q₁ = Q
    · subst h1; simp only [if_true] at h; exact ⟨by omega, fun _ => by omega⟩
    · simp only [if_neg h1] at h; exact ⟨by omega, fun h2 => absurd h2.symm h1⟩
  have hfmem : ∀ Q, Q ≠ Q₀ → f ∈ Q.1 := by
    intro Q hQ
    obtain ⟨t, ht⟩ := hu Q
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hEv Q hQ).1
    rw [← Q.1.valuation_le_one_iff, hfE Q t ht, hn, zpow_natCast]
    exact pow_le_one₀ zero_le ht.1.le
  have hf1 : Q₁.1.valuation f < 1 := by
    obtain ⟨t, ht⟩ := hu Q₁
    have h1 := (hEv Q₁ hQne).2 rfl
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hEv Q₁ hQne).1
    rw [hfE Q₁ t ht, hn, zpow_natCast]
    exact pow_lt_one₀ zero_le ht.1 (by omega)
  choose c hc using fun j => LtL_holds M j f hf0
  have hcne : ∀ j, c j ≠ 0 := fun j h => by
    have := hc j; rw [h, map_zero, zero_mul, map_zero] at this; exact zero_ne_one this
  obtain ⟨i₁, hi₁, hmin1⟩ := Finset.exists_min_image S' (fun j => b.O.valuation (c j)) ⟨j₁, hj₁⟩
  set gg := algebraMap Ω F (c i₁) * f with hgg
  have hgV : ∀ j ∈ S', gg ∈ M.V j := by
    intro j hj
    have hq : c i₁ / c j ∈ b.O := by
      rw [← b.O.valuation_le_one_iff, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hcne j)))).2 (hmin1 j hj)
    have hG : LiesOverGaussPoint₂ b M.t (M.V j) := (M.ff.2.2.2 (M.V j)).2 ⟨j, rfl⟩
    have h1 : algebraMap Ω F (c i₁ / c j) ∈ M.V j := (hG.1 _).2 hq
    have h2 : algebraMap Ω F (c j) * f ∈ M.V j := ((M.V j).valuation_le_one_iff _).1 (hc j).le
    have h3 : gg = algebraMap Ω F (c i₁ / c j) * (algebraMap Ω F (c j) * f) := by
      rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ (hcne j)]
    rw [h3]; exact (M.V j).mul_mem _ _ h1 h2
  have hgi₁ : M.red i₁ gg ≠ 0 := by
    have hm : gg ∈ M.V i₁ := hgV i₁ hi₁
    have hu1 : IsUnit (⟨gg, hm⟩ : M.V i₁) := ((M.V i₁).valuation_eq_one_iff _).2 (hc i₁)
    simp only [GaussModel.red, dif_pos hm]
    exact (hu1.map (M.R i₁)).ne_zero
  have hK : ∀ w : M.SpecialFibrePlace, w.1 ∈ S' → ∃ c0, (∀ w', M.SameChartValues w w' → Val w'.2 (M.red _ gg) c0) ∧
      ∀ Q, M.PlaceReducesTo₂ Q w → ∃ c' : b.O, Val Q gg c'.1 ∧ b.r c' = c0 := by
    intro w hw
    refine (hW w).2.2 gg (fun Q hQ => ?_) (fun w' h => hgV _ (hS'cl w w' h hw))
    have hQ0 : Q ≠ Q₀ := fun h => hnot w hw (h ▸ hQ)
    exact Q.1.mul_mem _ _ (Q.2.1 _) (hfmem Q hQ0)
  have hK2 : ∀ w : M.SpecialFibrePlace, w.1 ∈ S' → M.red w.1 gg ≠ 0 → ∃ c0, c0 ≠ 0 ∧
      (∀ w', M.SameChartValues w w' → Val w'.2 (M.red _ gg) c0) ∧
      ∀ Q, M.PlaceReducesTo₂ Q w → ∃ c' : b.O, Val Q gg c'.1 ∧ b.r c' = c0 := by
    intro w hw hr
    obtain ⟨c0, h1, h2⟩ := hK w hw
    obtain ⟨z, hz⟩ := exists_eq_const_of_forall_place_mem (M.rd w.1).1 (M.red w.1 gg) (fun P =>
      mem_of_val_at_place ((hK ⟨w.1, P⟩ hw).choose_spec.1 ⟨w.1, P⟩ (hEq.refl _)))
    have hv := h1 w (hEq.refl _)
    rw [hz] at hv
    have hcz := val_algebraMap_eq hv
    refine ⟨c0, ?_, h1, h2⟩
    rw [hcz]; rintro rfl; rw [map_zero] at hz; exact hr hz
  let T := S'.filter fun j => M.red j gg ≠ 0
  have hTP : Pp T := by
    refine ⟨fun j hj => hS'S j (Finset.mem_filter.1 hj).1, ⟨i₁, Finset.mem_filter.2 ⟨hi₁, hgi₁⟩⟩, ?_⟩
    intro w w' h hw
    obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
    obtain ⟨c0, hc0, h1, -⟩ := hK2 w hw1 hw2
    exact Finset.mem_filter.2 ⟨hS'cl w w' h hw1, ne_zero_of_val_ne_zero (h1 w' h) hc0⟩
  have hTS : T = S' := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (hmin T (Finset.mem_filter.2 ⟨Finset.mem_univ _, hTP⟩))
  have hj₁T : j₁ ∈ T := hTS ▸ hj₁
  obtain ⟨c0, hc0, -, h2⟩ := hK2 ⟨j₁, P₁⟩ hj₁ (Finset.mem_filter.1 hj₁T).2
  obtain ⟨c', hc'1, hc'2⟩ := h2 Q₁ hQ₁
  have hg1 : Q₁.1.valuation gg < 1 := by
    rw [hgg, map_mul, Q.PoleBoundCriterion.valuation_algebraMap_eq_one₃ Q₁ (hcne i₁), one_mul]; exact hf1
  have hc'0 : c'.1 = 0 := val_eq_zero_of_valuation_lt_one hc'1 hg1
  have : c' = 0 := Subtype.ext hc'0
  rw [this, map_zero] at hc'2
  exact hc0 hc'2.symm

theorem regularFunctions_of_specialFibre (hM2 : M2) : M4 := regularFunctions_of_specialFibre_aux hM2

end PadicSections.G.LocalCurveModels
