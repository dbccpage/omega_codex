import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.BeyondCliffordBound

namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
theorem cliffordRefinedBound_holds (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : CliffordRefinedBound k := by
  intro M _ _ n m f hn hm hf a
  have c := cliffordBound_holds k M n m f hn (by omega) hf a
  obtain ⟨_, _, _, rfl⟩ := hn
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have ⟨h1, h2⟩ := And.intro (succ_le_dim_baseDivisor_of_linearIndependent f hf) (deg_linearSystemDivisor (k := k) f)
  have ⟨h3, h4⟩ := And.intro (riemann_roch₂ (linearSystemDivisor k f)) (cliffordInequality_holds₂ k M (linearSystemDivisor k f))
  refine ⟨fun d => by omega, fun d => by_contra fun o => ?_⟩
  obtain ⟨u, hu, v⟩ := (dim_riemannRoch_pos_iff _).1 ((cl_i (linearSystemDivisor k f)).subst (motive := (0 < ·)) (by omega))
  have w : ∀ i, f i * u ∈ WW (0 : Dv k M) := fun i => .inr fun V => by
    have ⟨a1, a2⟩ := And.intro (v V) (iInf_ord_le_ord V f i)
    rw [Finsupp.sub_apply, form_divisor_apply_eq_formOrder, baseDivisor_apply_eq_neg_iInf_ord] at a1
    rw [ordw_mul_eq_ord_add_ordw V (hf.ne_zero i) hu, ordw_eq_ord_add_ordw_one V hu, Finsupp.zero_apply]
    omega
  have y := (canonicalMapDegree_holds k M (by omega)).2.1 (top_unique (a.ge.trans (IntermediateField.adjoin.mono _ _ _ fun z ⟨i, j, e⟩ => ⟨_, w i, _, w j, e.trans (mul_div_mul_right _ _ hu).symm⟩)))
  have := two_mul_lt_dim_riemannRochSpace_add_self hm (fun A b e => by_contra fun x => by
    have ⟨a1, a2⟩ := And.intro (riemann_roch₂ A) (cliffordInequality_holds₂ k M A)
    obtain ⟨g, g0, g1⟩ | ⟨g, g0, g1⟩ | g := cliffordEqualityCase_holds₂ k M A (by omega) (by omega) (by omega)
    · have := deg_principal_divisor_eq_zero₂ (k := k) g
      rw [show dv k g = -A from Finsupp.ext g1, deg_neg] at this
      omega
    · have := deg_form_divisor_eq_two_genus_sub_two (k := k) g0
      rw [show dw k g = A from Finsupp.ext g1] at this
      omega
    exact y g) (h2 ▸ d) h1
  have ⟨a1, a2⟩ := And.intro (riemann_roch₂ (linearSystemDivisor k f + linearSystemDivisor k f)) (cliffordInequality_holds₂ k M (linearSystemDivisor k f + linearSystemDivisor k f))
  rw [deg_add] at a1 a2
  omega
end ProPGrothendieck.FreeGroupTowers
