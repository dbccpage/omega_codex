import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InducedSystem

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.Twisted (eW Outer)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry)
open Module (finrank)
open GeneralLinearForms.Main.Top

namespace Lists
theorem split {d : ℕ} {f : ℂˣ → ℂ} (h : Automorphic.IsChar d f) : ∃ a : Multiset (ℂ → ℂ),
    (∀ χ ∈ a, (χ 0 = 1 ∧ ∀ ζ ζ', χ (ζ + ζ') = χ ζ * χ ζ') ∧ χ (2 * Real.pi * I) = 1) ∧ ∀ ζ, a.sum ζ = f (expUnit₃ ζ) := by
  refine Automorphic.Curve.char_induction (P := fun _ f => ∃ a : Multiset (ℂ → ℂ),
    (∀ χ ∈ a, (χ 0 = 1 ∧ ∀ ζ ζ', χ (ζ + ζ') = χ ζ * χ ζ') ∧ χ (2 * Real.pi * I) = 1) ∧ ∀ ζ, a.sum ζ = f (expUnit₃ ζ)) h ⟨0, by simp, by simp⟩ ?_ ?_
  · rintro _ _ f g - - ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
    exact ⟨a + b, fun χ m => (Multiset.mem_add.1 m).elim (a1 χ) (b1 χ), fun ζ => by simp [a2, b2]⟩
  intro d ρ _ _ s
  choose c hc using fun u => s (ρ u) fun g => (Commute.all u g).map ρ
  have e (u) : c u = ρ u 0 0 := by simp [hc]
  have one : c 1 = 1 := by simp [e]
  refine ⟨.replicate (d + 1) fun ζ => c (expUnit₃ ζ), fun χ m => ?_, fun ζ => by simp [hc]; ring⟩
  obtain rfl := Multiset.eq_of_mem_replicate m
  refine ⟨⟨?_, fun ζ ζ' => ?_⟩, ?_⟩
  · exact (congrArg c (Units.ext exp_zero)).trans one
  · show c _ = c _ * c _
    rw [show expUnit₃ (ζ + ζ') = expUnit₃ ζ * expUnit₃ ζ' from Units.ext (exp_add ..), e, map_mul, hc, hc]
    simp [mul_comm]
  · exact (congrArg c (Units.ext exp_two_pi_mul_I)).trans one

theorem outer : ∃ w, Outer w :=
  ⟨⟨Units.mk0 ⟨0, 0, 1, 0⟩ fun h => one_ne_zero (congrArg QuaternionAlgebra.imJ h), .inr ⟨rfl, rfl⟩⟩, (Twisted.Weil.outer_iff _).2 ⟨rfl, rfl⟩⟩

theorem half {z : ℂ} (h : ex z (2 * Real.pi * I) = 1) : ∃ m : ℤ, 2 * z.re = m := by
  obtain ⟨m, hm⟩ := exp_eq_one_iff.1 h
  have := congrArg im hm
  simp at this
  exact ⟨m, mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩
end Lists

theorem s_lists (Z : Scene) (k : Type) [Field k] [NumberField k] : St_lists Z k := by
  intro _ φ γ t
  have X := s_ex
  have n := GoodFieldModel.s_nat Z.M Z.P Z.liftingCondition
  have := Automorphic.Curve.finite_cosets (Z.M.isOpen k)
  let := Fintype.ofFinite (Z.M.Z ⧸ Z.M.H k)
  obtain ⟨d, c⟩ := t.1
  refine ⟨fun w o => ?_, ?_⟩
  · rw [Automorphic.Curve.ind_eq]
    exact Finset.sum_eq_zero fun x _ => dite_eq_right fun m => IsTotallyComplex.complexEmbedding_not_isReal _ ((GoodFieldModel.Arch.mem n k _ w).1 m o)
  have mem (x : Z.M.Z) (u : ℂˣ) : x⁻¹ * Z.P.ι (FiniteCoverTheory.toWeil u) * x ∈ Z.M.H k := (GoodFieldModel.Arch.mem n k x _).2 fun o =>
    absurd o ((Twisted.Weil.inner _).2 ⟨log u, congrArg FiniteCoverTheory.toWeil (Units.ext (exp_log u.ne_zero).symm)⟩)
  choose a a1 a2 using fun x : Z.M.Z ⧸ Z.M.H k => Lists.split (c.comp
    (((MulAut.conj x.out).symm.toMonoidHom.comp (Z.P.ι.comp FiniteCoverTheory.toWeil).toMonoidHom).codRestrict _ (mem x.out))
    (Continuous.subtype_mk (show Continuous fun u => x.out⁻¹ * Z.P.ι (FiniteCoverTheory.toWeil u) * x.out by fun_prop) _))
  replace a2 (x ζ) : extend φ (x.out⁻¹ * Z.P.ι (eW ζ) * x.out) = (a x).sum ζ := (dite_eq_left (mem _ _)).trans (a2 x ζ).symm
  obtain ⟨wa, -, -, ψ, tψ, e, -⟩ := s_over Z k φ γ d t c
  obtain ⟨Y, hY⟩ := (Descent.was ℚ).toI _ wa
  obtain ⟨L, hL, -⟩ := (exact_transfers_aux_one ℚ).2.2.1 Y _ hY
  have tx' (l : Multiset ℂ) (ζ) : (l.map ex).sum ζ = tx l ζ := by
    unfold tx; induction l using Multiset.induction_on <;> simp [*]
  have all := X.chars (∑ x, a x) ((L (Z.P.b ℚ (1 : Z.M.Z))).map ex) (fun χ m => by
      rcases Multiset.mem_add.1 m with m | m
      · obtain ⟨x, -, m⟩ := Multiset.mem_sum.1 m
        exact (a1 x χ m).1
      · obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
        exact ⟨by simp [ex], X.add_r _⟩) (funext fun ζ => by
      rw [tx', ← Z.P.named ℚ ψ _ L tψ hL 1 ζ, e, inv_one, one_mul, mul_one, Automorphic.Curve.ind_eq, Multiset.sum_sum, Finset.sum_apply]
      simp only [a2])
  have lift (x) : ∃ l : Multiset ℂ, l.map ex = a x := by
    refine ⟨(a x).map (Function.invFun ex), ?_⟩
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun χ m => ?_).trans (Multiset.map_id _)
    obtain ⟨z, -, h⟩ := Multiset.mem_map.1 (all ▸ Multiset.mem_sum.2 ⟨x, Finset.mem_univ x, m⟩)
    exact Function.invFun_eq ⟨z, h⟩
  choose l hl using lift
  have li : Lists Z k φ fun σ => l ((Z.P.b k).symm σ) := fun x ζ => by
    beta_reduce
    rw [Equiv.symm_apply_apply, ← tx', hl, ← a2]
    exact Twisted.Arch.coset c.map_conj (Quotient.out_eq _).symm _
  have on (σ) : ∃ x : Z.M.Z, Z.P.b k x = σ := ⟨((Z.P.b k).symm σ).out, by simp⟩
  refine ⟨_, fun l' => ⟨fun h => funext fun σ => ?_, fun h => h ▸ li⟩, fun ζ => ?_, fun σ => ⟨?_, fun z m => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := on σ
    exact X.auxiliaryMapInjective (funext fun ζ => (h x ζ).symm.trans (li x ζ))
  · rw [Automorphic.Curve.ind_eq, ← (Z.P.b k).sum_comp]
    exact Finset.sum_congr rfl fun x _ => by rw [li, QuotientGroup.out_eq']
  · obtain ⟨x, rfl⟩ := on σ
    obtain ⟨w, o⟩ := Lists.outer
    refine X.auxiliaryMapInjective (funext fun ζ => ?_)
    have := li (Z.P.ι w * x) ζ
    rw [show (Z.P.ι w * x)⁻¹ * Z.P.ι (eW ζ) * (Z.P.ι w * x) = x⁻¹ * Z.P.ι (w⁻¹ * eW ζ * w) * x by simp [mul_assoc], (Twisted.Weil.outer w ζ o).2.1, li, n.act,
      Twisted.ac, ite_eq_left o] at this
    refine this.symm.trans ?_
    rw [tx, tx, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp [ex])
  · exact Lists.half (a1 _ _ (hl _ ▸ Multiset.mem_map_of_mem ex m)).2

end GeneralLinearForms.OneLevel
