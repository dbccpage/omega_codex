import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LocalPowerRoots.LocalRoot
import Gln.AnabelianGeometry.Foundations.Curves.LocalPowerRoots.FiniteRepresentatives
import Gln.AnabelianGeometry.Foundations.Valuations.MonomialValue.Main
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem finiteDimensional_adjoin_of_isAlgebraic (hF : IsFunField Ω F) {x : F} (hx : Algebra.IsAlgebraic Ω⟮x⟯ F) :
    FiniteDimensional Ω⟮x⟯ F := by
  obtain ⟨s, hs⟩ := hF.1
  have htop : IntermediateField.adjoin Ω⟮x⟯ (s : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ IntermediateField.adjoin Ω (s : Set F) := by rw [hs]; trivial
    have hle : IntermediateField.adjoin Ω (s : Set F) ≤
        (IntermediateField.adjoin Ω⟮x⟯ (s : Set F)).restrictScalars Ω :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ _)
    exact hle hy
  have hfin : FiniteDimensional Ω⟮x⟯ (IntermediateField.adjoin Ω⟮x⟯ (s : Set F)) :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => (hx.isAlgebraic y).isIntegral)
  rw [htop] at hfin
  exact (IntermediateField.topEquiv (F := Ω⟮x⟯) (E := F)).toLinearEquiv.finiteDimensional

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ}

theorem finite_liesOverGaussPoint (hM0 : M0) (hF : IsFunField Ω F) (x : F) : {V | LiesOverGaussPoint₂ b x V}.Finite := by
  by_cases hx : Transcendental Ω x
  · obtain ⟨M, hMt, -⟩ := (hM0 l Ω F).2 κ b |>.2.2 x hF hx
    apply (Set.finite_range M.V).subset
    intro V hV
    have := (M.ff.2.2.2 V).1 (by rw [hMt]; exact hV)
    obtain ⟨i, hi⟩ := this; exact ⟨i, hi⟩
  · have halg : IsAlgebraic Ω x := not_not.1 hx
    obtain ⟨c, rfl⟩ := hF.2.2 x halg
    convert Set.finite_empty
    ext V
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hG
    by_cases hc : c ∈ b.O
    · have := hG.2 c hc; rw [sub_self, map_zero] at this; exact zero_ne_one this
    · have h0 := hG.2 0 b.O.zero_mem
      rw [map_zero, sub_zero] at h0
      exact hc ((hG.1 c).1 ((V.valuation_le_one_iff _).1 h0.le))

end

section

theorem modelExistence_of_picTorsionFinite (hDm : GaussModelUnitStatement) (hM0 : M0) (hM2 : M2) (hM5 : M5) (hFin : PadicSections.V.PicTorsionFiniteCharZeroOrAlgOverFinite) : ModelExistenceStatement := by
  intro l _ Ω κ F _ _ _ _ b hF
  have : IsAlgClosed Ω := LtL_algClosed b
  have : CharZero Ω := b.j.charZero
  have hB := PadicSections.V.CBaseT_base
  obtain ⟨t, ht, halg⟩ := hF.2.1
  have : FiniteDimensional Ω⟮t⟯ F := finiteDimensional_adjoin_of_isAlgebraic hF halg
  set ν := Module.finrank Ω⟮t⟯ F with hν
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max ν l + 1)
  have hlt : ν < p := by omega
  have hpl : p ≠ l := by intro h; omega
  obtain ⟨R, hRk, hR⟩ := exists_finite_representatives_mod_pow (Ω := Ω) (F := F) hFin hF hp.pos
  have hLu : ∀ f0 ∈ R, ∃ S : Finset (Ω × Ω × ℤ), ∀ V : ValuationSubring F,
      (∀ c, algebraMap Ω F c ∈ V ↔ c ∈ b.O) → ∃ q ∈ S,
        V.valuation (f0 ^ ν.factorial) =
          V.valuation (algebraMap Ω F q.1 * (t - algebraMap Ω F q.2.1) ^ q.2.2) :=
    fun f0 hf0 => finiteFunctionsForValuationRings_holds l Ω κ F b t f0 hF ht (hRk f0 hf0).choose_spec.1
  choose S hS using hLu
  let T : Set (ValuationSubring F) := {V | LiesOverGaussPoint₂ b t V} ∪
    ⋃ x : R, ⋃ q ∈ S x.1 x.2, ({V | LiesOverGaussPoint₂ b (PowerMonomialQuotient t x.1 ν.factorial q) V} ∪
      {V | LiesOverGaussPoint₂ b (PowerMonomialQuotient t x.1 ν.factorial q)⁻¹ V})
  have hTfin : T.Finite :=
    (finite_liesOverGaussPoint hM0 hF t).union (Set.finite_iUnion fun x =>
      Set.Finite.biUnion (S x.1 x.2).finite_toSet fun q _ =>
        (finite_liesOverGaussPoint hM0 hF _).union (finite_liesOverGaussPoint hM0 hF _))
  have hTgs : ∀ V ∈ T, ∃ u, LiesOverGaussPoint₂ b u V := by
    rintro V (hV | hV)
    · exact ⟨t, hV⟩
    · obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hV
      obtain ⟨q, -, hq⟩ := Set.mem_iUnion₂.1 hx
      rcases hq with hq | hq
      · exact ⟨_, hq⟩
      · exact ⟨_, hq⟩
  let k0 : PadicSections.G.SectionDatumSenTheory.FinitePadicSubfield l := ⟨⊥, inferInstance⟩
  obtain ⟨t', -, ht', hT'⟩ := hM5 l Ω κ F b k0 t T hF ht hTfin hTgs
  obtain ⟨M, hMt, -⟩ := ((hM0 l Ω F).2 κ b).2.2 t' hF ht'
  have hTM : ∀ V ∈ T, V ∈ Set.range M.V := fun V hV =>
    (M.ff.2.2.2 V).1 (by rw [hMt]; exact hT' V hV)
  refine ⟨p, hp, hpl, M, fun M' hle => ?_⟩
  intro f hKk hPw w
  obtain ⟨f0, hf0R, x, hx0, rfl⟩ := hR f hKk
  have hPw0 := local_power_of_mul_pow hx0 hPw
  obtain ⟨h, h1, h2⟩ := exists_local_root hDm hM2 hB M' w ht hp hlt (hRk f0 hf0R) hPw0 (S f0 hf0R)
    (hS f0 hf0R) (fun q hq V hV => hle (hTM V (Or.inr (Set.mem_iUnion.2
      ⟨⟨f0, hf0R⟩, Set.mem_iUnion₂.2 ⟨q, hq, hV⟩⟩))))
  refine ⟨h * x, fun w' hw' => ?_, fun Q hQ => ?_⟩
  · rw [mul_pow_div_mul_pow_cancel hx0]; exact h1 w' hw'
  · rw [mul_pow_div_mul_pow_cancel hx0]; exact h2 Q hQ

end
end PadicSections.G.LocalCurveModels
