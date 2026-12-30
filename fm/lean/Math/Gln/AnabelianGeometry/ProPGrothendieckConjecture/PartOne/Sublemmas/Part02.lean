import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Reduction

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
open scoped Classical
theorem b1_alg {k E : Type} [Field k] [Field E] [Algebra k E] {t z : E} (ht : Transcendental k t) (al : Algebra.IsAlgebraic k⟮t⟯ E) (hz : Transcendental k z) : Algebra.IsAlgebraic k⟮z⟯ E := by
  have d : IsTranscendenceBasis k ![t] := (show AlgebraicIndependent k ![t] from algebraicIndependent_unique_type_iff.2 ht).isTranscendenceBasis_iff_isAlgebraic.2
    (isAlgebraic_adjoin_iff_top.1 (by rwa [Matrix.range_cons_empty]))
  have i : AlgebraicIndependent k ![z] := algebraicIndependent_unique_type_iff.2 hz
  have b := (i.isTranscendenceBasis_of_trdeg_le_of_finite d.cardinalMk_eq_trdeg.ge).isAlgebraic_field
  rwa [Matrix.range_cons_empty] at b
theorem card_subspace_zmod_eq_pow {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] (P : (E → ZMod q) → Prop) (h0 : P 0) (ha : ∀ s s', P s → P s' → P (s + s')) (hs : ∀ (c : ZMod q) s, P s → P (c • s)) : ∃ t, Nat.card {s // P s} = q ^ t := by
  let W : Submodule (ZMod q) (E → ZMod q) := ⟨⟨⟨{s | P s}, fun {s s'} => ha s s'⟩, h0⟩, fun c {s} => hs c s⟩
  have e := Module.natCard_eq_pow_finrank (K := ZMod q) (V := W)
  rw [Nat.card_zmod] at e
  exact ⟨_, e⟩
theorem b1_holds : B1 := by
  intro l _ Ω κ F _ _ _ _ b M q hq ql hlt ur
  have hF := M.ff.1
  have ht := M.ff.2.1
  have ru : ∃ M₀ : GaussModel b F, ∀ M', M₀.ValuationRangeLe M' → M'.HasLocalUnitUpToPowers q := by
    have : IsAlgClosed Ω := b.ok.1.1
    have : CharZero Ω := b.j.charZero
    have hB := PadicSections.V.CBaseT_base
    obtain ⟨t0, ht0, halg0⟩ := hF.2.1
    have : FiniteDimensional Ω⟮M.t⟯ F := finiteDimensional_adjoin_of_isAlgebraic hF (b1_alg ht0 halg0 ht)
    obtain ⟨R, hRk, hR⟩ := exists_finite_representatives_mod_pow (Ω := Ω) (F := F) picTorsionFiniteCharZeroOrFinite_holds hF hq.pos
    have hLu : ∀ f0 ∈ R, ∃ S : Finset (Ω × Ω × ℤ), ∀ V : ValuationSubring F,
        (∀ c, algebraMap Ω F c ∈ V ↔ c ∈ b.O) → ∃ r ∈ S,
          V.valuation (f0 ^ (Module.finrank Ω⟮M.t⟯ F).factorial) =
            V.valuation (algebraMap Ω F r.1 * (M.t - algebraMap Ω F r.2.1) ^ r.2.2) :=
      fun f0 hf0 => hLu l Ω κ F b M.t f0 hF ht (hRk f0 hf0).choose_spec.1
    choose S hS using hLu
    let T : Set (ValuationSubring F) := {V | LiesOverGaussPoint₂ b M.t V} ∪
      ⋃ x : R, ⋃ r ∈ S x.1 x.2, ({V | LiesOverGaussPoint₂ b (PowerMonomialQuotient M.t x.1 (Module.finrank Ω⟮M.t⟯ F).factorial r) V} ∪
        {V | LiesOverGaussPoint₂ b (PowerMonomialQuotient M.t x.1 (Module.finrank Ω⟮M.t⟯ F).factorial r)⁻¹ V})
    have hTfin : T.Finite :=
      (finite_liesOverGaussPoint hM0 hF M.t).union (Set.finite_iUnion fun x =>
        Set.Finite.biUnion (S x.1 x.2).finite_toSet fun r _ =>
          (finite_liesOverGaussPoint hM0 hF _).union (finite_liesOverGaussPoint hM0 hF _))
    have hTgs : ∀ V ∈ T, ∃ u, LiesOverGaussPoint₂ b u V := by
      rintro V (hV | hV)
      · exact ⟨M.t, hV⟩
      · obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hV
        obtain ⟨r, -, hr⟩ := Set.mem_iUnion₂.1 hx
        rcases hr with hr | hr
        · exact ⟨_, hr⟩
        · exact ⟨_, hr⟩
    let k0 : PadicSections.G.SectionDatumSenTheory.FinitePadicSubfield l := ⟨⊥, inferInstance⟩
    obtain ⟨t', -, ht', hT'⟩ := hM5 l Ω κ F b k0 M.t T hF ht hTfin hTgs
    obtain ⟨M₀, hMt, -⟩ := ((hM0 l Ω F).2 κ b).2.2 t' hF ht'
    have hTM : ∀ V ∈ T, V ∈ Set.range M₀.V := fun V hV =>
      (M₀.ff.2.2.2 V).1 (by rw [hMt]; exact hT' V hV)
    refine ⟨M₀, fun M' hle => ?_⟩
    intro f hKk hPw w
    obtain ⟨f0, hf0R, x, hx0, rfl⟩ := hR f hKk
    have hPw0 := local_power_of_mul_pow hx0 hPw
    obtain ⟨h, h1, h2⟩ := exists_local_root hDm hM2 hB M' w ht hq hlt (hRk f0 hf0R) hPw0 (S f0 hf0R)
      (hS f0 hf0R) (fun r hr V hV => hle (hTM V (Or.inr (Set.mem_iUnion.2
        ⟨⟨f0, hf0R⟩, Set.mem_iUnion₂.2 ⟨r, hr, hV⟩⟩))))
    refine ⟨h * x, fun w' hw' => ?_, fun Q hQ => ?_⟩
    · rw [mul_pow_div_mul_pow_cancel hx0]; exact h1 w' hw'
    · rw [mul_pow_div_mul_pow_cancel hx0]; exact h2 Q hQ
  obtain ⟨M₀, h₀⟩ := ru
  refine ⟨M₀, fun M' le g g' hg hg' => ?_⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hSm := (hM2 l Ω κ F b M').1
  haveI := (hM3 l Ω κ F b M').1.fintype
  obtain ⟨t, ht⟩ : ∃ t, Nat.card {s : M'.SpecialFibrePlace → ZMod q // M'.IsFlow₂ s} = q ^ t := by
    rw [flows_equiv_graph_flows M' hSm q]
    exact card_subspace_zmod_eq_pow _ ⟨fun v => by simp, fun v => by simp⟩
      (fun s s' h h' => ⟨fun v => by simp [Finset.sum_add_distrib, h.1 v, h'.1 v], fun v => by simp [Finset.sum_add_distrib, h.2 v, h'.2 v]⟩)
      (fun c s h => ⟨fun v => by simp [← Finset.mul_sum, h.1 v], fun v => by simp [← Finset.mul_sum, h.2 v]⟩)
  obtain ⟨e, fl⟩ := third_auxiliary_statement_holds l Ω κ F b M' q t g g' hq ql hg hg' (h₀ M' le) ht
  have z : ∀ s : M'.SpecialFibrePlace → ZMod q, M'.IsFlow₂ s → s = 0 := fun s hs => by
    obtain ⟨f, s', kk, os, es⟩ := fl s hs
    funext w
    rw [es w]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (ur M' f s' kk os w)
  have t0 : t = 0 := by
    haveI : Subsingleton {s : M'.SpecialFibrePlace → ZMod q // M'.IsFlow₂ s} := ⟨fun a c => Subtype.ext ((z a a.2).trans (z c c.2).symm)⟩
    have h1 : Nat.card {s : M'.SpecialFibrePlace → ZMod q // M'.IsFlow₂ s} ≤ 1 := Finite.card_le_one_iff_subsingleton.2 inferInstance
    rw [ht] at h1
    by_contra h
    have := Nat.one_lt_pow h hq.one_lt
    omega
  rw [t0] at e
  simpa using e
end ProPGrothendieck.PlaceModelReduction.L.K
