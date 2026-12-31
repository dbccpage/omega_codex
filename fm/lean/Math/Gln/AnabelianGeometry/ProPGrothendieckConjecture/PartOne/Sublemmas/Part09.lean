import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Part10

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem c2_inj (M : GaussModel b F) {q : ℕ} (hq : q.Prime) (ur : IsUnramifiedOnSpecialFibres b F q) (i : Fin M.n) (hi : ∀ f, HasDivisibleDivisor₂ Ω q f → isPowerNearValuation (M.V i) q f → ∃ h : F, h ^ q = f) :
    ∃ Φ : Pic0Tors Ω F q → Pic0Tors κ (M.Fb i) q, Function.Injective Φ := by
  have aΩ : IsAlgClosed Ω := b.ok.1.1
  have aκ : IsAlgClosed κ := b.ok.1.2.1
  have D : ∀ x : Pic0Tors Ω F q, ∃ (y : Pic0Tors κ (M.Fb i) q) (f : F) (E : HDiv Ω F) (hE : E ∈ DegreeZeroDivisors Ω F) (c : Ω) (G : HDiv κ (M.Fb i)) (hG : G ∈ DegreeZeroDivisors κ (M.Fb i)),
      IsPrincipalDivisorOf f (q • E) ∧ x.1 = QuotientAddGroup.mk ⟨E, hE⟩ ∧ IsPrincipalDivisorOf (M.red i (algebraMap Ω F c * f)) (q • G) ∧ y.1 = QuotientAddGroup.mk ⟨G, hG⟩ := fun x => by
    obtain ⟨⟨E, hE⟩, e⟩ := QuotientAddGroup.mk_surjective x.1
    have t : q • (QuotientAddGroup.mk ⟨E, hE⟩ : PicardZero Ω F) = 0 := e ▸ x.2
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at t
    obtain ⟨f, f0, d⟩ := t
    have d' : IsPrincipalDivisorOf f (q • E) := ⟨f0, by rw [AddSubgroup.coe_nsmul] at d; exact d⟩
    obtain ⟨s, os, -⟩ := (scaledResidueOrderFlow_of hM1 hM2 hCn l Ω κ F b M q hq).1 f ⟨E, d'⟩
    obtain ⟨c, G, hG, dG, tG⟩ := exists_divisor_red_eq_nsmul_and_torsion M aκ principalDivisorDegreeZero_holds₂ q hq f s os (ur M f s ⟨E, d'⟩ os) i
    exact ⟨⟨_, tG⟩, f, E, hE, c, G, hG, d', e.symm, dG, rfl⟩
  choose Φ f E hE c G hG d1 d2 d3 d4 using D
  refine ⟨Φ, fun x x' h => ?_⟩
  have heq : (QuotientAddGroup.mk ⟨G x', hG x'⟩ : PicardZero κ (M.Fb i)) = QuotientAddGroup.mk ⟨G x, hG x⟩ := by rw [← d4, ← d4, h]
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at heq
  obtain ⟨g, g0, gD⟩ := heq
  have gD' : IsPrincipalDivisorOf g (G x - G x') := ⟨g0, by
    have : ((-(⟨G x', hG x'⟩ : DegreeZeroDivisors κ (M.Fb i)) + ⟨G x, hG x⟩ : DegreeZeroDivisors κ (M.Fb i)) : HDiv κ (M.Fb i)) = G x - G x' := by
      rw [AddSubgroup.coe_add, AddSubgroup.coe_neg]; exact neg_add_eq_sub _ _
    rw [← this]; exact gD⟩
  obtain ⟨h, -, hv⟩ := exists_valuation_pow_div_sub_one_lt_one M ⟨aΩ, aκ⟩ i q hq (f x) (f x') (c x) (c x') (G x) (G x') g (d3 x) (d3 x') gD'
  obtain ⟨w, hw⟩ := hi _ (hasDivisibleDivisor_div ⟨_, d1 x⟩ ⟨_, d1 x'⟩) ⟨h, hv⟩
  have w0 : w ≠ 0 := fun z => div_ne_zero (d1 x).1 (d1 x').1 (by rw [← hw, z, zero_pow hq.ne_zero])
  have B := curveLemma_CI1_Base Ω F M.ff.1
  obtain ⟨Dw, hDw⟩ := B.2.2.1 w w0
  have e3 : q • Dw = q • E x - q • E x' := principal_divisor_unique B.2.1 (Dv_pow₂ q ⟨w0, hDw⟩) (hw ▸ divisor_div₂ (d1 x) (d1 x'))
  have e4 : Dw = E x - E x' := by
    ext V
    have := DFunLike.congr_fun e3 V
    simp only [Finsupp.smul_apply, Finsupp.sub_apply, nsmul_eq_mul, ← mul_sub] at this
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne_zero) this
  apply Subtype.ext
  rw [d2, d2, eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  refine ⟨w, w0, ?_⟩
  rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, show -E x' + E x = E x - E x' from neg_add_eq_sub _ _, ← e4]
  exact hDw
theorem c2_of (hC1 : C1) : C2 := by
  intro l _ Ω κ F _ _ _ _ b M₀ q hq hl ur tr cov
  have aΩ : IsAlgClosed Ω := b.ok.1.1
  have aκ : IsAlgClosed κ := b.ok.1.2.1
  have zΩ : CharZero Ω := b.j.charZero
  have hF := M₀.ff.1
  obtain ⟨R, hRk, hR⟩ := exists_finite_representatives_mod_pow (Ω := Ω) (F := F) picTorsionFiniteCharZeroOrFinite_holds hF hq.pos
  have hS : ∀ f : F, ∃ S : Set (ValuationSubring F), S.Finite ∧ (∀ V ∈ S, ∃ u, LiesOverGaussPoint₂ b u V) ∧
      (HasDivisibleDivisor₂ Ω q f → (∀ h : F, h ^ q ≠ f) → ∀ M : GaussModel b F, S ⊆ Set.range M.V → GeneraAddUp M → ∃! i, ¬ isPowerNearValuation (M.V i) q f) := fun f => by
    by_cases k : HasDivisibleDivisor₂ Ω q f ∧ ∀ h : F, h ^ q ≠ f
    · obtain ⟨F', _, _, _, _, c, rfl, t'⟩ := cov f k.1 k.2
      obtain ⟨S, a, a', d⟩ := c2_one hC1 M₀ hq hl ur F' c t'
      exact ⟨S, a, a', fun _ _ => d⟩
    · exact ⟨∅, Set.finite_empty, by simp, fun a a' => (k ⟨a, a'⟩).elim⟩
  choose S S1 S2 S3 using hS
  obtain ⟨N, hN⟩ := tr
  let T : Set (ValuationSubring F) := Set.range N.V ∪ ⋃ f ∈ R, S f
  have Tf : T.Finite := (Set.finite_range _).union (R.finite_toSet.biUnion fun f _ => S1 f)
  have Tg : ∀ V ∈ T, ∃ u, LiesOverGaussPoint₂ b u V := by
    rintro V (⟨i, rfl⟩ | h)
    · exact ⟨N.t, (N.ff.2.2.2 _).2 ⟨i, rfl⟩⟩
    · obtain ⟨f, -, h⟩ := Set.mem_iUnion₂.1 h
      exact S2 f V h
  let k0 : PadicSections.G.SectionDatumSenTheory.FinitePadicSubfield l := ⟨⊥, inferInstance⟩
  obtain ⟨t, -, tt, tT⟩ := hM5 l Ω κ F b k0 N.t T hF N.ff.2.1 Tf Tg
  obtain ⟨M, e, pos⟩ := ((hM0 l Ω F).2 κ b).2.2 t hF tt
  have TM : T ⊆ Set.range M.V := fun V h => (M.ff.2.2.2 V).1 (by rw [e]; exact tT V h)
  have sg : GeneraAddUp M := hN M fun V h => TM (Or.inl h)
  have U : ∀ f, HasDivisibleDivisor₂ Ω q f → (∀ h : F, h ^ q ≠ f) → ∃! i, ¬ isPowerNearValuation (M.V i) q f := fun f k n => by
    obtain ⟨f0, m, x, x0, rfl⟩ := hR f k
    have eq : ∀ i, isPowerNearValuation (M.V i) q (f0 * x ^ q) ↔ isPowerNearValuation (M.V i) q f0 := fun i => ⟨fun a => by
      have := isPowerNearValuation_div a (isPowerNearValuation_pow (M.V i) q x0)
      rwa [mul_div_cancel_right₀ _ (pow_ne_zero q x0)] at this, fun a => isPowerNearValuation_mul a (isPowerNearValuation_pow (M.V i) q x0)⟩
    simp only [eq]
    exact S3 f0 (hRk f0 m) (fun h e => n (h * x) (by rw [mul_pow, e])) M (fun V h => TM (Or.inr (Set.mem_biUnion m h))) sg
  have I : ∃ i, ∀ f, HasDivisibleDivisor₂ Ω q f → isPowerNearValuation (M.V i) q f → ∃ h : F, h ^ q = f := by
    by_cases ex : ∃ a, HasDivisibleDivisor₂ Ω q a ∧ ∀ h : F, h ^ q ≠ a
    · obtain ⟨a, ka, na⟩ := ex
      obtain ⟨i, hi, ui⟩ := U a ka na
      refine ⟨i, fun f k c => ?_⟩
      by_contra n
      push_neg at n
      obtain ⟨j, hj, -⟩ := U f k n
      have ij : j ≠ i := fun e => hj (e ▸ c)
      have aj : isPowerNearValuation (M.V j) q a := by
        by_contra z
        exact ij (ui j z)
      have f0 : f ≠ 0 := k.choose_spec.1
      have a0 : a ≠ 0 := ka.choose_spec.1
      have d1 : ¬ isPowerNearValuation (M.V i) q (a / f) := fun z => hi (by
        have := isPowerNearValuation_mul z c
        rwa [div_mul_cancel₀ _ f0] at this)
      have d2 : ¬ isPowerNearValuation (M.V j) q (a / f) := fun z => hj (by
        have := isPowerNearValuation_div aj z
        rwa [show a / (a / f) = f by field_simp] at this)
      have nd : ∀ h : F, h ^ q ≠ a / f := fun h e => d1 (e ▸ isPowerNearValuation_pow _ q fun z => div_ne_zero a0 f0 (by rw [← e, z, zero_pow hq.ne_zero]))
      obtain ⟨m, -, um⟩ := U _ (hasDivisibleDivisor_div ka k) nd
      exact ij ((um j d2).trans (um i d1).symm)
    · push_neg at ex
      exact ⟨⟨0, pos⟩, fun f k _ => ex f k⟩
  obtain ⟨i, hi⟩ := I
  obtain ⟨g, hg⟩ := (curveLemma_CI1_Base Ω F hF).1
  have hg' : ∀ j, ∃ g' : ℕ, IsGenus κ (M.Fb j) g' := fun j => (curveLemma_CI1_Base κ (M.Fb j) (M.rd j).1).1
  choose g' hg' using hg'
  have cκ := ((hM0 l Ω F).2 κ b).1
  have q0 : (q : κ) ≠ 0 := fun z => hl ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 ((CharP.cast_eq_zero_iff κ l q).1 z)).symm
  obtain ⟨-, n1⟩ := picTorsionCardCharZeroOrFinite_holds Ω F (Or.inl zΩ) hF g hg q hq.one_le (Nat.cast_ne_zero.2 hq.ne_zero)
  obtain ⟨f2, n2⟩ := picTorsionCardCharZeroOrFinite_holds κ (M.Fb i) (Or.inr ((hM0 l Ω F).2 κ b).2.1) (M.rd i).1 (g' i) (hg' i) q hq.one_le q0
  obtain ⟨Φ, hΦ⟩ := c2_inj M hq ur i hi
  have le := Nat.card_le_card_of_injective Φ hΦ
  rw [n1, n2, Nat.pow_le_pow_iff_right hq.one_lt] at le
  have s := sg g (fun j => g' j) hg hg'
  have ge : (g' i : ℤ) ≤ g := s ▸ Finset.single_le_sum (f := fun j => (g' j : ℤ)) (fun j _ => Int.natCast_nonneg _) (Finset.mem_univ i)
  have : g' i = g := by omega
  exact ⟨M, i, g, hg, this ▸ hg' i⟩
end ProPGrothendieck.PlaceModelReduction.L.K
