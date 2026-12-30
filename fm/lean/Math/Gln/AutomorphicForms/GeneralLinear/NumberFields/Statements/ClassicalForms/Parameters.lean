import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.ClassicalForms.DefinitionComparison
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Classical2
open GeneralLinearForms.ClassicalNewforms (sys WeakFunctionalEquation)
open GeneralLinearForms.Local (Has lr)
open GeneralLinearForms.Main.Top

theorem gq [Footing] : Good ℚ := MainStatements₂.goodOf.good.1
theorem atQ [Footing] : Fields.GlobalAt ℚ ∧ Fields.ParameterFreeClauses ℚ := Footing.fields.1.2.2.2.2 ℚ gq
theorem dictionary_rat [Footing] : GoodField₂.GoodFieldProperties ℚ := GoodField₂.formProperties_of_good gq

section
open GaussianFoundations LanglandsGroupTheory GeneralLinearForms.ClassicalNewforms GeneralLinearForms.Link GeneralLinearForms.Link.ST GeneralLinearForms.ClassicalNewforms.RationalAutomorphy GeneralLinearForms.Local
open ModelCorollaries.Statement (Corresponds)
variable {L : Lin} [GaussianFoundations.World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} (Λ : Labels N ℚ)
include Λ

theorem aut [Footing] (hE : Equipped L) (a : IsAbsolute N) (d) (ρ : ClassicalNewforms.Rep Z d) (β : ℕ → Multiset ℂ)
    (h : ∀ᶠ p in cofinite, (ρ (frob N p)).1.charpoly.roots = β p) (i : ModelCorollaries.Statement.IsIrreducible fun z => (ρ z).1) : ∃ Y, Has Y (sys β) ∧ Y.r = 1 := by
  obtain ⟨-, wa, -, cor⟩ := atQ.1.covers
  have k := (corr Λ ρ β).2 h
  obtain ⟨e, he⟩ := ((cor.3 L Θ Z N hE a).2 Λ).1 d i.1
  let r : {r : ModelCorollaries.Statement.Rep Λ.group d // ModelCorollaries.Statement.IsIrreducible fun g => (r g).1} :=
    ⟨ρ.comp (incl Λ), i.1, fun V s => i.2 V fun z => s (into Λ z)⟩
  obtain ⟨⟨f⟩, hf⟩ := e.surjective (Quot.mk _ r)
  obtain ⟨g, hg⟩ := (LanglandsGroupStatements.s_eig ℚ).2 d i.1 (Link.ofReleaseK f)
  refine ⟨⟨1, fun _ => g, 0⟩, ⟨fun _ => rfl, ?_⟩, rfl⟩
  filter_upwards [k, (he f r).1 hf, (Link.ofReleaseK f).S.eventually_cofinite_notMem] with v ⟨⟨u, fr⟩, k⟩ k' n
  exact (LocalInverseRoots.sat_iff fun _ => rfl).2 ⟨fun _ => _, fun _ => hg v n, by rw [← k u fr]; exact (k'.2 u fr).trans (Fin.sum_univ_one fun _ => _).symm⟩

theorem rep [Footing] (hE : Equipped L) (a : IsAbsolute N) (φ : G ℚ 2 → ℂ) (β : ℕ → Multiset ℂ) (c : RamanujanSelberg.IsCuspForm φ) (h : ∀ᶠ v in cofinite, Sat v φ (sys β v)) (fd : FiniteDet (sys β)) :
    ∃ ρ : ClassicalNewforms.Rep Z 2, (∀ t, ρ (Z.real t) = 1) ∧ (ModelCorollaries.Statement.IsIrreducible fun z => (ρ z).1) ∧ ∀ᶠ p : Nat.Primes in cofinite, (ρ (frob N p)).1.charpoly.roots = β p := by
  have F : ModelCorollaries.Statement.Forward ℚ := atQ.1.covers.1
  obtain ⟨f, e⟩ : ∃ f : FormsOfAllRanks.Statement.Eigenform 2 ℚ, ∀ᶠ v in cofinite, (⟨2, two_pos, f⟩ : ModelCorollaries.Statement.CuspFormAnyRank ℚ).params v = sys β v := by
    obtain ⟨E, e⟩ := (LanglandsGroupStatements.s_eig ℚ).1 ⟨2, two_pos, φ, c⟩ (Set.Finite.toFinset h) (sys β) fun v hv => not_not.1 (mt (Set.Finite.mem_toFinset h).2 hv)
    exact ⟨toReleaseK E, (Finset.eventually_cofinite_notMem _).mono e⟩
  let π : ModelCorollaries.Statement.CuspFormAnyRank ℚ := ⟨2, two_pos, f⟩
  obtain ⟨ρ, cor, irr⟩ : ∃ ρ : ModelCorollaries.Statement.Rep Λ.group 2, Corresponds Λ ρ π.params ∧ Irr ρ := F.exists_rep Λ hE a π
  obtain ⟨t, σ, still, cs, -, z⟩ := st_norm Λ 2 ρ _ irr cor
  obtain ⟨m, m0, hm⟩ := fd
  have z := z ⟨m, m0, (e.and hm).mono fun v e => by rw [e.1, e.2]⟩
  rw [z, show tw π.params 0 = π.params from funext fun v => by simp [tw]] at cs
  have i := (Corresponds.card_eq_one (ρ := σ) (l := {π}) F hE a (by simp only [Multiset.singleton_bind]; exact cs)).1 (Multiset.card_singleton _)
  refine ⟨σ.comp (RationalAutomorphy.into Λ), fun t => still _ t rfl, ⟨i.1, fun V s => i.2 V fun u => s u⟩, ?_⟩
  exact (RationalAutomorphy.corr Λ (σ.comp (RationalAutomorphy.into Λ)) β).1 ((cs.and e).mono fun v k => ⟨k.1.1, fun u f => (k.1.2 u f).trans k.2⟩)
end

open GaussianFoundations LanglandsGroupTheory GeneralLinearForms.ClassicalNewforms in
theorem base [Footing] : ∃ B : ClassicalNewforms.Base, (∀ d (ρ : ClassicalNewforms.Rep B.Z d) (β : ℕ → Multiset ℂ), (∀ᶠ p in cofinite, (ρ (B.θ p)).1.charpoly.roots = β p) →
      (ModelCorollaries.Statement.IsIrreducible fun z => (ρ z).1) → ∃ Y, Has Y (sys β) ∧ Y.r = 1) ∧
    ∀ (φ : G ℚ 2 → ℂ) (β : ℕ → Multiset ℂ), RamanujanSelberg.IsCuspForm φ → (∀ᶠ v in cofinite, Sat v φ (sys β v)) → Link.ST.FiniteDet (sys β) →
      ∃ ρ : ClassicalNewforms.Rep B.Z 2, (∀ t, ρ (B.Z.real t) = 1) ∧ (ModelCorollaries.Statement.IsIrreducible fun z => (ρ z).1) ∧ ∀ᶠ p : Nat.Primes in cofinite, (ρ (B.θ p)).1.charpoly.roots = β p := by
  obtain ⟨L₀, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L₀ Θ).2
  obtain ⟨L, _, _, _, S, hE, -, nm⟩ := FiniteCoverTheory.Join.exists_stage hE hA
  have := S.ground.large
  obtain ⟨ι, j, κ, Sp, m, cq, e, je⟩ := EpsilonFactors₂.one L Z S hE
  have := NumberField.of_ringEquiv _ _ (IntermediateField.botEquiv ℚ GaussianFoundations.Motives.Qbar).symm.toRingEquiv
  obtain ⟨Λ, -⟩ := nm ℚ ⊥ (IntermediateField.botEquiv ℚ _).toRingEquiv
  refine ⟨⟨Z, _, ι, j, ⟨κ, Sp, m⟩, cq, S.T.galois, S.T.toFrobenius.5, fun p => (e p).toRatAlgHom,
    fun p g => AlgEquiv.ext fun a => (e p).injective ((je p g a).trans (QuaternionForms.Weil.Numbers.res_apply (e p).toRatAlgHom g.1 a).symm),
    RationalAutomorphy.form Λ hE S.absolute, fun E _ _ => ?_, fun E _ _ H => ?_, RationalAutomorphy.aut Λ hE S.absolute⟩, aut Λ hE S.absolute, rep Λ hE S.absolute⟩
  · obtain ⟨Λ, h⟩ := nm E E (.refl _)
    exact RationalAutomorphy.zeta _ E Λ h.1
  · have := NumberField.of_ringEquiv _ _ (IntermediateField.liftAlgEquiv (IntermediateField.fixedField H)).toRingEquiv
    obtain ⟨Λ, h⟩ := nm _ (IntermediateField.lift (IntermediateField.fixedField H)) (.refl _)
    exact RationalAutomorphy.exists_functionalEquation_induced_character _ E hE S.T.toFrobenius.5 H Λ fun z => (h.1 z).trans (RationalAutomorphy.mem_iff E H _)

def pl : Nat.Primes ≃ Pl ℚ := rational_places_aux_one.choose
theorem nm_pl_prime (p : Nat.Primes) : nm (pl p) = p := (rational_places_aux_one.choose_spec p).1
theorem residueCard_primePlace (p : Nat.Primes) : q (pl p) = (p : ℕ) := by rw [q, ← nm_pl_prime]

theorem product [Footing] (P : Isobaric ℚ) : (∀ᶠ v in cofinite, P.conductor v = 0 ∧ P.rootNumber v = 1) ∧ (∃ D, ∀ v, (P.roots v).card ≤ D ∧ ∀ z ∈ P.roots v, z ≠ 0 ∧ ‖z‖ ≤ 1) ∧
    ‖∏ᶠ v, P.rootNumber v‖ = 1 := by
  have := s_Ra_adelesLocallyCompact ℚ
  have su := dictionary_rat.sum
  obtain ⟨h, -, -⟩ := su.has P
  obtain ⟨-, -, e, -⟩ := su.max P _ _ h .rfl
  obtain ⟨ev, ⟨μ, N, ε, E⟩, pr⟩ := atQ.2.product.2.2 _ _ h
  obtain ⟨k, -, -, hε⟩ := pr _ _ _ E
  simp only [(su.eps P _).1, (su.eps P _).2, Nat.cast_eq_zero] at ev hε
  refine ⟨ev, e ▸ E.roots, ?_⟩
  have := E.4
  rw [hε] at this
  simpa using this

theorem level [Footing] (P : Isobaric ℚ) : ∃ n : ℕ, 0 < n ∧ P.level = n ∧ ∀ v, P.conductor v = n.factorization (nm v) := by
  have fin : {p | P.conductor (pl p) ≠ 0}.Finite := (pl.injective.tendsto_cofinite.eventually (product P).1).mono fun _ h => h.1
  refine ⟨∏ l ∈ fin.toFinset, (l : ℕ) ^ P.conductor (pl l), Finset.prod_pos fun l _ => pow_pos l.2.pos _, ?_, pl.surjective.forall.2 fun p => ?_⟩
  · rw [Isobaric.level, ← finprod_comp_equiv pl, finprod_eq_prod_of_mulSupport_subset (s := fin.toFinset) _ (fun p h => by by_contra z; exact h (by simp at z; simp [z]))]
    simp [residueCard_primePlace]
  · have t := ClassicalNewforms.Auto.val fin.toFinset (fun l => P.conductor (pl l)) p
    simp only [zpow_natCast, ← Nat.cast_pow, ← Nat.cast_prod] at t
    rw [padicValRat.of_nat, ← Nat.factorization_def _ p.2] at t
    rw [nm_pl_prime]
    split_ifs at t with z
    · exact_mod_cast t.symm
    · have : P.conductor (pl p) = 0 := by simpa using z
      omega

variable {P : Isobaric ℚ} {μ : Multiset ℂ} {T : Multiset ℝ} {Λ : ℂ → ℂ}
theorem fe (c : IsCompletion P μ T Λ) (s) : Λ s = I ^ ⌊μ.sum.re⌋ * (∏ᶠ v, P.rootNumber v) * conj (Λ (1 - conj s)) := by
  obtain ⟨k, hk, f⟩ := c.equation
  rw [f s, hk]; simp

theorem eqn [Footing] (c : IsCompletion P μ T Λ) : EpsilonFactors₂.HasRationalFunctionalEquation (fun p => P.roots (pl p)) μ P.level (I ^ ⌊μ.sum.re⌋ * ∏ᶠ v, P.rootNumber v) := by
  obtain ⟨-, ⟨D, r⟩, n⟩ := product P
  obtain ⟨l, l0, e, -⟩ := level P
  refine ⟨⟨D, fun p => r _⟩, c.shifts.2, by rw [e]; exact_mod_cast l0, by simp [n], T, Λ, c.entire.1, fe c, fun s hs => ?_⟩
  simpa only [Function.comp_def, SatakeSystemBackground.qs, residueCard_primePlace, SelbergMembership.ig] using pl.hasProd_iff.2 (c.euler s (one_lt_two.trans hs))

theorem core [Footing] {β : ℕ → Multiset ℂ} {Q ε} (h : P.roots =ᶠ[cofinite] sys β) (w : WeakFunctionalEquation (β ·) μ Q ε) : (∀ v, P.roots v = β (nm v)) ∧ P.level = Q ∧
    ε = I ^ ⌊μ.sum.re⌋ * ∏ᶠ v, P.rootNumber v ∧ (∃ T Λ, IsCompletion P μ T Λ) ∧ ∀ μ' T Λ, IsCompletion P μ' T Λ → μ' = μ := by
  have u {μ' T Λ} (c : IsCompletion P μ' T Λ) := ClassicalNewforms.s_uniq _ _ _ _ _ _ _ _ (WeakFunctionalEquation.of_eqn (eqn c)) w
    ((pl.injective.tendsto_cofinite.eventually h).mono fun p h => h.trans (congrArg β (nm_pl_prime p)))
  obtain ⟨μ', T, Λ, c, -⟩ := dictionary_rat.completed P
  obtain ⟨a, rfl, b, d⟩ := u c
  exact ⟨pl.surjective.forall.2 fun p => by rw [nm_pl_prime]; exact congrFun a p, b, d.symm, ⟨T, Λ, c⟩, fun _ _ _ c => (u c).2.1⟩

theorem core' [Footing] {β : ℕ → Multiset ℂ} {Q : ℕ} {ε} (h : P.roots =ᶠ[cofinite] sys β) (w : WeakFunctionalEquation (β ·) μ Q ε) (one : P.card = 1) (rk : 2 ≤ P.rank) :
    (∀ v, P.conductor v = Q.factorization (nm v)) ∧ ∃ Λ, IsCompletion P μ 0 Λ ∧ Complete β μ Q ε Λ := by
  obtain ⟨r, l, e, ⟨T, Λ, c⟩, -⟩ := core h w
  obtain ⟨n, -, l', co⟩ := level P
  obtain rfl : n = Q := by exact_mod_cast l'.symm.trans l
  obtain rfl : T = 0 := by
    obtain ⟨σ, rfl⟩ := Multiset.card_eq_one.1 one
    exact Multiset.ext.2 fun u => (c.poles u).trans ((MainStatements₂.goodOf.fields ℚ gq).riemann.standard σ u (by simpa [Isobaric.rank] using rk))
  refine ⟨co, Λ, c, c.entire.1, e ▸ fe c, fun s hs => ?_⟩
  have := pl.hasProd_iff.2 (c.euler s (one_lt_two.trans hs))
  simp only [Function.comp_def, SatakeSystemBackground.qs, residueCard_primePlace, r, nm_pl_prime, l] at this
  convert this using 1
  · rfl
  rw [Multiset.prod_map_inv, Multiset.map_zero, Multiset.prod_zero, mul_one, ofReal_natCast, div_mul_eq_div_div_swap, div_eq_mul_inv _ (Multiset.prod _)]

end GeneralLinearForms.MainStatements₂.Classical2
