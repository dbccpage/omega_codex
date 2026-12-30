import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Spectrum.LeastEigenvalueGoodField
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Matrix
open AlgEquiv (restrictNormalHom)
open GeneralLinearForms.Local (lr Has)
open GeneralLinearForms.Main.Top GeneralLinearForms.MainTheorems₃
open GeneralLinearForms.Least (LeastEigenvalueGoodField.loc LeastEigenvalueGoodField.glob LeastEigenvalueGoodField.isArtin')
open GeneralLinearForms.Newforms (CuspEigenformOfRank Full)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Least2
variable {K : Type} [Field K] [NumberField K] {d : ℕ} (g : Good K)
include g

theorem lr_roots [Footing] (P : Isobaric K) : lr P.roots = P.roots := ((GoodField₂.formProperties_of_good g).sum.max P _ _ ((GoodField₂.formProperties_of_good g).sum.has P).1 .rfl).2.2.1

theorem gives [Footing] (r : Artin K) (P : Isobaric K) (h : ∀ᶠ v in cofinite, LanglandsGroupStatements.Fits r.ρ v (P.roots v)) : r.Gives P := by
  obtain ⟨Q, k, -⟩ := (goodOf.fields K g).strongArtin r
  rwa [Artin.Exact.unique (GoodField₂.formProperties_of_good g).sum k.unramified P (.inr h)]

theorem factor [Footing] (r : GaloisRep K ℂ d) (P : Isobaric K) (fin : (Set.range r).Finite) (h : ∀ᶠ v in cofinite, HasPolynomial r v (monic (P.roots v))) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : NumberField E) (_ : IsGalois K E) (u : Gal(E/K) →* ComplexUnitaryGroup₂ d) (A : GL (Fin d) ℂ),
      (∀ σ, (u (restrictNormalHom E σ)).val = (A * r σ * A⁻¹).val) ∧ Artin.Gives ⟨E, d, u⟩ P := by
  obtain ⟨E, _, _, u, A, -, hu, fit⟩ := MaassForms₂.factor' r fin 0
  exact ⟨E, ‹_›, ‹_›, u, A, hu, gives g _ P ((fit.and h).mono fun v k => k.1 _ k.2)⟩

theorem attached_of [Footing] (π : CuspidalRep K) (r : GaloisRep K ℂ d) (fin : (Set.range r).Finite) (ir : Simple fun σ => (r σ).val)
    (h : ∀ᶠ v in cofinite, HasPolynomial r v (monic (π.roots v))) : Attached π r := by
  refine ⟨fin, ir, fun v c 𝔓 _ hv σ => ?_, ?_⟩
  · obtain ⟨E, _, _, u, A, hu, k⟩ := factor g r {π} fin (by simpa [Isobaric.roots] using h)
    have e : (𝔓.under (𝓞 E)).under (𝓞 K) = v.asIdeal := by rw [Ideal.under_under, ← hv.over]
    let Q : Pl E := ⟨𝔓.under (𝓞 E), inferInstance, fun h0 => v.ne_bot (by rw [← e, h0, Ideal.under_bot])⟩
    have hQ : Q.under (𝓞 K) = v := IsDedekindDomain.HeightOneSpectrum.ext e
    obtain ⟨a, b⟩ := (k.unramified Q (π.roots v)).1 (by simpa [hQ, Satake, Isobaric.roots, Isobaric.conductor] using c)
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have : (u (restrictNormalHom E σ)) = 1 := a _ ((Artin.mem_frobenius ..).2 (MaassForms₂.down E (Q := Q) rfl (by simpa using x)))
      have : A * r σ * A⁻¹ = 1 := Units.ext ((hu σ).symm.trans (congrArg Subtype.val this))
      simpa [mul_inv_eq_one] using this
    · have : unitaryMatrixEigenvalues (u (restrictNormalHom E σ)) = _ := b _ ((Artin.mem_frobenius ..).2 (MaassForms₂.down E (Q := Q) rfl (by simpa [hQ] using x)))
      rw [← this, unitaryMatrixEigenvalues, hu, Units.val_mul, charpoly_mul_comm, ← Units.val_mul, inv_mul_cancel_left]
      exact (IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic _)
  obtain ⟨R, A, -, ad⟩ := LeastEigenvalueGoodField.loc g
  obtain ⟨m, hm, e⟩ := LanglandsGroupStatements.ArtinRepresentations₂.exists_pow r.toMonoidHom fin
  refine ⟨m, hm, fun v c hc => ?_⟩
  have inv := (ad.artin.2 d r π.roots fin h v c (by rwa [← Sum.roots_single π, lr_roots g, Sum.roots_single])).2
  refine ⟨?_, inv⟩
  obtain ⟨⟨𝔓, p, o⟩, ex⟩ := LanglandsGroupStatements.s_abs K v
  obtain ⟨σ, hσ⟩ := ex 𝔓 p o
  obtain ⟨x, x0, -, h⟩ := inv 𝔓 p o σ hσ
  have pw : ∀ j : ℕ, (r σ ^ j).val *ᵥ x = c ^ j • x := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Units.val_mul, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
  refine smul_left_injective ℂ x0 ?_
  show c ^ m • x = (1 : ℂ) • x
  rw [← pw, show r σ ^ m = 1 from e σ]
  simp

theorem isArtin [Footing] {E : Type} [Field E] [NumberField E] [Algebra K E] [IsGalois ℚ E] [IsGalois K E] (r : Gal(E/K) →* GL (Fin d) ℂ) (u : Gal(E/K) →* ComplexUnitaryGroup₂ d)
    (tr : ∀ σ, (u σ).val.trace = (r σ).val.trace) {P : Isobaric K} (h : Artin.Gives ⟨E, d, u⟩ P) : IsArtin (fun σ => (r σ).val) P.conductor P.roots :=
  have := s_Ra_adelesLocallyCompact K
  have A := (GoodField₂.formProperties_of_good g).sum
  LeastEigenvalueGoodField.isArtin' g r u tr (A.has P).1 (lr_roots g P) (fun v => (A.eps P v).1) (Artin.Exact.fits A h.unramified)

theorem cusp_of [Footing] (f : Form K) {β : Pl K → Multiset ℂ} (s : ∀ᶠ v in cofinite, Sat v f.φ (β v)) : ∃ π : CuspidalRep K, ConverseTheoremPreliminaries.Same π.form f ∧ π.n = f.n ∧ lr β = π.roots ∧
    (∀ v a, Sat v f.φ a → π.conductor v = 0 ∧ π.roots v = a) ∧ ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → π.exponents τ = l := by
  have k := GoodField₂.formProperties_of_good g
  obtain ⟨π, h, -⟩ := k.form.ex f (s.mono fun _ x => ⟨_, x⟩)
  obtain ⟨a, b⟩ := (k.form.max π).2.2 f h
  have := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨v, x, y, z⟩ := h.exists
  refine ⟨π, h, y.1.symm.trans z.1, ?_, fun v x y => (k.level.sat ..).1 (a v x y), fun τ l x => (((k.level.invariants π).infinite τ l).1 ⟨_, Level.mem k.form π, b τ l x⟩).symm⟩
  rw [← Sum.roots_single π, ← lr_roots g, Sum.roots_single]
  exact (LeastEigenvalueGoodField.glob g).systems.congr _ _ (s.mono fun v x => ((k.level.sat ..).1 (a v _ x)).2.symm)

theorem eqn [Footing] {P : Isobaric K} {μ T Λ} (h : IsCompletion P μ T Λ) : ∃ ε, EpsilonFactors₂.HasFunctionalEquation q P.roots μ P.level ε := by
  have := s_Ra_adelesLocallyCompact K
  have su := (GoodField₂.formProperties_of_good g).sum
  obtain ⟨R, A, l, -⟩ := LeastEigenvalueGoodField.loc g
  obtain ⟨-, ⟨_, N, ε, E₀⟩, pr⟩ := l.constants.2.2.1 _ _ (su.has P).1
  obtain ⟨k, -, hN, hε⟩ := pr _ _ _ E₀
  simp only [(su.eps P _).1, (su.eps P _).2, (su.max P _ _ (su.has P).1 .rfl).2.1, zpow_natCast] at hN hε
  rw [lr_roots g] at E₀
  obtain ⟨j, -, fe⟩ := h.equation
  refine ⟨_, E₀.roots, h.shifts.2, show _ < _ * _ from hN ▸ E₀.pos, ?_, T, Λ, h.entire.1, fe, fun s hs => h.euler s (one_lt_two.trans hs)⟩
  simpa [hε] using E₀.norm

omit g in
theorem eig_of {m : ℕ} (π : CuspidalRep K) (h : π.n = m + 1) : ∃ F : CuspEigenformOfRank K m, F.f = π.form := by
  have e := (Level.mem (s_form K) π).2.1
  obtain ⟨n, pos, V, ne, gen⟩ := π
  obtain rfl : n = m + 1 := h
  exact ⟨⟨_, _, e⟩, rfl⟩

theorem full [Footing] [RankinSelbergDefinitions.AdeleTopologyProperties K] {m : ℕ} {π : CuspidalRep K} {F : CuspEigenformOfRank K m} (e : F.f = π.form) {𝔠 β w} (h : Full F 𝔠 β w) : π.conductor = 𝔠 ∧ π.roots = β := by
  obtain ⟨a, b, -⟩ := Least.LeastEigenvalueGoodField.full_lr g h
  rw [e] at a b
  exact ⟨funext fun v => Int.ofNat_inj.1 (by rw [← b, (GoodField₂.formProperties_of_good g).level.data]), ((Factor.core (s_form K)).roots π).trans a.symm⟩

omit g
theorem onGood [Footing] (K : Type) [Field K] [NumberField K] (g : Good K) : OnGood Good K := by
  have k := GoodField₂.formProperties_of_good g
  refine ⟨fun π h => ?_, fun r P _ h => isArtin g (Unitary.toUnits.comp r.ρ) r.ρ (fun _ => rfl) h, fun π h => ?_, fun E _ _ _ _ d r ir => ?_⟩
  · obtain ⟨R, A, l, -⟩ := LeastEigenvalueGoodField.loc g
    have s : ∀ᶠ v in cofinite, Sat v π.form.φ (π.roots v) := (k.level.invariants π).unramified.mono fun v x => (k.level.sat ..).2 ⟨x.1, rfl⟩
    obtain ⟨r, hr⟩ := l.artin.2.1 π.form (eventually_cofinite.1 s).toFinset π.roots (fun v k => by simpa using k) fun τ => h τ ▸ k.form.inf π τ
    exact ⟨r, attached_of g π r hr.1 ⟨π.pos, hr.2.1⟩ (s.mono fun v => hr.2.2.1 v _)⟩
  · obtain ⟨r, hr⟩ := (goodOf.fields K g).artinType π h
    obtain ⟨E, _, _, _, _⟩ := Least.Artin.exists_normal r.N
    let := ((algebraMap r.N E).comp (algebraMap K r.N)).toAlgebra
    have : IsScalarTower K r.N E := .of_algebraMap_eq' rfl
    have := IsGalois.tower_top_of_isGalois ℚ K E
    exact ⟨⟨E, _, r.ρ.comp (restrictNormalHom r.N)⟩, ‹_›, gives g _ _ ((Artin.Exact.fits k.sum hr.unramified).mono fun v => Least.Artin.fits_comp)⟩
  · have := IsGalois.tower_top_of_isGalois ℚ K E
    obtain ⟨u, A, hu⟩ := Least.Artin.exists_unitary r
    obtain ⟨P, h, -⟩ := (goodOf.fields K g).strongArtin ⟨E, d, u⟩
    obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 (h.cuspidal.2 ⟨ir.1, Least.Artin.irr_conj (r' := fun σ => Unitary.toUnits (u σ)) A ir.2 fun σ => ⟨σ, Units.ext (hu σ)⟩⟩)
    have := isArtin g r u (fun σ => hu σ ▸ trace_units_conj _ _) h
    rw [Sum.roots_single, show Isobaric.conductor {π} = π.conductor from funext fun v => by simp [Isobaric.conductor]] at this
    exact ⟨π, by simpa [Isobaric.rank] using h.rank, fun τ => by simpa [Isobaric.exponents] using h.infinite τ, this⟩

theorem group [Footing] (W : CommonWitness) (K : Type) [Field K] [NumberField K] (g : Good K) : Group Good W.L K := ⟨fun d r P ε z σ fin h k => by
  obtain ⟨E, _, _, u, A, hu, x⟩ := factor g r P fin h
  refine ((W.laws K g).transfers.artin ⟨E, d, u⟩ (ε.comp (algebraMap E _)) P z (restrictNormalHom E σ) x fun a => ?_).trans (hu σ ▸ trace_units_conj _ _)
  exact (congrArg ε (AlgEquiv.restrictNormal_commutes σ E a)).trans (k _)⟩

end GeneralLinearForms.MainStatements₂.Least2
