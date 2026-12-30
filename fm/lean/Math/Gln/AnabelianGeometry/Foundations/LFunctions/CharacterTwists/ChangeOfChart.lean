import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterTwists.CommonSeries
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.FunctionalEquationPowerSeries
open HE Cv Cv.GodementJacquetCoefficient B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime]
theorem chart (hc : HCh) {C : CoordinateChart K} {S S₁ : ValuationSubringSet K} (ok : IsAdmissibleCurveCoordinates C ka S) (h1 : S₁.Finite) (h2 : ∃ V : P ka K, V.1 ∈ S₁) : ∃ m t, IsAdmissibleCurveCoordinates ⟨C.p, C.f, m, t⟩ ka S₁ := by
  have := ok.2.2.1
  obtain ⟨V, hV⟩ := h2
  obtain ⟨⟨p, f, m, t⟩, h⟩ := hc ka K S₁ ok.2.2.2.1 h1 ⟨V.1, hV, V.2.2⟩
  have e : p ^ f = C.p ^ C.f := h.2.1.symm.trans ok.2.1
  have f0 : f ≠ 0 := fun a => by
    have := h.2.1
    have := Finite.one_lt_card (α := ka)
    simp_all
  obtain rfl : p = C.p := (Nat.prime_dvd_prime_iff_eq h.1 ok.1).1 (Nat.Prime.dvd_of_dvd_pow h.1 (e ▸ dvd_pow_self p f0))
  obtain rfl : f = C.f := Nat.pow_right_injective ok.1.two_le e
  exact ⟨m, t, h⟩
def mv {C : CoordinateChart K} {S : ValuationSubringSet K} (R : Sys C l S) (m : ℕ) (t : Fin m → K) (S₁ : ValuationSubringSet K)
    (h : ∀ s : ValuationSubring (Cl K), s ≠ ⊤ → below s ∉ S₁ → ∀ g : ConstantExtensionFixingSubgroup C R.c, InertAt (g : GK K) s → R.ρ g = 1) : Sys ⟨C.p, C.f, m, t⟩ l S₁ :=
  ⟨R.c, R.d, R.hc, R.ρ, R.cont, R.fin, h⟩
theorem mv_sat {C : CoordinateChart K} {S : ValuationSubringSet K} (R : Sys C l S) (m t S₁ h) : (mv R m t S₁ h).sat ka = R.sat ka := rfl
theorem ev_of (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) [Finite ka] {gen K0 om} {ψ : AddChar ka (PadicAlgCl l)} {pi : P ka K → Kˣ} (h : FunctionFieldLFunctionRoots.FunctionalEquationEnv gen K0 om ψ pi) : HeckeEigenvalueFrame gen K0 om ψ pi :=
  ⟨kf, kl, ⟨‹_›, h.1, inferInstance, inferInstance, h.2.1, h.2.2.1⟩, h.2.2.2⟩
theorem order_ge_iff_uniformizer_zpow_dvd {V : P ka K} {π : Kˣ} (h : B.IsUnif V (π : K)) {x : K} {n : ℤ} : FunctionFieldLFunctionRoots₂.Og V x n ↔ Lo.IsDivisibleByUniformizerPow V.1 π x n :=
  ⟨fun a => dv_iff_valuation_le_zpow₃.2 (a _ h), fun a _ b => unif_eq h b ▸ dv_iff_valuation_le_zpow₃.1 a⟩
theorem divisor_condition_of_character_eq {Om : Type} [Field Om] {D : B.HDiv ka K} {om} {ψ : AddChar ka Om} {pi : P ka K → Kˣ} (hp : ∀ V, B.IsUnif V (pi V : K)) {M : Finset (P ka K)} {m : ℕ} {ch : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ}
    (hM : M.Nonempty) (hm : 1 ≤ m) (hD : ∀ z ∈ M, D z = 0) (h1 : FunctionFieldLFunctionRoots₂.PrD ((2 * m) • FunctionFieldLFunctionRoots.fD M) ch)
    (h2 : ∀ z ∈ M, ∀ x : FunctionFieldLFunctionRoots.Ide ka K, (∀ V, V ≠ z → FunctionFieldLFunctionRoots.ideleComponentFamily x V = 1) → FunctionFieldLFunctionRoots₂.Og z (FunctionFieldLFunctionRoots.ideleComponentFamily x z - 1) m → (ch x : Om) = ψ (om (Pi.single z (FunctionFieldLFunctionRoots.ideleComponentFamily x z - 1)))) :
    IsSplitPlaceCharacterData (D - (2 * m) • FunctionFieldLFunctionRoots.fD M) om ψ pi M m ch := by
  obtain ⟨⟨-, ⟨n, n0, hn⟩, a, b⟩, -⟩ := h1
  refine ⟨hM, hm, fun z e => by simp [hD z e, fD_apply, e], ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, MonoidHom.ext hn⟩, a, fun x c d => b x (Subgroup.subset_closure ⟨c, fun V => (order_ge_iff_uniformizer_zpow_dvd (hp V)).2 ?_⟩)⟩,
    fun z e x c d => h2 z e x (fun V f => by rw [FunctionFieldLFunctionRoots.ideleComponentFamily, c V f]; rfl) ((order_ge_iff_uniformizer_zpow_dvd (hp z)).2 d)⟩
  by_cases e : V ∈ M
  · simpa [fD_apply, e, FunctionFieldLFunctionRoots.ideleComponentFamily] using d V e
  · have : ((2 * m) • FunctionFieldLFunctionRoots.fD M) V = 0 := by simp [fD_apply, e]
    rw [this, dv0]
    exact sub_mem ((V.1.valuation_le_one_iff _).1 (c V).le) (one_mem _)
theorem fin_range {G : Type} [Group G] {d n : ℕ} (hd : d = 1) (hn : n ≠ 0) (ρ : G →* GL (Fin d) (PadicAlgCl l)) (h : ∀ g, ρ g ^ n = 1) : (Set.range ρ).Finite := by
  subst hd
  refine Set.Finite.of_finite_image (f := fun u => u.val.det) ((Polynomial.nthRoots n 1).toFinset.finite_toSet.subset ?_) fun a _ b _ e => Units.ext (Matrix.ext fun i j => ?_)
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)]
    rw [← Matrix.det_pow, ← Units.val_pow_eq_pow_val, h]; simp
  · simpa [Subsingleton.elim i 0, Subsingleton.elim j 0] using e
end PadicSections.G.FunctionFieldLanglands.FunctionalEquationPowerSeries
