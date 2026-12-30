import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.FromTransfers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.ProductFormulaRational

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Main.Top
open GeneralLinearForms.ClassicalMaassForms (CompletionRealEquiv IsAdelicMaassFunction)
open GeneralLinearForms.ClassicalHecke (HasNebentypusLevel IsLevelFunctionWithCharacter)
open GeneralLinearForms.Newforms (CuspEigenformOfRank Full Level)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)


section
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {F F' : CuspEigenformOfRank k m} {𝔠 𝔠' : Pl k →₀ ℕ} {β β' : Sys k} {w w' : Pl k → ℂ}
theorem same_refl (F : CuspEigenformOfRank k m) : Same F.f F.f := F.eigen.mono fun _ ⟨a, h⟩ => ⟨a, h, h⟩
theorem same_symm {f g : Form k} (h : Same f g) : Same g f := h.mono fun _ ⟨a, x, y⟩ => ⟨a, y, x⟩
theorem cl_congr (h : Same F.f F'.f) : InCuspidalClass F.f = InCuspidalClass F'.f := funext fun φ => propext
  ⟨fun x => (s_SphericalVectors_St_cst k _ _ (same_symm h)).2 φ x, fun x => (s_SphericalVectors_St_cst k _ _ h).2 φ x⟩
theorem V_congr (h : Same F.f F'.f) : F.V = F'.V := funext fun φ => by rw [CuspEigenformOfRank.V, CuspEigenformOfRank.V, cl_congr h]
def ofCl {φ : G k (m + 1) → ℂ} (h : InCuspidalClass F.f φ) : CuspEigenformOfRank k m := ⟨φ, h.1, h.2.1.mono fun _ ⟨a, _, y⟩ => ⟨a, y⟩⟩
theorem same_ofCl {φ : G k (m + 1) → ℂ} (h : InCuspidalClass F.f φ) : Same F.f (ofCl h).f := h.2.1
theorem par (F : CuspEigenformOfRank k m) : ∃ S, Par F.f S (LanglandsGroupStatements.FunctorialLifts₂.sat F.f) :=
  ⟨(eventually_cofinite.1 F.eigen).toFinset, fun v hv => LanglandsGroupStatements.FunctorialLifts₂.HasSatakeParameterAt.sat (show ∃ x, Sat v F.φ x by simpa using hv)⟩
variable [AdeleTopologyProperties k]
theorem full_eq (h : Full F 𝔠 β w) (h' : Full F' 𝔠' β' w') (s : Same F.f F'.f) : 𝔠 = 𝔠' ∧ β = β' ∧ w = w' := by
  have e (v) := ((h'.place v).equation _ _ _).1 (show Newforms.Equation v F'.f (β v) (𝔠 v) (w v) by
    have := ((h.place v).equation _ _ _).2 ⟨rfl, rfl, rfl⟩
    unfold Newforms.Equation at this ⊢; rwa [cl_congr s] at this)
  exact ⟨Finsupp.ext fun v => Int.ofNat_inj.1 (e v).2.1, funext fun v => (e v).1, funext fun v => (e v).2.2⟩
theorem exists_new (h : Full F 𝔠 β w) : ∃ φ, InCuspidalClass F.f φ ∧ Level 𝔠 φ := by
  obtain ⟨U, h0, hs, hU⟩ := h.space
  obtain ⟨φ, a, b, c⟩ := (h.least U hs h0 𝔠).2 le_rfl
  exact ⟨φ, ((hU φ).1 a).resolve_left b, c⟩
theorem full_sat (h : Full F 𝔠 β w) : ∀ᶠ v in cofinite, Sat v F.φ (β v) := by
  obtain ⟨φ, a, c⟩ := exists_new h
  filter_upwards [a.2.1, 𝔠.support.eventually_cofinite_notMem] with v ⟨x, h1, h2⟩ h3
  rwa [← satake_uniqueness k (ofCl a).f v _ _ h2 (((h.place v).hecke φ a (c v)).1 (by simpa using h3))]
theorem same_of (h : Full F 𝔠 β w) (h' : Full F' 𝔠' β' w') (e : β =ᶠ[cofinite] β') : Same F.f F'.f := by
  filter_upwards [full_sat h, full_sat h', e] with v a b c using ⟨_, a, c ▸ b⟩
theorem full_roots (h : Full F 𝔠 β w) (v) : 0 ∉ β v ∧ (β v).card ≤ m + 1 ∧ ((β v).card = m + 1 ↔ 𝔠 v = 0) := by
  obtain ⟨φ, a, c⟩ := exists_new h
  obtain ⟨x, y⟩ := (h.place v).hecke φ a (c v)
  refine ⟨fun z => ((((h.place v).equation _ _ _).2 ⟨rfl, rfl, rfl⟩).1 0 z).1 rfl, ?_⟩
  rcases (𝔠 v).eq_zero_or_pos with z | z
  · simp [(x z).1, z]
  · have := (y z).1; omega
theorem full_lr (t : AdelicTransferComparison.Transfers) (h : Full F 𝔠 β w) : β = Local.lr (LanglandsGroupStatements.FunctorialLifts₂.sat F.f) ∧ (∀ v, (EpsilonFactors₂.epsilonExponentAndRootNumber v F.f).1 = 𝔠 v) ∧
    (∀ μ N ε, EpsilonFactors₂.HasFunctionalEquation q β μ N ε → N = ((discr k).natAbs ^ (m + 1) * 𝔠.prod fun v x => Ideal.absNorm v.asIdeal ^ x : ℕ)) ∧
    ∀ R : Local.Family, Local.IsRec R → ∀ (p : Nat.Primes) (t : k →+* PadicAlgCl p) v, Local.PlaceOf t v → EpsilonFactors₂.artin (EpsilonFactors₂.inert t) (R t (LanglandsGroupStatements.FunctorialLifts₂.sat F.f)) (β v) = 𝔠 v := by
  obtain ⟨𝔠', h', x⟩ := (MainTheorems₃.withNewforms t).2 k m F
  obtain ⟨rfl, rfl, -⟩ := full_eq h h' (same_refl F)
  exact ⟨rfl, x⟩
end

def pl : Nat.Primes ≃ Pl ℚ := EpsilonFactors₂.EpsQ.primes.choose
theorem residueCard_placeOfPrime (p : Nat.Primes) : q (pl p) = (p : ℕ) := EpsilonFactors₂.EpsQ.primes.choose_spec.1 p
theorem q_eq {v : Pl ℚ} {p : ℕ} (h : q v = p) : ∃ hp : p.Prime, v = pl ⟨p, hp⟩ := by
  obtain ⟨r, rfl⟩ := pl.surjective v
  obtain rfl : (r : ℕ) = p := by exact_mod_cast (residueCard_placeOfPrime r).symm.trans h
  exact ⟨r.2, rfl⟩
theorem absNorm_placeOfPrime (p : Nat.Primes) : Ideal.absNorm (pl p).asIdeal = p := by have := residueCard_placeOfPrime p; rw [q] at this; exact_mod_cast this
theorem ae_iff {P : ℕ → Prop} : (∀ᶠ p : ℕ in atTop, p.Prime → P p) ↔ ∀ᶠ v in cofinite, P (pl.symm v) := by
  rw [← Nat.cofinite_eq_atTop]
  refine ⟨fun h => ((Subtype.val_injective.comp pl.symm.injective).tendsto_cofinite.eventually h).mono fun v x => x (pl.symm v).2, fun h => ?_⟩
  refine ((eventually_cofinite.1 h).image fun v => (pl.symm v : ℕ)).subset fun p hp => ?_
  obtain ⟨a, b⟩ : p.Prime ∧ ¬ P p := by simpa using hp
  have e : (pl.symm (pl ⟨p, a⟩) : ℕ) = p := congrArg Subtype.val (pl.symm_apply_apply ⟨p, a⟩)
  exact ⟨pl ⟨p, a⟩, fun x => b (e ▸ x), e⟩
def nm (𝔠 : Pl ℚ →₀ ℕ) : ℕ := 𝔠.prod fun v x => Ideal.absNorm v.asIdeal ^ x
theorem idealNorm_pos (𝔠 : Pl ℚ →₀ ℕ) : 0 < nm 𝔠 := Finset.prod_pos fun v _ => by
  obtain ⟨r, rfl⟩ := pl.surjective v
  exact pow_pos (absNorm_placeOfPrime r ▸ r.2.pos) _
theorem factorization_nm (𝔠 : Pl ℚ →₀ ℕ) (p : Nat.Primes) : (nm 𝔠).factorization p = 𝔠 (pl p) := by
  have h (v : Pl ℚ) : Ideal.absNorm v.asIdeal = pl.symm v := by rw [← absNorm_placeOfPrime, pl.apply_symm_apply]
  rw [nm, Finsupp.prod, Nat.factorization_prod_apply fun v _ => pow_ne_zero _ (h v ▸ (pl.symm v).2.ne_zero), Finset.sum_eq_single (pl p)]
  · rw [absNorm_placeOfPrime, p.2.factorization_pow, Finsupp.single_eq_same]
  · intro v _ hv
    rw [h, (pl.symm v).2.factorization_pow, Finsupp.single_eq_of_ne fun x => hv (by rw [Subtype.val_injective x, pl.apply_symm_apply])]
  · intro x; simp [Finsupp.notMem_support_iff.1 x]
def idealOfNat (N : ℕ) : Pl ℚ →₀ ℕ := (N.factorization.comapDomain (fun v => (pl.symm v : ℕ)) (Subtype.val_injective.comp pl.symm.injective).injOn)
theorem idl_pl_eq_factorization (N : ℕ) (p : Nat.Primes) : idealOfNat N (pl p) = N.factorization p := by simp [idealOfNat]
theorem natLevel_iff_level_idealOfNat {m N : ℕ} {Φ : G ℚ (m + 1) → ℂ} : HasNewformLevel N Φ ↔ Level (idealOfNat N) Φ :=
  ⟨fun h => pl.surjective.forall.2 fun p => idl_pl_eq_factorization N p ▸ h p _ (residueCard_placeOfPrime p), fun h p v e => by obtain ⟨a, rfl⟩ := q_eq e; exact idl_pl_eq_factorization N ⟨p, a⟩ ▸ h _⟩

theorem tau_eq (τ τ' : ℚ →+* ℂ) : τ = τ' := Subsingleton.elim _ _
theorem nonempty_realPlaceIso (τ : ℚ →+* ℂ) : Nonempty (CompletionRealEquiv τ) := ⟨InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal _)⟩

variable [AdeleTopologyProperties ℚ] {m : ℕ} {F F' : CuspEigenformOfRank ℚ m}
theorem setup (F : CuspEigenformOfRank ℚ m) : Nonempty (Setup F) := by
  obtain ⟨𝔠, b, h⟩ := Newforms.noPremise ℚ m F
  obtain ⟨μ, hμ⟩ := s_ArchimedeanParameters_St_sd.1
  obtain ⟨A, hA⟩ := s_ArchimedeanParameters_St_arR ℚ
  obtain ⟨S, hS⟩ := par F
  obtain ⟨M, 𝒰, -, hCS, hne, -⟩ := s_ArchimedeanParameters_St_cs ℚ F.f S _ hS
  obtain ⟨L, hL, hM⟩ := archimedean_models_model_statement ℚ ℝ μ (ℚ →+* ℂ) A 1 F.f M 𝒰 hμ (Or.inl rfl) hCS hne
  obtain ⟨e⟩ := nonempty_realPlaceIso (Rat.castHom ℂ)
  obtain ⟨L, rfl⟩ : ∃ L', L = fun _ => L' := ⟨L (Rat.castHom ℂ), funext fun τ => by rw [tau_eq τ]⟩
  refine ⟨⟨𝔠, b, h, nm 𝔠, fun p => if a : p.Prime then b (pl ⟨p, a⟩) else 0, ⟨idealNorm_pos _, fun p a => dite_eq_right a, fun p v e => ?_⟩, μ, hμ, _, e, A, fun n σ => (hA n σ).2, L, hL, M, 𝒰, hCS, hM⟩⟩
  obtain ⟨a, rfl⟩ := q_eq e
  exact ⟨factorization_nm 𝔠 ⟨p, a⟩, dite_eq_left a⟩
namespace Setup
variable (X : Setup F)
theorem fac (p : Nat.Primes) : X.f.factorization p = X.𝔠 (pl p) := (X.names.2.2 p _ (residueCard_placeOfPrime p)).1
theorem beta_eq_at_placeOfPrime (p : Nat.Primes) : X.β p = X.b (pl p) := (X.names.2.2 p _ (residueCard_placeOfPrime p)).2
theorem idl_f_eq_ideal : idealOfNat X.f = X.𝔠 := Finsupp.ext (pl.surjective.forall.2 fun p => (idl_pl_eq_factorization _ p).trans (X.fac p))
theorem f_eq : X.f = nm X.𝔠 := Nat.eq_of_factorization_eq X.names.1.ne' (idealNorm_pos _).ne' fun p => by
  by_cases a : p.Prime
  · exact (X.fac ⟨p, a⟩).trans (factorization_nm _ ⟨p, a⟩).symm
  · simp [Nat.factorization_eq_zero_of_not_prime _ a]
theorem length : X.L.length = m + 1 := X.isL.1 X.τ
theorem card : X.l.card = m + 1 := by simp [l, X.length]
theorem j_eq {n : ℕ} {τ} (e : CompletionRealEquiv τ) : (infinitePlaceEmbedding _ e : GL (Fin n) ℝ →* G ℚ n) = infinitePlaceEmbedding _ X.er := by rw [← X.agree, ← X.agree, tau_eq τ]
theorem inf_eq {g : Form ℚ} (s : Same F.f g) {τ l} (h : HasInfinitesimalCharacter τ g.φ l) : l = X.l :=
  Proofs₂.SelbergMembership_one.hzL numberFieldPlaces_residueCard_holds satake_uniqueness s_ArchimedeanParameters_St_infU X.μ X.A F.f g _ X.sd X.agree X.isL s τ l h
theorem inf_iff {n : ℕ} {Φ : G ℚ n → ℂ} {τ l} : HasInfinitesimalCharacter τ Φ l ↔ InfAt (infinitePlaceEmbedding _ X.er) Φ l :=
  ⟨fun h => (nonempty_realPlaceIso τ).elim fun e => X.j_eq e ▸ h.1 e, fun h => ⟨fun e => X.j_eq e ▸ h, fun e => (nonempty_realPlaceIso τ).elim fun e' => by
    have := congrArg (e.symm.trans e') Complex.I_mul_I
    rw [map_mul, map_neg, map_one] at this
    nlinarith [mul_self_nonneg ((e.symm.trans e') Complex.I)]⟩⟩
def move (s : Same F.f F'.f) : Setup F' := { X with
  full := by
    obtain ⟨w, h⟩ := X.full
    obtain ⟨_, _, w', h'⟩ := Newforms.noPremise ℚ m F'
    obtain ⟨rfl, rfl, -⟩ := full_eq h h' s
    exact ⟨w', h'⟩
  isL := by have := X.isL; unfold ArchimedeanParameters.IsArchimedeanParameterList at this ⊢; rwa [cl_congr s] at this
  mdl := by have := X.mdl; unfold ArchimedeanParameters.IsClosedInvariantFormSpace at this ⊢; rwa [cl_congr s] at this }
theorem data_eq (X' : Setup F') (s : Same F.f F'.f) : X.𝔠 = X'.𝔠 ∧ X.b = X'.b ∧ X.f = X'.f ∧ X.β = X'.β := by
  obtain ⟨a, b, -⟩ := full_eq X.full.choose_spec X'.full.choose_spec s
  refine ⟨a, b, by rw [f_eq, f_eq, a], funext fun p => ?_⟩
  by_cases h : p.Prime
  · exact (X.beta_eq_at_placeOfPrime ⟨p, h⟩).trans (b ▸ (X'.beta_eq_at_placeOfPrime ⟨p, h⟩).symm)
  · rw [X.names.2.1 p h, X'.names.2.1 p h]
theorem same (X' : Setup F') (h : ∀ᶠ p : ℕ in atTop, p.Prime → X.β p = X'.β p) : Same F.f F'.f :=
  same_of X.full.choose_spec X'.full.choose_spec ((ae_iff.1 h).mono fun v x => by rwa [beta_eq_at_placeOfPrime, beta_eq_at_placeOfPrime, pl.apply_symm_apply] at x)
theorem of_full {𝔠 β w} (h : Full F 𝔠 β w) : X.𝔠 = 𝔠 ∧ X.b = β := (full_eq X.full.choose_spec h (same_refl F)).imp_right And.left
theorem b_lr (t : AdelicTransferComparison.Transfers) : X.b = Local.lr (LanglandsGroupStatements.FunctorialLifts₂.sat F.f) := (full_lr t X.full.choose_spec).1
theorem cond (t : AdelicTransferComparison.Transfers) {μ N ε} (h : EpsilonFactors₂.HasFunctionalEquation q X.b μ N ε) : N = X.f := by
  simpa [f_eq, nm, Rat.numberField_discr] using (full_lr t X.full.choose_spec).2.2.1 μ N ε h
end Setup

end GeneralLinearForms.Least
