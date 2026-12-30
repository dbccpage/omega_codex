import Gln.Functoriality.SmallRank.Assembly.GlobalComparison.ParameterTwists
import Gln.Functoriality.SmallRank.Assembly.GlobalComparison.UnitaryModels
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.ModelComparison.CuspidalTransport
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Gl
open SymplecticTransfer LocalHarmonicAnalysis AdelicSymplecticBasics AutomorphicRepresentationsGL.Sp SymmetricPowerDeduction.Loc AutomorphicComparison
def lf (x : WeilDeligneTheory.Pt) (φ r : WeilDeligneTheory.Par x) : LF :=
  let p := Classical.epsilon fun p : ℂ × ℤ => p.1 ≠ 0 ∧ ∀ s : ℂ, p.1 * (x.q : ℂ) ^ (-((p.2 : ℂ) * s)) = parameterEpsilon (tenP φ r) s
  ⟨inverseLPolynomial (tenP φ r), inverseLPolynomial (tenP φ (SymmetricPowerDeduction.Loc.dualP r)), p.1, p.2⟩
theorem residueCard_eq_point (K : SymmetricPowerDeduction.TotallyRealSubfield) (v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K) : SymplecticTransfer.qv v = (WeilDeligneTheory.pt K v).q := congrArg Nat.cast (WeilDeligneTheory.weil.phi (WeilDeligneTheory.pt K v)).2.2.2.symm
theorem residueCard_eq_point_complex (K : SymmetricPowerDeduction.TotallyRealSubfield) (v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K) : (SymplecticTransfer.qv v : ℂ) = (WeilDeligneTheory.pt K v).q := by rw [residueCard_eq_point]; rfl
variable [Fact CharCusp] {K : SymmetricPowerDeduction.TotallyRealSubfield} {n : ℕ} {lam : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → Fin n → ℕ} {v₀ : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K}
theorem lf_c_ne_zero_and_monomial_eq_epsP (l : SymmetricPowerDeduction.LocalFacts W0) (sh : LocalFactorShape W0) (v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K) (φ r : WeilDeligneTheory.Par (WeilDeligneTheory.pt K v)) :
    (lf _ φ r).c ≠ 0 ∧ ∀ s : ℂ, (lf _ φ r).c * (SymplecticTransfer.qv v : ℂ) ^ (-((lf _ φ r).k * s)) = parameterEpsilon (tenP φ r) s := by
  rw [residueCard_eq_point_complex]; exact Classical.epsilon_spec (eps_mono (parameterEpsilon_monomial l sh (.inl v) (tenP φ r)))
def ℒD (D : GlobalData K n lam v₀) : LT (F := K.K) {v₀} n := fun v 𝒲 _ _ δ =>
  lf (WeilDeligneTheory.pt K v.1) (LL K v.1 n (D.ψ.loc v) 𝒲) (rec' (WeilDeligneTheory.pt K v.1) _ (squareIntegrableRep δ))
def transferredCuspForm (D : GlobalData K n lam v₀) (σ : Submodule ℂ (SymplecticTransfer.GA K.K {v₀} n → ℂ)) : UC K.K := @Classical.epsilon _ ⟨UC.one _⟩ (D.IsTau σ)
end AutomorphicRepresentationsGL.Gl
namespace AutomorphicRepresentationsGL
open Gl SymplecticTransfer LocalHarmonicAnalysis AdelicSymplecticBasics AutomorphicRepresentationsGL.Sp SymmetricPowerDeduction.Loc AutomorphicComparison
variable [Fact CharCusp]
def IsLocalLanglandsRec (R : LLC W0) : Prop := (∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)),
  R.rec' ρ = rec' (WeilDeligneTheory.pt K v) ι ρ) ∧ SquareIntegrableParameterBounded R
structure GlobalComparisonHypotheses (R : LLC W0) : Prop where
  ck : CKPSSGenericSymplecticFunctoriality
  hs : HechtSchmidLeadingExponents
  lf : SymmetricPowerDeduction.LocalFacts W0
  af : SymmetricPowerDeduction.AutFacts W0
  sh : LocalFactorShape W0
  r : IsLocalLanglandsRec R
  fl : ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n), 1 ≤ n → FlathFactorizationSp ψ m
structure Aux {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} (ψ : GlobalAddCharacter F S0) (n : ℕ) where
  M : Mps ψ n
  C : SemilocalMetaplecticCovers ψ n
  l : LeviMeasureData F S0 n
  ε : AdelicMetaplecticGroup C M → ℂ
variable {R : LLC W0} (H : GlobalComparisonHypotheses R) {K : SymmetricPowerDeduction.TotallyRealSubfield} {n : ℕ} {lam : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → Fin n → ℕ} {v₀ : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K}
include H
theorem GlobalComparisonHypotheses.tau (hn : 1 ≤ n) {D : GlobalData K n lam v₀} {σ} (h : InT D.ψ D.m D.σ0 σ) : D.IsTau σ (transferredCuspForm D σ) :=
  @Classical.epsilon_spec _ _ (tau_ex D H.ck H.af hn h)
theorem GlobalComparisonHypotheses.sq {v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K} {ι : Type} [Fintype ι] [DecidableEq ι] [h : Nonempty ι] (δ : SqInt v ι) :
    ∃ a, rec' (WeilDeligneTheory.pt K v) ι (squareIntegrableRep δ) = {(a, 0)} := by
  obtain ⟨a, e⟩ := H.r.2 K v ι δ 0 h
  rw [Complex.ofReal_zero, zero_mul, tw_zero, H.r.1] at e
  exact ⟨a, e⟩
theorem GlobalComparisonHypotheses.ckD (hn : 1 ≤ n) {D : GlobalData K n lam v₀} {σ 𝒲} (h : InT D.ψ D.m D.σ0 σ) (c : IsComp D.ψ D.m σ 𝒲) (v) :
    ∃ θ : ℝ, SubInd v.1 (𝒲 v) θ ∧ (θ = 0 ∨ ∃ a ∈ LL K v.1 n (D.ψ.loc v) (𝒲 v), a.2 = θ) := by
  obtain ⟨l, τ, r, φ, φ₀, ⟨d1, d2, ⟨A, T, a1, a2⟩, δ, d4, d5⟩, r0, -, e⟩ :=
    (isLocalLift_of_genericSymplecticFunctoriality H.ck).std K _ n D.ψ D.m σ v.1 _ hn h.1 h.2.1 (whittakerComponent_of_isComp c v)
  rw [lp1] at e
  set s := (Finset.univ.image l).filter (0 < ·) with hs
  have k : ∀ θ, 0 ≤ θ → (∀ c ∈ s, r c ≤ θ) → SubInd v.1 (𝒲 v) θ := fun θ t0 t =>
    ⟨l, τ, fun c => if c ∈ s then r c else 0, A, T, d1, d2, fun c => by
      dsimp only
      split_ifs with z
      · rw [abs_of_nonneg (r0 c)]; exact t c z
      · simpa using t0, fun f hf => ⟨(a1 hf).1, fun l' u hu g => by
        refine ((a1 hf).2 l' u hu g).trans ?_
        congr 2
        exact Finset.prod_congr rfl fun c z => by dsimp only; rw [if_pos z]; rfl⟩, a2⟩
  rcases s.eq_empty_or_nonempty with z | z
  · exact ⟨0, k 0 le_rfl (by simp [z]), .inl rfl⟩
  obtain ⟨c, hc, mx⟩ := s.exists_max_image r z
  obtain ⟨-, d, hd⟩ := d4 c hc
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hc).1
  have : Nonempty (Blk l c) := ⟨⟨i, hi⟩⟩
  obtain ⟨a, ha⟩ := H.sq d
  refine ⟨r c, k _ (r0 c) mx, .inr ⟨(a, 0 + r c), e ▸ Multiset.mem_add.2 (.inl (Multiset.mem_add.2 (.inl ?_))),
    zero_add _⟩⟩
  rw [d5]
  refine Multiset.mem_sum.2 ⟨c, hc, ?_⟩
  rw [hd]
  exact Multiset.mem_map.2 ⟨(a, 0), ha ▸ Multiset.mem_singleton_self _, rfl⟩
def glob (h : Nonempty (GlobalData K n lam v₀)) (hn : 1 ≤ n) (sp : ∀ w, SymmetricPowerDeduction.Spread 1 (lam w)) (X : Aux h.some.ψ n) :
    Glob R K n lam v₀ where
  ψ := h.some.ψ
  m := h.some.m
  σ0 := h.some.σ0
  ℒ := ℒD h.some
  M := X.M
  C := X.C
  l := X.l
  ε := X.ε
  tau := transferredCuspForm h.some
  T_eq τ := by
    show τ ∈ TT K n lam v₀ ↔ _
    rw [TT, dif_pos h]
    exact exists_congr fun σ => and_congr_right fun hσ => ⟨tau_uniq H.af (H.fl _ _ _ _ _ hn) hσ (H.tau hn hσ),
      fun e => e ▸ H.tau hn hσ⟩
  tau0 σ σ' a b := (tau_v0 (H.tau hn a) a).trans (tau_v0 (H.tau hn b) b).symm
  Lε σ 𝒲 a b v β i δ s := by
    have e : W0.par (transferredCuspForm h.some σ) (.inl v.1) = _ := tau_par (H.tau hn a) b v
    rw [e, H.r.1]
    refine ⟨?_, ?_, (lf_c_ne_zero_and_monomial_eq_epsP H.lf H.sh v.1 _ _).2 s⟩ <;> rw [residueCard_eq_point_complex] <;> exact pol_L _ s
  ck σ 𝒲 a b v := by
    have e : W0.par (transferredCuspForm h.some σ) (.inl v.1) = _ := tau_par (H.tau hn a) b v
    rw [e]; exact H.ckD hn a b v
  lead w := H.hs n _ _ ⟨(sp w).1, (sp w).2.1⟩ (h.some.ds w)
  gen := h.some.gen
omit H in
theorem one_le_of {n : ℕ} (h : (2 * n + 1).Prime) : 1 ≤ n :=
  Nat.pos_of_ne_zero fun z => by rw [z] at h; exact Nat.not_prime_one h
def dict (gd : T.GlobalizationDataExist) (cusp : ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (v₀ : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K), CuspFormDictionary₃ R K {v₀})
    (X : ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (v₀ : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K) (ψ : GlobalAddCharacter K.K {v₀}) n, Aux ψ n) : AutomorphicDictionary W0 where
  shape := H.sh
  R := R
  cusp := cusp
  glob K n lam v₀ a b c := glob H (gd K n lam v₀ a b c) (one_le_of a) c (X K v₀ _ n)
end AutomorphicRepresentationsGL
