import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.LongChainStatements
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.PuncturedPlane.FramesJetOperators

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open MumfordTateTateForms MumfordTateTateForms.Q Setup Arena

variable {K : IntermediateField ℚ ℂ} {n : ℕ} {J : Type} [Fintype J] {j : J → ℕ}
abbrev Pi1 (Δ : Cusped K n) := FundamentalGroup (Pl Δ.S) Δ.x
open Classical in
def unitOrOne₂ {M : Type} [Monoid M] (a : M) : Mˣ := if h : IsUnit a then h.unit else 1
def hat (Cr : Carrier n j) (F : Type) [CommRing F] (M : Matrix (Fin n) (Fin n) F) : Matrix Cr.R Cr.R F :=
  Cr.θ F M * diagonal (Function.update 1 (Cr.sp 0) (Ring.inverse (Cr.θ F M).det))
def letterShear (Cr : Carrier n j) (C : Type) (i : Cr.ι) (a : Fin n → ℤ) : (Aff Cr.R C ℤ)ˣ :=
  Aff.nil (∑ b, a b • Cr.A i b) (by simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Cr.sq, _root_.smul_zero, Finset.sum_const_zero])
def word (Δ : Cusped K n) (Cr : Carrier n j) (C : Type) (w : Option (Cr.ι × Pi1 Δ × Pi1 Δ)) : (Aff Cr.R C ℤ)ˣ :=
  w.elim 1 fun w => unitOrOne₂ (Aff.lin (hat Cr ℤ (Δ.ρ w.2.1))) * letterShear Cr C w.1 Δ.δ * unitOrOne₂ (Aff.lin (hat Cr ℤ (Δ.ρ w.2.2)))
def DistinguishedRowSet (Cr : Carrier n j) : Set Cr.R := {r | r ≠ Cr.sp 1 ∧ r ≠ Cr.sp 2}

structure Fix (Δ : Cusped K n) (Cr : Carrier n j) where
  C : ℝ
  nu : ℕ
  u : Fin nu → Pi1 Δ
  gen : Submodule.span ℤ (Set.range fun a => Δ.ρ (u a) *ᵥ Δ.δ) = ⊤
  en : ℕ → Option (Cr.ι × Pi1 Δ × Pi1 Δ)
  ns : ℕ
  rs : Fin ns → {p : Cr.R × Cr.R // p.1 ≠ p.2 ∧ p.1 ∈ DistinguishedRowSet Cr ∧ p.2 ∈ DistinguishedRowSet Cr}

section
variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] (C' : Type) [Fintype C'] (N T : ℕ) {μ : Type}
abbrev Amb (R C C' : Type) [Fintype R] [DecidableEq R] (N T : ℕ) (μ : Type) :=
  (Aff R C (ZMod N))ˣ × Mon (R × (C ⊕ C')) T × μ
def scaledAffineActionMatrix (h : (Aff R C ℤ)ˣ) (c : Matrix μ μ ℂ) : Matrix (Amb R C C' N T μ) (Amb R C C' N T μ) ℂ :=
  kr ℂ (Units.map (Aff.map (Int.castRingHom _)) h) (intCastMatrix₂ ℂ (h.1.tau C' T) ⊗ₖ c)
end
def Two {G : Type} [Fintype G] [DecidableEq G] (h : ℝ) (t : Matrix G G ℂ) : Prop :=
  CBdOn h t 0 ∧ ∃ t', t' * t = 1 ∧ CBdOn h t' 0

structure Split (Δ : Cusped K n) (L : Type) [Field L] (N : ℕ) where
  ι : L →+* ℂ
  κ : K →+* L
  ι_κ : ∀ x, ι (κ x) = x
  ext : ∀ σ : L →+* ℂ, (∀ x, σ (κ x) = x) → ∃ γ : ℂ ≃ₐ[K] ℂ, ∀ x, γ (ι x) = σ x
  through : ∀ γ : ℂ ≃ₐ[K] ℂ, (∀ x, γ (ι x) = ι x) → Δ.r N γ = 1

open Classical in
structure Dat {Δ : Cusped K n} {Cr : Carrier n j} (X : Fix Δ Cr) (C C' : Type) [Fintype C] [Fintype C'] {L : Type} [Field L]
    {N : ℕ} [NeZero N] (Sp : Split Δ L N) (T τ m nw : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ] (deg : μ → ℕ) where
  Φ : (ℂ ≃ₐ[K] ℂ) → (Matrix (Amb Cr.R C C' N T μ) (Amb Cr.R C C' N T μ) ℂ)ˣ
  b : Bool → (ℂ ≃ₐ[K] ℂ) → μ → (Aff Cr.R C (ZMod N))ˣ
  b_lin : ∀ e γ q, (b e γ q).1.b = 0 ∧ ∀ r ∈ DistinguishedRowSet Cr, ∀ r' ∉ DistinguishedRowSet Cr, (b e γ q).1.a r r' = 0
  sc : (ℂ ≃ₐ[K] ℂ) → Matrix μ μ ℂ
  cs : Fin X.ns → ℕ → Matrix μ μ ℂ
  sh : Fin X.ns → Matrix (Amb Cr.R C C' N T μ) (Amb Cr.R C C' N T μ) ℂ
  sh_eq : ∀ i, sh i = ∑ a ∈ Finset.range (T + 1), kr ℂ 1 (intCastMatrix₂ ℂ ((Aff.sh (X.rs i).2.1 (a : ℤ)).1.tau C' T) ⊗ₖ cs i a)
  two : (∀ γ, Two (X.C * m) (scaledAffineActionMatrix C' N T (1 : (Aff Cr.R C ℤ)ˣ) (sc γ))) ∧ ∀ i, Two (X.C * m) (sh i)
  fac : ∀ γ, (Φ γ).1 = blk (b true γ) * scaledAffineActionMatrix C' N T 1 (sc γ) * blk (b false γ) * (List.ofFn sh).prod
  tri : ∀ γ, Tri (fun a => deg a.2.2) (Φ γ).1 (kr ℂ (unitOrOne₂ (Aff.lin (Cr.θ _ (Δ.r N γ⁻¹))))
    ((Aff.lin (hat Cr ℂ Δ.Ω)).tau C' T ⊗ₖ (1 : Matrix μ μ ℂ)))
  comm : ∀ γ (x : Matrix Cr.R C ℤ), (∀ r, x r ≠ 0 → Cr.lv r = 0 ∧ r ≠ Cr.sp 0) → Commute (Φ γ).1 (scaledAffineActionMatrix C' N T (Aff.tr x) 1)
  Θ : Cr.ι → Fin X.nu → Matrix (Amb Cr.R C C' N T μ) (Amb Cr.R C C' N T μ) L
  d : ℕ
  d_le : d ≠ 0 ∧ (d : ℝ) ≤ Real.exp (X.C * (τ * m))
  int : ∀ i a x y, IsIntegral ℤ (d * Θ i a x y) ∧ ∀ σ : L →+* ℂ, ‖σ (Θ i a x y)‖ ≤ Real.exp (X.C * (τ * m))
  shallow : ∀ i a γ, CBdOn (X.C * m - τ * m) ((Φ γ).1 * (Θ i a).map (fun x => γ (Sp.ι x)) * (Φ γ)⁻¹.1 -
    scaledAffineActionMatrix C' N T (letterShear Cr C i (Δ.ρ (X.u a) *ᵥ Δ.δ)) 1) 0
  deep : ∀ i a γ, ∃ (s : ℕ → Matrix μ μ ℂ) (β : Matrix _ _ ℂ), (β.rank : ℝ) ≤ X.C / τ * card (Amb Cr.R C C' N T μ) ∧
    CBdOn (X.C * (τ * m) - τ ^ 2 * m) ((Φ γ).1 * (Θ i a).map (fun x => γ (Sp.ι x)) * (Φ γ)⁻¹.1 -
      ∑ w ∈ Finset.range nw, scaledAffineActionMatrix C' N T (word Δ Cr C (X.en w)) (s w)) β

def CuspedLatticeDatumStatement : Prop := ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (n : ℕ) (Δ : Cusped K n) (l : ℕ), Complex.I ∈ K → l.Prime →
  Δ.Bdd l → ∀ (J : Type) [Fintype J] (j : J → ℕ) (Cr : Carrier n j), ∃ X : Fix Δ Cr, ∀ τ, 1 ≤ τ → ∃ n₀, ∀ (a N : ℕ) [NeZero N],
    N = l ^ a → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (Sp : Split Δ L N) (q : ℕ), 0 < q ∧
      ∀ (C C' : Type) [Fintype C] [Fintype C'] (T : ℕ), ∃ m₀, ∀ m ≥ m₀, ∀ nw ≥ n₀,
        Nonempty (Dat X C C' Sp T τ m nw (Fin q × Fin m) fun p => p.2)

structure Low (Cr : Carrier n j) (s : ℕ) : Type 1 where
  Kd : Type
  [fin : Fintype Kd]
  S : Setup Cr.R Kd
  D : Rd S s
  l : ℕ
  k : Cr.R → ℕ → Kd
  sp : D.sp = Cr.sp
  Tp : D.Tp = Set.range Cr.top
  R₁ : D.R₁ = DistinguishedRowSet Cr
  I_eq : D.I = 1
  T_le : ∀ i, S.T i ≤ S.P₀ i
  k_inj : ∀ r r', ∀ c ≤ Cr.lv r, ∀ c' ≤ Cr.lv r', k r c = k r' c' → r = r' ∧ c = c'
  two : 2 ≤ l
  num : ∀ i, D.ν i (Cr.sp 0) = 1 ∧ ∀ r, (r ≠ Cr.sp 0 → D.ν i r * l ^ Cr.co r = S.N i) ∧ ∀ c ≤ Cr.lv r, l ∣ S.M i (k r c) ∧
      S.M i (k r c) * l ^ (Cr.lv r + Cr.co r) = S.N i
attribute [instance] Low.fin
def WordsFixKappaStatement : Prop := ∀ (K : IntermediateField ℚ ℂ) (n : ℕ) (Δ : Cusped K n) (J : Type) [Fintype J] (j : J → ℕ) (Cr : Carrier n j)
  (s : ℕ) (E : Low Cr s) (Pl : Plain E.S) (w) (h : E.S.IntegralAffineSequences), h = (fun i => word Δ Cr (E.S.C i) w) →
  h ∈ E.S.BoundedTranslationShearSubgroup ∧ Pl.m (dg h) h (Pl.pt E.D.κ) = Pl.pt E.D.κ

structure Big (A : Arith) (Δ : Cusped K n) (Cr : Carrier n j) (s : ℕ) extends Low Cr s where
  Ar : Arena A S
  X : Fix Δ Cr
  τ : ℕ → ℕ
  m : ℕ → ℕ
  τ_top : Tendsto τ S.U atTop
  H_eq : ∀ᶠ i in (S.U : Filter ℕ), Ar.X.H i = τ i * m i ∧ Ar.X.H₁ i ≤ m i
  y_eq : Ar.y = Ar.Pl.pt D.κ
  h_eq : ∀ w i, Ar.h w i = word Δ Cr (S.C i) (X.en w)
  Sp : ∀ i, Split Δ (Ar.X.L i) (S.N i)
  nw : ℕ → ℕ
  nw_eq : ∀ᶠ i in (S.U : Filter ℕ), nw i = Ar.nb i
  dat : ∀ i, Dat X (S.C i) (Fin (S.J i)) (Sp i) (S.T i) (τ i) (m i) (nw i) (Ar.X.μ i) (Ar.X.deg i)

namespace Big
variable {A : Arith} {Δ : Cusped K n} {Cr : Carrier n j} {s : ℕ} (E : Big A Δ Cr s)
structure Eye where
  V : E.Ar.Sight
  fine : Fine V E.Ar.n E.Ar.X.H₁
  et : ∀ i, E.Ar.X.H₁ i ≤ V.s.et i ∧ (E.m i : ℝ) ≤ V.s.et i
  γ : ∀ i, V.P i → (ℂ ≃ₐ[K] ℂ)
  σ_eq : ∀ i p x, V.σ i p x = γ i p ((E.Sp i).ι x)
  k : ∀ i, V.P i → E.S.G i
  k_eq : ∀ i p, (k i p).1 = Aff.lin (Cr.θ _ (Δ.r (E.S.N i) (γ i p)⁻¹))
  a : (Matrix Cr.R Cr.R ℂ)ˣ
  a_eq : a.1 = hat Cr ℂ Δ.Ω
variable {E}
def Eye.Shallow (O : E.Eye) : Prop := ∀ᶠ i in (E.S.U : Filter ℕ), O.V.s.r i ≤ E.τ i * E.m i
def Eye.Deep (O : E.Eye) : Prop :=
  (∀ᶠ i in (E.S.U : Filter ℕ), E.Ar.X.H i ≤ O.V.s.et i ∧ O.V.s.r i ≤ E.τ i ^ 2 * E.m i) ∧ PeriodBoundGradedLattices.Deep O.V
def Eye.red (O : E.Eye) (Lk : E.Ar.Lk O.V) (x : E.Ar.W.X) : Lk.Y := sub Lk O.k (E.S.gl O.a) (Lk.red x)
variable (E)
def Keeps (φ : E.Ar.W.X → E.Ar.W.X) : Prop := Iso φ ∧ ∀ x ∈ E.Ar.W.K, φ x ∈ E.Ar.W.K
def OpsQ : Prop := ∀ u : Idx n j → K, ∃ φ, E.Keeps φ ∧ ∀ (O : E.Eye) (Lk : E.Ar.Lk O.V) x, O.red Lk (φ x) =
  sub Lk 1 (fun _ => addRow (Cr.sp 1) (Function.extend Cr.top (tensorPowerAction j Δ.Ωᵀ fun x => (u x : ℂ)) 0)) (O.red Lk x)
def Carried : Prop := (∃ O : E.Eye, O.Shallow) → ∃ u ∈ E.Ar.W.K, ∀ (O : E.Eye) (Lk : E.Ar.Lk O.V),
  O.Deep → O.red Lk u = Arena.c Lk E.D.κ
def conjugateFamily₃ (v : Idx n j → ℤ) {ρ : ℕ} (γ : Fin ρ → (ℂ ≃ₐ[K] ℂ)) (δ : ℕ → (ℂ ≃ₐ[K] ℂ)) : Rd.Fm E.S ρ :=
  fun i k => Function.extend Cr.top (Δ.conj j _ v (δ i * γ k)) 0
def Reads (v : Idx n j → ℤ) {ρ : ℕ} (γ : Fin ρ → (ℂ ≃ₐ[K] ℂ)) (lam : Fin s → Idx n j → ℤ) : Prop :=
  (∃ O : E.Eye, O.Shallow) ∧ (∀ i δ a, ∑ x, (lam a x : ZMod (E.S.N i)) * Δ.conj j _ v δ x = 0) ∧
  ∃ Λ : Long E.D ρ, Fits Λ E.Ar.toPre ∧ Λ.z = E.conjugateFamily₃ v γ 1 ∧ (∀ δ, Λ.Same (E.conjugateFamily₃ v γ δ)) ∧
  ∀ k, ∃ O : E.Eye, O.Deep ∧ ∀ i p, ∃ a : Fin ρ → ZMod (E.S.N i), (fun x => (v x : ZMod (E.S.N i))) =
    Δ.conj j _ v (O.γ i p * γ k) + ∑ k', (Λ.l * a k') • Δ.conj j _ v (O.γ i p * γ k')
end Big

def AllBig (p : ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {n : ℕ} {Δ : Cusped K n} {J : Type} [Fintype J] {j : J → ℕ}
    {Cr : Carrier n j} {s : ℕ} {A : Arith}, Big A Δ Cr s → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (n : ℕ) (Δ : Cusped K n) (J : Type) [Fintype J] (j : J → ℕ)
    (Cr : Carrier n j) (s : ℕ) (A : Arith) (E : Big A Δ Cr s), p E
def CuspedLatticeReadingStatement : Prop := AllBig fun E => ∀ V (Lk : E.Ar.Lk V), SubLaws Lk → Read E.D Lk
def CuspedLatticeSharpStatement : Prop := AllBig fun E => ∀ V (Lk : E.Ar.Lk V) (ρ : ℕ) (Λ : Long E.D ρ), SubLaws Lk → Fits Λ E.Ar.toPre →
  PeriodBoundGradedLattices.Sharp Λ Lk
def LatticeOperatorsStatement : Prop := AllBig fun E => E.OpsQ
def LatticeCarrierStatement : Prop := AllBig fun E => E.Carried
def Rows (Δ : Cusped K n) (j : J → ℕ) (v : Idx n j → ℤ) {s t : ℕ} (u : Fin t → Idx n j → K) (lam : Fin s → Idx n j → ℤ) : Prop :=
  let ψ := fun k => tensorPowerAction j Δ.Ωᵀ fun x => (u k x : ℂ)
  s < t ∧ LinearIndependent ℂ ψ ∧ (fun x => (v x : ℂ)) ∈ Submodule.span ℂ (Set.range ψ) ∧
    LinearIndependent ℂ fun a k => ∑ x, ψ k x * (lam a x : ℂ)
def CuspedLatticeLimitStatement : Prop := AllBig fun {K _ n Δ _ _ j _ s _} E => ∀ (v : Idx n j → ℤ) (ρ t : ℕ)
  (γ : Fin ρ → (ℂ ≃ₐ[K] ℂ)) (u : Fin t → Idx n j → K) lam, E.Reads v γ lam → Rows Δ j v u lam → ρ + s ≤ t
def ScaleProperty : Prop := ∀ A : Arith, Degree A → ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (n : ℕ) (Δ : Cusped K n) (l : ℕ),
  Complex.I ∈ K → l.Prime → Δ.Bdd l → ∀ (J : Type) [Fintype J] (j : J → ℕ) (Cr : Carrier n j) (v : Idx n j → ℤ) (ρ s : ℕ)
  (γ : Fin ρ → (ℂ ≃ₐ[K] ℂ)) (lam : Fin s → Idx n j → ℤ), 0 < ρ → Δ.Indep j l v γ →
  (∀ a δ i, ∑ x, (lam i x : ZMod (l ^ a)) * Δ.conj j _ v δ x = 0) → ∃ (ρ' : ℕ) (γ' : Fin ρ' → (ℂ ≃ₐ[K] ℂ)), ρ ≤ ρ' ∧
    ∃ E : Big A Δ Cr s, E.Reads v γ' lam

end PeriodBoundGradedLattices
