import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Ground
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.DeRhamLine
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.JetFrames
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.JetOrderAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.ShearInterpolation

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open MumfordTateTateForms MumfordTateTateForms.Q MumfordTateTateForms.T Setup PeriodBoundGradedLattices.Arena

variable {K : IntermediateField ℚ ℂ} {n : ℕ} {J : Type} [Fintype J] {j : J → ℕ}
section
variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] {C' : Type} [Fintype C'] {N T : ℕ} {μ : Type} [Fintype μ] [DecidableEq μ]
open Classical in
def IsUnitMulSpecialLinearAction (R₁ R₂ : Set R) {L : Type} [Field L] (θ : Matrix (Amb R C C' N T μ) (Amb R C C' N T μ) L) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : Algebra ℚ A) (π : A →+* Matrix μ μ L) (a : Matrix R R A) (l : Aˣ),
    a.det = 1 ∧ (∀ r r', r ∉ R₁ ∨ r' ∉ R₂ → a r r' = (1 : Matrix R R A) r r') ∧ ∀ x y, θ x y =
      if x.1 = y.1 then π (l * (Aff.lin a : Aff R C A).tau C' T x.2.1 y.2.1) x.2.2 y.2.2 else 0
variable (C' T μ) in
def mo {S : Type} [CommRing S] (k : (Aff R C (ZMod N))ˣ) (h : Aff R C S) : Matrix (Amb R C C' N T μ) (Amb R C C' N T μ) S :=
  kr S k (h.tau C' T ⊗ₖ (1 : Matrix μ μ S))
variable (C' N T μ) in
def mz (S : Type) [CommRing S] (h : (Aff R C ℤ)ˣ) : Matrix (Amb R C C' N T μ) (Amb R C C' N T μ) S :=
  mo C' T μ (Units.map (Aff.map (Int.castRingHom _)) h) (Aff.map (Int.castRingHom S) h.1)
end

open Classical in
structure Link {Δ : Cusped K n} {Cr : Carrier n j} {X : Fix Δ Cr} {C C' : Type} [Fintype C] [Fintype C'] {L : Type} [Field L]
    {N : ℕ} [NeZero N] {Sp : Split Δ L N} {T τ m m₁ nw : ℕ} {μ μ₁ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype μ₁] [DecidableEq μ₁]
    {deg : μ → ℕ} {deg₁ : μ₁ → ℕ} (D : Dat X C C' Sp T τ m nw μ deg) (D₁ : Dat X C C' Sp T τ m₁ nw μ₁ deg₁) (e : μ ≃ μ₁ × ν)
    (q d : ℕ) (r : Res L (q ^ d)) (c : ℕ) (α : Idx n j → K) where
  one : ∃ w < nw, X.en w = none
  Θ' : Cr.ι → Fin X.nu → Matrix (Amb Cr.R C C' N T μ) (Amb Cr.R C C' N T μ) (𝓞 L)
  int : ∀ i a x y (σ : L →+* ℂ), ‖σ (Θ' i a x y)‖ ≤ Real.exp (X.C * (τ * m))
  deep : ∀ i a γ, ∃ (s : ℕ → Matrix μ μ ℂ) (β : Matrix _ _ ℂ), (β.rank : ℝ) ≤ X.C / τ * card (Amb Cr.R C C' N T μ) ∧
    CBdOn (X.C * (τ * m) - τ ^ 2 * m) ((D.Φ γ).1 * (Θ' i a).map (fun x => γ (Sp.ι x)) * (D.Φ γ)⁻¹.1 -
      ∑ w ∈ Finset.range nw, scaledAffineActionMatrix C' N T (word Δ Cr C (X.en w)) (s w)) β
  Θ₀ : Cr.ι → Fin X.nu → Matrix (Amb Cr.R C C' N T μ₁) (Amb Cr.R C C' N T μ₁) (𝓞 L)
  Θ₀_eq : ∀ i a, (Θ₀ i a).map (algebraMap _ L) = (D₁.d : L) • D₁.Θ i a
  Ψ : Bool → En (Amb Cr.R C C' N T μ) r.O
  carry : ∀ i a, ∃ w : 𝓞 L, jetGapDef4 (AddMonoidHom.range (Ψ true * lin (cp e ((Θ₀ i a).map r.ρ)) -
    lin ((w • Θ' i a).map r.ρ) * Ψ true : En _ _)) ≤ X.C / τ
  b : Bool → μ → (Aff Cr.R C (ZMod N))ˣ
  b_lin : ∀ t x, (b t x).1.b = 0 ∧ ∀ r ∈ DistinguishedRowSet Cr, ∀ r' ∉ DistinguishedRowSet Cr, (b t x).1.a r r' = 0
  S : Bool → Matrix (Amb Cr.R C C' N T μ) (Amb Cr.R C C' N T μ) (𝓞 L)
  S_sl : ∀ t, IsUnitMulSpecialLinearAction (DistinguishedRowSet Cr) (DistinguishedRowSet Cr) ((S t).map (algebraMap _ L))
  sc : Bool → En μ r.O
  nu : ∀ t, Nu q c (Ψ t)
  fac : Ψ true = lin (Da.bk _ _ (b true)) * lin ((S true).map r.ρ) * scal _ _ (sc true) * lin (Da.bk _ _ (b false))
  fac₀ : Ψ false = lin ((S false).map r.ρ) * scal _ _ (sc false)
  tri : TriQ (fun x => deg x.2.2) (Ψ true) (Ψ false)
  comm : ∀ x : Matrix Cr.R C ℤ, (∀ r, x r ≠ 0 → Cr.lv r = 0 ∧ r ≠ Cr.sp 0) → Commute (Ψ true) (lin (mz C' N T μ r.O (Aff.tr x)))
  t : Matrix (Idx n j) (Idx n j) (𝓞 L)
  x₀ : Idx n j
  y₀ : Idx n j
  t_row : x₀ ≠ y₀ ∧ ∀ x, (t x₀ x : L) = Sp.κ (α x)
  t_det : r.ρ t.det ∣ q ^ c
  row : Ψ false * lin (mo C' T μ 1 (addRow (Cr.sp 1) (Function.extend Cr.top (r.ρ ∘ t y₀) 0)).1) =
    lin (mo C' T μ 1 (addRow (Cr.sp 1) (Function.extend Cr.top (r.ρ ∘ t x₀) 0)).1) * Ψ false

def Moved (Δ : Cusped K n) (j : J → ℕ) (θ : Idx n j → ℂ) : Prop := ∃ C e q₀, ∀ q > q₀, ∀ v, Over q v → ∃ φ : Phi Δ v q C, ∃ σ,
  Frob q v σ ∧ ∃ x y, (q : ℝ)⁻¹ ^ e < v (tensorPowerAction j (φ.φ.top e)ᵀ θ x * σ (θ y) - tensorPowerAction j (φ.φ.top e)ᵀ θ y * σ (θ x))
def DatT : Prop := ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (n : ℕ) (Δ : Cusped K n) (l : ℕ), Complex.I ∈ K → l.Prime →
  Δ.Bdd l → ∀ (J : Type) [Fintype J] (j : J → ℕ) (Cr : Carrier n j) (α : Idx n j → K), (∀ x, IsIntegral ℤ (α x : ℂ)) →
  Moved Δ j (fun x => α x) → ∃ X : Fix Δ Cr, ∀ τ, 1 ≤ τ → ∃ n₀, ∀ (a N : ℕ) [NeZero N], N = l ^ a →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (Sp : Split Δ L N) (s : ℕ), 0 < s ∧
      ∀ (C C' : Type) [Fintype C] [Fintype C'] (T : ℕ), ∀ nw ≥ n₀, ∃ (c q₀ m₀ : ℕ) (m' : ℕ → ℕ)
        (dat : ∀ m, m₀ ≤ m → Dat X C C' Sp T τ m nw (Fin s × Fin m) fun p => p.2), ∀ q > q₀, q.Prime →
        ∀ m m₁ d (h : m₀ ≤ m) (h₁ : m₀ ≤ m₁), m' q ≤ m₁ → m = q * m₁ → c < d → c * τ * d ≤ m₁ →
          ∃ (r : Res L (q ^ d)) (e : Fin s × Fin m ≃ (Fin s × Fin m₁) × Fin q), Along e (fun p => p.2) (fun p => p.2) ∧
            Nonempty (Link (dat m h) (dat m₁ h₁) e q d r c α)

section
variable {A : Arith} {Δ : Cusped K n} {Cr : Carrier n j} {s : ℕ}
def Lst (E : Big A Δ Cr s) (v : E.Ar.W.X) : Prop :=
  v ∈ E.Ar.W.K ∧ ∀ (O : E.Eye) (Lk : E.Ar.Lk O.V), O.Deep → Ca.jetFrameReduction Lk v = c Lk E.D.κ
def Tr (E : Big A Δ Cr s) (r : Cr.R) (k : E.Kd) (a : ℕ) : E.Ar.X.reg.tower.Mat :=
  fun i => mz (Fin (E.S.J i)) (E.S.N i) (E.S.T i) _ _ (trc (fun _ => Pi.single r 1) k a i)
def Hull (E : Big A Δ Cr s) (v : E.Ar.W.X) : Prop := ∀ Z : Set E.Ar.W.X, IsClosed Z → Hadamard.GConvex Z → E.Ar.io (Ca.P0 E) ∈ Z →
  (∀ i a, ∀ x ∈ Z, E.Ar.W.op (Ca.JetFrameMatrix₂ E i a) x ∈ Z) → (∀ r k a, Cr.lv r = 0 → r ≠ Cr.sp 0 → (∀ i, E.S.M i k ≤ E.D.ν i r) →
    ∀ x ∈ Z, E.Ar.W.op (Tr E r k a) x ∈ Z) → v ∈ Z
end
def TwoJetCarrierStatement : Prop := AllBig fun E => (∃ O : E.Eye, O.Shallow) → ∃ v, Lst E v ∧ Hull E v
def SpecialLinearStatement : Prop := AllBig fun {_ _ _ _ _ _ _ Cr _ _} E => WLaws E.Ar.up → (∃ O : E.Eye, O.Deep) → ∀ R₁ R₂ : Set Cr.R, R₁ ⊆ R₂ →
  ∀ θ : E.Ar.X.reg.tower.Mat, (∀ᶠ i in (E.S.U : Filter ℕ), IsUnitMulSpecialLinearAction R₁ R₂ (θ i)) → Tower.Inv θ ∧ ∀ y ∈ E.Ar.Pl.K,
    (∀ r ∈ R₁, ∀ r' ∈ R₂, ShFix E.Ar.Pl y r r') → E.Ar.W.op θ (E.Ar.io y) = E.Ar.io y

structure Com (Δ : Cusped K n) (Cr : Carrier n j) (s : ℕ) extends Low Cr s where
  P : Pre S
  X : Fix Δ Cr
  F : Fld
  τ : ℕ → ℕ
  τ_top : Tendsto τ S.U atTop
  y_eq : P.y = P.Pl.pt D.κ
  h_eq : ∀ w i, P.h w i = word Δ Cr (S.C i) (X.en w)
  Sp : ∀ i, Split Δ (F.L i) (S.N i)
  nw : ℕ → ℕ
  nw_eq : ∀ᶠ i in (S.U : Filter ℕ), nw i = P.nb i
section
variable {Δ : Cusped K n} {Cr : Carrier n j} {s : ℕ}
structure Lev (A : Arith) (Z : Com Δ Cr s) where
  a : Mu Z.S.reg Z.F
  up : Upper A a.ext Z.P.src Z.P.n
  m : ℕ → ℕ
  H_eq : ∀ᶠ i in (Z.S.U : Filter ℕ), a.H i = Z.τ i * m i ∧ a.H₁ i ≤ m i
  dat : ∀ i, Dat Z.X (Z.S.C i) (Fin (Z.S.J i)) (Z.Sp i) (Z.S.T i) (Z.τ i) (m i) (Z.nw i) (a.μ i) (a.deg i)
abbrev Lev.E {A : Arith} {Z : Com Δ Cr s} (V : Lev A Z) : Big A Δ Cr s :=
  ⟨Z.toLow, ⟨Z.P, V.a.ext, V.up⟩, Z.X, Z.τ, V.m, Z.τ_top, V.H_eq, Z.y_eq, Z.h_eq, Z.Sp, Z.nw, Z.nw_eq, V.dat⟩
structure Both (A : Arith) (Z : Com Δ Cr s) (α : Idx n j → K) where
  hi : Lev A Z
  lo : Lev A Z
  exists_deep_placeData : (∃ O : hi.E.Eye, O.Deep) ∧ (∃ O : lo.E.Eye, O.Deep) ∧ ∃ O : lo.E.Eye, O.Shallow
  wl : WLaws hi.up
  v : hi.up.W.X
  lst : Lst hi.E v
  w : Win hi.a lo.a
  Q : QLook hi.up lo.up w v
  c : ℕ → ℕ
  c_small : Tendsto (fun i => (c i : ℝ) * (Z.S.T i + 1) / w.d i) Z.S.U (𝓝 0)
  q_le : ∀ i, w.d i * Real.log (w.q i).1 ≤ hi.m i
  link : ∀ i, Link (hi.dat i) (lo.dat i) (w.e i) (w.q i).1 (w.d i) (w.r i) (c i) α
def Both.Ψ {A : Arith} {Z : Com Δ Cr s} {α} (Y : Both A Z α) (t : Bool) : Y.w.Op := fun i => (Y.link i).Ψ t
end
def AllBoth (p : ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {n : ℕ} {Δ : Cusped K n} {J : Type} [Fintype J] {j : J → ℕ}
    {Cr : Carrier n j} {s : ℕ} {A : Arith} {Z : Com Δ Cr s} {α}, Both A Z α → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (n : ℕ) (Δ : Cusped K n) (J : Type) [Fintype J] (j : J → ℕ)
    (Cr : Carrier n j) (s : ℕ) (A : Arith) (Z : Com Δ Cr s) α (Y : Both A Z α), p Y
def TwoJetLawStatement : Prop := AllBoth fun {_ _ _ _ _ _ _ Cr _ _ Z _} Y => Win.Tame (Y.Ψ false) ∧
  (∃ u, Lst Y.lo.E u ∧ Y.Q.act (Y.Ψ false) (Y.Q.red₁ (Y.lo.up.gr u)) = Y.Q.red (Y.hi.up.gr Y.v)) ∧ ∀ y ∈ Z.P.Pl.K,
    (∀ r ∈ DistinguishedRowSet Cr, ∀ r' ∈ DistinguishedRowSet Cr, ShFix Z.P.Pl y r r') → Y.Q.act (Y.Ψ false) (Y.Q.red (Y.hi.up.io y)) = Y.Q.red (Y.hi.up.io y)

section
variable {Cr : Carrier n j} {s : ℕ} (E : Low Cr s) (Pl : Plain E.S) (u : Idx n j → ℤ)
def ff : Pl.Y := Pl.pt (partitionVariable fun i => Setoid.ker fun ω => (Function.extend Cr.top (fun x => (u x : ZMod (E.S.N i))) 0) ⬝ᵥ ω.1) ⊞₂
  Pl.pt (atom (Cr.sp 1) 0)
def pp : Pl.Y := Pl.pt E.D.κ ⊞₂ ff E Pl u
open Classical in
def newBoxColumnMatrix (ι : Cr.R ↪ Fin s) (a i : ℕ) : Matrix Cr.R (E.S.C i) (ZMod (E.S.N i)) :=
  fun r x => if x = E.S.cl (E.D.kd (.inl (ι r))) a i then 1 else 0
structure PlLaws : Prop where
  mem : ff E Pl u ∈ Pl.K ∧ pp E Pl u ∈ Pl.K
  ren : ∀ k : ∀ i, E.S.G i, (∀ i, (k i).1.b = 0 ∧ ∃ z : (ZMod (E.S.N i))ˣ, Function.extend Cr.top (fun x => (u x : ZMod _)) 0 ᵥ* (k i).1.a =
    z • Function.extend Cr.top (fun x => (u x : ZMod _)) 0) → Pl.m k 1 (ff E Pl u) = ff E Pl u
  sh : ∀ r r', r ≠ Cr.sp 1 → ShFix Pl (ff E Pl u) r r'
  add : ∀ z : ℕ → ℤ, E.S.Pol (fun i (_ : Unit) => z i) →
    Pl.m 1 (fun i => addRow (Cr.sp 1) (z i • Function.extend Cr.top u 0)) (pp E Pl u) = pp E Pl u
  spare : ShFix Pl (pp E Pl u) (Cr.sp 1) (Cr.sp 0)
  ip : ip (pp E Pl u) (Pl.pt (atom (Cr.sp 1) 0)) = 1
  mean : ∀ ι : Cr.R ↪ Fin s, ∃ C : ℝ, ∀ (g : ∀ i, (Matrix Cr.R Cr.R (ZMod (E.S.N i)))ˣ) (k : ℕ),
    nrm (boxSum (fun a => Pl.m (fun i => Aff.tr ((g i).1 * newBoxColumnMatrix E ι a i)) 1 (pp E Pl u)) k) ^ 2 ≤ 3 * k ^ 2 + C * k
  four : ∀ r : ℕ → Cr.R, Set.InjOn r (Set.Iio 4) → nrm (boxSum (fun a => Pl.pt (atom (r a) 0)) 4) = 2
end
def TwoJetOrdersProperty : Prop := ∀ (n : ℕ) (J : Type) [Fintype J] (j : J → ℕ) (Cr : Carrier n j) (s : ℕ) (E : Low Cr s) (Pl : Plain E.S)
  (u : Idx n j → ℤ), Nontrivial (Idx n j) → (∃ w : Idx n j → ℤ, ∑ x, u x * w x = 1) → PlLaws E Pl u
def Lined (Δ : Cusped K n) (j : J → ℕ) (l : ℕ) (u : Idx n j → ℤ) (α : Idx n j → K) : Prop :=
  (∃ w : Idx n j → ℤ, ∑ x, u x * w x = 1) ∧ (∀ a γ, ∃ z : (ZMod (l ^ a))ˣ, Δ.conj j (l ^ a) u γ = z • fun x => (u x : ZMod (l ^ a))) ∧
    ∃ z : ℂ, tensorPowerAction j Δ.Ωᵀ (fun x => (α x : ℂ)) = z • fun x => (u x : ℂ)
def TwoJetOrdersConclusion : Prop := AllBoth fun {_ _ _ Δ _ _ j Cr s _ Z α} _ => ∀ u, Lined Δ j Z.l u α → (∀ i, ∃ a, Z.S.N i = Z.l ^ a) →
  card Cr.R ≤ s → False
def TwoJetScaleStatement : Prop := ∀ A : Arith, Degree A → ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (n : ℕ) (Δ : Cusped K n) (l : ℕ),
  Complex.I ∈ K → l.Prime → Δ.Bdd l → ∀ (J : Type) [Fintype J] (j : J → ℕ) (Cr : Carrier n j) (α : Idx n j → K) (s : ℕ),
  (∀ x, IsIntegral ℤ (α x : ℂ)) → Moved Δ j (fun x => α x) → ∃ Z : Com Δ Cr s, Z.l = l ∧ (∀ i, ∃ a, Z.S.N i = l ^ a) ∧
    Nonempty (Both A Z α)

end PeriodBoundJetGap
