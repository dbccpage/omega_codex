import Gln.AbelianVarieties.PadicPeriodBound.JetGap.TwoJetOrders
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.ConesAndLattices
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.TateLine
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.RationalLattice

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap.Gap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem Tower Tower.Sight Classical

section
variable (R : Type) [Fintype R] [DecidableEq R] (T : ℕ) {J : ℕ} {S : Type} [CommRing S]
abbrev W0 := Mon (R × (Unit ⊕ Empty)) T
abbrev W1 := Mon (R × (Empty ⊕ R)) T
abbrev TensorIndexType (J : ℕ) := Fin J → W0 R T × W1 R T
variable {R}
def tensorProductMatrix {W : Type} (t : Fin J → Matrix W W S) : Matrix (Fin J → W) (Fin J → W) S := fun x y => ∏ j, t j (x j) (y j)
def tl (J : ℕ) (a : Matrix R R S) : Matrix (TensorIndexType R T J) (TensorIndexType R T J) S :=
  tensorProductMatrix fun _ => (Aff.lin a : Aff R Unit S).tau Empty T ⊗ₖ (Aff.lin a : Aff R Empty S).tau R T
variable {T}
def blockDegreePart (n : ℕ) (t : Matrix (W0 R T) (W0 R T) S) : Matrix (W0 R T × W1 R T) (W0 R T × W1 R T) S :=
  (Matrix.of fun d e => if d.1.degree / n = e.1.degree / n then t d e else 0) ⊗ₖ (1 : Matrix (W1 R T) (W1 R T) S)
variable (T) in
def tt (n : ℕ) (v : Fin J → R → S) : Matrix (TensorIndexType R T J) (TensorIndexType R T J) S :=
  tensorProductMatrix fun j => blockDegreePart (2 ^ (j : ℕ) * n) ((Aff.tr fun r (_ : Unit) => v j r).1.tau Empty T)
def dd (n : ℕ) (α : Fin J → W0 R T) : Matrix (TensorIndexType R T J) (TensorIndexType R T J) ℚ :=
  tensorProductMatrix fun j => blockDegreePart (2 ^ (j : ℕ) * n) fun d e => if e.1 = d.1 + (α j).1 then ∏ v, ((e.1 v).choose ((α j).1 v) : ℚ) else 0
def dgr (n : ℕ) (x : TensorIndexType R T J) : ℕ := ∑ j : Fin J, (T - (x j).1.1.degree / (2 ^ (j : ℕ) * n)) * 2 ^ ((Nat.log 2 T + 1) * j)
def lft {G Γ W : Type} (e : G ≃ Γ × W) (t : Matrix W W S) : Matrix G G S := fun x y =>
  if (e x).1 = (e y).1 then t (e x).2 (e y).2 else 0
end
def logDetOneAddGram {G : Type} [Fintype G] (t : Matrix G G ℂ) : ℝ := Real.log ‖(1 + tᴴ * t).det‖
def bit {G : Type} (d : G → ℕ) (i : ℕ) (a : G) : Prop := d a / 2 ^ i % 2 = 0

def GapLawAuxiliaryProperty : Prop := ∀ (J : ℕ) (W : Type) [Fintype W] (t t' : Fin J → Matrix W W ℂ) (c : ℝ), 0 ≤ c →
  (∀ j, t' j * t j = 1 ∧ ‖(t j).det‖ = 1 ∧ CBdOn c (t j) 0 ∧ CBdOn c (t' j) 0) →
  ‖(tensorProductMatrix t).det‖ = 1 ∧ logDetOneAddGram (tensorProductMatrix t) ≤ card (Fin J → W) * (1 + 2 * c * √J)
def GapLawSecondAuxiliaryProperty : Prop := ∀ (R : Type) [Fintype R] [DecidableEq R] (T J n : ℕ), 0 < n →
  (∀ (S : Type) [CommRing S] (v v' : Fin J → R → S) (a : Matrix R R S), tt T n (v + v') = tt T n v * tt T n v' ∧
    tt T n (0 : Fin J → R → S) = 1 ∧ (tt T n v).det = 1 ∧ tt T n v * tl T J a = tl T J a * tt T n fun j => a *ᵥ v j) ∧
  (∀ (S : Type) [Field S] [CharZero S] (v : Fin J → R → S), tt T n v =
    ∑ α : Fin J → W0 R T, (∏ j, ∏ x, v j x.1 ^ (α j).1 x) • (dd n α).map fun q => (q : S)) ∧
  ∀ α : Fin J → W0 R T, (∃ j : Fin J, 2 ^ (j : ℕ) * n ≤ (α j).1.degree) → dd n α = 0

def JoinLeGridMean : Prop := ∀ (A : Arith) (L : Type) [Field L] [NumberField L] (G V : Type) [Fintype G] [Fintype V] (e ν : ℕ)
  (θ : Matrix G G (MvPolynomial V L)) (x y : A.M.Sub (G × B L)) (s : V → L), Stable x → Stable y →
  (∀ a b v, (θ a b).degreeOf v ≤ e) → e ≤ ν →
  ((ν - e : ℕ) : ℝ) ^ card V * lg (x.map (ratM (θ.map (MvPolynomial.eval s))) ⊔ y : A.M.Sub _) ≤
    ∑ k : V → Fin ν, lg (x.map (ratM (θ.map (MvPolynomial.eval fun v => ((k v : ℕ) + 1 : L)))) ⊔ y : A.M.Sub _)
variable {A : Arith} {dg : Degree A}
def Share {T : Tower} (S : T.Sight) (d : ℝ) : Prop := ∀ j, (card (B (T.L j)) : ℝ) ≤ d * card (S.P j)
def SmallSpreadSmallDefect : Prop := ∃ C : ℝ, ∀ {A : Arith} {dg : Degree A} {T : Tower} (W : LatW dg T) (S : T.Sight) (V : LatV W S) (θ : T.Mat)
  (η : ℝ), 0 < η → Tower.Inv θ → (∀ᶠ j in (T.U : Filter ℕ), ∀ p, ‖((θ j).map (S.σ j p)).det‖ = 1 ∧
    logDetOneAddGram ((θ j).map (S.σ j p)) ≤ η ^ 2 * S.s.r j * card (T.G j)) →
  (∃ f : V.Λ.W →o V.Λ.W, f ⊥ = ⊥ ∧ (∀ x y, f (x ⊔ y) = f x ⊔ f y) ∧ (∀ x y, x ≤ y → val (f y) - val (f x) ≤ val y - val x) ∧
    (∀ x, val x - C * η ≤ val (f x)) ∧ (∀ x, ValLat.rel (f (V.red x)) (V.red (W.op θ x)) ≤ C * η) ∧
    ∀ (Ψ : S.Mat) (N : ℕ → Type) [∀ j, Fintype (N j)] (u : ∀ j, N j → Matrix (T.G j) (T.G j) ℚ) (c : ∀ j, N j → ℂ)
      (z z' : ∀ j, A.M.Sub (T.G j)), Tame Ψ → (∀ᶠ j in (T.U : Filter ℕ), A.Word (z j) ∧ A.Word (z' j) ∧
        (∀ n, (z j).map (u j n) ≤ z' j) ∧ ∀ p v, ∑ g, ‖((Ψ j p * (θ j).map (S.σ j p) -
          (∑ n, c j n • (u j n).map fun q => (q : ℂ)) * Ψ j p) *ᵥ v) g‖ ^ 2 ≤ Real.exp (-2 * S.s.r j) *
            ∑ g, (‖v g‖ ^ 2 + ‖((θ j).map (S.σ j p) *ᵥ v) g‖ ^ 2)) →
      ValLat.rel (V.act Ψ (f ((V.act Ψ).symm (pf V fun j _ => z j)))) (pf V fun j _ => z' j) ≤ C * η) ∧
  ∀ d, Deep S → Share S d → (∀ᶠ j in (T.U : Filter ℕ), (∀ a b, IsIntegral ℤ (θ j a b)) ∧ ∀ σ : T.L j →+* ℂ,
    logDetOneAddGram ((θ j).map σ) ≤ η ^ 2 * S.s.r j * card (T.G j)) → ∀ x ∈ W.K, ∀ y ∈ W.K,
      val (W.op θ x ⊔ y) ≤ val (V.red (W.op θ x) ⊔ V.red y) + C * d * η ^ 2
def TwoSidedGrading : Prop := ∀ {A : Arith} {dg : Degree A} {T : Tower} (W : LatW dg T) (H₁ : ℕ → ℝ) (d : ∀ j, T.G j → ℕ) (n : ℕ → ℕ),
  Mid T H₁ → (∀ j, n j ≤ H₁ j ∧ ∀ a, d j a < 2 ^ n j) → ∃ gr : LengthPreservingMonotoneMap W.N W.N, (∀ x ∈ W.K, gr.f x ∈ W.K) ∧
  ∀ (S : T.Sight) (V : LatV W S) (θ : S.Mat) (z : ∀ j, A.M.Sub (T.G j)) (C : ℝ), Deep S → Tame θ →
    (∀ j p a b, d j a ≠ d j b → θ j p a b = 0) →
    (∀ᶠ j in (T.U : Filter ℕ), A.Word (z j) ∧ -dg.deg (z j) ≤ C * (H₁ j * card (T.G j))) → ∀ x ∈ W.K,
    val (V.act θ (V.red (gr.f x)) ⊔ pf V fun j _ => PeriodBoundGradedLattices.Gr.cuts (bit (d j)) (n j) (z j)) ≤
      val (V.act θ (V.red x) ⊔ pf V fun j _ => z j)
def CutProperty : Prop := ∀ (A : Arith) (G : Type) [Fintype G] (d : G → ℕ) (n : ℕ) (t : Matrix G G ℚ) (x y : A.M.Sub G),
  (∀ a, d a < 2 ^ n) → (∀ a b, d a < d b → t a b = 0) → x.map t ≤ y →
  (PeriodBoundGradedLattices.Gr.cuts (bit d) n x).map (Matrix.of fun a b => if d a = d b then t a b else 0) ≤ PeriodBoundGradedLattices.Gr.cuts (bit d) n y

structure GapParameters where
  J : ℕ → ℕ
  T : ℕ → ℕ
  a : ℕ → ℕ
  n : ℕ → ℕ
  t : ℕ → ℝ
def HasWordHeightLE (dg : Degree A) {G : Type} [Fintype G] [Nonempty G] (h : ℝ) (z : Fil (Tm A.toLeveledPartitionPartyModel G)) : Prop :=
  ∀ b, A.Word (z.step b ()) ∧ -dg.deg (z.step b ()) ≤ h * card G
structure Mod {R : Type} [Fintype R] [DecidableEq R] (r₀ : R) (w : GapParameters) (i : ℕ) {G Γ : Type} [Fintype G] [Nonempty G]
    (e : G ≃ Γ × TensorIndexType R (w.T i) (w.J i)) (ε φ : ℝ) (z : Fil (Tm A.toLeveledPartitionPartyModel G)) : Prop where
  low : ∀ α b, (z.step b ()).map (lft e (dd (w.n i) α)) ≤
    z.step (b - ∑ j : Fin (w.J i), (α j).1 (r₀, .inl ()) / (2 ^ (j : ℕ) * w.a i * √(w.t i))) ()
  far : φ ≤ dist ((mvV A.toLeveledPartitionPartyModel 1 (lft e (tt (w.T i) (w.n i) fun _ => Pi.single r₀ 1))).fil z) z
  tail : dist z (z.clip ε⁻¹.toNNReal) ≤ ε
structure Pair (dg : Degree A) (K : IntermediateField ℚ ℂ) {R : Type} [Fintype R] [DecidableEq R] (r₀ : R) (χ : Matrix R R ℂ)
    (w : GapParameters) (ρ : ℕ → ℝ) (d ε φ : ℝ) where
  T : Tower
  H₁ : ℕ → ℝ
  mid : Mid T H₁
  W : LatW dg T
  S : Bool → T.Sight
  V : ∀ b, LatV W (S b)
  deep : ∀ b, Deep (S b) ∧ Share (S b) d ∧ ∀ i, H₁ i ≤ (S b).s.et i
  κ : ∀ i, K →+* T.L i
  σκ : ∀ b i p x, (S b).σ i p (κ i x) = x
  Γ : ℕ → Type
  e : ∀ i, T.G i ≃ Γ i × TensorIndexType R (w.T i) (w.J i)
  num : ∀ᶠ i in (T.U : Filter ℕ), 0 < w.J i ∧ w.J i ≤ w.t i ∧ 0 < w.n i ∧ w.n i * ε ^ 7 ≤ w.a i ∧
    ((w.J i + w.T i + 2 ^ w.J i * w.n i + 1 : ℕ) : ℝ) ^ 2 ≤ min (H₁ i) (ρ i) ∧
    (ε ^ 4 / d) ^ 2 * (S false).s.r i = 2 * (2 ^ w.J i * w.n i * ρ i) * √(w.J i)
  top : Tendsto w.J T.U atTop ∧ Tendsto (fun i => (S false).s.r i / (S true).s.r i) T.U (𝓝 0)
  Ψ : ∀ b, (S b).Mat
  tame : ∀ b, Tame (Ψ b)
  conj : ∀ b i p v, 0 < w.n i → Ψ b i p * lft (e i) (tt (w.T i) (w.n i) v) = lft (e i) (tt (w.T i) (w.n i) fun j => χ *ᵥ v j) * Ψ b i p
  io : ∀ i, LengthPreservingMonotoneMap (Tm A.toLeveledPartitionPartyModel (T.G i)) (W.Tj i)
  io_eq : ∀ i z, W.e i ((io i).f z) = ext (T.L i) (z ())
  x : Fil W.N
  x_mem : x ∈ WF.St W.K
  z : ∀ i, Fil (Tm A.toLeveledPartitionPartyModel (T.G i))
  ui : Fil.UniformlySquareIntegrable T.U z
  mod : ∃ C, ∀ᶠ i in (T.U : Filter ℕ), HasWordHeightLE dg (C * H₁ i) (z i) ∧ Mod r₀ w i (e i) ε φ (z i)
  near : ∀ b, dist ((LengthPreservingMonotoneMap.ofIso ((V b).act (Ψ b)) ((V b).act_val _)).fil ((LengthPreservingMonotoneMap.mk _ (V b).red_val (V b).red_top).fil x))
    ((LengthPreservingMonotoneMap.mk _ (V b).red_val (V b).red_top).fil (W.U.lim fun i => (io i).fil (z i))) ≤ ε
def Bad (K : IntermediateField ℚ ℂ) {R : Type} [Fintype R] (θ : R → ℂ) (α β : ℝ) (J : ℕ) (ρ : ℝ) : Prop := ∀ i < J, ∃ a : R → ℂ,
  (∀ x, a x ∈ K ∧ IsIntegral ℤ (a x) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ (a x)‖ ≤ Real.exp (2 ^ i * ρ)) ∧
    ‖θ ⬝ᵥ a‖ ≤ Real.exp (-α * (2 ^ i * ρ)) ∧ Real.exp (-β * (2 ^ i * ρ)) < ‖θ ⬝ᵥ a‖
def TwoObjectsStatement : Prop := ∃ C : ℝ, ∀ {A : Arith} (dg : Degree A) (K : IntermediateField ℚ ℂ) [NumberField K] {R : Type} [Fintype R]
  [DecidableEq R] (r₀ : R) χ w ρ (d ε φ β : ℝ) (P : Pair dg K r₀ χ w ρ d ε φ), Complex.I ∈ K → 1 ≤ d → 0 < ε → ε ≤ 1 →
  (∀ᶠ i in (P.T.U : Filter ℕ), Bad K (χ r₀) (C * d ^ 2 / ε ^ 16) β (w.J i) (ρ i)) → φ ≤ C * ε

open MumfordTateTateForms MumfordTateTateForms.Q in
def PairStatement : Prop := ∀ {A : Arith} (dg : Degree A), ∃ φ > (0 : ℝ), ∀ ε > (0 : ℝ), ε ≤ φ → ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (n : ℕ)
  (Δ : Cusped K n) (l : ℕ), Complex.I ∈ K → l.Prime → Δ.Bdd l → ∀ (J : Type) [Fintype J] (j : J → ℕ) (Cr : Carrier n j)
  (u : Idx n j → ℤ), (∃ w : Idx n j → ℤ, ∑ x, u x * w x = 1) →
  (∀ a γ, ∃ z : (ZMod (l ^ a))ˣ, Δ.conj j (l ^ a) u γ = z • fun x => (u x : ZMod (l ^ a))) →
  ∃ (r₀ : Cr.R) (χ : Matrix Cr.R Cr.R ℂ) (w : GapParameters) (ρ₀ : ℕ → ℝ), χ r₀ = Function.extend Cr.top (MumfordTateTateForms.T.deRhamFrameForm Δ j fun x => u x) 0 ∧
    ∀ ρ ≥ ρ₀, Nonempty (Pair dg K r₀ χ w ρ (2 * Module.finrank ℚ K) ε φ)

end PeriodBoundJetGap.Gap
