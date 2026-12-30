import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Basic

open Filter Topology Matrix Fintype NumberField
open scoped NNReal
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone

open Classical in
def Unif {Ω Γ : Type} [Fintype Ω] (f : Ω → Γ) : Prop :=
  ∀ a b, (Finset.univ.filter fun ω => f ω = a).card = (Finset.univ.filter fun ω => f ω = b).card
def Det {Ω : Type} (m : ℕ) (Y Y' : Setoid Ω) : Prop :=
  ∀ ω, ∃ s : Finset Ω, s.card ≤ m ∧ ∀ ω', Y ω ω' → ∃ x ∈ s, Y' x ω'
def IsPar (A : Arith) (y : A.M.F) : Prop := ∃ (c : ℝ≥0) (x : LeveledPartitionParty Name), x.Plus ∧ y = c • A.F x

open Classical in
structure PartitionPartySystem (A : Arith) (Ω : Type) [Fintype Ω] where
  π : Equiv.Perm Ω →* GG Name
  F : Setoid Ω → A.M.F
  par : ∀ Y, IsPar A (F Y)
  mv : ∀ (g : Equiv.Perm Ω) Y, A.mv (π g) (F Y) = F (Setoid.comap g.symm Y)
  nrm_le : ∀ Y, nrm (F Y) ^ 2 ≤ Real.log (card Ω)
  nrm_unif : ∀ {Γ : Type} [Fintype Γ] (f : Ω → Γ), Unif f → nrm (F (Setoid.ker f)) ^ 2 = Real.log (card Γ)
  ip_le : ∀ Y Y', Y ≤ Y' → ip (F Y) (F Y') = nrm (F Y') ^ 2
  det : ∀ m Y Y', Det m Y Y' → Det m Y' Y → dist (F Y) (F Y') ≤ 2 * √(Real.log m)
  flat : ∀ {ι : Type} [Fintype ι] {Γ : ι → Type} [∀ i, Fintype (Γ i)] (Y : ∀ i, Ω → Γ i),
    Unif (fun ω i => Y i ω) → ∃ Ψ : (ι → ℝ≥0) → A.M.F, (∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧
      (∀ (c : ℝ≥0) a, Ψ (c • a) = c • Ψ a) ∧
      (∀ a b, dist (Ψ a) (Ψ b) ^ 2 = ∑ i, Real.log (card (Γ i)) * ((a i : ℝ) - b i) ^ 2) ∧
      ∀ J : Set ι, Ψ (J.indicator 1) = F (Setoid.ker fun ω (i : J) => Y i ω)

open Classical in
def rightTranslationMatrix₂ (R : Type) [Zero R] [One R] {G : Type} [Group G] (k : G) : Matrix G G R :=
  fun g' g => if g' * k = g then 1 else 0
def CBdOn {G : Type} [Fintype G] (h : ℝ) (t b : Matrix G G ℂ) : Prop :=
  ∀ v, b *ᵥ v = 0 → ∑ g, ‖(t *ᵥ v) g‖ ^ 2 ≤ Real.exp (2 * h) * ∑ g, ‖v g‖ ^ 2

structure Tower : Type 1 where
  U : Ultrafilter ℕ
  le : (U : Filter ℕ) ≤ atTop
  L : ℕ → Type
  [fld : ∀ j, Field (L j)]
  [nf : ∀ j, NumberField (L j)]
  G : ℕ → Type
  [grp : ∀ j, Group (G j)]
  [fin : ∀ j, Fintype (G j)]
  π : ∀ j, G j →* GG Name
  H : ℕ → ℝ
  H_ge : ∀ j, 1 ≤ H j
  small : ∃ C : ℝ, ∀ᶠ j in (U : Filter ℕ), Small (L j) (C * H j) ∧
    Real.log (2 * card (G j × B (L j)) + 2) ≤ C * H j
attribute [instance] Tower.fld Tower.nf Tower.grp Tower.fin

structure Tower.Sight (T : Tower) : Type 1 where
  s : Scale
  U_eq : s.U = T.U
  P : ℕ → Type
  [fin : ∀ j, Fintype (P j)]
  σ : ∀ j, P j → T.L j →+* ℂ
  places : ∀ j, Places (σ j)
  w_eq : ∀ j, s.w j = card (T.G j × (P j × Bool))
  adm : s.NormalizedTendsto (fun j => er (s.et j) (card (T.G j × B (T.L j)))) 0
attribute [instance] Tower.Sight.fin

namespace Tower
variable (T : Tower)
abbrev Mat := ∀ j, Matrix (T.G j) (T.G j) (T.L j)
variable {T}
open Classical in
def Inv (θ : T.Mat) : Prop := ∀ᶠ j in (T.U : Filter ℕ), IsUnit (θ j)
def Int (θ : T.Mat) : Prop := ∃ C : ℝ, ∀ᶠ j in (T.U : Filter ℕ), ∀ g g', IsIntegral ℤ (θ j g g') ∧
  ∀ σ : T.L j →+* ℂ, ‖σ (θ j g g')‖ ≤ Real.exp (C * T.H j)
namespace Sight
variable (S : T.Sight)
abbrev Mat := ∀ j, S.P j → Matrix (T.G j) (T.G j) ℂ
abbrev Fam (A : Arith) := ∀ j, S.P j → A.M.F
variable {S}
open Classical in
def Tame (t : S.Mat) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in (T.U : Filter ℕ), ∀ p, CBdOn (C * S.s.et j) (t j p) 0 ∧
  ∃ t', t' * t j p = 1 ∧ CBdOn (C * S.s.et j) t' 0
def Off (t t' : S.Mat) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ᶠ j in (T.U : Filter ℕ), ∀ p,
  ∃ b : Matrix (T.G j) (T.G j) ℂ, (b.rank : ℝ) ≤ ε * card (T.G j) ∧ CBdOn (C * S.s.et j - S.s.r j) (t j p - t' j p) b
def Mean (S : T.Sight) (f : ∀ j, S.P j → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun j => (∑ p, f j p) / card (S.P j)) T.U (𝓝 c)
def Par {A : Arith} (y : S.Fam A) : Prop := ∃ R : ℝ, ∀ᶠ j in (T.U : Filter ℕ), ∀ p, IsPar A (y j p) ∧ nrm (y j p) ≤ R
end Sight
def Par (T : Tower) {A : Arith} (y : ℕ → A.M.F) : Prop :=
  ∃ R : ℝ, ∀ᶠ j in (T.U : Filter ℕ), IsPar A (y j) ∧ nrm (y j) ≤ R
end Tower

structure LimitConeOverField (A : Arith) (T : Tower) where
  X : Type
  [met : MetricSpace X]
  [had : Hadamard X]
  [cone : HCone X]
  K : Set X
  K_closed : IsClosed K
  K_box : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K
  K_smul : ∀ (c : ℝ≥0), ∀ x ∈ K, c • x ∈ K
  par : (ℕ → A.M.F) → X
  par_mem : ∀ y, T.Par y → par y ∈ K
  op : T.Mat → X → X
  op_iso : ∀ θ, Tower.Inv θ → Isometry (op θ) ∧ ∀ (c : ℝ≥0) x, op θ (c • x) = c • op θ x
  op_mem : ∀ θ q₁ q₂, Tower.Inv θ → Tower.Inv q₂ → Tower.Int q₁ → Tower.Int q₂ →
    (∀ᶠ j in (T.U : Filter ℕ), q₂ j * θ j = q₁ j) → ∀ x ∈ K, op θ x ∈ K
attribute [instance] LimitConeOverField.met LimitConeOverField.had LimitConeOverField.cone

open Tower Tower.Sight in
structure View {A : Arith} {T : Tower} (W : LimitConeOverField A T) (S : T.Sight) where
  Y : Type 1
  [met : MetricSpace Y]
  [had : Hadamard Y]
  [cone : HCone Y]
  red : W.X → Y
  red_lip : LipschitzWith 1 red
  red_nrm : ∀ x, nrm (red x) = nrm x
  red_smul : ∀ (c : ℝ≥0) x, red (c • x) = c • red x
  red_iso : S.s.NormalizedTendsto (fun j => T.H j * card (T.G j × B (T.L j))) 0 →
    ∀ x ∈ W.K, ∀ y ∈ W.K, dist (red x) (red y) = dist x y
  fam : S.Fam A → Y
  fam_congr : ∀ y z, (∀ᶠ j in (T.U : Filter ℕ), y j = z j) → fam y = fam z
  fam_const : ∀ y, T.Par y → fam (fun j _ => y j) = red (W.par y)
  Low : S.Fam A → Prop
  low_par : ∀ y, Sight.Par y → Low y
  low_box : ∀ y z, Low y → Low z → Low (fun j p => y j p ⊞₂ z j p) ∧ fam (fun j p => y j p ⊞₂ z j p) = fam y ⊞₂ fam z
  low_smul : ∀ (c : ℝ≥0) y, Low y → Low (fun j p => c • y j p) ∧ fam (fun j p => c • y j p) = c • fam y
  low_near : ∀ y z, Low y → S.Mean (fun j p => dist (y j p) (z j p) ^ 2) 0 → Low z
  low_dist : ∀ y z, Low y → Low z → S.Mean (fun j p => dist (y j p) (z j p) ^ 2) (dist (fam y) (fam z) ^ 2)
  act : S.Mat → Y → Y
  act_iso : ∀ t, Tame t → Isometry (act t) ∧ ∀ (c : ℝ≥0) y, act t (c • y) = c • act t y
  act_mul : ∀ t t' t'', Tame t → Tame t' → (∀ᶠ j in (T.U : Filter ℕ), ∀ p, t'' j p = t j p * t' j p) →
    ∀ y, act t'' y = act t (act t' y)
  act_perm₂ : ∀ (k : ∀ j, S.P j → T.G j) y, Low y → Low (fun j p => A.mv (T.π j (k j p)) (y j p)) ∧
    act (fun j p => rightTranslationMatrix₂ ℂ (k j p)) (fam y) = fam fun j p => A.mv (T.π j (k j p)) (y j p)
  off_red : ∀ t θ, Tame t → Tower.Inv θ → Off t (fun j p => (θ j).map (S.σ j p)) →
    ∀ x, act t (red x) = red (W.op θ x)
  off_fam : ∀ t (N : ℕ → Type) [∀ j, Fintype (N j)] (k : ∀ j, S.P j → N j → T.G j) (c : ∀ j, S.P j → N j → ℂ) y,
    Tame t → Off t (fun j p => ∑ n, c j p n • rightTranslationMatrix₂ ℂ (k j p n)) → Low y →
    S.Mean (fun j p => (∑ n, dist (y j p) (A.mv (T.π j (k j p n)) (y j p))) ^ 2) 0 → act t (fam y) = fam y
attribute [instance] View.met View.had View.cone

def PartitionSystemStatement : Prop := ∀ (A : Arith) (Ω : Type) [Fintype Ω], 2 ≤ card Ω → Nonempty (PartitionPartySystem A Ω)
def LimitConeSystemStatement : Prop := ∀ (A : Arith), Degree A → ∀ T : Tower, ∃ W : LimitConeOverField A T, ∀ S : T.Sight, Nonempty (View W S)

end HeightLimitLattices
