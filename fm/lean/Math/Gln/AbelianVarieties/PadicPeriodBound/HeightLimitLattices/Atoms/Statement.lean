import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Statement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v

abbrev ResiduesAndBoxes (R Kd : Type) (N J : ℕ) (M : Kd → ℕ) := (R → ZMod N) × ∀ c : Kd × Fin J, Fin (M c.1)
instance {R C S : Type} [Fintype R] [DecidableEq R] [Fintype C] [CommRing S] [Finite S] : Fintype (Aff R C S)ˣ :=
  haveI : Finite (Aff R C S) := .of_injective (fun h => (h.a, h.b)) fun _ _ e => Aff.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  Fintype.ofFinite _
section
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {N J : ℕ} {M : Kd → ℕ}
def ResiduesAndBoxes.ξ (S : Type) [CommRing S] (ω : ResiduesAndBoxes R Kd N J M) (c : Kd × Fin J) : S := ((ω.2 c : ℕ) : S)
def ResiduesAndBoxes.mv (k : Aff R (Kd × Fin J) (ZMod N)) (ω : ResiduesAndBoxes R Kd N J M) : ResiduesAndBoxes R Kd N J M := (k.app ω.1 (ω.ξ _), ω.2)
theorem ResiduesAndBoxes.mv_mul (k k' : Aff R (Kd × Fin J) (ZMod N)) (ω : ResiduesAndBoxes R Kd N J M) : ResiduesAndBoxes.mv (k * k') ω = ResiduesAndBoxes.mv k (ResiduesAndBoxes.mv k' ω) :=
  Prod.ext (by
    change _ = k.a *ᵥ (k'.a *ᵥ ω.1 + k'.b *ᵥ ω.ξ _) + k.b *ᵥ ω.ξ _
    simp [ResiduesAndBoxes.mv, Aff.app, Matrix.add_mulVec, Matrix.mulVec_add, add_assoc]) rfl
theorem ResiduesAndBoxes.mv_one (ω : ResiduesAndBoxes R Kd N J M) : ResiduesAndBoxes.mv 1 ω = ω := Prod.ext (by simp [ResiduesAndBoxes.mv, Aff.app]) rfl
def ResiduesAndBoxes.perm (H : Type) : (Aff R (Kd × Fin J) (ZMod N))ˣ →* Equiv.Perm (ResiduesAndBoxes R Kd N J M × H) :=
  MonoidHom.toHomPerm
    { toFun k := Prod.map (ResiduesAndBoxes.mv k.1) id
      map_one' := funext fun ω => Prod.ext (ResiduesAndBoxes.mv_one _) rfl
      map_mul' _ _ := funext fun ω => Prod.ext (ResiduesAndBoxes.mv_mul _ _ _) rfl }
end

structure Setup (R Kd : Type) [Fintype R] [DecidableEq R] [Fintype Kd] : Type 1 where
  U : Ultrafilter ℕ
  le : (U : Filter ℕ) ≤ atTop
  L : ℕ → Type
  [fld : ∀ j, Field (L j)]
  [nf : ∀ j, NumberField (L j)]
  P₀ : ℕ → ℕ
  N : ℕ → ℕ
  T : ℕ → ℕ
  J : ℕ → ℕ
  M : ℕ → Kd → ℕ
  [N_ne : ∀ j, NeZero (N j)]
  [J_ne : ∀ j, NeZero (J j)]
  P₀_ge : ∀ j, 3 ≤ P₀ j
  P₀_top : Tendsto P₀ atTop atTop
  J_top : Tendsto J atTop atTop
  N_le : ∃ c : ℕ, ∀ j, P₀ j ^ 2 ≤ N j ∧ N j ∣ P₀ j ^ c
  M_ge : ∀ j k, P₀ j ^ 2 ≤ M j k ∧ M j k ∣ N j
  ν : ∀ j, UniformizingLabelling (ResiduesAndBoxes R Kd (N j) (J j) (M j) × ((Fin (J j) → Fin (N j)) × (Fin (J j) → ZMod (N j * P₀ j)))) (P₀ j ^ P₀ j)
  H : ℕ → ℝ
  H₀ : ℕ → ℝ
  H₀_ge : ∀ j, 1 ≤ H₀ j
  T_le : ∀ j, (T j + 1) * Real.log (P₀ j) ≤ H₀ j
  H₀_le : ∀ j, H₀ j ≤ H j
  small : ∃ C : ℝ, ∀ᶠ j in (U : Filter ℕ), Small (L j) (C * H₀ j) ∧ Real.log (2 * card (((Aff R (Kd × Fin (J j)) (ZMod (N j)))ˣ ×
    Mon (R × (Kd × Fin (J j) ⊕ Fin (J j))) (T j)) × B (L j)) + 2) ≤ C * H₀ j
  Pm : ℕ → Finset Nat.Primes
  Pm_ne : ∀ j, (Pm j).Nonempty
  MemDyadicInterval : ∀ j, ∀ P ∈ Pm j, P₀ j < P.1 ∧ P.1 ≤ 2 * P₀ j
  many : Tendsto (fun j => H₀ j / (Pm j).card) U (𝓝 0)
attribute [instance] Setup.fld Setup.nf Setup.N_ne Setup.J_ne

namespace Setup
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] (S : Setup R Kd)
abbrev C (j : ℕ) := Kd × Fin (S.J j)
abbrev Ω (j : ℕ) := ResiduesAndBoxes R Kd (S.N j) (S.J j) (S.M j)
abbrev G (j : ℕ) := (Aff R (S.C j) (ZMod (S.N j)))ˣ
abbrev σ (j : ℕ) := Mon (R × (S.C j ⊕ Fin (S.J j))) (S.T j)
def LevelLogScale (j : ℕ) : ℝ := Real.log (S.P₀ j)
abbrev reg : Reg := { S with G := S.G, σ := S.σ, π := fun j => (S.ν j).π.comp (ResiduesAndBoxes.perm _) }
def τ {F : Type} [CommRing F] (j : ℕ) (h : Aff R (S.C j) F) : Matrix (S.σ j) (S.σ j) F := h.tau (Fin (S.J j)) (S.T j)
abbrev LevelPrimeIndex := Σ j, S.Pm j
instance (i : S.LevelPrimeIndex) : Fact (i.2.1.1).Prime := ⟨i.2.1.2⟩
abbrev RowsResiduesBoxes (i : S.LevelPrimeIndex) := (R → ZMod i.2.1.1) × S.Ω i.1
open Classical in
instance (i : S.LevelPrimeIndex) : Fintype (S.RowsResiduesBoxes i) := inferInstance
abbrev F : Filter S.LevelPrimeIndex := Filter.comap Sigma.fst S.U
abbrev Var := ∀ i, Setoid (S.RowsResiduesBoxes i)
abbrev IntegralAffineSequences := ∀ j, (Aff R (S.C j) ℤ)ˣ
def Pol {F : Type} [Norm F] {ι : ℕ → Type} (x : ∀ j, ι j → F) : Prop :=
  ∃ c : ℕ, ∀ᶠ j in (S.U : Filter ℕ), ∀ a, ‖x j a‖ ≤ (S.P₀ j : ℝ) ^ c
def BoundedTranslationShearSubgroup : Subgroup S.IntegralAffineSequences := Subgroup.closure
  ({h | ∃ b : ∀ j, Matrix R (S.C j) ℤ, S.Pol (fun j (p : R × S.C j) => b j p.1 p.2) ∧ h = fun j => Aff.tr (b j)} ∪
   {h | ∃ (r r' : R) (e : r ≠ r') (c : ℕ → ℤ), S.Pol (fun j (_ : Unit) => c j) ∧ h = fun j => Aff.sh e (c j)})
variable {S}
def dg (h : S.IntegralAffineSequences) (j : ℕ) : S.G j := Units.map (Aff.map (Int.castRingHom _)) (h j)
def pb (k : ∀ j, S.G j) (h : S.IntegralAffineSequences) (Y : S.Var) : S.Var := fun i => Setoid.comap
  (fun w => ((Aff.map (Int.castRingHom _) (h i.1).1).app w.1 (w.2.ξ _), w.2.mv (k i.1).1)) (Y i)
def atom (r : R) (f : ∀ j, S.Ω j → ℤ) : S.Var := fun i => Setoid.ker fun w => w.1 r - (f i.1 w.2 : ZMod _)
def partitionVariable (Y : ∀ j, Setoid (S.Ω j)) : S.Var := fun i => Setoid.comap Prod.snd (Y i.1)
abbrev Sml (Y : S.Var) : Prop := HasFewClasses S.F (fun i => S.LevelLogScale i.1) Y
end Setup

open Setup in
structure Plain {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] (S : Setup R Kd) where
  Y : Type
  [met : MetricSpace Y]
  [had : Hadamard Y]
  [cone : HCone Y]
  pt : S.Var → Y
  sys : PtSys S.F (fun i => S.LevelLogScale i.1) pt
  K : Set Y
  closed : IsClosed K
  cn : IsClosedUnderAddSmul K
  mv : (∀ j, S.G j) → (∀ j, Matrix (S.σ j) (S.σ j) ℤ) → Y → Y
  mv_iso : ∀ k (h : S.IntegralAffineSequences), Iso (mv k fun j => S.τ j (h j).1)
  atom : ∀ r (f : ∀ j, S.Ω j → ℤ), (∀ j ω, |f j ω| ≤ S.N j) → pt (Setup.atom r f) ∈ K ∧
    ∀ k, ∀ h ∈ S.BoundedTranslationShearSubgroup, mv k (fun j => S.τ j (h j).1) (pt (Setup.atom r f)) = pt (pb k h (Setup.atom r f))
  party : ∀ y, Sml (Setup.partitionVariable y) → pt (Setup.partitionVariable y) ∈ K ∧
    ∀ k (h : S.IntegralAffineSequences), mv k (fun j => S.τ j (h j).1) (pt (Setup.partitionVariable y)) = pt (pb k h (Setup.partitionVariable y))
attribute [instance] Plain.met Plain.had Plain.cone

structure Arena (A : Arith) {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] (S : Setup R Kd) where
  Pl : Plain S
  W : LimitConeOverField A S.reg.tower
  io : Pl.Y → W.X
  inclusion_isoOn : IsoOn Pl.K io
  io_mem : ∀ x ∈ Pl.K, io x ∈ W.K
  look : ∀ V : S.reg.tower.Sight, (∀ j, S.H₀ j ≤ V.s.et j) → Nonempty (Look (R := S.reg) W V Pl.K io Pl.mv)

def Slow (p : ∀ {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd], Setup R Kd → Prop) : Prop :=
  ∀ (R Kd : Type) [Fintype R] [DecidableEq R] [Fintype Kd] (P₀ T : ℕ → ℕ), Tendsto P₀ atTop atTop →
    Tendsto (fun j => Real.log (T j) / Real.log (P₀ j)) atTop (𝓝 1) → (∀ j, T j ≤ P₀ j) →
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ S : Setup R Kd, S.P₀ = P₀ → S.T = T → (∀ j, S.J j ≤ b j + 1) → p S
def LatticeSettingStatement : Prop := ∀ A : Arith, Degree A → Slow fun S => Nonempty (Arena A S)

namespace Setup
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] (S : Setup R Kd) {A : Arith}
abbrev Hat (j : ℕ) := S.Ω j × ((Fin (S.J j) → Fin (S.N j)) × (Fin (S.J j) → ZMod (S.N j * S.P₀ j)))
instance (j) : NeZero (S.N j * S.P₀ j) := ⟨mul_ne_zero (NeZero.ne _) (by have := S.P₀_ge j; omega)⟩
open Classical in
instance (j) : Fintype (S.Hat j) := inferInstance
abbrev V (j : ℕ) := R × (S.C j ⊕ Fin (S.J j))
variable {S}
def col {j} (ω : S.Hat j) : S.C j ⊕ Fin (S.J j) → ℕ := Sum.elim (fun c => ω.1.2 c) fun c => ω.2.1 c
def row {j} {F : Type} [CommRing F] (u : S.V j → F) (ω : S.Hat j) (r : R) : F := ∑ c, u (r, c) * (col ω c : F)
def sc (S : Setup R Kd) (j : ℕ) : ℝ≥0 := (NNReal.sqrt (S.LevelLogScale j).toNNReal)⁻¹
def ptB {Z : Zero A S.reg} (B : Bar Z) (Y : ∀ i : S.reg.PrimePointIndex, Setoid (S.Hat i.1)) : B.Y :=
  B.act 1 (fun j P => (evM (S.T j) (ptM (Kbar P)))⁻¹) (B.par fun i => S.sc i.1 • (A.res i.2.1).F ((S.ν i.1).par (Y i)))
def lin (G : ∀ j, S.Hat j → ℤ) (l : ∀ j (P : S.Pm j), R → ZMod P.1.1) (x : ∀ i : S.reg.PrimePointIndex, S.V i.1 → ZMod i.2.1.1.1) :
    ∀ i : S.reg.PrimePointIndex, Setoid (S.Hat i.1) := fun i => Setoid.ker fun ω => (G i.1 ω : ZMod _) + l i.1 i.2.1 ⬝ᵥ row (x i) ω
def Star (G : ∀ j, S.Hat j → ℤ) : Prop := ∀ j, ∃ a, ∀ ω : S.Hat j,
  G j ω = (ω.2.2 a).val + G j (ω.1, ω.2.1, Function.update ω.2.2 a 0)
def toId (i : S.reg.PrimePointIndex) (ω : S.Hat i.1) : S.RowsResiduesBoxes ⟨i.1, i.2.1⟩ := (row (ptM _ i.2.2) ω, ω.1)

structure BarLaws {Z : Zero A S.reg} (B : Bar Z) : Prop where
  T_le : ∀ j, S.T j ≤ S.P₀ j
  J_le : Tendsto (fun j => (S.J j : ℝ) / S.LevelLogScale j) S.U (𝓝 0)
  sys : PtSys S.reg.most (fun i => S.LevelLogScale i.1) (ptB B)
  ren : ∀ (g : ∀ j, S.Pm j → Equiv.Perm (S.Hat j)) Y, HasFewClasses S.reg.most (fun i => S.LevelLogScale i.1) Y →
    B.act (fun j P => (S.ν j).π (g j P)) 1 (ptB B Y) = ptB B fun i => Setoid.comap (g i.1 i.2.1).symm (Y i)
  const : ∀ t (Y : ∀ j, Setoid (S.Hat j)), Reg.UnB t → HasFewClasses S.reg.most (fun i => S.LevelLogScale i.1) (fun i => Y i.1) →
    B.act 1 t (ptB B fun i => Y i.1) = ptB B fun i => Y i.1
  red : ∀ (Y : ∀ j, S.σ j → Setoid (S.Hat j)), (∃ c : ℕ, ∀ j s, Det (S.P₀ j ^ c) ⊤ (Y j s)) →
    ∃ x ∈ Z.K, B.φ.fam (fun _ => x) = ptB B fun i => Y i.1 i.2.2
  shift : ∀ G l (b : ∀ j, S.V j → ℤ), Star G → B.act 1 (fun j _ => intCastMatrix₂ _ (shift (S.T j) (b j)))
    (ptB B (lin G l fun i => ptM _ i.2.2)) = ptB B (lin G l fun i v => ptM _ i.2.2 v + b i.1 v)
  shear : ∀ G l (r r' : R) (e : r ≠ r') (c : ℕ → ℤ), Star G → B.act 1 (fun j _ => intCastMatrix₂ _ (S.τ j (Aff.sh e (c j)).1))
    (ptB B (lin G l fun i => ptM _ i.2.2)) = ptB B (lin G (fun j P => l j P + Pi.single r' (c j * l j P r)) fun i => ptM _ i.2.2)
  unif : ∀ ε > 0, ∀ᶠ i in S.reg.most, IsNearUniform ε fun ω => (toId i ω, ω.2.2)
end Setup

def ValueAlongCurveStatement : Prop := ∀ A : Arith, Slow fun S => ∀ (Z : Zero A S.reg) (B : Bar Z), Setup.BarLaws B
def AtomStatement₂ : Prop := ∀ (A : Arith) {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] (S : Setup R Kd) (Z : Zero A S.reg)
  (B : Bar Z), Setup.BarLaws B → ∀ r, ∃ k ∈ Z.K, B.φ.fam (fun _ => k) =
    Setup.ptB B (Setup.lin (fun _ ω => (ω.2.2 0).val) (fun _ _ => Pi.single r 1) fun i => ptM _ i.2.2)

end HeightLimitLattices
