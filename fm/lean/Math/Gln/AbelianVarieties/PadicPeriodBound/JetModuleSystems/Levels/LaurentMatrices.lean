import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeSystemStatements

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical
open MumfordTateTateForms.N (mx)

abbrev LevelCoefficients (V k : Type) [Field k] := FractionRing (MvPolynomial V k)
abbrev LL (V k : Type) [Field k] := LaurentSeries (LevelCoefficients V k)
section
variable (V k : Type) [Field k]
def cst : k →+* LL V k := (HahnSeries.C : LevelCoefficients V k →+* LL V k).comp (algebraMap k _)
def xv : Option V → LL V k := fun v => v.elim (HahnSeries.single 1 1) fun v => HahnSeries.C (algebraMap (MvPolynomial V k) _ (.X v))
def Lat (ι : Type) (n : ℕ) : Submodule (LevelCoefficients V k) (ι → LL V k) where
  carrier := {x | ∀ i, ∀ r : ℤ, r < n → (x i).coeff r = 0}
  add_mem' h h' i r l := by simp [h i r l, h' i r l]
  zero_mem' _ _ _ := rfl
  smul_mem' c x h i r l := by simp [h i r l]
variable {V k} [Fintype V] {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Box (s : Option V → ℕ) := ∀ v, Fin (s v)
def emb {s : Option V → ℕ} (x : ι × Box s → k) : ι → LL V k := fun i => ∑ e : Box s, cst V k (x (i, e)) * ∏ v, xv V k v ^ (e v : ℕ)
def Rep (ε : ℝ) (s : Option V → ℕ) (φ : Matrix κ ι (LL V k)) (θ : Matrix (κ × Box s) (ι × Box s) k) : Prop :=
  ∃ (W : Submodule (LevelCoefficients V k) (κ → LL V k)) (U : Submodule k (ι × Box s → k)), W.FG ∧ Module.finrank (LevelCoefficients V k) W ≤ ε * (s none * card ι) ∧
    (1 - ε) * card (ι × Box s) ≤ Module.finrank k U ∧ (∀ x ∈ Lat V k ι (s none), φ *ᵥ x ∈ Lat V k κ (s none) ⊔ W) ∧
    ∀ x ∈ U, emb (θ *ᵥ x) - φ *ᵥ emb x ∈ Lat V k κ (s none) ⊔ W
end

structure MonomialBoxLevel (b : Base) (V : Type) [Fintype V] where
  s : ℕ → Option V → ℕ
  pos : ∀ j v, 0 < s j v
  small : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), Real.log (card (Box (s j))) ≤ C * b.H₀ j
variable {b : Base} {V : Type} [Fintype V]
abbrev MonomialBoxLevel.ix (a : MonomialBoxLevel b V) : ExponentialSizeIndexSets b := { ι := fun j => Box (a.s j), ne := fun j => ⟨fun v => ⟨0, a.pos j v⟩⟩, small := a.small }
abbrev amb (ι : ExponentialSizeIndexSets b) (a : MonomialBoxLevel b V) : ExponentialSizeIndexSets b := ι.mul a.ix
abbrev one (b : Base) : ExponentialSizeIndexSets b := { ι := fun _ => Unit, small := ⟨0, .of_forall fun _ => by simp⟩ }
def MonomialBoxLevel.n (a : MonomialBoxLevel b V) (j : ℕ) : ℝ := a.s j none
theorem MonomialBoxLevel.small_of (a : MonomialBoxLevel b V) {s : ℕ → Option V → ℕ} (p : ∀ j v, 0 < s j v) (h : ∀ j v, s j v ≤ a.s j v) :
    ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), Real.log (card (Box (s j))) ≤ C * b.H₀ j := let ⟨C, k⟩ := a.small
  ⟨C, k.mono fun j k => (Real.log_le_log (by simp only [card_pi, Fintype.card_fin]; exact_mod_cast Finset.prod_pos fun v _ => p j v)
    (by simp only [card_pi, Fintype.card_fin]; exact_mod_cast Finset.prod_le_prod' fun v _ => h j v)).trans k⟩
def MonomialBoxLevel.div (a' a : MonomialBoxLevel b V) : MonomialBoxLevel b V where
  s j v := max 1 (a'.s j v / a.s j v)
  pos _ _ := lt_max_of_lt_left one_pos
  small := a'.small_of (fun _ _ => lt_max_of_lt_left one_pos) fun j v => max_le (a'.pos j v) (Nat.div_le_self _ _)
def MonomialBoxLevel.only (a : MonomialBoxLevel b V) (E : Option V → Prop) : MonomialBoxLevel b V where
  s j v := if E v then a.s j v else 1
  pos j v := by split_ifs; exacts [a.pos j v, one_pos]
  small := a.small_of (fun j v => by split_ifs; exacts [a.pos j v, one_pos]) fun j v => by split_ifs; exacts [le_rfl, a.pos j v]
def Fit (a a' : MonomialBoxLevel b V) : Prop := ∀ v, Tendsto (fun j => ((a.s j v * (a'.s j v / a.s j v) : ℕ) : ℝ) / a'.s j v) b.U (𝓝 1)
def Times (p : ℕ → ℕ) (a a' : MonomialBoxLevel b V) : Prop := ∀ᶠ j in (b.U : Filter ℕ), ∀ v, a'.s j v = p j * a.s j v

section
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {ι κ μ : ExponentialSizeIndexSets b}
abbrev LaurentMatrixFamily (V : Type) (k : ℕ → Type) [∀ j, Field (k j)] (κ ι : ExponentialSizeIndexSets b) := Mat (fun j => LL V (k j)) κ ι
def Reps (a : MonomialBoxLevel b V) (φ : LaurentMatrixFamily V k κ ι) (θ : Mat k (amb κ a) (amb ι a)) : Prop :=
  IsQuasiIsomorphism₂ θ ∧ ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), Rep ε (a.s j) (φ j) (θ j)
def LaurentMatrixAdmissible (a : MonomialBoxLevel b V) (φ : LaurentMatrixFamily V k κ ι) : Prop := ∃ θ, Reps a φ θ
variable (S : Sys W b k)
def mv (a : MonomialBoxLevel b V) (φ : LaurentMatrixFamily V k κ ι) : S.X (amb ι a) → S.X (amb κ a) := S.op (epsilon (Reps a φ))
def inv (f : S.X ι → S.X κ) : S.X κ → S.X ι := @Function.invFun _ _ ⟨0⟩ f
def gate (a : MonomialBoxLevel b V) (P : LaurentMatrixFamily V k μ κ) (Q : LaurentMatrixFamily V k μ ι) (x : S.X (amb ι a)) : S.X (amb κ a) := inv S (mv S a P) (mv S a Q x)
def cop (ν : ExponentialSizeIndexSets b) (f : ∀ j, ι.ι j × ν.ι j → κ.ι j) (ρ : RenamingFamily ν) (x : S.X ι) : S.X κ := S.op (ι := ι.mul ν) (fun j => mx _ (f j)) (S.cp ρ x)
def lay (a a' : MonomialBoxLevel b V) (f : ℕ → ℕ → ℕ → ℕ → ℕ) (x : S.X (amb ι a)) : S.X (amb ι a') :=
  S.op (ι := (amb ι a).mul (a'.div a).ix) (fun j y x => if y.1 = x.1.1 ∧ ∀ v, (y.2 v : ℕ) = f (a.s j v) ((a'.div a).s j v) (x.1.2 v) (x.2 v) then 1 else 0) (S.cp 1 x)
def up (a a' : MonomialBoxLevel b V) : S.X (amb ι a) → S.X (amb ι a') := lay S a a' fun s _ e q => e + s * q
def levelFrobenius (a a' : MonomialBoxLevel b V) : S.X (amb ι a) → S.X (amb ι a') := lay S a a' fun _ p e q => q + p * e
def wid (a : MonomialBoxLevel b V) (ν : ExponentialSizeIndexSets b) : S.X (amb ι a) → S.X (amb (ι.mul ν) a) := cop S ν (fun _ x => ((x.1.1, x.2), x.1.2)) 1
def tw {ν : ExponentialSizeIndexSets b} (f : ∀ j, ι.ι j → ν.ι j) (ρ : RenamingFamily ν) : S.X ι → S.X ι := S.gr (fun j x => equivFin _ (f j x)) fun j x => ρ j (f j x)
def Fx (a : MonomialBoxLevel b V) (𝒜 : ∀ j, Set (Matrix (ι.ι j) (ι.ι j) (LL V (k j)))) (x : S.X (amb ι a)) : Prop :=
  ∀ (a' : MonomialBoxLevel b V) (ν : ExponentialSizeIndexSets b) (φ : LaurentMatrixFamily V k (ι.mul ν) (ι.mul ν)), Fit a a' → LaurentMatrixAdmissible a' φ →
    (∀ᶠ j in (b.U : Filter ℕ), ∀ q q', (Matrix.of fun i i' => φ j (i, q) (i', q')) ∈ Submodule.span (LL V (k j)) (𝒜 j)) →
    mv S a' φ (wid S a' ν (up S a a' x)) = wid S a' ν (up S a a' x)
def IsModularAtLevel (a : MonomialBoxLevel b V) : S.X (amb ι a) → Prop := Fx S a fun _ => {1}
end

section
variable {X : Type*} [MetricSpace X] [Hadamard X] [HCone X]
def prj (Γ : Set (X → X)) (x : X) : X := @epsilon X ⟨0⟩ fun y => (∀ g ∈ Γ, g y = y) ∧ ∀ y', (∀ g ∈ Γ, g y' = y') → dist x y ≤ dist x y'
end
def Slow {F : PeriodBoundJetGap.Fld} (σ : ∀ j, F.L j →+* ℂ) (n : ℕ → ℝ) (p : Sight b F → Prop) : Prop := ∃ ρ : ℕ → ℝ, Tendsto ρ b.U atTop ∧
  ∀ S : Sight b F, (∀ j x, S.σ j x = σ j) → Tendsto (fun j => n j / S.et j) b.U (𝓝 0) → (∀ᶠ j in (b.U : Filter ℕ), S.r j ≤ ρ j * n j) → p S

end JetModuleSystems.S
