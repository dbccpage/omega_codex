import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Ground
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.Defs

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)

structure Base where
  U : Ultrafilter ℕ
  le : (U : Filter ℕ) ≤ atTop
  H₀ : ℕ → ℝ
  ge : ∀ j, 1 ≤ H₀ j
structure ExponentialSizeIndexSets (b : Base) : Type 1 where
  ι : ℕ → Type
  [fin : ∀ j, Fintype (ι j)]
  [dec : ∀ j, DecidableEq (ι j)]
  [ne : ∀ j, Nonempty (ι j)]
  small : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), Real.log (card (ι j)) ≤ C * b.H₀ j
attribute [instance] ExponentialSizeIndexSets.fin ExponentialSizeIndexSets.dec ExponentialSizeIndexSets.ne
variable {b : Base}
abbrev ExponentialSizeIndexSets.mul (ι ν : ExponentialSizeIndexSets b) : ExponentialSizeIndexSets b where
  ι j := ι.ι j × ν.ι j
  small := let ⟨C, h⟩ := ι.small; let ⟨C', h'⟩ := ν.small
    ⟨C + C', by
      filter_upwards [h, h'] with j h h'
      rw [card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 card_ne_zero) (Nat.cast_ne_zero.2 card_ne_zero), add_mul]
      exact add_le_add h h'⟩
abbrev Mat (k : ℕ → Type) (κ ι : ExponentialSizeIndexSets b) := ∀ j, Matrix (κ.ι j) (ι.ι j) (k j)
abbrev RenamingFamily (ι : ExponentialSizeIndexSets b) := ∀ j, ι.ι j → GG Name
def ExponentialSizeIndexSets.Lil (ι : ExponentialSizeIndexSets b) (f : ℕ → ℝ) : Prop := Tendsto (fun j => f j / card (ι.ι j)) b.U (𝓝 0)
section
variable {k : ℕ → Type} [∀ j, Field (k j)] {ι κ : ExponentialSizeIndexSets b}
def IsQuasiIsomorphism₂ (θ : Mat k κ ι) : Prop := ι.Lil fun j => card (ι.ι j) + card (κ.ι j) - 2 * (θ j).rank
def IsNearMatrix (θ θ' : Mat k κ ι) : Prop := ι.Lil fun j => (θ j - θ' j).rank
def Fib (d : ∀ j, ι.ι j → ℕ) (ρ : RenamingFamily ι) : Prop := ∀ j a a', d j a = d j a' → ρ j a = ρ j a'
end
structure Sho (X : Type) [MetricSpace X] [Hadamard X] [HCone X] where
  Y : Type
  [met : MetricSpace Y]
  [had : Hadamard Y]
  [cone : HCone Y]
  f : X → Y
  lip : LipschitzWith 1 f
  nrm : ∀ x, nrm (f x) = nrm x
  smul : ∀ (c : ℝ≥0) x, f (c • x) = c • f x
attribute [instance] Sho.met Sho.had Sho.cone
structure Chain where
  x : ℕ → LeveledPartitionParty Name
  n : ℕ → ℕ
  plus : ∀ j, (x j).Plus
  pos : ∀ j, 0 < n j

section
variable {F : ℕ → Type} [∀ j, Field (F j)] (W : ∀ j, LeveledPartitionPartyModel (F j))
def Tight {ι : ExponentialSizeIndexSets b} (z : ∀ j, ι.ι j → (W j).M.F) : Prop :=
  ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ j in (b.U : Filter ℕ), ∀ a, dist (z j a) ((z j a).clip c) ≤ ε

structure Sys (b : Base) (k : ℕ → Type) [∀ j, Field (k j)] where
  X : ExponentialSizeIndexSets b → Type
  [met : ∀ ι, MetricSpace (X ι)]
  [had : ∀ ι, Hadamard (X ι)]
  [cone : ∀ ι, HCone (X ι)]
  op : ∀ {ι κ}, Mat k κ ι → X ι → X κ
  op_iso : ∀ {ι κ} (θ : Mat k κ ι), IsQuasiIsomorphism₂ θ → Iso (op θ)
  op_one : ∀ {ι} (x : X ι), op (fun _ => 1) x = x
  op_mul : ∀ {ι κ μ} (θ' : Mat k μ κ) (θ : Mat k κ ι), IsQuasiIsomorphism₂ θ' → IsQuasiIsomorphism₂ θ → ∀ x, op (fun j => θ' j * θ j) x = op θ' (op θ x)
  op_nr : ∀ {ι κ} (θ θ' : Mat k κ ι), IsQuasiIsomorphism₂ θ → IsNearMatrix θ θ' → op θ' = op θ
  op_smul : ∀ {ι κ} (c : ∀ j, k j) (θ : Mat k κ ι), IsQuasiIsomorphism₂ θ → (∀ᶠ j in (b.U : Filter ℕ), c j ≠ 0) → op (fun j => c j • θ j) = op θ
  ren : ∀ {ι}, (ℕ → GG Name) → X ι → X ι
  rename_iso : ∀ {ι} g, Iso (ren (ι := ι) g)
  rename_one₂ : ∀ {ι} g, (∀ᶠ j in (b.U : Filter ℕ), g j = 1) → ∀ x : X ι, ren g x = x
  ren_mul : ∀ {ι} g g' (x : X ι), ren (g * g') x = ren g (ren g' x)
  rename_operator_comm : ∀ {ι κ} g (θ : Mat k κ ι), IsQuasiIsomorphism₂ θ → ∀ x, ren g (op θ x) = op θ (ren g x)
  cp : ∀ {ι ν}, RenamingFamily ν → X ι → X (ι.mul ν)
  cp_iso : ∀ {ι ν} (ρ : RenamingFamily ν), Iso (cp (ι := ι) ρ)
  rename_copies_rename₂ : ∀ {ι ν} (ρ : RenamingFamily ν) g g' (x : X ι), ren g (cp ρ (ren g' x)) = cp (fun j q => g j * ρ j q * g' j) x
  copies_operator_compat : ∀ {ι κ ν ν'} (ρ : RenamingFamily ν) (ρ' : RenamingFamily ν') (θ : Mat k κ ι) (c : Mat k ν' ν), IsQuasiIsomorphism₂ θ → IsQuasiIsomorphism₂ c →
    (∀ᶠ j in (b.U : Filter ℕ), ∀ q' q, c j q' q ≠ 0 → ρ' j q' = ρ j q) →
    ∀ x, op (ι := ι.mul ν) (κ := κ.mul ν') (fun j => θ j ⊗ₖ c j) (cp ρ x) = cp ρ' (op θ x)
  cp_cp : ∀ {ι ν ν'} (ρ : RenamingFamily ν) (ρ' : RenamingFamily ν') (x : X ι),
    op (ι := (ι.mul ν).mul ν') (κ := ι.mul (ν.mul ν')) (fun _ => mx _ fun a => (a.1.1, a.1.2, a.2)) (cp ρ' (cp ρ x)) =
      cp (ν := ν.mul ν') (fun j q => ρ' j q.2 * ρ j q.1) x
  cp_le : ∀ {ι ν} (ρ ρ' : RenamingFamily ν) (x x' : X ι) c,
    (∀ q : ∀ j, ν.ι j, dist (ren (fun j => ρ j (q j)) x) (ren (fun j => ρ' j (q j)) x') ≤ c) → dist (cp ρ x) (cp ρ' x') ≤ c
  par : ∀ {ι}, (∀ j, ι.ι j → (W j).M.F) → X ι
  par_dist : ∀ {ι} z z', Tight W (ι := ι) z → Tight W z' →
    Tendsto (fun j => (∑ a, dist (z j a) (z' j a) ^ 2) / card (ι.ι j)) b.U (𝓝 (dist (par z) (par z') ^ 2))
  par_box : ∀ {ι} z z', Tight W (ι := ι) z → Tight W z' → par (fun j a => z j a ⊞₂ z' j a) = par z ⊞₂ par z'
  par_smul : ∀ {ι} (c : ℝ≥0) z, Tight W (ι := ι) z → par (fun j a => c • z j a) = c • par z
  partition_rename : ∀ {ι} g z, Tight W (ι := ι) z → ren g (par z) = par fun j a => (W j).mv (g j) (z j a)
  partition_copy : ∀ {ι ν} (ρ : RenamingFamily ν) z, Tight W (ι := ι) z → cp ρ (par z) = par (ι := ι.mul ν) fun j a => (W j).mv (ρ j a.2) (z j a.1)
  par_op : ∀ {ι κ} (θ : Mat k κ ι) z z', IsQuasiIsomorphism₂ θ → Tight W z → Tight W z' →
    (∀ᶠ j in (b.U : Filter ℕ), ∀ a' a, θ j a' a ≠ 0 → z' j a' = z j a) → op θ (par z) = par z'
  par_near : ∀ {ι} (t t' : Mat (fun _ => ℤ) ι ι) z z' x, Tight W z → Tight W z' →
    (∀ᶠ j in (b.U : Filter ℕ), IsUnit (intCastMatrix₂ (k j) (t j)) ∧ IsUnit (intCastMatrix₂ (k j) (t' j))) →
    (∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ c : ℝ,
      ValLat.d1 ((HarderNarasimhan.directSumSub fun a => (z j a).step c).comap (intCastMatrix₂ (F j) (t j)) : (W j).M.Sub (ι.ι j))
        ((HarderNarasimhan.directSumSub fun a => (z' j a).step c).comap (intCastMatrix₂ (F j) (t' j))) ≤ ε * card (ι.ι j)) →
    op (fun j => intCastMatrix₂ (k j) (t j)) x = par z → op (fun j => intCastMatrix₂ (k j) (t' j)) x = par z'
  gr : ∀ {ι}, (∀ j, ι.ι j → ℕ) → RenamingFamily ι → X ι → X ι
  gr_lip : ∀ {ι} d (ρ : RenamingFamily ι), Fib d ρ → LipschitzWith 1 (gr d ρ) ∧ ∀ x, nrm (gr d ρ x) = nrm x
  grading_rename_compat : ∀ {ι} d (ρ : RenamingFamily ι) g g' x, Fib d ρ → ren g (gr d ρ (ren g' x)) = gr d (fun j a => g j * ρ j a * g' j) x
  gr_congr : ∀ {ι} d d' (ρ ρ' : RenamingFamily ι), (∀ᶠ j in (b.U : Filter ℕ), d j = d' j ∧ ρ j = ρ' j) → Fib d ρ → Fib d' ρ' → gr d ρ = gr d' ρ'
  gr_op : ∀ {ι κ} d d' (ρ : RenamingFamily ι) (ρ' : RenamingFamily κ) (θ θ₀ : Mat k κ ι), Fib d ρ → Fib d' ρ' → IsQuasiIsomorphism₂ θ → IsQuasiIsomorphism₂ θ₀ →
    (∀ᶠ j in (b.U : Filter ℕ), Tri (d' j) (d j) (θ j) (θ₀ j) ∧ ∀ a' a, θ₀ j a' a ≠ 0 → ρ' j a' = ρ j a) →
    ∀ x, gr d' ρ' (op θ x) = op θ₀ (gr d ρ x)
  gr_gr : ∀ {ι} d d' (ρ ρ' : RenamingFamily ι), Fib d ρ → Fib d' ρ' → (∀ j a a', d j a = d j a' → d' j a = d' j a') →
    ∀ x, gr d' ρ' (gr d ρ x) = gr d (ρ' * ρ) x
  grading_copies_compat : ∀ {ι ν} d (d' : ∀ j, (ι.mul ν).ι j → ℕ) (ρ : RenamingFamily ι) (ρ' : RenamingFamily (ι.mul ν)) (s s' : RenamingFamily ν), Fib d ρ → Fib d' ρ' →
    (∀ j q a a', d' j (a, q) ≤ d' j (a', q) ↔ d j a ≤ d j a') → (∀ j a q, ρ' j (a, q) * s j q = s' j q * ρ j a) →
    ∀ x, gr d' ρ' (cp s x) = cp s' (gr d ρ x)
  gr_zero : ∀ {ι} (x : X ι), gr 0 1 x = x
  gr_par : ∀ {ι} d (ρ : RenamingFamily ι) z, Fib d ρ → Tight W z → gr d ρ (par z) = par fun j a => (W j).mv (ρ j a) (z j a)
  Gr : Chain → ∀ ι, Sho (X ι)
  Graded_rename₃ : ∀ c ι g, (∀ᶠ j in (b.U : Filter ℕ), (W j).mv (g j) ((W j).F (c.x j)) = (W j).F (c.x j)) →
    ∀ x y, dist ((Gr c ι).f (ren g x)) ((Gr c ι).f (ren g y)) = dist ((Gr c ι).f x) ((Gr c ι).f y)
  Gr_par : ∀ c ι (z z' : ∀ j, (W j).M.F), Tight W (ι := ι) (fun j _ => z j) → Tight W (ι := ι) (fun j _ => z' j) →
    Tendsto (fun j => PeriodBoundGradedLattices.dG (PeriodBoundGradedLattices.chn ((W j).F (c.x j)) (c.n j)) (2 * c.n j) (z j) (z' j)) b.U
      (𝓝 (dist ((Gr c ι).f (par fun j _ => z j)) ((Gr c ι).f (par fun j _ => z' j))))
attribute [instance] Sys.met Sys.had Sys.cone
end

structure Plc (L : Type) [Field L] where
  p : Nat.Primes
  I : Ideal (𝓞 L)
  max : I.IsMaximal
  mem : (p.1 : 𝓞 L) ∈ I
  unr : (p.1 : 𝓞 L) ∉ I ^ 2
namespace Plc
variable {L : Type} [Field L] (v : Plc L)
def k : Type := 𝓞 L ⧸ v.I
instance : Field v.k := haveI := v.max; Ideal.Quotient.field v.I
def ρ : 𝓞 L →+* v.k := Ideal.Quotient.mk v.I
def wt [NumberField L] : ℝ := Real.log (Nat.card v.k) / Module.finrank ℚ L
end Plc
abbrev Win (F : Fld) := ∀ j, Plc (F.L j)
def Light (b : Base) {F : Fld} (H : ℕ → ℝ) (f : ∀ j, Plc (F.L j) → ℝ) : Prop := (∀ j v, 0 ≤ f j v) ∧
  ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), ∀ Q : Finset (Plc (F.L j)), ∑ v ∈ Q, v.wt * f j v ≤ C * H j
def Most (b : Base) (F : Fld) (H : ℕ → ℝ) : Filter (Win F) :=
  .countableGenerate {s | ∃ f, Light b H f ∧ s = {v | Tendsto (fun j => f j (v j)) b.U (𝓝 0)}}
def IsHeavyPlaceFamily (b : Base) {F : Fld} (H : ℕ → ℝ) (Q : ∀ j, Set (Plc (F.L j))) : Prop := ∀ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ),
  ∃ Q' : Finset (Plc (F.L j)), ↑Q' ⊆ Q j ∧ C * H j ≤ ∑ v ∈ Q', v.wt
def ConeSelectionStatement : Prop := ∀ (b : Base) (F : Fld) (H : ℕ → ℝ) (Q : ∀ j, Set (Plc (F.L j))), (∀ j, 1 ≤ H j) → IsHeavyPlaceFamily b H Q →
  ∃ᶠ v in Most b F H, ∀ᶠ j in (b.U : Filter ℕ), v j ∈ Q j

variable {A : Arith} {F : Fld}
def HasEntriesOfHouseLe {L ι κ : Type} [Field L] (h : ℝ) (θ : Matrix κ ι (𝓞 L)) : Prop := ∀ a' a (σ : L →+* ℂ), ‖σ (θ a' a)‖ ≤ Real.exp h
abbrev up {L ι κ : Type} [Field L] (θ : Matrix κ ι (𝓞 L)) : Matrix κ ι L := θ.map (algebraMap _ _)
structure IntegralTripleSystem (F : Fld) (κ ι : ExponentialSizeIndexSets b) where
  β : ExponentialSizeIndexSets b
  P : Mat (fun j => 𝓞 (F.L j)) κ β
  T : Mat (fun j => 𝓞 (F.L j)) β β
  Q : Mat (fun j => 𝓞 (F.L j)) β ι
namespace IntegralTripleSystem
variable {κ ι : ExponentialSizeIndexSets b} (c : IntegralTripleSystem F κ ι)
def Sol {k : ℕ → Type} [∀ j, Field (k j)] (f : ∀ j, 𝓞 (F.L j) →+* k j) (θ : Mat k κ ι) : Prop := ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ),
  MumfordTateTateForms.N.Sol (ε * card (ι.ι j)) ((c.P j).map (f j)) ((c.T j).map (f j)) ((c.Q j).map (f j)) (θ j)
def HasBoundedTripleSizeCost (H : ℕ → ℝ) : Prop := ∃ (C : ℝ) (h : ℕ → ℝ), ∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C * H j) (c.P j) ∧ HasEntriesOfHouseLe (C * H j) (c.Q j) ∧
  HasEntriesOfHouseLe (h j) (c.T j) ∧ b.H₀ j ≤ h j ∧ h j * card (c.β.ι j) ≤ C * H j * card (ι.ι j)
end IntegralTripleSystem
def Par (b : Base) {P : ℕ → Type} (z : ∀ j, P j → A.M.F) : Prop :=
  ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), ∀ a, IsPar A (z j a) ∧ nrm (z j a) ≤ C
def Bud (b : Base) (H : ℕ → ℝ) : Prop := ∀ j, b.H₀ j ^ 2 ≤ H j

structure GlobalLocalConeSystem (A : Arith) (b : Base) (F : Fld) where
  S : Sys (fun _ => A.toLeveledPartitionPartyModel) b F.L
  K : (ℕ → ℝ) → ∀ ι, Set (S.X ι)
  closed : ∀ H ι, IsClosed (K H ι)
  cn : ∀ H ι, Bud b H → IsClosedUnderAddSmul (K H ι)
  mono : ∀ H H' ι (C : ℝ), Bud b H → Bud b H' → (∀ᶠ j in (b.U : Filter ℕ), H j ≤ C * H' j) → K H ι ⊆ K H' ι
  par_mem : ∀ H ι z, Bud b H → Par b z → S.par z ∈ K H ι
  rename_mem₂ : ∀ H ι g, ∀ x ∈ K H ι, S.ren g x ∈ K H ι
  cp_mem : ∀ H ι ν (ρ : RenamingFamily ν), Bud b H → ∀ x ∈ K H ι, S.cp ρ x ∈ K H (ι.mul ν)
  gr_mem : ∀ H ι d (ρ : RenamingFamily ι), Bud b H → Fib d ρ → ∀ x ∈ K H ι, S.gr d ρ x ∈ K H ι
  int_mem : ∀ H ι κ (θ : Mat (fun j => 𝓞 (F.L j)) κ ι) (C : ℝ), Bud b H → IsQuasiIsomorphism₂ (k := F.L) (fun j => up (θ j)) →
    (∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C * H j) (θ j)) → ∀ x, S.op (fun j => up (θ j)) x ∈ K H κ ↔ x ∈ K H ι
  op_mem : ∀ H ι κ (c : IntegralTripleSystem F κ ι) θ, Bud b H → c.HasBoundedTripleSizeCost H → c.Sol (fun _ => algebraMap _ _) θ → IsQuasiIsomorphism₂ θ → ∀ x ∈ K H ι, S.op θ x ∈ K H κ
  Z : ∀ v : Win F, Sys (fun j => A.res (v j).p) b fun j => (v j).k
  red : ∀ v {ι}, S.X ι → (Z v).X ι
  red_lip : ∀ v ι, LipschitzWith 1 (red v (ι := ι)) ∧ (∀ x : S.X ι, nrm (red v x) = nrm x) ∧
    ∀ (c : ℝ≥0) (x : S.X ι), red v (c • x) = c • red v x
  reduce_rename₂ : ∀ v ι g (x : S.X ι), red v (S.ren g x) = (Z v).ren g (red v x)
  red_cp : ∀ v ι ν (ρ : RenamingFamily ν) (x : S.X ι), red v (S.cp ρ x) = (Z v).cp ρ (red v x)
  red_par : ∀ v ι z, Tight (fun _ => A.toLeveledPartitionPartyModel) (ι := ι) z → red v (S.par z) = (Z v).par fun j a => A.reduceFiltration (v j).p (z j a)
  red_int : ∀ v ι κ (θ : Mat (fun j => 𝓞 (F.L j)) κ ι), IsQuasiIsomorphism₂ (k := fun j => (v j).k) (fun j => (θ j).map (v j).ρ) →
    ∀ x, red v (S.op (fun j => up (θ j)) x) = (Z v).op (fun j => (θ j).map (v j).ρ) (red v x)
  red_iso : ∀ H ι, Bud b H → ∀ x ∈ K H ι, ∀ y ∈ K H ι, ∀ᶠ v in Most b F H, dist (red v x) (red v y) = dist x y
  red_gr : ∀ H ι d (ρ : RenamingFamily ι), Bud b H → Fib d ρ → ∀ x ∈ K H ι, ∀ᶠ v in Most b F H, red v (S.gr d ρ x) = (Z v).gr d ρ (red v x)
  red_Gr : ∀ H ι (c : Chain), Bud b H → (∀ j, c.n j * b.H₀ j ≤ H j) → ∀ x ∈ K H ι, ∀ y ∈ K H ι, ∀ᶠ v in Most b F H,
    dist (((Z v).Gr c ι).f (red v x)) (((Z v).Gr c ι).f (red v y)) = dist ((S.Gr c ι).f x) ((S.Gr c ι).f y)

structure Sight (b : Base) (F : Fld) : Type 1 where
  r : ℕ → ℝ
  et : ℕ → ℝ
  bud : Bud b et
  le : ∀ j, et j ≤ r j
  small : Tendsto (fun j => et j / r j) b.U (𝓝 0)
  P : ℕ → Type
  [fin : ∀ j, Fintype (P j)]
  σ : ∀ j, P j → F.L j →+* ℂ
  places : ∀ j, Places (σ j)
  all : ∀ j, 2 * card (P j) = Module.finrank ℚ (F.L j)
attribute [instance] Sight.fin
namespace Sight
variable (S : Sight b F)
abbrev Mat (κ ι : ExponentialSizeIndexSets b) := ∀ j, S.P j → Matrix (κ.ι j) (ι.ι j) ℂ
variable {S} {ι κ : ExponentialSizeIndexSets b}
def Tame (t : S.Mat κ ι) : Prop := ι.Lil (fun j => card (ι.ι j) - card (κ.ι j)) ∧ ∃ C : ℝ, ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ p,
  Up (ε * card (ι.ι j)) (C * S.et j) (t j p) ∧ Lo (ε * card (ι.ι j)) (C * S.et j) (t j p)
def Off (t t' : S.Mat κ ι) : Prop := ∃ C : ℝ, ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ p,
  Up (ε * card (ι.ι j)) (C * S.et j - S.r j) (t j p - t' j p)
def Bd (t : S.Mat κ ι) : Prop := ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), ∀ p, Up 0 (C * S.et j) (t j p)
end Sight
abbrev Rat : Fld := { L := fun _ => ℚ }
def WordsMoveStepsByLittleO (b : Base) (z : ℕ → A.M.F) (Wd : ℕ → Set (GG Name)) : Prop := ∀ (c ε : ℝ), 0 < ε → ∀ᶠ j in (b.U : Filter ℕ),
  ValLat.rel (⨆ w ∈ Wd j, mvS w ((z j).step c)) ((z j).step (c - ε)) ≤ ε

open Sight in
structure Look (W : GlobalLocalConeSystem A b F) (W₀ : GlobalLocalConeSystem A b Rat) (S : Sight b F) where
  Y : ExponentialSizeIndexSets b → Type 1
  [met : ∀ ι, MetricSpace (Y ι)]
  [had : ∀ ι, Hadamard (Y ι)]
  [cone : ∀ ι, HCone (Y ι)]
  red : ∀ {ι}, W.S.X ι → Y ι
  red_lip : ∀ ι, LipschitzWith 1 (red (ι := ι)) ∧ ∀ x : W.S.X ι, nrm (red x) = nrm x
  red_iso : ∀ ι, IsoOn (W.K S.et ι) red
  act : ∀ {ι κ}, S.Mat κ ι → Y ι → Y κ
  act_iso : ∀ {ι κ} (t : S.Mat κ ι), Tame t → Iso (act t)
  act_mul : ∀ {ι κ μ} (t' : S.Mat μ κ) (t : S.Mat κ ι), Tame t' → Tame t → ∀ y, act (fun j p => t' j p * t j p) y = act t' (act t y)
  act_off : ∀ {ι κ} (t t' : S.Mat κ ι), Tame t → Off t t' → act t' = act t
  act_red : ∀ {ι κ} (θ : PeriodBoundConeSystems.Mat F.L κ ι), Tame (S := S) (fun j p => (θ j).map (S.σ j p)) →
    ∀ x, act (fun j p => (θ j).map (S.σ j p)) (red x) = red (W.S.op θ x)
  φ : ∀ ι, FamSys (∀ j, S.P j) (W₀.K S.et ι) (Y ι)
  red_par : ∀ ι z, Par b z → red (W.S.par (ι := ι) z) = (φ ι).fam fun _ => W₀.S.par z
  in_par : ∀ ι (z : ∀ j, S.P j × ι.ι j → A.M.F), Par b z → (φ ι).In fun p => W₀.S.par fun j a => z j (p j, a)
  mem_rename₃ : ∀ ι (g : ∀ j, S.P j → GG Name) y, (φ ι).In y → (φ ι).In fun p => W₀.S.ren (fun j => g j (p j)) (y p)
  ren : ∀ {ι}, (ℕ → GG Name) → Y ι → Y ι
  rename_iso : ∀ ι g, Iso (ren (ι := ι) g)
  rename_reduction_comm : ∀ ι g (x : W.S.X ι), ren g (red x) = red (W.S.ren g x)
  rename_family : ∀ ι g y, (φ ι).In y → ren g ((φ ι).fam y) = (φ ι).fam fun p => W₀.S.ren g (y p)
  act_fam : ∀ ι κ (t : PeriodBoundConeSystems.Mat (fun _ => ℤ) κ ι) y, Tame (S := S) (fun j _ => intCastMatrix₂ ℂ (t j)) → Bd (S := S) (fun j _ => intCastMatrix₂ ℂ (t j)) →
    (φ ι).In y → (φ κ).In (fun p => W₀.S.op (fun j => intCastMatrix₂ ℚ (t j)) (y p)) ∧
      act (fun j _ => intCastMatrix₂ ℂ (t j)) ((φ ι).fam y) = (φ κ).fam fun p => W₀.S.op (fun j => intCastMatrix₂ ℚ (t j)) (y p)
  band : ∀ ι κ (t : S.Mat κ ι) (z : ℕ → A.M.F) Wd (ρ : ∀ j, S.P j → ι.ι j → GG Name) (ρ' : ∀ j, S.P j → κ.ι j → GG Name),
    Tame t → Par b (P := fun _ => Unit) (fun j _ => z j) → WordsMoveStepsByLittleO b z Wd →
    (∀ᶠ j in (b.U : Filter ℕ), ∀ p a' a, t j p a' a ≠ 0 → (ρ' j p a')⁻¹ * ρ j p a ∈ Wd j) →
    act t ((φ ι).fam fun p => W₀.S.par fun j a => A.mv (ρ j (p j) a) (z j)) =
      (φ κ).fam fun p => W₀.S.par fun j a => A.mv (ρ' j (p j) a) (z j)
  cp : ∀ {ι ν}, RenamingFamily ν → Y ι → Y (ι.mul ν)
  copy_lipschitz : ∀ ι ν (ρ : RenamingFamily ν), LipschitzWith 1 (cp (ι := ι) ρ)
  cp_red : ∀ ι ν (ρ : RenamingFamily ν) (x : W.S.X ι), cp ρ (red x) = red (W.S.cp ρ x)
  copy_family : ∀ ι ν (ρ : RenamingFamily ν) y, (φ ι).In y → (φ _).In (fun p => W₀.S.cp ρ (y p)) ∧ cp ρ ((φ ι).fam y) = (φ _).fam fun p => W₀.S.cp ρ (y p)
  cp_act : ∀ ι κ ν (ρ : RenamingFamily ν) (t : S.Mat κ ι), Tame t → ∀ y, cp ρ (act t y) =
    act (ι := ι.mul ν) (κ := κ.mul ν) (fun j p => t j p ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) ℂ)) (cp ρ y)
  grade : ∀ ι d (t t₀ : S.Mat ι ι) y, Tame t → Tame t₀ → Bd t → (∀ᶠ j in (b.U : Filter ℕ), ∀ p, Tri (d j) (d j) (t j p) (t₀ j p)) →
    (φ ι).In y → (∀ p, W₀.S.gr d 1 (y p) = y p) → ∀ x ∈ W.K S.et ι,
    dist (act t₀ (red (W.S.gr d 1 x))) ((φ ι).fam y) ≤ dist (act t (red x)) ((φ ι).fam y)
  twist : ∀ ι d (ρ : RenamingFamily ι) y, Fib d ρ → (φ ι).In y → (φ ι).In (fun p => W₀.S.gr d ρ (y p)) ∧ ∀ x,
    dist (red (W.S.gr d ρ x)) ((φ ι).fam fun p => W₀.S.gr d ρ (y p)) =
      dist (red (W.S.gr d 1 x)) ((φ ι).fam fun p => W₀.S.gr d 1 (y p))
  Gr_eq : ∀ ι (c : Chain) (z : ∀ j, S.P j → A.M.F) (z' : ℕ → A.M.F), Par b z → Par b (P := fun _ => Unit) (fun j _ => z' j) →
    (∀ j, (c.n j + b.H₀ j) * (b.H₀ j + Real.log (S.r j)) ≤ S.et j) → ∀ x ∈ W.K S.et ι,
    red x = (φ ι).fam (fun p => W₀.S.par fun j _ => z j (p j)) →
    (∀ p : ∀ j, S.P j, (W₀.S.Gr c ι).f (W₀.S.par fun j _ => z j (p j)) = (W₀.S.Gr c ι).f (W₀.S.par fun j _ => z' j)) →
    (W.S.Gr c ι).f x = (W.S.Gr c ι).f (W.S.par fun j _ => z' j)
attribute [instance] Look.met Look.had Look.cone

def SmallF (b : Base) (F : Fld) : Prop := ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ),
  Small (F.L j) (C * b.H₀ j) ∧ Real.log (Module.finrank ℚ (F.L j)) ≤ C * b.H₀ j
def GroundStatement : Prop := ∀ A : Arith, Degree A → ∀ (b : Base) (F : Fld), SmallF b F →
  ∃ (W : GlobalLocalConeSystem A b F) (W₀ : GlobalLocalConeSystem A b Rat), ∀ S : Sight b F, Nonempty (Look W W₀ S)
def SolutionsGlobalAndModPrime : Prop := ∀ (A : Arith) (b : Base) (F : Fld) (W : GlobalLocalConeSystem A b F) (ι κ : ExponentialSizeIndexSets b) (c : IntegralTripleSystem F κ ι) (θ : Mat F.L κ ι),
  c.Sol (fun _ => algebraMap _ _) θ → IsQuasiIsomorphism₂ θ →
  (∀ (v : Win F) θ', c.Sol (fun j => (v j).ρ) θ' → IsQuasiIsomorphism₂ θ' → ∀ x, W.red v (W.S.op θ x) = (W.Z v).op θ' (W.red v x)) ∧
  ∀ H, Bud b H → c.HasBoundedTripleSizeCost H → ∀ᶠ v in Most b F H, (∃ θ', c.Sol (fun j => (v j).ρ) θ') ∧ ∀ θ', c.Sol (fun j => (v j).ρ) θ' → IsQuasiIsomorphism₂ θ'

end PeriodBoundConeSystems
