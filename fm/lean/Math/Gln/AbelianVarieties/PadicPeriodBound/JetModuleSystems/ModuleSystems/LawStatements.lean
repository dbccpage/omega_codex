import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Defs

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)

variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)]
abbrev blockDiagonalFamily {ι κ ν : ExponentialSizeIndexSets b} (θ : ∀ j, ν.ι j → Matrix (κ.ι j) (ι.ι j) (R j)) : Mat R (κ.mul ν) (ι.mul ν) := fun j => blockDiagonal (θ j)
def Slow (b : Base) : Filter (ℕ → ℕ) := ⨅ ρ₀ ∈ {ρ : ℕ → ℕ | Tendsto ρ b.U atTop}, 𝓟 {ρ | Tendsto ρ b.U atTop ∧ ∀ᶠ j in (b.U : Filter ℕ), ρ j ≤ ρ₀ j}
namespace UltrafilterModuleSystem
variable (S : UltrafilterModuleSystem b R G)
structure Laws : Prop where
  quasiIso_of_unit : ∀ {ι κ} (θ : Mat R κ ι) (θ' : Mat R ι κ), (∀ᶠ j in (b.U : Filter ℕ), θ j * θ' j = 1 ∧ θ' j * θ j = 1) → S.AsymptoticMatrixCondition θ
  qi_mul : ∀ {ι κ μ} (θ' : Mat R μ κ) (θ : Mat R κ ι), S.AsymptoticMatrixCondition θ' → S.AsymptoticMatrixCondition θ → S.AsymptoticMatrixCondition fun j => θ' j * θ j
  quasiIso_of_mul : ∀ {ι κ μ} (θ' : Mat R μ κ) (θ : Mat R κ ι), ι.Lil (fun j => card (ι.ι j) - card (κ.ι j)) → S.AsymptoticMatrixCondition (fun j => θ' j * θ j) →
    S.AsymptoticMatrixCondition θ' ∧ S.AsymptoticMatrixCondition θ
  quasiIso_of_near : ∀ {ι κ} (θ θ' : Mat R κ ι), S.AsymptoticMatrixCondition θ → S.AreNearMatrices θ θ' → S.AsymptoticMatrixCondition θ'
  quasiIso_kronecker : ∀ {ι κ ν ν'} (θ : Mat R κ ι) (c : Mat R ν' ν), S.AsymptoticMatrixCondition θ → S.AsymptoticMatrixCondition c → S.AsymptoticMatrixCondition (ι := ι.mul ν) (κ := κ.mul ν') fun j => θ j ⊗ₖ c j
  quasiIso_triangular : ∀ {ι κ : ExponentialSizeIndexSets b} (d : ∀ j, ι.ι j → ℕ) (d' : ∀ j, κ.ι j → ℕ) (θ θ₀ : Mat R κ ι), S.AsymptoticMatrixCondition θ₀ → (∀ᶠ j in (b.U : Filter ℕ), Tri (d' j) (d j) (θ j) (θ₀ j)) → S.AsymptoticMatrixCondition θ
  qi_bd : ∀ {ι κ ν : ExponentialSizeIndexSets b} (θ : ∀ j, ν.ι j → Matrix (κ.ι j) (ι.ι j) (R j)), S.AsymptoticMatrixCondition (blockDiagonalFamily θ) ↔ ∀ᶠ q in most ν, S.AsymptoticMatrixCondition fun j => θ j (q j)
  op_iso : ∀ {ι κ} (θ : Mat R κ ι), S.AsymptoticMatrixCondition θ → Iso (S.op θ) ∧ Function.Surjective (S.op θ)
  op_one : ∀ {ι} (x : S.X ι), S.op (fun _ => 1) x = x
  op_mul : ∀ {ι κ μ} (θ' : Mat R μ κ) (θ : Mat R κ ι), S.AsymptoticMatrixCondition θ' → S.AsymptoticMatrixCondition θ → ∀ x, S.op (fun j => θ' j * θ j) x = S.op θ' (S.op θ x)
  op_nr : ∀ {ι κ} (θ θ' : Mat R κ ι), S.AsymptoticMatrixCondition θ → S.AreNearMatrices θ θ' → S.op θ' = S.op θ
  op_smul : ∀ {ι κ} (c : ∀ j, R j) (θ : Mat R κ ι), S.AsymptoticMatrixCondition (fun j => c j • θ j) → S.AsymptoticMatrixCondition θ ∧ S.op (fun j => c j • θ j) = S.op θ
  law : ∀ {ι κ ν} (θ : Mat R κ ι) g (ρ : Rg G ν) d (ρ' : Rg G ι) (x : S.X ι), (S.AsymptoticMatrixCondition θ → (S.op θ x).law = x.law) ∧ (S.ren g x).law = x.law ∧
    (S.cp ρ x).law = x.law ∧ (S.gr d ρ' x).law = x.law
  rename_iso : ∀ {ι} g, Iso (S.ren (ι := ι) g)
  rename_one₂ : ∀ {ι} (g : ∀ j, G j), (∀ᶠ j in (b.U : Filter ℕ), g j = 1) → ∀ x : S.X ι, S.ren g x = x
  ren_mul : ∀ {ι} g g' (x : S.X ι), S.ren (g * g') x = S.ren g (S.ren g' x)
  rename_operator_comm : ∀ {ι κ} g (θ : Mat R κ ι), S.AsymptoticMatrixCondition θ → ∀ x, S.ren g (S.op θ x) = S.op θ (S.ren g x)
  cp_iso : ∀ {ι ν} (ρ : Rg G ν), Iso (S.cp (ι := ι) ρ)
  rename_copies_rename₂ : ∀ {ι ν} (ρ : Rg G ν) g g' (x : S.X ι), S.ren g (S.cp ρ (S.ren g' x)) = S.cp (fun j q => g j * ρ j q * g' j) x
  copies_operator_compat : ∀ {ι κ ν ν'} (ρ : Rg G ν) (ρ' : Rg G ν') (θ : Mat R κ ι) (c : Mat R ν' ν), S.AsymptoticMatrixCondition θ → S.AsymptoticMatrixCondition c →
    (∀ᶠ j in (b.U : Filter ℕ), ∀ q' q, c j q' q ≠ 0 → ρ' j q' = ρ j q) →
    ∀ x, S.op (ι := ι.mul ν) (κ := κ.mul ν') (fun j => θ j ⊗ₖ c j) (S.cp ρ x) = S.cp ρ' (S.op θ x)
  cp_cp : ∀ {ι ν ν'} (ρ : Rg G ν) (ρ' : Rg G ν') (x : S.X ι),
    S.op (ι := (ι.mul ν).mul ν') (κ := ι.mul (ν.mul ν')) (fun _ => mx _ fun a => (a.1.1, a.1.2, a.2)) (S.cp ρ' (S.cp ρ x)) =
      S.cp (ν := ν.mul ν') (fun j q => ρ' j q.2 * ρ j q.1) x
  cp_one : ∀ {ι ν : ExponentialSizeIndexSets b} (ρ : Rg G ν) (q : ∀ j, ν.ι j) (x : S.X ι), (∀ᶠ j in (b.U : Filter ℕ), card (ν.ι j) = 1) →
    S.cp ρ x = S.op (fun j => mx _ fun a => (a, q j)) (S.ren (fun j => ρ j (q j)) x)
  gr_lip : ∀ {ι} d (ρ : Rg G ι), LipschitzWith 1 (S.gr d ρ) ∧ (∀ x, nrm (S.gr d ρ x) = nrm x) ∧ ∀ (c : ℝ≥0) x, S.gr d ρ (c • x) = c • S.gr d ρ x
  gr_tw : ∀ {ι} d (ρ : Rg G ι), IsConstantOnFibres d ρ → IsClosedUnderAddSmul {x : S.X ι | S.gr d 1 x = x} ∧ IsoOn {x | S.gr d 1 x = x} (S.gr d ρ)
  grading_rename_compat : ∀ {ι} d (ρ : Rg G ι) g g' x, IsConstantOnFibres d ρ → S.ren g (S.gr d ρ (S.ren g' x)) = S.gr d (fun j a => g j * ρ j a * g' j) x
  gr_congr : ∀ {ι : ExponentialSizeIndexSets b} (d d' : ∀ j, ι.ι j → ℕ) (ρ ρ' : Rg G ι), (∀ᶠ j in (b.U : Filter ℕ), (∀ a a', d j a ≤ d j a' ↔ d' j a ≤ d' j a') ∧ ρ j = ρ' j) →
    IsConstantOnFibres d ρ → IsConstantOnFibres d' ρ' → S.gr d ρ = S.gr d' ρ'
  gr_op : ∀ {ι κ} d d' (ρ : Rg G ι) (ρ' : Rg G κ) (θ θ₀ : Mat R κ ι), IsConstantOnFibres d ρ → IsConstantOnFibres d' ρ' → S.AsymptoticMatrixCondition θ₀ →
    (∀ᶠ j in (b.U : Filter ℕ), Tri (d' j) (d j) (θ j) (θ₀ j) ∧ ∀ a' a, θ₀ j a' a ≠ 0 → ρ' j a' = ρ j a) →
    ∀ x, S.gr d' ρ' (S.op θ x) = S.op θ₀ (S.gr d ρ x)
  gr_gr : ∀ {ι} d d' (ρ ρ' : Rg G ι), IsConstantOnFibres d ρ → IsConstantOnFibres d' ρ' → (∀ j a a', d j a = d j a' → d' j a = d' j a') →
    ∀ x, S.gr d' ρ' (S.gr d ρ x) = S.gr d (ρ' * ρ) x
  gr_fine : ∀ {ι : ExponentialSizeIndexSets b} (d d' : ∀ j, ι.ι j → ℕ), (∀ j a a', d j a < d j a' → d' j a < d' j a') → ∀ x, S.gr d' 1 (S.gr d 1 x) = S.gr d' 1 x
  grading_copies_compat : ∀ {ι ν} d (d' : ∀ j, (ι.mul ν).ι j → ℕ) (ρ : Rg G ι) (ρ' : Rg G (ι.mul ν)) (s s' : Rg G ν), IsConstantOnFibres d ρ → IsConstantOnFibres d' ρ' →
    (∀ j q a a', d' j (a, q) ≤ d' j (a', q) ↔ d j a ≤ d j a') → (∀ j a q, ρ' j (a, q) * s j q = s' j q * ρ j a) →
    ∀ x, S.gr d' ρ' (S.cp s x) = S.cp s' (S.gr d ρ x)
  gr_zero : ∀ {ι} (x : S.X ι), S.gr 0 1 x = x
structure IntoLaws : Prop where
  mono : ∀ {ι κ} (𝒱 𝒱' : RenamingMatrixPairSets R G κ ι) x y, S.Into 𝒱 x y → (∀ᶠ j in (b.U : Filter ℕ), 𝒱' j ⊆ 𝒱.sp j) → S.Into 𝒱' x y
  one : ∀ {ι κ} (g : ∀ j, G j) (θ : Mat R κ ι) x, S.AsymptoticMatrixCondition θ → S.Into (fun j => {(g j, θ j)}) x (S.op θ (S.ren g x))
  eq : ∀ {ι κ} (𝒱 : RenamingMatrixPairSets R G κ ι) x y (g : ∀ j, G j) (θ : Mat R κ ι), S.Into 𝒱 x y → (∀ᶠ j in (b.U : Filter ℕ), (g j, θ j) ∈ 𝒱 j) → S.AsymptoticMatrixCondition θ → y.mean ≤ x.mean →
    S.op θ (S.ren g x) = y
  tn : ∀ {ι κ ν ν'} (𝒱 : RenamingMatrixPairSets R G κ ι) x y (ρ : Rg G ν) (ρ' : Rg G ν'), S.Into 𝒱 x y → S.Into (𝒱.tn ρ ρ') (S.cp ρ x) (S.cp ρ' y)
  into_of_tensor : ∀ {ι κ ν ν' : ExponentialSizeIndexSets b} (𝒜 : ∀ j, Set (Matrix (κ.ι j) (ι.ι j) (R j))) x y,
    S.Into ((RenamingMatrixPairSets.of 𝒜).tn (ν := ν) (ν' := ν') 1 1) (S.cp 1 x) (S.cp 1 y) → S.Into (RenamingMatrixPairSets.of 𝒜) x y
  box : ∀ {ι κ} (𝒱 : RenamingMatrixPairSets R G κ ι) x y x' y' (c : ℝ≥0), S.Into 𝒱 x y → S.Into 𝒱 x' y' → S.Into 𝒱 (x ⊞₂ x') (y ⊞₂ y') ∧ S.Into 𝒱 (c • x) (c • y)
  closed : ∀ {ι κ} (𝒱 : RenamingMatrixPairSets R G κ ι), IsClosed {p : S.X ι × S.X κ | S.Into 𝒱 p.1 p.2}
  slow : ∀ {ι κ} (𝒱 : ℕ → RenamingMatrixPairSets R G κ ι) x y, (∀ i, S.Into (𝒱 i) x y) → ∀ᶠ n in Slow b, S.Into (fun j => ⋃ i ≤ n j, 𝒱 i j) x y
  sup : ∀ {ι κ} (𝒱 𝒱' : RenamingMatrixPairSets R G κ ι) x y, S.Into 𝒱 x y → S.Into 𝒱' x y → S.Into (fun j => 𝒱 j ∪ 𝒱' j) x y
  conj : ∀ {ι κ ι' κ'} (𝒱 : RenamingMatrixPairSets R G κ ι) (g g' : ∀ j, G j) (θ : Mat R ι ι') (θ' : Mat R κ' κ) x y, S.AsymptoticMatrixCondition θ → S.AsymptoticMatrixCondition θ' → S.Into 𝒱 (S.op θ (S.ren g x)) y →
    S.Into (fun j => (fun p => (g' j * p.1 * g j, θ' j * p.2 * θ j)) '' 𝒱 j) x (S.op θ' (S.ren g' y))
  gr : ∀ {ι κ : ExponentialSizeIndexSets b} (𝒱 : RenamingMatrixPairSets R G κ ι) (d : ∀ j, ι.ι j → ℕ) (d' : ∀ j, κ.ι j → ℕ) x y, S.Into 𝒱 x y →
    S.Into (fun j => {p | ∃ θ, (p.1, θ) ∈ 𝒱 j ∧ Tri (d' j) (d j) θ p.2}) (S.gr d 1 x) (S.gr d' 1 y)
  stab : ∀ {ι : ExponentialSizeIndexSets b} (Γ : ∀ j, Subgroup (G j × (Matrix (ι.ι j) (ι.ι j) (R j))ˣ)) x,
    (∀ γ : ∀ j, Γ j, S.op (fun j => (γ j).1.2.1) (S.ren (fun j => (γ j).1.1) x) = x) → S.Into (fun j => {p | ∃ γ ∈ Γ j, p = (γ.1, γ.2.1)}) x x
  alg : ∀ {ι ν : ExponentialSizeIndexSets b} (𝒜 : ∀ j, Subalgebra (R j) (Matrix (ι.ι j) (ι.ι j) (R j))) x, (∀ᶠ j in (b.U : Filter ℕ), 2 ≤ card (ν.ι j)) →
    (∀ θ : Mat R (ι.mul ν) (ι.mul ν), (∀ j, IsUnit (θ j) ∧ ∀ q' q, (Matrix.of fun a' a => θ j (a', q') (a, q)) ∈ 𝒜 j) →
      S.op θ (S.cp 1 x) = S.cp 1 x) → S.Into (RenamingMatrixPairSets.of fun j => 𝒜 j) x x
  split : ∀ {ι : ExponentialSizeIndexSets b} (x : S.X ι) (d : ∀ j, ι.ι j → ℕ), S.gr d 1 x = x ↔ S.Into (RenamingMatrixPairSets.of fun j => Set.range fun c : ℕ → R j => diagonal (c ∘ d j)) x x
  cpinv : ∀ {ι ν : ExponentialSizeIndexSets b} (x : S.X (ι.mul ν)), S.Into (RenamingMatrixPairSets.of fun j => Set.range fun c : Matrix (ν.ι j) (ν.ι j) (R j) =>
    (1 : Matrix (ι.ι j) _ _) ⊗ₖ c) x x → ∃ y, x = S.cp 1 y
  copy_of_transitive : ∀ {ι ν : ExponentialSizeIndexSets b} (x : S.X (ι.mul ν)) (d : ∀ j, ν.ι j → ℕ) (Γ : ∀ j, Subgroup (Equiv.Perm (ν.ι j))), (∀ j, Function.Injective (d j)) →
    (∀ j q q', ∃ g ∈ Γ j, g q = q') → S.gr (ι := ι.mul ν) (fun j a => d j a.2) 1 x = x →
    (∀ g : ∀ j, Γ j, S.op (ι := ι.mul ν) (κ := ι.mul ν) (fun j => mx _ fun a => (a.1, (g j).1 a.2)) x = x) → ∃ y, x = S.cp 1 y
  sat : ∀ {ι ι' κ : ExponentialSizeIndexSets b} (C : ℕ → ℕ → Type) [∀ k j, Nonempty (C k j)] (A : ∀ k j, C k j → Matrix (κ.ι j) (κ.ι j) (R j)) (B : ∀ k j, C k j → Matrix (κ.ι j) (ι.ι j) (R j))
    (B' : ∀ k j, C k j → Matrix (κ.ι j) (ι'.ι j) (R j)) (d : ∀ k j, C k j → κ.ι j → ℕ) (ρ : ∀ k j, C k j → κ.ι j → G j) y y'
    (P : ∀ k : ℕ → ℕ, (∀ j, C (k j) j) → Prop), (∀ k j c a a', d k j c a = d k j c a' → ρ k j c a = ρ k j c a') →
    (∀ k c, P k c ↔ S.AsymptoticMatrixCondition (fun j => A _ j (c j)) ∧ S.AsymptoticMatrixCondition (fun j => B _ j (c j)) ∧ S.AsymptoticMatrixCondition (fun j => B' _ j (c j)) ∧
      S.op (fun j => A _ j (c j)) (S.gr (fun j => d _ j (c j)) (fun j => ρ _ j (c j)) (S.op (fun j => B _ j (c j)) y)) =
        S.op (fun j => B' _ j (c j)) y') → (∀ k c, P (fun _ => k) c) → ∀ᶠ k in Slow b, ∀ c, P k c
open Classical in
structure DirectSumLaws : Prop where
  pick : ∀ (ν : ExponentialSizeIndexSets b) (B : ∀ j, Finset (ν.ι j)) (s : ℝ), 0 < s → (∀ᶠ j in (b.U : Filter ℕ), s * card (ν.ι j) ≤ (B j).card) →
    ∃ᶠ q in most ν, ∀ᶠ j in (b.U : Filter ℕ), q j ∈ B j
  thin : ∀ (ν : ExponentialSizeIndexSets b) (B : ∀ j, Finset (ν.ι j)), ν.Lil (fun j => (B j).card) → ∀ᶠ q in most ν, ∀ᶠ j in (b.U : Filter ℕ), q j ∉ B j
  ex : ∀ {ι ν : ExponentialSizeIndexSets b} (x : S.X (ι.mul ν)) (d : ∀ j, ν.ι j → ℕ), (∀ j, Function.Injective (d j)) →
    ((∃ y, S.IsDirectSumOfPieces x y) ↔ S.gr (ι := ι.mul ν) (fun j a => d j a.2) 1 x = x)
  congr : ∀ {ι ν : ExponentialSizeIndexSets b} (x : S.X (ι.mul ν)) y y', S.IsDirectSumOfPieces x y → (S.IsDirectSumOfPieces x y' ↔ ∀ᶠ q in most ν, y q = y' q)
  dist : ∀ {ι ν : ExponentialSizeIndexSets b} (x x' : S.X (ι.mul ν)) y y', S.IsDirectSumOfPieces x y → S.IsDirectSumOfPieces x' y' → ∃ f : ∀ j, ν.ι j → ℝ,
    Tendsto (fun j => (∑ q, f j q ^ 2) / card (ν.ι j)) b.U (𝓝 (Dist.dist x x' ^ 2)) ∧
    (∀ B : ∀ j, Finset (ν.ι j), ν.Lil (fun j => (B j).card) → ν.Lil fun j => ∑ q ∈ B j, f j q ^ 2) ∧
    ∀ᶠ q in most ν, Tendsto (fun j => f j (q j)) b.U (𝓝 (Dist.dist (y q) (y' q)))
  le : ∀ {ι ν : ExponentialSizeIndexSets b} (x x' : S.X (ι.mul ν)) y y' c, S.IsDirectSumOfPieces x y → S.IsDirectSumOfPieces x' y' → ((∀ᶠ q in most ν, Dist.dist (y q) (y' q) ≤ c) → Dist.dist x x' ≤ c) ∧
    ((∀ᶠ q in most ν, c ≤ Dist.dist (y q) (y' q)) → c ≤ Dist.dist x x') ∧ ((∀ᶠ q in most ν, ip (y q) (y' q) ≤ c) → ip x x' ≤ c) ∧
    ((∀ᶠ q in most ν, c ≤ ip (y q) (y' q)) → c ≤ ip x x')
  box : ∀ {ι ν : ExponentialSizeIndexSets b} (x x' : S.X (ι.mul ν)) y y' (c : ℝ≥0), S.IsDirectSumOfPieces x y → S.IsDirectSumOfPieces x' y' →
    S.IsDirectSumOfPieces (x ⊞₂ x') (fun q => y q ⊞₂ y' q) ∧ S.IsDirectSumOfPieces (c • x) fun q => c • y q
  cp : ∀ {ι ν : ExponentialSizeIndexSets b} (ρ : Rg G ν) (x : S.X ι), S.IsDirectSumOfPieces (S.cp ρ x) fun q => S.ren (fun j => ρ j (q j)) x
  op : ∀ {ι κ ν : ExponentialSizeIndexSets b} (θ : ∀ j, ν.ι j → Matrix (κ.ι j) (ι.ι j) (R j)) (x : S.X (ι.mul ν)) y, S.IsDirectSumOfPieces x y → S.AsymptoticMatrixCondition (blockDiagonalFamily θ) →
    S.IsDirectSumOfPieces (S.op (blockDiagonalFamily θ) x) fun q => S.op (fun j => θ j (q j)) (y q)
  gr : ∀ {ι ν : ExponentialSizeIndexSets b} d (ρ : Rg G (ι.mul ν)) (x : S.X (ι.mul ν)) y, IsConstantOnFibres d ρ → S.IsDirectSumOfPieces x y →
    S.IsDirectSumOfPieces (S.gr d ρ x) fun q => S.gr (fun j a => d j (a, q j)) (fun j a => ρ j (a, q j)) (y q)
  swap : ∀ {ι ν μ : ExponentialSizeIndexSets b} (ρ : Rg G μ) (x : S.X (ι.mul ν)) y, S.IsDirectSumOfPieces x y → S.IsDirectSumOfPieces (S.op (ι := (ι.mul ν).mul μ) (κ := (ι.mul μ).mul ν)
    (fun _ => mx _ fun a => ((a.1.1, a.2), a.1.2)) (S.cp ρ x)) fun q => S.cp ρ (y q)
  sub : ∀ {ι ν ν' : ExponentialSizeIndexSets b} (e : ∀ j, ν'.ι j ↪ ν.ι j) (C : ℝ) (x : S.X (ι.mul ν)) y, (∀ᶠ j in (b.U : Filter ℕ), (card (ν.ι j) : ℝ) ≤ C * card (ν'.ι j)) →
    S.IsDirectSumOfPieces x y → ∃ x', S.IsDirectSumOfPieces x' (fun q => y fun j => e j (q j)) ∧
      S.Into (RenamingMatrixPairSets.of (κ := ι.mul ν') (ι := ι.mul ν) fun j => {t | t = (mx (R j) fun a : ι.ι j × ν'.ι j => (a.1, e j a.2))ᵀ}) x x'
  into : ∀ {ι κ ν : ExponentialSizeIndexSets b} (𝒱 : ∀ j, ν.ι j → Set (G j × Matrix (κ.ι j) (ι.ι j) (R j))) (x : S.X (ι.mul ν)) (x' : S.X (κ.mul ν)) y y', S.IsDirectSumOfPieces x y → S.IsDirectSumOfPieces x' y' →
    (S.Into (fun j => {p | ∃ q θ, (p.1, θ) ∈ 𝒱 j q ∧ p.2 = θ ⊗ₖ single q q 1}) x x' ↔ ∀ᶠ q in most ν, S.Into (fun j => 𝒱 j (q j)) (y q) (y' q))
end UltrafilterModuleSystem
section
variable {R' G' O H : ℕ → Type} [∀ j, CommRing (R' j)] [∀ j, Group (G' j)] [∀ j, CommRing (O j)] [∀ j, Group (H j)] {S : UltrafilterModuleSystem b R G} {S' : UltrafilterModuleSystem b R' G'}
  {f : ∀ j, O j →+* R j} {f' : ∀ j, O j →+* R' j} {π : ∀ j, H j →* G j} {π' : ∀ j, H j →* G' j}
structure Dg.Laws (D : Dg S S' f f' π π') : Prop where
  lip : ∀ ι, LipschitzWith 1 (D.red (ι := ι)) ∧ (∀ x : S.X ι, nrm (D.red x) = nrm x ∧ (D.red x).law = x.law) ∧
    ∀ (c : ℝ≥0) (x : S.X ι), D.red (c • x) = c • D.red x
  ren : ∀ ι (h : ∀ j, H j) (x : S.X ι), D.red (S.ren (fun j => π j (h j)) x) = S'.ren (fun j => π' j (h j)) (D.red x)
  cp : ∀ ι ν (ρ : Rg H ν) (x : S.X ι), D.red (S.cp (fun j q => π j (ρ j q)) x) = S'.cp (fun j q => π' j (ρ j q)) (D.red x)
  op : ∀ ι κ (θ : Mat O κ ι), S'.AsymptoticMatrixCondition (fun j => (θ j).map (f' j)) → S.AsymptoticMatrixCondition (fun j => (θ j).map (f j)) ∧
    ∀ x, D.red (S.op (fun j => (θ j).map (f j)) x) = S'.op (fun j => (θ j).map (f' j)) (D.red x)
  tw : ∀ ι d (ρ : Rg H ι) x, IsConstantOnFibres d ρ → S.gr d 1 x = x → D.red (S.gr d (fun j a => π j (ρ j a)) x) = S'.gr d (fun j a => π' j (ρ j a)) (D.red x)
  into : ∀ ι κ (𝒱 : RenamingMatrixPairSets R G κ ι) x y, S.Into 𝒱 x y → S'.Into (fun j => {p | ∃ (h : H j) (θ : Matrix _ _ (O j)),
    (π j h, θ.map (f j)) ∈ 𝒱 j ∧ p = (π' j h, θ.map (f' j))}) (D.red x) (D.red y)
  pc : ∀ (ι ν : ExponentialSizeIndexSets b) (x : S.X (ι.mul ν)) y, S.IsDirectSumOfPieces x y → S'.IsDirectSumOfPieces (D.red x) fun q => D.red (y q)
end
def ForAllModuleSystems (p : ∀ {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)], UltrafilterModuleSystem b R G → Prop) : Prop :=
  ∀ (b : Base) (R G : ℕ → Type) [∀ j, CommRing (R j)] [∀ j, Group (G j)] (S : UltrafilterModuleSystem b R G), p S
def ModuleSystemLawsStatement : Prop := ForAllModuleSystems fun S => S.Laws
def ModuleSystemIntoStatement : Prop := ForAllModuleSystems fun S => S.IntoLaws
def DirectSumPiecesStatement : Prop := ForAllModuleSystems fun S => S.DirectSumLaws
def GradingProjectionStatement : Prop := ∀ {b : Base} {R G R' G' O H : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] [∀ j, CommRing (R' j)] [∀ j, Group (G' j)]
  [∀ j, CommRing (O j)] [∀ j, Group (H j)] {S : UltrafilterModuleSystem b R G} {S' : UltrafilterModuleSystem b R' G'} {f : ∀ j, O j →+* R j} {f' : ∀ j, O j →+* R' j}
  {π : ∀ j, H j →* G j} {π' : ∀ j, H j →* G' j} (D : Dg S S' f f' π π'), D.Laws
def LevelwiseModuleStatement : Prop := ∀ {b : Base} {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {rp : ∀ j, FieldMatrixRepresentation (F j) (k j)}
  (L : StableSubobjectLattices W rp b), Nonempty (LevelwiseModuleStructure L)
def ModuleSystemStatement : Prop := ∀ (b : Base) (R G : ℕ → Type) [∀ j, CommRing (R j)] [∀ j, Group (G j)] (M : ∀ j, FiniteLengthSystem.{0} (R j))
  (a : ∀ j, FiniteLengthSystem.Act (G j) (M j)), (∀ j, (M j).mass = 1) → ∃ S : UltrafilterModuleSystem b R G, ∃ h : S.M = M, HEq S.a a

end JetModuleSystems
