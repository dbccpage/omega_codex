import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace SatoTateFromGenericity
open RamanujanSelberg

variable {F : Type} [Field F] [NumberField F]

def ms {n : ℕ} (α : Fin n → ℂ) : Multiset ℂ := Finset.univ.val.map α

def Dominant {n : ℕ} (l : Fin n → ℤ) : Prop := Antitone l

def alt {n : ℕ} (e : Fin n → ℕ) : MvPolynomial (Fin n) ℤ :=
  Matrix.det (Matrix.of fun i j => MvPolynomial.X i ^ e j)

def schur {n : ℕ} (l : Fin n → ℤ) : MvPolynomial (Fin n) ℤ :=
  Classical.epsilon fun P => P * alt (fun j => n - 1 - j.val) = alt (fun j => (l j - ⨅ i, l i).toNat + (n - 1 - j.val))

def chi {n : ℕ} (l : Fin n → ℤ) (α : Fin n → ℂ) : ℂ :=
  (∏ i, α i) ^ (⨅ i, l i) * MvPolynomial.eval₂ (Int.castRingHom ℂ) α (schur l)

def IsHighestWeightEigenvalues {n : ℕ} (l : Fin n → ℤ) (α : Fin n → ℂ) (b : Multiset ℂ) : Prop :=
  (b.card : ℂ) = chi l 1 ∧ ∀ k : ℕ, 0 < k → (b.map (· ^ k)).sum = chi l (α ^ k)

def NatDens (P : Set (Pl F)) (d : ℝ) : Prop :=
  Tendsto (fun x : ℝ => ((P ∩ {v | q v ≤ x}).ncard : ℝ) / ({v : Pl F | q v ≤ x}.ncard : ℝ)) atTop (𝓝 d)

def UpperDir0 (P : Set (Pl F)) : Prop :=
  Tendsto (fun s : ℝ => (∑' v : P, q v.1 ^ (-s)) / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 0)

def Gen1 (π : Form F) : Prop := ∀ β : Fin π.n → ℤ, ∑ i, β i = 0 → β ≠ 0 →
  UpperDir0 {v : Pl F | ∃ α : Fin π.n → ℂ, Sat v π.φ (ms α) ∧ ∏ i, α i ^ β i = 1}

def M (n : ℕ) : ℕ := 2 * (∏ l ∈ (Finset.range (2 * n + 1)).filter Nat.Prime, l) *
  ((Finset.range (n + 1)).sup fun j => n.choose j).factorial

def E (π : Form F) : Set (Pl F) :=
  {v | ∃ α : Fin π.n → ℂ, Sat v π.φ (ms α) ∧ ∃ i j, i ≠ j ∧ (α i / α j) ^ M π.n = 1}

def NoRootOfUnityRatio {n : ℕ} (α : Fin n → ℂ) : Prop := ∀ i j (k : ℕ), 0 < k → (α i / α j) ^ k = 1 → α i / α j = 1

def e (θ : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ)

def weyl (n : ℕ) (θ : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, ∏ j : Fin n, if i < j then ‖e (θ i) - e (θ j)‖ ^ 2 else 1) / n.factorial

def HaarEquidistributedPU (π : Form F) (S : Finset (Pl F)) : Prop :=
  ∀ f : (Fin π.n → ℂ) → ℂ, Continuous f → (∀ (σ : Equiv.Perm (Fin π.n)) α, f (α ∘ σ) = f α) →
    (∀ (z : ℂ) α, ‖z‖ = 1 → f (z • α) = f α) →
    ∀ α : Pl F → Fin π.n → ℂ, (∀ v ∉ S, Sat v π.φ (ms (α v))) →
      Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : Pl F | v ∉ S ∧ q v ≤ x}, f (α v)) / ({v : Pl F | q v ≤ x}.ncard : ℂ))
        atTop (𝓝 (∫ θ in Set.Icc (0 : Fin π.n → ℝ) 1, f (fun i => e (θ i)) * (weyl π.n θ : ℂ)))

def ST (π : Form F) (S : Finset (Pl F)) : Prop := ∃ P : (Fin π.n → ℤ) → Form F,
  (∀ l, Dominant l → ((P l).n : ℂ) = chi l 1 ∧ (∀ v ∉ S, ∃ b, Sat v (P l).φ b) ∧
    (∀ κ, Dominant κ → ∃ c : (Fin π.n → ℤ) →₀ ℕ, (∀ ν ∈ c.support, Dominant ν) ∧
      (∀ α : Fin π.n → ℂ, (∀ i, α i ≠ 0) → chi l α * chi κ α = c.sum fun ν k => (k : ℂ) * chi ν α) ∧
      ∀ v ∉ S, ∀ b b' (B : (Fin π.n → ℤ) → Multiset ℂ), Sat v (P l).φ b → Sat v (P κ).φ b' →
        (∀ ν ∈ c.support, Sat v (P ν).φ (B ν)) → b.bind (fun z => b'.map (z * ·)) = c.sum fun ν k => k • B ν) ∧
    ∀ v ∉ S, ∀ α b, Sat v π.φ (ms α) → Sat v (P l).φ b → NoRootOfUnityRatio α ∨ v ∉ E π → IsHighestWeightEigenvalues l α b) ∧
  NatDens (E π) 0 ∧ HaarEquidistributedPU π S

def Theorem1 : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (π : Form F) (S : Finset (Pl F)),
  2 ≤ π.n → (∀ v ∉ S, ∃ a, Sat v π.φ a) → Gen1 π → π.Tempered ∧ ST π S

end SatoTateFromGenericity
