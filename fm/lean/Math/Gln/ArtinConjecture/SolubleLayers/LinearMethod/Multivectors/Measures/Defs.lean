import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Family
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementOneForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitField
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {H A : Type} [Group H] [TopologicalSpace H]

abbrev LimitFieldTwist (L : LimitField p) : Type := L.toSubgroup →ₜ* ℂ_[p]ˣ

def fn (χ : H →ₜ* ℂ_[p]ˣ) : C(H, ℂ_[p]) := ⟨fun g => χ g, Units.continuous_val.comp (map_continuous χ)⟩

@[simp] theorem fn_apply (χ : H →ₜ* ℂ_[p]ˣ) (g : H) : fn χ g = χ g := rfl

@[simp] theorem norm_twist [CompactSpace H] (χ : H →ₜ* ℂ_[p]ˣ) (g : H) : ‖(χ g : ℂ_[p])‖ = 1 := by
  have le (g : H) : ‖(χ g : ℂ_[p])‖ ≤ 1 := not_lt.1 fun h => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖fn χ‖ h
    exact hn.not_ge (by simpa using (fn χ).norm_coe_le_norm (g ^ n))
  exact (le g).antisymm ((inv_le_one₀ (by simp)).1 (by simpa using le g⁻¹))

variable (p H A) in
abbrev Meas [NormedAddCommGroup A] [NormedSpace ℂ_[p] A] : Type := C(H, ℂ_[p]) →L[ℂ_[p]] A

variable (p) in
abbrev FinMeas : Type := (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]

def IsInt (G : Subgroup GQ) (S : Set QPlace) (μ : FinMeas p) : Prop :=
  ∀ f, Z.IsFn G S f → ∀ r : ℝ, (∀ g ∈ G, ‖f g‖ ≤ r) → ‖μ f‖ ≤ r

variable {L : LimitField p}

def Tends (f' : ℕ → GQ → ℂ_[p]) (f : L.toSubgroup → ℂ_[p]) : Prop :=
  ∀ s (g : L.toSubgroup), ofSeq p s = g → Tendsto (fun m => f' m (s m)) NatHyperfilter (𝓝 (f g))

structure Shrinks (S : Set (Place p)) (φ : L.toSubgroup) (U : ℕ → Set GQ) : Prop where
  isOpen : ∀ m, IsOpen (U m)
  deep : ∀ᶠ m in NatHyperfilter, ∃ s ∈ U m, eps p (ofAbsGaloisRat p s) = 1
  lim : ∀ s : ℕ → GQ, (∀ᶠ m in NatHyperfilter, s m ∈ U m) → φ.1⁻¹ * ofSeq p s ∈ ramKer L S

structure AuxiliaryPlaces {d : ℕ} (U : Set GQ) (b : ℕ) (q : Fin d → QPlace) : Prop where
  inj : (QPlace.char ∘ q).Injective
  large : ∀ j, b < (q j).char
  frob : ∀ j s, (q j).IsFrob s → s ∈ U

def plus {d : ℕ} (G : Subgroup GQ) (S : Set QPlace) (q : Fin d → QPlace) : Set QPlace := S ∪ ⋃ j, Z.primeOf G (q j)

variable (B : Base p)

def decompositionEmbedding₃ (e : GQ) : PadicAbsoluteGaloisGroup₂ p →ₜ* GQ := (toAbsoluteGalois p).comp (B.dec (ofAbsGaloisRat p e))

theorem decompositionEmbedding_apply (e : GQ) (s : PadicAbsoluteGaloisGroup₂ p) : decompositionEmbedding₃ B e s = e⁻¹ * toAbsoluteGalois p (B.dec₀ s) * e := by
  show toAbsoluteGalois p (B.dec _ s) = _
  simp [Base.dec_apply]

variable {B} in
def IsEmbSeq (e : B.PrimesAboveP L → ℕ → GQ) : Prop := ∀ v, v.emb⁻¹ * ofSeq p (e v) ∈ L.toSubgroup

structure Almost {V : Type} {K : V → PField p} (G : Subgroup GQ) (S : Set QPlace) (e : V → GQ)
    (δ : ∀ v, (K v).fixingSubgroup →ₜ* ℂ_[p]ˣ) (ρ : ℝ) (f : GQ → ℂ_[p]) : Prop where
  isFn : Z.IsFn G S f
  norm : ∀ g, ‖f g‖ = 1
  equi : ∀ v (s : (K v).fixingSubgroup), ∀ g ∈ G, ‖f (g * decompositionEmbedding₃ B (e v) s) - δ v s * f g‖ ≤ ρ

end ArtinSoluble.L.Multivectors
