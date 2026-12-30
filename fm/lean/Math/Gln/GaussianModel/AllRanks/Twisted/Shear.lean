import Gln.GaussianModel.AllRanks.Twisted.GluedKernels
import Gln.GaussianModel.AllRanks.Twisted.CrossRatioValues

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function ComplexConjugate

variable {k E Ω : Lin} [Tensor k] [Tensor E] [Tensor Ω] {J K : Type} [AddCommGroup J] [Fintype J] [Fintype K] {R : Set Site}

variable (Ω J) in
structure Dials where
  (fst snd : Dial Ω J)
  (S₁ S₂ : Set Site)
  countable : (S₁ ∪ S₂).Countable
  on_fst : fst.In (On S₁)
  on_snd : snd.In (On S₂)
  disjoint : Disjoint S₁ S₂

namespace Dials
variable (d : Dials Ω J)

theorem off : d.snd.Q.In d.fst.Q.Off := fun j => d.on_fst.1.off_of_disjoint d.disjoint.symm (d.on_snd.1 j)

def Q : Partition Ω (J × J) := d.fst.Q.prod d.snd.Q d.off

@[simps] def map (σ : SitedFieldEmbedding Ω E) : Dials E J := ⟨d.fst.map σ, d.snd.map σ, d.S₁, d.S₂, d.countable, d.on_fst.map σ σ.on, d.on_snd.map σ σ.on, d.disjoint⟩

theorem on_Q : d.Q.In (On (d.S₁ ∪ d.S₂)) := .prod (fun j => On.inl (d.on_fst.1 j)) fun j => On.inr (d.on_snd.1 j)

theorem rk_Q (p) : rk (d.Q p) = (Fintype.card J : ℝ)⁻¹ * (Fintype.card J : ℝ)⁻¹ := by rw [Q, Partition.rk_prod, Dial.rk_event, Dial.rk_event]

theorem sup_mix {X Y : J → Ω.Sub Unit} (x : ∀ i, On (d.S₁ ∪ d.S₂)ᶜ (X i)) (y : ∀ i, On (d.S₁ ∪ d.S₂)ᶜ (Y i)) :
    d.fst.Q.mix X ⊔ d.snd.Q.mix Y = d.Q.mix fun p => X p.1 ⊔ Y p.2 := by
  rw [d.Q.mix_sup (fun _ => d.on_Q.off (x _)) fun _ => d.on_Q.off (y _), Q, Partition.prod_mix, Partition.prod_mix]
  exact congrArg₂ _ (congrArg _ (funext fun i => (d.snd.Q.mix_const (d.on_snd.1.off (On.mono (x i) (by simp)))).symm))
    (d.fst.Q.mix_const (d.on_fst.1.off (Partition.In.mix (fun j => On.compl (d.on_snd.1 j) d.disjoint) fun j => On.mono (y j) (by simp)))).symm

def sheared (Y M : K → J → Ω.Sub Unit) : Ω.Sub Unit := glue (d.snd.Q.mix <| M ·) (d.fst.Q.mix <| Y ·)

theorem sheared_eq {Y M : K → J → Ω.Sub Unit} (y : ∀ a i, On (d.S₁ ∪ d.S₂)ᶜ (Y a i)) (m : ∀ a i, On (d.S₁ ∪ d.S₂)ᶜ (M a i)) :
    d.sheared Y M = d.Q.mix fun p => glue (M · p.2) (Y · p.1) := by simp only [sheared, glue, d.sup_mix (y _) (m _), d.Q.mix_finsetInf]

end Dials

variable {G : HaarGroup} [Points G G] [Waves G] {V : Set G} {η : ℝ}

namespace Quad
variable (q : Quad G) (b : G)

open Classical in
def pair : Finset (PhaseProfile G) := {q.zeros, q.cell}

omit [Waves G] in
theorem width_pos : 0 < q.width := add_pos q.ψ_pos q.β_pos

omit [Waves G] in
theorem mass_lt : ∀ χ ∈ q.pair, χ.mass < q.width := by simp [pair, zeros, cell, width, q.ψ_pos, q.β_pos]

@[simps ψ β] def shear : Quad G := { q with
  κ := ⟨fun u => q.κ u * conj (wave b u : ℂ), by fun_prop⟩
  ν := ⟨fun u => q.ν u * conj (wave b u : ℂ), by fun_prop⟩
  norm_κ := by simpa using q.norm_κ
  norm_ν := by simpa using q.norm_ν }

omit [Points G G] in
theorem frequency_turn_shear (θ ξ) : ((q.shear b).zeros.turn θ).profileAtFrequency ξ = (q.zeros.turn θ).profileAtFrequency (ξ * b) ∧ ((q.shear b).cell.turn θ).profileAtFrequency ξ = (q.cell.turn θ).profileAtFrequency (ξ * b) := by
  constructor <;> ext u <;> refine congrArg (_ + Complex.re ·) ?_ <;> simp [shear, mul_character₂] <;> ring

end Quad

variable (V) in
structure ShearData (A : Curve k G G) (q : Quad G) (η : ℝ) where
  (J K : Type)
  [group : AddCommGroup J]
  [finite : Fintype J]
  [finite' : Fintype K]
  θ : AddChar J Circle
  B : K → PhaseProfile G
  ϑ : K → Circle
  δ : ℝ
  S : Finset (PhaseProfile G)
  marks : Marks q.width η q.pair B ϑ
  small : (Fintype.card K + 1) * δ ≤ η
  mem_B (a) : B a ∈ S
  mem_turn : ∀ χ ∈ q.pair, ∀ a, χ.turn (ϑ a) ∈ S
  mem_flat : .flat q.ψ ∈ S ∧ .flat q.β ∈ S
  even (a ξ ξ' χ) : ∑ i, (((B a).turn (θ i)).profileAtFrequency ξ ⊓ χ).mass ≤ ∑ i, (((B a).turn (θ i)).profileAtFrequency ξ' ⊓ χ).mass + Fintype.card J * (δ * q.width)
  D : Design V q.width δ S θ
  (T T' : Frame k G G)
  whole : Whole A q.width T
  whole' : Whole A q.width T'
  c : Cancel T'.sites ⊥ (T'.K D.E)
  dials : Dials k J
  apart : Disjoint T.sites (dials.S₁ ∪ dials.S₂)
  apart' : Disjoint (T.sites ∪ (dials.S₁ ∪ dials.S₂)) (T'.sites ∪ c.new)

attribute [instance] ShearData.group ShearData.finite ShearData.finite'

namespace ShearData
variable {A : Curve k G G} {q : Quad G} (P : ShearData V A q η) (j : SitedFieldEmbedding k E) (Y : PhaseProfile G → P.J → E.Sub Unit) (b : G)

abbrev sites : Set Site := P.T.sites ∪ (P.dials.S₁ ∪ P.dials.S₂)

theorem countable : P.sites.Countable := P.T.countable.union P.dials.countable

theorem δ_pos : 0 < P.δ := P.D.cells.pos

theorem δ_le : P.δ ≤ η := (le_mul_of_one_le_left P.δ_pos.le (by simp)).trans P.small

def phase (p : P.J × P.J) : Circle := P.θ p.1 * P.θ p.2

def mark (ξ : G) (a : P.K) (i : P.J) : Profile G := ((P.B a).turn (P.θ i)).profileAtFrequency ξ

def slice (χ : PhaseProfile G) (a : P.K) (i : P.J) : Profile G := ((χ.turn (P.ϑ a)).turn (P.θ i)).profileAtFrequency b

def kernel (χ : PhaseProfile G) : E.Sub Unit := (P.dials.map j).sheared (Y <| P.B ·) fun a i => j (P.T.K (P.slice b χ a i))

def ratio : E.Sub (Unit ⊕ Unit) := cross (P.kernel j Y b q.zeros) (j (P.T.K q.ψ)) (P.kernel j Y b q.cell) (j (P.T.K q.β))

theorem map_ratio (ρ : SitedFieldEmbedding E Ω) : ρ (P.ratio j Y b) = P.ratio (ρ.comp j) (ρ <| Y · ·) b := by
  simp only [ratio, map_cross, kernel, Dials.sheared, glue, Hom.map_finsetInf, Hom.map_sup, Partition.map_mix]; rfl

theorem exists_room : ∃ 𝒢 ∈ cocompact G, ∀ ξ ∈ 𝒢, ∀ b ∈ 𝒢, ∀ χ ∈ q.pair, ∀ i i' a, (P.mark ξ a i).mass + (P.slice b χ a i').mass ≤ q.width :=
  eventually_prod_self_iff.1 (q.pair.eventually_all.2 fun χ m => eventually_all.2 fun i => eventually_all.2 fun i' => eventually_all.2 fun a =>
    (((PhaseProfile.tendsto_mass _).comp tendsto_fst).add ((PhaseProfile.tendsto_mass _).comp tendsto_snd)).eventually_le_const (by simpa using P.marks.mass a χ m))

end ShearData
end Grand.Twisted
