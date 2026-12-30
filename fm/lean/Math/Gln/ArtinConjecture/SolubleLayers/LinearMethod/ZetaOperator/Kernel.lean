import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Coboundary
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaCocycle
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.HyperplanesGeneralPosition
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.TraceDuality
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.SeriesRepresentation
noncomputable section
open Matrix Filter Topology MeasureTheory NumberField
open scoped ComplexOrder
namespace ArtinSoluble.L.Op
open C.Rec Loc
open Z.K (cob herm Frac gauss gaussAt push)
variable {k J I Γ : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J] [Nonempty J]
  {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {Q : Quad p k 𝔈} {s : Bool} {Ω : ℂ_[p]} {μ : (k → ℤ) → Pole p Unit → ℂ_[p]} {𝔠 𝔠' : Cut p}
  {κ κ' : List (FramedVertex k J) → ((J → k) → ℤ) → Pole p J → ℂ_[p]}

theorem Quad.IsEis.exists_kernel (h : Q.IsEis s Ω μ) (𝔠 : Cut p) :
    ∃ κ : List (FramedVertex k J) → ((J → k) → ℤ) → Pole p J → ℂ_[p], Q.IsKernel 𝔠 μ κ := Ker.exists_kernel h 𝔠

theorem Quad.IsKernel.mono (h : Q.IsKernel 𝔠' μ κ) (le : 𝔠 ≤ 𝔠') : Q.IsKernel 𝔠 μ κ := 
  ⟨⟨h.witt, h.deg, h.rel, fun t φ ψ a b => h.add t φ ψ (a.mono le le_rfl) (b.mono le le_rfl), fun γ t φ a => h.smul γ t φ (a.mono le le_rfl)⟩,
    fun t φ a => h.closed t φ (a.mono le le_rfl), fun γ φ a => h.prod γ φ fun i => (a i).mono le le_rfl⟩

theorem Quad.IsKernel.unique (h : Q.IsKernel 𝔠 μ κ) (h' : Q.IsKernel 𝔠 μ κ') :
    ∃ β, Q.IsCochain 𝔠 (Fintype.card J - 1) β ∧ ∀ t φ, Good 𝔠 (subs FramedVertex.U t) φ → κ' t φ - κ t φ = cob (β · φ) t := Ker.unique h h'

theorem Quad.IsKernel.dil {𝔭 : Periods Q} (h : Q.IsKernel 𝔠 𝔭.μ κ) (s : Bool) :
    Q.IsKernel 𝔠 (fun φ a => M.pair (𝔭.μ (Op.dil (𝔭.b s).val φ)) (𝔈.pull (.diagonal fun _ => 𝔭.u s) (.single a)))
      fun t φ a => M.pair (κ t (Op.dil (𝔭.b s).val φ)) (𝔈.pull (.diagonal fun _ => 𝔭.u s) (.single a)) := 
  Ker.isKernel_dil h 𝔭.plus.witt _ (norm_ne_zero_iff.1 ((𝔭.norm_u s).trans_ne one_ne_zero))

theorem Quad.IsKernel.exists_cob (h : Q.IsKernel 𝔠 μ κ) (hμ : Q.IsEis s Ω μ) [Group Γ] [MulAction Γ I] (ρ : Γ →* GL J k)
    (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) {v : I → FramedVertex k J} (hv : ∀ γ i, v (γ • i) = ρ γ • v i)
    {H : I → Matrix J J ℂ} (hH : ∀ i, IsForm (Q.emb s) (v i).U (H i))
    (smul : ∀ γ i z w, herm (H (γ • i)) ((ρ γ).val.map (Q.emb s) *ᵥ z) ((ρ γ).val.map (Q.emb s) *ᵥ w) = herm (H i) z w) (d d' : ℕ) :
    ∃ β : List I → Frac J →ₛₗ[Q.ι] ℂ_[p], Z.K.IsCochain ((GeneralLinearGroup.map (Q.emb s)).comp ρ) β ∧
      (∀ t, sInf (subs (fun i => (v i).U) t) ≠ ⊥ ∨ t.length + 1 ≠ Fintype.card J → β t = 0) ∧
      ∀ (u : J → I) φ, Good 𝔠 (Set.range fun i => (v (u i)).U) φ → ∀ Ψ, IsCc Ψ → ∀ P R, P.IsHomogeneous d → R.IsHomogeneous d' →
        let α := frac (Q.emb s) (fun l => (φ l : ℤ) * Ψ (Q.e ∘ l)) P R
        M.pair (κ (tup (v ∘ u)) φ) (Q.vec s Ψ P R) =
          Q.per Ω (d + Fintype.card J) d' * (Q.ι (gauss (H ∘ u) α) + cob (β · α) (tup u)) := 
  (Ker.compares d d' h hμ ρ free hv hH smul).imp fun _ C => ⟨C.1, C.2.1, fun u φ a Ψ c P R hP hR => C.2.2 u φ a ⟨Ψ, P, R, c, hP, hR⟩⟩

end ArtinSoluble.L.Op
