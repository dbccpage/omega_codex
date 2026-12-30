import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.LevelJacobianStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.SubfieldStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.ModelStatements

noncomputable section

open Classical

namespace PadicSections.G.BaseAutomorphismAction

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.HomomorphismIdentity

def kAut {k X : Type} [Field k] [Field X] [Algebra k X] (Z : IntermediateField k X) (σ : X ≃+* X)
    (hk : ∀ c : k, σ (algebraMap k X c) = algebraMap k X c) (h1 : ∀ x ∈ Z, σ x ∈ Z)
    (h2 : ∀ x ∈ Z, σ.symm x ∈ Z) : B.ConstantPreservingAut₃ k Z where
  σ :=
    { toFun := fun x => ⟨σ x, h1 x x.2⟩
      invFun := fun x => ⟨σ.symm x, h2 x x.2⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x)
      map_mul' := fun x y => Subtype.ext (map_mul σ (x : X) (y : X))
      map_add' := fun x y => Subtype.ext (map_add σ (x : X) (y : X)) }
  keep := fun c => ⟨c, Subtype.ext (hk c)⟩
  keep_symm := fun c => ⟨c, Subtype.ext (by
    show σ.symm (algebraMap k X c) = algebraMap k X c
    conv_lhs => rw [← hk c]
    exact σ.symm_apply_apply _)⟩

theorem kAut_apply {k X : Type} [Field k] [Field X] [Algebra k X] (Z : IntermediateField k X) (σ : X ≃+* X)
    (hk : ∀ c : k, σ (algebraMap k X c) = algebraMap k X c) (h1 : ∀ x ∈ Z, σ x ∈ Z)
    (h2 : ∀ x ∈ Z, σ.symm x ∈ Z) (x : Z) : ((kAut Z σ hk h1 h2).σ x : X) = σ x := rfl

theorem zKg (hPh : TowerPairSecondStep) (hZ : PadicSections.G.SubfieldStatements.ZKw) : PadicSections.G.LevelJacobianStatements.ZKg := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 N hN hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
    MX T₁ Φ₁ dd₁ η₁ i₁ m1 m2 m3 φ hφi hφ
  refine hZ p l K k hl hK 𝒯 h𝒯 Ω hU1 hU2 (fx k 𝒯.ρ N) (fx k 𝒯.ρ' N) M MX a1 m1 T₀ Φ dd η i a2 a3
    ζ ι₀ Ψ a4 a5 T₁ Φ₁ dd₁ η₁ i₁ m2 m3 ∅ φ ?_
  intro g s s' _ hs hs' x y hxy
  have hg : g ∈ Subgroup.normalizer (N : Set 𝒯.Pg) := by
    rw [Subgroup.normalizer_eq_top_iff.mpr hNn]; trivial
  have hKR := hPh p l K k hl hK 𝒯 h𝒯 N hN g hg s s' hs hs' x.1 (φ x) ((hφ x (φ x)).2 rfl)
  rw [← hxy] at hKR
  exact (hφ y _).1 hKR

theorem eqU (hPh : TowerPairSecondStep) (hLf : PadicSections.G.ModelStatements.KernelActionLiftsToModel) (hE : PadicSections.G.SubfieldStatements.EqW) : PadicSections.G.LevelJacobianStatements.EqU := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 N hN hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
    MX T₁ Φ₁ dd₁ η₁ i₁ m1 m2 m3 φ hφi hφ n₁ r c u e1 e2 e3 e4 e5
  intro g hg γ hγ γ₁ hγ₁ hl1 hl2 t X X₁ Y Y₁ hX hY hu
  have hp : p.Prime := Fact.out
  have hg' : g⁻¹ ∈ 𝒯.d.ker := inv_mem hg
  have hdg : ∀ c : k, 𝒯.d g c = c := fun c => by rw [MonoidHom.mem_ker.1 hg]; rfl
  have hk : ∀ c : k, 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T c := fun c => by
    rw [h𝒯.1.1 g c, hdg]
  have hk' : ∀ c : k, 𝒯.ρ' g (algebraMap k 𝒯.T' c) = algebraMap k 𝒯.T' c := fun c => by
    rw [h𝒯.2.1.1 g c, hdg]
  obtain ⟨hkp, -⟩ := hLf p K k Ω hp hU2 𝒯.d 𝒯.ρ N hNn h𝒯.1.1 MX m1 g hg
  obtain ⟨hkm, -⟩ := hLf p K k Ω hp hU2 𝒯.d 𝒯.ρ N hNn h𝒯.1.1 MX m1 g⁻¹ hg'
  obtain ⟨hkp', -⟩ := hLf p K k Ω hp hU2 𝒯.d 𝒯.ρ' N hNn h𝒯.2.1.1 M a1 g hg
  obtain ⟨hkm', -⟩ := hLf p K k Ω hp hU2 𝒯.d 𝒯.ρ' N hNn h𝒯.2.1.1 M a1 g⁻¹ hg'
  have i1 : ∀ x ∈ fx k 𝒯.ρ N, 𝒯.ρ g x ∈ fx k 𝒯.ρ N := fun x hx => hkp ⟨x, hx⟩
  have i2 : ∀ x ∈ fx k 𝒯.ρ N, (𝒯.ρ g).symm x ∈ fx k 𝒯.ρ N := fun x hx => by
    have := hkm ⟨x, hx⟩; rwa [map_inv] at this
  have i1' : ∀ x ∈ fx k 𝒯.ρ' N, 𝒯.ρ' g x ∈ fx k 𝒯.ρ' N := fun x hx => hkp' ⟨x, hx⟩
  have i2' : ∀ x ∈ fx k 𝒯.ρ' N, (𝒯.ρ' g).symm x ∈ fx k 𝒯.ρ' N := fun x hx => by
    have := hkm' ⟨x, hx⟩; rwa [map_inv] at this
  set s := kAut (fx k 𝒯.ρ N) (𝒯.ρ g) hk i1 i2
  set s' := kAut (fx k 𝒯.ρ' N) (𝒯.ρ' g) hk' i1' i2'
  have hg2 : g ∈ Subgroup.normalizer (N : Set 𝒯.Pg) := by
    rw [Subgroup.normalizer_eq_top_iff.mpr hNn]; trivial
  have hφe : ∀ x y : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l,
      y.1 = B.Pic.push s' x.1 → φ y = B.Pic.push s (φ x) := by
    intro x y hxy
    have hKR := hPh p l K k hl hK 𝒯 h𝒯 N hN g hg2 s s' (fun z => rfl) (fun z => rfl) x.1 (φ x)
      ((hφ x (φ x)).2 rfl)
    rw [← hxy] at hKR
    exact (hφ y _).1 hKR
  exact hE p l k Ω hp hl hU2 _ _ M MX a1 m1 T₀ Φ dd η i a2 a3 ζ ι₀ Ψ a4 a5 T₁ Φ₁ dd₁ η₁ i₁ m2 m3
    φ n₁ r c u e1 e2 e3 e4 e5 s' s hφe γ hγ γ₁ hγ₁ (fun x => hl1 x _ rfl) (fun y => hl2 y _ rfl)
    t X X₁ Y Y₁ hX hY hu

end PadicSections.G.BaseAutomorphismAction
