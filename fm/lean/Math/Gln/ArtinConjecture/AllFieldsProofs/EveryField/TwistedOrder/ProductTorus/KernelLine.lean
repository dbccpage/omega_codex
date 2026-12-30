import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.ProductTorus.SaturatedSubgroup
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Wreath.CorestrictionRank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.Characters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K}

theorem exists_ker_d (𝒯 : Torus u.K) : ∃ x : 𝒯.G, x ≠ 1 ∧ 𝒯.d x = 1 := by
  refine ⟨𝒯.π (art u.K (Blk.BlockBundleRank.P u.K)), fun h => ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := ArtinSoluble.L.Purity₂.WreathDefect.exists_gal (K := u.K) (fun z => ((Blk.BlockBundleRank.ord z : ℤ) : ℤ_[p])) fun a b => by simp [Blk.BlockBundleRank.ord_mul]
    have h1 := (hφ (Blk.BlockBundleRank.P u.K)).symm.trans ((onUnits_apply _ _).trans (𝒯.ker _ h φ))
    simp [Blk.BlockBundleRank.ord_P, Module.finrank_pos.ne'] at h1
  · have hc : fixingCyclotomicCharacter (art u.K (Blk.BlockBundleRank.P u.K)) = 1 := Units.ext <| Subtype.ext <| by
      refine (cyclotomicCharacter_artinMap _).trans ?_
      rw [Blk.BlockBundleRank.P_val, ← map_natCast (algebraMap ℚ_[p] u.K), Algebra.norm_algebraMap]
      simp [zpow_neg, (Fact.out : p.Prime).ne_zero]
    rw [𝒯.d_π, hc, map_one]

theorem exists_line (𝒯 : Torus u.K) : ∃ l : Multiplicative ℤ_[p] →ₜ* 𝒯.G, (∀ a, 𝒯.d (l a) = 1) ∧ ∀ a, l a = 1 → a = 1 := by
  obtain ⟨x, x1, xd⟩ := exists_ker_d 𝒯
  obtain ⟨n, ⟨b⟩⟩ := IsFiniteZpModule.exists_basis (p := p) 𝒯.G
  let s : Multiplicative ℤ_[p] →ₜ* Multiplicative (Fin n → ℤ_[p]) :=
    ⟨MonoidHom.mk' (fun a => .ofAdd (a.toAdd • (b x).toAdd)) fun y z => Multiplicative.toAdd.injective (by simp [add_smul]),
      IsFiniteZpModule.continuous (p := p) _⟩
  let l : Multiplicative ℤ_[p] →ₜ* 𝒯.G := (b.symm : _ →ₜ* 𝒯.G).comp s
  have l1 : l (Multiplicative.ofAdd 1) = x := by
    show b.symm (Multiplicative.ofAdd ((1 : ℤ_[p]) • (b x).toAdd)) = x
    rw [one_smul, ofAdd_toAdd, ContinuousMulEquiv.symm_apply_apply]
  refine ⟨l, fun a => ?_, fun a h => ?_⟩
  · let dc : 𝒯.G →ₜ* Multiplicative ℤ_[p] := ⟨𝒯.d, IsFiniteZpModule.continuous (p := p) _⟩
    have c1 : Continuous fun k : ℤ_[p] => dc (l (Multiplicative.ofAdd k)) :=
      dc.continuous.comp (l.continuous.comp continuous_ofAdd)
    have hk := (PadicInt.denseRange_intCast (p := p)).equalizer c1 (continuous_const (y := (1 : Multiplicative ℤ_[p]))) (funext fun z => by
      show 𝒯.d (l (Multiplicative.ofAdd ((z : ℤ) : ℤ_[p]))) = 1
      rw [show Multiplicative.ofAdd ((z : ℤ) : ℤ_[p]) = Multiplicative.ofAdd (1 : ℤ_[p]) ^ z by rw [← ofAdd_zsmul, zsmul_one],
        map_zpow, l1, map_zpow, xd, one_zpow])
    exact congrFun hk a.toAdd
  · have h0 : b (b.symm (s a)) = b 1 := congrArg b h
    rw [ContinuousMulEquiv.apply_symm_apply, map_one] at h0
    have z : a.toAdd • (b x).toAdd = 0 := congrArg Multiplicative.toAdd h0
    rcases smul_eq_zero.1 z with z | z
    · exact Multiplicative.toAdd.injective z
    · exact absurd (b.injective ((Multiplicative.toAdd.injective z).trans (map_one b).symm)) x1

end ArtinAllFieldsProofs.RetractionTameTwist
