import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.Polarisation
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.IsogenyPullback
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.PolarisationRoot
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.GoodReduction
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Inv KEq Nrm IsOrderLinearHom Pos RatModInt Ros orderActionOnPoints spm tp)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization

def KottwitzIsogenyInvariant : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [CharZero Ω]
  (s : 𝓞 k →+* Ω) (X X' : AbS Ω D.g) (i : D.O →+* End X) (i' : D.O →+* End X') (φ : Hom X X')
  (ψ : Hom X' X) (n : ℕ), 0 < n → IsOrderLinearHom i i' φ → Hom.comp ψ φ = n • Hom.id X →
  Hom.comp φ ψ = n • Hom.id X' → KottwitzCondition₃ D s X i → KottwitzCondition₃ D s X' i'

def Pol : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (p : InfiniteLevelPoint₃ D s) (δ : D.G) (m : ℕ) (X' : AbS Ω D.g) (i' : D.O →+* End X')
  (φ : Hom p.X X') (ψ : Hom X' p.X) (n : ℕ) (η' : D.V →+ X'.P Ω), 0 < m → 0 < n → IsOrderLinearHom p.i i' φ →
  Hom.comp ψ φ = n • Hom.id p.X → Hom.comp φ ψ = n • Hom.id X' →
  (∀ (b : D.O) y, η' (b • y) = orderActionOnPoints i' b (η' y)) → (∀ y, η' y = 0 ↔ y ∈ D.Λ) →
  (∀ (x : X'.P Ω) (N : ℕ), 0 < N → N • x = 0 → ∃ y, η' y = x) →
  (∀ y, Hom.app φ (spm (algebraMap Ω Ω)) (p.μ.η (δ • y)) = η' (m • y)) →
  ∃ (L' : X'.A.Modules) (c c' : ℕ), Inv L' ∧ KEq X' L' 1 ∧ Nrm X' i' (D.a : D.O) L' ∧ Ros X' i' L' ∧
    Pos X' L' ∧ 0 < c ∧ 0 < c' ∧ SameCl p.X (tp (pb (Hom.m φ) L') c') (tp p.L c) ∧
    ∃ ζ : Multiplicative RatModInt →* Ωˣ, Function.Injective ζ ∧ ∀ (r : ℕ) (y y' : D.V), 0 < r →
      r • y ∈ D.Λ → r • y' ∈ D.Λ → RiemannForm.IsLevelPairingValue X'.f X'.L L' r (η' y) (η' y')
        (ζ (Multiplicative.ofAdd (D.ψ ((1 * r) • y) y')) : Ωˣ)

end LevelGroupActionPolarization
end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
variable {k : Type} [Field k] [NumberField k]

def tw (D : Dat k) (δ : D.G) (m : ℕ) : D.V →+ D.V :=
  (DistribSMul.toAddMonoidHom D.V ((m : ℚ)⁻¹)).comp (DistribSMul.toAddMonoidHom D.V δ)

theorem tw_apply (D : Dat k) (δ : D.G) (m : ℕ) (y : D.V) : tw D δ m y = (m : ℚ)⁻¹ • δ • y := rfl

theorem g_nsmul (D : Dat k) (δ : D.G) (m : ℕ) (y : D.V) : δ • (m • y) = m • δ • y :=
  map_nsmul (DistribSMul.toAddMonoidHom D.V δ) m y

theorem inv_nsmul (D : Dat k) (m : ℕ) (hm : 0 < m) (y : D.V) : (m : ℚ)⁻¹ • (m • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]

theorem nsmul_inv (D : Dat k) (m : ℕ) (hm : 0 < m) (y : D.V) : m • ((m : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]

theorem tw_nsmul (D : Dat k) (δ : D.G) (m : ℕ) (hm : 0 < m) (y : D.V) : tw D δ m (m • y) = δ • y := by
  rw [tw_apply, g_nsmul, inv_nsmul _ _ hm]

theorem back_tw (D : Dat k) (δ : D.G) (m : ℕ) (hm : 0 < m) (y : D.V) : m • δ⁻¹ • tw D δ m y = y := by
  rw [tw_apply, ← g_nsmul, nsmul_inv _ _ hm, inv_smul_smul]

theorem tw_back (D : Dat k) (δ : D.G) (m : ℕ) (hm : 0 < m) (y : D.V) : tw D δ m (m • δ⁻¹ • y) = y := by
  rw [tw_nsmul _ _ _ hm, smul_inv_smul]

theorem nsmul_tw (D : Dat k) (δ : D.G) (m : ℕ) (hm : 0 < m) (y : D.V) : m • tw D δ m y = δ • y := by
  rw [tw_apply, nsmul_inv _ _ hm]

theorem tw_O (D : Dat k) (δ : D.G) (m : ℕ) (b : D.O) (y : D.V) : tw D δ m (b • y) = b • tw D δ m y := by
  rw [tw_apply, tw_apply, D.G_lin]
  exact (map_rat_smul (DistribSMul.toAddMonoidHom D.V b) _ _).symm

end LevelGroupActionPolarization
end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS orderActionOnPoints spm)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (Quot)

theorem act_aux (hQ : Quot) (hK : KottwitzIsogenyInvariant) (hP : Pol) {k : Type} [Field k] [NumberField k] (D : Dat k)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : 𝓞 k →+* Ω) (p : InfiniteLevelPoint₃ D s) (δ : D.G) :
    ∃ p', Rel δ p p' := by
  obtain ⟨m, hm, hmΛ⟩ := D.G_commensurable δ⁻¹
  obtain ⟨n₀, hn₀, hn₀Λ⟩ := D.G_commensurable δ
  set t := spm (algebraMap Ω Ω) with ht
  let H : AddSubgroup (p.X.P Ω) := AddSubgroup.map (p.μ.η.comp (tw D δ m)) D.Λ.toAddSubgroup
  have memH : ∀ x, x ∈ H ↔ ∃ z ∈ D.Λ, p.μ.η (tw D δ m z) = x := fun x => Iff.rfl
  have hHt : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ H, N • x = 0 := by
    refine ⟨n₀ * m, Nat.mul_pos hn₀ hm, fun x hx => ?_⟩
    obtain ⟨z, hz, rfl⟩ := (memH x).1 hx
    rw [← map_nsmul, (p.μ.ker _), ← smul_smul, nsmul_tw _ _ _ hm]
    exact hn₀Λ z hz
  have hHO : ∀ (b : D.O) (x : p.X.P Ω), x ∈ H → orderActionOnPoints p.i b x ∈ H := by
    intro b x hx
    obtain ⟨z, hz, rfl⟩ := (memH _).1 hx
    exact (memH _).2 ⟨b • z, D.Λ.smul_mem b hz, by rw [tw_O, p.μ.lin]⟩
  obtain ⟨X', i', φ, ψ, n, hn, hOL, hψφ, hφψ, hsurj, hker⟩ := hQ Ω D.g p.X D.O p.i H hHt hHO
  let η' : D.V →+ X'.P Ω := (Hom.app φ t).comp (p.μ.η.comp (tw D δ m))
  have η'_apply : ∀ y, η' y = Hom.app φ t (p.μ.η (tw D δ m y)) := fun y => rfl
  have hrel : ∀ y, Hom.app φ t (p.μ.η (δ • y)) = η' (m • y) := fun y => by
    rw [η'_apply, tw_nsmul _ _ _ hm]
  have hlin : ∀ (b : D.O) y, η' (b • y) = orderActionOnPoints i' b (η' y) := fun b y => by
    rw [η'_apply, η'_apply, tw_O, p.μ.lin]
    show _ = Hom.app (End.h (i' b)) t _
    rw [← Hom.comp_app, hOL b, Hom.comp_app]
  have hkerη : ∀ y, η' y = 0 ↔ y ∈ D.Λ := fun y => by
    rw [η'_apply, hker, memH]
    constructor
    · rintro ⟨z, hz, he⟩
      have h1 : p.μ.η (tw D δ m (z - y)) = 0 := by rw [map_sub, map_sub, he, sub_self]
      rw [p.μ.ker] at h1
      have h2 := hmΛ _ h1
      rw [back_tw _ _ _ hm] at h2
      have := D.Λ.sub_mem hz h2
      rwa [sub_sub_cancel] at this
    · intro hy; exact ⟨y, hy, rfl⟩
  have hsur : ∀ (x : X'.P Ω) (N : ℕ), 0 < N → N • x = 0 → ∃ y, η' y = x := by
    intro x' N hN hx'
    obtain ⟨x, rfl⟩ := hsurj x'
    rw [← map_nsmul, hker] at hx'
    obtain ⟨N', hN', hN'H⟩ := hHt
    have h0 : (N' * N) • x = 0 := by rw [← smul_smul]; exact hN'H _ hx'
    obtain ⟨y, rfl⟩ := p.μ.surj x (N' * N) (Nat.mul_pos hN' hN) h0
    exact ⟨m • δ⁻¹ • y, by rw [η'_apply, tw_back _ _ _ hm]⟩
  obtain ⟨L', c, c', hinv, hK1, hnrm, hros, hpos, hc, hc', hsame, hweil⟩ :=
    hP k D Ω s p δ m X' i' φ ψ n η' hm hn hOL hψφ hφψ hlin hkerη hsur hrel
  have hkott : KottwitzCondition₃ D s X' i' := hK k D Ω s p.X X' p.i i' φ ψ n hn hOL hψφ hφψ p.kott
  let p' : InfiniteLevelPoint₃ D s :=
    { X := X', i := i', L := L', inv := hinv, ker := hK1, nrm := hnrm, ros := hros, pos := hpos,
      kott := hkott, μ := { η := η', lin := hlin, ker := hkerη, surj := hsur, weil := hweil } }
  exact ⟨p', m, c, c', φ, hm, hc, hc', hOL, hsame, hrel⟩

end LevelGroupActionPolarization

theorem act_of_kottwitzIsogenyInvariant (hQ : LevelGroupActionPolarization.Quot) (hK : LevelGroupActionPolarization.KottwitzIsogenyInvariant) (hP : LevelGroupActionPolarization.Pol) : SG.Act :=
  fun k _ _ D Ω _ _ _ s p δ _ => LevelGroupActionPolarization.act_aux hQ hK hP D Ω s p δ

end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS ExistsUniqueLieDifferential LieEx)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (cj conj_apply_linearEquiv dcomp_eq)

theorem kottwitzIsogenyInvariant_of (hE : LieEx) (hD : ExistsUniqueLieDifferential) : KottwitzIsogenyInvariant := by
  intro k _ _ D Ω _ _ s X X' i i' φ ψ n hn hOL hψφ hφψ hK
  obtain ⟨d, Dv, hDv, hrk⟩ := hK
  obtain ⟨d'⟩ := (hE Ω D.g X').1
  obtain ⟨A, hA, -⟩ := hD Ω D.g D.g X X' d d' φ
  obtain ⟨B, hB, -⟩ := hD Ω D.g D.g X' X d' d ψ
  have hBA := dcomp_eq hD d d' φ ψ n A B hA hB hψφ
  have hAB := dcomp_eq hD d' d ψ φ n B A hB hA hφψ
  have hn' : (n : Ω) ≠ 0 := by exact_mod_cast hn.ne'
  let e : d.V ≃ₗ[Ω] d'.V := LinearEquiv.ofLinear A ((n : Ω)⁻¹ • B)
    (by
      ext v; have h := LinearMap.congr_fun hAB v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h ⊢
      rw [map_smul, h, ← Nat.cast_smul_eq_nsmul Ω, smul_smul, inv_mul_cancel₀ hn', one_smul])
    (by
      ext v; have h := LinearMap.congr_fun hBA v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h ⊢
      rw [h, ← Nat.cast_smul_eq_nsmul Ω, smul_smul, inv_mul_cancel₀ hn', one_smul])
  have he : ∀ v, e v = A v := fun v => rfl
  refine ⟨d', (cj e).comp Dv, ?_, ?_⟩
  · intro b T _ _ I h a v'
    obtain ⟨v, rfl⟩ := e.surjective v'
    rw [RingHom.comp_apply, conj_apply_linearEquiv, he, he, ← hA, ← hA, ← Hom.comp_app, ← hOL b, Hom.comp_app, hDv b]
  · intro j 𝔭
    set c := s (D.τ j D.α)
    have hmap : (LinearMap.ker (Dv D.α - c • (1 : Module.End Ω d.V))).map (e : d.V →ₗ[Ω] d'.V) =
        LinearMap.ker (((cj e).comp Dv) D.α - c • (1 : Module.End Ω d'.V)) := by
      ext x
      obtain ⟨v, rfl⟩ := e.surjective x
      rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker, e.symm_apply_apply]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, RingHom.comp_apply, conj_apply_linearEquiv]
      rw [← map_smul, ← map_sub, LinearEquiv.map_eq_zero_iff]
    rw [← congrFun (Module.rankAtStalk_eq_of_equiv (LinearEquiv.ofSubmodules e _ _ hmap)) 𝔭]
    exact hrk j 𝔭

end LevelGroupActionPolarization
end SG

end
end
section
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (lieD_holds lieEx_holds)

theorem Act_of_quot_pol (hQ : LevelGroupActionPolarization.Quot) (hP : LevelGroupActionPolarization.Pol) : SG.Act :=
  act_of_kottwitzIsogenyInvariant hQ (LevelGroupActionPolarization.kottwitzIsogenyInvariant_of lieEx_holds lieD_holds) hP

end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Inv KEq Nrm Pos RatModInt Ros orderActionOnPoints tp)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (PolPull)

def PolRoot : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (X : AbS Ω D.g) (i : D.O →+* End X) (N : X.A.Modules) (η : D.V →+ X.P Ω) (s : ℕ)
  (ζ : Multiplicative RatModInt →* Ωˣ), 0 < s → Inv N → Ros X i N → Pos X N →
  (∀ (b : D.O) y, η (b • y) = orderActionOnPoints i b (η y)) → (∀ y, η y = 0 ↔ y ∈ D.Λ) →
  (∀ (x : X.P Ω) (M : ℕ), 0 < M → M • x = 0 → ∃ y, η y = x) → Function.Injective ζ →
  (∀ (r : ℕ) (y y' : D.V), 0 < r → r • y ∈ D.Λ → r • y' ∈ D.Λ →
    RiemannForm.IsLevelPairingValue X.f X.L N r (η y) (η y') (ζ (Multiplicative.ofAdd (D.ψ ((s * r) • y) y')) : Ωˣ)) →
  ∃ L' : X.A.Modules, Inv L' ∧ KEq X L' 1 ∧ Nrm X i (D.a : D.O) L' ∧ Ros X i L' ∧ Pos X L' ∧
    (∀ (g' : ℕ) (Y : AbS Ω g') (φ : Hom Y X), SameCl Y (tp (pb (Hom.m φ) L') s) (pb (Hom.m φ) N)) ∧
    ∃ ζ' : Multiplicative RatModInt →* Ωˣ, Function.Injective ζ' ∧ ∀ (r : ℕ) (y y' : D.V), 0 < r →
      r • y ∈ D.Λ → r • y' ∈ D.Λ → RiemannForm.IsLevelPairingValue X.f X.L L' r (η y) (η y')
        (ζ' (Multiplicative.ofAdd (D.ψ ((1 * r) • y) y')) : Ωˣ)

end LevelGroupActionPolarization
end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS ClCalc)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (PolPull)

variable {k : Type} [Field k] [NumberField k]

theorem psi_move (D : Dat k) (a : ℕ) (x y : D.V) : D.ψ x (a • y) = D.ψ (a • x) y := by
  rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply]

theorem g_rat (D : Dat k) (δ : D.G) (q : ℚ) (y : D.V) : δ • (q • y) = q • δ • y :=
  map_rat_smul (DistribSMul.toAddMonoidHom D.V δ) q y

end LevelGroupActionPolarization
end SG

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS ClCalc RatModInt)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (PolPull)

theorem sim_calc {k : Type} [Field k] [NumberField k] (D : Dat k) (δ : D.G) (c : ℚ) (u : RatModInt ≃+ RatModInt)
    (hu : ∀ y y', D.ψ (δ • y) (δ • y') = u (D.ψ (c • y) y')) (hc : 0 < c) (n r : ℕ) (y y' : D.V) :
    D.ψ ((1 * r) • ((c.den * n) • δ • y)) ((c.den * n) • δ • y') =
      u (D.ψ ((c.num.toNat * c.den * n ^ 2 * r) • y) y') := by
  rw [one_mul, smul_smul, ← g_nsmul, ← g_nsmul, hu, psi_move]
  congr 2
  have hnum : 0 ≤ c.num := (Rat.num_pos.2 hc).le
  have hS : ((c.num.toNat : ℕ) : ℚ) = (c.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum
  have hcq : c * (c.den : ℚ) = c.num := Rat.mul_den_eq_num c
  simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 2
  push_cast
  rw [hS]
  linear_combination ((c.den : ℚ) * (n : ℚ) ^ 2 * (r : ℚ)) * hcq

end LevelGroupActionPolarization
end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS ClCalc RatModInt spm)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (PolPull app_id app_nsmul)

theorem pol_of (hCl : ClCalc) (h1 : PolPull) (h2 : PolRoot) : Pol := by
  intro k _ _ D Ω _ _ _ s p δ m X' i' φ ψ n η' hm hn hOL hψφ hφψ hlin hker hsur hrel
  obtain ⟨c, u, hc, hu⟩ := D.G_sim δ
  have hqpos : 0 < c.den := c.den_pos
  have hnum : 0 < c.num := Rat.num_pos.2 hc
  have hKpos : 0 < m * c.den := Nat.mul_pos hm hqpos
  have hn'pos : 0 < m * c.den * n := Nat.mul_pos hKpos hn
  have e1 : Hom.comp ((m * c.den) • ψ) φ = (m * c.den * n) • Hom.id p.X := by
    rw [comp_nsmul_left, hψφ, smul_smul]
  have e2 : Hom.comp φ ((m * c.den) • ψ) = (m * c.den * n) • Hom.id X' := by
    rw [comp_nsmul_right, hφψ, smul_smul]
  obtain ⟨hRos, hPos, hSame1, hpair⟩ :=
    h1 Ω D.g p.X X' D.O p.i i' φ ((m * c.den) • ψ) (m * c.den * n) p.L hn'pos hOL e1 e2 p.inv p.ros p.pos
  have hψη : ∀ y, Hom.app ((m * c.den) • ψ) (spm (algebraMap Ω Ω)) (η' y) =
      p.μ.η ((c.den * n) • δ • y) := by
    intro y
    have hy : η' y = η' (m • ((m : ℚ)⁻¹ • y)) := by rw [nsmul_inv D m hm]
    rw [hy, ← hrel, ← Hom.comp_app, e1, app_nsmul, app_id, ← map_nsmul, g_rat]
    congr 1
    rw [show m * c.den * n = c.den * n * m by ring, ← smul_smul, nsmul_inv D m hm]
  have tors : ∀ (r : ℕ) y, r • y ∈ D.Λ → r • η' y = 0 := fun r y hy => by
    rw [← map_nsmul, (hker _).2 hy]
  have memΛ : ∀ (r : ℕ) y, r • y ∈ D.Λ → r • ((c.den * n) • δ • y) ∈ D.Λ := fun r y hy => by
    rw [← p.μ.ker, map_nsmul, ← hψη, ← map_nsmul, tors r y hy, map_zero]
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  let ζ' : Multiplicative RatModInt →* Ωˣ := ζ.comp (AddEquiv.toMultiplicative u).toMonoidHom
  have hζ' : Function.Injective ζ' := hζ.comp (AddEquiv.toMultiplicative u).injective
  have hSpos : 0 < c.num.toNat * c.den * n ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (Int.lt_toNat.2 hnum) hqpos) (pow_pos hn 2)
  have hwN : ∀ (r : ℕ) (y y' : D.V), 0 < r → r • y ∈ D.Λ → r • y' ∈ D.Λ →
      RiemannForm.IsLevelPairingValue X'.f X'.L (pb (Hom.m ((m * c.den) • ψ)) p.L) r (η' y) (η' y')
        (ζ' (Multiplicative.ofAdd (D.ψ ((c.num.toNat * c.den * n ^ 2 * r) • y) y')) : Ωˣ) := by
    intro r y y' hr hy hy'
    apply hpair r _ _ _ hr (tors r y hy) (tors r y' hy')
    rw [hψη, hψη]
    have hv : (ζ' (Multiplicative.ofAdd (D.ψ ((c.num.toNat * c.den * n ^ 2 * r) • y) y')) : Ωˣ) =
        ζ (Multiplicative.ofAdd (D.ψ ((1 * r) • ((c.den * n) • δ • y)) ((c.den * n) • δ • y'))) := by
      rw [sim_calc D δ c u hu hc n r y y']; rfl
    rw [hv]
    exact hw r _ _ hr (memΛ r y hy) (memΛ r y' hy')
  obtain ⟨L', hinv', hK1, hnrm, hros', hpos', hsame2, ζ'', hζ'', hw''⟩ :=
    h2 k D Ω X' i' _ η' _ ζ' hSpos (Cl.invertible_pullback _ p.inv) hRos hPos hlin hker hsur hζ' hwN
  refine ⟨L', (m * c.den * n) ^ 2, c.num.toNat * c.den * n ^ 2, hinv', hK1, hnrm, hros', hpos',
    pow_pos hn'pos 2, hSpos, ?_, ζ'', hζ'', hw''⟩
  exact (hCl Ω D.g D.g p.X p.X).1.trans (x := ⟨_, Cl.invertible_tensorPower (Cl.invertible_pullback _ hinv') _⟩)
    (y := ⟨_, Cl.invertible_pullback _ (Cl.invertible_pullback _ p.inv)⟩) (z := ⟨_, Cl.invertible_tensorPower p.inv _⟩) (hsame2 D.g p.X φ) hSame1

end LevelGroupActionPolarization
end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Inv RatModInt)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization

def WeilPairingPolarisationKernel : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (X : AbS Ω D.g) (M : X.A.Modules) (η : D.V →+ X.P Ω) (t : ℕ) (ζ : Multiplicative RatModInt →* Ωˣ),
  0 < t → Inv M → (∀ y, η y = 0 ↔ y ∈ D.Λ) → (∀ (x : X.P Ω) (N : ℕ), 0 < N → N • x = 0 → ∃ y, η y = x) →
  Function.Injective ζ →
  (∀ (r : ℕ) (y y' : D.V), 0 < r → r • y ∈ D.Λ → r • y' ∈ D.Λ →
    RiemannForm.IsLevelPairingValue X.f X.L M r (η y) (η y') (ζ (Multiplicative.ofAdd (D.ψ ((t * r) • y) y')) : Ωˣ)) →
  ∀ x : X.P Ω, MemPolarisationKernel X M x ↔ t • x = 0




end LevelGroupActionPolarization
end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS ClCalc Root Ros RosatiCalculus tp)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (PairCl PairDesc PullbackTensorPower)

theorem polRoot_of (hCl : ClCalc) (hRoot : Root) (hRos : RosatiCalculus) (hK : WeilPairingPolarisationKernel) (hPC : PairCl)
    (hPD : PairDesc) (hPT : PullbackTensorPower) : PolRoot := by
  intro k _ _ D Ω _ _ _ X i N η s ζ hs hN hRosN hPosN hlin hker hsur hζ hw
  have hC := hCl Ω D.g D.g X X
  have hKN := hK k D Ω X N η s ζ hs hN hker hsur hζ hw
  obtain ⟨M₀, hM₀, hNM₀⟩ := (hRoot Ω D.g X).1 N s hN hs (fun x hx => (hKN x).2 hx)
  have hRC := hRos Ω D.g X D.O i
  have hRosM₀ : Ros X i M₀ := (hRC.2.1 M₀ s hM₀ hs).1 (hRC.1 N _ hN (Cl.invertible_tensorPower hM₀ s) hNM₀ hRosN)
  obtain ⟨M', hM', hM₀M', hnrm⟩ :=
    (hRC.2.2.2.2 (D.a : D.O) D.t₀ D.a.2 D.odd D.a_tr).2.2 M₀ hM₀ hRosM₀
  have hRosM' := hRC.1 M₀ M' hM₀ hM' hM₀M' hRosM₀
  have hNM' : SameCl X N (tp M' s) := hC.1.trans (x := ⟨N, hN⟩) (y := ⟨_, Cl.invertible_tensorPower hM₀ s⟩)
    (z := ⟨_, Cl.invertible_tensorPower hM' s⟩) hNM₀ ((hC.2.2.2.1 M₀ M' s hM₀ hM' hs).2 hM₀M')
  have hw' : ∀ (r : ℕ) (y y' : D.V), 0 < r → r • y ∈ D.Λ → r • y' ∈ D.Λ →
      RiemannForm.IsLevelPairingValue X.f X.L M' r (η y) (η y')
        (ζ (Multiplicative.ofAdd (D.ψ ((1 * r) • y) y')) : Ωˣ) := by
    intro r y y' hr hy hy'
    have e1 : s • η ((s : ℚ)⁻¹ • y) = η y := by rw [← map_nsmul, nsmul_inv D s hs]
    have e2 : s • η ((s : ℚ)⁻¹ • y') = η y' := by rw [← map_nsmul, nsmul_inv D s hs]
    have m1 : (r * s) • ((s : ℚ)⁻¹ • y) ∈ D.Λ := by rw [← smul_smul, nsmul_inv D s hs]; exact hy
    have m2 : (r * s) • ((s : ℚ)⁻¹ • y') ∈ D.Λ := by rw [← smul_smul, nsmul_inv D s hs]; exact hy'
    have hv : D.ψ ((s * (r * s)) • ((s : ℚ)⁻¹ • y)) ((s : ℚ)⁻¹ • y') = D.ψ ((1 * r) • y) y' := by
      rw [show s * (r * s) = s * r * s by ring, ← smul_smul (s * r) s, nsmul_inv D s hs, ← smul_smul,
        ← psi_move, nsmul_inv D s hs, one_mul]
    rw [← e1, ← e2, ← hv]
    exact hPD Ω D.g X M' r s _ _ _ hM' hr hs (by rw [← map_nsmul, (hker _).2 m1])
      (by rw [← map_nsmul, (hker _).2 m2]) (hPC Ω D.g X N (tp M' s) (r * s) _ _ _ hN (Cl.invertible_tensorPower hM' s) hNM' (Nat.mul_pos hr hs)
        (by rw [← map_nsmul, (hker _).2 m1]) (by rw [← map_nsmul, (hker _).2 m2])
        (hw _ _ _ (Nat.mul_pos hr hs) m1 m2))
  have hKEq1 := (hRoot Ω D.g X).2.1 M' 1 hM' one_pos (hK k D Ω X M' η 1 ζ one_pos hM' hker hsur hζ hw')
  have hKEqN := (hRoot Ω D.g X).2.1 N s hN hs hKN
  have hPos' := ((hRoot Ω D.g X).2.2 N M' s s hN hM' hs hs hKEqN hNM').1 hPosN
  refine ⟨M', hM', hKEq1, hnrm, hRosM', hPos', fun g' Y φ => ?_, ζ, hζ, hw'⟩
  have hY := hCl Ω g' g' Y Y
  have h6 : SameCl Y (pb (Hom.m φ) (tp M' s)) (pb (Hom.m φ) N) :=
    (hCl Ω g' D.g Y X).2.2.2.2.2.1 φ _ _ (Cl.invertible_tensorPower hM' s) hN
      (hC.1.symm (x := ⟨N, hN⟩) (y := ⟨_, Cl.invertible_tensorPower hM' s⟩) hNM')
  obtain ⟨e⟩ := hPT _ _ (Hom.m φ) M' s hM'
  have h7 : SameCl Y (tp (pb (Hom.m φ) M') s) (pb (Hom.m φ) (tp M' s)) :=
    hY.2.1 _ _ (Cl.invertible_tensorPower (Cl.invertible_pullback _ hM') s) (Cl.invertible_pullback _ (Cl.invertible_tensorPower hM' s)) (Cl.locIso_of_iso Y.f ⟨e.symm⟩)
  exact hY.1.trans (x := ⟨_, Cl.invertible_tensorPower (Cl.invertible_pullback _ hM') s⟩) (y := ⟨_, Cl.invertible_pullback _ (Cl.invertible_tensorPower hM' s)⟩)
    (z := ⟨_, Cl.invertible_pullback _ hN⟩) h7 h6

end LevelGroupActionPolarization
end SG

end
end
section
open CategoryTheory AlgebraicGeometry GoodReductionJacobian NumberField
open RelativeGroupLaw.AlgPoints (toPoint ofPoint)
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Inv RatModInt)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization

theorem inK_iff_of_weilPairing_torsion {k : Type} [Field k] [NumberField k] (D : Dat k) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] (X : AbS Ω D.g) (M : X.A.Modules) (η : D.V →+ X.P Ω) (t : ℕ) (ζ : Multiplicative RatModInt →* Ωˣ)
    (ht : 0 < t) (hM : Inv M) (hker : ∀ y, η y = 0 ↔ y ∈ D.Λ)
    (hsur : ∀ (x : X.P Ω) (N : ℕ), 0 < N → N • x = 0 → ∃ y, η y = x) (hζ : Function.Injective ζ)
    (hw : ∀ (r : ℕ) (y y' : D.V), 0 < r → r • y ∈ D.Λ → r • y' ∈ D.Λ →
      RiemannForm.IsLevelPairingValue X.f X.L M r (η y) (η y') (ζ (Multiplicative.ofAdd (D.ψ ((t * r) • y) y')) : Ωˣ))
    (n : ℕ) (y : D.V) (hn : 0 < n) (hny : n • y ∈ D.Λ) : MemPolarisationKernel X M (η y) ↔ t • y ∈ D.Λ := by
  have htr : ∀ (n : ℕ) (z : X.P Ω), n • z = 0 → n • (ofPoint z : X.L.AlgPoints X.comm Ω) = 0 :=
    fun n z hz => RelativeGroupLaw.AlgPoints.toPoint_injective (by
      rw [RelativeGroupLaw.AlgPoints.toPoint_nsmul]; exact hz)
  have hζ1 : ∀ a : RatModInt, (ζ (Multiplicative.ofAdd a) : Ω) = 1 → a = 0 := fun a h => by
    have h1 : ζ (Multiplicative.ofAdd a) = 1 := Units.ext h
    have h2 := hζ (h1.trans (map_one ζ).symm)
    exact Multiplicative.ofAdd.injective (h2.trans ofAdd_zero.symm)
  have hN : 0 < t * n := Nat.mul_pos ht hn
  have hN' : ((t * n : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hNy : (t * n) • y ∈ D.Λ := by rw [← smul_smul]; exact nsmul_mem hny t
  have hxN : (t * n) • (ofPoint (η y) : X.L.AlgPoints X.comm Ω) = 0 :=
    htr _ _ (by rw [← map_nsmul, (hker _).2 hNy])
  have key := RiemannForm.forall_isLevelPairingValue_one_iff_nonempty_pullback_translation_iso Ω X.f X.L X.comm
    X.bundle M hM D.g X.dim (t * n) hN' _ hxN
  have mk := Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed Ω X.f X.L X.comm M hM
    (ofPoint (η y))
  refine mk.trans (key.symm.trans ⟨fun h => (D.perf (t • y)).2 fun z hz => ?_, fun hty P hP => ?_⟩)
  · have hy' : (t * n) • (((t * n : ℕ) : ℚ)⁻¹ • z) = z := nsmul_inv D _ hN z
    have hP : (t * n) • (ofPoint (η (((t * n : ℕ) : ℚ)⁻¹ • z)) : X.L.AlgPoints X.comm Ω) = 0 :=
      htr _ _ (by rw [← map_nsmul, hy', (hker _).2 hz])
    have h1 := h _ hP
    have h2 := hw (t * n) y _ hN hNy (by rw [hy']; exact hz)
    have h3 := RiemannForm.mul_eq_one_of_isLevelPairingValue_of_isLevelPairingValue_swap Ω X.f X.L X.comm X.bundle
      M hM (t * n) hN' _ _ hxN hP _ _ h2 h1
    rw [mul_one] at h3
    have h4 := hζ1 _ h3
    rw [← hy', psi_move, smul_smul, mul_comm]
    exact h4
  · have hPt : (t * n) • (show X.P Ω from toPoint P) = 0 := by
      have := congrArg toPoint hP
      rw [RelativeGroupLaw.AlgPoints.toPoint_nsmul] at this
      exact this
    obtain ⟨y', hy'⟩ := hsur (show X.P Ω from toPoint P) (t * n) hN hPt
    have hNy' : (t * n) • y' ∈ D.Λ := (hker _).1 (by rw [map_nsmul, hy']; exact hPt)
    have h2 := hw (t * n) y' y hN hNy' hNy
    have hv : D.ψ ((t * (t * n)) • y') y = 0 := by
      rw [← smul_smul, ← psi_move]; exact (D.perf _).1 hNy' _ hty
    rw [hv, ofAdd_zero, map_one, Units.val_one] at h2
    have hP' : P = ofPoint (η y') := by rw [hy']; rfl
    rw [hP']; exact h2

end LevelGroupActionPolarization
end SG

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CategoryTheory AlgebraicGeometry GoodReductionJacobian NumberField
open RelativeGroupLaw.AlgPoints (toPoint ofPoint)
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization

theorem weilPairingPolarisationKernel_holds : WeilPairingPolarisationKernel := by
  intro k _ _ D Ω _ _ _ X M η t ζ ht hM hker hsur hζ hw x
  have hT := inK_iff_of_weilPairing_torsion D X M η t ζ ht hM hker hsur hζ hw
  have mk := fun z : X.P Ω =>
    Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed Ω X.f X.L X.comm M hM (ofPoint z)
  have hfin := RiemannForm.finite_setOf_nonempty_pullback_translation_iso_of_finite_torsion Ω X.f X.L X.comm
    X.bundle M hM D.g X.dim 2 (by norm_num) (((RosatiCalculusLemmas.fin_tors (X := X) t ht).image ofPoint).subset ?_)
  swap
  · rintro Q ⟨⟨m, hm⟩, hQ⟩
    have hz : (2 ^ m) • (show X.P Ω from toPoint Q) = 0 := by
      have := congrArg toPoint hm
      rw [RelativeGroupLaw.AlgPoints.toPoint_nsmul] at this
      exact this
    obtain ⟨y, hy⟩ := hsur _ (2 ^ m) (by positivity) hz
    have h2y : (2 ^ m) • y ∈ D.Λ := (hker _).1 (by rw [map_nsmul, hy]; exact hz)
    have hK : MemPolarisationKernel X M (η y) := (mk (η y)).2 (by rw [hy]; exact hQ)
    have hty := (hT _ y (by positivity) h2y).1 hK
    refine ⟨toPoint Q, ?_, rfl⟩
    show t • (show X.P Ω from toPoint Q) = 0
    rw [← hy, ← map_nsmul, (hker _).2 hty]
  constructor
  · intro hx
    have hall : ∀ m : ℕ, ofPoint (m • x) ∈ {Q : X.L.AlgPoints X.comm Ω |
        Nonempty ((Scheme.Modules.pullback (RiemannForm.translation X.f X.L (toPoint Q))).obj M ≅ M)} :=
      fun m => (mk (m • x)).1 ((Cl.inK_iff_pairing_eq_zero hM (m • x)).2 fun T ψ y => by
        rw [map_nsmul, Cl.bil_nsmul_right, (Cl.inK_iff_pairing_eq_zero hM x).1 hx T ψ y, smul_zero])
    obtain ⟨a, b, hab, heq⟩ := hfin.exists_lt_map_eq_of_forall_mem hall
    have heq' : a • x = b • x := RelativeGroupLaw.AlgPoints.ofPoint_injective heq
    have h0 : (b - a) • x = 0 := by
      have h1 : (b - a) • x + a • x = a • x := by rw [← add_nsmul, Nat.sub_add_cancel hab.le, heq']
      simpa using h1
    obtain ⟨y, rfl⟩ := hsur x (b - a) (by omega) h0
    have hy : (b - a) • y ∈ D.Λ := (hker _).1 (by rw [map_nsmul]; exact h0)
    rw [← map_nsmul, (hker _).2 ((hT _ y (by omega) hy).1 hx)]
  · intro htx
    obtain ⟨y, rfl⟩ := hsur x t ht htx
    have hty : t • y ∈ D.Λ := (hker _).1 (by rw [map_nsmul]; exact htx)
    exact (hT t y ht hty).2 hty

end LevelGroupActionPolarization
end SG

end
end
section
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbelianSchemeBaseChangeExists ClCalc clCalc_of_bcEx root_holds₃ rosatiCalculus_of_clCalc)

theorem Act_of (bc : AbelianSchemeBaseChangeExists) (hQ : LevelGroupActionPolarization.Quot) (hR : LevelGroupActionPolarization.RosatiPullbackIsogeny) (hPo : LevelGroupActionPolarization.PullPos)
    (hPa : LevelGroupActionPolarization.PullPair) : SG.Act :=
  Act_of_quot_pol hQ (LevelGroupActionPolarization.pol_of (clCalc_of_bcEx bc) (LevelGroupActionPolarization.polPull_of (clCalc_of_bcEx bc) hR hPo hPa)
    (LevelGroupActionPolarization.polRoot_of (clCalc_of_bcEx bc) root_holds₃ (rosatiCalculus_of_clCalc (clCalc_of_bcEx bc)) LevelGroupActionPolarization.weilPairingPolarisationKernel_holds LevelGroupActionPolarization.pairCl_holds
      LevelGroupActionPolarization.pairDesc_holds LevelGroupActionPolarization.pullbackTensorPower_holds))

end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS bcEx_holds)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (Quot)
variable {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}



end LevelGroupActionPolarization

theorem act_holds₂ : Act :=
  Act_of bcEx_holds LevelGroupActionPolarization.quot_holds LevelGroupActionPolarization.rosatiPullbackIsogeny_holds LevelGroupActionPolarization.pullPos_holds LevelGroupActionPolarization.pullPair_holds

end SG

end
end
end MiddleDegreeVanishing
end
end
