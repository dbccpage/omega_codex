import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.AuslanderBuchsbaum.FiniteFreeResolution
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RRegular2
open Module

variable {A : Type} [CommRing A] (S : Submonoid A) {B : Type} [CommRing B] [Algebra A B]
  [IsLocalization S B]

theorem isUnit_end_of_isLocalization (N : Type) [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N] (s : S) : IsUnit (algebraMap A (Module.End A N) s) := by
  rw [Module.End.isUnit_iff]
  have hu := IsLocalization.map_units B s
  have e : ∀ y : N, (algebraMap A (Module.End A N) s) y = (algebraMap A B s) • y := by
    intro y
    rw [Module.algebraMap_end_apply, algebraMap_smul]
  constructor
  · intro y z h
    rw [e, e] at h
    exact (hu.smul_left_cancel).mp h
  · intro y
    refine ⟨(hu.unit⁻¹ : Bˣ) • y, ?_⟩
    rw [e, Units.smul_def, smul_smul]
    simp

variable {S}

theorem finiteFreeResolution_of_isLocalizedModule (hinj : Function.Injective (algebraMap A B)) :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module A M] (M' : Type) [AddCommGroup M'] [Module A M']
    [Module B M'] [IsScalarTower A B M'] (f : M →ₗ[A] M') [IsLocalizedModule S f],
    HasFiniteFreeResolution₃ A M n → HasFiniteFreeResolution₃ B M' n
  | 0, M, _, _, M', _, _, _, _, f, _, h => by
    obtain ⟨_, _⟩ := HasFiniteFreeResolution₃.zero_iff.mp h
    refine HasFiniteFreeResolution₃.zero_iff.mpr ⟨Module.Finite.of_isLocalizedModule S f, ?_⟩
    exact Module.Free.of_basis (Basis.ofIsLocalizedModule B S f (Module.Free.chooseBasis A M))
  | n + 1, M, _, _, M', _, _, _, _, f, _, h => by
    classical
    obtain ⟨r, g, hg, hK⟩ := (HasFiniteFreeResolution₃.succ_iff n).mp h
    let v : Fin r → M' := fun i => f (g (Pi.single i 1))
    let g' : (Fin r → B) →ₗ[B] M' := Fintype.linearCombination B v
    have key : ∀ a : Fin r → A, g' (fun i => algebraMap A B (a i)) = f (g a) := by
      intro a
      simp only [g', Fintype.linearCombination_apply, v, algebraMap_smul]
      have ha : a = ∑ i, a i • (Pi.single i (1 : A) : Fin r → A) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [ha]
      simp only [map_sum, map_smul]
    have hg' : Function.Surjective g' := by
      intro m'
      obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj S f m'
      obtain ⟨a, rfl⟩ := hg m
      have hu := IsLocalization.map_units B s
      refine ⟨(hu.unit⁻¹ : Bˣ) • (fun i => algebraMap A B (a i)), ?_⟩
      rw [Units.smul_def, map_smul, key, ← hs, Submonoid.smul_def, ← algebraMap_smul B (s : A) m',
        smul_smul]
      simp
    let K := LinearMap.ker g
    let φ : K →ₗ[A] LinearMap.ker g' :=
      { toFun := fun k => ⟨fun i => algebraMap A B ((k : Fin r → A) i), by
          rw [LinearMap.mem_ker, key, LinearMap.mem_ker.mp k.2, map_zero]⟩
        map_add' := fun k l => by
          apply Subtype.ext; funext i; simp
        map_smul' := fun c k => by
          apply Subtype.ext; funext i
          simp [Algebra.smul_def] }
    have hloc : IsLocalizedModule S φ := by
      refine IsLocalizedModule.mk (isUnit_end_of_isLocalization (B := B) S _) ?_ ?_
      · rintro ⟨y, hy⟩
        obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset S
          (Finset.univ.image y)
        have hb' : ∀ i, ∃ a : A, algebraMap A B a = (b : A) • y i := fun i =>
          hb (y i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        choose a ha using hb'
        have hfa : f (g a) = 0 := by
          rw [← key]
          have : (fun i => algebraMap A B (a i)) = (b : A) • y := by
            funext i; rw [ha]; rfl
          rw [this, LinearMap.map_smul_of_tower, LinearMap.mem_ker.mp hy, smul_zero]
        obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := f)
          (show f (g a) = f 0 by rw [hfa, map_zero])
        have ht' : g ((t : A) • a) = 0 := by
          rw [map_smul]; simpa [Submonoid.smul_def] using ht
        refine ⟨(⟨(t : A) • a, LinearMap.mem_ker.mpr ht'⟩, t * b), ?_⟩
        apply Subtype.ext
        funext i
        show ((t * b : S) • y) i = algebraMap A B (((t : A) • a) i)
        rw [Pi.smul_apply, Submonoid.smul_def, Submonoid.coe_mul, Pi.smul_apply, smul_eq_mul,
          map_mul, ha i, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      · intro k l hkl
        refine ⟨1, ?_⟩
        rw [one_smul, one_smul]
        apply Subtype.ext
        funext i
        have := congrFun (congrArg Subtype.val hkl) i
        exact hinj this
    exact (HasFiniteFreeResolution₃.succ_iff n).mpr ⟨r, g', hg', finiteFreeResolution_of_isLocalizedModule hinj n K _ φ hK⟩

end ArtinAllFieldsProofs.RRegular2
