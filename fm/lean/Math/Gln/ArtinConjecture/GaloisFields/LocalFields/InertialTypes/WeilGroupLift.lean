import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.InertialTypes
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
set_option autoImplicit false
open scoped IntermediateField
noncomputable section
namespace ArtinGaloisProofs.galExt
open LocalCorrespondence

theorem conj_root {K E : Type} [Field K] [Field E] [Algebra K E] (g s : E ≃ₐ[K] E) (ξ : E) (N : ℕ) (hN : 0 < N)
    (h : ξ ^ N = 1) : g (s (g.symm ξ)) = s ξ := by
  haveI : NeZero N := ⟨hN.ne'⟩
  let u : rootsOfUnity N E := rootsOfUnity.mkOfPowEq ξ h
  have hu : ((u : Eˣ) : E) = ξ := by simp [u]
  have hpow : ∀ α : E ≃ₐ[K] E, ∃ m : ℤ, ∀ v : rootsOfUnity N E,
      α ((v : Eˣ) : E) = (((v ^ m : rootsOfUnity N E) : Eˣ) : E) := by
    intro α
    obtain ⟨m, hm⟩ := MonoidHom.map_cyclic (α.toRingEquiv.toMulEquiv.restrictRootsOfUnity N).toMonoidHom
    refine ⟨m, fun v => ?_⟩
    rw [← hm v]
    rfl
  obtain ⟨a, ha⟩ := hpow g
  obtain ⟨b, hb⟩ := hpow s
  obtain ⟨c, hc⟩ := hpow g.symm
  have e1 : g (g.symm ξ) = ξ := g.apply_symm_apply ξ
  rw [← hu, hc u, ha] at e1
  have e2 : (u ^ c) ^ a = u := Subtype.ext (Units.ext e1)
  have e3 : ((u ^ c) ^ b) ^ a = u ^ b := by
    rw [← zpow_mul, ← zpow_mul, show c * (b * a) = c * a * b by ring, zpow_mul, zpow_mul, e2]
  rw [← hu, hc u, hb (u ^ c), ha, hb u, e3]

theorem img_fin (x y : LF) (e : Ext x y) : ∃ C : IntermediateField x.K x.Kb, FiniteDimensional x.K C ∧
    ∀ a : y.K, e.b.symm (algebraMap y.K y.Kb a) ∈ C := by
  obtain ⟨pt, c, tp⟩ := LocalCorrespondence.dw4.2 y
  obtain ⟨ι', H⟩ := LocalCorrespondence.dw4.1 y pt c tp
  haveI : FiniteDimensional ℚ pt.k := pt.fd
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ pt.k
  let ι := e.b.symm.toRingHom.comp ι'
  let C : IntermediateField x.K x.Kb := x.K⟮ι α.1⟯
  have hCf : FiniteDimensional x.K C :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have hk : ∀ a : pt.k, ι a.1 ∈ C := by
    let φ : pt.k →ₐ[ℚ] x.Kb := (ι.comp pt.k.val.toRingHom).toRatAlgHom
    let S : IntermediateField ℚ pt.k := (C.restrictScalars ℚ).comap φ
    have hαS : α ∈ S := IntermediateField.mem_adjoin_simple_self x.K (ι α.1)
    have hle : ℚ⟮α⟯ ≤ S := IntermediateField.adjoin_simple_le_iff.2 hαS
    intro a
    have ha : a ∈ ℚ⟮α⟯ := by rw [hα]; exact IntermediateField.mem_top
    exact hle ha
  letI : Algebra x.K y.K := e.f.toAlgebra
  haveI : ContinuousSMul x.K y.K := continuousSMul_of_algebraMap _ _ e.cont
  let ι₀ : y.K →ₐ[x.K] x.Kb :=
    { e.b.symm.toRingHom.comp (algebraMap y.K y.Kb) with
      commutes' := fun r => by
        show e.b.symm (algebraMap y.K y.Kb (e.f r)) = algebraMap x.K x.Kb r
        rw [← e.comm, RingEquiv.symm_apply_apply] }
  let T : Submodule x.K y.K := C.toSubalgebra.toSubmodule.comap ι₀.toLinearMap
  let f : T →ₗ[x.K] C :=
    { toFun := fun a => ⟨ι₀ (a : y.K), a.2⟩
      map_add' := fun a b => Subtype.ext (map_add ι₀ (a : y.K) b)
      map_smul' := fun r a => Subtype.ext (ι₀.toLinearMap.map_smul r (a : y.K)) }
  have hfi : Function.Injective f := fun a b hab =>
    Subtype.ext (ι₀.toRingHom.injective (congrArg Subtype.val hab))
  haveI : FiniteDimensional x.K T := Module.Finite.of_injective f hfi
  have hT : IsClosed (T : Set y.K) := T.closed_of_finiteDimensional
  have hd : DenseRange (fun b : pt.k => c (algebraMap pt.k pt.K b)) :=
    (c.surjective.denseRange).comp (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap pt.k pt.v) tp.cont
  refine ⟨C, hCf, fun a => ?_⟩
  have : a ∈ T := hd.induction_on (p := fun a => a ∈ T) a hT fun b => by
    show e.b.symm (algebraMap y.K y.Kb (c (algebraMap pt.k pt.K b))) ∈ C
    rw [← H.alg b]
    exact hk b
  exact this

theorem exW (y : LF) (w' : y.W) (σ : y.Kb ≃ₐ[y.K] y.Kb) (hB : w'.1.1 = 1 → σ = 1)
    (h : ∀ (ζ : y.Kb) (m : ℕ), 0 < m → ζ ^ y.q ^ m = ζ → σ ζ = w'.1.1 ζ) :
    ∃ w'' : y.W, w''.1.1 = σ := by
  by_cases hS : ∃ φ : (y.Kb ≃ₐ[y.K] y.Kb) × Multiplicative ℤ, φ.2 = .ofAdd 1 ∧
      ∀ (ζ : y.Kb) (m : ℕ), 0 < m → ζ ^ y.q ^ m = ζ → φ.1 ζ = ζ ^ y.q
  · obtain ⟨φ, hφ1, hφ2⟩ := hS
    have hp : (φ.1 * (w'.1.1⁻¹ * σ), Multiplicative.ofAdd (1 : ℤ)) ∈ y.W :=
      Subgroup.subset_closure ⟨rfl, fun ζ m hm hζ => by
        show φ.1 (w'.1.1.symm (σ ζ)) = ζ ^ y.q
        rw [h ζ m hm hζ, AlgEquiv.symm_apply_apply]
        exact hφ2 ζ m hm hζ⟩
    have hφ : φ ∈ y.W := Subgroup.subset_closure ⟨hφ1, hφ2⟩
    refine ⟨w' * ((⟨φ, hφ⟩ : y.W)⁻¹ * ⟨_, hp⟩), ?_⟩
    show w'.1.1 * (φ.1⁻¹ * (φ.1 * (w'.1.1⁻¹ * σ))) = σ
    group
  · push_neg at hS
    have h0 : w'.1 = 1 := by
      have he : {w : (y.Kb ≃ₐ[y.K] y.Kb) × Multiplicative ℤ | w.2 = .ofAdd 1 ∧ ∀ (ζ : y.Kb) (m : ℕ), 0 < m →
          ζ ^ y.q ^ m = ζ → w.1 ζ = ζ ^ y.q} = ∅ := by
        ext φ
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        obtain ⟨ζ, m, hm, hζ, hne⟩ := hS φ h1
        exact hne (h2 ζ m hm hζ)
      have hw : ∀ v, v ∈ y.W → v = 1 := by
        intro v hv
        unfold LocalCorrespondence.LF.W at hv
        rw [he, Subgroup.closure_empty] at hv
        exact hv
      exact hw w'.1 w'.2
    have hs := hB (by rw [h0]; rfl)
    exact ⟨1, by rw [hs]; rfl⟩

end ArtinGaloisProofs.galExt
