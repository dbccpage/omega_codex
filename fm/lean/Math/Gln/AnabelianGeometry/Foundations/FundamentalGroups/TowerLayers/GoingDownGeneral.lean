import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.NormalClosureUnramified
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.NormalClosureGalois
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.GoingUpGeneral

noncomputable section

namespace PadicSections
namespace G

open B

theorem mem_proLTower_going_down_general {k L K A : Type} [Field k] [Field L] [Field K] [Field A] [Algebra k L]
    [Algebra L A] [Algebra K A] [Algebra L K] [Algebra k K] [IsAlgClosed A]
    [Algebra.IsAlgebraic L A] (l : ℕ) (hl : l.Prime)
    (hLK : ∀ y : L, algebraMap K A (algebraMap L K y) = algebraMap L A y)
    (hkK : ∀ c : k, algebraMap k K c = algebraMap L K (algebraMap k L c))
    (S : Set (HPlace k L)) (SK : Set (HPlace k K))
    (hSK : ∀ V ∈ SK, ∃ V₀ ∈ S, V.1.comap (algebraMap L K) = V₀.1)
    (F : IntermediateField L A) [FiniteDimensional L F] (hF : ∀ x : K, algebraMap K A x ∈ F)
    (hFs : ∀ y ∈ F, ∃ x : K, algebraMap K A x = y)
    (T : IntermediateField L A) [IsGalois L T] (hFT : F ≤ T)
    (hTfix : ∀ C : IntermediateField L A, C ≤ T → FiniteDimensional L C →
      ∃ b : ℕ, ∀ ρ : A ≃ₐ[L] A, ∀ x ∈ C, (ρ ^ (l ^ b)) x = x)
    (hTunr : ∀ C : IntermediateField L A, C ≤ T → FiniteDimensional L C → twUnramOff k L A S C)
    (E : IntermediateField K A) (hE : isUnramifiedGaloisLExtension₂ k K A l SK E) :
    ∀ y ∈ E, y ∈ twT k L A l S := by
  have : IsAlgClosure L A := ⟨inferInstance, inferInstance⟩
  obtain ⟨hfd, hgal, ⟨a, ha⟩, hu⟩ := hE
  have := hfd
  have := hgal
  have : Algebra.IsSeparable L F := Algebra.IsSeparable.of_algHom _ _ (IntermediateField.inclusion hFT)
  obtain ⟨hELf, hELs⟩ := finite_separable_restrictScalarsField E hLK F hF hFs
  have := hELf
  have := hELs
  obtain ⟨hMf, hMg⟩ := finite_isGalois_normalClosure (restrictScalarsIntermediateField E hLK)
  have := hMf
  have := hMg
  let C := IntermediateField.normalClosure L F A
  have hCT : C ≤ T := IntermediateField.normalClosure_le_iff_of_normal.2 hFT
  have hFE : F ≤ restrictScalarsIntermediateField E hLK := by
    intro y hy
    obtain ⟨x, rfl⟩ := hFs y hy
    exact E.algebraMap_mem x
  have hCM : C ≤ IntermediateField.normalClosure L (restrictScalarsIntermediateField E hLK) A :=
    IntermediateField.normalClosure_mono F (restrictScalarsIntermediateField E hLK) hFE
  have hFC : ∀ σ : A ≃ₐ[L] A, ∀ x ∈ F, σ x ∈ C := by
    intro σ x hx
    have : F.map (σ : A →ₐ[L] A) ≤ C := by
      show F.map (σ : A →ₐ[L] A) ≤ IntermediateField.normalClosure L F A
      rw [IntermediateField.normalClosure_def'']
      exact le_iSup (fun f : A ≃ₐ[L] A => F.map (f : A →ₐ[L] A)) σ
    exact this ⟨x, hx, rfl⟩
  obtain ⟨n, hn⟩ := card_aut_normalClosure_eq_prime_pow l hl hLK F hF E a ha C hFC (hTfix C hCT inferInstance)
  have hMu := unramifiedOff_normalClosure hLK hkK S SK hSK F hF E hu C hFC hCM (hTunr C hCT inferInstance)
  have hgood : isUnramifiedGaloisLExtension₂ k L A l S (IntermediateField.normalClosure L (restrictScalarsIntermediateField E hLK) A) :=
    ⟨hMf, hMg, ⟨n, by rw [← IsGalois.card_aut_eq_finrank]; exact hn⟩, hMu⟩
  intro y hy
  exact mem_proLTower_of_unramified_galois l S _ hgood y (IntermediateField.le_normalClosure (restrictScalarsIntermediateField E hLK) hy)

end G
end PadicSections

end
