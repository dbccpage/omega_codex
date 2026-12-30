import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.CompositumGalois
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.UnramifiedBaseChange

noncomputable section

namespace PadicSections
namespace G

open B

theorem mem_proLTower_of_unramified_galois {k K A : Type} [Field k] [Field K] [Algebra k K] [Field A] [Algebra K A]
    (l : ℕ) (S : Set (HPlace k K)) (E : IntermediateField K A) (hE : isUnramifiedGaloisLExtension₂ k K A l S E) :
    ∀ y ∈ E, y ∈ twT k K A l S := fun y hy =>
  (le_iSup (fun E : {E : IntermediateField K A // FiniteDimensional K E ∧ IsGalois K E ∧
      (∃ a : ℕ, Module.finrank K E = l ^ a) ∧ twUnramOff k K A S E} => E.1) ⟨E, hE⟩) hy

theorem mem_proLTower_going_up_general {k L K A : Type} [Field k] [Field L] [Field K] [Field A] [Algebra k L]
    [Algebra L A] [Algebra K A] [Algebra L K] [Algebra k K] (l : ℕ) (hl : l.Prime)
    (hLK : ∀ y : L, algebraMap K A (algebraMap L K y) = algebraMap L A y)
    (hkK : ∀ c : k, algebraMap k K c = algebraMap L K (algebraMap k L c))
    (S : Set (HPlace k L)) (SK : Set (HPlace k K))
    (hS : ∀ V : HPlace k K, (∃ V₀ ∈ S, V.1.comap (algebraMap L K) = V₀.1) → V ∈ SK)
    (F : IntermediateField L A) [FiniteDimensional L F] (hF : ∀ x : K, algebraMap K A x ∈ F)
    (hFs : ∀ y ∈ F, ∃ x : K, algebraMap K A x = y) (E : IntermediateField L A)
    (hE : isUnramifiedGaloisLExtension₂ k L A l S E) (hMu : twUnramOff k L A S (E ⊔ F)) :
    ∀ y ∈ E, y ∈ twT k K A l SK := by
  obtain ⟨hfd, hgal, ⟨a, ha⟩, _⟩ := hE
  have h := isGalois_compositum_finrank_dvd (K := K) E F hF hFs
  obtain ⟨h1, h2, h3⟩ := h
  rw [ha] at h3
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hl).1 h3
  have hgood : isUnramifiedGaloisLExtension₂ k K A l SK (compositumOverImage E F hF) :=
    ⟨h1, h2, ⟨b, hb⟩, unramifiedOff_base_change hLK hkK S SK hS (E ⊔ F) (compositumOverImage E F hF)
      (compositumOverImage_mem E F hF) hMu⟩
  intro y hy
  exact mem_proLTower_of_unramified_galois l SK _ hgood y ((compositumOverImage_mem E F hF y).2 ((le_sup_left : E ≤ E ⊔ F) hy))

end G
end PadicSections

end
