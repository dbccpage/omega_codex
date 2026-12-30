import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.RiemannRochGenus
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.PicardTorsion

noncomputable section

namespace PadicSections
namespace G

open B B.UnivA B.UnivB B.UnivC

theorem isGenus_of_ringEquiv₂ {K F K' F' : Type} [Field K] [Field F] [Algebra K F]
    [Field K'] [Field F'] [Algebra K' F'] (eK : K ≃+* K') (eF : F ≃+* F')
    (h : ∀ c, eF (algebraMap K F c) = algebraMap K' F' (eK c)) {g : ℤ}
    (hg : IsGenus K F g) : IsGenus K' F' g := by
  have hc : ∀ (D : HDiv K F) (r : K) (m : LSp D),
      lequiv eK eF h D (r • m) = eK r • lequiv eK eF h D m :=
    fun D r m => Subtype.ext (ringEquiv_map_smul_of_algebraMap_comm eK eF h r (m : F))
  have hsurj : ∀ D' : HDiv K' F', ∃ D : HDiv K F, D.mapDomain (pmap eK eF h) = D' := by
    intro D'
    obtain ⟨g', hg'⟩ := (pmap_surj eK eF h).hasRightInverse
    refine ⟨D'.mapDomain g', ?_⟩
    rw [← Finsupp.mapDomain_comp]
    have : pmap eK eF h ∘ g' = id := funext hg'
    rw [this, Finsupp.mapDomain_id]
  refine ⟨fun D' => ?_, ?_⟩
  · obtain ⟨D, rfl⟩ := hsurj D'
    obtain ⟨hfin, hle⟩ := hg.1 D
    have := hfin
    refine ⟨finite_semi eK (lequiv eK eF h D) (hc D), ?_⟩
    rw [deg_map eK eF h, ← finrank_semi eK (lequiv eK eF h D) (hc D)]
    exact hle
  · obtain ⟨D, hD⟩ := hg.2
    refine ⟨D.mapDomain (pmap eK eF h), ?_⟩
    rw [deg_map eK eF h, ← finrank_semi eK (lequiv eK eF h D) (hc D)]
    exact hD

variable {k L X Y : Type} [Field k] [Field L] [Algebra k L] [Field X] [Field Y] [Algebra L X]
  [Algebra L Y]

theorem isGenus_iff_of_algEquiv (e : X ≃ₐ[L] Y) (g : ℤ) :
    @IsGenus k X _ _ (RingHom.toAlgebra ((algebraMap L X).comp (algebraMap k L))) g ↔
      @IsGenus k Y _ _ (RingHom.toAlgebra ((algebraMap L Y).comp (algebraMap k L))) g := by
  letI := RingHom.toAlgebra ((algebraMap L X).comp (algebraMap k L))
  letI := RingHom.toAlgebra ((algebraMap L Y).comp (algebraMap k L))
  exact ⟨isGenus_of_ringEquiv₂ (RingEquiv.refl k) e.toRingEquiv (fun c => e.commutes (algebraMap k L c)),
    isGenus_of_ringEquiv₂ (RingEquiv.refl k) e.symm.toRingEquiv
      (fun c => e.symm.commutes (algebraMap k L c))⟩

theorem card_pic0Tors_eq_of_algEquiv (e : X ≃ₐ[L] Y) (n : ℕ) :
    Nat.card (@Pic0Tors k X _ _ (RingHom.toAlgebra ((algebraMap L X).comp (algebraMap k L))) n) =
      Nat.card (@Pic0Tors k Y _ _ (RingHom.toAlgebra ((algebraMap L Y).comp (algebraMap k L))) n) := by
  letI := RingHom.toAlgebra ((algebraMap L X).comp (algebraMap k L))
  letI := RingHom.toAlgebra ((algebraMap L Y).comp (algebraMap k L))
  exact card_pic0Tors_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv (fun c => e.commutes (algebraMap k L c)) n

end G
end PadicSections

end
