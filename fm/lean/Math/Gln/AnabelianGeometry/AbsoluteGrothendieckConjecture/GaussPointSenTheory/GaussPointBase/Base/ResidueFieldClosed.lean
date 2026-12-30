import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.CompletedUnramifiedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.GaloisPreliminaries

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem exists_norm_aeval_lt_one_of_monic {Cp : Type} [NontriviallyNormedField Cp] (io : ℂ_[p] →+* Cp)
    (hio : ∀ x, ‖io x‖ = ‖x‖) (P : Polynomial ((completedMaxUnramified p).map io)) (hm : P.Monic)
    (hd : 0 < P.natDegree) (hc : ∀ i, ‖(P.coeff i : Cp)‖ ≤ 1) :
    ∃ x ∈ (completedMaxUnramified p).map io, ‖x‖ ≤ 1 ∧ ‖Polynomial.aeval x P‖ < 1 := by
  let φ : completedMaxUnramified p →+* (completedMaxUnramified p).map io :=
    { toFun := fun x => ⟨io x, Subfield.mem_map.mpr ⟨x, x.2, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp }
  have hφ : Function.Bijective φ := by
    constructor
    · intro a b hab
      have h1 : io (a : ℂ_[p]) = io (b : ℂ_[p]) := congrArg Subtype.val hab
      exact Subtype.ext (io.injective h1)
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.mp hy
      exact ⟨⟨x, hx⟩, rfl⟩
  let e : completedMaxUnramified p ≃+* (completedMaxUnramified p).map io := RingEquiv.ofBijective φ hφ
  have he : ∀ z : completedMaxUnramified p, ((e z : (completedMaxUnramified p).map io) : Cp) = io (z : ℂ_[p]) := fun z => rfl
  let P0 : Polynomial (completedMaxUnramified p) := P.map (e.symm : (completedMaxUnramified p).map io →+* completedMaxUnramified p)
  have hP : P0.map (e : completedMaxUnramified p →+* (completedMaxUnramified p).map io) = P := by
    simp only [P0, Polynomial.map_map, ← RingEquiv.coe_ringHom_trans,
      RingEquiv.symm_trans_self]
    exact Polynomial.map_id
  have hP0m : P0.Monic := hm.map _
  have hP0d : 0 < P0.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective e.symm.injective]; exact hd
  have hP0c : ∀ i, ‖(P0.coeff i : ℂ_[p])‖ ≤ 1 := by
    intro i
    rw [← hio, ← he, Polynomial.coeff_map]
    simpa using hc i
  obtain ⟨x0, hx0K, hx0, hx0P⟩ := (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p).K'_res P0 hP0m hP0d hP0c
  refine ⟨io x0, Subfield.mem_map.mpr ⟨x0, hx0K, rfl⟩, by rw [hio]; exact hx0, ?_⟩
  have hcomp : (((completedMaxUnramified p).map io).subtype).comp (e : completedMaxUnramified p →+* (completedMaxUnramified p).map io) = io.comp (completedMaxUnramified p).subtype := by
    ext z; rfl
  have key : Polynomial.aeval (io x0) P = io (Polynomial.aeval x0 P0) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, ← hP, Polynomial.eval₂_map]
    congr 1
  rw [key, hio]
  exact hx0P

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
