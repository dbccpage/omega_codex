import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.TowerTransport.Unramified

noncomputable section

namespace PadicSections
namespace G
namespace SemilinearEndPreservesTower

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem mem_of_fam {l : ℕ} (hl : l.Prime) (S : Set (HPlace k L)) (m : L ≃+* L) (g : A →+* A)
    (hg : ∀ y : L, g (algebraMap L A y) = algebraMap L A (m y))
    (hk : ∀ c : k, ∃ c' : k, m (algebraMap k L c) = algebraMap k L c')
    (hS : ∀ V ∈ S, ∃ V' ∈ S, V'.1 = V.1.comap m.symm.toRingHom)
    (E : IntermediateField L A) (hE : FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E) :
    ∀ x ∈ E, g x ∈ twT k L A l S := by
  obtain ⟨_, hgal, ⟨a, ha⟩, hun⟩ := hE
  let E' : IntermediateField L A := (E.toSubfield.map g).toIntermediateField (fun y =>
    Subfield.mem_map.2 ⟨algebraMap L A (m.symm y), E.algebraMap_mem _, by
      rw [hg, m.apply_symm_apply]⟩)
  have memE' : ∀ z : A, z ∈ E' ↔ ∃ x ∈ E, g x = z := fun z => Subfield.mem_map
  let f : E →+* E' := (g.comp (algebraMap E A)).codRestrict E' (fun x => (memE' _).2 ⟨x, x.2, rfl⟩)
  have hf : Function.Bijective f := by
    refine ⟨f.injective, ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := (memE' y).1 hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let h : E ≃+* E' := RingEquiv.ofBijective f hf
  have hh : ∀ y : L, h (algebraMap L E y) = algebraMap L E' (m y) := by
    intro y
    apply Subtype.ext
    exact hg y
  have hc : (algebraMap L E').comp m.toRingHom = h.toRingHom.comp (algebraMap L E) := by
    ext y
    exact (congrArg Subtype.val (hh y)).symm
  have hfr : Module.finrank L E' = l ^ a := by
    rw [← ha]; exact (Algebra.finrank_eq_of_equiv_equiv m h hc).symm
  have hfd : FiniteDimensional L E' := by
    apply Module.finite_of_finrank_pos
    rw [hfr]; exact pow_pos hl.pos a
  have hgal' : IsGalois L E' := IsGalois.of_equiv_equiv (f := m) (g := h) hc
  have hun' : twUnramOff k L A S E' :=
    UnramifiedOffTransport.galoisInertiaSet_eq_one_of_transport S m h hh hk hS hun
  have hle : E' ≤ twT k L A l S := by
    unfold twT
    exact le_iSup_of_le (⟨E', hfd, hgal', ⟨a, hfr⟩, hun'⟩ :
      {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
        (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}) le_rfl
  intro x hx
  exact hle ((memE' _).2 ⟨x, hx, rfl⟩)

theorem apply_mem_twT_of_semilinear {l : ℕ} (hl : l.Prime) (S : Set (HPlace k L)) (m : L ≃+* L) (g : A →+* A)
    (hg : ∀ y : L, g (algebraMap L A y) = algebraMap L A (m y))
    (hk : ∀ c : k, ∃ c' : k, m (algebraMap k L c) = algebraMap k L c')
    (hS : ∀ V ∈ S, ∃ V' ∈ S, V'.1 = V.1.comap m.symm.toRingHom) :
    ∀ x ∈ twT k L A l S, g x ∈ twT k L A l S := by
  let P : IntermediateField L A := ((twT k L A l S).toSubfield.comap g).toIntermediateField
    (fun y => by
      change g (algebraMap L A y) ∈ twT k L A l S
      rw [hg]; exact (twT k L A l S).algebraMap_mem _)
  have hle : twT k L A l S ≤ P := by
    unfold twT
    refine iSup_le fun E x hx => ?_
    exact mem_of_fam hl S m g hg hk hS E.1 E.2 x hx
  intro x hx
  exact hle hx

end SemilinearEndPreservesTower
end G
end PadicSections
