import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport
open ArtinAllFields.EF
variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.L.PField p}

theorem mark_dvd (B : EveryFieldAutomorphy.Dom E) {z : B.Pt → PadicAlgCl p} (hz : B.IsMark z) :
    ∃ (k c : ℕ) (a : B), (∀ b : B.Pt, (p : PadicAlgCl p) ^ k * z b = b.f a) ∧ a ∣ (p : B) ^ c := by
  obtain ⟨ne, k, a, ha⟩ := hz
  by_contra hcon
  have hp : (p : B) ∉ (Ideal.span {a}).radical := fun ⟨c, hc⟩ => hcon ⟨k, c, a, ha, Ideal.mem_span_singleton.1 hc⟩
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hp
  push Not at hp
  obtain ⟨P, ⟨le, hP⟩, hpP⟩ := hp
  have := hP
  have := B.fd
  have s := Ideal.Quotient.mk_surjective (I := P)
  have := ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial _ s
  have := IsLocalHom.of_surjective _ s
  have := EveryFieldAutomorphy.DomainFamilyAlgebra.finite_res _ (.of_surjective _ s)
  have : IsLocalHom (algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E) (B ⧸ P)) :=
    RingHom.isLocalHom_comp (Ideal.Quotient.mk P) (algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E) B)
  have hne : (p : B ⧸ P) ≠ 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P)]
    exact mt Ideal.Quotient.eq_zero_iff_mem.1 hpP
  have inj := EveryFieldAutomorphy.IntegerSubring₂.injective (algebraMap (EveryFieldAutomorphy.IntegerSubring₂ E) (B ⧸ P)) hne
  have : CharZero (B ⧸ P) := charZero_of_injective_ringHom inj
  let B' : EveryFieldAutomorphy.Dom E := { R := B ⧸ P }
  have key : ∀ b' : B'.Pt, False := fun b' =>
    let g : (B ⧸ P) →+* PadicAlgCl p := b'.f
    let b : B.Pt := ⟨g.comp (Ideal.Quotient.mk P), fun x => b'.lin x, fun x => b'.le (Ideal.Quotient.mk P x),
      fun x hx => b'.lt (Ideal.Quotient.mk P x) (mt (isUnit_map_iff (Ideal.Quotient.mk P) x).1 hx)⟩
    ne b (by
      have h0 : b.f a = 0 := by
        show g (Ideal.Quotient.mk P a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (le (Ideal.mem_span_singleton_self a)), map_zero]
      exact (mul_eq_zero.1 ((ha b).trans h0)).resolve_left (pow_ne_zero _ (NeZero.ne _)))
  exact one_ne_zero (α := B') (B'.dense 1 fun b _ => (key b).elim)

end ArtinAllFieldsProofs.InducedTowerSupport
