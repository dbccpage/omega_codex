import Gln.ForMathlib.Field.Embedding
later_mathlib

open Polynomial NumberField

theorem Polynomial.Monic.exists_isRoot_quotient_ringOfIntegers {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {I : Ideal (𝓞 Ω)} [Nontrivial (𝓞 Ω ⧸ I)] {P : (𝓞 Ω ⧸ I)[X]} (monic : P.Monic)
    (ne : P.degree ≠ 0) : ∃ a, P.IsRoot a := by
  obtain ⟨Q, rfl, degree_eq, Q_monic⟩ :
      ∃ Q : (𝓞 Ω)[X], Q.map (Ideal.Quotient.mk I) = P ∧ Q.degree = P.degree ∧ Q.Monic :=
    lifts_and_degree_eq_and_monic (mem_lifts_of_surjective Ideal.Quotient.mk_surjective P) monic
  obtain ⟨z, root⟩ : ∃ z : Ω, aeval z Q = 0 :=
    IsAlgClosed.exists_aeval_eq_zero Ω Q (degree_eq ▸ ne)
  have integral : IsIntegral ℤ z := isIntegral_trans z ⟨Q, Q_monic, root⟩
  obtain ⟨a, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 Ω)).1 integral
  have isRoot : Q.IsRoot a := by simpa [aeval_algebraMap_apply] using root
  exact ⟨Ideal.Quotient.mk I a, isRoot.map⟩

theorem RingHom.exists_extension_quotient_ringOfIntegers {O k Ω : Type} [CommRing O] [Field k]
    [Algebra O k] [Algebra.IsIntegral O k] [Field Ω] [IsAlgClosed Ω] {I : Ideal (𝓞 Ω)}
    (proper : I ≠ ⊤) (f : O →+* 𝓞 Ω ⧸ I) (ker_le : ker (algebraMap O k) ≤ ker f) :
    ∃ g : k →+* 𝓞 Ω ⧸ I, g.comp (algebraMap O k) = f := by
  have := Ideal.Quotient.nontrivial_iff.2 proper
  set A := 𝓞 Ω ⧸ I
  have image {E : Type} [CommRing E] {φ : E →+* A} {𝔪} (maximal : 𝔪.IsMaximal) (le : 𝔪 ≤ ker φ) :
      IsField φ.range := by
    rw [maximal.eq_of_le (ker_ne_top φ) le, Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      at maximal
    exact φ.quotientKerEquivRange.symm.isField maximal
  obtain ⟨L, above, hL⟩ : ∃ L, f.range ≤ L ∧ Maximal (fun L : Subring A ↦ IsField L) L := by
    refine zorn_le_nonempty₀ {L : Subring A | IsField L} ?_ _ (image (.under O ⊥) ker_le)
    refine fun C fields chain L₀ mem₀ ↦
      ⟨sSup C, ⟨exists_pair_ne _, mul_comm, fun {a} ne ↦ ?_⟩, fun _ ↦ le_sSup⟩
    obtain ⟨L, mem, ha⟩ : ∃ L ∈ C, a.1 ∈ L :=
      (Subring.mem_sSup_of_directedOn ⟨L₀, mem₀⟩ chain.directedOn).1 a.2
    obtain ⟨b, inverse⟩ := (fields mem).mul_inv_cancel (a := ⟨a, ha⟩) (by simpa using ne)
    exact ⟨⟨b, le_sSup mem b.2⟩, Subtype.ext congr($(inverse).1)⟩
  let : Field L := hL.prop.toField
  have : IsAlgClosed L := .of_exists_root L fun P monic irreducible ↦ by
    obtain ⟨a, root⟩ : ∃ a, (P.map L.subtype).IsRoot a :=
      (monic.map _).exists_isRoot_quotient_ringOfIntegers
        (by simpa using irreducible.degree_pos.ne')
    have := Fact.mk irreducible
    let φ : AdjoinRoot P →+* A := AdjoinRoot.lift L.subtype a ((P.eval_map ..).symm.trans root)
    have field : IsField φ.range := image Ideal.bot_isMaximal bot_le
    have le : L ≤ φ.range := fun x hx ↦ ⟨_, AdjoinRoot.lift_of (x := (⟨x, hx⟩ : L)) _⟩
    have mem : a ∈ L := hL.le_of_ge field le ⟨AdjoinRoot.root P, AdjoinRoot.lift_root _⟩
    exact ⟨⟨a, mem⟩, IsRoot.of_map (f := L.subtype) root Subtype.val_injective⟩
  let f' : O →+* L := f.codRestrict L fun x ↦ above ⟨x, rfl⟩
  obtain ⟨g, eq : g.comp (algebraMap O k) = f', -⟩ :=
    IsAlgClosed.exists_ringHom_extend_of_isIntegral (B := k) (I := ⊥) f'
      fun x hx ↦ Subtype.ext (ker_le hx)
  exact ⟨L.subtype.comp g, congrArg L.subtype.comp eq⟩
