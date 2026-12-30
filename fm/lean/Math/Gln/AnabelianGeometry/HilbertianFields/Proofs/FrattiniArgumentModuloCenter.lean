import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs

theorem FrattiniArgument.exists_abelian_normalized_length_succ (abelianSimpleLengthQuotient_of_comap_of_map : HilbertianFields.AbelianSimpleLengthQuotient) (lex : HilbertianFields.AbelianSimpleLengthExtension) (lsm : HilbertianFields.AbelianSimpleLengthElementaryBounds) (Q : Type) [Group Q] [Finite Q] (nt : (⊤ : Subgroup Q) ≠ ⊥) : ∃ N A : Subgroup Q, A ≤ N ∧ NormalizesSubgroup₃ N A ∧ A ≠ ⊥ ∧
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ ∀ m, AbelianSimpleLengthLE m N → AbelianSimpleLengthLE (m + 1) Q := by
  obtain ⟨W, ⟨wn, w0⟩, mn⟩ := (wellFounded_lt (α := Subgroup Q)).has_min {W | W.Normal ∧ W ≠ ⊥} ⟨⊤, inferInstance, nt⟩
  obtain ⟨p, pp, dv⟩ := Nat.exists_prime_and_dvd (n := Nat.card W) fun z => w0 (Subgroup.card_eq_one.1 z)
  have := Fact.mk pp
  obtain ⟨P⟩ : Nonempty (Sylow p W) := inferInstance
  have fr := P.normalizer_sup_eq_top
  have pg := P.isPGroup'.map W.subtype
  have p0 : (P : Subgroup W).map W.subtype ≠ ⊥ := fun z => P.ne_bot_of_dvd_card dv ((Subgroup.map_eq_bot_iff_of_injective _ W.subtype_injective).1 z)
  generalize (P : Subgroup W).map W.subtype = S at fr pg p0
  refine ⟨Subgroup.normalizer S, S ⊓ Subgroup.centralizer S, inf_le_left.trans Subgroup.le_normalizer, fun b hb u hu => ⟨(hb u).1 hu.1, fun x hx => ?_⟩, fun z => ?_,
    fun a ha b hb => hb.2 a ha.1, fun m h => ?_⟩
  · have y : b⁻¹ * x * b ∈ S := (hb _).2 (by simpa [mul_assoc] using hx)
    have e : b⁻¹ * x * b * u = u * (b⁻¹ * x * b) := hu.2 _ y
    calc x * (b * u * b⁻¹) = b * (b⁻¹ * x * b * u) * b⁻¹ := by group
      _ = b * u * b⁻¹ * x := by rw [e]; group
  · have := (Subgroup.nontrivial_iff_ne_bot S).2 p0
    have := pg.center_nontrivial
    obtain ⟨c, c1⟩ := exists_ne (1 : Subgroup.center S)
    exact c1 (Subtype.ext (Subtype.ext (Subgroup.mem_bot.1 (z.le ⟨c.1.2, fun x hx => congrArg Subtype.val (Subgroup.mem_center_iff.1 c.2 ⟨x, hx⟩)⟩))))
  · refine lex Q (Q ⧸ W) (QuotientGroup.mk' W) m 1 (by rw [QuotientGroup.range_mk']; infer_instance)
      (abelianSimpleLengthQuotient_of_comap_of_map _ _ ((QuotientGroup.mk' W).comp (Subgroup.subtype _)) m (fun q => ?_) h) ?_
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W q
      obtain ⟨x, hx, e⟩ := (QuotientGroup.comap_map_mk' W (Subgroup.normalizer S)).ge (((sup_comm _ _).trans fr).ge (Subgroup.mem_top g))
      exact ⟨⟨x, hx⟩, e⟩
    · rw [QuotientGroup.ker_mk']
      exact (lsm Q).2.2.2 W wn fun U un le => or_iff_not_imp_left.2 fun u0 => le.eq_of_not_lt (mn U ⟨un, u0⟩)

theorem frattiniArgumentModuloCenter_of_abelianSimpleLength (abelianSimpleLengthQuotient_of_comap_of_map : HilbertianFields.AbelianSimpleLengthQuotient) (lex : HilbertianFields.AbelianSimpleLengthExtension) (lsm : HilbertianFields.AbelianSimpleLengthElementaryBounds) : HilbertianFields.FrattiniArgumentModuloCenter := by
  intro G _ _ ⟨a, b, ab⟩
  have k : ∀ g : G, QuotientGroup.mk' (Subgroup.center G) g = 1 ↔ g ∈ Subgroup.center G := fun g => QuotientGroup.eq_one_iff g
  obtain ⟨N, A, le, nm, a0, cm, ln⟩ := FrattiniArgument.exists_abelian_normalized_length_succ abelianSimpleLengthQuotient_of_comap_of_map lex lsm (G ⧸ Subgroup.center G) fun z =>
    ab (Subgroup.mem_center_iff.1 ((k b).1 (Subgroup.mem_bot.1 (z.le (Subgroup.mem_top _)))) a)
  have sj := QuotientGroup.mk'_surjective (Subgroup.center G)
  generalize QuotientGroup.mk' (Subgroup.center G) = π at k sj
  refine ⟨N.comap π, A.comap π, Subgroup.comap_mono le, fun x hx u hu => ?_, fun c => a0 (eq_bot_iff.2 fun q hq => ?_), Subgroup.commutator_le.2 fun x hx y hy => (k _).1 ?_, fun m h => ?_⟩
  · rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
    exact nm _ hx _ hu
  · obtain ⟨g, rfl⟩ := sj q
    exact Subgroup.mem_bot.2 ((k g).2 (c hq))
  · rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact cm _ hx _ hy
  · refine lex G _ π (m + 1) 1 (by rw [MonoidHom.range_eq_top.2 sj]; infer_instance) (ln m (abelianSimpleLengthQuotient_of_comap_of_map _ _ (π.subgroupComap N) m (fun q => ?_) h))
      ((lsm _).2.2.1 fun x y => Subtype.ext (Subgroup.mem_center_iff.1 ((k _).1 y.2) x))
    obtain ⟨g, e⟩ := sj q
    exact ⟨⟨g, by rw [Subgroup.mem_comap, e]; exact q.2⟩, Subtype.ext e⟩
end HilbertianFields.HilbertianProofs
