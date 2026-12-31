import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Complements.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.V
open NumberField Module ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
theorem natCast_mem_of_rootOfUnity_sub_one_mem {R : Type} [CommRing R] [IsDomain R] {w : Ideal R} {ξ : R} {M : ℕ} (h : ξ ^ M = 1) (m : ξ - 1 ∈ w) (n : ξ ≠ 1) : (M : R) ∈ w := by
  have := congrArg (Ideal.Quotient.mk w) ((mul_eq_zero.1 ((mul_geom_sum ξ M).trans (sub_eq_zero.2 h))).resolve_left (sub_ne_zero.2 n))
  simpa [Ideal.Quotient.eq.2 m, ← Ideal.Quotient.eq_zero_iff_mem] using this
theorem openSubgroupsMissFiniteKernel_holds : OpenSubgroupsMissFiniteKernel := by
  intro p _ K κ Γ _ _ _ _ _ _ _ _ π c o f
  have := MeasureValuedCocycles.isProfiniteGroup_galoisGroup K κ
  have := IsAlgClosure.isAlgClosed K (K := κ)
  have := algebraRat.charZero K
  have := (algebraMap K κ).charZero_iff (algebraMap K κ).injective |>.1 this
  have rt M (m : M ≠ 0) : ∃ ζ : 𝓞 κ, IsPrimitiveRoot ζ M := have := NeZero.mk m; (HasEnoughRootsOfUnity.exists_primitiveRoot κ M).elim fun ζ h => ⟨_, h.toInteger_isPrimitiveRoot⟩
  refine ((E.dn_d (K := K) (Ω := κ) one_ne_zero).preimage (isOpenMap_of_isOpen_range₄ c o)).mono ?_
  rintro x ⟨w, q, u, _, q1, t⟩
  obtain ⟨N, a⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (f.subset Set.sdiff_subset (t := _ \ {1})).isClosed.isOpen_compl (by simp)
  have k0 : N.toSubgroup.index ≠ 0 := have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen; N.toSubgroup.index_ne_zero_of_finite
  have l := Nat.one_lt_pow k0 q1
  obtain ⟨ξ, b⟩ := rt q (by omega)
  obtain ⟨ζ, d⟩ := rt (q ^ N.toSubgroup.index - 1) (by omega)
  have e : π x • ζ = ζ ^ q := (d.isUnit (by omega)).exists_right_inv.elim fun v r => by
    have g : π x • ζ * v ^ q = 1 := by_contra fun n => u.ne_top (w.eq_top_iff_one.2 (by
      have := sub_mem (w.pow_mem_of_mem (natCast_mem_of_rootOfUnity_sub_one_mem (by rw [← smul_pow', b.1, smul_one]) (b.1 ▸ t ξ) (mt (smul_eq_iff_eq_inv_smul _).1 (by simpa using b.ne_one q1))) _ k0.bot_lt) (natCast_mem_of_rootOfUnity_sub_one_mem (M := q ^ N.toSubgroup.index - 1)
        (by rw [mul_pow, ← smul_pow', d.1, smul_one, pow_right_comm, show v ^ _ = 1 by simpa [mul_pow, d.1] using congrArg (· ^ (q ^ N.toSubgroup.index - 1)) r, one_pow, one_mul]) (by convert w.mul_mem_right (v ^ q) (t ζ) using 1; rw [sub_mul, ← mul_pow, r, one_pow]) n)
      rwa [Nat.cast_pred (one_pos.trans l), Nat.cast_pow, sub_sub_cancel] at this))
    linear_combination ζ ^ q * g - π x • ζ * ((mul_pow ..).symm.trans ((congrArg (· ^ q) r).trans (one_pow q)))
  replace e (n : ℕ) : π (x ^ n) • ζ = ζ ^ q ^ n := n.rec (by simp) fun n i => by rw [pow_succ', map_mul, mul_smul, i, smul_pow', e, ← pow_mul, pow_succ']
  obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (N.isOpen.inter ((stabilizer_isOpen_of_isIntegral (K := K) (ζ : κ)).preimage c)) (by simp)
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  refine ⟨⟨(Subgroup.zpowers (x : Γ ⧸ V.toSubgroup)).comap (QuotientGroup.mk' _), Subgroup.isOpen_mono ((QuotientGroup.ker_mk' _).ge.trans (Subgroup.ker_le_comap ..)) V.isOpen⟩, Subgroup.mem_zpowers _, fun y m r => by_contra fun n => ?_⟩
  obtain ⟨j, s⟩ := mem_powers_iff_mem_zpowers.2 m
  replace s := v (QuotientGroup.eq.1 (s.symm.trans (QuotientGroup.mk_pow ..).symm))
  have : ζ ^ (q ^ j - 1) = 1 := mul_right_cancel₀ (d.ne_zero (by omega)) (by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), ← e, one_mul]; exact RingOfIntegers.ext (.trans (by rw [map_mul, map_inv, show π y = 1 from AlgEquiv.ext (congrFun r), inv_one, one_mul]; rfl) (show π (y⁻¹ * x ^ j) ζ = ζ from s.2)))
  obtain ⟨i, rfl⟩ : N.toSubgroup.index ∣ j := Nat.dvd_of_mod_eq_zero (by_contra fun z => by
    have := (Nat.pow_sub_one_mod_pow_sub_one ..).symm.trans (Nat.mod_eq_zero_of_dvd (d.2 _ this)); have := Nat.one_lt_pow z q1; omega)
  exact a (inv_mem_iff.1 ((mul_mem_cancel_right (pow_mul x .. ▸ pow_mem (N.toSubgroup.pow_index_mem x) i)).1 s.1)) ⟨r, n⟩
theorem deckGroupTraceStatement_of_nodalCurveReduction (lg : OpenSubgroupsDenseUnionToGroup) : DeckGroupTraceStatement := by
  intro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ x sg fa va O N Δ _ H ϖ η h1 h2 h3 h4 h5
  have := MeasureValuedCocycles.isProfiniteGroup_galoisGroup K κ
  have oN := isOpen_layer_stabilizer x O N h1
  have := CuspidalExtension.profinite_openSubgroup ⟨N, oN⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : MeasureValuedCocycles.Pf (N ⧸ Δ) := SO.V.profinite_quo _ (by convert (isCompact_range (x.1.comp (continuous_subtype_val (p := (· ∈ O))))).isClosed.preimage (continuous_subtype_val (p := (· ∈ N))) using 1; exact Set.ext h2)
  obtain ⟨ϑ, e⟩ : ∃ ϑ : N ⧸ Δ →* _, ∀ e : N, ϑ e = π e := ⟨QuotientGroup.lift Δ (π.comp N.subtype) fun e m => ((h2 e).1 m).elim fun y o => x.2.2.2.2.ge ⟨y, o⟩, fun _ => rfl⟩
  obtain rfl : ϖ = fun s => ⇑(ϑ s) := funext (QuotientGroup.mk_surjective.forall.2 fun y => (h4 y).trans (by rw [e]))
  have c : Continuous ϑ := (QuotientGroup.isQuotientMap_mk Δ).continuous_iff.2 ((x.2.2.1.comp continuous_subtype_val).congr fun y => (e y).symm)
  have o : IsOpen (ϑ.range : Set (κ ≃ₐ[K] κ)) := Subgroup.isOpen_mono (H₁ := N.map π) (by rintro _ ⟨y, m, rfl⟩; exact ⟨_, e ⟨y, m⟩⟩) (isOpenMap_of_isOpen_range₄ x.2.2.1 (by simp [x.2.2.2.1.range_eq]) _ oN)
  have : FiniteDimensional ℂ_[p] H := (SetLike.coe_injective h3 : H = additiveMapsSubmodule p ∅) ▸ MonodromyTensorLemmas.E.fd_fin (p := p) (.inl sg) O
  have k (y : N) : ⇑(ϑ y) = id ↔ ∃ z, j z = y := by rw [e]; exact ⟨fun r => x.2.2.2.2.le (AlgEquiv.ext (congrFun r)), fun r => congrArg _ (x.2.2.2.2.ge r)⟩
  refine lg p K κ _ ϑ c o fa H η _ (fun _ => rfl) ((openSubgroupsMissFiniteKernel_holds p K κ _ ϑ c o ?_).mono fun _ => .imp fun U => .imp_right fun u => ?_)
  · choose z q using fun s : {s | ⇑(ϑ s) = id} => (k s.1.out).1 (by rw [QuotientGroup.out_eq']; exact s.2)
    have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
    exact .of_injective (fun s => (z s : P ⧸ O.toSubgroup)) fun s t r => Subtype.ext (by rw [← s.1.out_eq', ← t.1.out_eq']; exact QuotientGroup.eq.2 ((h2 _).2 ⟨⟨_, QuotientGroup.eq.1 r⟩, by simp [q]⟩))
  let φ := (ϑ.comp U.toSubgroup.subtype).rangeRestrict
  have i : Function.Injective φ := (injective_iff_map_eq_one _).2 fun s r => Subtype.ext (u _ s.2 (congrArg DFunLike.coe (congrArg Subtype.val r)))
  have cφ : Continuous φ := (c.comp continuous_subtype_val).subtype_mk _
  obtain ⟨f, _, t, ⟨F, _, _, _, r, C, ρ, B, ⟨σ, a, m1, m2⟩, b1, b2⟩, rfl⟩ := va ⟨(U.toSubgroup.comap (QuotientGroup.mk' Δ)).map N.subtype, oN.isOpenMap_subtype_val _ (U.isOpen.preimage QuotientGroup.continuous_mk)⟩ O (ϑ.comp U.toSubgroup.subtype).range H (fun s => η (Function.invFun φ s).1) _
    (Subgroup.ext fun y => ⟨fun m => have n := (h1 _).2 fun z => ⟨⟨y, m⟩ * z * ⟨y, m⟩⁻¹, by simp⟩; ⟨⟨_, n⟩, Set.mem_of_eq_of_mem (s := (U : Set _)) ((QuotientGroup.eq_one_iff _).2 ((h2 ⟨_, n⟩).2 ⟨⟨y, m⟩, rfl⟩)) U.one_mem, rfl⟩,
      fun ⟨z, m, q⟩ => ((h2 z).1 ((QuotientGroup.eq_one_iff _).1 (u _ m ((k z).2 ⟨y, q.symm⟩)))).elim fun s r => x.2.1 (r.trans q) ▸ s.2⟩)
    (Subgroup.ext fun s => ⟨fun ⟨⟨y, m⟩, q⟩ => (QuotientGroup.mk_surjective y).elim fun z r => ⟨_, ⟨z, by subst r; exact m, rfl⟩, by subst r; exact (e z).symm.trans q⟩, by rintro ⟨_, ⟨z, m, rfl⟩, rfl⟩; exact ⟨⟨z, m⟩, e z⟩⟩) h3 (fun _ => rfl) (by
      rintro _ ⟨z, m, rfl⟩ s l y y' q r
      rw [show s = φ ⟨z, m⟩ from Subtype.ext (q.symm.trans (e z).symm), Function.leftInverse_invFun i]; exact h5 z l y y' r)
  exact ⟨F, _, _, ‹_›, r, C, ρ ∘ φ, B, ⟨σ.comp φ, a ∘ φ, fun i => ⟨(m1 i).1, fun z o => ⟨((m1 i).2 z o).1.preimage cφ, fun s s' => by simpa using ((m1 i).2 z o).2 (φ s) (φ s')⟩⟩, fun s => m2 (φ s)⟩, b1,
    fun s => ⟨(b2 _).1, .trans (by beta_reduce; rw [← t _ trivial, Function.leftInverse_invFun i]; rfl) (b2 (φ s)).2⟩⟩
end ProPGrothendieck.MonodromyTensorLemmas.V
