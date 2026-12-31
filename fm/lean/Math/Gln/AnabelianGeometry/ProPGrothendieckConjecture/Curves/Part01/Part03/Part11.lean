import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
theorem groupTupleSecondLemma_of_lemma (g2 : G2) : GroupTupleSecondLemma := by
  intro p _ Q _ _ _ _ _ r x p2 fe y z h
  by_contra nc
  have cl : IsClosed (Set.range fun q : Q => z⁻¹ * (q * y * q⁻¹)) := (isCompact_range (by fun_prop)).isClosed
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one cl.isOpen_compl (by
    rintro ⟨q, e⟩
    exact nc (isConj_iff.2 ⟨q, (inv_mul_eq_one.1 e).symm⟩))
  let P := Q ⧸ U.toSubgroup
  let mk : Q →* P := QuotientGroup.mk' _
  have hP : IsPGroup p P := (fe.1 U.toOpenSubgroup).elim fun _ => .of_card
  have := QuotientGroup.discreteTopology U.isOpen'
  have lm : IsLocallyConstant mk := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  obtain ⟨d, T, hT⟩ := exists_perm_representation_trace_detects_fixedPoint p (P := P)
  obtain ⟨b₁, h₁⟩ := exists_exponent_for_words_pGroup (ι := Fin (r + 2)) p hP (T.comp (MulAction.toPermHom P P)) (T (Equiv.mulRight (mk y)⁻¹))
    (fun g => Commute.map (Equiv.ext fun u => by simp [mul_assoc]) T) d
  obtain ⟨A, N, hA⟩ := g2 p d p2
  obtain ⟨b, hb⟩ := exists_exponent_for_words (d := Fin d) (ι := Fin (r + 2)) p b₁ N
  have hG : IsPGroup p (P × ((Fin (r + 2) → pcK p (Fin d) b) → pcK p (Fin d) b)) := fun g => by
    obtain ⟨k, e⟩ := hP g.1
    refine ⟨k + b, Prod.ext ?_ (funext fun α => ?_)⟩
    · rw [Prod.pow_fst, pow_add, pow_mul, e, one_pow, Prod.fst_one]
    · rw [Prod.pow_snd, pow_add, pow_mul]
      exact pcK_pow_prime_pow_eq_one p b _
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := fe.2 _ hG fun i => (mk (x i), fun α => α i)
  have tm := (fe.2 P hP (mk ∘ x)).unique ⟨lm, rfl⟩ (y₂ := (MonoidHom.fst _ _).comp t) ⟨t1.comp Prod.fst, funext fun i => congrArg Prod.fst (congrFun t2 i)⟩
  choose W hW using exists_word_map_eq_prod_of_isPGroup p fe hG t t1
  have hW' : ∀ {G : Type} [Monoid G] (f : _ →* G) q, f.comp t q = ((W q).map fun i => f.comp t (x i)).prod := fun f q => by
    rw [f.comp_apply, hW, map_list_prod, List.map_map]
    rfl
  have := h₁ (W y) (W z) (fun i => mk (x i)) (hb _ _ (fun i => if i = 0 then A 0 else if i = 1 then A 1 else 0) fun Z => ?_)
  · have e := hW' (MonoidHom.fst _ _)
    rw [← tm] at e
    rw [← e, ← e, sub_mul, Matrix.trace_sub, T.comp_apply, T.comp_apply, ← map_mul, ← map_mul, (hT (MulAction.toPermHom P P (mk z) * _)).2, sub_zero] at this
    · exact (hT _).1 this 1 (by simp)
    intro u hu
    obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective _ u
    refine hU (a := z⁻¹ * (q * y * q⁻¹)) ((QuotientGroup.eq_one_iff _).1 ?_) ⟨q, rfl⟩
    have hu : mk z * (mk q * (mk y)⁻¹) = mk q := hu
    change mk _ = 1
    simp only [map_mul, map_inv]
    nth_rw 1 [← hu]
    group
  generalize hY : (fun i => (if i = 0 then A 0 else if i = 1 then A 1 else 0) + Z i * ((p ^ N : ℕ) : Matrix (Fin d) (Fin d) ℤ_[p])) = Y
  change _ ∣ (pcD (d := Fin d) p (W y) (W z) fun i => 1 + (fun i => (if i = 0 then A 0 else if i = 1 then A 1 else 0) + Z i * ((p ^ N : ℕ) : Matrix (Fin d) (Fin d) ℤ_[p])) i * p).trace
  rw [hY]
  let f := (pcK p (Fin d) b).subtype.comp ((Pi.evalMonoidHom (fun _ => pcK p (Fin d) b) fun i => pcU p (pcR p b (Y i))).comp (MonoidHom.snd P _))
  let s := f.comp t
  have sx : ∀ i, (s (x i)).1 = pcR (d := Fin d) p b (1 + Y i * p) := fun i => by
    rw [map_add, map_mul, map_one, map_natCast]
    exact congrArg (fun g => (f g).1) (congrFun t2 i)
  have sw : ∀ q, (s q).1 = pcR (d := Fin d) p b ((W q).map fun i => 1 + Y i * p).prod := fun q => by
    rw [map_list_prod, List.map_map]
    exact (hW' ((Units.coeHom _).comp f) q).trans (congrArg (fun g => (List.map g (W q)).prod) (funext sx))
  obtain ⟨q, hq⟩ := h ⟨⟨s.ker, (t1.comp f).isOpen_fiber 1⟩, s.normal_ker⟩ (by
    let V := ((Subgroup.closure {x 0, x 1}).toSubmonoid.map ((Units.coeHom _).comp s)).comap (pcR (d := Fin d) p b).toMonoidHom
    have V0 : 1 + Y 0 * p ∈ V := ⟨x 0, Subgroup.subset_closure (by simp), sx 0⟩
    have V1 : 1 + Y 1 * p ∈ V := ⟨x 1, Subgroup.subset_closure (by simp), sx 1⟩
    have Vc : IsClosed (V : Set (Matrix (Fin d) (Fin d) ℤ_[p])) := by
      have := isLocallyConstant_matrix_reduction (d := Fin d) p b {m | m ∉ (Subgroup.closure {x 0, x 1}).toSubmonoid.map ((Units.coeHom _).comp s)}
      exact isOpen_compl_iff.1 this
    have Vi : ∀ i, 1 + Y i * p ∈ V := fun i => by
      by_cases i0 : i = 0
      · exact i0 ▸ V0
      by_cases i1 : i = 1
      · exact i1 ▸ V1
      have := closure_minimal (t := V) (Submonoid.closure_le.2 ?_) Vc (hA ![Z 0, Z 1] (Z i))
      · simpa only [← hY, i0, i1, if_false, zero_add, mul_assoc, ← Nat.cast_mul, ← pow_succ, nsmul_eq_mul', SetLike.mem_coe] using this
      refine Set.range_subset_iff.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · simpa [← hY, nsmul_eq_mul', -nsmul_eq_mul, add_mul] using V0
      · simpa [← hY, nsmul_eq_mul', -nsmul_eq_mul, add_mul] using V1
    refine eq_top_iff.2 fun q _ => ?_
    obtain ⟨u, u1, u2⟩ : ((W q).map fun i => 1 + Y i * p).prod ∈ V := list_prod_mem (by simpa using fun i _ => Vi i)
    rw [← inv_mul_cancel_right q u]
    refine Subgroup.mul_mem_sup (show s _ = 1 from ?_) u1
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact Units.ext ((sw q).trans u2.symm))
  have hq : s _ = 1 := hq
  simp only [map_mul, map_inv, inv_mul_eq_one] at hq
  refine pow_dvd_trace_of_trace_pcR_eq_zero p b _ ?_
  rw [pcD, map_sub, ← sw, ← sw, hq, Matrix.trace_sub, Units.val_mul, Units.val_mul, Matrix.trace_units_conj, sub_self]
end ProPGrothendieck.CurveTowers.A
