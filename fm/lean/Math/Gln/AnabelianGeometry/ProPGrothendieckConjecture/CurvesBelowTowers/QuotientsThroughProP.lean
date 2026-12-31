import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions

theorem exists_eq_pow_of_dvd_prime_pow {p n e : ℕ} (hp : p.Prime) (h : n ∣ p ^ e) : ∃ m, n = p ^ m :=
  let ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).1 h; ⟨m, hm⟩

theorem exists_index_inf_eq_prime_pow {Γ : Type} [Group Γ] {p : ℕ} (hp : p.Prime) {U V : Subgroup Γ} [U.Normal]
    (hU : ∃ e, U.index = p ^ e) (hV : ∃ e, V.index = p ^ e) : ∃ e, (U ⊓ V).index = p ^ e := by
  obtain ⟨e, he⟩ := hU
  obtain ⟨f, hf⟩ := hV
  refine exists_eq_pow_of_dvd_prime_pow (e := e + f) hp ?_
  rw [← Subgroup.relIndex_mul_index (inf_le_right : U ⊓ V ≤ V), Subgroup.inf_relIndex_right, pow_add, ← he, ← hf]
  exact Nat.mul_dvd_mul_right (Subgroup.relIndex_dvd_index_of_normal U V) _

section
variable {Γ G : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem exists_open_normal_prime_pow_index_subset {p : ℕ} (hp : p.Prime) (R : Subgroup Γ → Prop) (h1 : R ⊤) (h2 : ∀ U V, R U → R V → R (U ⊓ V))
    (h : Γ →* G) (hc : Continuous h) (hs : Function.Surjective h)
    (hk : sInf {U : Subgroup Γ | U.Normal ∧ IsOpen (U : Set Γ) ∧ (∃ e, U.index = p ^ e) ∧ R U} ≤ h.ker)
    (W : Set G) (hW : IsOpen W) (hW1 : 1 ∈ W) :
    ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (∃ e, N.index = p ^ e) ∧ (N : Set G) ⊆ W := by
  let A := {U : Subgroup Γ | U.Normal ∧ IsOpen (U : Set Γ) ∧ (∃ e, U.index = p ^ e) ∧ R U}
  have : Nonempty A := ⟨⟨⊤, inferInstance, by simp, ⟨0, by simp⟩, h1⟩⟩
  obtain ⟨⟨U, hn, ho, ⟨e, he⟩, hR⟩, hU⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed ((hW.preimage hc).isClosed_compl.isCompact)
    (fun U : A => (U.1 : Set Γ)) (fun U => U.1.isClosed_of_isOpen U.2.2.1) (by
      refine Set.eq_empty_of_forall_notMem fun x hx => hx.1 ?_
      have : x ∈ h.ker := hk (Subgroup.mem_sInf.2 fun U hU => Set.mem_iInter.1 hx.2 ⟨U, hU⟩)
      rw [Set.mem_preimage, MonoidHom.mem_ker.1 this]
      exact hW1) (fun U V => by
      have := U.2.1
      have := V.2.1
      exact ⟨⟨U.1 ⊓ V.1, inferInstance, U.2.2.1.inter V.2.2.1, exists_index_inf_eq_prime_pow hp U.2.2.2.1 V.2.2.2.1, h2 _ _ U.2.2.2.2 V.2.2.2.2⟩,
        fun x hx => hx.1, fun x hx => hx.2⟩)
  obtain ⟨m, hm⟩ := exists_eq_pow_of_dvd_prime_pow hp (he ▸ U.index_map_dvd hs)
  have : (U.map h).FiniteIndex := ⟨by rw [hm]; exact pow_ne_zero _ hp.ne_zero⟩
  refine ⟨U.map h, hn.map h hs, Subgroup.isOpen_of_isClosed_of_finiteIndex _
    ((U.isClosed_of_isOpen ho).isCompact.image hc).isClosed, ⟨m, hm⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_contra hx'
  exact Set.eq_empty_iff_forall_notMem.1 hU x ⟨hx', hx⟩

omit [T2Space G] in
theorem totallyDisconnected_and_proP_of_normal_basis [T1Space G] {p : ℕ} (hp : p.Prime) (H : ∀ W : Set G, IsOpen W → 1 ∈ W →
    ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (∃ e, N.index = p ^ e) ∧ (N : Set G) ⊆ W) :
    TotallyDisconnectedSpace G ∧ ProP p G := by
  refine ⟨?_, fun N ho _ => ?_⟩
  · have : TotallySeparatedSpace G := totallySeparatedSpace_iff_exists_isClopen.2 fun x y hxy => by
      obtain ⟨N, -, ho, -, hN⟩ := H {x⁻¹ * y}ᶜ isOpen_compl_singleton fun e => hxy (by
        rw [Set.mem_singleton_iff, eq_comm, inv_mul_eq_one] at e; exact e)
      refine ⟨(fun z => x⁻¹ * z) ⁻¹' N, IsClopen.preimage ⟨N.isClosed_of_isOpen ho, ho⟩ (by fun_prop), ?_, fun e => hN e rfl⟩
      simp
    infer_instance
  · obtain ⟨M, -, -, ⟨e, he⟩, hM⟩ := H N ho N.one_mem
    exact exists_eq_pow_of_dvd_prime_pow hp (he ▸ Subgroup.index_dvd_of_le hM)
end

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)

theorem mem_Ge_iff_fixes_algebraic (s : Ω ≃ₐ[L] Ω) : s ∈ Ge L ↔ ∀ x, IsAlgebraic K x → s x = x := mem_fixingSubgroup_iff _

theorem isAlgebraic_algEquiv_apply (s : Ω ≃ₐ[L] Ω) {x : Ω} (hx : IsAlgebraic K x) : IsAlgebraic K (s x) :=
  hx.algHom (s.restrictScalars K).toAlgHom

theorem Ge_normal₃ : (Ge L).Normal := ⟨fun n hn s => (mem_Ge_iff_fixes_algebraic L _).2 fun x hx => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_Ge_iff_fixes_algebraic L n).1 hn _ (isAlgebraic_algEquiv_apply L _ hx)]
  exact s.apply_symm_apply x⟩

theorem isOpen_stabilizer_algEquiv [Algebra.IsAlgebraic L Ω] (x : Ω) : IsOpen {s : Ω ≃ₐ[L] Ω | s x = x} :=
  stabilizer_isOpen_of_isIntegral (K := L) x

theorem isClosed_Ge [Algebra.IsAlgebraic L Ω] : IsClosed (Ge L : Set (Ω ≃ₐ[L] Ω)) := by
  have : (Ge L : Set (Ω ≃ₐ[L] Ω)) = ⋂ x : Ω, ⋂ _ : IsAlgebraic K x, (MulAction.stabilizer (Ω ≃ₐ[L] Ω) x : Set _) := by
    ext s
    simp only [Set.mem_iInter]
    exact mem_Ge_iff_fixes_algebraic L s
  rw [this]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => Subgroup.isClosed_of_isOpen _ (isOpen_stabilizer_algEquiv L x)

theorem isGalois_of_isAlgClosed_of_charZero [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] : IsGalois L Ω :=
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  {}

theorem compactSpace_Ge [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] : CompactSpace (Ge L) :=
  have := isGalois_of_isAlgClosed_of_charZero L
  isCompact_iff_compactSpace.1 (isClosed_Ge L).isCompact

theorem normal_map_Nu (C : Set (ValuationSubring L)) (p : ℕ) : ((MaxProPUnramifiedKernel L C p).map (Ge L).subtype).Normal := by
  have := Ge_normal₃ L
  refine ⟨?_⟩
  rintro _ ⟨n, hn, rfl⟩ s
  let c : Ge L ≃* Ge L := MulAut.conjNormal s
  have hc : ∀ t : Ge L, (c t).1 = s * t.1 * s⁻¹ := fun t => MulAut.conjNormal_apply s t
  refine ⟨c n, Subgroup.mem_sInf.2 fun U ⟨h1, h2, h3, h4⟩ => ?_, hc n⟩
  refine Subgroup.mem_sInf.1 hn (U.comap c.toMonoidHom) ⟨h1.comap _, h2.preimage ?_, ?_, fun V hV hC t ht => ?_⟩
  · refine continuous_induced_rng.2 ?_
    have : Subtype.val ∘ c.toMonoidHom = fun t : Ge L => s * t.1 * s⁻¹ := funext hc
    rw [this]
    fun_prop
  · rwa [U.index_comap_of_surjective (f := c.toMonoidHom) c.surjective]
  · have hm : ∀ x, x ∈ V.comap (s.symm : Ω →+* Ω) ↔ s.symm x ∈ V := fun _ => Iff.rfl
    refine h4 (V.comap (s.symm : Ω →+* Ω)) ⟨fun e => hV.1 (eq_top_iff.2 fun x _ => ?_), fun x hx => hV.2 _ (isAlgebraic_algEquiv_apply L s.symm hx)⟩
      (fun e => hC ?_) (c t) fun x hx => ?_
    · have : s x ∈ V.comap (s.symm : Ω →+* Ω) := e ▸ trivial
      rwa [hm, s.symm_apply_apply] at this
    · convert e using 1
      ext a
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hm, s.symm.commutes]
    · have := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).1 (ht _ ((hm x).1 hx))
      have e : s.symm ((c t).1 x - x) = t.1 (s.symm x) - s.symm x := by
        rw [hc, map_sub, AlgEquiv.mul_apply, AlgEquiv.mul_apply, s.symm_apply_apply]; rfl
      rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, hm, map_inv₀, e, ← map_eq_zero_iff _ s.symm.injective, e]
      exact this

theorem exists_open_normal_prime_pow_index_subset_of_quotient [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)} {p : ℕ} [hp : Fact p.Prime]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {h : Ge L →* G} (hq : IsStableUnramifiedProPQuotient L C p h)
    (W : Set G) (hW : IsOpen W) (hW1 : 1 ∈ W) :
    ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (∃ e, N.index = p ^ e) ∧ (N : Set G) ⊆ W :=
  have := compactSpace_Ge L
  exists_open_normal_prime_pow_index_subset hp.out _ (fun _ _ _ _ _ => trivial) (fun _ _ h1 h2 V a b s c => ⟨h1 V a b s c, h2 V a b s c⟩) h hq.1 hq.2.1 hq.2.2.1 W hW hW1

theorem compact_totallyDisconnected_proP_of_qt [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)} {p : ℕ} [hp : Fact p.Prime]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {h : Ge L →* G} (hq : IsStableUnramifiedProPQuotient L C p h) :
    CompactSpace G ∧ TotallyDisconnectedSpace G ∧ ProP p G :=
  have := compactSpace_Ge L
  ⟨hq.2.1.compactSpace hq.1, totallyDisconnected_and_proP_of_normal_basis hp.out (exists_open_normal_prime_pow_index_subset_of_quotient L hq)⟩
end

theorem prp_holds : CurvesBelowTowersStatements.CompleteQuotientIsProP := fun p _ _ _ _ _ _ _ _ _ _ L _ hC =>
  have := hC.2.2.2.1
  ⟨normal_map_Nu L ∅ p, fun _ _ _ _ _ _ hq => compact_totallyDisconnected_proP_of_qt L hq⟩
end ProPGrothendieck
