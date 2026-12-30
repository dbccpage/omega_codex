import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.OpenSubgroupRigidity.Tower

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
section
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)} {p : ℕ} [Fact p.Prime] {P : Set ℕ}
  (ub : UB') (p2 : p ≠ 2) (ι : Nonempty (AlgebraicClosure K →+* PadicAlgCl p)) (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite)
  (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p})
include f d c
theorem mem_unramifiedKernel_of_fixes_fixedField_via_galois (s : ProPGrothendieck.Ge L) (h : ∀ z, (∀ u ∈ NuS L C P, u.1 z = z) → s.1 z = z) : s ∈ NuS L C P := by
  have := hs_gal L
  have e := InfiniteGalois.fixingSubgroup_fixedField ⟨_, (kl_main 2 P K Ω L L le_rfl C _ f f d c rfl).2.2.1⟩
  exact (Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective).1 (e.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => h z fun u hu => hz ⟨u.1, u, hu, rfl⟩))
theorem mem_unramifiedKernel_of_extension {M : IntermediateField K Ω} (h : L ≤ M) {D} (g : M.FG) (hD : valuationSubringsOver h C ⊆ D) (t : ProPGrothendieck.Ge M) (s : ProPGrothendieck.Ge L) (e : ∀ x, s.1 x = t.1 x) (m : t ∈ NuS M D P) : s ∈ NuS L C P :=
  ((kl_main 2 P K Ω L M h C _ f g d c rfl).2.2.2.1 t s e).1 (Subgroup.mem_sInf.2 fun U u => Subgroup.mem_sInf.1 m U ⟨u.1, u.2.1, u.2.2.1, fun V a b => u.2.2.2 V a fun o => b (hD o)⟩)
include ub p2 ι na
theorem mem_proP_kernel_of_commutator_mem {S : Set Ω} (fS : S.Finite) (s : ProPGrothendieck.Ge L) (H : ∀ u : ProPGrothendieck.Ge L, (∀ x ∈ S, u.1 x = x) → s⁻¹ * u * s * u⁻¹ ∈ NuS L C {p}) : s ∈ NuS L C {p} :=
  mem_unramifiedKernel_of_fixes_fixedField_via_galois f d c s (fixes_tower_of_trivial_on_open_subgroup ub p2 ι f d c na fS s.1.toRingEquiv ((hs_mem _).1 s.2) fun u hu => ⟨s⁻¹ * u * s, fun _ => (s.1.apply_symm_apply _).symm, H u hu⟩)
theorem exists_commutator_notMem_extension {M : IntermediateField K Ω} (h : L ≤ M) {D} (g : M.FG) (hD : valuationSubringsOver h C ⊆ D) : ∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M D {p} := by
  by_contra! ab
  obtain ⟨S, hS⟩ := id g
  let r : ∀ u : ProPGrothendieck.Ge L, (∀ x ∈ S, u.1 x = x) → ProPGrothendieck.Ge M := fun u hu => ⟨hsU u.1 (hS ▸ hs_fix u.1 hu), (hs_mem _).2 ((hs_mem u.1).1 u.2)⟩
  have h1 : ∀ s : ProPGrothendieck.Ge L, (∀ x ∈ S, s.1 x = x) → s ∈ NuS L C {p} := fun s hs => mem_proP_kernel_of_commutator_mem ub p2 ι f d c na S.finite_toSet s fun u hu =>
    mem_unramifiedKernel_of_extension f d c h g hD _ _ (fun _ => rfl) (ab (r s hs)⁻¹ (r u hu))
  obtain ⟨x, y, n⟩ := id na
  exact n (mem_proP_kernel_of_commutator_mem ub p2 ι f d c na S.finite_toSet _ fun u hu => mul_mem ((nuS_normal₂ _).conj_mem' _ (h1 u hu) _) (inv_mem (h1 u hu)))
theorem mem_unramifiedKernel_of_commutator_mem (pP : p ∈ P) {S : Set Ω} (fS : S.Finite) (s : ProPGrothendieck.Ge L) (H : ∀ u : ProPGrothendieck.Ge L, (∀ x ∈ S, u.1 x = x) → s⁻¹ * u * s * u⁻¹ ∈ NuS L C P) : s ∈ NuS L C P := by
  refine mem_unramifiedKernel_of_fixes_fixedField_via_galois f d c s fun z hz => ?_
  obtain ⟨T, hT⟩ := id f
  let M := adjoin K (insert z (T : Set Ω))
  have h : L ≤ M := hT.ge.trans (adjoin.mono _ _ _ (Set.subset_insert _ _))
  have g : M.FG := fg_adjoin_of_finite (T.finite_toSet.insert z)
  have zM : z ∈ M := subset_adjoin _ _ (Set.mem_insert _ _)
  have fx : ∀ u ∈ NuS L C P, ∀ x ∈ M, u.1 x = x := fun u hu => hs_fix u.1 fun x hx => hx.elim (fun e => e ▸ hz u hu) fun e => u.1.commutes ⟨x, hT.le (subset_adjoin _ _ e)⟩
  have := hs_alg h
  obtain ⟨k1, -, -, k2, -⟩ := kl_main p P K Ω L M h C _ f g d c rfl
  refine fixes_tower_of_trivial_on_open_subgroup ub p2 ι g (by rw [hs_tr, ← hs_tr L, d]) k1 (exists_commutator_notMem_extension ub p2 ι f d c na h g le_rfl) fS s.1.toRingEquiv ((hs_mem _).1 s.2) (fun u hu => ?_) z fun u _ => u.1.commutes ⟨z, zM⟩
  let u' : ProPGrothendieck.Ge L := ⟨hsC (M1 := L) 1 h u.1, (hs_mem _).2 ((hs_mem u.1).1 u.2)⟩
  have m := H u' hu
  let n : ProPGrothendieck.Ge M := ⟨hsU _ (fx _ m), (hs_mem _).2 ((hs_mem _).1 (s⁻¹ * u' * s * u'⁻¹).2)⟩
  refine ⟨n * u, fun x => ?_, by rw [mul_inv_cancel_right]; exact (k2 n _ fun _ => rfl).2 pP fx m⟩
  show u'.1 (s.1 x) = (s * (s⁻¹ * u' * s * u'⁻¹) * u').1 x
  rw [show s * (s⁻¹ * u' * s * u'⁻¹) * u' = u' * s by group]; rfl
theorem mem_map_unramifiedKernel_of_commutator_mem (pP : p ∈ P) {S : Set Ω} (fS : S.Finite) (s : Ω ≃ₐ[L] Ω) (H : ∀ u ∈ ProPGrothendieck.Ge L, (∀ x ∈ S, u x = x) → s * u * s⁻¹ * u⁻¹ ∈ (NuS L C P).map (ProPGrothendieck.Ge L).subtype)
    (hs : s ∈ ProPGrothendieck.Ge L) : s ∈ (NuS L C P).map (ProPGrothendieck.Ge L).subtype :=
  ⟨⟨s, hs⟩, inv_mem_iff.1 (mem_unramifiedKernel_of_commutator_mem ub p2 ι f d c na pP fS _ fun u hu => (Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective).1 (H u.1 u.2 hu)), rfl⟩
theorem commutator_mem_map_of_open_commutator_mem (pP : p ∈ P) {S : Set Ω} (fS : S.Finite) (s : Ω ≃ₐ[L] Ω) (H : ∀ u ∈ ProPGrothendieck.Ge L, (∀ x ∈ S, u x = x) → s * u * s⁻¹ * u⁻¹ ∈ (NuS L C P).map (ProPGrothendieck.Ge L).subtype)
    (u) (hu : u ∈ ProPGrothendieck.Ge L) : s * u * s⁻¹ * u⁻¹ ∈ (NuS L C P).map (ProPGrothendieck.Ge L).subtype := by
  have n1 := Ge_normal₃ L
  have n2 := (kl_main p P K Ω L L le_rfl C _ f f d c rfl).2.1
  generalize hN : (NuS L C P).map (ProPGrothendieck.Ge L).subtype = N at H n2
  have e : ∀ a b : Ω ≃ₐ[L] Ω, a * b * a⁻¹ * b⁻¹ ∈ N ↔ Commute (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) := fun a b => by
    rw [← QuotientGroup.eq_one_iff, ← commutatorElement_eq_one_iff_commute]; rfl
  subst hN
  refine mem_map_unramifiedKernel_of_commutator_mem ub p2 ι f d c na pP (fS.union (fS.image u)) _ (fun v hv h => (e _ _).2 ?_) (mul_mem (n1.conj_mem _ hu _) (inv_mem hu))
  have h1 := (e _ _).1 (H v hv fun x hx => h x (.inl hx))
  have h2 := ((e _ _).1 (H _ (n1.conj_mem' _ hv u) fun x hx => u.symm_apply_eq.2 (h _ (.inr ⟨x, hx, rfl⟩)))).inv_left.conj (QuotientGroup.mk' _ u)
  have h3 := h1.mul_left (b := _) (by simpa [mul_assoc] using h2)
  simpa [mul_assoc] using h3
end
theorem trivialCentraliserInfiniteImageUp_of (gs : SubPadicGaloisFieldClass) (ubp : UB') : TrivialCentraliserInfiniteImageUp := by
  intro p _ P K Ω _ _ _ _ _ L _ C p2 pP hK f d c na M h D g hD _
  have ι := (gs p K K hK).1
  obtain ⟨S, hS⟩ := id g
  have al : ∀ s : Ω ≃ₐ[L] Ω, (∀ u ∈ ProPGrothendieck.Ge L, (∀ x ∈ M, u x = x) → s * u * s⁻¹ * u⁻¹ ∈ (NuS L C P).map (ProPGrothendieck.Ge L).subtype) → ∀ u ∈ ProPGrothendieck.Ge L, s * u * s⁻¹ * u⁻¹ ∈ (NuS L C P).map (ProPGrothendieck.Ge L).subtype :=
    fun s H => commutator_mem_map_of_open_commutator_mem ubp p2 ι f d c na pP S.finite_toSet s fun u hu hx => H u hu (hS ▸ hs_fix u hx)
  have n1 := Ge_normal₃ L
  refine ⟨exists_commutator_notMem_extension ubp p2 ι f d c na h g hD, fun iu U => ?_, fun s H => ⟨fun u => ?_, mem_map_unramifiedKernel_of_commutator_mem ubp p2 ι f d c na pP S.finite_toSet s fun u hu _ => al s H u hu⟩⟩
  · classical
    obtain ⟨B, hB⟩ := hs_fin U.mem_nhds_one
    obtain ⟨s, hs, H⟩ := iu ⟨_root_.fixingSubgroup _ ((B ∪ S : Finset Ω) : Set Ω), by
      convert isOpen_fixing_finset (L := L) (B ∪ S) using 1
      exact Set.ext fun _ => mem_fixingSubgroup_iff _⟩
    replace hs : ∀ x ∈ B ∪ S, s x = x := (_root_.mem_fixingSubgroup_iff _).1 hs
    have hM : ∀ z ∈ M, s z = z := hS ▸ hs_fix s fun x hx => hs x (Finset.mem_union_right _ hx)
    refine ⟨hsU s hM, hB _ fun x hx => hs x (Finset.mem_union_left _ hx), fun t ht => ?_⟩
    by_contra! ab
    obtain ⟨u, hu, n⟩ := H (hsC (M1 := L) 1 h t) ((hs_mem _).2 ((hs_mem t).1 ht))
    refine n (al _ (fun v hv hx => ?_) u hu)
    obtain ⟨w, hw, e⟩ := ab (hsU v hx) ((hs_mem _).2 ((hs_mem v).1 hv))
    have e2 := congrArg (hsC (M1 := L) 1 h) e
    simp only [map_mul, map_inv] at e2
    rw [show hsC (M1 := L) 1 h (hsU s hM) = s from rfl, show hsC (M1 := L) 1 h (hsU v hx) = v from rfl] at e2
    rw [← e2]
    exact ⟨⟨_, (hs_mem _).2 ((hs_mem w.1).1 w.2)⟩, mem_unramifiedKernel_of_extension f d c h g hD w _ (fun _ => rfl) hw, rfl⟩
  · have n2 := (kl_main p P K Ω L L le_rfl C _ f f d c rfl).2.1
    have m := al s H u.1 u.2
    have m' := n2.conj_mem' _ (inv_mem m) s
    rw [show s⁻¹ * (s * u.1 * s⁻¹ * u.1⁻¹)⁻¹ * s = s⁻¹ * u.1 * s * u.1⁻¹ by group] at m'
    exact ⟨⟨_, n1.conj_mem _ u.2 s⟩, ⟨_, n1.conj_mem' _ u.2 s⟩, fun x => ⟨congrArg (fun y => s (u.1 y)) (s.symm_apply_apply x), (s.apply_symm_apply _).symm⟩,
      (Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective).1 m, (Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective).1 m'⟩
end ProPGrothendieck.HyperbolicCurves
