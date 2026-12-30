import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.InertiaFixesConstants

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField Cardinal

theorem re_deg {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (F : IntermediateField k Ω) [Algebra.IsAlgebraic F Ω] : Algebra.trdeg k F = Algebra.trdeg k Ω := by
  rw [← trdeg_add_eq k F (A := Ω), trdeg_eq_zero (R := F) (A := Ω), add_zero]

theorem re_fin {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (A : Finset Ω) [Algebra.IsAlgebraic (adjoin k (A : Set Ω)) Ω] : ∃ n : ℕ, Algebra.trdeg k (adjoin k (A : Set Ω)) ≤ n := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (A : Set Ω)) Ω := IntermediateField.isAlgebraic_adjoin_iff_top.1 ‹_›
  exact ⟨A.card, by rw [re_deg]; simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk k (A : Set Ω)⟩

theorem re_cl {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (h : #K ≤ 𝔠) : IsAlgClosed (algebraicClosure K Ω) ∧ #(algebraicClosure K Ω) ≤ 𝔠 :=
  ⟨IsAlgClosure.isAlgClosed K, (Algebra.IsAlgebraic.cardinalMk_le_max K _).trans (max_le h aleph0_le_continuum)⟩

theorem re_ex {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (hk : #k ≤ 𝔠) (v : Ω) :
    ∃ L : IntermediateField k Ω, IsAlgClosed L ∧ #L ≤ 𝔠 ∧ v ∈ L ∧ ∀ x ∈ L, IsAlgebraic k⟮v⟯ x := by
  obtain ⟨a, b⟩ := re_cl (K := k⟮v⟯) (Ω := Ω) ((cardinalMk_adjoin_le k {v}).trans
    (sup_le (sup_le hk (by simpa using one_le_aleph0.trans aleph0_le_continuum)) aleph0_le_continuum))
  exact ⟨(algebraicClosure k⟮v⟯ Ω).restrictScalars k, a, b, (algebraicClosure k⟮v⟯ Ω).algebraMap_mem ⟨v, mem_adjoin_simple_self k v⟩, fun x h => mem_algebraicClosure_iff.1 h⟩

theorem mem_integralClosure_of_subalgebra_subset {k L Ω : Type} [CommRing k] [CommRing L] [CommRing Ω] [Algebra k Ω] [Algebra L Ω] (R : Subalgebra k Ω) (S : Subalgebra L Ω) (hle : ∀ z ∈ R, z ∈ S) {x : Ω}
    (h : x ∈ integralClosure R Ω) : x ∈ integralClosure S Ω := by
  rw [mem_integralClosure_iff] at h ⊢
  exact h.map_of_comp_eq ((algebraMap R Ω).codRestrict S fun z => hle _ z.2) (RingHom.id Ω) (RingHom.ext fun _ => rfl)

section
variable {k L Ω : Type} [Field k] [Field L] [Field Ω] [Algebra k L] [Algebra L Ω] [Algebra k Ω] [IsScalarTower k L Ω] (A : Set Ω)
theorem re_le {x : Ω} (h : x ∈ adjoin k A) : x ∈ adjoin L A :=
  (show adjoin k A ≤ (adjoin L A).restrictScalars k from adjoin_le_iff.2 (subset_adjoin L _)) h

theorem re_alg [Algebra.IsAlgebraic (adjoin k A) Ω] : Algebra.IsAlgebraic (adjoin L A) Ω := by
  let _ : Algebra (adjoin k A) (adjoin L A) := ((SubringClass.subtype (adjoin k A)).codRestrict (adjoin L A) fun z => re_le A z.2).toAlgebra
  have : IsScalarTower (adjoin k A) (adjoin L A) Ω := .of_algebraMap_eq fun _ => rfl
  exact .tower_top (K := adjoin k A) _

theorem re_res [Algebra.IsAlgebraic (adjoin k A) Ω] [Algebra.IsAlgebraic (adjoin L A) Ω] :
    ∃ r : (Ω ≃ₐ[adjoin L A] Ω) →ₜ* (Ω ≃ₐ[adjoin k A] Ω), ∀ e z, r e z = e z := by
  obtain ⟨r, r1, r2⟩ := exists_continuous_hom_algEquiv_of_fixes (L := adjoin k A) (MonoidHom.id (Ω ≃ₐ[adjoin L A] Ω)) continuous_id fun e x => e.commutes ⟨x, re_le A x.2⟩
  exact ⟨⟨r, r1⟩, fun e z => congrArg (fun f : Ω ≃+* Ω => f z) (r2 e)⟩

omit [Algebra k L] [IsScalarTower k L Ω] in
theorem re_up (g : Ω ≃ₐ[adjoin k A] Ω) (h : ∀ x, g (algebraMap L Ω x) = algebraMap L Ω x) : ∃ e : Ω ≃ₐ[adjoin L A] Ω, ∀ z, e z = g z := by
  have g3 : ∀ x ∈ adjoin L A, g x = x := fun x hx => by
    induction hx using adjoin_induction with
    | mem x hx => exact g.commutes ⟨x, subset_adjoin _ _ hx⟩
    | algebraMap x => exact h x
    | add x y _ _ a b => rw [map_add, a, b]
    | mul x y _ _ a b => rw [map_mul, a, b]
    | inv x _ a => rw [map_inv₀, a]
  exact ⟨.ofRingEquiv (f := g.toRingEquiv) fun x => g3 _ x.2, fun _ => rfl⟩

theorem re_int {x : Ω} (h : x ∈ integralClosure (Algebra.adjoin k A) Ω) : x ∈ integralClosure (Algebra.adjoin L A) Ω :=
  mem_integralClosure_of_subalgebra_subset _ _ (fun _ hz => (show Algebra.adjoin k A ≤ (Algebra.adjoin L A).restrictScalars k from Algebra.adjoin_le (Algebra.subset_adjoin (R := L))) hz) h

theorem re_dn [Algebra.IsAlgebraic (adjoin k A) Ω] [Algebra.IsAlgebraic (adjoin L A) Ω] [Algebra.Transcendental k L] (n : ℕ)
    (a2 : Algebra.trdeg k (adjoin k A) ≤ ((n + 1 : ℕ) : Cardinal)) : Algebra.trdeg L (adjoin L A) ≤ n := by
  have a1 : 1 ≤ Algebra.trdeg k L := Cardinal.one_le_iff_pos.2 (trdeg_pos k L)
  rw [re_deg, ← trdeg_add_eq k L (A := Ω), ← re_deg (adjoin L A), add_comm, Nat.cast_succ] at a2
  exact (Cardinal.add_one_le_add_one_iff).1 ((add_le_add_right a1 _).trans a2)
end

theorem exists_isTranscendenceBasis_extending_image {k L : Type} [Field k] [Field L] [CharZero k] [CharZero L] [Algebra k L] (T : Set k) (hT : IsTranscendenceBasis ℚ ((↑) : T → k)) :
    ∃ T' : Set L, IsTranscendenceBasis ℚ ((↑) : T' → L) ∧ ∀ z ∈ T, algebraMap k L z ∈ T' := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k L
  exact ⟨_, (hT.sumElim_comp ht).to_subtype_range, fun z h => ⟨.inr ⟨z, h⟩, rfl⟩⟩

theorem exists_maximal_sub_mem_of_ne_top {Ω X X' : Type} [CommRing Ω] [SetLike X Ω] [SubringClass X Ω] [SetLike X' Ω] [SubringClass X' Ω] {S : X} {S' : X'} (h : ∀ z ∈ S', z ∈ S) (s : Ω → Ω)
    (n : Ideal S) (hn : n ≠ ⊤) (hs : ∀ y z : S, z.1 = s y → z - y ∈ n) : ∃ m : Ideal S', m.IsMaximal ∧ ∀ y z : S', z.1 = s y → z - y ∈ m := by
  let φ : S' →+* S := (SubringClass.subtype S').codRestrict S fun z => h _ z.2
  obtain ⟨m, h1, h2⟩ := (n.comap φ).exists_le_maximal (Ideal.comap_ne_top φ hn)
  refine ⟨m, h1, fun y z hz => h2 ?_⟩
  rw [Ideal.mem_comap, map_sub]
  exact hs _ _ hz

theorem re_ex' {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (hk : #k ≤ 𝔠) (v : Ω) (hv : Transcendental k v) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (_ : Algebra k L) (_ : Algebra L Ω), IsScalarTower k L Ω ∧ Algebra.Transcendental k L ∧ #L ≤ 𝔠 ∧ ∀ x, IsAlgebraic k⟮v⟯ (algebraMap L Ω x) := by
  obtain ⟨L, a, hL, l1, l2⟩ := re_ex hk v
  exact ⟨L, inferInstance, charZero_of_injective_algebraMap (algebraMap k L).injective, a, inferInstance, inferInstance, inferInstance,
    ⟨⟨⟨v, l1⟩, fun h => hv (h.algebraMap (A := Ω))⟩⟩, hL, fun x => l2 _ x.2⟩

theorem re_step (zl : GenericFibreSurjective) (rc : WeightedBaseCurveCase) (r0 : R0) (n : ℕ) (ih : WeightedBaseInDimension (· ≤ (n : Cardinal))) : WeightedBaseInDimension (· ≤ ((n + 1 : ℕ) : Cardinal)) := by
  intro k Ω B _ _ _ _ _ _ F _ A _ _ _ ρ hk hF hu p _ T S hn hT hp
  by_cases h0 : Algebra.trdeg k F = 0
  · exact r0 k Ω B F A ρ hk hF hu p T S h0 hT hp
  by_cases h1 : Algebra.trdeg k F = 1
  · exact rc k Ω B F A ρ hk hF hu p T S h1 hT hp
  have h2 : 2 ≤ Algebra.trdeg k F := by
    exact Cardinal.two_le_iff_one_lt.2 (lt_of_le_of_ne (Cardinal.one_le_iff_ne_zero.2 h0) (Ne.symm h1))
  obtain ⟨v, -, hv, hz⟩ := zl k Ω B F A ρ hk hF hu h2
  subst hF
  obtain ⟨L, _, _, _, _, _, _, _, hL, l2⟩ := re_ex' hk v hv
  have : Algebra.IsAlgebraic (adjoin L (A : Set Ω)) Ω := re_alg (k := k) _
  obtain ⟨r, r3⟩ := re_res (k := k) (L := L) (A : Set Ω)
  have hr : (ρ.comp r).toMonoidHom.range = ρ.toMonoidHom.range := by
    refine le_antisymm (by rintro _ ⟨g, rfl⟩; exact ⟨r g, rfl⟩) ?_
    rintro _ ⟨g, rfl⟩
    obtain ⟨g', g1, g2⟩ := hz g
    obtain ⟨e, he⟩ := re_up (L := L) _ g' fun x => g2 _ (l2 x)
    exact ⟨e, (congrArg ρ (AlgEquiv.ext fun z => (r3 _ z).trans (he z))).trans g1⟩
  obtain ⟨T', hT', hi⟩ := exists_isTranscendenceBasis_extending_image (L := L) T hT
  rw [← hr] at hp ⊢
  obtain ⟨s, s1, s2, s3⟩ := ih L Ω B _ A (ρ.comp r) hL rfl (fun m hm e he => by
    obtain ⟨m', m1, m2⟩ := exists_maximal_sub_mem_of_ne_top (fun z => re_int (k := k) (L := L) (A : Set Ω)) e m hm.ne_top he
    exact hu m' m1 (r e) fun y z h => m2 y z (h.trans (r3 _ _))) p T' S (re_dn _ n hn) hT' hp
  refine ⟨s, s1, fun z h => ?_, fun a ha => s3 a fun g g' h => ha (r g) (r g') fun z => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k L Ω]
    exact s2 _ (hi z h)
  · rw [r3, r3, h]

theorem re_of : GenericFibreSurjective → WeightedBaseCurveCase → R0 → WeightedBaseAllDimensions := by
  intro zl rc r0
  have H : ∀ n : ℕ, WeightedBaseInDimension (· ≤ (n : Cardinal)) := fun n => by
    induction n with
    | zero => exact fun k Ω B _ _ _ _ _ _ F _ A _ _ _ ρ hk hF hu p _ T S hn => r0 k Ω B F A ρ hk hF hu p T S (by simpa using hn)
    | succ n ih => exact re_step zl rc r0 n ih
  rintro k Ω B _ _ _ _ _ _ F _ A _ _ _ ρ hk rfl hu p _ T S -
  obtain ⟨n, hn⟩ := re_fin (k := k) A
  exact H n k Ω B _ A ρ hk rfl hu p T S hn
end ProPGrothendieck.IR.SingleIrreducibleLayer
