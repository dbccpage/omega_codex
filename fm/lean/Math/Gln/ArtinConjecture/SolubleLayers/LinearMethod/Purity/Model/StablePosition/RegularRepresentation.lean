import Mathlib
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.StablePosition
open Module Function
variable {k : Type} [Field k] [CharZero k]

section
variable {A : Type} [Ring A] [Algebra k A] [IsSemisimpleRing A] [FiniteDimensional k A]
  (M : Type) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]
  (M' : Type) [AddCommGroup M'] [Module k M'] [Module A M'] [IsScalarTower k A M'] [FiniteDimensional k M']

variable (k) in
def chr (x : A) : k := LinearMap.trace k M (Algebra.lsmul k k M x)

variable (k) in
theorem split (I : Ideal A) [IsSimpleModule A I] (h : ¬ I ≤ annihilator A M) : ∃ (N : Submodule A M) (_ : (I × N) ≃ₗ[A] M),
    FiniteDimensional k N ∧ finrank k N < finrank k M ∧ ∀ x : A, chr k M x = chr k I x + chr k N x := by
  obtain ⟨x, hx, n⟩ := Set.not_subset.1 h
  obtain ⟨m, n⟩ := not_forall.1 (mt mem_annihilator.2 n)
  let f := LinearMap.toSpanSingleton A M m ∘ₗ I.subtype
  obtain ⟨N, c⟩ := exists_isCompl (LinearMap.range f)
  have e := ((LinearEquiv.ofInjective f (f.injective_of_ne_zero fun z => n (LinearMap.congr_fun z ⟨x, hx⟩))).prodCongr (.refl A N)).trans
    (Submodule.prodEquivOfIsCompl _ _ c)
  have fin : FiniteDimensional k N := .of_injective (N.subtype.restrictScalars k) Subtype.val_injective
  have : FiniteDimensional k I := .of_injective (I.subtype.restrictScalars k) Subtype.val_injective
  have := IsSimpleModule.nontrivial A I
  refine ⟨N, e, fin, ?_, fun x => ?_⟩
  · rw [← (e.restrictScalars k).finrank_eq, finrank_prod]; exact lt_add_of_pos_left _ finrank_pos
  rw [chr, chr, chr, ← LinearMap.trace_prodMap', ← LinearMap.trace_conj' _ (e.restrictScalars k)]
  exact congrArg _ (LinearMap.ext fun m => show x • m = e (x • e.symm m) by simp)

theorem equiv_of_chr (h : ∀ x : A, chr k M x = chr k M' x) : Nonempty (M ≃ₗ[A] M') := by
  induction hn : finrank k M using Nat.strong_induction_on generalizing M M' with | _ n ih => ?_
  have ann : annihilator A M = annihilator A M' := eq_of_forall_le_iff fun I => by
    obtain ⟨e, he, rfl⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
    have := iff_of_eq (congrArg (· = 0) (h e))
    rw [chr, chr, LinearMap.IsIdempotentElem.trace_eq_zero_iff (he.map _), LinearMap.IsIdempotentElem.trace_eq_zero_iff (he.map _)] at this
    simpa [Ideal.span_le, mem_annihilator, LinearMap.ext_iff] using this
  by_cases t : annihilator A M = ⊤
  · have := annihilator_eq_top_iff.1 t
    have := annihilator_eq_top_iff.1 (ann ▸ t)
    exact ⟨.ofSubsingleton _ _⟩
  rw [eq_top_iff, ← IsSemisimpleModule.sSup_simples_eq_top, sSup_le_iff] at t
  obtain ⟨I, _ : IsSimpleModule A I, t⟩ := not_forall₂.1 t
  obtain ⟨N, e, _, lt, a⟩ := split k M I t
  obtain ⟨N', e', _, -, b⟩ := split k M' I (ann ▸ t)
  exact (ih _ (hn ▸ lt) N N' (by simpa only [a, b, add_right_inj] using h) rfl).map fun f => e.symm ≪≫ₗ (LinearEquiv.refl A I).prodCongr f ≪≫ₗ e'
end

variable [IsAlgClosed k] {V Q G : Type} [AddCommGroup V] [Module k V] [Group Q] [Finite Q] [Group G] {a : ℕ}

open Polynomial in
theorem trace_zero [FiniteDimensional k V] {f : End k V} {n : ℕ} (n1 : 1 < n) (d : finrank k V = a * n)
    (h : ∀ ζ : k, ζ ^ n = 1 → a ≤ finrank k (f.eigenspace ζ)) : LinearMap.trace k V f = 0 := by
  classical
  have : NeZero n := .of_gt n1
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  have : a • nthRoots n (1 : k) = f.charpoly.roots := Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun x => by
    rw [Multiset.count_nsmul, Multiset.count_eq_of_nodup z.nthRoots_one_nodup]; split_ifs with m
    · simpa using (h x ((mem_nthRoots (NeZero.pos n)).1 m)).trans (f.finrank_eigenspace_le x)
    · simp) (by rw [Multiset.card_nsmul, z.card_nthRoots_one, ← d, ← f.charpoly_natDegree]; exact card_roots' _)
  rw [End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _), ← this, Multiset.sum_nsmul, z.nthRoots_eq (one_pow n)]
  simp only [mul_one]
  exact smul_eq_zero_of_right _ (z.geom_sum_eq_zero n1)

theorem exists_gens [FiniteDimensional k V] (ρ : Representation k Q V) (d : finrank k V = a * Nat.card Q) (h : ∀ q ≠ 1, LinearMap.trace k V (ρ q) = 0) :
    ∃ y : Fin a → V, ∀ P : Submodule k V, (∀ q j, ρ q (y j) ∈ P) → ∀ v, v ∈ P := by
  classical
  have := Fintype.ofFinite Q
  let _ := Module.compHom V ρ.asAlgebraHom.toRingHom
  have sm : ∀ (x : MonoidAlgebra k Q) (v : V), x • v = ρ.asAlgebraHom x v := fun _ _ => rfl
  have : IsScalarTower k (MonoidAlgebra k Q) V := ⟨by simp [sm]⟩
  obtain ⟨e⟩ := equiv_of_chr (k := k) (A := MonoidAlgebra k Q) (Fin a → MonoidAlgebra k Q) V fun x => by
    induction x using MonoidAlgebra.induction_on
    rotate_left
    · simp_all only [chr, map_add]
    · simp_all only [chr, map_smul]
    rename_i q
    rw [chr, chr, show Algebra.lsmul k k V (MonoidAlgebra.of k Q q) = ρ q by ext; simp [sm],
      LinearMap.trace_eq_matrix_trace k (Pi.basis fun _ => MonoidAlgebra.basis Q k)]
    obtain rfl | n := eq_or_ne q 1
    · simp only [map_one]; simp [d]
    rw [h q n]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := (MonoidAlgebra.basis Q k).repr_self_apply (q * i.2) i.2
    simpa [LinearMap.toMatrix_apply, n] using this
  refine ⟨fun j => e (Pi.single j 1), fun P m => e.surjective.forall.2 fun x => ?_⟩
  rw [pi_eq_sum_univ' x, map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul]
  induction x j using MonoidAlgebra.induction_on
  · simp [sm, m]
  · rw [add_smul]; exact add_mem ‹_› ‹_›
  · rw [smul_assoc]; exact P.smul_mem _ ‹_›

theorem generated (ρ : Representation k G V) (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] {T : Submodule k V} [FiniteDimensional k T]
    (st : ∀ q : G ⧸ N, ∀ x ∈ T, ρ q.out x ∈ T) (triv : ∀ g ∈ N, ∀ x ∈ T, ρ g x = x) (d : finrank k T = a * N.index)
    (h : ∀ (U : Subgroup (G ⧸ N)) (ψ : U →* kˣ), ∃ E ≤ T, finrank k E = a * U.index ∧ ∀ (g : G) m, ∀ x ∈ E, (ψ ⟨g, m⟩ : k) • ρ g x = x) :
    ∃ y : Fin a → V, ∀ P : Submodule k V, (∀ g j, ρ g (y j) ∈ P) → T ≤ P := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Representation k (G ⧸ N) T, ∀ (g : G) x, τ g x = ρ g x := ⟨QuotientGroup.lift N (ρ.subrepresentation T fun g x m => by
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul N g
    simpa [e, triv n n.2 x m] using st g x m) fun g m => LinearMap.ext fun x => Subtype.ext (triv g m x x.2), fun _ _ => rfl⟩
  obtain ⟨y, hy⟩ := exists_gens τ d fun q n => trace_zero (n := orderOf q) (a := a * (Subgroup.zpowers q).index)
    (lt_of_le_of_ne' (orderOf_pos q) (by simpa)) (by rw [d, mul_assoc, ← Nat.card_zpowers, Subgroup.index_mul_card]; rfl) fun ζ z => by
      obtain ⟨ζ, rfl⟩ := IsUnit.of_pow_eq_one z (orderOf_pos q).ne'
      obtain ⟨ψ, e⟩ : ∃ ψ : Subgroup.zpowers q →* kˣ, ψ ⟨q, Subgroup.mem_zpowers q⟩ = ζ⁻¹ := ⟨_, monoidHomOfForallMemZpowers_apply_gen
        (by rintro ⟨_, n, rfl⟩; exact ⟨n, rfl⟩) (by simpa using orderOf_dvd_of_pow_eq_one (x := ζ) (Units.ext z))⟩
      obtain ⟨E, le, d, h⟩ := h _ ψ
      rw [← d, ← (Submodule.comapSubtypeEquivOfLe le).finrank_eq]
      refine Submodule.finrank_mono fun x m => End.mem_eigenspace_iff.2 (Subtype.ext ?_)
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      simpa [e, hτ, inv_smul_eq_iff₀] using h g (Subgroup.mem_zpowers _) x m
  exact ⟨(y ·), fun P m v hv => hy (P.comap T.subtype) (QuotientGroup.mk_surjective.forall.2 (by simpa [hτ] using m)) ⟨v, hv⟩⟩

end ArtinSoluble.L.Purity₂.Mod.StablePosition
