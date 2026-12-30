import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.ElementaryQuotients

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Subgroup
variable {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ'] {P P' : Set ℕ} {J : Set Γ} {J' : Set Γ'} (ρ : Γ' →* Γ) (c : Continuous ρ)
def primeSetResidualKernel (P : Set ℕ) (J : Set Γ) : Subgroup Γ := sInf {U | U.Normal ∧ IsOpen (U : Set Γ) ∧ (∀ q, q.Prime → q ∣ U.index → q ∈ P) ∧ J ⊆ U}
include c
theorem klA (j : J' ⊆ ρ ⁻¹' J) {t} (m : t ∈ primeSetResidualKernel P J') : ρ t ∈ primeSetResidualKernel P J := mem_sInf.2 fun U ⟨_, a, b, d⟩ => mem_sInf.1 m (U.comap ρ) ⟨inferInstance, a.preimage c,
  fun q u v => b q u (v.trans (by rw [index_comap]; exact relIndex_dvd_index_of_normal ..)), fun _ o => d (j o)⟩
theorem klB [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [IsTopologicalGroup Γ'] [CompactSpace Γ'] (i : Function.Injective ρ) (o : IsOpen (ρ.range : Set Γ)) (r : primeSetResidualKernel P J ≤ ρ.range)
    (s : ∀ δ ∈ J, ∀ g, g * δ * g⁻¹ ∈ J) (j : ρ ⁻¹' J ⊆ J') (p : P' ⊆ P) {t} (m : ρ t ∈ primeSetResidualKernel P J) : t ∈ primeSetResidualKernel P' J' := mem_sInf.2 fun N ⟨_, a, b, d⟩ => by
  let A := {U : Subgroup Γ | U.Normal ∧ IsOpen (U : Set Γ) ∧ (∀ q, q.Prime → q ∣ U.index → q ∈ P) ∧ J ⊆ U}
  have : Nonempty A := ⟨⟨⊤, inferInstance, isOpen_univ, fun q u v => (u.not_dvd_one (by simpa using v)).elim, fun _ _ => trivial⟩⟩
  obtain ⟨⟨W, _, w1, w2, w3⟩, w⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed (o.isClosed_compl.isCompact) (fun U : A => (U.1 : Set Γ)) (fun U => U.1.isClosed_of_isOpen U.2.2.1)
    (Set.eq_empty_of_forall_notMem fun x u => u.1 (r (mem_sInf.2 fun U v => Set.mem_iInter.1 u.2 ⟨U, v⟩))) fun ⟨U, _, u1, u2, u3⟩ ⟨V, _, v1, v2, v3⟩ =>
      ⟨⟨U ⊓ V, inferInstance, u1.inter v1, fun q u v => by
        rw [← relIndex_mul_index (inf_le_right (a := U)), inf_relIndex_right] at v
        exact (u.dvd_mul.1 v).elim (fun v => u2 q u (v.trans (relIndex_dvd_index_of_normal ..))) (v2 q u), Set.subset_inter u3 v3⟩, fun _ => And.left, fun _ => And.right⟩
  replace w : W ≤ ρ.range := fun x u => by_contra fun n => w.le ⟨n, u⟩
  have := quotient_finite_of_isOpen _ o
  have := quotient_finite_of_isOpen _ a
  have : (N.map ρ).FiniteIndex := ⟨by rw [index_map_of_injective N i]; exact mul_ne_zero index_ne_zero_of_finite index_ne_zero_of_finite⟩
  refine (mem_map_iff_mem i).1 (normalCore_le _ (mem_sInf.1 m (N.map ρ).normalCore ⟨inferInstance, isOpen_of_isClosed_of_finiteIndex _ (normalCore_isClosed _
    (c.isClosedMap _ (N.isClosed_of_isOpen a))), fun q u v => ?_, fun δ u g => let ⟨y, e⟩ := w (w3 (s δ u g)); ⟨y, d (j (show ρ y ∈ J from e ▸ s δ u g)), e⟩⟩))
  have := Fact.mk u
  obtain ⟨x, e⟩ := exists_prime_orderOf_dvd_card' q v
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  refine (u.dvd_mul.1 (e ▸ orderOf_dvd_of_pow_eq_one (n := W.index * N.index) ?_)).elim (w2 q u) fun v => p (b q u v)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  intro g
  obtain ⟨y, z⟩ := w (Normal.conj_mem ‹_› _ (W.pow_index_mem x) g)
  exact ⟨y ^ N.index, N.pow_index_mem y, by rw [map_pow, z, conj_pow, ← pow_mul]⟩
omit c in
theorem klC {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Infinite G] (h : ProP p G) (b : Big p G)
    (n : ∃ x y : G, x * y ≠ y * x) {U : Subgroup G} (o : IsOpen (U : Set G)) : ∃ x ∈ U, ∃ y ∈ U, x * y ≠ y * x := by
  obtain rfl | e := eq_or_ne U ⊤
  · simpa using n
  have := quotient_finite_of_isOpen _ o
  obtain ⟨χ, c, y, d⟩ := exists_locallyConstant_zmod_character_ne_one h (N := U) fun z => index_ne_zero_of_finite (H := U) (by rw [z, index_bot, Nat.card_eq_zero_of_infinite])
  obtain ⟨g, m, α, β, x, r, s⟩ := b U o
  obtain ⟨t, -, t1, t2, u, t3⟩ := exists_locallyConstant_heisenberg_hom r χ c {y} (by have := one_lt_index_of_ne_top e; rw [Finset.card_singleton]; omega)
  refine ⟨y, y.2, u, u.2, fun z => mul_ne_zero (show (χ y).toAdd ≠ 0 from d) t3 ?_⟩
  have := congrArg (fun v => (t v).c) (Subtype.ext z : y * u = u * y)
  simp only [map_mul, heisenberg_mul_def₂, t2 y (Finset.mem_singleton_self y), t1 y, smul_eq_mul] at this
  linear_combination this
end ProPGrothendieck
