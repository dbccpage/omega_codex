import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.InducedModule.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PointsLattices
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
variable {p N : ℕ} [Fact p.Prime] {K G M : Type} [Field K] [NumberField K] [Group G] [AddCommGroup M] (X : Side p K) {S 𝔲 : Set (Pl K)} {J : Subgroup G}

theorem neat_of_one_place {v} (hv : v ∈ wild p K) (odd : p ≠ 2) {γ : GeneralLinearOver K N} {a : GA K N} (m : part {v} (a⁻¹ * rat γ * a) ∈ cong p K N) {n : ℕ} (n0 : n ≠ 0) {x : Fin N → K}
    (h : (γ ^ n).val *ᵥ x = x) : γ.val *ᵥ x = x := by
  let ι := algebraMap K (v.adicCompletion K)
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap ι.injective
  have key (g : Matrix (Fin N) (Fin N) K) : ι.mapMatrix g *ᵥ (ι ∘ x) = ι ∘ x ↔ g *ᵥ x = x := by
    simp only [funext_iff, RingHom.mapMatrix_apply, ← RingHom.map_mulVec, Function.comp_apply, ι.injective.eq_iff]
  obtain ⟨t, ht⟩ : ∃ t : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers K),
      (v.adicCompletionIntegers K).subtype.mapMatrix (1 + (p : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers K)) * t) =
        (evG v (part {v} (a⁻¹ * rat γ * a))).val := by
    generalize part {v} (a⁻¹ * rat γ * a) = u at m
    choose t ht e using fun i j => exists_eq_mul.2 ((mem_cong.1 m).2 i j)
    have : u.val - 1 = p • of t := Matrix.ext fun i j => (e i j).trans (nsmul_eq_mul _ _).symm
    refine ⟨of fun i j => ⟨ev v (t i j), ht i j v⟩, ?_⟩
    rw [val_evalGL, ← RingHom.mapMatrix_apply, eq_add_of_sub_eq' this, nsmul_eq_mul]
    simp only [map_add, map_one, map_mul, map_natCast]; rfl
  obtain ⟨f, e⟩ : ∃ f : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers K) →+* Matrix (Fin N) (Fin N) (v.adicCompletion K),
      f (1 + p * t) = ι.mapMatrix γ.val := by
    refine ⟨(MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (evG v a))).comp (v.adicCompletionIntegers K).subtype.mapMatrix, ?_⟩
    rw [RingHom.comp_apply, ht]
    exact congrArg Units.val (show evG v a * evG v (part {v} (a⁻¹ * rat γ * a)) * (evG v a)⁻¹ = evG v (rat γ) by generalize rat γ = g; simp [mul_assoc])
  rw [← key, ← e]
  refine EpsilonCharacter.fixed_of_pow odd (fun u => (mem_wild.1 hv).ne ?_) f t n0 (by rwa [e, ← map_pow, key])
  rw [← ArtinSoluble.Z.K.Ad.v_alg, map_natCast]
  exact (Valuation.valuationSubring.integers Valued.v).one_of_isUnit u

theorem finsum_quotient_out_mul_left (F : G → M) (h : ∀ g, ∀ j ∈ J, F (g * j) = F g) (x : G) : ∑ᶠ q : G ⧸ J, F (x * q.out) = ∑ᶠ q : G ⧸ J, F q.out := by
  refine .trans (finsum_congr fun q => ?_) (finsum_comp_equiv (MulAction.toPerm x))
  obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul J (x * q.out)
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out _ _ q, smul_eq_mul, e, h _ _ j.2]

variable [TopologicalSpace G]

theorem exists_cosets [IsTopologicalGroup G] (o : IsOpen (J : Set G)) {C : Set G} (c : IsCompact C) : ∃ s : Finset (G ⧸ J), ∀ q ∉ s, q.out ∉ C :=
  have := QuotientGroup.discreteTopology o
  ⟨(c.image (QuotientGroup.continuous_mk (N := J))).finite_of_discrete.toFinset, fun q n m => n ((Set.Finite.mem_toFinset _).2 ⟨_, m, q.out_eq'⟩)⟩

theorem finsum_eq_sum_of_eq_zero {ι : Type} (s : Finset ι) {F : ι → M} (h : ∀ i ∉ s, F i = 0) : ∑ᶠ i, F i = ∑ i ∈ s, F i :=
  finsum_eq_sum_of_support_subset _ (support_subset_iff'.2 h)

namespace At
variable (L : At N G 𝔲) (g : G) {a : GA K N}

attribute [simp] loc_inc

@[simp] theorem part_inc : part 𝔲 (L.inc g) = L.inc g := by rw [← L.inc_loc, L.loc_inc]
theorem part_le (le : 𝔲 ⊆ S) : part S (L.inc g) = L.inc g := by rw [← L.part_inc, part_part, Set.inter_eq_right.2 le]
theorem part_off (le : 𝔲 ⊆ S) : part Sᶜ (L.inc g) = 1 := by rw [← L.part_le g le, part_part]; simp
@[simp] theorem part_compl : part 𝔲ᶜ (L.inc g) = 1 := L.part_off g subset_rfl
theorem loc_eq {b} (h : part 𝔲 a = part 𝔲 b) : L.loc a = L.loc b := by rw [← L.loc_inc (L.loc a), L.inc_loc, h, ← L.inc_loc, L.loc_inc]
theorem loc_one (h : part 𝔲 a = 1) : L.loc a = 1 := (L.loc_eq (b := 1) (by simpa)).trans (map_one _)
theorem loc_part (le : 𝔲 ⊆ S) : L.loc (part S a) = L.loc a := L.loc_eq (by rw [part_part, Set.inter_eq_left.2 le])
theorem comm (h : part 𝔲 a = 1) : a * L.inc g = L.inc g * a := by rw [Tr.eq_iff 𝔲]; simp [h]
theorem split (a) : part 𝔲ᶜ a * L.inc (L.loc a) = a := by rw [L.inc_loc, Tr.eq_iff 𝔲]; simp [part_part]

theorem closed : IsClosedEmbedding L.inc := LeftInverse.isClosedEmbedding L.loc_inc L.cont_loc L.cont_inc

variable (p J) in
def lev : Subgroup (GA K N) := J.comap L.loc ⊓ off 𝔲 (cong p K N)

theorem mem_off_lev (le : 𝔲 ⊆ S) : a ∈ off (S \ 𝔲) (L.lev p J) ↔ L.loc a ∈ J ∧ a ∈ off S (cong p K N) := by
  have : 𝔲ᶜ ∩ (S \ 𝔲)ᶜ = Sᶜ := by rw [← Set.compl_union, Set.union_diff_cancel le]
  simp only [lev, mem_off, Subgroup.mem_inf, Subgroup.mem_comap, part_part, this, L.loc_part (S := (S \ 𝔲)ᶜ) fun _ m k => k.2 m]

theorem isLvl (hS : IsLev p S) (le : 𝔲 ⊆ S) (ne : ¬ wild p K ⊆ 𝔲) (hJ : Kron.IsTest .univ (J : Set G)) : IsLvl X S 𝔲 (L.lev p J) := by
  have o : IsOpen (L.lev p J : Set (GA K N)) := (hJ.2.preimage L.cont_loc).inter (Tr.isOpen_off isLv_congruence_group)
  have c : IsCompact (L.lev p J : Set (GA K N)) := ((isCompact_cong (p := p)).mul (hJ.1.image L.cont_inc)).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ o)
    fun a m => ⟨_, mem_off.1 m.2, _, ⟨_, m.1, rfl⟩, L.split a⟩
  obtain ⟨v, hv, n⟩ := Set.not_subset.1 ne
  refine ⟨hS, le, o, c, fun u => by simp [lev, mem_off, part_part, L.loc_part subset_rfl], fun a => ⟨?_, fun γ h k x => neat_of_one_place hv X.odd (a := X.nat a) ?_ k.succ_ne_zero⟩⟩
  · generalize L.lev p J = U at o c
    rw [← EpsilonCharacter.comap_cong_one X, show stab X.latAct [a • (U : Set (GA K N))] = (U.comap (MulAut.conj a⁻¹).toMonoidHom).comap X.emb from
      Subgroup.ext fun γ => EpsilonCharacter.mem_stab_coset X]
    let e := (Homeomorph.mulLeft a⁻¹).trans (.mulRight a)
    exact ⟨⟨Subgroup.relIndex_comap_ne_zero _ (EpsilonCharacter.relIndex_ne (o.preimage e.continuous) isCompact_cong)⟩, ⟨Subgroup.relIndex_comap_ne_zero _
      (EpsilonCharacter.relIndex_ne isOpen_cong (e.isCompact_preimage.2 c))⟩⟩
  · have := part_mem_cong {v} (nat_mem_cong X (mem_off.1 ((EpsilonCharacter.mem_stab_coset X).1 h).2))
    rw [X.nat_part, part_part, Set.inter_eq_left.2 (Set.singleton_subset_iff.2 n)] at this
    simpa [Side.emb, X.nat_nat] using this

end ArtinAllFields.EF.Op.TestVectors₂.At
