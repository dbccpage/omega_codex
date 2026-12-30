import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LargestProPQuotient

noncomputable section
namespace ProPGrothendieck.OpenImageReduction
open AbsoluteGrothendieck Subgroup ProPGrothendieck.ProSigmaSurfaceGroups
section
variable {p : ℕ} [hp : Fact p.Prime] {Γ F : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [Group F] [TopologicalSpace F] [T2Space F]
theorem actsOnExteriorPowerBy_iff_of_quotient_key (q : Γ →* F) (qc : Continuous q) {A : Subgroup Γ} {B : Subgroup F} (o : IsOpen (A : Set Γ)) (hA : ∀ v, v ∈ A ↔ q v ∈ B) (hB : B ≤ q.range)
    (k : ∀ x : A, q x = 1 → x ∈ primeSetResidualKernel {p} {1}) {d : Γ → Γ} {μ : F → F} (e : ∀ v, q (d v) = μ (q v)) (n u) : ActsOnExteriorPowerBy p A n d u ↔ ActsOnExteriorPowerBy p B n μ u := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 (A.isClosed_of_isOpen o).isCompact
  let f : A →* B := (q.comp A.subtype).codRestrict B fun x => (hA _).1 x.2
  have fc : Continuous f := (qc.comp continuous_subtype_val).subtype_mk _
  have fs : Function.Surjective f := fun y => let ⟨x, h⟩ := hB y.2; ⟨⟨x, (hA _).2 (h ▸ y.2)⟩, Subtype.ext h⟩
  have z : ∀ (x : A) h h', (⟨μ (f x), h⟩ : B) = f ⟨d x, h'⟩ := fun x _ _ => Subtype.ext (e x).symm
  refine ⟨fun ⟨h, H⟩ => ⟨fun y hy => ?_, fun l y c => ?_⟩, fun ⟨h, H⟩ => ⟨fun x hx => (hA _).2 (e x ▸ h _ ((hA _).1 hx)), fun l x c => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hB hy
    exact e x ▸ (hA _).1 (h x ((hA _).2 hy))
  · obtain ⟨x, rfl⟩ := fs.comp_left y
    simp only [Function.comp_apply, z _ _ (h _ (x _).2)]
    exact H (fun i => (l i).comp f) x fun i => (c i).comp fc
  · choose L hL using fun i => exists_comp_eq_of_ker_le f fs (l i) fun x m => primeSetResidualKernel_le_ker_padic _ (c i) (k x (congrArg Subtype.val m))
    obtain rfl : l = fun i => (L i).comp f := funext fun i => (hL i).symm
    have := H L (f ∘ x) fun i => (fc.isClosedMap.isQuotientMap fc fs).continuous_iff.2 (c i)
    simp only [Function.comp_apply, z _ _ ((hA _).2 (e _ ▸ h _ ((hA _).1 (x _).2)))] at this
    exact this
theorem index_eq_pow_iff_primes_mem_singleton {U : Subgroup Γ} (o : IsOpen (U : Set Γ)) : (∃ a, U.index = p ^ a) ↔ ∀ q, q.Prime → q ∣ U.index → q ∈ ({p} : Set ℕ) :=
  have := quotient_finite_of_isOpen _ o
  ⟨fun ⟨_, e⟩ _ u v => (Nat.prime_dvd_prime_iff_eq u hp.1).1 (u.dvd_of_dvd_pow (e ▸ v)),
    fun h => ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd index_ne_zero_of_finite fun u v => h _ u v⟩⟩
theorem dt_comap_iff [T2Space Γ] (q : Γ →* F) (qc : Continuous q) (qs : Function.Surjective q) (k : q.ker = primeSetResidualKernel {p} {1}) {B : Subgroup F} (o : IsOpen (B : Set F))
    {d : Γ → Γ} {μ : F → F} (e : ∀ v, q (d v) = μ (q v)) (n u) : ActsOnExteriorPowerBy p (B.comap q) n d u ↔ ActsOnExteriorPowerBy p B n μ u :=
  have o' : IsOpen (B.comap q : Set Γ) := o.preimage qc
  have : CompactSpace (B.comap q) := isCompact_iff_compactSpace.1 (isClosed_of_isOpen _ o').isCompact
  actsOnExteriorPowerBy_iff_of_quotient_key q qc o' (fun _ => Iff.rfl) (fun y _ => qs y) (fun _ m => klB (J := {1}) (B.comap q).subtype continuous_subtype_val Subtype.val_injective
    (by rwa [range_subtype]) (by rw [range_subtype, ← k]; exact ker_le_comap _ _) (by simp) (fun x h => (Subtype.ext h : x = 1)) le_rfl (k.le m)) e n u
end

theorem dt : LevelProPQuotientSubgroups := by
  intro p hp P Q _ _ _ _ _ _ _ F _ _ _ _ _ _ V q o hq
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen o).isCompact
  have k : q.ker = primeSetResidualKernel {p} {1} := SetLike.ext fun x => (hq.2.2 x).trans ⟨fun h => mem_sInf.2 fun U u => h U u.1 u.2.1 ((index_eq_pow_iff_primes_mem_singleton u.2.1).2 u.2.2.1),
    fun h U a b c => mem_sInf.1 h U ⟨a, b, (index_eq_pow_iff_primes_mem_singleton b).1 c, Set.singleton_subset_iff.2 (one_mem _)⟩⟩
  have s : ∀ A : Subgroup V, (A.map V.subtype).subgroupOf V = A := comap_map_eq_self_of_injective V.subtype_injective
  refine ⟨fun O => ⟨fun ⟨a, b, c, d⟩ => ?_, ?_⟩, fun B a b => ⟨fun r => ?_, fun n c μ u h => ?_⟩⟩
  · have b' : IsOpen (O.subgroupOf V : Set V) := b.preimage continuous_subtype_val
    refine ⟨(O.subgroupOf V).map q, res_open q hq.1 hq.2.1 b', c.map q hq.2.1, ?_⟩
    rw [comap_map_eq_self fun x m => (hq.2.2 x).1 m _ c b' d, map_subgroupOf_eq_of_le a]
  · rintro ⟨B, a, b, rfl⟩
    refine ⟨map_subtype_le _, o.isOpenMap_subtype_val _ (a.preimage hq.1), by rw [s]; infer_instance, ?_⟩
    rw [relIndex, s, index_comap_of_surjective _ hq.2.1]
    exact ((ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q V o).2 F q hq).1 B a b
  · simp only [FreeGroupTowers.rk, Nat.add_sub_cancel]
    rw [← mul_assoc, ← relIndex_mul_index (map_subtype_le _), relIndex, s, index_comap_of_surjective _ hq.2.1]
  · choose d d1 d2 using h
    exact (actsOnExteriorPowerBy_iff_of_quotient_key V.subtype continuous_subtype_val (a.preimage hq.1) (fun _ => (mem_map_iff_mem V.subtype_injective).symm) (map_le_range _ _)
      (fun x m => by rw [show x = 1 from Subtype.ext (Subtype.ext m)]; exact one_mem _) d1 n u).symm.trans (dt_comap_iff q hq.1 hq.2.1 k a d2 n u)
end ProPGrothendieck.OpenImageReduction
