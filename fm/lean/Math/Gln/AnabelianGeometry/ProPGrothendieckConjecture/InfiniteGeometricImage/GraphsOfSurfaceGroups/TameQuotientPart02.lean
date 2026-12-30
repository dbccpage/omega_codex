import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.TameQuotientDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part03.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

open private smul_eq_self_of_smul_sub_mem_sq_of_pow_eq_one from AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.Part06
noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open NumberField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.KummerCharacters₂.E ProPGrothendieck.GrothendieckReductions.M.T Filter
open scoped Pointwise Topology
variable {p : ℕ} [hp : Fact p.Prime] {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [IsAlgClosure k K] {w : Ideal (𝓞 K)} (m : w.IsMaximal) (pw : (p : 𝓞 K) ∉ w)
theorem algEquiv_finiteField_eq_pow_card_pow {a b : Type} [Field a] [Field b] [Algebra a b] [Finite b] (g : b ≃ₐ[a] b) : ∃ i, ∀ x, g x = x ^ Nat.card a ^ i := by
  have := Finite.of_injective _ (algebraMap a b).injective
  have : Fact (ringChar a).Prime := ⟨CharP.char_is_prime a _⟩
  exact FiniteField.exists_forall_apply_eq_pow a (ringChar a) b g
theorem isClosed_inertia_algEquiv : IsClosed (w.inertia (K ≃ₐ[k] K) : Set (K ≃ₐ[k] K)) := by
  let : TopologicalSpace (𝓞 K) := ⊥
  have : DiscreteTopology (𝓞 K) := ⟨rfl⟩
  have := gal_cont k K
  rw [show (w.inertia (K ≃ₐ[k] K) : Set (K ≃ₐ[k] K)) = ⋂ x, (fun g => g • x) ⁻¹' {y | y - x ∈ w} from Set.ext fun _ => ⟨fun h => Set.mem_iInter.2 h, fun h => Set.mem_iInter.1 h⟩]
  exact isClosed_iInter fun x => (isClosed_discrete _).preimage (by fun_prop)
include m
theorem exists_inertia_mul_pow_approx {φ g : K ≃ₐ[k] K} (fb : IsFrobeniusElementAt φ w) (o : g • w = w) {U} (u : U ∈ nhds (1 : K ≃ₐ[k] K)) : ∃ (j : ℕ), ∃ i ∈ w.inertia (K ≃ₐ[k] K), g * (i * φ ^ j)⁻¹ ∈ U := by
  obtain ⟨L, _, _, hL⟩ := (krullTopology_mem_nhds_one_iff_of_normal k K _).1 u
  have : NumberField L := .of_module_finite k L
  have : IsGalois k L := ⟨⟩
  let Q := w.comap (algebraMap (𝓞 L) (𝓞 K))
  have hQ : Q.IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w
  have := Ring.HasFiniteQuotients.finiteQuotient (Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField L))
  have ac : ∀ (g : K ≃ₐ[k] K) (x : 𝓞 L), algebraMap _ (𝓞 K) (AlgEquiv.restrictNormalHom L g • x) = g • algebraMap _ (𝓞 K) x := fun g x => Subtype.ext (g.restrictNormal_commutes L x)
  have hv : (Q.under (𝓞 k)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
  let := Ideal.Quotient.field Q
  let := Ideal.Quotient.field (Q.under (𝓞 k))
  obtain ⟨j, e⟩ := algEquiv_finiteField_eq_pow_card_pow (Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 k)) (L ≃ₐ[k] L) ⟨AlgEquiv.restrictNormalHom L g, Ideal.ext fun x => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap, ← map_inv, ac, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, o]; rfl⟩)
  obtain ⟨i, a, b⟩ := (thIS k K L w m).ge (show AlgEquiv.restrictNormalHom L (g * (φ ^ j)⁻¹) ∈ Q.inertia _ from fun x => by
    obtain ⟨x, rfl⟩ := MulAction.surjective (AlgEquiv.restrictNormalHom L (φ ^ j)) x
    have h1 := Ideal.Quotient.eq.1 ((e (Ideal.Quotient.mk Q x)).trans (map_pow _ _ _).symm)
    have h2 : AlgEquiv.restrictNormalHom L (φ ^ j) • x - x ^ Nat.card (𝓞 k ⧸ Q.under (𝓞 k)) ^ j ∈ Q := by
      rw [Ideal.mem_comap, map_sub, ac, map_pow, show Q.under (𝓞 k) = w.comap (algebraMap _ _) from Ideal.comap_comap ..]
      exact tw_pow fb j _
    have := sub_mem h1 h2
    rw [sub_sub_sub_cancel_right] at this
    rwa [smul_smul, ← map_mul, inv_mul_cancel_right])
  exact ⟨j, i, a, hL (by rw [← IntermediateField.restrictNormalHom_ker, SetLike.mem_coe, MonoidHom.mem_ker, mul_inv_rev, ← mul_assoc, map_mul, ← b, map_inv, mul_inv_cancel])⟩
include pw
theorem exists_inertia_generator_mod_prime_to_p {J : Type} [Group J] (ι : J →* K ≃ₐ[k] K) (le : ∀ g, ι g ∈ w.inertia (K ≃ₐ[k] K)) {U} (u : U ∈ nhds (1 : K ≃ₐ[k] K)) : ∃ s : J, ∀ g, ∃ (j n : ℕ), ¬ p ∣ n ∧ ι ((g * (s ^ j)⁻¹) ^ n) ∈ U := by
  obtain ⟨L, _, _, hL⟩ := (krullTopology_mem_nhds_one_iff_of_normal k K _).1 u
  have : NumberField L := .of_module_finite k L
  have : IsGalois k L := ⟨⟩
  let Q := w.comap (algebraMap (𝓞 L) (𝓞 K))
  have hQ : Q.IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w
  have z : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField L)
  obtain ⟨c, h⟩ := exists_tame_inertia_character (G := L ≃ₐ[k] L) z
  let r := ((AlgEquiv.restrictNormalHom L).comp ι).codRestrict _ fun g => (thIS k K L w m).le ⟨_, le g, rfl⟩
  have := Ring.HasFiniteQuotients.finiteQuotient z
  obtain ⟨⟨_, s, rfl⟩, o⟩ := IsCyclic.exists_monoid_generator (α := (c.comp r).toHomUnits.range)
  refine ⟨s, fun g => (o ⟨_, g, rfl⟩).imp fun j e => ?_⟩
  have := h (r (g * (s ^ j)⁻¹)) (congrArg Units.val (show (c.comp r).toHomUnits _ = 1 by rw [map_mul, map_inv, map_pow, mul_inv_eq_one]; exact congrArg Subtype.val e.symm))
  generalize g * _ = g at this
  obtain ⟨a, n, hn, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos (r g).1).ne' p hp.out.ne_one
  have h3 := smul_eq_self_of_smul_sub_mem_sq_of_pow_eq_one _ (pow_mem (r g).2 n) (tw_wild _ (r g).2 this n) (p ^ a) (fun H => pw (by simpa [Q] using hQ.isPrime.mem_of_pow_mem (r := (p : 𝓞 L)) a (by rwa [Nat.cast_pow] at H)))
    (by rw [← pow_mul, mul_comm, ← e, pow_orderOf_eq_one])
  refine ⟨n, hn, hL ((IntermediateField.restrictNormalHom_ker L).le ((map_pow ((AlgEquiv.restrictNormalHom L).comp ι) g n).trans (AlgEquiv.ext fun x => ?_)))⟩
  obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
  rw [map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (congrArg (algebraMap (𝓞 L) L) (h3 u)) (congrArg (algebraMap (𝓞 L) L) (h3 v))
omit m pw hp in
theorem tameQuotientStatement_holds : TameQuotientStatement := by
  classical
  intro p hp k K _ _ _ _ _ w D A _ _ _ ρ m pw le cl fi pp c
  have := isProfiniteGroup_galoisGroup k K
  obtain ⟨φ, fb⟩ := exists_frobenius_of_isMaximal (K := k) w m
  have hy := cyclotomic_frobenius_eq_absNorm₂ m pw fb
  have fr := fun g o U => exists_inertia_mul_pow_approx m (g := g) fb o (U := U)
  have hl : 1 < Ideal.absNorm (w.comap (algebraMap (𝓞 k) (𝓞 K))) := by
    have hv : (w.comap (algebraMap (𝓞 k) (𝓞 K))).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w
    have a := Ideal.absNorm_eq_zero_iff.not.2 (Ring.ne_bot_of_isMaximal_of_not_isField hv (RingOfIntegers.not_isField k))
    have b := Ideal.absNorm_eq_one_iff.not.2 hv.ne_top
    omega
  unfold IsFrobeniusElementAt at fb
  generalize Ideal.absNorm (w.comap (algebraMap (𝓞 k) (𝓞 K))) = N at hy hl fb
  have fw : φ ∈ MulAction.stabilizer _ w := tw_stab (one_pos.trans hl) fb
  have ex : ∃ a, 0 < a ∧ ∃ i ∈ w.inertia (K ≃ₐ[k] K), i * φ ^ a ∈ D := let ⟨a, a0, _, h⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero fi fw; ⟨a, a0, 1, one_mem _, by simpa using h.1⟩
  obtain ⟨a0, i, iI, sD⟩ := Nat.find_spec ex
  have mi := @Nat.find_min' _ _ ex
  generalize Nat.find ex = a at *
  have pr : ∀ (V : OpenNormalSubgroup A) (x : A) (n : ℕ), ¬ p ∣ n → x ^ n ∈ V.toSubgroup → x ∈ V.toSubgroup := fun V x n o h => by
    obtain ⟨e, q⟩ := pp V.toSubgroup V.isOpen inferInstance
    exact (QuotientGroup.eq_one_iff x).1 ((pow_eq_one_iff_of_coprime ((hp.1.coprime_iff_not_dvd.2 o).pow_left e)).1 ⟨(QuotientGroup.eq_one_iff (x ^ _)).2 (q ▸ V.toSubgroup.pow_index_mem x), (QuotientGroup.eq_one_iff (x ^ n)).2 h⟩)
  have nb : ∀ V : OpenNormalSubgroup A, ∃ U ∈ 𝓝 (1 : K ≃ₐ[k] K), ∀ g : D, g.1 ∈ U → ρ g ∈ V.toSubgroup := fun V => (mem_nhds_subtype ..).1 ((V.isOpen.preimage c).mem_nhds (show ρ 1 ∈ V.toSubgroup from map_one ρ ▸ one_mem _))
  have ap : ∀ (S : Set A) x, (∀ V : OpenNormalSubgroup A, ∃ y ∈ S, x * y⁻¹ ∈ V.toSubgroup) → x ∈ closure S := fun S x h => mem_closure_iff.2 fun O o xO => by
    obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.preimage (continuous_mul_const x)) (by simpa using xO)
    obtain ⟨y, u, h⟩ := h V
    exact ⟨y, by simpa using v (inv_mem h), u⟩
  let J := (w.inertia (K ≃ₐ[k] K)).subgroupOf D
  have : CompactSpace D := isCompact_iff_compactSpace.1 cl.isCompact
  have : CompactSpace J := isCompact_iff_compactSpace.1 (isClosed_inertia_algEquiv.preimage continuous_subtype_val).isCompact
  have : Nonempty (OpenNormalSubgroup A) := ⟨⟨⊤, Subgroup.normal_top⟩⟩
  have cT : ∀ V : OpenNormalSubgroup A, IsClosed {t : J | ∀ g : J, ∃ j : ℕ, ρ g * (ρ t ^ j)⁻¹ ∈ V.toSubgroup} := fun V => by
    have := QuotientGroup.discreteTopology (N := V.toSubgroup) V.isOpen
    convert (isClosed_discrete {z : A ⧸ V.toSubgroup | ∀ g : J, ∃ j : ℕ, (ρ g : A ⧸ V.toSubgroup) = z ^ j}).preimage (QuotientGroup.continuous_mk.comp (c.comp continuous_subtype_val)) using 1
    exact Set.ext fun t => forall_congr' fun g => exists_congr fun j => div_eq_mul_inv (ρ g) _ ▸ QuotientGroup.eq_iff_div_mem.symm
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ (fun V V' => ⟨V ⊓ V', fun _ h g => (h g).imp fun _ o => o.1, fun _ h g => (h g).imp fun _ o => o.2⟩) (fun V => by
    obtain ⟨U, u, h⟩ := nb V
    exact (exists_inertia_generator_mod_prime_to_p m pw (D.subtype.comp J.subtype) (·.2) u).imp fun s o g => (o g).imp fun j ⟨n, z, y⟩ => pr V _ n z (by simpa using h _ y)) (fun V => (cT V).isCompact) cT
  refine ⟨⟨_, sD⟩, t, N ^ a, Nat.one_lt_pow a0.ne' hl, by simp [w1_tame p k K w m pw i iI, hy], t.2, ?_, fun g o => ap _ _ fun V => (Set.mem_iInter.1 ht V ⟨g, o⟩).elim fun j h => ⟨_, ⟨j, zpow_natCast ..⟩, h⟩, fun g => ?_⟩
  · have := V.profinite_t2Space (B := A)
    refine Set.mem_singleton_iff.1 (closure_singleton (X := A) ▸ ap _ _ fun V => ⟨_, rfl, ?_⟩)
    obtain ⟨U, u, h⟩ := nb V
    obtain ⟨L, _, _, hL⟩ := (krullTopology_mem_nhds_one_iff_of_normal k K _).1 u
    obtain ⟨n, z, y⟩ := tw_fin L m pw t.2 (h := i * φ ^ a) (pow_pos (one_pos.trans hl) a) fun x => by simpa [mul_smul] using add_mem (show _ ∈ w from iI (φ ^ a • x)) (tw_pow fb a x)
    refine pr V _ n z ?_
    rw [← map_pow ρ, ← map_inv ρ, ← map_mul ρ, ← map_pow ρ]
    refine h _ (hL ?_)
    simp only [Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_inv]
    exact y
  have key : ∀ j, ∀ i' ∈ w.inertia (K ≃ₐ[k] K), ∀ h : i' * φ ^ j ∈ D, (⟨_, h⟩ : D) ∈ Subgroup.zpowers (⟨_, sD⟩ : D) ⊔ J := fun j => j.strongRecOn fun j ih i' o h => by
    obtain rfl | j0 := j.eq_zero_or_pos
    · exact Subgroup.mem_sup_right (show _ ∈ w.inertia _ by simpa using o)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (mi ⟨j0, i', o, h⟩)
    have e : i' * (φ ^ d * i⁻¹ * (φ ^ d)⁻¹) * φ ^ d = i' * φ ^ (d + a) * (i * φ ^ a)⁻¹ := by group
    convert mul_mem (ih d (by omega) _ (mul_mem o (tw_conj (inv_mem iI) (pow_mem fw d))) (e ▸ mul_mem h (inv_mem sD))) (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)) using 1
    exact Subtype.ext (by simp [e, -mul_inv_rev])
  have : (D.subgroupOf (MulAction.stabilizer _ w)).FiniteIndex := ⟨fi⟩
  obtain ⟨U₀, u0, h0⟩ := (mem_nhds_subtype ..).1 (((D.subgroupOf (MulAction.stabilizer _ w)).isOpen_of_isClosed_of_finiteIndex (cl.preimage continuous_subtype_val)).mem_nhds (one_mem _))
  refine mem_closure_iff_nhds.2 fun O o => ?_
  obtain ⟨U, u, h⟩ := (mem_nhds_subtype ..).1 ((continuous_inv.mul_const g).continuousAt (x := 1) (by simpa using o))
  obtain ⟨j, i', b, d⟩ := fr g (le g.2) _ (inter_mem u u0)
  have e : g * (i' * φ ^ j)⁻¹ ∈ D := h0 (a := ⟨_, mul_mem (le g.2) (inv_mem (mul_mem (w.inertia_le_stabilizer b) (pow_mem fw j)))⟩) d.2
  refine ⟨_, h (a := ⟨_, e⟩) d.1, ?_⟩
  convert key j i' b (by simpa using mul_mem (inv_mem e) g.2) using 1
  exact Iff.of_eq (congrArg (· ∈ _) (Subtype.ext (by simp)))
end ProPGrothendieck.SO.SurfaceGraphMultiplier
