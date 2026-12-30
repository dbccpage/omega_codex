import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.FrobeniusLift.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part03

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField ProPGrothendieck.MeasureValuedCocycles Polynomial
open ProPGrothendieck.MarkedExtensions₂ (FrobeniusGroupData₂ WK IsFrobeniusOffSet)
open ProPGrothendieck.MarkedExtensions₂.B (kf_alg kf_one kf_gal kf_cont mem_fixingSubgroup_isOfFinOrder_iff isOfFinOrder_algEquiv_apply commutator_mem_fixingSubgroup_isOfFinOrder isClosed_fixingSubgroup_isOfFinOrder cy_eq_of_map_isOfFinOrder_eq_pow)
open scoped Pointwise
theorem sd_ext {A B : Type} [Group A] [TopologicalSpace A] [Pf A] [Group B] [TopologicalSpace B] [Pf B] (G : Subgroup A) (gn : G.Normal) (gc : IsClosed (G : Set A)) (ρ : G →ₜ* B) (φ : A) (a : B)
    (h : ∀ g g' : G, g'.1 * φ = φ * g.1 → ρ g' * a = a * ρ g) (h1 : ∀ n : ℕ, 0 < n → ∃ V : Subgroup A, IsOpen (V : Set A) ∧ G ≤ V ∧ ∀ m : ℤ, φ ^ m ∈ V → (n : ℤ) ∣ m)
    (h2 : ∀ D : Subgroup A, IsClosed (D : Set A) → G ≤ D → φ ∈ D → ∀ s, s ∈ D) : ∃ r : A →ₜ* B, (∀ g : G, r g = ρ g) ∧ r φ = a := by
  have : Pf (A × B) := {}
  have := CuspidalExtension.profinite_of_isClosed_subgroup G gc
  let N := (G.subtype.prod ρ.toMonoidHom).range
  have nc : IsCompact (N : Set (A × B)) := isCompact_range (continuous_subtype_val.prodMk ρ.continuous)
  let C := (Subgroup.zpowers (φ, a)).topologicalClosure
  have cn : (φ, a) ∈ Subgroup.normalizer (N : Set (A × B)) := Subgroup.mem_normalizer_iff.2 fun x => ⟨by
    rintro ⟨g, rfl⟩
    exact ⟨⟨_, gn.1 _ g.2 φ⟩, Prod.ext rfl (eq_mul_inv_of_mul_eq (h g _ (by simp)))⟩, fun ⟨g, e⟩ => by
    have e1 : g.1 = φ * x.1 * φ⁻¹ := congrArg Prod.fst e
    have e2 : ρ g = a * x.2 * a⁻¹ := congrArg Prod.snd e
    have m : x.1 ∈ G := by simpa [e1, mul_assoc] using gn.1 _ g.2 φ⁻¹
    refine ⟨⟨_, m⟩, Prod.ext rfl (mul_left_cancel (a := a) ((h ⟨_, m⟩ g (by simp [e1])).symm.trans (by simp [e2])))⟩⟩
  have e := Subgroup.coe_mul_of_right_le_normalizer_left N C (Subgroup.le_normalizer_iff.2 fun z hz k hk => closure_minimal (t := {z | z * k * z⁻¹ ∈ N})
    (fun z m => Subgroup.le_normalizer_iff.1 (Subgroup.zpowers_le.2 cn) z m k hk) (nc.isClosed.preimage (f := fun z => z * k * z⁻¹) (by fun_prop)) hz)
  have := CuspidalExtension.profinite_of_isClosed_subgroup (N ⊔ C) (e ▸ (nc.mul (Subgroup.isClosed_topologicalClosure _).isCompact).isClosed)
  let f : ↥(N ⊔ C) →* A := (MonoidHom.fst A B).comp (Subgroup.subtype _)
  have fc : Continuous f := continuous_subtype_val.fst
  have mN : ∀ g : G, (g.1, ρ g) ∈ N ⊔ C := fun g => Subgroup.mem_sup_left ⟨g, rfl⟩
  have mC : (φ, a) ∈ N ⊔ C := Subgroup.mem_sup_right (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
  have fs : Function.Surjective f := h2 f.range (isCompact_range fc).isClosed (fun g m => ⟨⟨_, mN ⟨g, m⟩⟩, rfl⟩) ⟨⟨_, mC⟩, rfl⟩
  have k : ∀ z ∈ C, z.1 ∈ G → z = 1 := fun z hz m => by
    by_contra n
    obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := A × B) (U := {z}ᶜ) isOpen_compl_singleton (Ne.symm n)
    have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    obtain ⟨V, v1, v2, v3⟩ := h1 _ (Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := U.toSubgroup)))
    obtain ⟨_, ⟨b1, b2⟩, i, rfl⟩ := mem_closure_iff.1 hz ({w | w⁻¹ * z ∈ U} ∩ {w | w.1 ∈ V}) ((U.toOpenSubgroup.isOpen.preimage (f := fun w => w⁻¹ * z) (by fun_prop)).inter (v1.preimage continuous_fst))
      ⟨by simp, v2 m⟩
    obtain ⟨j, rfl⟩ := v3 i b2
    refine u ((U.toSubgroup.mul_mem_cancel_left (U.toSubgroup.inv_mem ?_)).1 b1) rfl
    simp only [zpow_mul, zpow_natCast]
    exact U.toSubgroup.zpow_mem (U.toSubgroup.pow_index_mem _) _
  have fi : Function.Injective f := (injective_iff_map_eq_one _).2 fun ⟨x, m⟩ o => by
    obtain ⟨_, ⟨g, rfl⟩, z, hz, rfl⟩ := e.le m
    replace o : g.1 * z.1 = 1 := o
    obtain rfl := k z hz (eq_inv_of_mul_eq_one_right o ▸ G.inv_mem g.2)
    obtain rfl : g = 1 := Subtype.ext (by simpa using o)
    exact Subtype.ext (by simp)
  let E := MulEquiv.ofBijective f ⟨fi, fs⟩
  let r : A →* B := ((MonoidHom.snd A B).comp (Subgroup.subtype _)).comp E.symm.toMonoidHom
  have hr : ∀ x, r (f x) = x.1.2 := fun x => congrArg (fun y => y.1.2) (E.symm_apply_apply x)
  exact ⟨⟨r, (fc.isClosedMap.isQuotientMap fc fs).continuous_iff.2 (continuous_subtype_val.snd.congr fun x => (hr x).symm)⟩, fun g => hr ⟨_, mN g⟩, hr ⟨_, mC⟩⟩
section
variable (k : Type) {K Ω : Type} [Field k] [Finite k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω]
include k in
theorem apply_eq_pow_of_isOfFinOrder_of_valuation {A : ValuationSubring Ω} {s : Ω ≃ₐ[K] Ω} {q : ℕ} (h : ∀ y ∈ A, A.valuation (s y - y ^ q) < 1) (y : Ω) (o : IsOfFinOrder y) : s y = y ^ q := by
  let : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  refine sub_eq_zero.1 (((kf_alg (k := k)).1 (sub_mem (kf_alg.2 (.inr (isOfFinOrder_algEquiv_apply s o))) (pow_mem (kf_alg.2 (.inr o)) q))).resolve_right fun u => ?_)
  exact (h y ((A.valuation_le_one_iff _).1 (kf_one A o).le)).ne (kf_one A u)
variable [IsAlgClosure K Ω] {φ : Ω ≃ₐ[K] Ω} (hφ : ∀ y, IsOfFinOrder y → φ y = y ^ Nat.card k)
include hφ
theorem sd_dvd (n : ℕ) (n0 : 0 < n) : ∃ V : Subgroup (Ω ≃ₐ[K] Ω), IsOpen (V : Set (Ω ≃ₐ[K] Ω)) ∧ fixingSubgroup _ {y : Ω | IsOfFinOrder y} ≤ V ∧ ∀ m : ℤ, φ ^ m ∈ V → (n : ℤ) ∣ m := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have q1 : 1 < Nat.card k := Finite.one_lt_card
  have := Fintype.ofFinite k
  have qn := Nat.one_lt_pow n0.ne' q1
  have : NeZero ((Nat.card k ^ n - 1 : ℕ) : Ω) := ⟨by
    rw [← map_natCast ((algebraMap K Ω).comp (algebraMap k K)), _root_.map_ne_zero, Nat.cast_pred (by omega)]
    simp [n0.ne']⟩
  have : NeZero (Nat.card k ^ n - 1) := ⟨by omega⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (Nat.card k ^ n - 1)
  have o : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.2 ⟨_, by omega, hz.pow_eq_one⟩
  have pw : ∀ i : ℕ, (φ ^ i) z = z ^ Nat.card k ^ i := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hφ z o, ← pow_mul, ← pow_succ']
  refine ⟨MulAction.stabilizer _ z, stabilizer_isOpen_of_isIntegral z, fun s m => (mem_fixingSubgroup_isOfFinOrder_iff s).1 m z o, fun m b => Int.natCast_dvd.2 ?_⟩
  have c : φ ^ m.natAbs ∈ MulAction.stabilizer (Ω ≃ₐ[K] Ω) z := by
    obtain ⟨i, rfl | rfl⟩ := m.eq_nat_or_neg
    · simpa using b
    · simpa using inv_mem b
  have d : Nat.card k ^ n - 1 ∣ Nat.card k ^ m.natAbs - 1 := hz.dvd_of_pow_eq_one _ (mul_right_cancel₀ (hz.ne_zero (by omega)) (by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), ← pw, one_mul]; exact c))
  rw [← Nat.gcd_eq_left_iff_dvd, Nat.pow_sub_one_gcd_pow_sub_one] at d
  have := Nat.one_le_pow (n.gcd m.natAbs) (Nat.card k) (by omega)
  exact Nat.gcd_eq_left_iff_dvd.1 (Nat.pow_right_injective q1 (show _ ^ _ = _ ^ _ by omega))
theorem sd_top [CompactSpace (Ω ≃ₐ[K] Ω)] (H : Subgroup (Ω ≃ₐ[K] Ω)) (c : IsClosed (H : Set (Ω ≃ₐ[K] Ω))) (g : fixingSubgroup _ {y : Ω | IsOfFinOrder y} ≤ H) (f : φ ∈ H) (t) : t ∈ H := by
  let : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have := Fintype.ofFinite k
  let L := algebraicClosure k Ω
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed k
  have : IsGalois k L := ⟨⟩
  obtain ⟨r, hr⟩ : ∃ r : (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[k] L), ∀ g y, (r g y : Ω) = g y :=
    ⟨(AlgEquiv.restrictNormalHom L).comp (.mk' (fun g => g.restrictScalars k) fun _ _ => rfl), fun g y => AlgEquiv.restrictNormal_commutes (g.restrictScalars k) L y⟩
  have cr : Continuous r := kf_cont r fun z => by
    convert stabilizer_isOpen_of_isIntegral (K := K) (z : Ω) using 1
    exact Set.ext fun g => Subtype.ext_iff.trans (by rw [hr]; rfl)
  have : T2Space (L ≃ₐ[k] L) := krullTopology_t2
  have e := InfiniteGalois.fixingSubgroup_fixedField ⟨H.map r, (c.isCompact.image cr).isClosed⟩
  obtain ⟨h, m, o⟩ : r t ∈ H.map r := e.le ((mem_fixingSubgroup_iff _ _).2 fun y hy => by
    have a : φ y = y := (hr φ y).symm.trans (congrArg Subtype.val (hy ⟨_, φ, f, rfl⟩))
    have b : (y : Ω) ^ Fintype.card k = y := (kf_alg.1 y.2).elim (fun z => by rw [z, zero_pow Fintype.card_ne_zero]) fun z => by rw [← Nat.card_eq_fintype_card, ← hφ _ z, a]
    obtain ⟨u, rfl⟩ := Splits.mem_range_of_isRoot (f := (X ^ Fintype.card k - X : k[X])) (by simpa using (FiniteField.isSplittingField_sub k k).splits)
      (FiniteField.X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card) (i := algebraMap k L) (x := y) (by simpa [sub_eq_zero, Subtype.ext_iff] using b)
    exact (r t).commutes u)
  refine (H.mul_mem_cancel_left (H.inv_mem m)).1 (g fun y => ?_)
  refine (hr _ ⟨y, kf_alg.2 (.inr y.2)⟩).symm.trans ?_
  rw [map_mul, map_inv, o, inv_mul_cancel]; rfl
end
theorem sd_of (wk : WK) : GeometricMapExtendsByFrobenius := by
  intro p _ k K Ω B _ _ _ _ _ _ _ _ _ _ S ρ φ a pk fg td sf hφ ur h
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have := charP_of_injective_algebraMap (algebraMap k K).injective (ringChar k)
  have := (kf_gal (K := K) (Ω := Ω) (ringChar k)).1
  have : Pf (Ω ≃ₐ[K] Ω) := {}
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have pΩ : (p : Ω) ≠ 0 := by simpa using (map_ne_zero ((algebraMap K Ω).comp (algebraMap k K))).2 pk
  obtain ⟨ι⟩ := MarkedExtensions₂.M.nonempty_Qb_ringEquiv_complex p
  obtain ⟨r, r1, r2⟩ := sd_ext _ ⟨fun y m x => by simpa using mul_mem (commutator_mem_fixingSubgroup_isOfFinOrder x y) m⟩ isClosed_fixingSubgroup_isOfFinOrder ρ φ a h (sd_dvd k hφ) (sd_top k hφ)
  have cc : Continuous (cy p K Ω) := cyclotomicCharacter.continuous p _ _
  obtain ⟨E, _, _, _, u, us, uk⟩ := CuspidalExtension.exists_profinite_quotient_ker_eq (r.toMonoidHom.ker ⊓ (cy p K Ω).ker) inferInstance ((isClosed_singleton.preimage r.continuous).inter (isClosed_singleton.preimage cc))
  obtain ⟨t, e⟩ : ∃ t : E →* B, ∀ x, t (u x) = r x := ⟨_, u.toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv us) ⟨r.toMonoidHom, uk.le.trans inf_le_left⟩⟩
  obtain ⟨χ, e'⟩ : ∃ t : E →* ℤ_[p]ˣ, ∀ x, t (u x) = cy p K Ω x := ⟨_, u.toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv us) ⟨cy p K Ω, uk.le.trans inf_le_right⟩⟩
  refine ⟨E, _, _, ‹_›, ⟨_, ⊥, _, ι, χ⟩, ⟨t, (u.continuous.isClosedMap.isQuotientMap u.continuous us).continuous_iff.2 (r.continuous.congr fun x => (e x).symm)⟩,
    wk p k K Ω S E u _ pk fg td sf us (fun s m => uk.ge ?_) rfl rfl rfl e', rfl, le_antisymm ?_ ?_, ?_⟩
  · have b := m.elim fun A b => apply_eq_pow_of_isOfFinOrder_of_valuation k b.2.2
    exact ⟨(r1 ⟨s, (mem_fixingSubgroup_isOfFinOrder_iff s).2 (by simpa using b)⟩).trans (ur _ m), Units.ext ((cy_eq_of_map_isOfFinOrder_eq_pow p pΩ s 1 b).trans Nat.cast_one)⟩
  · rintro _ ⟨_, ⟨g, m, rfl⟩, rfl⟩
    exact ⟨⟨g, m⟩, ((e g).trans (r1 ⟨g, m⟩)).symm⟩
  · rintro _ ⟨g, rfl⟩
    exact ⟨_, ⟨g, g.2, rfl⟩, (e g).trans (r1 g)⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := us x
    erw [e x]
    exact sd_top k hφ (Subgroup.comap r.toMonoidHom (ρ.toMonoidHom.range ⊔ Subgroup.zpowers a).topologicalClosure) ((Subgroup.isClosed_topologicalClosure _).preimage r.continuous)
      (fun g m => Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨⟨g, m⟩, (r1 ⟨g, m⟩).symm⟩)) (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right ⟨1, (zpow_one a).trans r2.symm⟩)) x
end ProPGrothendieck.IR.SingleIrreducibleLayer
