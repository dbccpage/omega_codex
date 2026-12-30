import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.IdeleRayGroup.Subgroup
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.IdeleRayGroup.InfinitelyManyPlaces
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.InfinitelyManyPlaces
noncomputable section
open scoped Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem ry_iff_Hf_le_ker {G : Type} [CommGroup G] (N : B.HDiv ka K) (cl : Ide ka K →* G) : IsRayClassHom N cl ↔ RaySubgroupOfDivisor N ≤ cl.ker := by
  constructor
  · rintro ⟨h1, h2⟩
    refine sup_le ((Subgroup.closure_le _).2 fun x hx => h1 x hx) ((Subgroup.closure_le _).2 fun x hx => h2 x hx.1 fun v t ht => ?_)
    simpa [ideleComponentFamily] using hx.2 v t ht
  · intro h
    refine ⟨fun x hx => h (Subgroup.mem_sup_left (Subgroup.subset_closure hx)),
      fun x h1 h2 => h (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨h1, fun v t ht => ?_⟩))⟩
    simpa [ideleComponentFamily] using h2 v t ht

def SingleIdele₂ (v : B.HPlace ka K) (u : Kˣ) : Ide ka K :=
  ⟨Pi.mulSingle v u, (Set.finite_singleton v).subset fun w hw => by
    by_contra h
    exact hw (by simp [Pi.mulSingle_eq_of_ne (show w ≠ v from h)])⟩

theorem card_le_card_torsion_rayClassGroup [Finite ka] (hB : FunctionFieldBasicProperties ka K) (pi : B.HPlace ka K → Kˣ) (x0 z : B.HPlace ka K) (N : B.HDiv ka K)
    [Finite (Ide ka K ⧸ RaySubgroup pi x0 N)] (hzx : z ≠ x0) (hz : N z = 2) (i : ℕ) (T : Finset (B.HPlace ka K))
    (hT : ∀ v ∈ T, v ≠ x0 ∧ v ≠ z ∧ N v = 2 ∧ ∃ u : Kˣ, v.1.valuation (u : K) = 1 ∧
      Og v ((u : K) ^ i - 1) 2 ∧ ¬ Og v ((u : K) - 1) 2) :
    T.card ≤ Nat.card (powMonoidHom i : (Ide ka K ⧸ RaySubgroup pi x0 N) →* _).ker := by
  choose! u hu using fun v hv => (hT v hv).2.2.2
  have hval : ∀ v ∈ T, ∀ w : B.HPlace ka K, w.1.valuation (((SingleIdele₂ v (u v)).1 w : Kˣ) : K) = 1 := by
    intro v hv w
    by_cases h : w = v
    · subst h; simpa [SingleIdele₂] using (hu w hv).1
    · simp [SingleIdele₂, Pi.mulSingle_eq_of_ne h]
  have hk : ∀ v ∈ T, (QuotientGroup.mk (SingleIdele₂ v (u v)) : Ide ka K ⧸ RaySubgroup pi x0 N) ∈
      (powMonoidHom i : (Ide ka K ⧸ RaySubgroup pi x0 N) →* _).ker := by
    intro v hv
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    refine Subgroup.mem_sup_left (Subgroup.mem_sup_right (mem_UD_iff.2 ⟨fun w => ?_, fun w => ?_⟩))
    · simp [hval v hv w]
    · by_cases h : w = v
      · subst h; rw [(hT w hv).2.2.1]; simpa [SingleIdele₂, ideleComponentFamily] using (hu w hv).2.1
      · simpa [SingleIdele₂, ideleComponentFamily, Pi.mulSingle_eq_of_ne h] using og_zero₂ w (N w)
  rw [← Nat.card_eq_finsetCard T]
  refine Nat.card_le_card_of_injective (fun v : T => (⟨_, hk v.1 v.2⟩ : (powMonoidHom i : (Ide ka K ⧸ RaySubgroup pi x0 N) →* _).ker)) ?_
  rintro ⟨w, hw⟩ ⟨v, hv⟩ h
  by_contra hne
  have hvw : v ≠ w := fun e => hne (Subtype.ext e.symm)
  obtain ⟨a, ha0, ha⟩ := exists_congruent_one_of_mem_raySubgroup (QuotientGroup.eq.1 (congrArg Subtype.val h))
  have ha1 : ∀ y, y ≠ x0 → y.1.valuation a = 1 := fun y hy => by
    simpa [hval v hv y, hval w hw y] using (ha y hy).1
  have haz : z.1.valuation (a - 1) < 1 := by
    obtain ⟨t, ht⟩ := hB.1 z
    have := (ha z hzx).2 t ht
    simp only [SingleIdele₂, Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne (hT v hv).2.1.symm,
      Pi.mulSingle_eq_of_ne (hT w hw).2.1.symm, inv_one, mul_one, Units.val_one, hz, zpow_ofNat] at this
    exact this.trans_lt (pow_lt_one₀ zero_le ht.1 two_ne_zero)
  have hone : a = 1 := by
    rcases le_total (x0.1.valuation a) 1 with h1 | h1
    · refine eq_one_of_integral_of_congruent_one hB (fun y => ?_) z haz
      by_cases hy : y = x0
      · exact hy ▸ h1
      · exact (ha1 y hy).le
    · refine inv_eq_one.1 (eq_one_of_integral_of_congruent_one hB (fun y => ?_) z ?_)
      · rw [map_inv₀]
        refine inv_le_one_of_one_le₀ ?_
        by_cases hy : y = x0
        · exact hy ▸ h1
        · exact (ha1 y hy).ge
      · have : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by field_simp; ring
        rwa [this, map_mul, map_inv₀, ha1 z hzx, Valuation.map_neg, inv_one, mul_one]
  have := (ha v (hT v hv).1).2
  rw [(hT v hv).2.2.1, hone] at this
  refine (hu v hv).2.2 ?_
  simpa [SingleIdele₂, Pi.mulSingle_eq_of_ne hvw] using this

theorem rayClassGroup_closed : ExistsAuxiliaryCommGroup := by
  intro ka K Om _ _ _ _ gen K0 om ψ k hF
  obtain ⟨hka, hFF, -⟩ := hF
  have hB := base_holds ka K hFF
  have hFin := functionFieldDivisorFiniteness_holds ka K hFF
  have hI := infPl_holds ka K hFF
  choose pi' hpi' using hB.1
  let pi : B.HPlace ka K → Kˣ := fun V => Units.mk0 (pi' V) fun h => B.Voc_unif_ne_zero V (hpi' V) (by simp [h])
  have hpi : ∀ V, B.IsUnif V (pi V : K) := hpi'
  obtain ⟨x0⟩ : Nonempty (B.HPlace ka K) := inferInstance
  have h0 := finite_quotient_raySubgroup pi hpi x0 hFin hB 0 le_rfl
  refine ⟨Nat.card ((Ide ka K ⧸ RaySubgroup pi x0 0) →* Omˣ), fun S n₀ M hn => ?_⟩
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert x0 S)
  have hT := fun (i : ℕ) (hi : i.Prime) =>
    ((infinite_places_unit_pow_prime_congruent_one hB z hi).diff (insert z (insert x0 S)).finite_toSet).exists_subset_card_eq M
  choose! T hT1 hT2 using hT
  let T' := insert z ((2 * n₀).primeFactors.biUnion T)
  let N : B.HDiv ka K := Finsupp.onFinset T' (fun v => if v ∈ T' then 2 else 0) fun v h => by
    by_contra h'; exact h (if_neg h')
  have hNv : ∀ v, N v = if v ∈ T' then 2 else 0 := fun v => rfl
  have hN : 0 ≤ N := fun v => by
    simp only [Finsupp.coe_zero, Pi.zero_apply, hNv]; split_ifs <;> norm_num
  have hG := finite_quotient_raySubgroup pi hpi x0 hFin hB N hN
  have key : ∀ i : ℕ, i.Prime → i ∣ 2 * n₀ →
      M ≤ Nat.card (powMonoidHom i : (Ide ka K ⧸ RaySubgroup pi x0 N) →* _).ker := by
    intro i hi hd
    rw [← hT2 i hi]
    refine card_le_card_torsion_rayClassGroup hB pi x0 z N (fun e => hz (by simp [e])) (by simp [hNv, T']) i (T i) fun v hv => ?_
    obtain ⟨h1, h2⟩ := hT1 i hi hv
    refine ⟨fun e => h2 (by simp [e]), fun e => h2 (by simp [e]), ?_, h1⟩
    rw [hNv, if_pos]
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Nat.mem_primeFactors.2 ⟨hi, hd, by omega⟩, hv⟩)
  refine ⟨Ide ka K ⧸ RaySubgroup pi x0 N, inferInstance, hG, N, QuotientGroup.mk' _, ⟨hN, fun y hy => ?_⟩, ?_, ?_, ?_, fun i hi hd => ?_⟩
  · rw [hNv, if_neg]
    intro h
    rcases Finset.mem_insert.1 h with rfl | h
    · exact hz (Finset.mem_insert_of_mem hy)
    · obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.1 h
      exact (hT1 i (Nat.prime_of_mem_primeFactors hi) hv).2 (by simp [hy])
  · rw [ry_iff_Hf_le_ker, QuotientGroup.ker_mk']; exact le_sup_left
  · have hl : ∀ χ : {χ : (Ide ka K ⧸ RaySubgroup pi x0 N) →* Omˣ // IsUnramifiedIdeleClassHom (χ.comp (QuotientGroup.mk' _))},
        RaySubgroup pi x0 0 ≤ (χ.1.comp (QuotientGroup.mk' _)).ker := fun χ => by
      refine sup_le ((ry_iff_Hf_le_ker _ _).1 χ.2) fun x hx => ?_
      have : (QuotientGroup.mk x : Ide ka K ⧸ RaySubgroup pi x0 N) = 1 :=
        (QuotientGroup.eq_one_iff x).2 (Subgroup.mem_sup_right hx)
      simp [this]
    refine Nat.card_le_card_of_injective (fun χ => QuotientGroup.lift _ _ (hl χ)) fun χ χ' h => ?_
    refine Subtype.ext (MonoidHom.ext fun q => ?_)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact DFunLike.congr_fun h (QuotientGroup.mk x)
  · exact (key 2 Nat.prime_two (dvd_mul_right _ _)).trans (Subgroup.card_le_card_group _)
  · refine (Nat.mul_le_mul_right _ (key i hi (hd.mul_left 2))).trans (le_of_eq ?_)
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]

theorem ray_class_group_holds : T3 → ExistsAuxiliaryCommGroup := fun _ => rayClassGroup_closed

end PadicSections.G.FunctionFieldLanglands.B2
