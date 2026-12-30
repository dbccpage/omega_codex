import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.FreeModule
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Regular

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Operators

open Iwasawa

variable (p : ℕ) [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T] (L : OpenSubgroup T)

def levelIdeal : Ideal (Iwasawa p T) := .span (insert (p : Iwasawa p T) ((of p · - 1) '' L))

def reduceAt : Iwasawa p T →+* MonoidAlgebra (ZMod p) (T ⧸ L.toSubgroup) :=
  (MonoidAlgebra.mapRingHom _ PadicInt.toZMod).comp (proj p ⟨L, inferInstance⟩).toRingHom

def mass : Iwasawa p T →+ ZMod p := .mk' (fun a => (reduceAt p L a).coeff 1) (by simp)

variable {p L}

theorem mass_apply (a : Iwasawa p T) : mass p L a = (reduceAt p L a).coeff 1 := rfl

theorem levelIdeal_le_iff {J : Ideal (Iwasawa p T)} :
    levelIdeal p L ≤ J ↔ (p : Iwasawa p T) ∈ J ∧ ∀ x ∈ L, of p x - 1 ∈ J := by
  rw [levelIdeal, Ideal.span_le, Set.insert_subset_iff, Set.image_subset_iff]
  rfl

@[simp]
theorem reduceAt_of (x : T) : reduceAt p L (of p x) = .single (x : T ⧸ L.toSubgroup) 1 :=
  (MonoidAlgebra.mapRingHom_single PadicInt.toZMod (x : T ⧸ L.toSubgroup) 1).trans (by rw [map_one])

theorem coeff_reduceAt (a : Iwasawa p T) (x : T ⧸ L.toSubgroup) :
    (reduceAt p L a).coeff x = ((proj p ⟨L, inferInstance⟩ a).coeff x).toZMod :=
  MonoidAlgebra.coeff_mapRingHom ..

theorem reduceAt_surjective : Function.Surjective (reduceAt p L) := by
  intro b
  induction b using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ h h' => exact (reduceAt p L).range.add_mem h h'
  | single x c => exact ⟨c.val • of p x.out, by rw [map_nsmul, reduceAt_of, MonoidAlgebra.smul_single]; simp⟩

variable [IsTopologicalGroup T]

theorem continuous_mass [CompactSpace T] : Continuous (mass p L) := by
  refine continuous_of_tendsto_nhds_zero _ (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [(isOpen_openIdeal (p := p) ⟨L, inferInstance⟩ 1).mem_nhds (zero_mem _)] with a ha
  obtain ⟨c, hc⟩ := mem_openIdeal.1 ha 1
  exact (coeff_reduceAt a 1).trans ((congrArg _ hc).trans (by simp))

private theorem exists_factor {Z V : Type} [AddCommGroup Z] [AddCommGroup V] [Module (ZMod p) V]
    (q : Z →+ V) (t : Z →+ ZMod p) (h : ∀ v, q v = 0 → t v = 0) :
    ∃ f : V →ₗ[ZMod p] ZMod p, ∀ v, t v = f (q v) := by
  obtain ⟨F, hF, hle⟩ := Submodule.exists_le_ker_of_notMem (K := ZMod p)
    (p := (q.prod t).range.toZModSubmodule p) (v := (0, 1)) fun ⟨v, hv⟩ =>
      one_ne_zero ((congrArg Prod.snd hv).symm.trans (h v (congrArg Prod.fst hv)))
  refine ⟨-(F (0, 1))⁻¹ • F ∘ₗ .inl _ _ _, fun v => ?_⟩
  have : F ((q v, 0) + t v • (0, 1)) = 0 := hle ⟨v, by simp⟩
  rw [map_add, map_smul, add_eq_zero_iff_eq_neg] at this
  simp [this, field]

variable [IsFree p T]

theorem reduceAt_eq_zero {a : Iwasawa p T} : reduceAt p L a = 0 ↔ a ∈ levelIdeal p L := by
  refine ⟨fun ha => ?_, fun ha => (levelIdeal_le_iff (J := RingHom.ker (reduceAt p L))).2
    ⟨by simp [MonoidAlgebra.natCast_def], fun x hx => ?_⟩ ha⟩
  · obtain ⟨hp, hL⟩ := levelIdeal_le_iff.1 (le_refl (levelIdeal p L))
    obtain ⟨b, hb⟩ := exists_proj_eq_smul (N := ⟨L, inferInstance⟩) (c := p) (a := a) fun x => by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
        RingHom.mem_ker, ← coeff_reduceAt, ha]
      rfl
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at hb
    refine (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right b _ hp)).1 <|
      mem_of_forall_proj_eq_zero L.toSubgroup (S := (levelIdeal p L).restrictScalars ℤ_[p])
        (isClosed_ideal _) (fun x y hy => ?_) fun N hN => ?_
    · rw [show of p x - of p (x * y) = -of p x * (of p y - 1) by rw [map_mul]; ring]
      exact (levelIdeal p L).mul_mem_left _ (hL y hy)
    · rw [map_sub, proj_eq_of_le hN hb, sub_self]
  · simp [(QuotientGroup.eq_one_iff (N := L.toSubgroup) x).2 hx, ← MonoidAlgebra.one_def]

instance instFiniteQuotientIwasawaIdealLevelIdeal : Finite (Iwasawa p T ⧸ levelIdeal p L) := by
  have := IsFree.compactSpace p T
  have : Finite (MonoidAlgebra (ZMod p) (T ⧸ L.toSubgroup)) := Module.finite_of_finite (ZMod p)
  rw [show levelIdeal p L = RingHom.ker (reduceAt p L) from Ideal.ext fun _ => reduceAt_eq_zero.symm]
  exact .of_injective _ (reduceAt p L).kerLift_injective

theorem mass_eq_zero {a : Iwasawa p T} (h : a ∈ levelIdeal p L) : mass p L a = 0 := by
  simp [mass_apply, reduceAt_eq_zero.2 h]

theorem mem_levelIdeal_of_mass {b : Iwasawa p T} (h : ∀ a, mass p L (a * b) = 0) : b ∈ levelIdeal p L := by
  rw [← reduceAt_eq_zero]
  ext x
  simpa [mass_apply] using h (of p x.out⁻¹)

theorem exists_mass_dotProduct {n : ℕ} {Z : Submodule (Iwasawa p T) (Fin n → Iwasawa p T)} (t : Z →+ ZMod p)
    (h : ∀ v : Z, (∀ i, v.1 i ∈ levelIdeal p L) → t v = 0) : ∃ w, ∀ v, t v = mass p L (v.1 ⬝ᵥ w) := by
  have := IsFree.compactSpace p T
  obtain ⟨f, hf⟩ := exists_factor (.mk' (fun (v : Z) i => reduceAt p L (v.1 i))
    fun _ _ => funext fun _ => map_add ..) t fun v hv => h v fun i => reduceAt_eq_zero.1 (congrFun hv i)
  choose w hw using fun i => reduceAt_surjective (p := p) (L := L)
    ⟨Finsupp.equivFunOnFinite.symm fun x => f (Pi.single i (.single x⁻¹ 1))⟩
  have key (i a) : f (Pi.single i a) = (a * reduceAt p L (w i)).coeff 1 := by
    induction a using MonoidAlgebra.induction_on with
    | of x => simp [hw]
    | add a b ha hb => simp [Pi.single_add, add_mul, ha, hb]
    | smul c a ha => simp [Pi.single_smul, ha]
  refine ⟨w, fun v => ?_⟩
  simp only [dotProduct, map_sum, mass_apply, map_mul, ← key]
  rw [← map_sum, Finset.univ_sum_single]
  exact hf v

private def congruent (J : Ideal (Iwasawa p T)) : Submodule ℤ_[p] (PadicModule p T) where
  carrier := {v | of p ((PadicModule.of p).symm v) - 1 ∈ J}
  zero_mem' := by simp
  add_mem' h h' := by simpa using J.mul_sub_mul_mem h h'
  smul_mem' c v h := of_sub_one_mem_of_mem_closure (isClosed_ideal J) (s := {x | of p x - 1 ∈ J})
    (fun _ => id) <| IsFree.powerMap_mem (Subgroup.isClosed_topologicalClosure _) c <|
      Subgroup.le_topologicalClosure _ (Subgroup.subset_closure h)

private theorem of_mem_congruent {J : Ideal (Iwasawa p T)} {t : T} :
    PadicModule.of p t ∈ congruent J ↔ of p t - 1 ∈ J := Iff.rfl

private theorem smul_mem_congruent {J : Ideal (Iwasawa p T)} (hJ : (p : Iwasawa p T) ∈ J) {c : ℤ_[p]}
    (hc : c ≠ 0) (v : PadicModule p T) :
    c • v ∈ congruent J ↔ (of p ((PadicModule.of p).symm v) - 1) ^ p ^ c.valuation ∈ J := by
  conv_lhs => rw [PadicInt.unitCoeff_spec hc]
  rw [mul_smul, Submodule.smul_mem_iff_of_isUnit _ (Units.isUnit _), ← Nat.cast_pow]
  change of p ((PadicModule.of p).symm _) - 1 ∈ J ↔ _
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime)
    (of p ((PadicModule.of p).symm v) - 1) 1 c.valuation
  rw [sub_add_cancel, one_pow, add_right_comm, mul_one, mul_assoc] at hr
  rw [PadicModule.of_symm_smul, IsFree.powerMap_natCast, map_pow, hr, add_sub_cancel_right]
  exact J.add_mem_iff_left (J.mul_mem_right _ hJ)

variable (L) in
theorem exists_parameters {n : ℕ} {x : Fin n → T} (hx : IsBasis p x) :
    ∃ y : Fin n → Iwasawa p T, (∀ i, y i ∈ augmentationIdeal p T) ∧
      IsRegularFamily (Iwasawa p T) (fun o : Option (Fin n) => o.elim (p : Iwasawa p T) y) ∧
      levelIdeal p L = .span (insert (p : Iwasawa p T) (Set.range y)) := by
  have := IsFree.compactSpace p T
  obtain ⟨hp, hL⟩ := levelIdeal_le_iff.1 (le_refl (levelIdeal p L))
  let N := congruent (levelIdeal p L)
  have hN (v : PadicModule p T) : (L.index : ℤ_[p]) • v ∈ N :=
    hL _ (by simpa using L.toSubgroup.pow_index_mem _)
  obtain ⟨b, c, b', hb⟩ := N.exists_smith_normal_form_of_rank_eq hx.moduleBasis <| N.finrank_le.antisymm <|
    LinearMap.finrank_le_finrank_of_injective (f := ((L.index : ℤ_[p]) • LinearMap.id).codRestrict N hN)
      fun v w h => smul_right_injective _ (Nat.cast_ne_zero (R := ℤ_[p]).2 L.index_ne_zero_of_finite)
        (congrArg Subtype.val h)
  have hc (i) : c i ≠ 0 := fun h => b'.ne_zero i (Subtype.ext (by simp [hb, h]))
  let z (i) := of p ((PadicModule.of p).symm (b i)) - 1
  have hz : Ideal.span (Set.range z) = augmentationIdeal p T :=
    le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 fun _ => of_sub_one_mem _)) <|
      augmentationIdeal_le (isClosed_ideal _) hx.topologicallyGenerates fun t _ => of_mem_congruent.1 <|
        (Submodule.span_le (p := congruent (.span (Set.range z)))).2 (Set.range_subset_iff.2 fun i =>
          Ideal.subset_span (Set.mem_range_self (f := z) i)) (b.mem_span (PadicModule.of p t))
  refine ⟨fun i => z i ^ p ^ (c i).valuation,
    fun i => Ideal.pow_mem_of_mem _ (of_sub_one_mem _) _ (pow_pos (Fact.out : p.Prime).pos _), ?_,
    le_antisymm (levelIdeal_le_iff.2 ⟨Ideal.subset_span (.inl rfl), fun t ht => ?_⟩) <| Ideal.span_le.2 <|
      Set.insert_subset hp (Set.range_subset_iff.2 fun i =>
        (smul_mem_congruent hp (hc i) _).1 (hb i ▸ (b' i).2))⟩
  · convert (hx.isRegularSystem hz).isRegularFamily.pow (·.elim 1 fun i => p ^ (c i).valuation) with o
    cases o <;> simp
  · obtain ⟨a, ha⟩ : ∃ a : Fin n → ℤ_[p], ∑ i, a i • (b' i).1 = PadicModule.of p t :=
      ⟨_, by simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (b'.sum_repr ⟨_, of_mem_congruent.2 (hL t ht)⟩)⟩
    rw [← of_mem_congruent, ← ha]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [hb, smul_mem_congruent (Ideal.subset_span (Set.mem_insert _ _)) (hc i)]
    exact Ideal.subset_span (.inr ⟨i, rfl⟩)

end MainClauses.AnabelianReciprocity.Tower.Exact.Operators
