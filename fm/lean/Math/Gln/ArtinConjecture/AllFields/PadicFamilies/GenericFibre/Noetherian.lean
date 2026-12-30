import Gln.ArtinConjecture.AllFields.PadicFamilies.GenericFibre.NoetherNormalization

set_option synthInstance.maxHeartbeats 200000
open PadicHodge IsLocalRing
open scoped TensorProduct Topology
noncomputable section
namespace ArtinAllFields.SL.RigidGenericFibre
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {A σ : Type} [CommRing A] [Algebra (OE E) A]
  [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [Fintype σ]

namespace Aux

inductive IsOver (C : PadicCoeffField p) : Fn E A → Prop
  | mul (o : OE C) (a : A) : IsOver C (o.val ⊗ₜ a)
  | add {a b} : IsOver C a → IsOver C b → IsOver C (a + b)

theorem exists_over {s : Set (Fn E A)} (fin : s.Finite) (E₀ : PadicCoeffField p) [FiniteDimensional ℚ_[p] E₀] :
    ∃ (C : PadicCoeffField p) (k : ℕ), FiniteDimensional ℚ_[p] C ∧ E₀ ≤ C ∧ ∀ c ∈ s, IsOver C ((p : Fn E A) ^ k * c) := by
  have key (c : Fn E A) : ∀ᶠ k : ℕ in .atTop, ∀ᶠ t : Finset (Qp p) in .atTop, ∀ C : PadicCoeffField p, (∀ a ∈ t, a ∈ C) → IsOver C ((p : Fn E A) ^ k * c) := by
    induction c using fn_induction with
    | add a b ha hb =>
      filter_upwards [ha, hb] with k ha hb
      filter_upwards [ha, hb] with t ha hb C h
      rw [mul_add]; exact (ha C h).add (hb C h)
    | mul c a =>
      filter_upwards [eventually_integral c] with k hk
      filter_upwards [Filter.eventually_ge_atTop {c}] with t ht C h
      rw [← mul_assoc, ← map_natCast (algebraMap (Qp p) (Fn E A)), ← map_pow, ← map_mul, ← tmul_eq]
      exact .mul ⟨_, mul_mem (pow_mem (natCast_mem C p) k) (h c (by simpa using ht)), hk⟩ a
  obtain ⟨k, hk⟩ := (fin.eventually_all.2 fun c _ => key c).exists
  obtain ⟨t, ht⟩ := (fin.eventually_all.2 hk).exists
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := (t : Set (Qp p))) fun a _ => Algebra.IsIntegral.isIntegral a
  exact ⟨E₀ ⊔ .adjoin _ t, k, inferInstance, le_sup_left,
    fun c hc => ht c hc _ fun a ha => le_sup_right (a := E₀) (IntermediateField.subset_adjoin _ _ ha)⟩

theorem span_fg {T : Type} [CommRing T] (f : A →+* T) {n : ℕ} (b : Fin n → T) {S : Set T}
    (h : ∀ c ∈ S, ∃ a : Fin n → A, ∑ i, f (a i) * b i = c) : (Ideal.span S).FG := by
  algebraize [f]
  obtain ⟨s, hs⟩ := (Submodule.fg_span (R := A) (Set.finite_range b)).of_le
    (Submodule.span_le.2 fun c hc => (Submodule.mem_span_range_iff_exists_fun A).2 (h c hc))
  exact ⟨s, by rw [Ideal.span, ← Submodule.span_span_of_tower A T, hs, Submodule.span_span_of_tower]⟩

variable {C : PadicCoeffField p}

theorem span_over_fg [FiniteDimensional ℚ_[p] C] (le : E ≤ C) {S : Set (Fn E A)} (h : ∀ c ∈ S, IsOver C c) : (Ideal.span S).FG := by
  obtain ⟨n, b, hb⟩ := exists_gens (inc_finite le)
  refine span_fg (toFn E A) (fun i => algebraMap (Qp p) _ (b i).val) fun c hc => ?_
  replace hc := h c hc
  induction hc with
  | add _ _ h h' =>
    obtain ⟨a, rfl⟩ := h
    obtain ⟨a', rfl⟩ := h'
    exact ⟨a + a', by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩
  | mul o a =>
    obtain ⟨c, rfl⟩ := hb o
    refine ⟨fun i => algebraMap _ _ (c i) * a, ?_⟩
    simp only [tmul_eq, AddSubmonoidClass.coe_finset_sum, map_sum, Finset.sum_mul, Subalgebra.coe_mul, map_mul, toFn_algebraMap, inc_val]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..

theorem exists_coords (le : E ≤ C) : ∃ (ι : Type) (Λ : ι → Fn E A →+ Fn E A),
    (∀ i c d, IsOver C d → Λ i (c * d) = Λ i c * d) ∧ (∀ i c, ∀ᶠ k : ℕ in .atTop, IsOver C ((p : Fn E A) ^ k * Λ i c)) ∧
      ∀ (I : Ideal (Fn E A)) c, (∀ i, Λ i c ∈ I) → c ∈ I := by
  obtain ⟨ι, b⟩ := (Module.Free.of_divisionRing C (Qp p)).exists_basis
  have lin (i) {o : Qp p} (h : o ∈ C) (c) : (b.repr (o * c) i).val = o * b.repr c i :=
    congrArg Subtype.val ((b.coord i).map_smul ⟨o, h⟩ c)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ι → Fn E A →+ Fn E A, ∀ i c a, Λ i (c ⊗ₜ a) = (b.repr c i).val ⊗ₜ a :=
    ⟨fun i => (LinearMap.rTensor A (⟨⟨fun c => (b.repr c i).val, by simp⟩, fun o => lin i (le o.2.1)⟩ : Qp p →ₗ[OE E] Qp p)).toAddMonoidHom,
      fun _ _ _ => rfl⟩
  refine ⟨ι, Λ, fun i c d h => ?_, fun i c => ?_, fun I c h => ?_⟩
  · induction c using fn_induction with
    | add a b ha hb => simp only [add_mul, map_add, ha, hb]
    | mul c a =>
      induction h with
      | add _ _ ha hb => simp only [mul_add, map_add, ha, hb]
      | mul o a' => simp only [← tmul_eq, Algebra.TensorProduct.tmul_mul_tmul, hΛ, mul_comm _ o.val, lin i o.2.1]
  · induction c using fn_induction with
    | add a b ha hb => filter_upwards [ha, hb] with k ha hb; rw [map_add, mul_add]; exact ha.add hb
    | mul c a =>
      filter_upwards [eventually_integral (b.repr c i).val] with k hk
      rw [← tmul_eq, hΛ, tmul_eq, ← mul_assoc, ← map_natCast (algebraMap (Qp p) (Fn E A)), ← map_pow, ← map_mul, ← tmul_eq]
      exact .mul ⟨_, mul_mem (pow_mem (natCast_mem C p) k) (b.repr c i).2, hk⟩ a
  suffices ∀ᶠ s : Finset ι in .atTop, ∑ i ∈ s, (b i ⊗ₜ 1 : Fn E A) * Λ i c = c from
    this.exists.elim fun s e => e ▸ I.sum_mem fun i _ => I.mul_mem_left _ (h i)
  clear h
  induction c using fn_induction with
  | add a b ha hb => filter_upwards [ha, hb] with s ha hb; simp only [map_add, mul_add, Finset.sum_add_distrib, ha, hb]
  | mul c a =>
    filter_upwards [Filter.eventually_ge_atTop (b.repr c).support] with s hs
    simp only [← tmul_eq, hΛ, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.sum_tmul, mul_comm (b _)]
    have := b.linearCombination_repr c
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by simp)] at this
    exact congrArg (· ⊗ₜ[OE E] a) this

theorem exists_generic {D T : Type} [CommRing D] [CommRing T] (dom : IsDomain D) (f : D →+* T) (fin : f.Finite) (P : Ideal T) :
    ∃ s : Set T, s.Finite ∧ s ⊆ P ∧ ∀ c ∈ P, ∃ d ≠ 0, f d * c ∈ Ideal.span s := by
  algebraize [f]
  obtain ⟨s, li, h⟩ := exists_maximal_linearIndepOn D (Subtype.val : P → T)
  refine ⟨Subtype.val '' s, Set.Finite.image _ (LinearIndependent.finite li), fun _ ⟨a, _, e⟩ => e ▸ a.2, fun c hc => ?_⟩
  by_cases m : ⟨c, hc⟩ ∈ s
  · exact ⟨1, one_ne_zero, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, m, rfl⟩)⟩
  · exact (h _ m).imp fun d h => ⟨h.1, Submodule.span_le_restrictScalars D T _ h.2⟩

theorem map_span {T : Type} [CommRing T] (Λ : T →+ T) {s : Set T} {P : Ideal T} (h : ∀ c, ∀ d ∈ s, Λ (c * d) ∈ P) {c : T}
    (hc : c ∈ Ideal.span s) : Λ c ∈ P := by
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.1 hc
  rw [map_sum]; exact P.sum_mem fun i _ => h _ _ (g i).2

theorem map_pow_mul {T : Type} [CommRing T] (Λ : T →+ T) (n k : ℕ) (c : T) : Λ ((n : T) ^ k * c) = (n : T) ^ k * Λ c := by
  simp only [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul]

theorem fg_of_generic [IsDomain A] (P : Ideal (Fn E A)) (hP : P.IsPrime) (gen : ∀ a, toFn E A a ∈ P → a = 0) : P.FG := by
  have u := isUnit_p (p := p) (Fn E A)
  obtain ⟨n, φ, fin, inj, -⟩ := exists_noether E (A := A) fun h =>
    hP.ne_top (P.eq_top_of_isUnit_mem (by rw [← map_natCast (toFn E A), h, map_zero]; exact P.zero_mem) u)
  have irr := (Formal.irred_point (E := E)).disc (σ := Fin n)
  obtain ⟨Φ, fin, hΦ⟩ : ∃ Φ : Fn E (MvPowerSeries (Fin n) (OE E)) →+* Fn E A, Φ.Finite ∧ ∀ r, Φ (1 ⊗ₜ r) = toFn E A (φ r) :=
    ⟨_, RingHom.Finite.tensorProductMap (AlgHom.Finite.id (OE E) (Qp p)) fin, fun _ => rfl⟩
  obtain ⟨s, fin, sub, hs⟩ := exists_generic irr Φ fin P
  obtain ⟨C, k, _, le, ov⟩ := exists_over fin E
  obtain ⟨ι, Λ, mul, int, sum⟩ := exists_coords (A := A) le
  suffices Ideal.span {c | c ∈ P ∧ IsOver C c} = P from this ▸ span_over_fg le fun _ h => h.2
  refine (Ideal.span_le.2 fun _ h => h.1).antisymm fun c hc => sum _ c fun i => ?_
  obtain ⟨m, hm⟩ := (int i c).exists
  refine (Ideal.unit_mul_mem_iff_mem _ (u.pow m)).1 (Ideal.subset_span ⟨P.mul_mem_left _ ?_, hm⟩)
  obtain ⟨d, d0, hd⟩ := hs c hc
  obtain ⟨r, r0, hr⟩ := irr.exists_dvd d0
  have := map_span (Λ i) (P := P) (fun c d h => by
    rw [← P.unit_mul_mem_iff_mem (u.pow k), ← map_pow_mul, mul_left_comm, mul _ _ _ (ov d h)]
    exact P.mul_mem_left _ (P.mul_mem_left _ (sub h))) (Ideal.mem_of_dvd _ (mul_dvd_mul_right (map_dvd Φ hr) c) hd)
  rw [hΦ, mul_comm, mul i c (toFn E A _) (.mul 1 (φ r))] at this
  exact (hP.mem_or_mem this).resolve_right fun h => r0 ((map_eq_zero_iff φ inj).1 (gen _ h))

theorem noetherian_of_generic {O K A : Type} [CommRing O] [CommRing K] [CommRing A] [Algebra O K] [Algebra O A] [IsNoetherianRing A]
    (h : ∀ q : Ideal A, q.IsPrime → ∀ P : Ideal (K ⊗[O] (A ⧸ q)), P.IsPrime → (∀ a, 1 ⊗ₜ a ∈ P → a = 0) → P.FG) :
    IsNoetherianRing (K ⊗[O] A) := .of_prime fun P hP => by
  let q : Ideal A := P.comap Algebra.TensorProduct.includeRight
  let f := (Algebra.TensorProduct.map (AlgHom.id O K) (Ideal.Quotient.mkₐ O q)).toRingHom
  have surj : Function.Surjective f := Algebra.TensorProduct.map_surjective _ _ Function.surjective_id Ideal.Quotient.mk_surjective
  have ker : RingHom.ker f = q.map Algebra.TensorProduct.includeRight :=
    (Algebra.TensorProduct.lTensor_ker _ (Ideal.Quotient.mkₐ_surjective O q)).trans (congrArg _ (Ideal.mk_ker (I := q)))
  have le : RingHom.ker f ≤ P := ker.le.trans Ideal.map_comap_le
  refine Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective (f := f) (h q (hP.comap _) _ (Ideal.map_isPrime_of_surjective surj le)
    (Ideal.Quotient.mk_surjective.forall.2 fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ?_)) ?_ surj
  · exact ((Ideal.comap_map_of_surjective f surj P).le.trans (sup_le le_rfl le)) (show (1 : K) ⊗ₜ[O] a ∈ _ from ha)
  · rw [inf_eq_right.2 le, ker]
    exact q.fg_of_isNoetherianRing.map (Algebra.TensorProduct.includeRight : A →ₐ[O] K ⊗[O] A).toRingHom

end Aux

@[instance]
theorem isNoetherianRing_fn : IsNoetherianRing (Fn E A) := Aux.noetherian_of_generic fun q _ =>
  have := ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  have := Aux.finite_residue (Ideal.Quotient.mk q) (.of_surjective _ Ideal.Quotient.mk_surjective)
  Aux.fg_of_generic (A := A ⧸ q)

end ArtinAllFields.SL.RigidGenericFibre
