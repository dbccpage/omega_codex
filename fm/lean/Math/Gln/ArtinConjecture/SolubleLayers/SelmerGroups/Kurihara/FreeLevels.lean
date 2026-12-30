import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.EulerFactors
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.ExpansionFree
noncomputable section
namespace ArtinSoluble.System
open Iwasawa Expansion
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A B ι : Type} [CommRing A] [CommRing B]
  {S T U : Set (Place p)} {θ : System K.toSubgroup A} {Q : ι → Marked p}
  {f : Iwasawa A (Cl K.toSubgroup S) →+* B} {𝒞 𝒞' : Marked p → Prop}

theorem zpFinite (h : IsLevel K S) : IsFiniteZpModule p (Cl K.toSubgroup S) where
  prime := Fact.out
  isTopologicalGroup := inferInstance
  compactSpace := inferInstance
  totallyDisconnectedSpace := inferInstance
  pow_mem U g := (Cl.exists_pow_mem U).imp fun _ h => h g
  fg := (Cl.fg h.toIsPrimeSet).imp fun s hs => by
    rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, hs]; rfl

theorem IsRichPrimeClass.isRichPrimeClass_of_frobenius_mem {𝒜 : Set (𝔾 p)} (h : Aux.Rich K 𝒜) (hT : IsLevel K T)
    (k : ∀ a ∈ 𝒜, a ∈ K → ∀ q : Marked p, q.IsDeep K → q.w.D ≤ K → q.w ∉ T → a⁻¹ * q.φ ∈ ramKer K T → 𝒞 q) :
    IsRichPrimeClass K 𝒞 := ⟨T, hT, h.mono fun a ha hK => k a ha hK.1⟩

theorem IsRichPrimeClass.mono (h : IsRichPrimeClass K 𝒞) (hS : IsLevel K S)
    (k : ∀ q : Marked p, q.IsDeep K → q.w.D ≤ K → q.w ∉ S → 𝒞 q → 𝒞' q) : IsRichPrimeClass K 𝒞' := by
  obtain ⟨T, hT, h⟩ := h
  exact .isRichPrimeClass_of_frobenius_mem h (hT.union hS.toIsPrimeSet) fun a ha _ q h1 h2 h3 h4 =>
    k q h1 h2 (h3 ∘ .inr) (ha q h1 h2 (h3 ∘ .inl) (ramKer_mono le_rfl Set.subset_union_left h4))

theorem IsRichPrimeClass.imp (h : IsRichPrimeClass K 𝒞) (k : ∀ q, 𝒞 q → 𝒞' q) : IsRichPrimeClass K 𝒞' :=
  h.mono (isLevel_pPlaces _) fun q _ _ _ => k q

theorem IsRichPrimeClass.of_subgroup (hS : IsLevel K S) (M : Subgroup (Cl K.toSubgroup S))
    (h : ∃ g ∈ K, eps p g = 1 ∧ cl K S g ∉ M) : IsRichPrimeClass K fun q => cl K S q.φ ∉ M := by
  have mem : ∀ g ∈ K.toSubgroup, g ∈ (M.comap (toCl K.toSubgroup S).toMonoidHom).map K.toSubgroup.subtype ↔ cl K S g ∈ M :=
    fun g hg => ⟨fun ⟨x, hx, e⟩ => by subst e; simpa using hx, fun h => ⟨⟨g, hg⟩, by rwa [cl_of_mem hg] at h, rfl⟩⟩
  obtain ⟨g, h1, h2, h3⟩ := h
  refine .isRichPrimeClass_of_frobenius_mem (Aux.Generates.compl fun k => h3 ((mem g h1).1 (k ⟨h1, h2⟩))) hS fun a ha hK q hq _ _ h4 k => ?_
  have := cl_mul (K := K.toSubgroup) (S := S) hK (ramKer_le K S h4)
  rw [mul_inv_cancel_left, cl_eq_one_of_mem_ramKer h4, mul_one] at this
  exact ha ((mem a hK).2 (this ▸ k))

theorem IsRichPrimeClass.exists_free (h : IsRichPrimeClass K 𝒞) (hp : p ≠ 2) (hK : TotallyComplex K.toSubgroup)
    (hT : IsLevel K T) : ∃ U, IsLevel K U ∧ T ⊆ U ∧
      (∀ w ∈ U \ T, ∃ q : Marked p, q.IsDeep K ∧ q.w ∉ T ∧ w ∈ q.w.prime K ∧ 𝒞 q) ∧
      ∀ {ι : Type} (Q : ι → Marked p), (∀ i, (Q i).IsDeep K) → (∀ i, (Q i).w ∈ T) →
        (∀ i j, ∀ g ∈ K.toSubgroup, g • (Q i).w = (Q j).w → i = j) → IsFree K U Q := by
  classical
  obtain ⟨T₀, h0, h⟩ := h
  obtain ⟨Z, h1, h2, h3⟩ := Aux.exists_onto hp hK (hT.union h0.toIsPrimeSet) h
  have hU := hT.union h1.primeSet
  refine ⟨T ∪ Z, hU, Set.subset_union_left, fun w hw => ?_, fun Q d m inj => ?_⟩
  · obtain ⟨q, q1, q2, q3, q4, ⟨a, a1, -, a3⟩, -⟩ := h1.frob w (hw.1.resolve_left hw.2)
    have n : q.w ∉ T ∪ T₀ := by simpa only [one_smul] using h1.avoid _ q1 1
    exact ⟨q, ⟨q3, h2 _ q1⟩, n ∘ .inl, q2,
      a1 q ⟨q3, h2 _ q1⟩ q4 (n ∘ .inr) (ramKer_mono le_rfl Set.subset_union_right a3)⟩
  · obtain ⟨F, hF⟩ := h3.free Q d (fun i => .inl (m i)) inj hU.stable Set.subset_union_right fun i => .inl (m i)
    have e : ∀ k, F (Sum.elim (fun i => cl K (T ∪ Z) (Q i).τ) (fun i => cl K (T ∪ Z) (Q i).φ) k) =
        .ofAdd (Pi.single k 1) := fun k => by cases k; exacts [(hF _).1, (hF _).2]
    intro k
    obtain ⟨π, hπ⟩ : ∃ π : Cl K.toSubgroup (T ∪ Z) →ₜ* Multiplicative ℤ_[p], ∀ x, π x = .ofAdd ((F x).toAdd k) :=
      ⟨⟨⟨⟨fun x => .ofAdd ((F x).toAdd k), by simp⟩, fun x y => by simp⟩,
        continuous_ofAdd.comp ((continuous_apply k).comp (continuous_toAdd.comp F.continuous))⟩, fun _ => rfl⟩
    exact ⟨π, by simp [hπ, e], fun j hj => by simp [hπ, e, hj.symm]⟩

theorem KuriharaRichHypotheses.exists_free (h : θ.KuriharaRichHypotheses S f) (hT : IsLevel K T) (hS : S ⊆ T) : ∃ U, IsLevel K U ∧ T ⊆ U ∧
      (∀ w ∈ U \ T, w.IsDeep K ∧ ∀ φ, w.IsFrob K φ → IsUnit (f (θ.euler S w φ))) ∧
      ∀ {ι : Type} (Q : ι → Marked p), (∀ i, (Q i).IsDeep K) → (∀ i, (Q i).w ∈ T) →
        (∀ i j, ∀ g ∈ K.toSubgroup, g • (Q i).w = (Q j).w → i = j) → IsFree K U Q := by
  obtain ⟨U, h1, h2, h3, h4⟩ := h.rich.exists_free h.odd h.complex hT
  refine ⟨U, h1, h2, fun w hw => ?_, h4⟩
  obtain ⟨q, q1, q2, q3, q4⟩ := h3 w hw
  refine ⟨by obtain ⟨g, hg, rfl⟩ := q3; exact q1.deep.smul hg, fun φ hφ => ?_⟩
  rwa [h.normRel.euler_eq (fun k => q2 (hS k)) q1.isFrob q3 hφ]

theorem IsFree.mono (h : IsFree K T Q) (k : T ⊆ U) : IsFree K U Q := fun i => by
  obtain ⟨π, h1, h2⟩ := h i
  have e : ∀ j, (π.comp (Cl.map le_rfl k)) (Sum.elim (fun i => cl K U (Q i).τ) (fun i => cl K U (Q i).φ) j) =
      π (Sum.elim (fun i => cl K T (Q i).τ) (fun i => cl K T (Q i).φ) j) := fun j => by
    cases j <;> exact congrArg π (map_cl k _)
  exact ⟨_, (e i).trans h1, fun j hj => (e j).trans (h2 j hj)⟩

theorem cl_tau {q : Marked p} (h : q.IsDeep K) (hS : q.w ∉ S) : cl K S q.τ = 1 :=
  cl_eq_one_of_mem_I hS h.isTau.1.1

section arcs
open PowerSeries
variable {h : S ⊆ T} {F : Iwasawa A (Cl K.toSubgroup T) →+* PowerSeries B} {x y : ι → B}

theorem IsFree.exists_arc [PComplete p A] [Finite ι] (hQ : IsFree K T Q) (hT : IsLevel K T) (h : S ⊆ T)
    (f : Iwasawa A (Cl K.toSubgroup S) →+* B) (x y : ι → B) : ∃ F, IsArc Q f h F x y ∧
      (∀ i, F (of A (cl K T (Q i).τ)) = C (f (of A (cl K S (Q i).τ))) * (1 + C (x i) * X)) ∧
      ∀ i, F (of A (cl K T (Q i).φ)) = C (f (of A (cl K S (Q i).φ))) * (1 - C (y i) * X) := by
  have := zpFinite hT
  obtain ⟨F, h1, h2, h3⟩ : ∃ F : Iwasawa A (Cl K.toSubgroup T) →+* PowerSeries B,
      (∀ r, constantCoeff (F r) = f (lower K A h r)) ∧
      (∀ a, F (algebraMap A _ a) = C (f (lower K A h (algebraMap A _ a)))) ∧
      ∀ k, F (of A (Sum.elim (fun i => cl K T (Q i).τ) (fun i => cl K T (Q i).φ) k)) =
        C (f (lower K A h (of A (Sum.elim (fun i => cl K T (Q i).τ) (fun i => cl K T (Q i).φ) k)))) *
          (1 + C (Sum.elim x (-y) k) * X) :=
    exists_deformation hQ (f.comp (lower K A h).toRingHom) (fun k => (C (Sum.elim x (-y) k) * X : PowerSeries B))
      fun k => (by simp : constantCoeff (C (Sum.elim x (-y) k) * X) = 0)
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, lower_of, Pi.neg_apply, map_neg, neg_mul,
    ← sub_eq_add_neg] at h3
  exact ⟨F, ⟨h1, by simpa using h2, fun i => by simp [h3.1], fun i => by simp [h3.2]⟩, h3⟩

theorem IsArc.lead_tau (hF : IsArc Q f h F x y) {i : ι} (hd : (Q i).IsDeep K) (hS : (Q i).w ∉ S) :
    Lead 1 (F (of A (cl K T (Q i).τ) - 1)) (x i) := by
  simpa [hF.tau, cl_tau hd hS] using Lead.one (a := F (of A (cl K T (Q i).τ) - 1)) (by simp [hF.const, cl_tau hd hS])

theorem IsArc.lead_euler (hF : IsArc Q f h F x y) {i : ι} (h0 : f (θ.euler S (Q i).w (Q i).φ) = 0) :
    Lead 1 (F (θ.euler T (Q i).w (Q i).φ)) (y i * f (θ.cofactor S (Q i))) := by
  rw [apply_euler] at h0
  have := Lead.eval₂ _ h0 (a := F (of A (cl K T (Q i).φ))) (Lead.one (by simp [hF.const]))
  convert this using 1
  · rw [apply_euler, Polynomial.eval_map, Polynomial.eval₂_map]
    congr 1; exact RingHom.ext hF.alg
  · rw [apply_cofactor, map_sub, hF.phi, coeff_succ_C]; ring
end arcs

variable [PComplete p A]

theorem lower_surjective (hT : IsLevel K T) (hU : IsLevel K U) (h : U ⊆ T) : Function.Surjective (lower K A h) := by
  have := zpFinite hT
  have := zpFinite hU
  exact push_surjective (Cl.map_surjective _ h)

theorem ker_lower_le (hT : IsLevel K T) (hd : ∀ i, (Q i).IsDeep K) (I : Finset ι)
    (hU : IsLevel K (T \ ⋃ i ∈ I, (Q i).w.prime K)) :
    RingHom.ker (lower K A (Set.diff_subset (s := T) (t := ⋃ i ∈ I, (Q i).w.prime K))) ≤
      augIdeal A ((fun i => cl K T (Q i).τ) '' I) := by
  have := zpFinite hT
  have := zpFinite hU
  rw [ker_push, ← augIdeal_topologicalClosure ((fun i => cl K T (Q i).τ) '' I)]
  refine Ideal.span_mono (Set.image_mono ?_)
  set M := (Subgroup.closure ((fun i => cl K T (Q i).τ) '' I)).topologicalClosure
  have hM : IsClosed (M : Set (Cl K.toSubgroup T)) := Subgroup.isClosed_topologicalClosure _
  change (Cl.map (le_refl K.toSubgroup) (Set.diff_subset (s := T) (t := ⋃ i ∈ I, (Q i).w.prime K))).toMonoidHom.ker ≤ M
  rw [Cl.ker_map]
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) hM
  rintro _ ⟨w, hw, x, hx, rfl⟩
  obtain ⟨i, hi, g, hg, rfl⟩ := Set.mem_iUnion₂.1 (not_not.1 fun k => hw.2 ⟨hw.1, k⟩)
  have := (hd i).isTau.I_le (hd i).moving (H := (M.comap (toCl K.toSubgroup T).toMonoidHom).map K.toSubgroup.subtype)
    (K.isClosed.isClosedMap_subtype_val _ (hM.preimage (toCl K.toSubgroup T).continuous))
    ⟨⟨_, (hd i).isTau.1.2⟩, Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
      ⟨i, hi, cl_of_mem (hd i).isTau.1.2⟩), rfl⟩
  obtain ⟨z, hz, e⟩ := @this (g⁻¹ * x * g) ⟨Place.mem_I_smul.1 hx.1, K.toSubgroup.mul_mem (K.toSubgroup.mul_mem (inv_mem hg) hx.2) hg⟩
  rw [← cl_conj (inv_mem hg) x, inv_inv, ← e]
  simpa using hz

theorem subset_sdiff (hS : IsLevel K S) (h : S ⊆ T) (hQ : ∀ i, (Q i).w ∉ S) (I : Finset ι) :
    S ⊆ T \ ⋃ i ∈ I, (Q i).w.prime K :=
  Set.subset_diff.2 ⟨h, Set.disjoint_iUnion₂_right.2 fun i _ => disjoint_prime hS.stable (hQ i)⟩

theorem isLevel_sdiff (hS : IsLevel K S) (hT : IsLevel K T) (h : S ⊆ T) (hQ : ∀ i, (Q i).w ∉ S) (I : Finset ι) :
    IsLevel K (T \ ⋃ i ∈ I, (Q i).w.prime K) :=
  ⟨hT.toIsPrimeSet.diff (isPrimeSet_biUnion _ I).stable, hS.pPlaces_subset.trans (subset_sdiff hS h hQ I)⟩

theorem NormRel.exists_form [Fintype ι] [DecidableEq ι] (hθ : θ.NormRel S) (hT : IsLevel K T) (h : S ⊆ T)
    (hd : ∀ i, (Q i).IsDeep K) (hS : ∀ i, (Q i).w ∉ S) (inj : ∀ i j, ∀ g ∈ K.toSubgroup, g • (Q i).w = (Q j).w → i = j)
    (hQ : ∀ i, (Q i).w ∈ T) (hf : IsFree K T Q) :
    ∃ c, θ.meas T = form c (fun i => of A (cl K T (Q i).τ) - 1) fun i => θ.euler T (Q i).w (Q i).φ := by
  have := zpFinite hT
  have lev := isLevel_sdiff hθ.level hT h hS
  choose t ht using fun I => lower_surjective hT (lev I) Set.diff_subset (θ.meas _)
  have t0 : ∀ U (k : U ⊆ T), U = T → lower K A k (t ∅) = θ.meas U → t ∅ = θ.meas T := by
    rintro U k rfl; simp
  rw [← t0 _ _ (by simp) (ht ∅)]
  refine exists_form_of_free hf (fun i => θ.H (Q i).w) t fun I i hi => ker_lower_le hT hd _ (lev _) ?_
  have sub := prime_subset (lev I).stable ⟨hQ i, notMem_biUnion (v := fun i => (Q i).w) inj hi⟩
  have e : T \ ⋃ j ∈ I, (Q j).w.prime K = (T \ ⋃ j ∈ insert i I, (Q j).w.prime K) ∪ (Q i).w.prime K := by
    rw [Finset.set_biUnion_insert, Set.union_comm ((Q i).w.prime K), ← Set.diff_diff, Set.diff_union_of_subset sub]
  have k := (hθ.mono (lev (insert i I)) (subset_sdiff hθ.level h hS _)).lower_eq'
    (fun k => k.2 (Set.mem_biUnion (Finset.mem_insert_self i I) (Place.mem_prime_self _ _))) (hd i).isFrob
    (Set.subset_union_left.trans e.ge) e
  rw [← ht I, push_push_map] at k
  change t I - θ.euler T (Q i).w (Q i).φ * _ ∈ _
  rw [RingHom.mem_ker, map_sub, map_mul, lower_euler, ht, sub_eq_zero]
  exact k

end ArtinSoluble.System
