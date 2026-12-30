import Gln.AnabelianGeometry.CoveringTowers.Cyclic.FactorSet
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.NodeRegular

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

open Polynomial nonZeroDivisors

namespace SelfDual

variable {S O B ι : Type} [CommRing S] [Ring O] [Algebra S O] [CommRing B] [Algebra S B]

theorem exists_row {π : S[X][X] →ₐ[S] B} (hπ : Function.Surjective π) (β : O →ₗ[S] O →ₗ[S] B)
    (hx : ∀ z, ∃ z', ∀ w, β z' w = π (C X) * β z w) (hy : ∀ z, ∃ z', ∀ w, β z' w = π X * β z w) (b : B) :
    ∀ z, ∃ z', ∀ w, β z' w = b * β z w := by
  let A : Subalgebra S B :=
    { carrier := {b | ∀ z, ∃ z', ∀ w, β z' w = b * β z w}
      mul_mem' := fun h h' z => by
        obtain ⟨u, hu⟩ := h' z
        exact (h u).imp fun v hv w => by rw [hv, hu, mul_assoc]
      add_mem' := fun h h' z => by
        obtain ⟨u, hu⟩ := h z
        obtain ⟨v, hv⟩ := h' z
        exact ⟨u + v, by simp [hu, hv, add_mul]⟩
      algebraMap_mem' := fun s z => ⟨s • z, by simp [← Algebra.smul_def]⟩ }
  obtain ⟨P, rfl⟩ := hπ b
  change P ∈ A.comap π
  induction P using Polynomial.induction_on with
  | C P =>
    induction P using Polynomial.induction_on with
    | C s => exact (A.comap π).algebraMap_mem s
    | add _ _ h h' => rw [C_add]; exact add_mem h h'
    | monomial _ _ h => rw [pow_succ, ← mul_assoc, C_mul]; exact mul_mem h hx
  | add _ _ h h' => exact add_mem h h'
  | monomial _ _ h => rw [pow_succ, ← mul_assoc]; exact mul_mem h hy

theorem isRowSaturated [IsDomain S] [Module.Free S B] [Module.Finite S B] [Fintype ι] (M : Submonoid B)
    (L : Type) [CommRing L] [Algebra B L] [IsLocalization M L] [Algebra S L] [IsScalarTower S B L]
    (β : O →ₗ[S] O →ₗ[S] B) (top : B →ₗ[S] S) (hrow : ∀ b z, ∃ z', ∀ w, β z' w = b * β z w)
    (hsat : ∀ s z, (∀ w, s ∣ top (β z w)) → ∃ y, z = s • y) {g : ι → O}
    (hg : Submodule.span S (Set.range g) = ⊤) :
    IsRowSaturated fun i j => algebraMap B L (β (g i) (g j)) := by
  have gen (z : O) := (Submodule.mem_span_range_iff_exists_fun S).1 (hg.ge (Submodule.mem_top (x := z)))
  let N := Submodule.span B (Set.range fun i j => β (g i) (g j))
  have sat {s : S} (hs : s ≠ 0) {v : ι → B} (h : s • v ∈ N) : v ∈ N := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 h
    choose z hz using fun i => hrow (c i) (g i)
    have e (j : ι) : β (∑ i, z i) (g j) = s • v j := by simpa [hz] using congrFun hc j
    obtain ⟨y, hy⟩ := hsat s (∑ i, z i) fun w => by
      obtain ⟨t, rfl⟩ := gen w
      rw [map_sum, map_sum]
      exact Finset.dvd_sum fun j _ => by
        rw [map_smul, e, map_smul, map_smul]; exact (dvd_mul_right _ _).mul_left _
    obtain ⟨t, rfl⟩ := gen y
    refine (Submodule.mem_span_range_iff_exists_fun B).2 ⟨fun i => algebraMap S B (t i),
      funext fun j => smul_right_injective B hs (Eq.trans ?_ (e j))⟩
    rw [hy]; simp
  let f : (ι → B) →ₗ[B] ι → L := .pi fun i => Algebra.linearMap B L ∘ₗ .proj i
  have : IsLocalizedModule M f := IsLocalizedModule.pi M fun _ => Algebra.linearMap B L
  have hN : Submodule.span L (Set.range fun i j => algebraMap B L (β (g i) (g j))) =
      N.localized' L M f := by
    rw [Submodule.localized'_span, ← Set.range_comp]; rfl
  intro h hh v hv
  rw [hN] at hv ⊢
  obtain ⟨⟨b, t⟩, e⟩ := IsLocalization.surj M h
  obtain ⟨s, hs, c, hc⟩ := ((Algebra.IsIntegral.isIntegral (R := S) b).algebraMap
    (B := L)).isAlgebraic.exists_nonzero_dvd
      (e ▸ mul_mem hh (IsLocalization.map_units L t).mem_nonZeroDivisors)
  have hv : algebraMap S B s • v ∈ N.localized' L M f := by
    rw [algebraMap_smul, ← algebraMap_smul L, hc, ← e, mul_assoc, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ hv
  obtain ⟨⟨v, u⟩, rfl⟩ := IsLocalizedModule.mk'_surjective M f v
  obtain ⟨w, hw, u', e⟩ := hv
  rw [Function.uncurry_apply_pair, ← IsLocalizedModule.mk'_smul, IsLocalizedModule.mk'_eq_mk'_iff] at e
  obtain ⟨k, e⟩ := e
  refine ⟨(k * u') • v, sat hs ?_, _, IsLocalizedModule.mk'_cancel_left f v (k * u') u⟩
  rw [← algebraMap_smul B, smul_comm, mul_smul, e]
  exact N.smul_mem _ (N.smul_mem _ hw)

theorem exists_node [IsRegularRing S] {π : S[X][X] →ₐ[S] B} (hπ : Function.Surjective π) {F : S[X]}
    (hker : RingHom.ker π = Ideal.span {C F, F.map C}) {G : S[X][X]}
    (hG : F.map C - C F = (X - C X) * G) (hG' : G.eval X = derivative F) (Q : Ideal S[X]) [Q.IsPrime]
    (hQ : F ∈ Q) (hQ' : derivative F ∈ Q)
    (hind : ∀ b c, b * F + c * derivative F ∈ Q ^ 2 → b ∈ Q ∧ c ∈ Q) :
    ∃ (P : Ideal B) (_ : P.IsPrime), (∀ d ∈ Q, π (C d) ∈ P) ∧
      IsNode (algebraMap B (Localization.AtPrime P) (π (X - C X))) (algebraMap B _ (π G)) := by
  obtain ⟨Q', _, hm, hsq⟩ : ∃ Q' : Ideal S[X][X], Q'.IsPrime ∧ (∀ P, P ∈ Q' ↔ P.eval X ∈ Q) ∧
      Q' ^ 2 ≤ (Q ^ 2).comap (evalRingHom X) :=
    ⟨Q.comap (evalRingHom X), inferInstance, fun _ => .rfl, Ideal.le_comap_pow _ 2⟩
  have h1 : C F ∈ Q' := by simpa [hm]
  have h2 : X - C X ∈ Q' := by simp [hm]
  have h3 : G ∈ Q' := by rwa [hm, hG']
  have hk : RingHom.ker π.toRingHom = Ideal.span {C F, (X - C X) * G} := by
    rw [← hG, Ideal.span_pair_sub_left]; exact hker
  have hle : RingHom.ker π.toRingHom ≤ Q' :=
    hk.trans_le (Ideal.span_le.2 (Set.pair_subset h1 (Q'.mul_mem_left _ h3)))
  have := Ideal.map_isPrime_of_surjective (f := π.toRingHom) hπ hle
  refine ⟨Q'.map π.toRingHom, this, fun d hd => Ideal.mem_map_of_mem π.toRingHom (by simpa [hm]),
    IsNode.localization (π := π.toRingHom) hπ hk _
      ((Ideal.comap_map_of_surjective' π.toRingHom hπ Q').trans (sup_eq_left.2 hle)).symm h1 h2 h3
      fun a b c h => ?_⟩
  obtain ⟨ha, hc⟩ := hind (a.eval X) (c.eval X) (by simpa [hG'] using hsq h)
  rw [← hm] at ha hc
  rw [sq, Submodule.add_mem_iff_left _ (Ideal.mul_mem_mul hc h3),
    Submodule.add_mem_iff_right _ (Ideal.mul_mem_mul ha h1)] at h
  have key (P : S[X][X]) (h : P ∈ Q' * Q') : derivative P ∈ Q' := by
    refine Submodule.mul_induction_on h (fun u hu v hv => ?_) fun u v hu hv => ?_
    · rw [derivative_mul]; exact add_mem (Q'.mul_mem_left _ hv) (Q'.mul_mem_right _ hu)
    · rw [derivative_add]; exact add_mem hu hv
  exact ⟨ha, by simpa [hm] using key _ h, hc⟩

theorem free_of_forms [Module.Finite S O] [Fintype ι] (q : Ideal S) [q.IsPrime] (l : O →ₗ[S] ι → S)
    (h : ∀ z, (∀ i, l z i ∈ q) → ∃ s ∉ q, s • z ∈ q • (⊤ : Submodule S O)) :
    Module.Free (Localization.AtPrime q) (LocalizedModule q.primeCompl O) := by
  let A := Localization.AtPrime q
  let k := IsLocalRing.ResidueField A
  let e := LocalizedModule.mkLinearMap q.primeCompl O
  let f : (ι → S) →ₗ[S] ι → A := .pi fun i => Algebra.linearMap S A ∘ₗ .proj i
  have he := IsLocalizedModule.isBaseChange q.primeCompl A e
  obtain ⟨r, hr⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective
    (he.lift (f ∘ₗ l))).2 <| (injective_iff_map_eq_zero _).2 fun t ht => by
      classical
      obtain ⟨m, rfl⟩ := TensorProduct.mk_surjective A _ k Ideal.Quotient.mk_surjective t
      obtain ⟨⟨z, u⟩, hz⟩ := IsLocalizedModule.surj q.primeCompl e m
      replace hz : algebraMap S A u • m = e z := (algebraMap_smul A u.1 m).trans hz
      have h0 : (1 : k) ⊗ₜ[A] f (l z) = 0 := by
        rw [← LinearMap.comp_apply, ← he.lift_eq, ← hz, map_smul, TensorProduct.tmul_smul]
        exact smul_eq_zero_of_right _ ht
      obtain ⟨s, hs, hq⟩ := h z fun i => by
        have := congrFun (congrArg (TensorProduct.piScalarRightHom A A k ι) h0) i
        simpa [f, ← Algebra.algebraMap_eq_smul_one, k, A, IsLocalization.AtPrime.isUnit_to_map_iff _ q]
          using this
      have h1 : (1 : k) ⊗ₜ[A] e (s • z) = 0 := by
        refine Submodule.smul_induction_on (p := fun z => (1 : k) ⊗ₜ[A] e z = 0) hq (fun c hc w _ => ?_)
          fun _ _ h h' => by rw [map_add, TensorProduct.tmul_add, h, h', add_zero]
        rw [map_smul, ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one,
          Ideal.algebraMap_residueField_eq_zero.2 hc, TensorProduct.zero_tmul]
      rwa [map_smul, ← algebraMap_smul A s, ← hz, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        (IsLocalization.map_units A (⟨s, hs⟩ : q.primeCompl)).smul_eq_zero,
        (IsLocalization.map_units A u).smul_eq_zero] at h1
  have := Module.Projective.of_split _ r hr
  exact Module.free_of_flat_of_isLocalRing

variable {tr : O →ₗ[S] S} {a : O} {F : S[X]} {x y : B} {q : Ideal S}

theorem exists_pow_mul_mul_pow_mem (β : FactorSet tr a F x y)
    (hrow : ∀ b z, ∃ z', ∀ w, β.form z' w = b * β.form z w)
    (hnd : ∀ z, (∀ w, tr (z * w) = 0) → z = 0) [q.IsPrime] (e : O)
    (he : ∀ P : Ideal B, P.IsPrime → P.comap (algebraMap S B) = q → β.form e e ∈ P → x * y ∈ P) :
    ∃ s ∉ q, ∃ N : ℕ, ∀ z, (∀ w, tr (z * w) ∈ q) →
      s • (a ^ N * z * a ^ N) ∈ q • (⊤ : Submodule S O) := by
  let I := q.map (algebraMap S B) ⊔ Ideal.span {β.form e e}
  obtain ⟨b, hb, hM⟩ := (Set.not_disjoint_iff (s := (I : Set B))
    (t := (q.primeCompl.map (algebraMap S B) ⊔ .powers (x * y) : Submonoid B))).1 fun h => by
      obtain ⟨P, hP, hI, h⟩ := I.exists_le_prime_disjoint _ h
      refine Set.disjoint_left.1 h (he P hP (le_antisymm (fun s hs => by_contra fun hq => ?_)
        (Ideal.map_le_iff_le_comap.1 (le_sup_left.trans hI)))
          (hI (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
            (Submonoid.mem_sup_right (Submonoid.mem_powers _))
      exact Set.disjoint_left.1 h hs (Submonoid.mem_sup_left ⟨s, hq, rfl⟩)
  obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨N, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hM
  obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 hb
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  refine ⟨s, hs, N, fun z hz => ?_⟩
  have row {b : B} (hb : b ∈ q.map (algebraMap S B)) (z : O) :
      ∃ z' ∈ q • (⊤ : Submodule S O), ∀ w, β.form z' w = b * β.form z w := by
    refine Submodule.smul_induction_on ((Ideal.smul_top_eq_map q).ge hb) (fun t ht b _ => ?_) ?_
    · obtain ⟨u, hu⟩ := hrow b z
      exact ⟨t • u, Submodule.smul_mem_smul ht trivial, by simp [hu]⟩
    · rintro _ _ ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
      exact ⟨u + v, add_mem hu hv, by simp [eu, ev, add_mul]⟩
  obtain ⟨u, hu, eu⟩ := row hb z
  obtain ⟨v, hv, ev⟩ := row (Ideal.mul_mem_left _ c ((Ideal.smul_top_eq_map q).le (β.mem q z hz e))) e
  have pow (N : ℕ) (w : O) : β.form (a ^ N * z * a ^ N) w = (x * y) ^ N * β.form z w := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ' (x * y), mul_assoc (x * y), ← ih, mul_assoc x, ← β.fst_mul, ← β.mul_fst]
      nth_rw 1 [pow_succ']
      simp only [pow_succ, mul_assoc]
  convert add_mem hu hv
  refine sub_eq_zero.1 (hnd _ fun w => ?_)
  rw [← β.top_form, ← β.top.map_zero]
  congr 1
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    pow, eu, ev]
  rw [Algebra.smul_def]
  linear_combination c * β.minor z w e e - β.form z w * hbc

theorem mul_mul_mem (hc : ∀ z w, tr (z * w) = tr (w * z)) {s : S}
    (h : ∀ z, (∀ w, tr (z * w) ∈ q) → s • (a * z * a) ∈ q • (⊤ : Submodule S O)) {t : O}
    (ht : t ∈ TwoSidedIdeal.span (insert a (algebraMap S O '' q))) :
    ∀ z, (∀ w, tr (z * w) ∈ q) → s • (t * z * t) ∈ q • (⊤ : Submodule S O) := by
  have hf (f : O →ₗ[S] O) {z : O} (h : z ∈ q • (⊤ : Submodule S O)) : f z ∈ q • (⊤ : Submodule S O) :=
    Submodule.smul_top_le_comap_smul_top q f h
  have zl (u : O) {z : O} (h : ∀ w, tr (z * w) ∈ q) (w : O) : tr (u * z * w) ∈ q := by
    rw [mul_assoc, hc, mul_assoc]; exact h _
  have zr (u : O) {z : O} (h : ∀ w, tr (z * w) ∈ q) (w : O) : tr (z * u * w) ∈ q := by
    rw [mul_assoc]; exact h _
  have h1 : ∀ z, (∀ w, tr (z * w) ∈ q) → s • (t * z * a) ∈ q • (⊤ : Submodule S O) := by
    induction ht using TwoSidedIdeal.span_induction with
    | mem t ht =>
      obtain rfl | ⟨c, hc, rfl⟩ := ht
      · exact h
      · intro z _
        rw [mul_assoc, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem_smul hc trivial)
    | zero => simp
    | add _ _ _ _ h h' => exact fun z hz => by simpa [add_mul] using add_mem (h z hz) (h' z hz)
    | neg _ _ h => simpa using h
    | left_absorb u _ _ h => exact fun z hz => by simpa [mul_assoc] using hf (.mulLeft S u) (h z hz)
    | right_absorb u _ _ h => exact fun z hz => by simpa [mul_assoc] using h _ (zl u hz)
  suffices ∀ r ∈ TwoSidedIdeal.span (insert a (algebraMap S O '' q)), ∀ z, (∀ w, tr (z * w) ∈ q) →
    s • (t * z * r) ∈ q • (⊤ : Submodule S O) from this t ht
  intro r hr
  induction hr using TwoSidedIdeal.span_induction with
  | mem r hr =>
    obtain rfl | ⟨c, hc, rfl⟩ := hr
    · exact h1
    · intro z _
      rw [← Algebra.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem_smul hc trivial)
  | zero => simp
  | add _ _ _ _ h h' => exact fun z hz => by simpa [mul_add] using add_mem (h z hz) (h' z hz)
  | neg _ _ h => simpa using h
  | left_absorb u _ _ h => exact fun z hz => by simpa [mul_assoc] using h _ (zr u hz)
  | right_absorb u _ _ h => exact fun z hz => by simpa [mul_assoc] using hf (.mulRight S u) (h z hz)

theorem exists_differenceQuotient [IsDomain S] (hF : F.Monic) (h1 : F ≠ 1) :
    ∃ G : S[X][X], F.map C - C F = (X - C X) * G ∧ G.eval X = derivative F ∧ G.Monic ∧
      F.natDegree = G.natDegree + 1 := by
  obtain ⟨G, hG⟩ := X_sub_C_dvd_sub_C_eval (p := F.map C) (a := X)
  rw [eval_map, eval₂_C_X] at hG
  have hm : G.Monic := (monic_X_sub_C X).of_mul_monic_left <| hG ▸ (hF.map C).sub_of_left
    (degree_C_le.trans_lt (by rw [hF.degree_map]; exact hF.degree_pos.2 h1))
  refine ⟨G, hG, ?_, hm, ?_⟩
  · simpa [eval_map] using (congrArg (fun P => (derivative P).eval X) hG).symm
  · have := congrArg natDegree hG
    rwa [natDegree_sub_C, hF.natDegree_map, (monic_X_sub_C X).natDegree_mul hm, natDegree_X_sub_C,
      add_comm] at this

end SelfDual

open SelfDual

variable {S O Ω : Type} [CommRing S] [IsDomain S] [IsRegularRing S] [Ring O] [Algebra S O]
  [Module.Finite S O] [Field Ω] [Algebra S Ω] [FaithfulSMul S Ω] {n : ℕ}

theorem free_of_selfDual (ι : O →ₐ[S] Matrix (Fin n) (Fin n) Ω) (tr : O →ₗ[S] S)
    (htr : ∀ z, algebraMap S Ω (tr z) = (ι z).trace)
    (hsat : ∀ (s : S) (z : O), (∀ w, s ∣ tr (z * w)) → ∃ y, z = s • y)
    (a : O) (F : S[X]) (hF : F.map (algebraMap S Ω) = (ι a).charpoly)
    (q : Ideal S) [q.IsPrime] (Q : Ideal S[X]) [Q.IsPrime] (hQ : F ∈ Q) (hQ' : derivative F ∈ Q)
    (hind : ∀ b c, b * F + c * derivative F ∈ Q ^ 2 → b ∈ Q ∧ c ∈ Q)
    (hroot : ∀ (k : Type) [CommRing k] [IsDomain k] (φ : S →+* k), RingHom.ker φ = q → ∀ x y : k,
      x ≠ 0 → y ≠ 0 → F.eval₂ φ x = 0 → F.eval₂ φ y = 0 → x = y ∧ ∀ P : S[X], P.eval₂ φ x = 0 → P ∈ Q)
    (hfull : ∀ N : ℕ, ∃ s ∉ q,
      algebraMap S O s ∈ TwoSidedIdeal.span (insert (a ^ N) (algebraMap S O '' q))) :
    Module.Free (Localization.AtPrime q) (LocalizedModule q.primeCompl O) := by
  have inj := FaithfulSMul.algebraMap_injective S Ω
  have comm (z w : O) : tr (z * w) = tr (w * z) :=
    inj (by rw [htr, htr, map_mul, map_mul, Matrix.trace_mul_comm])
  have hm : F.Monic := monic_of_injective inj (hF ▸ Matrix.charpoly_monic _)
  obtain ⟨G, hG, hG', hGm, hd⟩ := exists_differenceQuotient hm fun h => Q.one_notMem (h ▸ hQ)
  obtain ⟨B, _, _, _, _, π, top, hπ, hker, htop⟩ := FactorSet.exists_ring hm hd
  have hC (P : S[X]) : aeval (π (C X)) P = π (C P) :=
    (aeval_algHom_apply (π.comp CAlgHom) X P).trans (by simp)
  have hx : aeval (π (C X)) F = 0 := (hC F).trans (hker.ge (Ideal.subset_span (by simp)))
  have hy : aeval (π X) F = 0 := by
    rw [aeval_algHom_apply]; exact hker.ge (Ideal.subset_span (.inr rfl))
  obtain ⟨β⟩ := FactorSet.nonempty ι htr hF hG hGm hx hy top htop
  have row := exists_row hπ β.form (fun z => ⟨_, β.mul_fst z⟩) fun z => ⟨_, β.fst_mul z⟩
  have col := exists_row hπ β.form.flip (fun z => ⟨z * a, fun w => β.snd_mul w z⟩)
    fun z => ⟨a * z, fun w => β.mul_snd w z⟩
  obtain ⟨m, g, hg1, hg⟩ : ∃ (m : ℕ) (g : Fin (m + 1) → O), g 0 = 1 ∧
      Submodule.span S (Set.range g) = ⊤ := by
    obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := S) (M := O)
    exact ⟨m, Fin.cons 1 g, rfl, by simp [Submodule.span_insert, hg]⟩
  obtain ⟨e, he⟩ : ∃ e, β.diag e ∉ Q := by
    obtain ⟨P, _, hP, N⟩ := exists_node hπ hker hG hG' Q hQ hQ' hind
    let f := algebraMap B (Localization.AtPrime P)
    obtain ⟨i, hi⟩ := N.exists_isUnit (d := fun i => f (π (C (β.diag (g i))))) (t := 0)
      (isRowSaturated P.primeCompl _ β.form β.top row (by simpa only [β.top_form]) hg)
      (isRowSaturated P.primeCompl _ β.form.flip β.top col
        (fun s z h => hsat s z fun w => by rw [comm, ← β.top_form]; exact h w) hg)
      (fun i j k l => by rw [← map_mul, β.minor, map_mul])
      (fun i j => by simpa only [hC, map_sub, map_mul] using map_dvd f (β.dvd (g i) (g j)))
      (by
        rw [hg1, β.diag_one, ← hG', dvd_sub_comm, ← map_sub, ← map_sub]
        exact map_dvd f (map_dvd π X_sub_C_dvd_sub_C_eval))
    exact ⟨g i, fun h => (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).1 hi (hP _ h)⟩
  obtain ⟨s, hs, N, h⟩ := exists_pow_mul_mul_pow_mem (q := q) β row
    (fun z h => by simpa using hsat 0 z (by simpa)) e fun P _ hq hP => by_contra fun hxy => by
      let φ := Ideal.Quotient.mkₐ S P
      have hφ {b : B} : φ b = 0 ↔ b ∈ P := Ideal.Quotient.eq_zero_iff_mem
      obtain ⟨h1, h2⟩ := hroot (B ⧸ P) (algebraMap S _) (hq ▸ Ideal.ext fun s => hφ) (φ (π (C X)))
        (φ (π X)) (fun h => hxy (P.mul_mem_right _ (hφ.1 h))) (fun h => hxy (P.mul_mem_left _ (hφ.1 h)))
        (by rw [← aeval_def, aeval_algHom_apply, hx, map_zero])
        (by rw [← aeval_def, aeval_algHom_apply, hy, map_zero])
      refine he (h2 _ ?_)
      rw [← aeval_def, aeval_algHom_apply]
      simpa [h1, hφ.2 hP] using map_dvd φ (β.dvd e e)
  obtain ⟨t, ht, hspan⟩ := hfull N
  refine free_of_forms q (.pi fun i => tr ∘ₗ .mulRight S (g i)) fun z hz =>
    ⟨s * t * t, q.primeCompl.mul_mem (q.primeCompl.mul_mem hs ht) ht, ?_⟩
  have := mul_mul_mem comm h hspan z fun w =>
    (Submodule.span_le (p := Submodule.comap (tr ∘ₗ .mulLeft S z) q)).2
      (Set.range_subset_iff.2 hz) (hg.ge (Submodule.mem_top (x := w)))
  rwa [← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, smul_smul] at this

end MainClauses.AnabelianReciprocity.Tower.Cyclic
