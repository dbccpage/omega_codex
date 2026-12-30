import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisForms.Separation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisForms.DualCondition
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.UniquenessCocycles
noncomputable section
namespace ArtinSoluble.L.Rep.Uniq
open Matrix Lines
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A k ν ι κ : Type} [CommRing A] [CA.IsCNL A]
  [Field k] [Algebra A k] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {S T Z : Set (Place p)} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν k} {H : Subgroup K.toSubgroup} {γ τ : K.toSubgroup} {l : ν → k}

theorem extend (h : Adapted A W S H γ τ l) {n} {Q : Fin n → Marked p} (hQ : InCoset S Q H γ) (X : Finset H) :
    ∃ (m : ℕ) (P : Fin m → Marked p) (j : Fin n ↪ Fin m), InCoset S P H γ ∧ Q = P ∘ j ∧ ∀ x ∈ X, ∃ z, (P z).w ∉ S ∪ primes K Q ∧
      (P z).w.tame (P z).τ = 1 ∧ ↑((x.1 * γ)⁻¹ * inK K.toSubgroup (P z).φ) ∈ ramKer K (S ∪ primes K Q) := by
  classical
  induction X using Finset.induction with
  | empty => exact ⟨n, Q, .refl _, hQ, rfl, by simp⟩
  | insert x X _ ih =>
    obtain ⟨m, P, j, hP, rfl, hX⟩ := ih
    obtain ⟨q, hq, hD, ht, hn, hr, he, -⟩ := chebotarev (Bundle.level h.level P).toIsPrimeSet (x.1 * γ).2 Set.countable_empty
    have hd : q.IsDeep K := ⟨hq, (hq.isFrob.isDeep_iff hq.moving.not_mem_pPlaces).2 (by simp [he, (h.triv x x.2).2, h.eps_γ])⟩
    have le : S ∪ primes K.toSubgroup (P ∘ j) ⊆ S ∪ primes K.toSubgroup P :=
      Set.union_subset_union_right _ (Set.iUnion_mono' fun i => ⟨j i, le_rfl⟩)
    replace hr : ↑((x.1 * γ)⁻¹ * inK K.toSubgroup q.φ) ∈ ramKer K (S ∪ primes K P) := by simpa [Bundle.coe_φ hd] using hr
    refine ⟨_, vecCons q P, j.trans (Fin.succEmb m), ⟨Bundle.isNew_cons hP.1 hd hn, Fin.cases hD hP.le, Fin.cases ?_ hP.frob⟩, rfl,
      (Finset.forall_mem_insert ..).2 ⟨⟨0, fun a => hn 1 (by rw [one_smul]; exact le a), ht, ramKer_mono le_rfl le hr⟩,
        fun y hy => (hX y hy).imp' Fin.succ fun _ => id⟩⟩
    simpa [mul_assoc] using H.mul_mem (h.normal.conj_mem x x.2 γ⁻¹)
      (mem_of_mem_ramKer h.level.stable h.closed h.inertia (ramKer_mono le_rfl Set.subset_union_left hr))

theorem frob_eq (h : Adapted A W S H γ τ l) (hQ : InCoset S Q H γ) (i) : W (inK K (Q i).φ) = W γ := by
  rw [← mul_inv_cancel_left γ (inK _ _), map_mul, (h.triv _ (hQ.frob i)).1, mul_one]

theorem span_lin (h : Regular A W S) : Submodule.span k (Set.range W.lin) = ⊤ := by
  have := congrArg (Submodule.map (toLin' (R := k) (m := ν) (n := ν)).toLinearMap) h.spans
  rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at this

theorem exists_ne_zero [Nonempty ν] (h : Regular A W S) (hQ : IsNew K S Q) {ℓ : ι → ν → k}
    (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0) (j : κ ↪ ι) (hs : Separates A W S (Q ∘ j) (ℓ ∘ j)) {d}
    (hd : d ∈ forms A W S Q ℓ) (h0 : d ≠ 0) : ∃ J : Finset κ, d (J.map j) ≠ 0 := by
  obtain ⟨e, he⟩ := exists_indep h.toTame h.rep h.hasNoResidualInvariants_of_regular
  obtain ⟨M⟩ := nonempty_lModel h.toTame hQ h.rep hℓ
  obtain ⟨N⟩ := nonempty_lModel (Q := Q ∘ j) h.toTame
    ⟨fun _ => hQ.deep _, fun _ => hQ.not_mem _, fun _ _ g a b => j.injective (hQ.inj _ _ g a b)⟩ h.rep fun i => hℓ (j i)
  obtain ⟨v, -, rfl⟩ := (he.forms_eq h.toTame h.rep h.hasNoResidualInvariants_of_regular hQ hℓ M).1.le hd
  obtain ⟨u, hu⟩ := GModel.num_comp h.toTame hQ h.rep hℓ j M N
  have hc (i) : e i ∈ cycles W := Submodule.subset_span ⟨_, he.choose_spec.1 i⟩
  contrapose! h0
  rw [show v = 0 from funext (Fintype.linearIndependent_iff.1 (hs N e he) v (funext fun J => ?_)), map_zero]
  simpa [GModel.delta, Fintype.linearCombination_apply, fun f => hu (e ∘ f) fun _ => hc _, mul_left_comm _ u.1, ← Finset.mul_sum]
    using h0 J

theorem apply_eq (hT : IsStable K T) {x} (hx : x ∈ W.cocycles A T) {a b : K.toSubgroup} (h : ↑(a⁻¹ * b) ∈ ramKer K T) : x b = x a := by
  have := IsContCocycle.mul hx a (a⁻¹ * b)
  rwa [mul_inv_cancel_left, IsContCocycle.ramKer hx hT h, map_zero, add_zero] at this

theorem tate_scalar {g : K.toSubgroup} {a : k} (ha : a ≠ 0) (hg : eps p g = 1) (h : W g = a • 1) : W.tate A g = a⁻¹ • 1 := by
  have h1 : W g⁻¹ = a⁻¹ • 1 := (eq_inv_smul_iff₀ ha).2 (by simpa [h] using (W.map_mul g g⁻¹).symm)
  have h2 : epsChar K.toSubgroup A k g = 1 := by unfold epsChar; split <;> simp [hg]
  simp [MatRep.tate, h1, h2]

theorem cocycle_and_tateDual_cocycle (h : Adapted A W S H γ τ l) {a : k} (ha : a ≠ 0) (hτ : W τ = a • 1) {x y} (hx : x ∈ W.cocycles A T)
    (hy : y ∈ (W.tate A).cocycles A T) : Coc W H τ a x ∧ Coc (W.tate A) H τ a⁻¹ y :=
  ⟨⟨IsContCocycle.mul hx, fun g hg => (h.triv g hg).1, hτ⟩, IsContCocycle.mul hy,
    fun g hg => (tate_scalar one_ne_zero (h.triv g hg).2 (by simp [(h.triv g hg).1])).trans (by simp), tate_scalar ha h.scalar.1 hτ⟩

theorem exists_products (h : Adapted A W S H γ τ l) (hT : IsLevel K T) (hS : S ⊆ T) (e : ν → k) : ∃ V : Submodule k (H → k), V.FG ∧
    ∀ x ∈ W.cocycles A T, ∀ y ∈ (W.tate A).cocycles A T, (fun g : H => l ⬝ᵥ x (g * γ) * e ⬝ᵥ y (g * γ)) ∈ V := by
  let f (l : ν → k) : (K.toSubgroup → ν → k) →ₗ[k] H → k := .pi fun g => dotProductBilin k k l ∘ₗ .proj (g.1 * γ)
  have fg {W : MatRep K.toSubgroup ν k} (hW : W.IsRep A S) (l) : ((W.cocycles A T).map (f l)).FG :=
    (Module.Finite.iff_fg.1 (Selmer.finite_cocycles h.complex hT (hW.mono hS))).map _
  exact ⟨_, (fg h.rep l).mul (fg (h.rep.tate h.level.pPlaces_subset) e), fun x hx y hy =>
    Submodule.mul_mem_mul (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)⟩

theorem trace_eq {A' : Type} [CommRing A'] [CA.IsCNL A'] {_ : Algebra A' k} {W' : MatRep K.toSubgroup ν k}
    {l'} (h : Adapted A W S H γ τ l) (h' : Adapted A' W' S H γ τ l') (hτ : W τ = W' τ)
    (hd : ∀ (n : ℕ) (Q : Fin n → Marked p), InCoset S Q H γ → Separates A W S Q (fun _ => l) →
      ∃ d ∈ forms A W S Q fun _ => l, d ≠ 0 ∧ d ∈ forms A' W' S Q fun _ => l') (g) : (W g).trace = (W' g).trace := by
  cases isEmpty_or_nonempty ν
  · simp
  obtain ⟨e, he⟩ := h.line.exists_fixed
  obtain ⟨e', he'⟩ := h'.line.exists_fixed
  obtain ⟨n₀, Q₀, h₀, -, sep⟩ := h.exists_separates h.level.toIsPrimeSet
  obtain ⟨n₁, Q₁, i, h₁, rfl, hw⟩ := extend h h₀ {1}
  obtain ⟨w, hw, -⟩ := hw 1 (by simp)
  have hT := Bundle.level h.level Q₁
  obtain ⟨V, fg, hV⟩ := exists_products h hT Set.subset_union_left e
  obtain ⟨V', fg', hV'⟩ := exists_products h' hT Set.subset_union_left e'
  obtain ⟨X, hX⟩ := exists_test (fg.sup fg')
  obtain ⟨n, Q, j, hQ, rfl, hz⟩ := extend h h₁ X
  have hℓ (i) := (frob_eq h hQ i).symm ▸ h.line
  have hI (i) := (Q i).w.I_le_D.trans (hQ.le i)
  obtain ⟨d, d1, d0, d2⟩ := hd n Q hQ (h.1.separates_of_comp hQ.1 hℓ (i.trans j) sep)
  obtain ⟨J, hJ⟩ := exists_ne_zero h.1 hQ.1 hℓ (i.trans j) sep d1 d0
  have wJ : j w ∉ J.map (i.trans j) := fun a => by
    obtain ⟨t, -, ht⟩ := Finset.mem_map.1 a
    obtain rfl := j.injective ht
    exact hw (.inr (Bundle.mem_primes _ ((Q ∘ j) ∘ i) t))
  have JT : ∀ t ∈ insert (j w) (J.map (i.trans j)), (Q t).w ∈ S ∪ primes K (Q ∘ j) := (Finset.forall_mem_insert ..).2
    ⟨.inr (Bundle.mem_primes _ (Q ∘ j) w), Finset.forall_mem_map.2 fun t _ => .inr (Bundle.mem_primes _ (Q ∘ j) (i t))⟩
  obtain ⟨x, hx, y, hy, x0, y0, E⟩ := h.1.exists_pair (e := fun _ => e) hQ.1 hI hℓ (fun i => frob_eq h hQ i ▸ he) d1 hJ wJ
    hT.stable Set.subset_union_left JT
  obtain ⟨x', hx', y', hy', -, -, E'⟩ := h'.1.exists_pair (e := fun _ => e') hQ.1 hI (fun i => frob_eq h' hQ i ▸ h'.line)
    (fun i => frob_eq h' hQ i ▸ he') d2 hJ wJ hT.stable Set.subset_union_left JT
  have key := hX _ (Submodule.sub_mem_sup (hV x hx y hy) (hV' x' hx' y' hy')) fun t ht => by
    obtain ⟨z, a, b, c⟩ := hz t ht
    have := mul_left_cancel₀ (pow_ne_zero 2 hJ) ((E z a b).symm.trans (E' z a b))
    rw [apply_eq hT.stable hx c, apply_eq hT.stable hy c, apply_eq hT.stable hx' c, apply_eq hT.stable hy' c] at this
    exact sub_eq_zero.2 this
  obtain ⟨a, ha, inf⟩ := h.scalar.2
  have a0 : a ≠ 0 := fun a0 => by simpa [ha, a0] using W.map_mul τ τ⁻¹
  have c := cocycle_and_tateDual_cocycle h a0 ha hx hy
  have c' := cocycle_and_tateDual_cocycle h' a0 (hτ ▸ ha) hx' hy'
  have mem := h.inertia (Bundle.τ_mem (hQ.deep (j w)) (hQ.not_mem _))
  exact trace_eq_of_mul h.normal (span_lin h.1) (span_lin h'.1) c.1 c'.1 c.2 c'.2
    (fun b => inf (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rwa [sq, mul_eq_one_iff_eq_inv₀ a0]⟩)) ⟨_, mem, x0⟩ ⟨_, mem, y0⟩
    (fun t ht => sub_eq_zero.1 (congrFun key ⟨t, ht⟩)) g

end ArtinSoluble.L.Rep.Uniq
