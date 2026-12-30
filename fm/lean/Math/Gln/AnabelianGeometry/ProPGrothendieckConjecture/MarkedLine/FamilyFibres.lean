import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Specialization

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
theorem vl_moebius {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) {z a} (h : HasValueAtPlace₄ V z a) (α β : K) {γ δ : K} (o : γ * a - δ ≠ 0) :
    HasValueAtPlace₄ V ((algebraMap K Ω α * z - algebraMap K Ω β) / (algebraMap K Ω γ * z - algebraMap K Ω δ)) ((α * a - β) / (γ * a - δ)) :=
  .div v ((div_mul_cancel₀ _ o).symm ▸ ((hasValueAtPlace_algebraMap_const α).mul v h).sub (hasValueAtPlace_algebraMap_const β)) (((hasValueAtPlace_algebraMap_const γ).mul v h).sub (hasValueAtPlace_algebraMap_const δ)) o
theorem cm_lt {A B : Type} [Field A] [Field B] (f : A →+* B) (V : ValuationSubring B) (y : A) : (V.comap f).valuation y < 1 ↔ V.valuation (f y) < 1 := by simp [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂]
theorem exists_prime_pow_root_fixed_of_inertia (ti : KummerCharactersInertiaOnLine) {p : ℕ} [Fact p.Prime] {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {M : IntermediateField k Ω} [Algebra.IsAlgebraic M Ω] {z : M} {ζ : ℕ → Ω}
    (e : k⟮z.1⟯ = M) (n : Transcendental k z) (ep : IsCompatiblePrimitiveRootSystem₄ p ζ) {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants k V) {f : M} (u : V.valuation f = 1) {s : Ge M} (i : FinitelyGeneratedFields.In V s.1) (m : ℕ) : ∃ r ≠ (0 : Ω), r ^ p ^ m = f ∧ s.1 r = r := by
  have f0 : f.1 ≠ 0 := fun o => by simp [o] at u
  obtain ⟨l, -, a, b⟩ := (ti p k Ω M z ζ e n ep).1 f f0 fun s => s.1.commutes f
  obtain ⟨r, o⟩ := IsAlgClosed.exists_pow_nat_eq f.1 (pow_pos (Fact.out : p.Prime).pos m)
  exact ⟨r, fun w => f0 (by rw [← o, w, zero_pow (pow_pos (Fact.out : p.Prime).pos m).ne']), o, by simpa using (a s 0).2 (by rw [b V v u s i]; rfl) m r o⟩
set_option maxHeartbeats 800000 in
theorem exists_marked_line_moebius (ti : KummerCharactersInertiaOnLine) {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} {x : Fin n → Q} {k κ : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] {ζ : ℕ → κ} {a : Fin n → k}
    (T : MarkedPuncturedLine p x ζ a) {α β γ δ : k} (d : β * γ - α * δ ≠ 0) (o : ∀ i, γ * a i - δ ≠ 0) : ∃ S : MarkedPuncturedLine p x ζ fun i => (α * a i - β) / (γ * a i - δ), S.IsGaloisActionOnMarkedLine = T.IsGaloisActionOnMarkedLine := by
  have d' := (map_ne_zero (algebraMap k T.Ω)).2 d
  have o' := fun i => (map_ne_zero (algebraMap k T.Ω)).2 (o i)
  simp only [map_sub, map_mul] at d' o'
  have n0 : Transcendental k T.z.1 := fun h => T.tr (isAlgebraic_iff.2 h)
  have z0 : algebraMap k T.Ω γ * T.z - algebraMap k T.Ω δ ≠ 0 := fun e => (eq_or_ne γ 0).elim (fun g => d (by simp_all)) fun g => n0 (by
    rw [eq_div_of_mul_eq ((map_ne_zero _).2 g) ((mul_comm ..).trans (sub_eq_zero.1 e)), ← map_div₀]; exact isAlgebraic_algebraMap _)
  obtain ⟨w, e⟩ : ∃ w : T.M, w.1 = (algebraMap k T.Ω α * T.z - algebraMap k T.Ω β) / (algebraMap k T.Ω γ * T.z - algebraMap k T.Ω δ) :=
    ⟨(algebraMap k _ α * T.z - algebraMap k _ β) / (algebraMap k _ γ * T.z - algebraMap k _ δ), rfl⟩
  have iv : ∀ {R : Type} [Field R] {α β γ δ z : R}, β * γ - α * δ ≠ 0 → γ * z - δ ≠ 0 → γ * ((α * z - β) / (γ * z - δ)) - α ≠ 0 ∧
      (δ * ((α * z - β) / (γ * z - δ)) - β) / (γ * ((α * z - β) / (γ * z - δ)) - α) = z := fun {R _ α β γ δ z} d o => by
    have : γ * ((α * z - β) / (γ * z - δ)) - α ≠ 0 := ne_of_eq_of_ne (b := -(β * γ - α * δ) / (γ * z - δ)) (by field_simp; ring) (div_ne_zero (neg_ne_zero.2 d) o)
    exact ⟨this, by rw [div_eq_iff this]; linear_combination -(mul_div_cancel₀ (α * z - β) o)⟩
  have ez := (iv d' z0).2
  rw [← e] at ez
  have m : ∀ F : IntermediateField k T.Ω, w.1 ∈ F → T.z.1 ∈ F := fun F h => by
    rw [← ez]; exact div_mem (sub_mem (mul_mem (F.algebraMap_mem _) h) (F.algebraMap_mem _)) (sub_mem (mul_mem (F.algebraMap_mem _) h) (F.algebraMap_mem _))
  have q : ∀ V, IsPlaceTrivialOnConstants k V → ∀ i, HasValueAtPlace₄ V T.z.1 (a i) ↔ HasValueAtPlace₄ V w.1 ((α * a i - β) / (γ * a i - δ)) := fun V v i => ⟨fun h => by rw [e]; exact vl_moebius v h α β (o i), fun h => by
    have := vl_moebius v h δ β (iv d (o i)).1
    rwa [ez, (iv d (o i)).2] at this⟩
  refine ⟨⟨T.Ω, T.M, w, T.θ, T.h, T.ep, fun i j h => T.inj ((iv d (o i)).2.symm.trans (by rw [show (α * a i - β) / (γ * a i - δ) = _ from h, (iv d (o j)).2])), le_antisymm (adjoin_simple_le_iff.2 w.2)
    (T.gen.ge.trans (adjoin_simple_le_iff.2 (m _ (mem_adjoin_simple_self k _)))), fun h => n0 (mem_algebraicClosure_iff.1 (m _ (mem_algebraicClosure_iff.2 (isAlgebraic_iff.1 h)))), T.hc, T.hs,
    T.hk.trans (congrArg sInf (Set.ext fun U => and_congr_right' (and_congr_right' (and_congr_right' (forall₂_congr fun V v => imp_congr_left (not_congr (exists_congr fun i =>
      (cm_lt ..).trans ((q V v i).trans (cm_lt (algebraMap T.M T.Ω) V (w - algebraMap k _ _)).symm)))))))), fun i => ?_⟩, rfl⟩
  obtain ⟨V, s, v, l, i1, i2, i3⟩ := T.can i
  refine ⟨V, s, v, (q V v i).1 l, i1, i2, fun m r h => ?_⟩
  obtain ⟨ρ, ρ0, ρ1, ρ2⟩ := exists_prime_pow_root_fixed_of_inertia ti T.gen T.tr (T.ep.map T.θ.toRingHom) v (f := (algebraMap k _ γ * T.z - algebraMap k _ δ) * algebraMap k _ ((γ * a i - δ) / (β * γ - α * δ)))
    ((((((hasValueAtPlace_algebraMap_const γ).mul v l).sub (hasValueAtPlace_algebraMap_const δ)).mul v (hasValueAtPlace_algebraMap_const _))).one v (mul_ne_zero (o i) (div_ne_zero (o i) d))) i1 m
  have := i3 m (r * ρ) (by
    rw [mul_pow, h, ρ1, e]
    have := o' i
    change _ * ((algebraMap k T.Ω γ * T.z - algebraMap k T.Ω δ) * algebraMap k T.Ω _) = _
    simp only [map_div₀, map_sub, map_mul]
    rw [div_sub_div _ _ z0 this, ← mul_div_assoc, div_mul_div_cancel₀ (mul_ne_zero z0 this), div_eq_iff d']; ring)
  rwa [map_mul, ρ2, ← mul_assoc, mul_left_inj' ρ0] at this
theorem genusZeroConverse_of_marked_line_results (ok : PowerDivisibleElementsFinite) (lo : MarkedLineActionCharacterization) (ac : MarkedLineOuterActionExists) (ti : KummerCharactersInertiaOnLine) (sz : MarkedLineSpecialization) : GenusZeroConverse := by
  classical
  rintro p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ n x j π V W cv mk hP j1 j2 - - - - - rt - - - ⟨a, h, un⟩ m
  have : T2Space Q := .of_injective_continuous j2 j1
  obtain ⟨_, -⟩ := charZero_and_subPadic_of_finiteDimensional p K
  obtain ⟨O, hO⟩ := (ok p K).2.1
  have := isAlgClosure_of_isAlgClosed_of_isAlgebraic cv.2.2.2.1
  obtain ⟨ξ, T, t⟩ := (lo p Q n x mk hP F Ω _ a).1 h
  obtain ⟨ξ, rfl⟩ : ∃ η : ℕ → algebraicClosure K Ω, ξ = fun m => (η m : Ω) := ⟨fun m => ⟨ξ m, mem_algebraicClosure_iff.2 (.of_pow (pow_pos (Fact.out : p.Prime).pos m)
    (by rw [(T.ep m).1.pow_eq_one]; exact isAlgebraic_one))⟩, rfl⟩
  obtain ⟨pl, nd, ra⟩ := rt m
  have h3 := mk.1
  obtain ⟨u, v, w, a1, a2, a3⟩ : ∃ u v w : Fin n, v ≠ u ∧ w ≠ u ∧ w ≠ v := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp, by simp⟩
  have z := fun {i j} (e : i ≠ j) => sub_ne_zero.2 (T.inj.ne e)
  have c1 : ∀ {i i' j k}, MarkIndicesDistinct i i' j k → (V m).valuation (cr a i i' j k : F) = 1 := fun {i i' j k} o => (map_div₀ ..).trans ((div_eq_one_iff_eq ((map_ne_zero _).2
    ((map_ne_zero (algebraMap F Ω)).2 (mul_ne_zero (z o.2.2.2) (z o.1))))).2 (un _ pl nd _ _ _ _ o.2.2.1 o.2.2.2 o.1 o.2.1))
  choose! ω o using fun i (e : i ≠ u) => show ∃ c : K, HasValueAtPlace₄ (V m) (cr a w i v u : F) c from (em (i = v)).elim (fun r => ⟨0, by simp [HasValueAtPlace₄, cr, r]⟩) fun r =>
    ra _ (cr a w i v u).2 (((V m).valuation_le_one_iff _).1 (c1 ⟨a3, a2, r, e⟩).le)
  have oi : ∀ i j, i ≠ u → j ≠ u → j ≠ v → ω i = ω j → i = j := fun i j e f g r => by_contra fun q => by
    have l := (o j f).sub (o i e)
    have := z e; have := z f; have := z g; have := z a3; have := z e.symm
    rw [r, sub_self, ← AddSubgroupClass.coe_sub, show cr a w j v u - cr a w i v u = cr a w j v u * cr a j u v i by simp only [cr]; field_simp; ring] at l
    simp [HasValueAtPlace₄, c1 ⟨a3, a2, g, f⟩, c1 ⟨g, Ne.symm q, a1.symm, e.symm⟩] at l
  obtain ⟨c, nc⟩ := (Set.finite_range ω).exists_notMem
  have oc := fun i => sub_ne_zero.2 (not_exists.1 nc i)
  have := z a1; have := z a2; have := z a3
  have N : ∀ i ≠ u, ((a w - a u) / (a w - a v) - algebraMap K F c) * a i - ((a w - a u) / (a w - a v) * a v - algebraMap K F c * a u) = (a i - a u) * (cr a w i v u - algebraMap K F c) := fun i e => by
    have := z e; simp only [cr]; field_simp; ring
  have L := fun i e => (o i e).sub (hasValueAtPlace_algebraMap_const c)
  obtain ⟨T', t'⟩ := exists_marked_line_moebius ti T (α := 1) (β := a u) (γ := (a w - a u) / (a w - a v) - algebraMap K F c) (δ := (a w - a u) / (a w - a v) * a v - algebraMap K F c * a u)
    (ne_of_eq_of_ne (b := -((a w - a u) / (a w - a v) * (a v - a u))) (by ring) (by simp [*])) fun i => (em (i = u)).elim
      (fun e => ne_of_eq_of_ne (b := -((a w - a u) / (a w - a v) * (a v - a u))) (by rw [e]; ring) (by simp [*])) fun e => N i e ▸ mul_ne_zero (z e) fun r =>
        zero_ne_one ((map_zero _).symm.trans ((congrArg (fun y : F => (V m).valuation y) r).symm.trans ((L i e).one pl (oc i))))
  obtain ⟨S, s⟩ := sz p Q n x mk hP K Ω F D O cv hO _ ξ _ (fun i => if i = u then 0 else (ω i - c)⁻¹) T' (rt m) (fun i j r => by
    by_cases e : i = u <;> by_cases f : j = u <;> simp only [e, f, if_true, if_false, inv_inj, sub_left_inj] at r
    exacts [e.trans f.symm, (inv_ne_zero (oc j) r.symm).elim, (inv_ne_zero (oc i) r).elim, (em (j = v)).elim (fun g => by_contra fun q => q (oi j i f e (g ▸ q) r.symm).symm) (oi i j e f · r)]) fun i => by
      by_cases e : i = u
      · simp [e]
      rw [if_neg e, N i e, one_mul, div_mul_cancel_left₀ (z e), ← one_div]
      exact HasValueAtPlace₄.div pl (by simp [HasValueAtPlace₄, oc i]) (L i e) (oc i)
  obtain ⟨B, g⟩ := ac p Q n x mk hP K _ _ _ S
  refine ⟨_, (lo p Q n x mk hP K _ _ _).2 ⟨ξ, S, fun σ c d ⟨e, e1, e2, e3⟩ r => ?_⟩⟩
  obtain ⟨c', s1, s2⟩ := s _ σ ⟨e1, e2⟩
  obtain ⟨f, f1, rfl⟩ := (g _ _).1 r
  obtain ⟨f', f2, rfl⟩ := (g _ _).1 s2
  exact (t _ _ _ ⟨e, rfl, e3⟩ (t' ▸ s1)).trans (B.io (f2.trans f1.symm))
end ProPGrothendieck.MarkedLine
