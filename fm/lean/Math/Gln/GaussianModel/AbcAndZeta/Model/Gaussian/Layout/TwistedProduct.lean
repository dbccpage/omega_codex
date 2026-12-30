import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Layout.Size

open Finset Tensor Real MulAction Partitions TopologicalSpace
open Fintype (card)

namespace Gaussian.Layout

variable {K Ω M Γ : Type} [CommRing K] [ValuedDomainWithHeight K] [Fintype Ω] [Fintype M]
  (F : GeodesicFunctional K) {L : Layout Ω} {μ : Ω → K} {c : Ω → M} {o : Plane}
  {A B : NonemptyCompacts Plane}

theorem size_refineByFibres_le_mul_exp (knows : L.partitionAt o ≤ .ker c) (ho : o ∈ B) :
    (L.refineByFibres c B).size F μ ≤ L.size F μ * exp (F.ghzRateOn B * log (card M)) := by
  let X := constOn B (⊥ : Setoid M)
  have picked : IsSimulatedBy (L.refineByFibres c B).partitionAt μ
      (L.partitionAt.prod X.partitionAt) (μ ·.1) :=
    .graph c o knows (fun _ _ same => same ho) (fun _ => rfl) fun _ _ _ => And.intro
  calc _ ≤ (L.prod X).size F (μ ·.1) := size_le_of_isSimulatedBy F picked
    _ ≤ _ := size_prod_constOn_le ..

variable [F.IsHomogeneous]

variable (o) in
theorem size_constOn_singleton_le_one : (constOn {o} ⊥).size F μ ≤ 1 := by
  have square : (constOn {o} ⊥).size F μ ^ (2 : ℝ) ≤ (constOn {o} ⊥).size F μ :=
    rpow_le_size_of_smul_add F two_pos (-o) fun p _ _ known (hp : p = o) =>
      known (show _ = o by rw [hp]; module)
  rw [rpow_two] at square
  nlinarith

theorem size_mul_size_le_twisted (knows : L.partitionAt o ≤ .ker c) {Θ : Type} [Fintype Θ]
    {X : Layout Θ} {Y : Layout (M × Θ)}
    (slice : ∀ p a x y, Y.partitionAt p (a, x) (a, y) → X.partitionAt p x y)
    (μ : Ω → K) (ν : Θ → K) :
    L.size F μ * X.size F ν ≤ ((L.comap Prod.fst).commonRefinement (Y.comap (.map c id))).size F
      fun z => μ z.1 * ν z.2 := by
  let B := insert o X.support
  set Y' := Y.comap (Prod.map c id)
  set T := (L.comap Prod.fst).commonRefinement Y'
  set ξ := fun z : Ω × Θ => μ z.1 * ν z.2
  suffices ∀ θ ∈ Set.Ioc 0 1, L.size F μ * X.size F ν ≤
      T.size F ξ * exp (θ * F.ghzRateOn B * log (card M)) by
    simpa using ContinuousWithinAt.closure_le (x := 0) (by simp) (by fun_prop) (by fun_prop) this
  intro θ ⟨pos, le_one⟩
  let shrink (q : Plane) := θ • q + (1 - θ) • o
  let small := θ • B + {(1 - θ) • o}
  have shrunk {q} (hq : q ∈ B) : shrink q ∈ small := Set.add_mem_add (Set.smul_mem_smul_set hq) rfl
  let X' := on small (X.partitionAt.push shrink)
  have kroneckerWithIdentity : X.size F ν ^ θ ≤ X'.size F ν :=
    rpow_le_size_of_smul_add F pos _ fun q x y known => by
    by_cases hq : q ∈ X.support
    · exact push_apply.1 (known (shrunk (.inr hq))) q rfl
    · exact X.partitionAt_of_notMem hq ..
  let N := L.refineByFibres c small
  let T' := T.refineByFibres (c ·.1) small
  have finer : L.size F μ ≤ N.size F μ := size_le_of_partitionAt F fun _ _ _ => And.left
  obtain zero | N_pos := (size_nonneg F N μ).eq_or_lt'
  · grw [finer, zero, zero_mul] <;> bound
  let vector := constOn {o} (⊥ : Setoid Θ)
  have at_centre (q) : (N.prod vector).partitionAt o ≤ Y'.partitionAt q :=
    fun _ _ ⟨⟨old, _⟩, same⟩ => bot_le (a := Y.partitionAt q) (Prod.ext (knows old) (same rfl))
  have mean : MeanRefines (N.prod vector) T' (N.prod X') (1 - θ) θ := by
    intro p (s, x) (t, y) known
    have first : N.partitionAt p s t := known ((N.partitionAt p).comap Prod.fst) p p (by module)
      inf_le_left fun _ _ ⟨⟨old, _⟩, told⟩ => ⟨old, told⟩
    have second (q) (eq : shrink q = p) : Y.partitionAt q (c s, x) (c t, y) :=
      known _ o q ((add_comm ..).trans eq) (at_centre q) (inf_le_left.trans inf_le_right)
    exact ⟨first, fun hp => push_apply.2 fun q eq => slice q _ x y (first.2 hp ▸ second q eq)⟩
  have convex := calc N.size F μ ^ (1 - θ) * (N.size F μ * X.size F ν) ^ θ
    _ = N.size F μ * X.size F ν ^ θ := by
        simp [mul_rpow, size_nonneg, ← mul_assoc, ← rpow_add N_pos]
    _ ≤ (N.prod X').size F ξ := by grw [size_prod, kroneckerWithIdentity]
    _ ≤ (N.prod vector).size F ξ ^ (1 - θ) * T'.size F ξ ^ θ :=
        size_le_rpow_mul_rpow F (sub_nonneg.2 le_one) pos.le (sub_add_cancel ..) mean
    _ ≤ N.size F μ ^ (1 - θ) * T'.size F ξ ^ θ := by
        grw [size_prod, size_constOn_singleton_le_one, mul_one] <;> bound
  have cancelled : N.size F μ * X.size F ν ≤ T'.size F ξ := by
    rwa [mul_le_mul_iff_right₀ (by positivity), rpow_le_rpow_iff (by bound) (by bound) pos]
      at convex
  have told : T'.size F ξ ≤ T.size F ξ * exp (F.ghzRateOn small * log (card M)) :=
    size_refineByFibres_le_mul_exp F (fun _ _ known => knows known.1)
      (by simpa [shrink, ← add_smul] using shrunk (.inl rfl))
  grw [finer, cancelled, told, F.ghzRateOn_smul_add B pos.le]
  exact size_nonneg ..

theorem size_refineByFibres_le_mul_exp_sub [Nonempty M] (knows : ∀ p ∈ A, L.partitionAt p ≤ .ker c)
    (le : A ≤ B) : (L.refineByFibres c B).size F μ ≤
      L.size F μ * exp ((F.ghzRateOn B - F.ghzRateOn A) * log (card M)) := by
  let := (Fintype.equivFin M).addCommGroup
  let index (S) := constOn S (⊥ : Setoid M)
  let Y := (L.comap Prod.snd).refineByFibres (fun (a, s) => a + c s) B
  have slice (p a s t) : Y.partitionAt p (a, s) (a, t) → (L.refineByFibres c B).partitionAt p s t :=
    .imp_right fun sum hp => add_left_cancel (sum hp)
  let N := ((index A).comap Prod.fst).commonRefinement Y
  let add : M × Ω ≃ M × Ω := .prodCongrLeft (.addRight <| c ·)
  have finer (p) : ∀ z z', ((index B).prod L).partitionAt p (add z) (add z') →
      N.partitionAt p z z' := by
    rintro ⟨a, s⟩ ⟨b, t⟩ ⟨sum : p ∈ B → a + c s = b + c t, old⟩
    exact ⟨fun hp => by simpa [show c s = c t from knows p hp old] using sum (le hp), old, sum⟩
  have sizes := calc (index A).size F 1 * (L.refineByFibres c B).size F μ
    _ ≤ N.size F (1 ⊠ μ) := size_mul_size_le_twisted F (L := index A) (c := id)
        (fun _ _ known => known A.nonempty.some_mem) slice ..
    _ ≤ ((index B).prod L).size F (1 ⊠ μ) :=
        size_le_of_isSimulatedBy F (.of_equiv add (fun _ => rfl) finer)
    _ = (index B).size F 1 * L.size F μ := size_prod ..
  rwa [size_constOn, size_constOn, ← le_div_iff₀' (exp_pos _), mul_div_right_comm, ← exp_sub,
    ← sub_mul, mul_comm] at sizes

variable [Group Γ] [MulAction Γ M] [IsPretransitive Γ M]

omit [Fintype M] in
variable (Γ) in
theorem exists_equiv_smul_eq (a₀ a : M) :
    ∃ e : M × stabilizer Γ a₀ ≃ Γ, ∀ z, e z • a = z.1 := by
  obtain ⟨g, rfl⟩ := exists_smul_eq Γ a a₀
  let all := Equiv.subtypeUnivEquiv (p := (· ∈ orbit Γ (g • a))) (by simp [orbit_eq_univ])
  let e := (orbitProdStabilizerEquivGroup Γ (g • a)).symm.trans (all.prodCongr (.refl _))
  have first (u) : (e u).1 = u • g • a := rfl
  exact ⟨e.symm.trans (.mulRight g), fun z => by simp [mul_smul, ← first]⟩

theorem size_mul_exp_le_size_refineByFibres_of_smul [Nonempty M] [Finite Γ] [MulAction Γ Ω]
    {c : Ω →[Γ] M} (_ho : o ∈ B) (knows : L.partitionAt o ≤ .ker c) (places : L.support ≤ B)
    (knownAt_smul : ∀ (g : Γ) p s t, L.partitionAt p s t ↔ L.partitionAt p (g • s) (g • t))
    (coeff_smul : ∀ (g : Γ) s, μ (g • s) = μ s) :
    L.size F μ * exp ((F.ghzRateOn (B ⊔ A) - F.ghzRateOn B) * log (card M)) ≤
      (L.refineByFibres c A).size F μ := by
  classical
  have := Fintype.ofFinite Γ
  inhabit M
  let H := stabilizer Γ (default : M)
  choose e first using exists_equiv_smul_eq Γ (default : M)
  let key (z : Ω × M × H) := e (c z.1) z.2
  let X := (constOn (B ⊔ A) (⊥ : Setoid M)).prod (constOn B (⊥ : Setoid H))
  let Y := (constOn A (.ker fun (_, b, _) => b)).refineByFibres (fun (a, x) => e a x) B
  have slice (p a x y) : Y.partitionAt p (a, x) (a, y) → X.partitionAt p x y := by
    simp +contextual [X, Y, or_imp, Setoid.ker_def]
  let move : Ω × M × H ≃ Ω × Γ :=
    ((Equiv.refl Ω).prodShear (e <| c ·)).trans (.prodCongrLeft toPerm)
  let N := (L.comap Prod.fst).commonRefinement (Y.comap (.map c id))
  let P := (L.refineByFibres c A).prod (constOn B (⊥ : Setoid Γ))
  have finer (p z z') : P.partitionAt p (move z) (move z') → N.partitionAt p z z' := by
    rintro ⟨⟨moved : L.partitionAt p (key z • z.1) (key z' • z'.1),
      label : p ∈ A → c (key z • z.1) = c (key z' • z'.1)⟩, same : p ∈ B → key z = key z'⟩
    simp only [key, map_smul, first] at label
    refine ⟨?_, label, same⟩
    by_cases place : p ∈ L.support
    · rwa [same (places place), ← knownAt_smul] at moved
    · exact L.partitionAt_of_notMem place ..
  have sizes := calc L.size F μ * (exp (F.ghzRateOn (B ⊔ A) * log (card M)) *
        exp (F.ghzRateOn B * log (card H)))
    _ = L.size F μ * X.size F (1 ⊠ 1) := by
        rw [← size_constOn, ← size_constOn, ← size_prod]
        rfl
    _ ≤ N.size F (μ ⊠ (1 ⊠ 1)) := size_mul_size_le_twisted F knows slice ..
    _ ≤ P.size F (μ ·.1) := size_le_of_isSimulatedBy F <|
        .of_equiv move (fun z => by simpa using! (coeff_smul (key z) z.1).symm) finer
    _ ≤ (L.refineByFibres c A).size F μ * exp (F.ghzRateOn B * log (card (M × H))) :=
        Fintype.card_congr (e default) ▸ size_prod_constOn_le ..
  rw [sub_mul, exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
  simpa [log_mul, mul_add, exp_add, ← mul_assoc, exp_pos] using sizes

end Gaussian.Layout
