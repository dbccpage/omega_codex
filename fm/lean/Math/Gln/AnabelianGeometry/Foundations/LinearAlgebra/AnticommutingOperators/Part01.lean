import Gln.AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.RightComposition

namespace PadicSections.G.LocalCurveModels

namespace AnticommutingRankBound

open Module Polynomial AnticommutingRightComposition

theorem anticommuting_operators_rank_bound (l : ℕ) [Fact l.Prime] (E V : Type) [AddCommGroup E] [AddCommGroup V]
    [Module ℚ_[l] E] [Module ℚ_[l] V]
    (p : Polynomial ℤ) (a : Module.End ℚ_[l] V) (g : Fin 4 → (Module.End ℚ_[l] E)ˣ)
    (s : Fin 4 → (Module.End ℚ_[l] V)ˣ)
    (L : AddSubgroup (V →ₗ[ℚ_[l]] E)) (T : Fin 4 → (Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E))ˣ) (m n : ℤ)
    (hirr : Irreducible (p.map (Int.castRingHom ℚ_[l]))) (hpa : Polynomial.aeval a p = 0)
    (hT : ∀ i j, (T i).1 j = (g i).1 ∘ₗ j ∘ₗ (s i).1 ∧ Commute (s i).1 a ∧
      (j ∈ L → IsInSaturation L ((T i).1 j) ∧ IsInSaturation L (j ∘ₗ a)))
    (hrk : Module.rank ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] E))) ≤ 4 * p.natDegree)
    (h01 : T 0 * T 1 = -(T 1 * T 0)) (h00 : (T 0 ^ 2).1 = m) (h11 : (T 1 ^ 2).1 = n)
    (hc : ∀ i < 2, ∀ j ≥ 2, Commute (T i) (T j))
    (hC : ∃ j ∈ L, (((T 2 * T 3 * (T 2)⁻¹ * (T 3)⁻¹).1 - 1) ^ 2 :
      Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E)) j ≠ 0) :
    Module.finrank ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] E))) = 4 * p.natDegree ∧
    (∀ N ≤ Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] E)), (∀ j ∈ N, j ∘ₗ a ∈ N ∧ ∀ i, (T i).1 j ∈ N) →
      N = ⊥ ∨ N = Submodule.span ℚ_[l] (L : Set _)) ∧
    (∀ η : Module.End ℚ_[l] V, Commute η a → (∀ i, Commute η (s i).1) →
      (∀ j ∈ L, j ∘ₗ η ∈ Submodule.span ℚ_[l] (L : Set _)) →
      ∃ c : Polynomial ℚ_[l], ∀ j ∈ L, j ∘ₗ η = j ∘ₗ Polynomial.aeval a c) := by
  have hsa : ∀ i, (s i).1 * a = a * (s i).1 := fun i => (hT i 0).2.1.eq
  have hTi : ∀ i j, (T i).1 j = (g i).1 ∘ₗ j ∘ₗ (s i).1 := fun i j => (hT i j).1
  have _ : Fact (Irreducible (p.map (Int.castRingHom ℚ_[l]))) := ⟨hirr⟩
  let κl := κ (E := E) (K0 := ℚ_[l]) p a hpa
  let _ : Module (AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) (V →ₗ[ℚ_[l]] E) :=
    Module.compHom _ κl
  have hs : ∀ (c : AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) (x : V →ₗ[ℚ_[l]] E),
      c • x = κl c x := fun _ _ => rfl
  have _ : IsScalarTower ℚ_[l] (AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) (V →ₗ[ℚ_[l]] E) :=
    ⟨fun c f x => by
      rw [hs, hs, Algebra.smul_def, map_mul, Module.End.mul_apply, κ_alg]
      simp⟩
  set S0 := Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] E)) with hS0
  have hS0a : ∀ x ∈ S0, x ∘ₗ a ∈ S0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem j hj => exact sa_span ((hT 0 j).2.2 hj).2
    | zero => simp
    | add x y _ _ hx hy => rw [LinearMap.add_comp]; exact S0.add_mem hx hy
    | smul c x _ hx => rw [LinearMap.smul_comp]; exact S0.smul_mem c hx
  have hS0T : ∀ i, ∀ x ∈ S0, (T i).1 x ∈ S0 := by
    intro i x hx
    induction hx using Submodule.span_induction with
    | mem j hj => exact sa_span ((hT i j).2.2 hj).1
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact S0.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact S0.smul_mem c hx
  let SL : Submodule (AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) (V →ₗ[ℚ_[l]] E) :=
    { carrier := S0
      add_mem' := S0.add_mem
      zero_mem' := S0.zero_mem
      smul_mem' := fun c x hx => by
        rw [hs]
        obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective c
        exact comp_aeval_mem (K0 := ℚ_[l]) a S0.toAddSubgroup hS0a
          (fun c x hx => S0.smul_mem _ hx) r x hx }
  have hlt : Module.rank ℚ_[l] S0 < Cardinal.aleph0 :=
    lt_of_le_of_lt hrk (by exact_mod_cast Cardinal.nat_lt_aleph0 (4 * p.natDegree))
  have _ : FiniteDimensional ℚ_[l] S0 := Module.rank_lt_aleph0_iff.mp hlt
  have hfin0 : finrank ℚ_[l] S0 ≤ 4 * p.natDegree :=
    Module.finrank_le_of_rank_le (by exact_mod_cast hrk)
  let eQ : S0 ≃ₗ[ℚ_[l]] SL :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have _ : FiniteDimensional ℚ_[l] SL := LinearEquiv.finiteDimensional eQ
  have _ : FiniteDimensional ℚ_[l] (AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) :=
    (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have _ : FiniteDimensional (AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) SL :=
    Module.Finite.of_restrictScalars_finite ℚ_[l] _ SL
  have hK : finrank ℚ_[l] (AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) = p.natDegree := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_map_eq_of_injective (RingHom.injective_int _)]
  have htow := Module.finrank_mul_finrank ℚ_[l] (AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) SL
  rw [hK, ← eQ.finrank_eq] at htow
  have hdpos : 0 < p.natDegree := by
    have := hirr.natDegree_pos
    rwa [natDegree_map_eq_of_injective (RingHom.injective_int _)] at this
  have hL4 : finrank (AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) SL ≤ 4 := by
    by_contra h
    push Not at h
    nlinarith
  let t : Fin 4 → (V →ₗ[ℚ_[l]] E) →+ (V →ₗ[ℚ_[l]] E) := fun i => (T i).1.toAddMonoidHom
  let t' : Fin 4 → (V →ₗ[ℚ_[l]] E) →+ (V →ₗ[ℚ_[l]] E) := fun i => ((T i)⁻¹).1.toAddMonoidHom
  have hinv : ∀ i x, t' i (t i x) = x := fun i x => UnipotentCommutatorInverse.inv_left (T i) x
  have hKc : ∀ i (c : AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) x, t i (c • x) = c • t i x := by
    intro i c x
    show (T i).1 (c • x) = c • (T i).1 x
    rw [hs, hs, hTi, hTi, κ_comp p a hpa _ (hsa i), κ_left]
  have h01' : ∀ x, t 0 (t 1 x) = -(t 1 (t 0 x)) := fun x => by
    have := congrArg (fun u : (Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E))ˣ => u.1 x) h01
    show (T 0).1 ((T 1).1 x) = -((T 1).1 ((T 0).1 x))
    simpa using this
  have h00' : ∀ x, t 0 (t 0 x) = ((m : ℤ) : AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) • x := fun x => by
    have := congrArg (fun φ : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E) => φ x) h00
    rw [Int.cast_smul_eq_zsmul]
    show (T 0).1 ((T 0).1 x) = m • x
    simpa [pow_two] using this
  have h11' : ∀ x, t 1 (t 1 x) = ((n : ℤ) : AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) • x := fun x => by
    have := congrArg (fun φ : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E) => φ x) h11
    rw [Int.cast_smul_eq_zsmul]
    show (T 1).1 ((T 1).1 x) = n • x
    simpa [pow_two] using this
  have hc' : ∀ i j : Fin 4, i < 2 → 2 ≤ j → ∀ x, t i (t j x) = t j (t i x) :=
    fun i j hi hj x => congrArg (fun φ : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E) => φ x)
      (Commute.units_val (hc i hi j hj)).eq
  have hC' : ∃ x ∈ SL, AnticommutingCommutatorSquare.cm2 t t' x ≠ 0 := by
    obtain ⟨j, hj, hne⟩ := hC
    refine ⟨j, Submodule.subset_span hj, ?_⟩
    intro h; apply hne
    rw [← h]
    simp only [pow_two, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, Units.val_mul]
    rfl
  have _ : CharZero (AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[l] _).injective
  obtain ⟨w, hw, h4, hsim, hcom, -⟩ := AnticommutingCommutatorSquare.pkg SL t t' hinv hKc hS0T _ _ h01' h00' h11' hc' hL4 hC'
  refine ⟨by rw [← htow, h4, mul_comm], ?_, ?_⟩
  · intro N hNle hN
    let N' : Submodule (AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) SL :=
      { carrier := {x | x.1 ∈ N}
        add_mem' := fun hx hy => N.add_mem hx hy
        zero_mem' := N.zero_mem
        smul_mem' := fun c x hx => by
          show c • x.1 ∈ N
          rw [hs]
          obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective c
          exact comp_aeval_mem (K0 := ℚ_[l]) a N.toAddSubgroup (fun x hx => (hN x hx).1)
            (fun c x hx => N.smul_mem _ hx) r x.1 hx }
    rcases hsim N' (fun i x hx => by
        show ((w i).1 x).1 ∈ N
        rw [hw]; exact (hN x.1 hx).2 i) with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      have h1 : (⟨x, hNle hx⟩ : SL) ∈ N' := hx
      rw [h] at h1
      have h2 := congrArg Subtype.val ((Submodule.mem_bot _).mp h1)
      simpa using h2
    · right
      apply le_antisymm hNle
      intro x hx
      have h1 : (⟨x, hx⟩ : SL) ∈ N' := by rw [h]; trivial
      exact h1
  · intro η hηa hηs hηL
    have hηS : ∀ x ∈ S0, x ∘ₗ η ∈ S0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem j hj => exact hηL j hj
      | zero => simp
      | add x y _ _ hx hy => rw [LinearMap.add_comp]; exact S0.add_mem hx hy
      | smul c x _ hx => rw [LinearMap.smul_comp]; exact S0.smul_mem c hx
    let Rη : Module.End (AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) SL :=
      { toFun := fun x => ⟨x.1 ∘ₗ η, hηS x.1 x.2⟩
        map_add' := fun x y => Subtype.ext (LinearMap.add_comp _ _ _)
        map_smul' := fun c x => Subtype.ext (by
          show (c • x.1) ∘ₗ η = c • (x.1 ∘ₗ η)
          rw [hs, hs]
          exact κ_comp p a hpa η hηa.eq c x.1) }
    obtain ⟨c, hc⟩ := hcom Rη (fun i => LinearMap.ext fun x => Subtype.ext (by
      show ((w i).1 (Rη x)).1 = (Rη ((w i).1 x)).1
      rw [hw]
      show (T i).1 (x.1 ∘ₗ η) = ((w i).1 x).1 ∘ₗ η
      rw [hw]
      show (T i).1 (x.1 ∘ₗ η) = (T i).1 x.1 ∘ₗ η
      rw [hTi, hTi]
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.comp_apply]
      rw [show η ((s i).1 v) = (s i).1 (η v) from
        congrArg (fun φ : Module.End ℚ_[l] V => φ v) (hηs i).eq]))
    obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective c
    refine ⟨h, fun j hj => ?_⟩
    have e := congrArg (fun φ : Module.End (AdjoinRoot (p.map (Int.castRingHom ℚ_[l]))) SL =>
      (φ ⟨j, Submodule.subset_span hj⟩).1) hc
    simp only [LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_smul] at e
    rw [hs, κ_mk] at e
    rw [show j ∘ₗ η = (Rη ⟨j, Submodule.subset_span hj⟩).1 from rfl]
    simpa [Algebra.algebraMap_self, Polynomial.map_id] using e

end AnticommutingRankBound
end PadicSections.G.LocalCurveModels
