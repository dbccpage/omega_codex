import Gln.AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.Words

namespace PadicSections.G.LocalCurveModels

namespace AnticommutingRationalUnits

open Module Polynomial AnticommutingRightComposition AnticommutingRationalToPadic AnticommutingWordEvaluation

theorem rat_units (l : ℕ) [Fact l.Prime] (E V : Type) [AddCommGroup E] [AddCommGroup V]
    [Module ℚ_[l] E] [Module ℚ_[l] V]
    (p : Polynomial ℤ) (a : Module.End ℚ_[l] V) (g : Fin 4 → (Module.End ℚ_[l] E)ˣ)
    (s : Fin 4 → (Module.End ℚ_[l] V)ˣ)
    (L : AddSubgroup (V →ₗ[ℚ_[l]] E)) (T : Fin 4 → (Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E))ˣ) (m n : ℤ)
    (hirr : Irreducible (p.map (Int.castRingHom ℚ_[l]))) (hpa : Polynomial.aeval a p = 0)
    (hT : ∀ i j, (T i).1 j = (g i).1 ∘ₗ j ∘ₗ (s i).1 ∧ Commute (s i).1 a ∧
      (j ∈ L → IsInSaturation L ((T i).1 j) ∧ IsInSaturation L (j ∘ₗ a)))
    (hId : PreservesLinearIndependence l L)
    (hrk : Module.rank ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] E))) ≤ 4 * p.natDegree)
    (h01 : T 0 * T 1 = -(T 1 * T 0)) (h00 : (T 0 ^ 2).1 = m) (h11 : (T 1 ^ 2).1 = n)
    (hc : ∀ i < 2, ∀ j ≥ 2, Commute (T i) (T j))
    (hC : ∃ j ∈ L, (((T 2 * T 3 * (T 2)⁻¹ * (T 3)⁻¹).1 - 1) ^ 2 :
      Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E)) j ≠ 0) :
    ∃ (e : Fin 4 → V →ₗ[ℚ_[l]] E) (P : Fin 4 → Fin 4 → FreeAlgebra ℤ (Fin 5)) (N : Fin 4 → Fin 4 → ℤ),
      (∀ k k', N k k' ≠ 0) ∧ (∀ k, IsInSaturation L (e k)) ∧ e 0 ≠ 0 ∧
      (∀ x, IsInSaturation L x → ∀ k k' k'' k''', WordOperator T a P N k k' (WordOperator T a P N k'' k''' x) =
        if k' = k'' then WordOperator T a P N k k''' x else 0) ∧
      (∀ x, IsInSaturation L x → ∑ k, WordOperator T a P N k k x = x) ∧
      (∀ x, IsInSaturation L x → ∃ f, WordOperator T a P N 0 0 x = κ (E := E) (K0 := ℚ) p a hpa f (e 0)) ∧
      (∀ k f, WordOperator T a P N k 0 (κ (E := E) (K0 := ℚ) p a hpa f (e 0)) =
        κ (E := E) (K0 := ℚ) p a hpa f (e k)) := by
  have h123 := AnticommutingRankBound.anticommuting_operators_rank_bound l E V p a g s L T m n hirr hpa hT hrk h01 h00 h11 hc hC
  have hsa : ∀ i, (s i).1 * a = a * (s i).1 := fun i => (hT i 0).2.1.eq
  have hTi : ∀ i j, (T i).1 j = (g i).1 ∘ₗ j ∘ₗ (s i).1 := fun i j => (hT i j).1
  have hirrQ := irr_rat p hirr
  have _ : Fact (Irreducible (p.map (Int.castRingHom ℚ))) := ⟨hirrQ⟩
  let κr := κ (E := E) (K0 := ℚ) p a hpa
  let _ : Module (AdjoinRoot (p.map (Int.castRingHom ℚ))) (V →ₗ[ℚ_[l]] E) := Module.compHom _ κr
  have hs : ∀ (c : AdjoinRoot (p.map (Int.castRingHom ℚ))) (x : V →ₗ[ℚ_[l]] E), c • x = κr c x :=
    fun _ _ => rfl
  let LQ0 : AddSubgroup (V →ₗ[ℚ_[l]] E) :=
    { carrier := {x | IsInSaturation L x}
      add_mem' := fun hx hy => sa_add hx hy
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      neg_mem' := fun {x} hx => by
        obtain ⟨N, hN, h⟩ := hx
        exact ⟨N, hN, by rw [smul_neg]; exact L.neg_mem h⟩ }
  have hLQa : ∀ x ∈ LQ0, x ∘ₗ a ∈ LQ0 := fun x hx => sa_comp (fun j hj => ((hT 0 j).2.2 hj).2) hx
  let LQ : Submodule (AdjoinRoot (p.map (Int.castRingHom ℚ))) (V →ₗ[ℚ_[l]] E) :=
    { carrier := {x | IsInSaturation L x}
      add_mem' := fun hx hy => sa_add hx hy
      zero_mem' := LQ0.zero_mem
      smul_mem' := fun c x hx => by
        rw [hs]
        obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective c
        exact comp_aeval_mem (K0 := ℚ) a LQ0 hLQa
          (fun c x hx => by rw [eq_ratCast (algebraMap ℚ ℚ_[l]) c]; exact sa_rat c hx) r x hx }
  have hd : (p.map (Int.castRingHom ℚ)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) p
  have hdpos : 0 < p.natDegree := by
    have := hirr.natDegree_pos
    rwa [natDegree_map_eq_of_injective (RingHom.injective_int _)] at this
  let pb := AdjoinRoot.powerBasis hirrQ.ne_zero
  have hpb : ∀ r : Fin pb.dim, pb.basis r = AdjoinRoot.root (p.map (Int.castRingHom ℚ)) ^ (r : ℕ) :=
    fun r => by rw [pb.basis_eq_pow]; rfl
  have hdim : pb.dim = p.natDegree := by rw [AdjoinRoot.powerBasis_dim, hd]
  have key : ∀ (ι : Type) [Fintype ι] (f : ι → LQ),
      LinearIndependent (AdjoinRoot (p.map (Int.castRingHom ℚ))) f →
      LinearIndependent ℚ_[l] (fun ir : ι × Fin pb.dim =>
        κr (AdjoinRoot.root _ ^ (ir.2 : ℕ)) (f ir.1).1) := by
    intro ι _ f hf
    apply id_sa L hId
    · intro ir
      exact LQ.smul_mem (AdjoinRoot.root _ ^ (ir.2 : ℕ)) (f ir.1).2
    · intro z hz
      rw [Fintype.sum_prod_type] at hz
      have h1 : ∑ i, (∑ r : Fin pb.dim, ((z (i, r) : ℤ) : AdjoinRoot (p.map (Int.castRingHom ℚ))) *
          AdjoinRoot.root _ ^ (r : ℕ)) • f i = 0 := by
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero, ← hz]
        simp only [Submodule.coe_sum, Submodule.coe_smul, hs, map_sum, map_mul, map_intCast,
          LinearMap.sum_apply, Module.End.mul_apply, Module.End.intCast_apply]
      have h2 := (Fintype.linearIndependent_iff.mp hf) _ h1
      intro ir
      obtain ⟨i, r⟩ := ir
      have h3 : ∑ r : Fin pb.dim, ((z (i, r) : ℚ)) • pb.basis r = 0 := by
        rw [← h2 i]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hpb, Algebra.smul_def]
        simp
      have h4 := (Fintype.linearIndependent_iff.mp pb.basis.linearIndependent) _ h3 r
      exact_mod_cast h4
  have hlt0 : Module.rank ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] E))) < Cardinal.aleph0 :=
    lt_of_le_of_lt hrk (by exact_mod_cast Cardinal.natCast_lt_aleph0)
  have _ : FiniteDimensional ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] E))) :=
    Module.rank_lt_aleph0_iff.mp hlt0
  have hrk4 : Module.rank (AdjoinRoot (p.map (Int.castRingHom ℚ))) LQ ≤ 4 := rank_le (fun s hs => by
    have hli := key (↥s) (fun i => i.1) hs
    have hli' : LinearIndependent ℚ_[l] (fun ir : ↥s × Fin pb.dim =>
        (⟨κr (AdjoinRoot.root _ ^ (ir.2 : ℕ)) ir.1.1.1, sa_span (LQ.smul_mem _ ir.1.1.2)⟩ :
          Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] E)))) :=
      LinearIndependent.of_comp (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] E))).subtype hli
    have hle := hli'.fintype_card_le_finrank
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, h123.1, hdim] at hle
    exact Nat.le_of_mul_le_mul_right (by linarith) hdpos)
  have _ : FiniteDimensional (AdjoinRoot (p.map (Int.castRingHom ℚ))) LQ :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrk4 (by exact_mod_cast Cardinal.natCast_lt_aleph0))
  have hL4 : finrank (AdjoinRoot (p.map (Int.castRingHom ℚ))) LQ ≤ 4 := Module.finrank_le_of_rank_le hrk4
  have _ : CharZero (AdjoinRoot (p.map (Int.castRingHom ℚ))) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  let t : Fin 4 → (V →ₗ[ℚ_[l]] E) →+ (V →ₗ[ℚ_[l]] E) := fun i => (T i).1.toAddMonoidHom
  let t' : Fin 4 → (V →ₗ[ℚ_[l]] E) →+ (V →ₗ[ℚ_[l]] E) := fun i => ((T i)⁻¹).1.toAddMonoidHom
  have hinv : ∀ i x, t' i (t i x) = x := fun i x => UnipotentCommutatorInverse.inv_left (T i) x
  have hKc : ∀ i (c : AdjoinRoot (p.map (Int.castRingHom ℚ))) x, t i (c • x) = c • t i x := by
    intro i c x
    show (T i).1 (c • x) = c • (T i).1 x
    rw [hs, hs, hTi, hTi, κ_comp p a hpa _ (hsa i), κ_left]
  have hM : ∀ i, ∀ x ∈ LQ, t i x ∈ LQ := by
    intro i x hx
    obtain ⟨N, hN, hNx⟩ := hx
    apply sa_zsmul hN
    show IsInSaturation L (N • (T i).1 x)
    rw [← map_zsmul]
    exact ((hT i _).2.2 hNx).1
  have h01' : ∀ x, t 0 (t 1 x) = -(t 1 (t 0 x)) := fun x => by
    have := congrArg (fun u : (Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E))ˣ => u.1 x) h01
    show (T 0).1 ((T 1).1 x) = -((T 1).1 ((T 0).1 x))
    simpa using this
  have h00' : ∀ x, t 0 (t 0 x) = ((m : ℤ) : AdjoinRoot (p.map (Int.castRingHom ℚ))) • x := fun x => by
    have := congrArg (fun φ : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E) => φ x) h00
    rw [Int.cast_smul_eq_zsmul]
    show (T 0).1 ((T 0).1 x) = m • x
    simpa [pow_two] using this
  have h11' : ∀ x, t 1 (t 1 x) = ((n : ℤ) : AdjoinRoot (p.map (Int.castRingHom ℚ))) • x := fun x => by
    have := congrArg (fun φ : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E) => φ x) h11
    rw [Int.cast_smul_eq_zsmul]
    show (T 1).1 ((T 1).1 x) = n • x
    simpa [pow_two] using this
  have hc' : ∀ i j : Fin 4, i < 2 → 2 ≤ j → ∀ x, t i (t j x) = t j (t i x) :=
    fun i j hi hj x => congrArg (fun φ : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] E) => φ x)
      (Commute.units_val (hc i hi j hj)).eq
  have hC' : ∃ x ∈ LQ, AnticommutingCommutatorSquare.cm2 t t' x ≠ 0 := by
    obtain ⟨j, hj, hne⟩ := hC
    refine ⟨j, ⟨1, one_ne_zero, by simpa using hj⟩, ?_⟩
    intro h; apply hne
    rw [← h]
    simp only [pow_two, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, Units.val_mul]
    rfl
  obtain ⟨w, hw, h4, -, -, hadj⟩ := AnticommutingCommutatorSquare.pkg LQ t t' hinv hKc hM _ _ h01' h00' h11' hc' hL4 hC'
  let e := Module.finBasisOfFinrankEq _ LQ h4
  let ψ : Fin 4 → Fin 4 → Module.End (AdjoinRoot (p.map (Int.castRingHom ℚ))) LQ :=
    fun k k' => (e.coord k').smulRight (e k)
  have rep : ∀ φ ∈ Algebra.adjoin (AdjoinRoot (p.map (Int.castRingHom ℚ))) (Set.range fun i => (w i).1),
      ∃ P : FreeAlgebra ℤ (Fin 5), ∃ N : ℤ, N ≠ 0 ∧ ∀ x : LQ, evV T a P x.1 = N • (φ x).1 := by
    intro φ hφ
    induction hφ using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨FreeAlgebra.ι ℤ (Fin.castSucc i), 1, one_ne_zero, fun x => by
        rw [word_eval_generator_castSucc, one_smul, hw]; rfl⟩
    | algebraMap c =>
      obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective c
      obtain ⟨b, hb, hbr⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) r
      refine ⟨aeval (FreeAlgebra.ι ℤ (Fin.last 4))
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) r), b, nonZeroDivisors.ne_zero hb,
        fun x => ?_⟩
      rw [← Polynomial.aeval_algHom_apply, word_eval_generator_last, Rc_aeval_int, Module.algebraMap_end_apply,
        Submodule.coe_smul, hs, κ_mk, Rc_apply]
      have e1 : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) r).map (algebraMap ℤ ℚ_[l]) =
          b • r.map (algebraMap ℚ ℚ_[l]) := by
        rw [show algebraMap ℤ ℚ_[l] = (algebraMap ℚ ℚ_[l]).comp (algebraMap ℤ ℚ) from
          RingHom.ext_int _ _, ← Polynomial.map_map, hbr]
        exact map_zsmul (mapRingHom (algebraMap ℚ ℚ_[l])) b r
      rw [e1, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ_[l], LinearMap.comp_smul,
        Int.cast_smul_eq_zsmul]
    | add x y _ _ ihx ihy =>
      obtain ⟨P1, N1, h1, hP1⟩ := ihx
      obtain ⟨P2, N2, h2, hP2⟩ := ihy
      refine ⟨N2 • P1 + N1 • P2, N1 * N2, mul_ne_zero h1 h2, fun z => ?_⟩
      rw [map_add, map_zsmul, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, hP1, hP2, LinearMap.add_apply, Submodule.coe_add, smul_add,
        smul_smul, smul_smul, mul_comm N2 N1]
    | mul x y _ _ ihx ihy =>
      obtain ⟨P1, N1, h1, hP1⟩ := ihx
      obtain ⟨P2, N2, h2, hP2⟩ := ihy
      refine ⟨P1 * P2, N1 * N2, mul_ne_zero h1 h2, fun z => ?_⟩
      rw [map_mul, Module.End.mul_apply, hP2, map_zsmul, hP1, Module.End.mul_apply, smul_smul,
        mul_comm N2 N1]
  choose P N hN hPN using fun k k' => rep (ψ k k') (by rw [hadj]; trivial)
  have hEE : ∀ k k' (x : LQ), WordOperator T a P N k k' x.1 = (ψ k k' x).1 := by
    intro k k' x
    have hN' : (N k k' : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.mpr (hN k k')
    simp only [WordOperator, LinearMap.smul_apply]
    rw [hPN, ← Int.cast_smul_eq_zsmul ℚ_[l], smul_smul, inv_mul_cancel₀ hN', one_smul]
  refine ⟨fun k => (e k).1, P, N, hN, fun k => (e k).2, fun h => e.ne_zero 0 (Subtype.ext h), ?_, ?_, ?_, ?_⟩
  · intro x hx k k' k'' k'''
    rw [hEE k'' k''' ⟨x, hx⟩, hEE k k' (ψ k'' k''' ⟨x, hx⟩)]
    split_ifs with h
    · rw [hEE k k''' ⟨x, hx⟩, h]
      simp [ψ, Finsupp.single_apply, smul_smul]
    · simp [ψ, Finsupp.single_apply, h]
  · intro x hx
    have h1 : ∀ k, WordOperator T a P N k k x = (ψ k k ⟨x, hx⟩).1 := fun k => hEE k k ⟨x, hx⟩
    simp only [h1]
    rw [← Submodule.coe_sum]
    have h2 : ∑ k, ψ k k ⟨x, hx⟩ = ⟨x, hx⟩ := by simpa [ψ] using e.sum_repr ⟨x, hx⟩
    rw [h2]
  · intro x hx
    refine ⟨e.coord 0 ⟨x, hx⟩, ?_⟩
    rw [hEE 0 0 ⟨x, hx⟩]
    simp [ψ, hs]
    rfl
  · intro k f
    show WordOperator T a P N k 0 (κ (E := E) (K0 := ℚ) p a hpa f (e 0).1) = κ (E := E) (K0 := ℚ) p a hpa f (e k).1
    rw [show κ (E := E) (K0 := ℚ) p a hpa f (e 0).1 = (f • e 0).1 from rfl, hEE k 0 (f • e 0)]
    simp [ψ]
    rfl

end AnticommutingRationalUnits
end PadicSections.G.LocalCurveModels
