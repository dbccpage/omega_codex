import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Invariants.ActionOnHomology
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Matrix MvPowerSeries ProPGrothendieck.IR MvPowerSeries.WithPiTopology
theorem tr_one {L N : Type} [Field L] [Group N] {s : ℕ} (η : N →* Matrix (Fin s) (Fin s) L) {D : Subgroup N} (sp : Submodule.span L (η '' D) = ⊤) (h : ∀ u ∈ D, IsNilpotent (η u - 1)) : commutator N ≤ η.ker := by
  have t : ∀ u ∈ D, (η u).trace = trace (1 : Matrix (Fin s) (Fin s) L) := fun u m => sub_eq_zero.1 ((trace_sub _ _).symm.trans (isNilpotent_trace_of_isNilpotent (h u m)).eq_zero)
  have o : ∀ u ∈ D, η u = 1 := fun u m => ext_iff_trace_mul_right.2 fun y => (Submodule.span_le (p := LinearMap.eqLocus (traceLinearMap _ L L ∘ₗ LinearMap.mulLeft L (η u)) (traceLinearMap _ L L ∘ₗ LinearMap.mulLeft L 1))).2 (by
    rintro _ ⟨v, k, rfl⟩
    show (η u * η v).trace = (1 * η v).trace
    rw [← map_mul, one_mul, t _ (mul_mem m k), t v k]) (sp.ge trivial)
  refine Subgroup.commutator_le.2 fun a _ b _ => ?_
  have : η a * η b = η b * η a := (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft L (η a)) (LinearMap.mulRight L (η a)))).2 (by
    rintro _ ⟨v, k, rfl⟩
    show η a * η v = η v * η a
    rw [o v k, one_mul, mul_one]) (sp.ge trivial)
  rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, this, ← map_mul, ← map_mul, ← map_mul]
  simp
variable {p : ℕ} [Fact p.Prime] {I : Type} [Finite I] (K : Type) [Field K] [Algebra (MvPowerSeries I ℚ_[p]) K] [IsFractionRing (MvPowerSeries I ℚ_[p]) K] {N : Type} [Group N] [TopologicalSpace N]
theorem tr_alg (rm : NormalSubgroupsSpanOnConstituents) (p2 : p ≠ 2) [IsTopologicalGroup N] [CompactSpace N] {r e : ℕ} {ρ : N →* Matrix (Fin r) (Fin r) K} {d : K} {a : N → ℕ → Matrix (Fin r) (Fin r) (MvPowerSeries I ℚ_[p])} (d0 : d ≠ 0)
    (ha : ∀ u k, d • (ρ u - 1) ^ k = (a u k).map (algebraMap _ K) ∧ ∀ i j, k ≤ (a u k i j).order) (ca : ∀ k, Continuous (a · k)) {τ : N →* Matrix (Fin e) (Fin e) ℤ_[p]} (cτ : Continuous τ) (j : ℕ)
    (h : ∀ u ∈ (derivedSeries τ.ker j).map τ.ker.subtype, IsNilpotent (ρ u - 1)) : ∀ u ∈ commutator N, IsNilpotent (ρ u - 1) := by
  let L := AlgebraicClosure K
  let μ : Matrix (Fin r) (Fin r) K →ₐ[K] Matrix (Fin r) (Fin r) L := (Algebra.ofId K L).mapMatrix
  let A := Algebra.adjoin L (Set.range (μ ∘ ρ))
  let ρ' : N →* A := ((μ : _ →* _).comp ρ).codRestrict A fun g => Algebra.subset_adjoin ⟨g, rfl⟩
  have := IsArtinianRing.of_finite L A
  have := IsSemiprimaryRing.isSemisimpleRing (R := A)
  obtain ⟨n, s, -, ⟨ε⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed L (A ⧸ Ring.jacobson A)
  have nl : ∀ u, IsNilpotent (ρ' u - 1) ↔ IsNilpotent (ρ u - 1) := fun u => by
    rw [← IsNilpotent.map_iff (f := A.val) Subtype.val_injective, ← IsNilpotent.map_iff (f := μ) (map_injective (algebraMap K L).injective), map_sub, map_sub, map_one, map_one]; rfl
  have key : ∀ {s} (Φ : A →ₐ[L] Matrix (Fin s) (Fin s) L), Function.Surjective Φ → commutator N ≤ ((Φ : A →* Matrix (Fin s) (Fin s) L).comp ρ').ker := fun {s} Φ su => by
    generalize hη : (Φ : A →* Matrix (Fin s) (Fin s) L).comp ρ' = η
    replace hη : ∀ g, η g = Φ (ρ' g) := fun g => hη ▸ rfl
    have sp : Submodule.span L (Set.range η) = ⊤ := by
      have e : Subalgebra.toSubmodule (Algebra.adjoin L (Set.range η)) = Submodule.span L (Set.range η) := by
        rw [Algebra.adjoin_eq_span]
        exact congrArg (fun T : Submonoid _ => Submodule.span L (T : Set (Matrix (Fin s) (Fin s) L))) (Submonoid.closure_eq (MonoidHom.mrange η))
      refine top_unique fun y _ => e.le ?_
      obtain ⟨y, rfl⟩ := su y
      exact Algebra.adjoin_le (S := (Algebra.adjoin L (Set.range η)).comap Φ) (s := Subtype.val ⁻¹' Set.range (μ ∘ ρ)) (fun z ⟨g, o⟩ => Algebra.subset_adjoin ⟨g, (hη g).trans (congrArg Φ (Subtype.ext o))⟩) (Algebra.adjoin_adjoin_coe_preimage.ge (Algebra.mem_top (x := y)))
    have st : ∀ {G : Type} [Group G] (ι : G →* N) (M : Subgroup G), Submodule.span L (Set.range (η ∘ ι)) = ⊤ → (M = commutator G ∨ ∃ (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (e : ℕ)
        (τ : G →* Matrix (Fin e) (Fin e) ℤ_[p]), Continuous τ ∧ M = τ.ker ∧ ∀ k, Continuous fun g => a (ι g) k) → Submodule.span L (η '' M.map ι) = ⊤ := fun {G} _ ι M s1 hM => by
      let φ : Algebra.adjoin K (Set.range (ρ.comp ι)) →ₐ[K] Matrix (Fin s) (Fin s) L :=
        { Φ.toRingHom.comp ((μ.comp (Subalgebra.val _)).toRingHom.codRestrict A fun x => Algebra.adjoin_le (S := (A.restrictScalars K).comap μ) (by rintro _ ⟨g, rfl⟩; exact (ρ' (ι g)).2) x.2) with
          commutes' c := (congrArg Φ (Subtype.ext ((μ.commutes c).trans (IsScalarTower.algebraMap_apply K L _ c)))).trans ((Φ.commutes (algebraMap K L c)).trans (IsScalarTower.algebraMap_apply K L _ c).symm) }
      refine top_unique ((rm p I K L G r s (ρ.comp ι) d (a ∘ ι) M φ p2 d0 (fun u => ha _) (top_unique (s1.ge.trans (Submodule.span_mono ?_))) hM).ge.trans (Submodule.span_mono ?_))
      · rintro _ ⟨g, rfl⟩
        exact ⟨⟨_, Algebra.subset_adjoin ⟨g, rfl⟩⟩, (hη _).symm⟩
      · rintro _ ⟨⟨_, _⟩, ⟨g, m, rfl⟩, rfl⟩
        exact ⟨_, ⟨g, m, rfl⟩, hη _⟩
    refine tr_one η (D := (derivedSeries τ.ker j).map τ.ker.subtype) ?_ fun u m => by
      rw [hη, ← map_one Φ, ← map_sub]; exact ((nl u).2 (h u m)).map Φ
    clear h
    induction j with
    | zero => simpa [← MonoidHom.range_eq_map] using st (.id N) _ sp (.inr ⟨_, inferInstance, inferInstance, _, τ, cτ, rfl, ca⟩)
    | succ j ih =>
      rw [derivedSeries_succ, Subgroup.map_commutator, ← Subgroup.map_subtype_commutator]
      exact st _ _ (by rw [← ih, Set.image_eq_range]; rfl) (.inl rfl)
  intro u m
  obtain ⟨k, hk⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  have : ρ' u - 1 ∈ Ring.jacobson A := Ideal.Quotient.eq.1 (ε.injective (funext fun i => (key ((Pi.evalAlgHom L _ i).comp (ε.toAlgHom.comp (Ideal.Quotient.mkₐ L _)))
    ((Function.surjective_eval i).comp (ε.surjective.comp Ideal.Quotient.mk_surjective)) m).trans (by simp)))
  exact (nl u).1 ⟨k, hk.le (Ideal.pow_mem_pow this k)⟩
omit [Finite I] in
theorem tr_rep {U J : Type} [Monoid U] [TopologicalSpace U] [Fintype J] [DecidableEq J] (x : J → U) (Z : Submodule (MvPowerSeries I ℤ_[p]) (U → MvPowerSeries I ℤ_[p])) (cz : ∀ c ∈ Z, Continuous c) (g : N →* Monoid.End U)
    (cg : Continuous fun z : N × U => g z.1 z.2) (zk : ∀ n, ∀ c ∈ Z, c ∘ g n ∈ Z) (α : U → J → MvPowerSeries I ℤ_[p]) (fx : ∀ c ∈ Z, ∀ y, c y = ∑ j, α y j * c (x j)) (c1 : ∀ n i j, constantCoeff (α (g n (x i)) j) = if i = j then 1 else 0) :
    ∃ (r : ℕ) (ρ : N →* Matrix (Fin r) (Fin r) K) (d : K) (a : N → ℕ → Matrix _ _ (MvPowerSeries I ℚ_[p])), d ≠ 0 ∧ (∀ n k, d • (ρ n - 1) ^ k = (a n k).map (algebraMap _ K) ∧ ∀ i j, k ≤ (a n k i j).order) ∧ (∀ k, Continuous (a · k)) ∧
      ∀ n k, (ρ n - 1) ^ k = 0 ↔ ∀ c ∈ Z, (fun d => d ∘ g n - d)^[k] c = 0 := by
  let φ : MvPowerSeries I ℤ_[p] →+* MvPowerSeries I ℚ_[p] := MvPowerSeries.map PadicInt.Coe.ringHom
  have cφ : Continuous φ := continuous_pi fun d => continuous_subtype_val.comp (continuous_coeff ℤ_[p] d)
  let ι := (algebraMap _ K).comp φ
  have inj : Function.Injective ι := (IsFractionRing.injective _ K).comp fun f f' e => MvPowerSeries.ext fun d => Subtype.ext (congrArg (coeff d) e)
  obtain ⟨r, f, f1, f2, f3⟩ : ∃ (r : ℕ) (f : Fin r → J → K), (∀ i, f i ∈ (fun c => ι ∘ c ∘ x) '' Z) ∧ Submodule.span K (Set.range f) = Submodule.span K ((fun c => ι ∘ c ∘ x) '' Z) ∧ LinearIndependent K f :=
    ⟨_, Submodule.exists_fun_fin_finrank_span_eq K _⟩
  choose c cZ cs using f1
  obtain rfl : f = fun i => ι ∘ c i ∘ x := (funext cs).symm
  obtain ⟨π, hπ⟩ := (Fintype.linearCombination K _).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 f3.fintypeLinearCombination_injective)
  replace hπ : ∀ v : Fin r → K, π (∑ i, v i • ι ∘ c i ∘ x) = v := LinearMap.congr_fun hπ
  have ex : ∀ b ∈ Z, ∑ i, π (ι ∘ b ∘ x) i • ι ∘ c i ∘ x = ι ∘ b ∘ x := fun b m => by
    obtain ⟨v, e⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (f2.ge (Submodule.subset_span ⟨b, m, rfl⟩))
    rw [← show _ = ι ∘ b ∘ x from e, hπ]
  have fj n : ∀ b ∈ Z, ι ∘ (b ∘ g n) ∘ x = (of fun i j => ι (α (g n (x i)) j)).mulVecLin (ι ∘ b ∘ x) := fun b m => funext fun i => by
    simp only [Function.comp_apply, fx b m (g n (x i)), map_sum, map_mul]
    rfl
  let M (n : N) : Matrix (Fin r) (Fin r) K := of fun i => π (ι ∘ (c i ∘ g n) ∘ x)
  have hM n : ∀ b ∈ Z, π (ι ∘ (b ∘ g n) ∘ x) = π (ι ∘ b ∘ x) ᵥ* M n := fun b m => by
    rw [fj n b m, vecMul_eq_sum]
    conv_lhs => rw [← ex b m]
    simp only [map_sum, map_smul, ← fj n _ (cZ _)]
    rfl
  have rw' (A : Matrix _ (Fin r) K) i : A i = π (ι ∘ c i ∘ x) ᵥ* A := by
    rw [show π (ι ∘ c i ∘ x) = Pi.single i 1 by simpa [Pi.single_apply] using hπ (Pi.single i 1), single_one_vecMul]; rfl
  clear_value M
  let ρ : N →* Matrix _ _ K := ⟨⟨M, funext fun i => by rw [rw' (M 1), rw' 1, ← hM _ _ (cZ i), map_one, vecMul_one]; rfl⟩, fun n m => funext fun i => by
    dsimp only
    rw [rw' (M _), rw' (M n * _), ← vecMul_vecMul, ← hM _ _ (cZ i), ← hM _ _ (cZ i), ← hM _ _ (zk n _ (cZ i)), map_mul]
    rfl⟩
  let T (n : N) (c : U → MvPowerSeries I ℤ_[p]) := c ∘ g n - c
  have hT n c (m : c ∈ Z) (k : ℕ) : (T n)^[k] c ∈ Z ∧ π (ι ∘ (T n)^[k] c ∘ x) = π (ι ∘ c ∘ x) ᵥ* (M n - 1) ^ k ∧ ∀ i, k ≤ ((T n)^[k] c (x i)).order := by
    induction k with
    | zero => exact ⟨m, by simp, by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ, ← vecMul_vecMul, ← ih.2.1, vecMul_sub, vecMul_one, ← hM _ _ ih.1, ← map_sub]
      generalize (T n)^[k] c = b at ih
      refine ⟨sub_mem (zk n _ ih.1) ih.1, congrArg π (funext fun i => map_sub ι _ _), fun i => ?_⟩
      have : T n b (x i) = ∑ l, (α (g n (x i)) l - if i = l then 1 else 0) * b (x l) := by
        simp [T, ← fx b ih.1, sub_mul]
      rw [this]
      refine r1_sum fun l => le_trans ?_ le_order_mul
      rw [Nat.cast_succ, add_comm]
      refine add_le_add (one_le_order_iff_constCoeff_eq_zero.2 ?_) (ih.2.2 l)
      rw [map_sub, c1]
      split_ifs <;> simp
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (MvPowerSeries I ℚ_[p])) fun z : _ × _ => π (Pi.single z.1 1) z.2
  choose P hP using hd
  refine ⟨r, ρ, algebraMap _ K d.1, fun n k => of fun i l => ∑ m, P (m, l) * φ ((T n)^[k] (c i) (x m)), IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2, fun n k => ⟨?_, fun i l => r1_sum fun m =>
    ((((hT n _ (cZ i) k).2.2 m).trans (le_order_map _)).trans le_add_self).trans le_order_mul⟩, fun k => continuous_matrix fun i l => ?_, fun n k => ⟨fun o b m => funext fun y => ?_, fun o => funext fun i => ?_⟩⟩
  · ext i l
    rw [Matrix.smul_apply, show ρ n = M n from rfl, rw' ((M n - 1) ^ k), ← (hT n _ (cZ i) k).2.1, LinearMap.pi_apply_eq_sum_univ]
    simp only [map_apply, of_apply, map_sum, map_mul, hP, Algebra.smul_def, Finset.sum_apply, Finset.mul_sum, Function.comp_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (fun j => if m = j then 1 else 0) = Pi.single m (1 : K) from funext fun j => by simp [Pi.single_apply, eq_comm]]
    simp [ι]
    ring
  · have : Continuous fun z : N × U => (T z.1)^[k] (c i) z.2 := by
      induction k with
      | zero => exact (cz _ (cZ i)).comp continuous_snd
      | succ k ih =>
        simp only [Function.iterate_succ_apply']
        exact (ih.comp (continuous_fst.prodMk cg)).sub ih
    simp only [of_apply]
    exact continuous_finsetSum _ fun m _ => continuous_const.mul (cφ.comp (this.comp (Continuous.prodMk_left (x m))))
  · obtain ⟨h1, h2, -⟩ := hT n b m k
    have := ex _ h1
    rw [h2, show (M n - 1) ^ k = 0 from o, vecMul_zero] at this
    refine (fx _ h1 y).trans (Finset.sum_eq_zero fun j _ => ?_)
    rw [inj (show ι ((T n)^[k] b (x j)) = ι 0 by simpa using (congrFun this j).symm), mul_zero]
  · rw [rw' ((ρ n - 1) ^ k), show ρ n = M n from rfl, ← (hT n _ (cZ i) k).2.1, show (T n)^[k] (c i) = 0 from o _ (cZ i), show ι ∘ (0 : U → _) ∘ x = 0 from funext fun _ => map_zero ι, map_zero]
    rfl
end ProPGrothendieck.VirtuallySolubleAction
