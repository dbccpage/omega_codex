import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Exponentials
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.ClassicalVector
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.LinearAlgebra
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.InducedCover
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Cover
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.LogarithmPeriod

namespace ArtinSoluble.C.Zeta.Flip
open PadicHodge Rec Z.K
variable {k F n ι κ : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Fintype n] [DecidableEq n] [Fintype ι]
  {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {B : P.Boundary p ℂ_[p]} {f : ℕ} [Field κ] [Fintype κ] [CharP κ p]
  (T : FlipDat X B f) (L : P.Cover B f κ) (cs : FlipCst k p ℂ_[p] f) (β : Module.Basis n k F)
  (K : ι → IntermediateField ℚ_[p] (PadicAlgCl p)) [∀ i, FiniteDimensional ℚ_[p] (K i)] (j : ∀ i, F →+* K i) (side : ι → Bool)
  (cx : ∀ i, Emb p (K i) → F →+* ℂ) (z : P.Roots p)

set_option maxHeartbeats 1600000 in
open Classical LubinTateCoverComparison in
theorem exists_testVector_fractions (hcx : ∀ i τ x, X.ι (cx i τ x) = τ (j i x)) (inj : Function.Injective (Sigma.uncurry cx))
    (onto : ∀ σ u, (∃ r, σ.comp (algebraMap k F) = T.τ u r) ↔ ∃ i τ, side i = u ∧ cx i τ = σ) :
    ∃ (m : ι → ℕ) (G : ∀ i, Rec.Cover p (K i) (Fin (m i))) (s : ∀ i, Fin (m i) → Γ p) (v : ∀ i, (G i).X)
      (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] E)
      (R : (∀ i, Rec.Pole p (Fin (m i))) → (n × Bool → P.Phase.IntAwayPrime p) → ℂ_[p]) (δ : ℂ_[p]) (c : ∀ i, Emb p (K i) → ℂ_[p]),
    (∀ i, (G i).IsBase (Rec.emb (K i) ∘ s i) (v i)) ∧
    (∀ i, ∃ r b r₀, (G i).IsInd f r b ∧ ∀ τ, τ ∈ Set.range (Rec.emb (K i) ∘ s i) ↔ r τ ≡ r₀ [MOD f]) ∧
    (∀ i τ, τ ∈ Set.range (Rec.emb (K i) ∘ s i) ↔ (cx i τ).comp (algebraMap k F) = T.τ (side i) 0) ∧
    (∀ a, Filter.Tendsto (R a) .cofinite (nhds 0) ∧ ∀ α, R a α ∈ CompletedUnramifiedIntegers p E) ∧ (∀ i τ, ‖c i τ‖ = 1) ∧
    (let D := fun u => ‖X.ι (T.τ u 0 (Algebra.discr k β)) * padicEmb X.ι (T.τ u 0) (cs.b 0).val ^ (2 * Fintype.card n)‖;
      ‖δ‖ ^ 2 * D true = D false) ∧
    ∀ (Ψ : ∀ i, K i → ℂ_[p]) (l : ∀ i, Emb p (K i) → ℤ), (∀ i, Rec.IsSchwartz (Ψ i)) →
      (∀ i τ, 1 ≤ l i τ ↔ τ ∈ Set.range (Rec.emb (K i) ∘ s i)) →
    ∀ (A A' : Type) [Fintype A] [Fintype A'] (a : A → ℂ_[p]) (a' : A' → ℂ_[p]) (x : A → n → Af k) (e : A' → n → (k →+* ℂ) → ℕ) (M t : ℕ),
      M ≠ 0 → (∀ q, T.IsDen t (x q)) →
      (∀ y : F, ∑ q, (box (T.cm cs 0).mixed (x q) (M : k)).indicator (fun _ => a q)
        (fun i => idem X.connᶜ * (cs.b 0)⁻¹.val * algebraMap k _ (β.repr y i) + idem X.conn * (cs.b 0).val * algebraMap k _ (β.traceDual.repr y i)) =
          ∏ i, Ψ i (j i y)) →
      (∀ Y : n → (k →+* ℂ) → ℂ_[p], ∑ q, a' q * ∏ i, ∏ σ with ∃ w ∈ (T.cm cs 0).mixed, Induces X.ι σ w, Y i σ ^ e q i σ =
        ∏ i, ∏ τ, let σ := (cx i τ).comp (algebraMap k F)
          if σ ∈ (T.cm cs 0).Φ then (∑ q, τ (j i (β.traceDual q)) * Y q σ / padicEmb X.ι σ (cs.b 0).val) ^ ((l i τ - 1).toNat + (-l i τ).toNat)
          else (∑ q, τ (j i (β q)) * Y q σ * padicEmb X.ι σ (cs.b 0).val) ^ ((l i τ - 1).toNat + (-l i τ).toNat)) →
      ∀ (ν : (n × Bool → P.Phase.IntAwayPrime p) → AdelicDistribution k p n) g (C : ℝ), (∀ q q', (T.cm cs 0).test (x q) M (e q') = g) → (∀ α, ‖ν α g‖ ≤ C) →
        ∑ q, ∑ q', a q * a' q' * T.value L cs ν 0 t (x q) M (e q') = δ * (∏ i, ∏ τ, c i τ ^ l i τ) *
          pair (fun a => ∑' α, R a α * ν α g) fun i => (G i).bracket z (Rec.emb (K i) ∘ s i) (v i) (Ψ i) (l i) := by
  obtain ⟨E, _, K₀, _, _, _, hW, U, ⟨V⟩⟩ : ∃ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] E) (K₀ : Type) (_ : NormedField K₀)
      (_ : NormedAlgebra ℚ_[p] K₀) (_ : FiniteDimensional ℚ_[p] K₀), CompletedUnramifiedIntegers p K₀ ≤ CompletedUnramifiedIntegers p E ∧ ∃ U : Unr p f K₀, Nonempty (Comps T U) :=
    let ⟨E, i, h⟩ := exists_comps T L.two_le; ⟨E, i, E, inferInstance, inferInstance, i, le_rfl, h⟩
  obtain ⟨C, ind⟩ := U.exists_cover L.two_le
  obtain ⟨o, o1, o2⟩ := U.exists_witt L
  obtain ⟨D, hD, -⟩ := exists_bridge U ind L 0 (.id _) (fun _ => rfl) o o1 o2
  choose r hr using fun i τ => (onto _ _).2 ⟨i, τ, rfl, rfl⟩
  have hk i (τ : Emb p (K i)) x : τ (j i (algebraMap k F x)) = X.ι (T.τ (side i) (r i τ) x) := by rw [← hr, ← hcx]; rfl
  have this i : ∃ (_ : Algebra K₀ (K i)), IsScalarTower ℚ_[p] K₀ (K i) ∧
      ∀ x, algebraMap K₀ (K i) (V.j (side i) (algebraMap k _ x)) = j i (algebraMap k F x) := by
    obtain ⟨φ, e⟩ := V.extend (K i) ((j i).comp (algebraMap k F)) _ _ _ (hk i (Rec.emb _ 1))
    let A := φ.toRingHom.toAlgebra
    exact ⟨A, .of_algebraMap_eq fun x => (φ.commutes x).symm, e⟩
  choose alg tow hj using this
  have rs i (τ : Emb p (K i)) : LubinTateCoverComparison.res K₀ τ = U.e (r i τ) := AlgHom.ext fun c => by
    have co (σ : Emb p K₀) : Continuous fun t : Bool → K₀ => σ (t (side i)) := (Fld.closedEmb σ).continuous.comp (continuous_apply _)
    exact congrFun (V.dense.equalizer (co (LubinTateCoverComparison.res K₀ τ)) (co (U.e (r i τ))) (funext fun x => ((congrArg τ (hj i x)).trans (hk ..)).trans (V.e_k ..).symm)) fun _ => c
  have sm i (τ : Emb p (K i)) (c : K₀) (y : K i) : τ (c • y) = LubinTateCoverComparison.res K₀ τ c * τ y := by rw [Algebra.smul_def, map_mul]; rfl
  have ty i τ u : (cx i τ).comp (algebraMap k F) = T.τ u 0 ↔ side i = u ∧ LubinTateCoverComparison.res K₀ τ = U.e 0 := by rw [hr, rs, τ_eq U]
  have this i : ∃ m, Nonempty (Module.Basis (Fin m) K₀ (K i)) := have := FiniteDimensional.right ℚ_[p] K₀ (K i); ⟨_, ⟨Module.finBasis ..⟩⟩
  choose m b using this
  choose H I hind base hI per using fun i => exists_induced ind D.base (b i).some
  have rI i a : LubinTateCoverComparison.res K₀ (I i a) = U.e 0 := (hI ..).1 ⟨a, rfl⟩
  have this i : ∃ s : _ → Γ p, Rec.emb (K i) ∘ s = I i := (ArtinSoluble.C.Rec.emb_surjective (K := K i)).comp_left _
  choose s hs using this
  let sc (v u : Bool) := V.j u (bif v then (cs.b 0)⁻¹ else cs.b 0).val
  have sc1 u : sc u u * sc (!u) u = 1 := by simp only [sc, ← map_mul]; cases u <;> simp
  obtain ⟨ε, sd, dual, det⟩ := exists_eps β X.ι (T.τ · 0) (fun a : Σ i, Fin (m i) => side a.1) (fun a => cx _ (I _ a.2))
    (inj.comp (Function.injective_id.sigma_map (f₂ := I) fun i => (base i).inj)) (fun σ u => ⟨fun e => by
      obtain ⟨i, τ, h, rfl⟩ := (onto σ u).1 ⟨0, e⟩
      obtain ⟨a, rfl⟩ := (hI i τ).2 ((ty ..).1 e).2
      exact ⟨⟨i, a⟩, h, rfl⟩, fun ⟨a, h, e⟩ => e ▸ (ty ..).2 ⟨h, rI ..⟩⟩) (fun v u => U.e 0 (sc v u)) fun u => by rw [← map_mul, sc1, map_one]
  let ω v i (a : n × Bool) : K i := if side i = a.2 then sc v (side i) • j i (bs β v a.1) else 0
  have ωe v i a (τ : Emb p (K i)) : τ (ω v i a) = if side i = a.2 then LubinTateCoverComparison.res K₀ τ (sc v (side i)) * X.ι (cx i τ (bs β v a.1)) else 0 := by
    rw [apply_ite τ, sm, hcx, map_zero]
  obtain ⟨R, RW, HS⟩ := exists_prod (K := fun i => K i) D.base H I base hI ε (fun a i => ω (side i) i a)
    (fun i τ a => τ (ω (if LubinTateCoverComparison.res K₀ τ = U.e 0 then !side i else side i) i a)) (fun i τ a o => by rw [if_neg o])
    (by simp only [ωe, rI, sd, if_true]; exact dual)
  choose R' R1 R2 R3 using fun a => exists_ext (R a)
  have np u : ‖C.per z D.ξ (U.e 0) * cs.h u 0‖ = 1 := by rw [norm_mul, cs.norm_h]; simpa only [Nat.zero_div, pow_zero, one_mul] using D.norm_per ind z
  have ne u := mul_ne_zero_iff.1 (norm_ne_zero_iff.1 ((np u).trans_ne one_ne_zero))
  let c i (τ : Emb p (K i)) := if LubinTateCoverComparison.res K₀ τ = U.e 0 then (C.per z D.ξ (U.e 0) * cs.h (side i) 0)⁻¹ else 1
  refine ⟨m, fun i => (H i).G, s, fun i => (H i).pt D.ξ, E, ‹_›, R',
    cs.u 0 ^ Fintype.card n * (Matrix.of fun x a => I (ε x).1 (ε x).2 (ω (side (ε x).1) _ a)).det, c, fun i => hs i ▸ base i,
    fun i => ⟨_, _, 0, hind i, fun τ => by rw [hs, hI, ← U.e_eq, Function.comp_apply, U.e_r]⟩, fun i τ => by rw [hs, hI, ty, and_iff_right rfl],
    fun a => ⟨R1 a, R2 a _ fun _ => hW (RW ..)⟩, fun i τ => by rw [apply_ite norm, norm_inv, np]; simp, ?_, ?_⟩
  · dsimp only
    rw [norm_mul, norm_pow, cs.norm_u, one_pow, one_mul, ← norm_pow, ← norm_mul]
    simp only [ωe, rI, sd, ← V.e_j]
    exact congrArg norm det
  intro Ψ l hΨ hl A A' _ _ a a' x e M t M0 den h1 h2 ν g C' hg hν
  simp only [hs, hI] at hl
  obtain ⟨Λ, hΛ, -⟩ := Rec.M.exists_clm (fun a => ν (toEx a) g) fun _ => hν _
  replace hΛ (α : Rec.M p (n × Bool)) : ∑' a, α a * ν (toEx a) g = Λ α := by simpa [hΛ] using (Λ.hasSum α.hasSum_single).tsum_eq
  have S := (Λ.hasSum (HS Ψ l hΨ hl)).tsum_eq
  have sch q := indicator_closedBall_mem_schwartz (p := p) (fun a : n × Bool => V.j a.2 (x q a.1)) (r := ‖(M : K₀)‖) (by rw [← Rec.norm_emb (U.e 0)]; simpa)
  have e1 : (fun c : n × Bool → K₀ => ∏ i, Ψ i (∑ a, c a • ω (side i) i a)) =
      ∑ q, a q • (Metric.closedBall (fun a : n × Bool => V.j a.2 (x q a.1)) ‖(M : K₀)‖).indicator 1 := by
    rw [Finset.sum_fn]
    refine (dense_coords (fun u => (V.j u).comp (algebraMap k _)) V.dense (fun u => sc (!u) u) (fun u => right_ne_zero_of_mul_eq_one (sc1 u))
      (bs β)).equalizer (continuous_finsetProd _ fun i _ => (hΨ i).1.continuous.comp
        ((Fintype.linearCombination K₀ (ω (side i) i)).restrictScalars ℚ_[p]).continuous_of_finiteDimensional)
      (continuous_finsetSum _ fun q _ => (sch q).1.continuous.const_smul (a q)) (funext fun y =>
        ((Finset.prod_congr rfl fun i _ => congrArg (Ψ i) ?_).trans (h1 y).symm).trans (Finset.sum_congr rfl fun q _ => ?_))
    · conv_rhs => rw [← (bs β (side i)).sum_repr y, map_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [ω, smul_ite, smul_zero, Fintype.sum_ite_eq, RingHom.comp_apply]
      rw [smul_smul, ← mul_rotate, sc1, one_mul, Algebra.smul_def, hj, Algebra.smul_def, map_mul]
    · simp only [Pi.smul_apply, Set.indicator, V.box cs _ _ M M0, mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      simp [(V.idem _).1, (V.idem _).2, sc, bs]
  have e2 : ∑ q, a' q • ∏ s : (n × Bool) × Emb p K₀, (LubinTateCoverComparison.eta U cs s.1.2 s.2 • MvPolynomial.X (R := ℂ_[p]) s) ^ e q s.1.1 (T.τ s.1.2 (U.r s.2)) =
      ∏ i, ∏ τ : Emb p (K i), (LubinTateCoverComparison.eta U cs (side i) (LubinTateCoverComparison.res K₀ τ) •
        ∑ a, τ (ω (if LubinTateCoverComparison.res K₀ τ = U.e 0 then !side i else side i) i a) • MvPolynomial.X (a, LubinTateCoverComparison.res K₀ τ)) ^ ((l i τ - 1).toNat + (-l i τ).toNat) := by
    refine MvPolynomial.funext fun y => ?_
    obtain ⟨Y, y1, y2⟩ := exists_vars V cs fun s => LubinTateCoverComparison.eta U cs s.1.2 s.2 * y s
    simp only [map_sum, map_prod, map_pow, MvPolynomial.smul_eval, MvPolynomial.eval_X, ← y2, h2]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun τ _ => (ite_pow ..).symm.trans (congrArg (· ^ _) ?_)
    simp only [hr, y1, ωe, rs, hcx, Fintype.sum_prod_type, ite_mul, zero_mul, Fintype.sum_ite_eq, Fld.mem_cm, Fld.τ_mem, ne_eq, τ_eq U,
      Finset.mul_sum, ← V.e_j, ← Finset.sum_ite_irrel]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases o : U.e (r i τ) = U.e 0 <;> cases side i <;> simp [o, sc, bs] <;> ring
  have e3 := congrArg (Λ <| LubinTateCoverComparison.vec C (U.e 0) D.ξ (fun c : n × Bool → K₀ => ∏ i, Ψ i (∑ a, c a • ω (side i) i a)) ·) e2
  conv_rhs at e3 => simp only [smul_pow, Finset.prod_smul, map_smul]; rw [← S]
  rw [e1, vec_sum D.base _ _ sch, LinearMap.sum_apply] at e3
  simp only [LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul] at e3
  have e4 : ∏ a : n × Bool, (cs.h a.2 0)⁻¹ = ∏ i, ∏ τ : Emb p (K i), LubinTateCoverComparison.eta U cs (side i) (LubinTateCoverComparison.res K₀ τ) := by
    rw [Fintype.prod_equiv ε _ (fun a => (cs.h (side a.1) 0)⁻¹) fun a => by rw [sd], Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun i _ => Fintype.prod_of_injective _ (base i).inj _ _ (fun τ o => if_neg (mt (hI i τ).2 o)) fun a => (if_pos (rI i a)).symm
  refine .trans ?_ ((congrArg (cs.u 0 ^ Fintype.card n * (∏ a : n × Bool, (cs.h a.2 0)⁻¹) * ·) e3).trans ?_)
  · simp only [Finset.mul_sum, value_eq V D hD cs M0 (den _), hg, hΛ]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [e4, pair, R3, hΛ, hs, Rec.Cover.bracket, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, ← tsum_mul_left]
  have fin {u a b d x r c y : ℂ_[p]} (h : a * b * x = c * y) : u * a * (b * (d * x * r)) = u * d * c * (y * r) := by linear_combination u * d * r * h
  refine tsum_congr fun α => fin ?_
  simp only [← Finset.prod_mul_distrib, ← mul_assoc]
  refine Finset.prod_congr rfl fun i _ => congrArg (· * _) (Finset.prod_congr rfl fun τ _ => ?_)
  simp only [c, LubinTateCoverComparison.eta, per]
  split_ifs with o
  · have := (hl i τ).2 o
    rw [← pow_succ', ← zpow_natCast, show (((l i τ - 1).toNat + (-l i τ).toNat + 1 : ℕ) : ℤ) = l i τ by omega, one_zpow, mul_one, mul_right_comm,
      ← mul_zpow, o, mul_inv_rev, inv_mul_cancel_right₀ (ne true).1]
  · simp only [one_pow, one_zpow, one_mul, C.per_of_ne (D.base.ne (LubinTateCoverComparison.res K₀ τ) fun ⟨_, e⟩ => o e.symm)]

end ArtinSoluble.C.Zeta.Flip
