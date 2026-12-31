import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.SmallSubspaces
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.RankAtMostPrimes

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section
variable {O L k I σ : Type} [CommRing O] [Field L] [Field k] [Fintype I] [Fintype σ]
theorem rank_red {f : O →+* L} (h : Function.Injective f) (f' : O →+* k) (A : Matrix I σ O) : (A.map f').rank ≤ (A.map f).rank := by
  obtain ⟨a, c, n⟩ := MumfordTateTateForms.N.exists_minor (A.map f')
  have u : ((A.map f).submatrix a c).det ≠ 0 := fun z => n (by
    rw [submatrix_map] at z ⊢
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at z ⊢
    rw [(map_eq_zero_iff f h).1 z, map_zero])
  have := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 u.isUnit)
  rw [card_fin, show (A.map f).submatrix a c = (mx L a)ᵀ * (A.map f * mx L c) by ext; simp [mul_apply, mx]] at this
  exact this.ge.trans ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))
theorem prim [NumberField L] (v : Plc L) {x : I → L} (h : x ≠ 0) : ∃ (c : L) (y : I → 𝓞 L) (i : I), (fun i => (y i : L)) = c • x ∧ v.ρ (y i) ≠ 0 := by
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨v.I, v.max.isPrime, fun e => Nat.cast_ne_zero.2 v.p.2.ne_zero (Ideal.mem_bot.1 (e ▸ v.mem))⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  obtain ⟨i, -, m⟩ := Finset.exists_max_image Finset.univ (fun i => w.valuation L (x i)) ⟨j, Finset.mem_univ j⟩
  have p : 0 < w.valuation L (x i) := ((Valuation.pos_iff _).2 hj).trans_le (m j (Finset.mem_univ j))
  choose n d e using fun a => w.exists_primeCompl_mul_eq_of_integer (x a / x i) (by rw [map_div₀, div_le_one₀ p]; exact m a (Finset.mem_univ a))
  have q : ∀ a, ((n a * ∏ c ∈ Finset.univ.erase a, (d c).1 : 𝓞 L) : L) = ((∏ c, (d c).1 : 𝓞 L) : L) / x i * x a := fun a => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, ← e]; ring
  refine ⟨_, _, i, funext q, ?_⟩
  rw [RingOfIntegers.ext ((q i).trans (div_mul_cancel₀ _ ((Valuation.pos_iff _).1 p))), map_prod]
  exact Finset.prod_ne_zero_iff.2 fun c _ z => (d c).2 (Ideal.Quotient.eq_zero_iff_mem.1 z)
theorem sat₀ [NumberField L] (v : Plc L) : ∀ (d : ℕ) (Γ : Submodule L (I → L)), d ≤ finrank L Γ →
    ∃ y : Fin d → I → 𝓞 L, (∀ c, (fun i => (y c i : L)) ∈ Γ) ∧ LinearIndependent v.k fun c i => v.ρ (y c i)
  | 0, _, _ => ⟨0, fun c => c.elim0, linearIndependent_empty_type⟩
  | d + 1, Γ, h => by
    obtain ⟨x, hx, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Γ) fun e => by subst e; simp at h
    obtain ⟨c, y₀, i, e, n⟩ := prim v n
    obtain ⟨y, p, q⟩ := sat₀ v d (Γ ⊓ zc L (· = i)) (by
      have a := (cod_inf Γ _).trans (add_le_add_right ((codim_zeroCoordinates_le_card (· = i)).trans_eq (c := 1) (by simp)) _)
      have := (Nat.cast_le (α := ℝ)).2 h
      simp only [cod, Nat.cast_add, Nat.cast_one] at a this
      exact (Nat.cast_le (α := ℝ)).1 (by linarith))
    refine ⟨Fin.cons y₀ y, Fin.cases (e ▸ Γ.smul_mem c hx) fun c => (p c).1, ?_⟩
    rw [show (fun c i => v.ρ ((Fin.cons y₀ y : Fin (d + 1) → _) c i)) = Fin.cons (fun i => v.ρ (y₀ i)) fun c i => v.ρ (y c i) from
      funext (Fin.cases rfl fun _ => rfl)]
    refine q.finCons fun m => n (mem_zeroCoordinates_iff.1 (Submodule.span_le.2 ?_ m : _ ∈ zc v.k (· = i)) i rfl)
    rintro _ ⟨c, rfl⟩
    exact mem_zeroCoordinates_iff.2 fun a z => (congrArg v.ρ (RingOfIntegers.ext (y := 0) (mem_zeroCoordinates_iff.1 (p c).2 a z))).trans (map_zero _)
theorem sat [NumberField L] (v : Plc L) (Γ : Submodule L (I → L)) (h : finrank L Γ ≤ card σ) :
    ∃ M : Matrix I σ (𝓞 L), (∀ c, (fun i => (M i c : L)) ∈ Γ) ∧ finrank L Γ ≤ (M.map v.ρ).rank := by
  obtain ⟨y, p, q⟩ := sat₀ v _ Γ le_rfl
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((card_fin _).trans_le h)
  refine ⟨.of fun i c => Function.extend e y 0 c i, fun c => ?_, ?_⟩
  · by_cases z : ∃ a, e a = c
    · obtain ⟨a, rfl⟩ := z
      simpa only [of_apply, e.injective.extend_apply] using p a
    · simp only [of_apply, Function.extend_apply' _ _ _ z]; exact Γ.zero_mem
  · rw [rank_eq_finrank_span_cols]
    refine ((finrank_span_eq_card q).trans (card_fin _)).ge.trans (Submodule.finrank_mono (Submodule.span_mono ?_))
    rintro _ ⟨c, rfl⟩
    exact ⟨e c, funext fun i => by simp [e.injective.extend_apply]⟩
end
variable {O L k : Type} [CommRing O] [Field L] [Field k] (V : Type) (f : O →+* L) (f' : O →+* k)
abbrev kk (f : O →+* L) : MvPolynomial V O →+* LevelCoefficients V L := (algebraMap (MvPolynomial V L) _).comp (MvPolynomial.map f)
def FractionReductionSubring : Subring (LevelCoefficients V L × LevelCoefficients V k) where
  carrier := {c | ∃ P Q, MvPolynomial.map f' Q ≠ 0 ∧ c.1 * kk V f Q = kk V f P ∧ c.2 * kk V f' Q = kk V f' P}
  zero_mem' := ⟨0, 1, by simp⟩
  one_mem' := ⟨1, 1, by simp⟩
  neg_mem' := fun ⟨P, Q, n, a, c⟩ => ⟨-P, Q, n, by rw [map_neg, ← a, Prod.fst_neg, neg_mul], by rw [map_neg, ← c, Prod.snd_neg, neg_mul]⟩
  add_mem' := fun ⟨P, Q, n, a, c⟩ ⟨P', Q', n', a', c'⟩ => ⟨P * Q' + P' * Q, Q * Q', by rw [map_mul]; exact mul_ne_zero n n',
    by simp only [map_add, map_mul, ← a, ← a', Prod.fst_add]; ring, by simp only [map_add, map_mul, ← c, ← c', Prod.snd_add]; ring⟩
  mul_mem' := fun ⟨P, Q, n, a, c⟩ ⟨P', Q', n', a', c'⟩ => ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero n n',
    by simp only [map_mul, ← a, ← a', Prod.fst_mul]; ring, by simp only [map_mul, ← c, ← c', Prod.snd_mul]; ring⟩
variable {V f f'}
theorem fractionImage_ne_zero {Q} (n : MvPolynomial.map f' Q ≠ 0) : kk V f' Q ≠ 0 := (FaithfulSMul.algebraMap_eq_zero_iff _ _).not.2 n
theorem image_pair_mem_reductionGraph (P) : (kk V f P, kk V f' P) ∈ FractionReductionSubring V f f' := ⟨P, 1, by simp⟩
variable (h : Function.Injective f)
include h
theorem inv_mem_fractionReduction {Q} (n : MvPolynomial.map f' Q ≠ 0) : ((kk V f Q)⁻¹, (kk V f' Q)⁻¹) ∈ FractionReductionSubring V f f' :=
  ⟨1, Q, n, (inv_mul_cancel₀ (fractionImage_ne_zero fun z => n (by rw [(map_eq_zero_iff _ (map_injective f h)).1 z, map_zero]))).trans (map_one _).symm,
    (inv_mul_cancel₀ (fractionImage_ne_zero n)).trans (map_one _).symm⟩
theorem reductionGraph_snd_eq_zero {c} (m : c ∈ FractionReductionSubring V f f') (z : c.1 = 0) : c.2 = 0 := by
  obtain ⟨P, Q, n, a, c⟩ := m
  rw [z, zero_mul] at a
  rw [(map_eq_zero_iff _ (map_injective f h)).1 (by_contra fun n => fractionImage_ne_zero n a.symm), map_zero] at c
  exact (mul_eq_zero.1 c).resolve_right (fractionImage_ne_zero n)
variable (V f') in
def SeriesReductionSubring : Subring (LL V L × LL V k) where
  carrier := {x | ∀ r, (x.1.coeff r, x.2.coeff r) ∈ FractionReductionSubring V f f'}
  zero_mem' _ := zero_mem _
  one_mem' r := by simp only [Prod.fst_one, Prod.snd_one, HahnSeries.coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]
  neg_mem' a r := neg_mem (a r)
  add_mem' a c r := add_mem (a r) (c r)
  mul_mem' {x y} a c r := by
    convert Subring.sum_mem _ fun p (_ : p ∈ Finset.antidiagonal x.1.isPWO_support y.1.isPWO_support r) => mul_mem (a p.1) (c p.2) using 1
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    refine ⟨rfl, HahnSeries.coeff_mul.trans (Finset.sum_subset (fun p m => ?_) fun p m n => by_contra fun z => n ?_)⟩ <;>
      rw [Finset.mem_antidiagonal] at *
    exacts [⟨fun z => m.1 (reductionGraph_snd_eq_zero h (a _) z), fun z => m.2.1 (reductionGraph_snd_eq_zero h (c _) z), m.2.2⟩, ⟨left_ne_zero_of_mul z, right_ne_zero_of_mul z, m.2.2⟩]
section
variable {h} {x y : LL V L} {x' y' : LL V k} (a : (x, x') ∈ SeriesReductionSubring V f' h) (c : (y, y') ∈ SeriesReductionSubring V f' h)
theorem zero_mem_seriesReduction : ((0 : LL V L), (0 : LL V k)) ∈ SeriesReductionSubring V f' h := (SeriesReductionSubring V f' h).zero_mem
theorem one_mem_seriesReduction : ((1 : LL V L), (1 : LL V k)) ∈ SeriesReductionSubring V f' h := (SeriesReductionSubring V f' h).one_mem
include a c
theorem add_mem_seriesReduction : (x + y, x' + y') ∈ SeriesReductionSubring V f' h := Prod.mk_add_mk x y x' y' ▸ (SeriesReductionSubring V f' h).add_mem a c
theorem sub_mem_seriesReduction : (x - y, x' - y') ∈ SeriesReductionSubring V f' h := Prod.mk_sub_mk x y x' y' ▸ (SeriesReductionSubring V f' h).sub_mem a c
theorem mul_mem_seriesReduction : (x * y, x' * y') ∈ SeriesReductionSubring V f' h := Prod.mk_mul_mk x y x' y' ▸ (SeriesReductionSubring V f' h).mul_mem a c
end
theorem single_mem_seriesReduction {c c'} (m : (c, c') ∈ FractionReductionSubring V f f') (n : ℤ) : (HahnSeries.single n c, HahnSeries.single n c') ∈ SeriesReductionSubring V f' h := fun r => by
  simp only [HahnSeries.coeff_single]; split_ifs; exacts [m, zero_mem _]
theorem series_pair_mem_seriesReductionGraph {t : ℕ → LevelCoefficients V L} {t' : ℕ → LevelCoefficients V k} (m : ∀ r, (t r, t' r) ∈ FractionReductionSubring V f f') : (HahnSeries.ofPowerSeries ℤ _ (.mk t), HahnSeries.ofPowerSeries ℤ _ (.mk t')) ∈ SeriesReductionSubring V f' h := fun r => by
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]; split_ifs; exacts [zero_mem _, by simpa using m _]
theorem const_pair_mem_seriesReductionGraph (c : O) : (cst V L (f c), cst V k (f' c)) ∈ SeriesReductionSubring V f' h := by
  have := single_mem_seriesReduction h (image_pair_mem_reductionGraph (V := V) (f' := f') (C c)) 0
  simp only [RingHom.comp_apply, map_C] at this; exact this
theorem variable_pair_mem_seriesReductionGraph (v) : (xv V L v, xv V k v) ∈ SeriesReductionSubring V f' h := by
  cases v with
  | none => exact single_mem_seriesReduction h (one_mem _) 1
  | some v => have := single_mem_seriesReduction h (image_pair_mem_reductionGraph (f' := f') (X v)) 0; simp only [RingHom.comp_apply, map_X] at this; exact this
theorem polynomial_pair_mem_seriesReductionGraph (p : MvPolynomial (Option V) O) : (pl V L (MvPolynomial.map f p), pl V k (MvPolynomial.map f' p)) ∈ SeriesReductionSubring V f' h := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [map_C, polynomialSeries_C] using const_pair_mem_seriesReductionGraph h c
  | add p q a c => simp only [map_add]; exact add_mem_seriesReduction a c
  | mul_X p v a => simp only [map_mul, map_X, polynomialSeries_X]; exact mul_mem_seriesReduction a (variable_pair_mem_seriesReductionGraph h v)
theorem sum_mem_seriesReduction {J : Type} {s : Finset J} {x : J → LL V L} {x' : J → LL V k} (m : ∀ i ∈ s, (x i, x' i) ∈ SeriesReductionSubring V f' h) : (∑ i ∈ s, x i, ∑ i ∈ s, x' i) ∈ SeriesReductionSubring V f' h := by
  rw [prod_mk_sum]; exact Subring.sum_mem _ m
variable [Fintype V] {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ] {s : Option V → ℕ} {n : ℕ} {w u w' u' : ℝ}
theorem embedding_pair_mem_seriesReductionGraph (x : ι × Box s → O) (i) : (emb (fun a => f (x a)) i, emb (fun a => f' (x a)) i) ∈ SeriesReductionSubring V f' h := sum_mem_seriesReduction h fun e _ => by
  simpa only [map_monomial, monomial_case₂] using polynomial_pair_mem_seriesReductionGraph h (monomial (mon e) (x (i, e)))
theorem exists_small_reduction_mem_lattice_sup {g : σ → κ → LL V L} {g' : σ → κ → LL V k} (m : ∀ c i, (g c i, g' c i) ∈ SeriesReductionSubring V f' h) {W} (a : IsSmallSubspace w W) (l : ∀ c, g c ∈ Lat V L κ n ⊔ W) :
    ∃ W', IsSmallSubspace w W' ∧ ∀ c, g' c ∈ Lat V k κ n ⊔ W' := by
  obtain ⟨P, p⟩ := ex_ge fun x : σ × κ => g' x.1 x.2
  let T : Matrix (κ × Fin (P + n)) σ (FractionReductionSubring V f f') := fun y c => ⟨_, m c y.1 (-P + y.2)⟩
  have r := rank_red (f := (RingHom.fst _ _).comp (FractionReductionSubring V f f').subtype) ((injective_iff_map_eq_zero _).2 fun c z =>
    Subtype.ext (Prod.ext z (reductionGraph_snd_eq_zero h c.2 z))) ((RingHom.snd _ _).comp (FractionReductionSubring V f f').subtype) T
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols] at r
  have a₂ := a.map (LinearMap.pi fun y : κ × Fin (P + n) => HahnSeries.coeff.linearMap (-P + y.2 : ℤ) ∘ₗ LinearMap.proj y.1 : _ →ₗ[LevelCoefficients V L] _ → LevelCoefficients V L)
  have := Module.Finite.iff_fg.2 a₂.1
  refine ⟨_, IsSmallSubspace.map ⟨Submodule.fg_span (Set.finite_range _), (Nat.cast_le.2 (r.trans (@Submodule.finrank_mono _ _ _ _ _ _ _ _ this (Submodule.span_le.2 ?_)))).trans a₂.2⟩
    (LinearMap.pi fun i => ∑ r : Fin (P + n), (LinearMap.proj (i, r) : (κ × Fin (P + n) → LevelCoefficients V k) →ₗ[LevelCoefficients V k] LevelCoefficients V k).smulRight
      (HahnSeries.single (-P + r : ℤ) 1 : LL V k)), fun c => ?_⟩
  · rintro _ ⟨c, rfl⟩
    obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.1 (l c)
    refine ⟨y, hy, funext fun z => ?_⟩
    change (y z.1).coeff _ = (g c z.1).coeff _
    rw [← e, Pi.add_apply, HahnSeries.coeff_add, hx _ _ (by have := z.2.2; omega), zero_add]
  · refine Submodule.mem_sup.2 ⟨_, fun i => ?_, _, ⟨_, Submodule.subset_span ⟨c, rfl⟩, rfl⟩, sub_add_cancel _ _⟩
    rw [Pi.sub_apply, LinearMap.pi_apply, LinearMap.sum_apply]
    exact ((p (c, i)).cut (P + n)).le (by omega)

end JetModuleSystems.S
