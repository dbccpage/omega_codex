import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.KroneckerCycle
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.Fourier
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.TestVectors

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.ThetaClass
open NumberField IsDedekindDomain Filter Topology Matrix
open Z.K hiding Pl emb psi
variable {k F n : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Fintype n] [DecidableEq n]
  {p : ℕ} [Fact p.Prime]
  {ι κ : Type} [Fintype ι] {X : CMTypeData k p} {B : P.Boundary p ℂ_[p]} {f₀ : ℕ} [Field κ] [Fintype κ] [CharP κ p]
  {T : FlipDat X B f₀} {L : P.Cover B f₀ κ} {cs : FlipCst k p ℂ_[p] f₀}
  (K : ι → IntermediateField ℚ_[p] (PadicAlgCl p)) [∀ i, FiniteDimensional ℚ_[p] (K i)] (j : ∀ i, F →+* K i) (side : ι → Bool)
  (cx : ∀ i, Rec.Emb p (K i) → F →+* ℂ) {d : ℕ} (Φ : Fin d → F →+* ℂ) (w₁ w₂ : Pl k)

variable (T cs) in
structure Setup : Prop where
  c_id : ∀ x, T.c x = x
  hcx : ∀ i τ x, X.ι (cx i τ x) = τ (j i x)
  inj : Function.Injective (Sigma.uncurry cx)
  onto : ∀ σ u, (∃ r, res k σ = T.τ u r) ↔ ∃ i τ, side i = u ∧ cx i τ = σ
  mixed : ∀ σ, (∃ w ∈ (T.cm cs 0).mixed, Induces X.ι σ w) ↔ ∃ u r, σ = T.τ u r
  place : ∀ i, ∃ v ∈ ov F (T.cm cs 0).mixed, (v ∈ ov F X.conn ↔ side i) ∧ ∀ x y, ‖j i x‖ ≤ ‖j i y‖ ↔ v.valuation F x ≤ v.valuation F y
  leg : ∀ v ∈ ov F (T.cm cs 0).mixed, ∃ i, (v ∈ ov F X.conn ↔ side i) ∧ ∀ x y, ‖j i x‖ ≤ ‖j i y‖ ↔ v.valuation F x ≤ v.valuation F y
  mem : ∀ s, res k (Φ s) ∈ (T.cm cs 0).Φ
  bij : Function.Bijective (Sum.elim Φ fun s => ComplexEmbedding.conjugate (Φ s))
  conn : (T.cm cs 0).conn = X.conn ∪ (T.cm cs 0).mixed
  finite : (ov F X.conn).Finite
  h₁ : w₁ ∉ (T.cm cs 0).conn
  h₂ : w₂ ∈ X.conn \ (T.cm cs 0).mixed

variable {K j side cx Φ w₁ w₂}

section Rows
variable {I A : Type} [Fintype A] {r w : I → ℂ_[p]}

theorem summable_row (h : Tendsto r cofinite (𝓝 0)) (b : ∃ C, ∀ i, ‖w i‖ ≤ C) : Summable fun i => r i * w i :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (h.zero_mul_isBoundedUnder_le (isBoundedUnder_of b))

theorem exists_row (h : Tendsto r cofinite (𝓝 0)) : ∃ ℓ : (I → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ w, (∃ C, ∀ i, ‖w i‖ ≤ C) → ℓ w = ∑' i, r i * w i := by
  let V : Submodule ℂ_[p] (I → ℂ_[p]) := ⟨⟨⟨{w | Summable w}, Summable.add⟩, summable_zero⟩, fun c _ => Summable.mul_left c⟩
  obtain ⟨ℓ, e⟩ := LinearMap.exists_extend (⟨⟨fun w => ∑' i, w.1 i, fun a b => Summable.tsum_add a.2 b.2⟩, fun _ _ => tsum_mul_left⟩ : V →ₗ[ℂ_[p]] ℂ_[p])
  exact ⟨ℓ ∘ₗ LinearMap.mulLeft _ r, fun w b => LinearMap.congr_fun e ⟨_, summable_row h b⟩⟩

theorem norm_row (h : ∀ i, ‖r i‖ ≤ 1) {C} (C0 : 0 ≤ C) (b : ∀ i, ‖w i‖ ≤ C) : ‖∑' i, r i * w i‖ ≤ C :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg C0 fun i => (norm_mul_le_of_le (h i) (b i)).trans_eq (one_mul C)

theorem row_lin (h : Tendsto r cofinite (𝓝 0)) (t : A → ℂ_[p]) {w : A → I → ℂ_[p]} (b : ∀ q, ∃ C, ∀ i, ‖w q i‖ ≤ C) :
    ∑' i, r i * ∑ q, t q * w q i = ∑ q, t q * ∑' i, r i * w q i := by
  simp only [Finset.mul_sum, mul_left_comm (r _)]
  exact (hasSum_sum fun q _ => (summable_row h (b q)).hasSum.mul_left _).tsum_eq

theorem pair_lin {m : ι → ℕ} {R : (∀ i, Rec.Pole p (Fin (m i))) → I → ℂ_[p]} (h : ∀ a, Tendsto (R a) cofinite (𝓝 0)) (le : ∀ a i, ‖R a i‖ ≤ 1) (α)
    (t : A → ℂ_[p]) {w : A → I → ℂ_[p]} (b : ∀ q, ∃ C, ∀ i, ‖w q i‖ ≤ C) :
    pair (fun a => ∑' i, R a i * ∑ q, t q * w q i) α = ∑ q, t q * pair (fun a => ∑' i, R a i * w q i) α := by
  classical
  simp only [pair, row_lin (h _) t b, smul_eq_mul]
  refine row_lin ?_ t fun q => (b q).elim fun C k => ⟨|C|, fun a => norm_row (le a) (abs_nonneg C) fun i => (k i).trans (le_abs_self C)⟩
  have null (i) : Tendsto (α i) cofinite (𝓝 0) := by simpa [cocompact_eq_cofinite] using zero_at_infty (α i)
  rw [← coprodᵢ_cofinite, Filter.coprodᵢ, tendsto_iSup]
  intro i
  simp only [Fintype.prod_eq_mul_prod_compl i]
  exact ((null i).comp tendsto_comap).zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨∏ j ∈ {i}ᶜ, ‖α j‖, fun x =>
    (norm_prod _ _).trans_le (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => (α j).toBCF.norm_coe_le_norm _)⟩)

variable (T) in
theorem exists_den (x : A → n → Af k) : ∃ t, ∀ q, T.IsDen t (x q) :=
  (eventually_all.2 fun q => eventually_all.2 fun i => eventually_all.2 fun u => ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℂ_[p]))
    (by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one)).mul_const
      (padicEmb X.ι (T.τ u 0) (x q i))).norm.eventually_le_const (u := 1) (by simp)).exists
end Rows

theorem witt_le (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] : Witt p ≤ Rec.CompletedUnramifiedIntegers p E :=
  Subring.topologicalClosure_minimal _ (Subring.closure_le.2 fun z ⟨m, d, e⟩ =>
    have m0 : m ≠ 0 := fun h => d (h ▸ dvd_zero p)
    ⟨Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨m.totient, Nat.totient_pos.2 (by omega),
      (pow_eq_pow_of_modEq (.pow_totient ((Fact.out : p.Prime).coprime_iff_not_dvd.2 d)) e).trans (pow_one z)⟩)),
      (pow_le_one_iff_of_nonneg (norm_nonneg z) m0).1 (by rw [← norm_pow, e, norm_one])⟩) Rec.IsRingOfIntegersOfClosed.closed

theorem Bdd.mono {R R' : Type} [Zero R] [Zero R'] {P S : Set (Pl k)} {f : F × F → R} {g : F × F → R'} (h : Bdd P S f) (le : ∀ z, g z ≠ 0 → f z ≠ 0) : Bdd P S g :=
  h.imp fun _ => .imp_right fun k z q => k z (le z q)

open Classical in
theorem cm_eq : (T.cm cs 0).Φ = insert (T.τ false 0) (X.Φ.erase (T.τ true 0)) := by
  ext σ
  have e : ComplexEmbedding.conjugate σ = T.τ true 0 ↔ σ = T.τ false 0 := T.conj 0 ▸ star_involutive.eq_iff
  have a := T.mem 0
  have b : T.τ false 0 ∉ X.Φ := T.conj 0 ▸ conj_not X ⟨_, a⟩
  simp only [FlipDat.cm, CMTypeData.flip, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, e, Finset.mem_insert, Finset.mem_erase]; grind

theorem mem_cm {σ} (h : ∀ u r, σ ≠ T.τ u r) : σ ∈ (T.cm cs 0).Φ ↔ σ ∈ X.Φ := by simp [cm_eq, h]

theorem norm_const (β : Module.Basis n k F) {δ : ℂ_[p]} {c Δ : ℂ}
    (hδ : let D := fun u => ‖X.ι (T.τ u 0 (Algebra.discr k β)) * padicEmb X.ι (T.τ u 0) (cs.b 0).val ^ (2 * Fintype.card n)‖; ‖δ‖ ^ 2 * D true = D false)
    (hc : ‖X.ι c‖ ^ 2 * ∏ σ ∈ X.Φ, ‖X.ι (σ (Algebra.discr k β)) * padicEmb X.ι σ (cs.b 0).val ^ (2 * Fintype.card n)‖ = 1)
    (hΔ : Δ ^ 2 = ∏ σ ∈ (T.cm cs 0).Φ, σ (Algebra.discr k β)) (sg : ℤˣ) :
    ‖X.ι Δ * (∏ σ ∈ (T.cm cs 0).Φ, padicEmb X.ι σ (cs.b 0).val ^ Fintype.card n) * X.ι c / ((sg : ℤ) * δ)‖ = 1 := by
  classical
  dsimp only at hδ
  have δ0 := left_ne_zero_of_mul (hδ.trans_ne (by simp [Algebra.discr_not_zero_of_basis, Katz.padicEmb_eq_padicEmbHom, Katz.padicEmbHom_unit_ne_zero]))
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_div, show ‖(sg : ℤ) * δ‖ = ‖δ‖ by rcases Int.units_eq_one_or sg with rfl | rfl <;> simp,
    div_pow, div_eq_one_iff_eq δ0, norm_mul, mul_pow, ← norm_pow, mul_pow, ← map_pow, hΔ, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib, norm_prod,
    cm_eq, Finset.prod_insert (by simp [T.conj, X.type, T.mem])]
  rw [← Finset.mul_prod_erase _ _ (T.mem 0)] at hc
  simp only [← pow_mul', ← hδ]
  linear_combination ‖δ‖ ^ 2 * hc

namespace Setup
open Classical
variable (S : Setup T cs K j side cx Φ w₁ w₂) (β : Module.Basis n k F)
include S

theorem off : w₁ ∉ X.conn ∧ w₁ ∉ (T.cm cs 0).mixed := not_or.1 fun h => S.h₁ (S.conn.ge h)

theorem unmixed {σ} (h : ∀ u r, σ ≠ T.τ u r) (w) (i : Induces X.ι σ w) : w ∉ (T.cm cs 0).mixed ∧ (w ∈ X.conn ↔ σ ∈ (T.cm cs 0).Φ) :=
  ⟨fun m => let ⟨u, r, e⟩ := (S.mixed σ).1 ⟨w, m, i⟩; h u r e,
    .trans ⟨fun m => by_contra fun n => T.ordinary.subset ⟨m, σ, n, i⟩, fun m => ⟨σ, m, i⟩⟩ (mem_cm h).symm⟩

theorem near {M} {x x' : F × F} (h : Cong X.conn (T.cm cs 0).mixedᶜ M x x') :
    Zeta.Near (ov F (T.cm cs 0).conn)ᶜ M x.1 x'.1 ∧ Zeta.Near (ov F (X.conn \ (T.cm cs 0).mixed)) M x.2 x'.2 := by
  rw [S.conn]
  exact ⟨fun v m => by simpa only [sl, if_neg (not_or.1 m).1] using h v (not_or.1 m).2, fun v m => by simpa only [sl, if_pos m.1] using h v m.2⟩

theorem bdd {f : F × F → ℂ_[p]} {Et} (h : IsCts (ov F (T.cm cs 0).conn) (ov F (X.conn \ (T.cm cs 0).mixed)) Et f) : Bdd X.conn (T.cm cs 0).mixedᶜ f := by
  refine h.supp.imp fun M h => ⟨h.1.ne', fun z n v m => ?_⟩
  obtain ⟨a, -, b⟩ := h.2 z.1 z.2 n
  unfold sl; split_ifs with q
  · simpa [b v ⟨q, m⟩] using HeckeSeries₂.val_nat v M
  · simpa using a v fun h => (S.conn.le h).elim q m

theorem schwartz {Ψ : ∀ i, K i → ℂ_[p]} {g : F × F → ℂ} (sch : ∀ i, Rec.IsSchwartz (Ψ i)) (h : ∀ x, X.ι (g x) = ∏ i, Ψ i (j i (if side i then x.2 else x.1))) :
    Bdd X.conn (T.cm cs 0).mixed g ∧ ∃ M ≠ 0, ∀ z z', Cong X.conn (T.cm cs 0).mixed M z z' → g z = g z' := by
  choose δ δ0 hδ using fun i => Rec.LF.isSchwartz_uniformly_locally_constant (sch i)
  choose C hC using fun i => (sch i).2.isBounded.exists_norm_le
  have lim (i) := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : K i))
    (by rw [← map_natCast (algebraMap ℚ_[p] (K i)), norm_algebraMap']; exact Padic.norm_p_lt_one)).norm
  obtain ⟨t, ht⟩ := (eventually_all.2 fun i => ((lim i).eventually_lt_const (norm_zero.trans_lt (δ0 i))).and
    (((lim i).mul_const (C i)).eventually_le_const (u := 1) (by simp))).exists
  refine ⟨⟨p ^ t, NeZero.ne _, fun z n v m => ?_⟩, p ^ t, NeZero.ne _, fun z z' cg => X.ι.injective ?_⟩
  · obtain ⟨i, s, le⟩ := S.leg v m
    rw [← map_ne_zero X.ι, h, Finset.prod_ne_zero_iff] at n
    rw [← map_one (v.valuation F), ← le, map_one, norm_one, map_mul, map_natCast, Nat.cast_pow, sl, if_congr (show v.under (𝓞 k) ∈ X.conn ↔ _ from s) rfl rfl]
    exact (norm_mul_le_of_le le_rfl (hC i _ (subset_closure (n i (Finset.mem_univ i))))).trans (ht i).2
  rw [h, h]
  refine Finset.prod_congr rfl fun i _ => hδ i _ _ (lt_of_le_of_lt ?_ (ht i).1)
  obtain ⟨v, m, s, le⟩ := S.place i
  simpa only [sl, show v.under (𝓞 k) ∈ X.conn ↔ _ from s, map_sub, Nat.cast_pow, map_pow, map_natCast] using (le _ _).2 (cg v m)

theorem poly_eq (e : (F →+* ℂ) → ℕ) (Y : n → _ → ℂ_[p]) :
    poly β (T.cm cs 0) X.ι (fun τ => if ∃ u r, res k τ = T.τ u r then e τ else 0) (fun i σ => Y i σ * boxScalingFactor (T.cm cs 0) σ) = ∏ i, ∏ τ, let σ := res k (cx i τ)
      if σ ∈ (T.cm cs 0).Φ then (∑ q, τ (j i (β.traceDual q)) * Y q σ / padicEmb X.ι σ (cs.b 0).val) ^ e (cx i τ)
      else (∑ q, τ (j i (β q)) * Y q σ * padicEmb X.ι σ (cs.b 0).val) ^ e (cx i τ) := by
  rw [← Fintype.prod_sigma']
  refine (Fintype.prod_of_injective _ S.inj _ _ (fun τ n => ?_) fun ⟨i, τ⟩ => ?_).symm <;> dsimp only [Sigma.uncurry]
  · rw [if_neg fun ⟨u, h⟩ => let ⟨i, σ, _, q⟩ := (S.onto τ u).1 h; n ⟨⟨i, σ⟩, q⟩, pow_zero]
  rw [if_pos (c := ∃ u r, res k (cx i τ) = T.τ u r) ⟨_, (S.onto _ _).2 ⟨i, τ, rfl, rfl⟩⟩, boxScalingFactor, ← Katz.padicEmb_eq_padicEmbHom]
  split_ifs <;> simp only [S.hcx, div_eq_mul_inv, mul_assoc] <;> rfl

include β in
theorem per_zero : (T.cm cs 0).per (n := n) 0 =
    (∏ σ ∈ (T.cm cs 0).Φ, padicEmb X.ι σ (cs.b 0).val ^ Fintype.card n) / ∏ s, (T.cm cs 0).Ω ⟨_, S.mem s⟩ := by
  rw [← Finset.prod_fiberwise' .univ _ (T.cm cs 0).Ω, ← (T.cm cs 0).Φ.prod_coe_sort, ← Finset.prod_div_distrib, CMTypeData.per, Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun σ _ => ?_
  obtain ⟨i⟩ := β.index_nonempty
  have t := Algebra.trace_algebraMap_of_basis β 1
  have := congrFun₂ (gram S.mem S.bij (1 : n → F) 1) (i, σ) (i, σ)
  simp at t
  simp +contextual [Matrix.mul_apply, EmbeddingMatrix₃, t] at this
  simp [Subtype.ext_iff, this]; rfl

theorem cocycle (hT : FlipCocycle T L cs) : ∃ (sg : ℤˣ) (U : Set (n → Af k)) (ν : List (𝓞 F)ˣ → (n × Bool → P.Phase.IntAwayPrime p) → Z.K.AdelicDistribution k p n),
    (∀ s α, Z.K.IsDist (ν s α)) ∧ (∀ᶠ m : ℕ in big, ∀ z : F × F,
      (∀ v ∈ ov F {w₁}, v.valuation F z.1 = 1) ∧ (∀ v ∈ ov F (X.conn \ (T.cm cs 0).mixed), v.valuation F z.2 = 1) →
        box (T.cm cs 0).mixedᶜ (cd β (T.cm cs 0).b X.conn z) (m : k) ⊆ U) ∧
    (∀ x m, box .univ x m ⊆ U → 0 ∉ box X.conn x m ∧ 0 ∉ box X.connᶜ x m) ∧
    ∀ H : (𝓞 F)ˣ → _, IsMetric ((T.cm cs 0).gl.comp (rho β)) H → ∃ C, Z.K.IsCochain ((T.cm cs 0).gl.comp (rho β)) C ∧
      ∀ x (m : ℕ), m ≠ 0 → box .univ x (m : k) ⊆ U → ∀ s, T.IsDen s x → ∀ e v, (sg : ℤ) * T.value L cs (ν (.ofFn v)) 0 s x m e =
        (T.cm cs 0).per e * (T.cm cs 0).kron H C v ((T.cm cs 0).frac (Z.K.schwartz X.conn x m) e) := by
  obtain ⟨Z, Z0, Zs, hZ⟩ := exists_open β (T.cm cs 0).b⁻¹ w₁
  obtain ⟨Y, Y0, Ys, hY⟩ := exists_open β.traceDual (T.cm cs 0).b w₂
  simp only [dual_mul, transpose_map, mulVec_transpose] at Ys
  have bd : ∃ D : ℕ, D ≠ 0 ∧ ∀ (γ : (𝓞 F)ˣ) i j, IsIntegral ℤ (D * Algebra.leftMulMatrix β γ i j) := by
    refine (big_ne.and ((eventually_all.2 fun i => eventually_all.2 fun j => big_int (β j * β.traceDual i)).mono fun D h γ i j => ?_)).exists
    obtain ⟨y, e⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F _ fun v => (map_mul ..).trans_le (h i j v)
    have r (x) : β.repr x i = Algebra.trace k F (x * β.traceDual i) := by simpa using β.traceDual.traceDual_repr_apply x i
    rw [Algebra.leftMulMatrix_eq_repr_mul, r, ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, mul_assoc, mul_left_comm, ← e]
    exact Algebra.isIntegral_trace (γ.1 * y).2
  let G : Config k n :=
    { Γ := (𝓞 F)ˣ, ρ := rho β, bounded := bd, w₁, Z, Z_smul := Zs, Z_zero := Z0, w₂, Y, Y_smul := Ys, Y_zero := Y0, V := (𝓞 F)ˣ
      free := fun _ _ => mul_eq_right.1, E := fun _ => ⊥, E_smul := by simp
      E_miss := fun _ x h => (Function.ne_iff.1 (ne_of_mem_of_not_mem h Z0)).elim fun i q =>
        ⟨Pi.single i 1, by simp, by simpa only [dotProduct, Pi.single_apply, apply_ite (algebraMap k _), map_one, map_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply] using q⟩ }
  have supp (y) : y ∈ G.supp ↔ (fun i => Ad.ev w₁ (y i)) ∈ Z ∧ (fun i => Ad.ev w₂ (y i)) ∈ Y := .rfl
  obtain ⟨sg, h⟩ := hT n
  obtain ⟨ν, dist, -, h⟩ := h G ⟨S.h₁, fun σ n i => S.h₂.2 ⟨S.conn.ge (.inl S.h₂.1), σ, n, i⟩, (ne_of_mem_of_not_mem S.h₂.1 S.off.1).symm⟩
  refine ⟨sg 0, G.supp, ν, dist, ?_, fun x m sub => ?_, fun H m => (h 0 H m).imp fun C => .imp_right fun h x m a b s c e v => ?_⟩
  · filter_upwards [hZ, hY] with m a b z u y mem
    rw [mem_box] at mem
    rw [supp]
    exact ⟨a _ u.1 _ (by simpa only [ev_mixedCoordinates, if_neg S.off.1] using mem _ S.off.2),
      b _ (fun v (e : _ = _) => u.2 v (Set.mem_preimage.2 (Set.mem_of_eq_of_mem e S.h₂))) _ (by simpa only [ev_mixedCoordinates, if_pos S.h₂.1] using mem _ S.h₂.2)⟩
  · have key {P} (h : 0 ∈ box P x m) := (supp _).1 (sub (Ad.glue_mem.2 ⟨h, Ad.mem_box_self x m⟩))
    exact ⟨fun h => Y0 (by simpa [Ad.ev_idem, S.h₂.1, ← Pi.zero_def] using (key h).2), fun h => Z0 (by simpa [Ad.ev_idem, S.off.1, ← Pi.zero_def] using (key h).1)⟩
  · have := h x m a b s c e v
    rwa [S.c_id, Units.smul_def, zsmul_eq_mul, Set.insert_eq_of_mem (a := G.w₂) S.h₂.1] at this

end Setup

set_option maxHeartbeats 1200000 in
open Classical in
theorem Setup.exists_class (S : Setup T cs K j side cx Φ w₁ w₂) (hT : FlipCocycle T L cs) (z : P.Roots p) :
    ∃ (m : ι → ℕ) (G : ∀ i, Rec.Cover p (K i) (Fin (m i))) (s : ∀ i, Fin (m i) → PadicHodge.Γ p) (v : ∀ i, (G i).X)
      (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] E) (u : ℂ_[p]) (c : ∀ i, Rec.Emb p (K i) → ℂ_[p])
      (μ : (∀ i, Rec.Pole p (Fin (m i))) → (F × F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]),
    (∀ i, (G i).IsBase (Rec.emb (K i) ∘ s i) (v i)) ∧
    (∀ i, ∃ r b r₀, (G i).IsInd f₀ r b ∧ ∀ τ, τ ∈ Set.range (Rec.emb (K i) ∘ s i) ↔ r τ ≡ r₀ [MOD f₀]) ∧
    (∀ i τ, τ ∈ Set.range (Rec.emb (K i) ∘ s i) ↔ res k (cx i τ) = T.τ (side i) 0) ∧ ‖u‖ = 1 ∧ (∀ i τ, ‖c i τ‖ = 1) ∧
    ∀ f, IsCts (ov F (T.cm cs 0).conn) (ov F (X.conn \ (T.cm cs 0).mixed)) (ov F {w₁}) f →
      (∀ a, (∀ r : ℝ, (∀ x, ‖f x‖ ≤ r) → ‖μ a f‖ ≤ r) ∧ ((∀ x, f x ∈ Rec.CompletedUnramifiedIntegers p E) → μ a f ∈ Rec.CompletedUnramifiedIntegers p E)) ∧
      ∀ (e : (F →+* ℂ) → ℕ) (Ψ : ∀ i, K i → ℂ_[p]) (l : ∀ i, Rec.Emb p (K i) → ℤ) (γ : F) (g₁ g₂ : F × F → ℂ),
        (∀ i, Rec.IsSchwartz (Ψ i)) → (∀ i τ, 1 ≤ l i τ ↔ τ ∈ Set.range (Rec.emb (K i) ∘ s i)) →
        (∀ i τ, e (cx i τ) = (l i τ - 1).toNat + (-l i τ).toNat) → (∀ v ∈ ov F {w₁}, v.valuation F γ = 1) →
        (∀ x, X.ι (g₁ x) = ∏ i, Ψ i (j i (if side i then x.2 else x.1))) →
        (∀ x, f x = X.ι (g₂ x * ∏ τ with ∀ u r, res k τ ≠ T.τ u r, τ (if res k τ ∈ X.Φ then x.2 else x.1) ^ e τ)) →
        (∀ x, g₂ x ≠ 0 → f x ≠ 0) →
        (∃ M > 0, ∀ x x' : F × F, Zeta.Near (ov F (T.cm cs 0).conn)ᶜ M x.1 x'.1 →
          Zeta.Near (ov F (X.conn \ (T.cm cs 0).mixed)) M x.2 x'.2 → g₂ x = g₂ x') →
        (∀ x, (g₁ * g₂) x ≠ 0 → ∀ v ∈ ov F X.conn, v.valuation F (γ * x.2) = 1) →
        ∀ φ : F × UnitsAt (ov F X.conn) → ℂ, (∀ x, φ x = (g₁ * g₂) (γ * x.1, (γ * x.2.1)⁻¹)) → IsTest _ ∅ 0 φ →
        let e' := fun s => e (ComplexEmbedding.conjugate (Φ s))
        (∀ a : UnitsAt (ov F X.conn), a.1 ∈ UnitsAt .univ → invMon Φ (e ∘ Φ) e' a.1 • pull a φ = φ) →
        ∃ y, IsHecke _ Φ (e ∘ Φ) e' φ y ∧
          (∏ i, ∏ τ, c i τ ^ l i τ) * pair (μ · f) (fun i => (G i).bracket z (Rec.emb (K i) ∘ s i) (v i) (Ψ i) (l i)) =
            u * X.ι (nrm (ov F X.conn) γ * invMon Φ (e ∘ Φ) e' γ * y) * ∏ s, (e (Φ s)).factorial / (T.cm cs 0).Ω ⟨_, S.mem s⟩ ^ (e (Φ s) + 1) *
              (X.ι (2 * Real.pi * Complex.I) / (T.cm cs 0).Ω ⟨_, S.mem s⟩) ^ e' s := by
  obtain ⟨n, _, _, ⟨β⟩⟩ : ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n), Nonempty (Module.Basis n k F) := ⟨_, inferInstance, inferInstance, ⟨Module.finBasis k F⟩⟩
  obtain rfl : d = dim k n := by
    have := X.isCM
    have e := Fintype.card_of_bijective S.bij
    rw [Embeddings.card, ← Module.finrank_mul_finrank ℚ k F, Module.finrank_eq_card_basis β, IsTotallyComplex.finrank k, Fintype.card_sum, Fintype.card_fin] at e
    rw [dim, IsTotallyComplex.finrank k, Nat.mul_div_cancel_left _ two_pos]; linarith
  obtain ⟨m, G, s, v, E, fd, R, δ, c, base, ind, rng, hR, c1, hδ, dict⟩ := exists_testVector_fractions T L cs β K j side cx z S.hcx S.inj S.onto
  obtain ⟨sg, U, ν, dist, inU, miss, coc⟩ := S.cocycle β hT
  obtain ⟨κ₀, hκ, ft⟩ := exists_haar β (T.cm cs 0).b X T.ordinary
  obtain ⟨w, hw⟩ := exists_over F w₁
  have w_off : w.under (𝓞 k) ∉ X.conn ∧ w.under (𝓞 k) ∉ (T.cm cs 0).mixed := hw ▸ S.off
  obtain ⟨A, M, sx, cut, M0, per, cyc⟩ := kronecker_cycle_eq β S.mem S.bij ((T.cm cs 0).ord n) S.finite
    ⟨_, Set.mem_preimage.2 (Set.mem_of_eq_of_mem (exists_over F w₂).choose_spec S.h₂.1)⟩ (w := w) w_off.1
  have u1 := norm_const β hδ hκ (det_sq β S.mem S.bij ((T.cm cs 0).ord n)) sg
  generalize ((EmbeddingMatrix₃ (T.cm cs 0) Φ β).submatrix id ((T.cm cs 0).ord n)).det = Δ at u1 cyc
  obtain ⟨Ex, hE⟩ := exists_ext β (T.cm cs 0).b X.conn (T.cm cs 0).mixedᶜ ℂ_[p]
  obtain ⟨Ea, hEa⟩ : ∃ Ea : Fin A → (F × F → ℂ_[p]) →ₗ[ℂ_[p]] _, ∀ a f, Ex (fun x => cut a x.1 * f x) = Ea a f :=
    ⟨fun a => Ex ∘ₗ LinearMap.mulLeft ℂ_[p] fun x : F × F => (cut a x.1 : ℂ_[p]), fun _ _ => rfl⟩
  choose ℓ hℓ using fun a => exists_row (hR a).1
  refine ⟨m, G, s, v, E, fd, _, c, fun b => ℓ b ∘ₗ .pi fun α => ∑ a, ν (.ofFn (sx a)) α ∘ₗ Ea a, base, ind, rng, u1, c1, fun f hf => ?_⟩
  have cg {N x x'} (h : Cong X.conn (T.cm cs 0).mixedᶜ (M * N) x x') := And.intro
    (fun a => per a x.1 x'.1 (by rintro _ rfl; simpa only [sl, w_off.1, if_false] using (h _ w_off.2).trans (HeckeSeries₂.val_dvd _ (dvd_mul_right M N))))
    (S.near (M := N) (x := x) (x' := x') fun v m => (h v m).trans (HeckeSeries₂.val_dvd _ (dvd_mul_left N M)))
  replace hE (a) := hE (fun x => cut a x.1 * f x) ((S.bdd hf).mono fun _ => right_ne_zero_of_mul) fun ε pos => by
    obtain ⟨N, N0, h⟩ := hf.cont ε pos
    refine ⟨M * N, by positivity, fun x x' q => ?_⟩
    rw [(cg q).1, ← mul_sub, ← one_mul ε]
    exact norm_mul_le_of_le (IsUltrametricDist.norm_intCast_le_one _ _) (h _ _ _ _ (cg q).2.1 (cg q).2.2)
  simp only [hEa, compl_compl] at hE
  have bd (t g) (h : Continuous g ∧ HasCompactSupport g) : ∃ C, ∀ α, ‖ν t α g‖ ≤ C :=
    (h.2.exists_bound_of_continuous h.1).imp fun C k α => (dist t α).bound g h.1 h.2 C k
  have bda (a) := bd (.ofFn (sx a)) _ ⟨(hE a).1, (hE a).2.1⟩
  have val (b) : (ℓ b ∘ₗ .pi fun α => ∑ a, ν (.ofFn (sx a)) α ∘ₗ Ea a) f = ∑' α, R b α * ∑ a, 1 * ν (.ofFn (sx a)) α (Ea a f) := by
    choose C h using bda
    rw [← hℓ _ _ ⟨_, fun α => norm_sum_le_of_le _ fun a _ => norm_mul_le_of_le le_rfl (h a α)⟩]
    exact congrArg (ℓ b) (funext fun α => by simp)
  simp only [val]
  refine ⟨fun b => ?_, fun e Ψ l γ g₁ g₂ sch crit he γ1 hg₁ hg₂ supp per₂ unit φ hφ test inv => ?_⟩
  · simp only [one_mul]
    refine ⟨fun r h => ?_, fun h => ?_⟩
    · have r0 := (norm_nonneg _).trans (h 0)
      exact norm_row (fun α => ((hR b).2 α).2) r0 fun α => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0 fun a _ =>
        (dist _ α).bound _ (hE a).1 (hE a).2.1 r ((hE a).2.2.2 {x | ‖x‖ ≤ r} (isClosed_le continuous_norm continuous_const) (by simpa using r0)
          fun x => (norm_mul_le_of_le (IsUltrametricDist.norm_intCast_le_one _ _) (h x)).trans_eq (one_mul r))
    · have cl := Rec.IsRingOfIntegersOfClosed.closed (R := Rec.CompletedUnramifiedIntegers p E)
      exact tsum_mem cl fun α => mul_mem ((hR b).2 α) (sum_mem fun a _ =>
        dist_mem (dist _ α) cl (witt_le E) (hE a).1 (hE a).2.1 ((hE a).2.2.2 _ cl (Rec.CompletedUnramifiedIntegers p E).zero_mem fun x => (Rec.CompletedUnramifiedIntegers p E).mul_mem (intCast_mem _ _) (h x)))
  have γ0 : γ ≠ 0 := (Valuation.ne_zero_iff _).1 (ne_zero_of_eq_one (γ1 w hw))
  obtain ⟨Bc, hB, coc⟩ := coc _ (isMetric β S.mem S.bij γ0)
  have un (x : F × F) (h : g₂ x ≠ 0) := (hf.supp.choose_spec.2 x.1 x.2 (supp x h)).2
  obtain ⟨y, hy, sum⟩ := cyc γ Bc e φ (γ1 w hw) hB test
    (fun x h => by rw [hφ] at h; simpa [γ1 w hw] using (un _ (right_ne_zero_of_mul h)).1 w hw) inv
  refine ⟨y, hy, ?_⟩
  replace dict := dict Ψ l sch crit
  generalize (fun i => (G i).bracket z (Rec.emb (K i) ∘ s i) (v i) (Ψ i) (l i)) = br, ∏ i, ∏ τ, c i τ ^ l i τ = C at dict ⊢
  have lin {A : Type} [Fintype A] := pair_lin (A := A) (fun b => (hR b).1) (fun b α => ((hR b).2 α).2) br
  have key (a) : (sg : ℤ) * (δ * C * pair (fun b => ∑' α, R b α * ν (.ofFn (sx a)) α (Ea a f)) br) =
      (T.cm cs 0).per (n := n) 0 * (∏ τ, osc (T.cm cs 0) (res k τ) ^ e τ) * ((T.cm cs 0).ι (κ₀ * nrm (ov F X.conn) γ) *
        kr β Φ ((T.cm cs 0).ord n) γ Bc (sx a) (frF β _ Φ e fun x => cut a x * transform (ov F X.conn) φ (γ⁻¹ * x))) := by
    have := exists_boxes β (T.cm cs 0) (P := X.conn) (e₁ := fun τ => if ∃ u r, res k τ = T.τ u r then e τ else 0)
      (e₂ := fun τ => if ∀ u r, res k τ ≠ T.τ u r then e τ else 0) (g₁ := g₁) (g₂ := fun x => cut a x.1 * g₂ x) (U := U) (f := Ea a f)
      (fun τ h => (S.mixed _).2 (ite_ne_right_iff.1 h).1) (fun τ h => S.unmixed (ite_ne_right_iff.1 h).1)
      (S.schwartz sch hg₁).1 ((S.bdd hf).mono fun x h => supp x (right_ne_zero_of_mul h)) (S.schwartz sch hg₁).2
      (per₂.elim fun N h => ⟨M * N, mul_ne_zero M0.ne' h.1.ne', fun x x' q => by rw [(cg q).1, h.2 x x' (cg q).2.1 (cg q).2.2]⟩)
      (inU.mono fun m h x q => h x (un x (right_ne_zero_of_mul q))) (hE a).1
      (fun x => by
        rw [(hE a).2.2.1, hg₂, mul_assoc, map_mul (T.cm cs 0).ι, map_intCast, Finset.prod_filter]
        refine if_congr .rfl (congrArg (fun t => _ * X.ι (_ * t)) (Finset.prod_congr rfl fun τ _ => ?_)) rfl
        by_cases h : ∀ u r, res k τ ≠ T.τ u r
        · simp only [if_pos h, mem_cm h]
        · simp only [if_neg h, pow_zero])
      (fun g => (sg : ℤ) * (δ * C * pair (fun b => ∑' α, R b α * ν (.ofFn (sx a)) α g) br))
      (fun x m ex => kr β Φ ((T.cm cs 0).ord n) γ Bc (sx a) ((T.cm cs 0).frac (Z.K.schwartz X.conn x m) ex))
      (fun I _ t g h => by
        simp only [map_sum, map_smul, smul_eq_mul]
        rw [lin t fun q => bd _ _ (h q)]; simp only [Finset.mul_sum, mul_left_comm _ (t _)])
      fun I I' _ _ t t' x ex m g m0 ct sub dec same pol => by
        obtain ⟨r, den⟩ := exists_den T x
        obtain ⟨D, hD⟩ := bd (.ofFn (sx a)) g ct
        rw [← dict I I' t t' x ex m r m0 den (fun y => by simp only [mul_assoc]; exact (dec (y, y)).trans ((hg₁ _).trans (by simp only [ite_self])))
          (fun Y => (pol Y).trans ((S.poly_eq β e Y).trans (by simp only [he]))) _ g D same hD]
        simp only [Finset.mul_sum, mul_left_comm ((sg : ℤ) : ℂ_[p]), coc _ m m0 (sub _) r (den _)]; rfl
    rw [show ((fun τ => if ∃ u r, res k τ = T.τ u r then e τ else 0) + fun τ => if ∀ u r, res k τ ≠ T.τ u r then e τ else 0) = e from
      funext fun τ => by simp only [Pi.add_apply, ne_eq, ← not_exists]; split_ifs <;> simp] at this
    obtain ⟨I, I', _, _, t, t', x, ex, m, m0, sub, dec, pol, eq⟩ := this
    refine eq.trans (congrArg _ (kronecker_sum_frac β S.mem S.bij _ γ0 _ _ m0 (fun q => miss _ _ (sub q)) ((mul_left_surjective₀ γ0).forall.2 fun l => ?_) pol))
    rw [ft I t x m γ _ m0 γ0 dec fun x h => unit x (mul_ne_zero (left_ne_zero_of_mul h) (right_ne_zero_of_mul (right_ne_zero_of_mul h)))]
    simp only [inv_mul_cancel_left₀ γ0, transform, hφ, Pi.mul_apply, mul_left_comm (g₁ _) (Int.cast _), mul_assoc, HeckeSeries₂.mean_const_mul]; ring
  replace key := Finset.sum_congr (s₁ := .univ) rfl fun a _ => key a
  have ne : ((sg : ℤ) : ℂ_[p]) * δ ≠ 0 := fun h => by simp [h] at u1
  rw [lin _ bda, mul_assoc, div_mul_eq_mul_div, eq_div_iff ne]
  simp only [← Finset.mul_sum, sum] at key
  have cj (s) : res k (ComplexEmbedding.conjugate (Φ s)) = ComplexEmbedding.conjugate (res k (Φ s)) := rfl
  rw [← S.bij.prod_comp, Fintype.prod_sum_type] at key
  simp only [Sum.elim_inl, Sum.elim_inr, cj] at key
  simp only [osc, (T.cm cs 0).type, S.mem, not_true, ↓reduceDIte, conj_conj, show (T.cm cs 0).ι = X.ι from rfl, map_mul, map_prod, map_natCast, one_mul,
    div_eq_mul_inv, pow_succ, mul_inv, inv_pow, Finset.prod_mul_distrib, Finset.prod_inv_distrib, S.per_zero β] at key ⊢
  linear_combination key

end ArtinSoluble.C.Zeta.Flip.ThetaClass
