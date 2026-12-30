import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.RatioDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Analytic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.AnalyticCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundaryValues
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Chars
open Blk (H twist IsSec Off Frame Conj ofChar Weil)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G G' I : Type} [CommGroup G] [TopologicalSpace G] [CommGroup G'] [TopologicalSpace G']
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {β : Blocks N A K} {loc : ∀ v, (K v)ˣ →ₜ* G} {E : Edge p G} {Z Z' : Set (Chars G C)} {f f' Θ Θ' : Chars G C → A}

namespace ArtinFormalismRatio
section
variable {K : PField p} [FiniteDimensional ℚ_[p] K] (η : Kˣ →ₜ* Aˣ) (φ : Kˣ →ₜ* G) (χ ψ : Chars G C) (σ : Emb p K)

theorem twist_mul : twist η φ (χ * ψ) = twist (twist η φ χ) φ ψ := by ext u; simp [mul_assoc]
theorem twist_one : twist η φ (1 : Chars G C) = η := by ext u; simp

theorem wt_twist : wt (twist η φ χ) σ = wt η σ + algebraMap C A (wt (χ.comp φ) σ) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) A
  rw [twist, wt_mul]
  exact congrArg _ (wt_map (χ.comp φ) (algebraMap C A) (continuous_algebraMap C A) (fun a => (IsScalarTower.algebraMap_apply _ _ _ a).symm) (fun _ => rfl) σ)

theorem wt_mul_comp : wt ((χ * ψ).comp φ) σ = wt (χ.comp φ) σ + wt (ψ.comp φ) σ := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  rw [← wt_mul]; rfl

variable {χ} in
theorem wt_fin (h : IsOfFinOrder χ) : wt (χ.comp φ) σ = 0 :=
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  wt_of_finOrder _ ((pull φ).isOfFinOrder h) σ

variable (C) in
include C in
theorem norm_tOf (h : ∀ σ : Emb p K, ∃ k : ℤ, wt η σ = k) : ‖Blk.tOf η‖ < 1 := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) A
  have := LocalCharacterWeights.ultra p K
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  choose w hw using h
  let u : Kˣ := .mk0 (p + 1) (Nat.cast_add_one_ne_zero p)
  have lim : Tendsto (fun k : ℕ => u ^ p ^ k) atTop (𝓝 1) := by
    rw [Units.isEmbedding_val₀.tendsto_nhds_iff, Metric.nhds_basis_closedBall.tendsto_right_iff]
    refine fun ε hε => (Pow.eventually_pow p K (Pow.inv_p_lt p) hε).mono fun k h => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact h u (by rw [Units.val_mk0, add_sub_cancel_right, Pow.norm_p p K])
  obtain ⟨k, e, lt⟩ := (lim.eventually (((wt_eq_int_iff η w).1 hw).and ((LocalCharacterWeights.tendsto_val η).eventually (Metric.ball_mem_nhds 1 one_pos)))).exists
  rw [IsScalarTower.algebraMap_apply _ C A] at e
  generalize algebraMap (PadicAlgCl p) C _ = c at e
  rw [map_pow, Units.val_pow_eq_pow_val] at e lt
  obtain ⟨r, n, hr⟩ := AnalyticCoordinates.exists_res C A
  have ec : r (η u) ^ p ^ k = c := by simpa using congrArg r e
  have unit (a) (h : r a ≠ 0) : IsUnit a := by
    simpa using IsNilpotent.isUnit_add_right_of_commute (IsNilpotent.neg ⟨n, hr a⟩) (h.isUnit.map (algebraMap C A)) (.all _ _)
  have key := geom_sum₂_mul (η u : A) (algebraMap C A (r (η u))) (p ^ k)
  rw [e, ← map_pow, ec, sub_self, (unit _ _).mul_right_eq_zero, sub_eq_zero] at key
  · have nm (c : C) : ‖algebraMap C A c - 1‖ = ‖c - 1‖ := by simpa using norm_algebraMap' A (c - 1)
    change ‖(η u : A) - 1‖ < 1
    rw [key, nm]
    rw [e, dist_eq_norm, nm, ← ec] at lt
    exact Pow.lt_of_pow p lt
  · simp only [map_sum, map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, geom_sum₂_self]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) (pow_ne_zero _ ((η u).isUnit.map r).ne_zero)

variable (K) in
def enumEquiv [HasQuad K] (t) : Fin (half K) ≃ cmType K t :=
  .ofBijective (fun j => ⟨enum K t j, by simp [cmType, (enum_bijective K).2]⟩) ⟨fun i j e =>
    congrArg Prod.snd (@(enum_bijective K).1.1 (t, i) (t, j) (congrArg Subtype.val e)), fun ⟨σ, h⟩ => by
      obtain ⟨⟨t', j⟩, rfl⟩ := (enum_bijective K).1.2 σ
      obtain rfl : t' = t := by simpa [cmType, (enum_bijective K).2] using h
      exact ⟨j, rfl⟩⟩
end

theorem alt_det {R ι : Type} [CommRing R] [Fintype ι] {n : ι → ℕ} (z : MultilinearMap R (fun a : Σ v, Fin N × Fin (n v) => Fin (n a.1) → R) R)
    (alt : ∀ (x : ∀ a : Σ v, Fin N × Fin (n v), Fin (n a.1) → R) v i j j', j ≠ j' → x ⟨v, i, j⟩ = x ⟨v, i, j'⟩ → z x = 0)
    (M : ∀ b : ι × Fin N, Fin (n b.1) → Fin (n b.1) → R) :
    z (fun a => M (a.1, a.2.1) a.2.2) = (∏ b, (Matrix.of (M b)).det) * z fun a => Pi.single a.2.2 1 := by
  classical
  let Φ (M : ∀ b : ι × Fin N, Fin (n b.1) → Fin (n b.1) → R) := z fun a => M (a.1, a.2.1) a.2.2
  have one (M b m) : Φ (Function.update M b m) = (Matrix.of m).det * Φ (Function.update M b fun j => Pi.single j 1) := by
    have up (_ : DecidableEq (Fin (n b.1))) (m j r) : Φ (Function.update M b (Function.update m j r)) =
        z (Function.update (fun a : Σ v, Fin N × Fin (n v) => Function.update M b m (a.1, a.2.1) a.2.2) ⟨b.1, b.2, j⟩ r) := by
      refine congrArg z (funext fun ⟨v, i, k⟩ => ?_)
      by_cases e : (v, i) = b
      · subst e
        by_cases e : k = j
        · subst e; simp
        · simp [e]
      · rw [Function.update_of_ne e, Function.update_of_ne fun h => e (by cases h; rfl), Function.update_of_ne e]
    let f : (Fin (n b.1) → R) [⋀^Fin (n b.1)]→ₗ[R] R :=
      { toFun m := Φ (Function.update M b m)
        map_update_add' m j x y := by simp only [up]; exact z.map_update_add ..
        map_update_smul' m j x y := by simp only [up]; exact z.map_update_smul ..
        map_eq_zero_of_eq' m j j' e ne := alt _ b.1 b.2 j j' ne (by simpa using e) }
    have := DFunLike.congr_fun (f.eq_smul_basis_det (Pi.basisFun R _)) m
    rw [AlternatingMap.smul_apply, Pi.basisFun_det_apply, smul_eq_mul, mul_comm, funext (Pi.basisFun_apply R _)] at this
    exact this
  have all (s : Finset (ι × Fin N)) : Φ (s.piecewise M fun _ j => Pi.single j 1) = (∏ b ∈ s, (Matrix.of (M b)).det) * Φ fun _ j => Pi.single j 1 := by
    induction s using Finset.induction with
    | empty => simp
    | insert b s h ih => rw [Finset.piecewise_insert, one, Finset.prod_insert h, mul_assoc, ← ih, Function.update_eq_self_iff.2 (by simp [h])]
  simpa using all .univ

theorem map_sum_smul {δ : Blocks N A K} {z : Multi δ} (alt : Alt z) {x y : Position δ}
    (M : ∀ v, Fin N → Matrix (Fin (half (K v))) (Fin (half (K v))) A) (e : ∀ v i j, y ⟨v, i, j⟩ = ∑ k, M v i j k • (x ⟨v, i, k⟩ : H (δ v i))) :
    z y = (∏ v, ∏ i, (M v i).det) * z x := by
  have := alt_det (n := fun v => half (K v)) (z.compLinearMap fun a => Fintype.linearCombination (M := H (δ a.1 a.2.1)) A fun k => x ⟨a.1, a.2.1, k⟩)
    (fun m v i j j' ne e => alt _ v i j j' ne (by dsimp only; rw [e])) fun b => M b.1 b.2
  simp only [MultilinearMap.compLinearMap_apply, Fintype.linearCombination_apply_single, one_smul, Fintype.prod_prod_type] at this
  exact (congrArg z (funext fun a => e a.1 a.2.1 a.2.2)).trans this

theorem high_mono {K : PField p} [FiniteDimensional ℚ_[p] K] {χ : Chars Kˣ C} {k l} (h : High l χ) (le : k ≤ l) : High k χ :=
  fun σ => (h σ).imp fun _ h => ⟨le.trans_lt h.1, h.2⟩
end ArtinFormalismRatio
open ArtinFormalismRatio

theorem EdgeOf.mem (h : EdgeOf E loc) {v} {u : (K v)ˣ} (hu : ‖(u : K v)‖ = 1) : loc v u ∈ E.D := h.D_eq ▸ Subgroup.subset_closure ⟨v, u, hu, rfl⟩

theorem IsMult.of_near {s : Chars G C → A} (hs : SeesOnly E.D s) (h : ∀ᶠ χ in E.near C, f χ = s χ * Θ χ) : IsMult E loc f Θ := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  refine ⟨0, 1, fun _ => one_mem _, fun ζ => (E.far_of_near ζ (E.eventually_mul_ball h one_pos)).mono ?_⟩
  rintro n δ - h _ rfl -
  exact ⟨s (E.θ ζ n * δ), fun ψ hψ => by simp [h ψ (mem_ball_of_eq_one le_rfl hψ), hs _ ψ hψ]⟩

theorem IsMult.refl (f : Chars G C → A) : IsMult E loc f f := .of_near (s := 1) (fun _ _ _ => rfl) (by simp)

theorem IsMult.two {F T : Chars G C → A} (h : IsMult E loc f Θ) (k : IsMult E loc f' Θ')
    (e : ∀ χ a b, f χ = a * Θ χ → f' χ = b * Θ' χ → F χ = a * b * T χ) : IsMult E loc F T := by
  obtain ⟨m, g, hg, h⟩ := h
  obtain ⟨m', g', hg', k⟩ := k
  refine ⟨m + m', g * g', fun n => mul_mem (hg n) (hg' n), fun ζ => ((h ζ).and (k ζ)).mono fun n δ _ ⟨h, k⟩ χ hχ hi => ?_⟩
  obtain ⟨c, h⟩ := h χ hχ fun v => high_mono (hi v) (by omega)
  obtain ⟨d, k⟩ := k χ hχ fun v => high_mono (hi v) (by omega)
  exact ⟨c * d, fun ψ hψ => by rw [e _ _ _ (h ψ hψ) (k ψ hψ), smul_mul_smul_comm, Pi.mul_apply, map_mul, Units.val_mul]⟩

theorem IsMult.trans (h : IsMult E loc f f') (k : IsMult E loc f' Θ) : IsMult E loc f Θ := h.two k fun _ _ _ a b => by rw [a, b, mul_assoc]
theorem IsMult.mul (h : IsMult E loc f Θ) (k : IsMult E loc f' Θ') : IsMult E loc (fun χ => f χ * f' χ) fun χ => Θ χ * Θ' χ :=
  h.two k fun _ _ _ a b => by rw [a, b]; ring

theorem IsMult.prod (s : Finset I) {f Θ : I → Chars G C → A} (h : ∀ i, IsMult E loc (f i) (Θ i)) :
    IsMult E loc (fun χ => ∏ i ∈ s, f i χ) fun χ => ∏ i ∈ s, Θ i χ := by
  induction s using Finset.cons_induction with
  | empty => exact .refl _
  | cons i s _ ih => simpa only [Finset.prod_cons] using (h i).mul ih

theorem IsMult.translate (h : IsMult E loc f Θ) {ξ : Chars G C} (fin : IsOfFinOrder ξ) : IsMult E loc (fun χ => f (χ * ξ)) fun χ => Θ (χ * ξ) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨m, g, hg, h⟩ := h
  refine ⟨m, g, hg, fun ζ => ((h ζ).translate ξ).mono fun n δ _ h χ hχ hi => ?_⟩
  simpa only [mul_right_comm χ ξ] using h (χ * ξ) (by rw [hχ, mul_assoc, mul_comm ξ]) fun v σ => by
    rw [wt_mul_comp, wt_fin _ _ fin, add_zero]; exact hi v σ

theorem IsMult.comp (h : IsMult E loc f Θ) {K' : I → PField p} [∀ v, FiniteDimensional ℚ_[p] (K' v)] {loc' : ∀ v, (K' v)ˣ →ₜ* G'}
    {E' : Edge p G'} {π : G →ₜ* G'} (hD : ∀ d ∈ E.D, π d ∈ E'.D) (hℓ : ∀ g, E'.ℓ (π g) = E.ℓ g)
    (hπ : ∀ w, ∃ (v : I) (j : K' v →ₐ[ℚ_[p]] K w), ∀ u, π (loc w u) = loc' v (Blk.normAlong j u)) :
    IsMult E' loc' (fun χ => f (χ.comp π)) fun χ => Θ (χ.comp π) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨m, g, hg, h⟩ := h
  choose b j hj using hπ
  have le : ⨆ v, (loc v).toMonoidHom.range ≤ (⨆ v, (loc' v).toMonoidHom.range).comap π.toMonoidHom := iSup_le fun w => by
    rintro _ ⟨u, rfl⟩
    exact Subgroup.mem_iSup_of_mem (b w) ⟨_, (hj w u).symm⟩
  refine ⟨m, π ∘ g, fun n => le (hg n), fun ζ => ((h ζ).comp hD).mono fun n δ _ h χ hχ hi => ?_⟩
  obtain ⟨c, h⟩ := h (χ.comp π) (by rw [hχ, ← Edge.θ_comp hℓ]; rfl) fun w σ => by
    rw [wt_norm (χ.comp (loc' (b w))) (j w) ((χ.comp π).comp (loc w)) fun u => congrArg χ (hj w u)]; exact hi _ _
  exact ⟨c, fun ψ hψ => h (ψ.comp π) fun d hd => hψ _ (hD d hd)⟩

theorem Cross.refl (Θ : Chars G C → A) : Cross E Θ Θ := .of_forall fun _ _ _ => rfl

theorem Cross.congr (h : Cross E Θ Θ') (e : ∀ᶠ χ in E.near C, Θ χ = f χ) (e' : ∀ᶠ χ in E.near C, Θ' χ = f' χ) : Cross E f f' := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  filter_upwards [h, e, e', E.eventually_mul_ball (e.and e') one_pos] with χ h e e' k ψ hψ
  obtain ⟨a, b⟩ := k ψ (mem_ball_of_eq_one le_rfl hψ)
  rw [← e, ← e', ← a, ← b, h ψ hψ]

theorem Cross.of_eq [IsFiniteZpModule p G] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] {ι : Λ →+* A} (hι : IsPoint ι)
    {x y : E.𝔸 Λ} (hx : x.IsOver) (hy : y.IsOver) {b} (e : y = E.ofD Λ b * x) : Cross (C := C) E (E.val ι x) (E.val ι y) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  let q : G →ₜ* G ⧸ E.D := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let E₂ : Edge p (G × G ⧸ E.D) := ⟨E.ℓ.comp (.fst _ _), E.D.prod ⊥, .subgroup _ (E.isClosed_D.prod isClosed_singleton), (E.γ, 1), ⟨E.γ_mem, rfl⟩,
    E.ℓ_γ, fun d h => E.norm_le _ h.1⟩
  have h₁ : E.IsHom E₂ (.prod (.id G) 1) := ⟨fun d h => ⟨h, rfl⟩, fun _ _ => .rfl⟩
  have h₂ : E.IsHom E₂ (.prod (.id G) q) := ⟨fun d h => ⟨h, (QuotientGroup.eq_one_iff d).2 h⟩, fun _ _ => .rfl⟩
  have same : Edge.map h₁ (.id Λ) (E.ofD Λ b) = Edge.map h₂ (.id Λ) (E.ofD Λ b) := by
    rw [Edge.ofD, Edge.map_map _ _ h₁ _ (h₁.comp E.isHom_incl), Edge.map_map _ _ h₂ _ (h₂.comp E.isHom_incl)]
    congr 2
    exact ContinuousMonoidHom.ext fun d => Prod.ext rfl ((QuotientGroup.eq_one_iff d.1).2 d.2).symm
  have key : Edge.map h₁ (.id Λ) y * Edge.map h₂ (.id Λ) x = Edge.map h₁ (.id Λ) x * Edge.map h₂ (.id Λ) y := by
    rw [e, map_mul, map_mul, same]; ring
  have val {x y : E.𝔸 Λ} (hx : x.IsOver) (hy : y.IsOver) : ∀ᶠ χ in E₂.near C, E₂.val ι (Edge.map h₁ (.id Λ) x * Edge.map h₂ (.id Λ) y) χ =
      E.val ι x (χ.comp (.prod (.id G) 1)) * E.val ι y (χ.comp (.prod (.id G) q)) := by
    filter_upwards [E₂.val_mul hι (Edge.isOver_map (.id Λ) h₁ hx) (Edge.isOver_map (.id Λ) h₂ hy), E.val_map hι h₁ (.id Λ) hx,
      E.val_map hι h₂ (.id Λ) hy] with χ a b c
    rw [a, b, c, RingHom.comp_id]
  obtain ⟨c, hc⟩ := E₂.eventually_near.1 ((val hy hx).and (val hx hy))
  filter_upwards [E.eventually_nearSet C c] with χ hχ ψ hψ
  obtain ⟨ψ, rfl⟩ := exists_descend (φ := q) QuotientGroup.mk_surjective ψ fun g h => hψ g ((QuotientGroup.eq_one_iff g).1 h)
  let χ₂ : Chars (G × G ⧸ E.D) C := χ.comp (.fst _ _) * ψ.comp (.snd _ _)
  have e₁ (g) : χ₂ (g, 1) = χ g := show χ g * ψ 1 = _ by simp
  have et : E₂.t χ₂ = E.t χ := by rw [Edge.t, Edge.t, ← e₁]
  obtain ⟨a, b⟩ := hc χ₂ ⟨et ▸ hχ.1, by rintro ⟨d, _⟩ ⟨h, rfl : _ = 1⟩ l; rw [et, e₁]; exact hχ.2 d h l⟩
  rw [key, b, show χ₂.comp (.prod (.id G) 1) = χ from ContinuousMonoidHom.ext e₁] at a
  exact a.symm

theorem IsMult.of_blocks [Fintype I] {K' : I → PField p} [∀ v, FiniteDimensional ℚ_[p] (K' v)] [∀ v, HasQuad (K' v)] {δ : Chars G C → Blocks N A K'}
    (z : ∀ χ, Multi (δ χ)) (alt : ∀ χ, Alt (z χ)) {x y : ∀ χ, Position (δ χ)}
    (h : ∀ w i, ∃ (k : ℕ) (v : V) (u : ℕ → (K v)ˣ), ∀ ζ : Roots p C, E.Far fun n d => ∀ χ, χ = E.θ ζ n * d → High k (χ.comp (loc v)) → ∃ c : A,
      ∀ ψ : Chars G C, (∀ d ∈ E.D, ψ d = 1) → ∃ M : Matrix _ _ A, M.det = (ψ (loc v (u n)) : C) • c ∧
        ∀ j, y (χ * ψ) ⟨w, i, j⟩ = ∑ k, M j k • (x (χ * ψ) ⟨w, i, k⟩ : H (δ _ w i))) :
    IsMult E loc (fun χ => z χ (y χ)) fun χ => z χ (x χ) := by
  choose k v u h using h
  obtain ⟨m, hm⟩ := Finite.exists_le (Function.uncurry k)
  refine ⟨m, fun n => ∏ w, ∏ i, loc _ (u w i n), fun n => prod_mem fun w _ => prod_mem fun i _ => Subgroup.mem_iSup_of_mem (v w i) ⟨_, rfl⟩,
    fun ζ => (Edge.Far.all fun w => .all fun i => h w i ζ).mono fun n d _ h χ hχ hi => ?_⟩
  choose c M hM e using fun w i => h w i χ hχ (high_mono (hi _) (hm (w, i)))
  refine ⟨∏ w, ∏ i, c w i, fun ψ hψ => (map_sum_smul (alt _) _ fun w i => e w i ψ hψ).trans ?_⟩
  simp only [hM, Finset.prod_smul, map_prod, Units.coe_prod]

theorem isMult_ePos (hp : p ≠ 2) (fit : EdgeOf E loc) {Fr : ∀ v, Frame (K v)} (Bd : ∀ v, Blk.Bd (Fr v)) (t : Bool)
    (hβ : ∀ v i (σ : Emb p (K v)), ∃ k : ℤ, wt (β v i) σ = k) (z : ∀ χ : Chars G C, Multi (blk β loc χ)) (alt : ∀ χ, Alt (z χ)) :
    IsMult E loc (fun χ => z χ (ePos Fr t _)) fun χ => z χ (hPos Bd t _) := by
  classical
  refine .of_blocks z alt fun v i => ?_
  choose w hw using hβ v i
  obtain ⟨k, hk⟩ := Finite.exists_le fun σ => (w σ).natAbs
  refine ⟨k, v, fun n => Blk.primeUnit₂ ^ (n / 2), fun ζ => ((fit.isLocal v).level hp ζ (β v i) (norm_tOf C _ (hβ v i)) (Bd v).c).mono
    fun n d ev h χ hχ hi => ?_⟩
  obtain ⟨near, lev⟩ := h (blk β loc χ v i) fun u _ => by rw [← hχ, Algebra.smul_def, mul_comm]; rfl
  rw [← Nat.two_mul_div_two_of_even ev] at lev
  obtain ⟨μ, hμ⟩ := (Bd v).exp_eq (t := t) near lev fun σ _ => by
    obtain ⟨m, lt, e⟩ := hi σ
    have := hk σ
    refine ⟨(w σ + m).toNat, by omega, ?_⟩
    rw [blk, wt_twist, hw, e, ← Int.cast_natCast (Int.toNat _), Int.toNat_of_nonneg (by omega)]
    simp
  refine ⟨μ * blk β loc χ v i Blk.primeUnit₂ ^ (n / 2), fun ψ hψ => ?_⟩
  obtain ⟨M, det, e⟩ := hμ (f := .id A) (blk β loc (χ * ψ) v i) continuous_id (fun _ => rfl) fun u hu => by simp [hψ _ (fit.mem hu)]
  refine ⟨M.submatrix (enumEquiv _ t) (enumEquiv _ t), ?_, fun j => (e (enumEquiv _ t j)).trans ((enumEquiv _ t).sum_comp _).symm⟩
  rw [Matrix.det_submatrix_equiv_self, det]
  simp [Algebra.smul_def]; ring

end ArtinSoluble.L.Multivectors
