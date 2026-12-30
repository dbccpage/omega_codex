import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.Tori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeFormExistence
open Filter Topology Function
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Blk.Red
open Chars
variable {p : ℕ} [Fact p.Prime] {C A G V X : Type} [Fintype V]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]

section
variable {Y Y' W W' : Type} [AddCommGroup Y] [Module C Y] [AddCommGroup Y'] [Module C Y'] [NormedAddCommGroup W] [NormedSpace C W]
  [NormedAddCommGroup W'] [NormedSpace C W'] {U : Set (Chars G C)}

inductive Pol (U : Set (Chars G C)) : (Chars G C → Y → W) → Prop
  | const {g} : Approx U g → Pol U fun χ _ => g χ
  | add {f g} : Pol U f → Pol U g → Pol U fun χ y => f χ y + g χ y
  | smul {f} (l : Y →ₗ[C] C) (c : C) : Pol U f → Pol U fun χ y => (l y + c) • f χ y

variable {q : Chars G C → Y → W}

theorem Pol.at (h : Pol U q) (y) : Approx U (q · y) := by
  induction h with
  | const h => exact h
  | add _ _ a b => exact a.add b
  | smul l c _ a => exact (a.unif.map ((l y + c) • .id C W)).approx

theorem Pol.map (h : Pol U q) (Λ : W →L[C] W') : Pol U fun χ y => Λ (q χ y) := by
  induction h with
  | const h => exact .const (h.unif.map Λ).approx
  | add _ _ a b => simpa using a.add b
  | smul l c _ a => simpa using a.smul l c

theorem Pol.comp (h : Pol U q) {U' : Set (Chars (G × G) C)} (hU : Affinoid U') (b : Chars G C) (π) (k : ∀ χ ∈ U', b * χ.comp π ∈ U)
    (m : Y' →ₗ[C] Y) (z) : Pol U' fun χ y => q (b * χ.comp π) (m y + z) := by
  induction h with
  | const h => exact .const (h.affine hU b π k)
  | add _ _ a b => exact a.add b
  | smul l c _ a => simpa [add_assoc] using a.smul (l ∘ₗ m) (l z + c)

theorem Pol.mul [NormedCommRing A] [NormedAlgebra C A] (hU : Affinoid U) {f g : Chars G C → Y → A} (h : Pol U f) (k : Pol U g) :
    Pol U fun χ y => f χ y * g χ y := by
  induction h with
  | add _ _ a b => simpa [add_mul] using a.add b
  | smul l c _ a => simpa using a.smul l c
  | const h => induction k with
    | const k => exact .const (h.mul hU k)
    | add _ _ a b => simpa [mul_add] using a.add b
    | smul l c _ a => simpa using a.smul l c
end

theorem poly_sum [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
    {M : Submonoid (X → C)} {U} {K : V → PField p} {δ : ∀ a, X → (K a)ˣ →ₜ* Aˣ} {J : Type} (s : Finset J) {P : J → ∀ x, (∀ a, H (δ a x)) → A}
    (h : ∀ j, IsPoly M U δ (P j)) : (IsPoly M U δ fun x v => ∑ j ∈ s, P j x v) ∧ IsPoly M U δ fun x v => ∏ j ∈ s, P j x v := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.const (.const 0), .const (.const 1)⟩
  | cons j s _ k => simp only [Finset.sum_cons, Finset.prod_cons]; exact ⟨(h j).add k.1, (h j).mul k.2⟩

theorem cramer [DecidableEq V] [Nonempty V] [AddCommGroup X] [Module C X] (b : Module.Basis V C X) (d : X [⋀^V]→ₗ[C] C) (t) (h : d t ≠ 0) (v) :
    ∑ σ, d.toLinearMap t σ v • t σ = d t • v := by
  have ind : LinearIndependent C t := not_not.1 (mt (d.map_linearDependent t) h)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C (x := v)).1
    ((ind.span_eq_top_of_card_eq_finrank (Module.finrank_eq_card_basis b).symm).ge trivial)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_sum, Fintype.sum_eq_single σ fun τ o => by simp [d.map_update_self t o.symm]]
  simp [smul_smul, mul_comm]

variable (hp : p ≠ 2) (N : ℕ)

section
variable {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] (F : Frame K) {ι : Type} [Fintype ι]

def Good {δ : ι → Chars Kˣ C} (v : ∀ a : ι × Emb p K, H (δ a.1)) : Prop :=
  ∀ a : ι × Emb p K, Off (δ a.1) ∧ (∃ k > N, wt (δ a.1) a.2 = k) ∧ ∃ c : C, v a = c • F.exp _ a.2

include hp in
theorem one_place {η : ι → Chars Kˣ C} {φ : Kˣ →ₜ* G} {ϖ : C} (D : Disc η φ ϖ) (w : ∀ i (σ : Emb p K), ∃ k : ℤ, wt (η i) σ = k)
    (δ : ι → Chars G C → Chars Kˣ C) (e : δ = fun i => twist (η i) φ) {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module C (Y i)]
    (S : ∀ i χ, Y i →ₗ[C] H (δ i χ)) (sec : ∀ i y, IsSec (monomials G C) (ball C .univ ‖ϖ‖) (S i · y))
    {q : Chars G C → (∀ a : ι × Emb p K, Y a.1) → C} (hq : Pol (ball C .univ ‖ϖ‖) q) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ χ ∈ ball C .univ ε, ∀ y : ∀ a : ι × Emb p K, Y a.1, Good N F (δ := (δ · χ)) (fun a => S a.1 χ (y a)) → q χ y = 0)
    {χ} (m : χ ∈ ball C .univ ‖ϖ‖) (onto : ∀ i, AvoidsH2Collisions (δ i χ) → Surjective (S i χ)) (y) : q χ y = 0 := by
  classical
  subst e
  obtain ⟨B⟩ := nonempty_bd (hp := hp) (F := F)
  have off i {χ} (m : χ ∈ ball C .univ ‖ϖ‖) : Off (twist (η i) φ χ) := ⟨fun k _ => ((D.gen i).avoids m k).1, fun k _ => ((D.gen i).avoids m k).2⟩
  have this i : ∃ t : Emb p K → Y i, B.vol _ (S i χ ∘ t) ≠ 0 := by
    by_contra! k
    exact top_ne_bot ((B.span_vol (off i m)).symm.trans (Ideal.span_eq_bot.2 (Set.forall_mem_range.2 ((onto i (off i m).2).comp_left.forall.2 k))))
  choose t ht using this
  have this i : ∃ (g : Chars G C → C) (L : Emb p K → ∀ ψ : Chars G C, Module.Dual C (H (twist (η i) φ ψ))), g χ ≠ 0 ∧
      UnifLim (monomials G C) (ball C .univ ‖ϖ‖) g ∧ (∀ σ, IsForm (monomials G C) (ball C .univ ‖ϖ‖) (L σ)) ∧
      ∀ ψ ∈ ball C .univ ‖ϖ‖, g ψ ≠ 0 → ∀ v, ∑ σ, L σ ψ v • S i ψ (t i σ) = g ψ • v := by
    refine ⟨fun ψ => B.vol _ (S i ψ ∘ t i), fun σ ψ => (B.vol _).toLinearMap (S i ψ ∘ t i) σ, ht i, (D.gen i).vol hp B fun σ => sec i (t i σ),
      fun σ s hs => ((D.gen i).vol hp B (s := update (fun σ ψ => S i ψ (t i σ)) σ s) fun τ => ?_).congr fun ψ _ => congrArg _ (funext fun τ => ?_),
      fun ψ m ne v => ?_⟩
    · rw [update_apply]; split_ifs; exacts [hs, sec ..]
    · simp only [update_apply]; split_ifs <;> rfl
    · exact cramer ((off i m).nonempty_basis hp).some _ (S i ψ ∘ t i) ne v
  choose g L g0 hg hL cr using this
  let z (a : ι × Emb p K) := (g a.1 χ)⁻¹ • y a
  let T ψ (v : ∀ a : ι × Emb p K, H (twist (η a.1) φ ψ)) (a : ι × Emb p K) :=
    g a.1 ψ • z a + ∑ σ, (L a.1 σ ψ (v a) + L a.1 σ ψ (S a.1 ψ (-z a))) • t a.1 σ
  have hP : IsPoly (monomials G C) (ball C .univ ‖ϖ‖) (fun a : ι × Emb p K => twist (η a.1) φ) fun ψ v => q ψ (T ψ v) := by
    clear h
    induction hq with
    | const h => exact .const h.unif
    | add _ _ a b => exact a.add b
    | smul l c _ a =>
      obtain ⟨l', e⟩ : ∃ l' : ∀ a : ι × Emb p K, Y a.1 →ₗ[C] C, ∀ y, l y = ∑ a, l' a (y a) :=
        ⟨fun a => l ∘ₗ .single C (fun a : ι × Emb p K => Y a.1) a, fun y => by simp [← map_sum, Finset.univ_sum_single]⟩
      refine .mul (.add ?_ (.const (.const c))) a
      simp only [e, T, map_add, map_sum, map_smul, smul_eq_mul]
      exact (poly_sum _ fun a : ι × Emb p K => .add (.mul (.const (hg a.1)) (.const (.const _))) (poly_sum _ fun σ =>
        .mul (.add (.form (δ := fun a : ι × Emb p K => twist (η a.1) φ) a (hL a.1 σ)) (.const (hL a.1 σ _ (sec a.1 (-z a))))) (.const (.const _))).1).1
  have one i : twist (η i) φ (1 : Chars G C) = η i := ext_val (by simp)
  have := D.density hp F (hP.mul (poly_sum .univ fun i => .const (hg i)).2) (one_mem_ball (norm_nonneg _)) (by simpa only [one]) hε N
    (fun ψ m s k c => mul_eq_zero.2 (or_iff_not_imp_right.2 fun ne => h ψ (by simpa using s) _ fun a => ⟨off _ m, k _ _, g a.1 ψ * c a, ?_⟩))
    χ m fun a => S a.1 χ (z a)
  · simpa [T, z, g0, Finset.prod_eq_zero_iff] using this
  simp only [T, (S _ _).map_add, map_sum, (S _ _).map_smul, ← (L _ _ _).map_add]
  rw [cr _ _ m (Finset.prod_ne_zero_iff.1 ne _ (Finset.mem_univ _))]
  simp [mul_smul]
end

variable {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)] {ι : V → Type} [∀ v, Fintype (ι v)]
  {φ : ∀ v, (K v)ˣ →ₜ* G} (hφ : Full φ)
include hφ

set_option maxHeartbeats 800000 in
include hp in
theorem places (F : ∀ v, Frame (K v)) (η : ∀ v, ι v → Chars (K v)ˣ C) (inj : ∀ v, Injective (η v))
    (we : ∀ v i j (σ : Emb p (K v)), wt (η v i) σ = wt (η v j) σ) (χ₀ : Chars G C)
    (w : ∀ v i (σ : Emb p (K v)), ∃ k : ℤ, wt (twist (η v i) (φ v) χ₀) σ = k) (gen : ∀ v i (j : ℤ), (twist (η v i) (φ v) χ₀ primeUnit₂ : C) ≠ p ^ j) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ (Y : ∀ v, ι v → Type) [∀ v i, AddCommGroup (Y v i)] [∀ v i, Module C (Y v i)]
      (S : ∀ v i (χ : Chars (K v)ˣ C), Y v i →ₗ[C] H (twist (η v i) (.id _) χ)),
      (∀ v i y, IsSec (monomials G C) (ball C .univ r) fun χ => S v i (χ.comp (φ v)) y) →
      (∀ v i, ∀ χ ∈ ball C .univ r, AvoidsH2Collisions (twist (η v i) (φ v) χ) → Surjective (S v i (χ.comp (φ v)))) →
      ∀ q : Chars G C → (∀ v (a : ι v × Emb p (K v)), Y v a.1) → C, Pol (ball C .univ r) q →
      (∀ᶠ ψ in tiny G C, ∀ y : ∀ v (a : ι v × Emb p (K v)), Y v a.1,
        (∀ v, Good N (F v) (δ := fun i => twist (η v i) (.id _) ((χ₀ * ψ).comp (φ v))) fun a => S v a.1 _ (y v a)) → q (χ₀ * ψ) y = 0) →
      ∀ y, ∀ χ ∈ ball C .univ r, q χ y = 0 := by
  classical
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) C := .of_algebraMap_eq' rfl
  choose π ϖ D off root using fun v => exists_disc (ι := ι) hφ (fun i => twist (η v i) (φ v) χ₀) (fun i j e => inj v (mul_right_cancel e))
    (fun i j σ => by simp only [twist, wt_mul, we v i j]) (gen v)
  obtain ⟨r₀, r0, r1, m₀⟩ := exists_ball χ₀
  filter_upwards [Ioo_mem_nhdsLT r1, eventually_all.2 fun v => (le_mem_nhds (D v).lt).filter_mono nhdsWithin_le_nhds] with r ⟨l, r1⟩ big Y _ _ S sec onto q hq h
  replace r0 := r0.trans l
  replace m₀ := ball_mono l.le m₀
  let good v (χ : Chars (K v)ˣ C) (y : ∀ a : ι v × Emb p (K v), Y v a.1) := Good N (F v) (δ := fun i => twist (η v i) (.id _) χ) fun a => S v a.1 χ (y a)
  suffices H : ∀ s : Finset V, ∀ᶠ ψ in tiny G C, ∀ y : ∀ v (a : ι v × Emb p (K v)), Y v a.1, (∀ v ∉ s, good v ((χ₀ * ψ).comp (φ v)) (y v)) → q (χ₀ * ψ) y = 0 from
    fun y => (hq.at y).eq_zero r0 (.of_mem (H .univ)) m₀ fun _ k _ => k y (by simp)
  refine Finset.induction (h.mono fun _ k y g => k y fun v => g v (by simp)) fun v s _ ih => ?_
  obtain ⟨ε, ε0, ih⟩ := tiny_basis.eventually_iff.1 ih
  obtain ⟨t, t0, tε, tϖ⟩ := ((ge_mem_nhds ε0).and (ge_mem_nhds (norm_pos_iff.2 (D v).ne))).exists_gt
  filter_upwards [root v t t0, tiny_basis.mem_of_mem t0] with ψ ⟨ξ, mξ, e⟩ mψ y g
  have cp {ξ t} (m : ξ ∈ ball C .univ t) : ξ.comp (π v) ∈ ball C .univ t := comp_mem_ball (fun _ _ => Set.mem_univ _) m
  have t1 := tϖ.trans_lt (D v).lt
  have mb := div_mem_ball t1 mψ (cp mξ)
  let b := χ₀ * (ψ / ξ.comp (π v))
  have into x (m : x ∈ ball C .univ ‖ϖ v‖) : b * x.comp (π v) ∈ ball C .univ r :=
    mul_mem_ball r1 (mul_mem_ball r1 m₀ (ball_mono (tϖ.trans (big v)) mb)) (ball_mono (big v) (cp m))
  have aff := affinoid_ball (C := C) (G := G × G) (D v).lt
  have hq' := hq.comp aff b _ into (.single C (fun v => ∀ a : ι v × Emb p (K v), Y v a.1) v) (y - Pi.single v (y v))
  have E (i x) : twist (η v i) (.id _) ((b * .comp x (π v)).comp (φ v)) = twist (twist (η v i) (φ v) χ₀) ((π v).comp (φ v)) (x : Chars _ C) :=
    ext_val (by simp [b, e, mul_assoc])
  have hol : ∀ m ∈ monomials G C, UnifLim (monomials (G × G) C) (ball C .univ ‖ϖ v‖) fun x => m (b * x.comp (π v)) := fun m h =>
    ((UnifLim.of_mem (U := ball C .univ r) h).approx.affine aff b (π v) into).unif
  have sec' i y := (sec v i y).comp aff.unif (fun x => b * x.comp (π v)) into hol
  have O := one_place hp N (F v) (D v) (w v) (fun i x => twist (η v i) (.id _) ((b * x.comp (π v)).comp (φ v)))
    (funext₂ E) (Y := Y v) (fun i x => S v i ((b * x.comp (π v)).comp (φ v))) sec' hq' t0
  have := O (fun x m z k => ?_) (ball_mono tϖ mξ) (fun i => onto v i (b * ξ.comp (π v)) (into ξ (ball_mono tϖ mξ))) (y v)
  · simpa [b, mul_assoc] using this
  have ih := ih (ball_mono tε (mul_mem_ball t1 mb (cp m)))
  rw [← mul_assoc] at ih
  refine ih _ fun u o => ?_
  obtain rfl | ne := eq_or_ne u v
  · exact (congrArg (good u _) (by simp)).mp k
  · exact (congrArg₂ (good u) (ext_val (by simp [off v u ne])) (by simp [ne])).mp (g u (by simp [ne, o]))

end ArtinSoluble.L.Blk.Red
