import Gln.GaussianModel.FormsAsCovers.FibrePowers.Points.LatticeStretch
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Points.Refinement
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.PlacesWithBands

noncomputable section
namespace FormsAsCovers.Powers.Points
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology
open Grand.𝔸 Matrix
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)
open FormsAsCovers.Graph (base)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n m : ℕ} [HasField n] [HasField m] {ε : ℝ}

variable (m) in
def unitDir : Fin m → Fld m := linDir m 1

abbrev onePoint (h : GL (Fin m) 𝔸) : FarPoint m := ⟨h, (embeddingInAlgebraicClosure₂ m <| unitDir m ·)⟩

variable (m) in
def distant : Filter (GL (Fin m) 𝔸) := recedingFilter m ⊓ 𝓟 (linearGL m)

theorem tendsto_distant {I : Type} {l : Filter I} {h : I → GL (Fin m) 𝔸} : Tendsto h l (distant m) ↔ Tendsto h l (recedingFilter m) ∧ ∀ᶠ i in l, h i ∈ linearGL m := by
  simp [distant, tendsto_inf]

theorem tendsto_mul_distant {g} (mem : g ∈ linearGL m) : Tendsto (g * ·) (distant m) (distant m) :=
  (tendsto_mul_recedingFilter g).inf (tendsto_principal_principal.2 fun _ => mul_mem mem)

section
variable (one : frank m = 1)
include one

theorem exists_coord : ∃ e : (Fin m → ℚ) ≃ₗ[ℚ] Fld m, (∀ s, e s = ∑ i, s i * unitDir m i) ∧ ∀ c s, e (mult m c *ᵥ s) = c * e s := by
  have : Unique (Fin (frank m)) := one ▸ inferInstance
  refine ⟨(restrictionCoordinates m).symm.trans (.funUnique ..), fun s => ?_, by simp⟩
  simpa [Rat.smul_def, unitDir] using (sum_linDir m ((restrictionCoordinates m).symm s) (1 : Fin (frank m) → Fld m)).symm

theorem tendsto_onePoint : Tendsto onePoint (distant m) (generic W m) := by
  have : Unique (Fin (frank m)) := one ▸ inferInstance
  obtain ⟨far, lin⟩ := tendsto_distant.1 (tendsto_id (x := distant m))
  obtain ⟨e, sum, -⟩ := exists_coord one
  refine (tendsto_generic_iff W).2 ⟨far, lin.mono fun h mem => (FarPoint.isLinear_iff_isLinDir mem).2 ((isLinDir_linDir m (1 : Fin (frank m) → Fld m)).map (Algebra.ofId _ _)),
    fun _ _ => .of_forall fun h s _ t _ same => e.injective ((embeddingInAlgebraicClosure₂ m).injective (by simpa [sum, FarPoint.site] using same)), fun t ε p => lin.mono fun h mem => ?_⟩
  obtain ⟨α, lt, i, ne⟩ := ((directions_count_lt W t h p).and ((directions_mem h).and (directions_site_ne h (t := e.symm 1) (by simp)))).exists
  obtain ⟨β, rfl⟩ := mem_linearAt_one.1 ((linearAt_of_mem mem).le i)
  rw [show linDir m β = β default • (embeddingInAlgebraicClosure₂ m <| unitDir m ·) by ext; simp [linDir_apply, unitDir, algebraMap_eq_fieldEmb, mul_comm, Unique.eq_default]] at lt ne
  exact (count_smul_eq W t (fun z => ne (by rw [z]; simp [FarPoint.site])) _).ge.trans lt.le

set_option backward.isDefEq.respectTransparency false in
theorem exists_refinements : ∃ (h : ℝ → GL (Fin m) 𝔸) (𝔭 : ℝ → FPrime (Fld m)) (K : Set _), IsCompact K ∧ Tendsto h atBot (distant m) ∧ Tendsto 𝔭 atBot cofinite ∧
    Tendsto (fun t => (h t).1) atBot (𝓝 1) ∧ ∀ᶠ t in atBot, realGL (h t) = 1 ∧ ∃ v, finite (address (h t) v) ∈ K ∧ density (h t) < 2 * ‖(𝔭 t).hom (∑ i, v i * unitDir m i)‖ := by
  have : Unique (Fin (frank m)) := one ▸ inferInstance
  have a : Refine.Approaches atBot (Refine.ray (F := Fld m) (k := frank m)) 1 := by
    convert Refine.approaches_corner (F := Fld m) (0 : Fin (frank m)) 1 with t
    ext i j : 2; simp [Subsingleton.elim i 0, Subsingleton.elim j 0, RamanujanBound.Cusp.torus, Refine.ray, RamanujanBound.Cusp.Volume.corner]
  obtain ⟨⟨X, bounded⟩, M, 𝔭, ρ, large, near, det, pole⟩ := a
  obtain ⟨K, k, mem⟩ := exists_compact_mem_nhds X
  let g t := resGL m (Refine.ray t * RamanujanBound.Cusp.global (M t))
  replace near : Tendsto g atBot (comap Units.val (𝓝 (1 : GL (Fin m) 𝔸).1)) := map_one (resGL m) ▸ Refine.tendsto_res near
  let c t := joinGL (realGL (g t))⁻¹ 1
  have small : Tendsto c atBot (𝓝 1) :=
    ((continuous_joinGL (g := fun A => A⁻¹) (k := fun _ => 1) (by fun_prop) continuous_const).tendsto' _ _ (by simp)).comp ((tendsto_realGL_near 1).comp near)
  refine ⟨fun t => c t * g t, 𝔭, _, k.image (f := fun Y => finite (adelicCoordinates m (Y *ᵥ Pi.single 0 1)))
    (continuous_finite.comp ((continuous_adelicCoordinates₃ m).comp (continuous_id.matrix_mulVec continuous_const))), tendsto_distant.2 ⟨fun U u => ?_, .of_forall fun t => ?_⟩, large,
    by simpa using ((Units.continuous_val.tendsto _).comp small).mul (tendsto_comap_iff.1 near), ?_⟩
  · obtain ⟨C, compact, nhd⟩ := exists_compact_mem_nhds (1 : GL (Fin m) 𝔸)
    have far : Tendsto (fun t => resGL m (Refine.ray t)) atBot (recedingFilter m) := by
      simp only [Refine.restrictScalarsGL_torus]; exact tendsto_torus.comp (tendsto_atBot.2 fun b => eventually_all.2 fun i => eventually_le_atBot (b i))
    refine ((far.eventually (Eventually.recedingFilter_compact u compact).recedingFilter_rat).and (small.eventually_mem nhd)).mono fun t h => ?_
    simpa only [g, map_mul, restrictScalarsGL_global] using! h.1 _ _ h.2
  · have r := mem_linearIn.1 (inv_mem (map_mem_linearIn (RingHom.fst ℝ 𝔸f) (restrictScalarsGL_mem m (Refine.ray t * RamanujanBound.Cusp.global (M t)))))
    refine mul_mem (mem_linearIn.2 fun a => Matrix.ext fun i j => Prod.ext (congrFun₂ (?_ : Matrix.map (_ * _) (RingHom.fst ℝ 𝔸f) = Matrix.map (_ * _) (RingHom.fst ℝ 𝔸f)) i j)
      (congrFun₂ (?_ : Matrix.map (_ * _) (RingHom.snd ℝ 𝔸f) = Matrix.map (_ * _) (RingHom.snd ℝ 𝔸f)) i j)) (restrictScalarsGL_mem ..) <;>
      rw [Matrix.map_mul, Matrix.map_mul, map_multIn]
    exacts [r a, (one_mul _).trans (mul_one _).symm]
  filter_upwards [pole, bounded.eventually_mem mem, (det.const_mul (3 / 2)).eventually_const_lt (lt_mul_left (GaussianFoundations.Ideles.inorm_pos _) (by norm_num)),
    ((continuous_density.tendsto _).comp small).eventually_lt_const (u := 4 / 3) (by norm_num)] with t ⟨a, b, pole⟩ mem index dense
  obtain ⟨rfl, rfl⟩ := And.intro (Subsingleton.elim a 0) (Subsingleton.elim b 0)
  refine ⟨by simp [c], restrictionCoordinates m ((M t)⁻¹.1 · 0), ⟨_, mem, ?_⟩, ?_⟩
  · refine Eq.trans (b := finite (address (g t) (restrictionCoordinates m ((M t)⁻¹.1 · 0)))) (congrArg finite ?_) (by simp [finite_address_eq, c])
    rw [address_apply, ← adelicCoordinates_rat, restrictScalarsGL_adelicCoordinates, mulVec_single_one]
    exact congrArg (fun x : RamanujanBound.Cusp.GA _ (Fld m) => adelicCoordinates m (x.1 · 0)) (mul_inv_cancel_right (Refine.ray t) (RamanujanBound.Cusp.global (M t))).symm
  have e := sum_linDir m ((M t)⁻¹.1 · 0) (1 : Fin (frank m) → Fld m)
  simp only [Rat.smul_def, Pi.one_apply, mul_one, Fintype.sum_subsingleton _ (0 : Fin (frank m)), Algebra.algebraMap_self_apply] at e
  rw [unitDir, e, density_mul]
  refine (mul_lt_mul'' (d := 3 / 2 * ‖(𝔭 t).hom ((M t)⁻¹.1 0 0)‖) dense ?_ (density_pos _).le (density_pos _).le).trans_eq (by ring)
  simp only [g, map_mul (resGL m), restrictScalarsGL_global, density, map_mul absDet, absDet_rationalGL, absDet_restrictScalarsGL, mul_one]
  rw [inv_lt_iff_one_lt_mul₀ (GaussianFoundations.Ideles.inorm_pos _)]
  rw [map_one, map_one] at index
  linarith [mul_le_mul_of_nonneg_left pole (GaussianFoundations.Ideles.inorm_pos (Refine.ray (F := Fld m) (k := frank m) t).det).le]

end

structure Split.Fits (S : Split n (base n)) (g : GL (Fin n) 𝔸) (α : Fin n → Fld n) : Prop where
  dir : unitDir (base n) ᵥ* S.P.map (↑) = α
  proj (c) : S.P * multAt g c = mult (base n) c * S.P
  sect (c) : multAt g c * S.Q = S.Q * mult (base n) c

variable {g : GL (Fin n) 𝔸} {α : Fin n → Fld n} {S : Split n (base n)}

theorem exists_fits (lin : (embeddingInAlgebraicClosure₂ n <| α ·) ∈ linearAt g) (ne : α ≠ 0) : ∃ S : Split n (base n), S.Fits g α := by
  obtain ⟨e : _ ≃ₗ[ℚ] Fld n, sum, mul⟩ := exists_coord (m := base n) rfl
  obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
  let f := Fintype.linearCombination ℚ α
  have act c t : f (multAt g c *ᵥ t) = c * f t := by
    simp only [f, Fintype.linearCombination_apply, Rat.smul_def, sum_mulVec_mul, fieldEmb_mem_linearAt_iff.1 lin c]
    simp [Finset.mul_sum, mul_left_comm]
  obtain ⟨t, unit⟩ : ∃ t, f t = 1 := ⟨multAt g (α i)⁻¹ *ᵥ Pi.single i 1, by rw [act]; simpa [f] using inv_mul_cancel₀ ne⟩
  obtain ⟨P, p⟩ : ∃ P : Matrix _ _ ℚ, ∀ t, e (P *ᵥ t) = f t := ⟨LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ f), by simp⟩
  obtain ⟨Q, q⟩ : ∃ Q : Matrix _ _ ℚ, ∀ s, Q *ᵥ s = multAt g (e s) *ᵥ t :=
    ⟨LinearMap.toMatrix' ⟨⟨fun s => multAt g (e s) *ᵥ t, by simp [add_mulVec]⟩, by simp [smul_mulVec]⟩, by simp⟩
  refine ⟨⟨P, Q, ext_iff_mulVec.2 fun s => e.injective ?_⟩, funext fun j => ?_, fun c => ext_iff_mulVec.2 fun s => e.injective ?_, fun c => ext_iff_mulVec.2 fun s => ?_⟩
  · rw [← mulVec_mulVec, p, q, act, unit, mul_one, one_mulVec]
  · simpa [f, vecMul, dotProduct, mul_comm] using (sum _).symm.trans (p (Pi.single j 1))
  · rw [← mulVec_mulVec, ← mulVec_mulVec, p, act, mul, p]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, q, q, mul, mulVec_mulVec, map_mul]

theorem Split.Fits.embedding_unitDir_vecMul (fit : S.Fits g α) : (Grand.embeddingInAlgebraicClosure₂ (base n) <| unitDir (base n) ·) ᵥ* S.P.map (↑) = (Grand.embeddingInAlgebraicClosure₂ n <| α ·) := by
  rw [show Grand.embeddingInAlgebraicClosure₂ (base n) = Grand.embeddingInAlgebraicClosure₂ n by unfold Grand.embeddingInAlgebraicClosure₂; rfl, ← fit.dir]
  ext; simp [vecMul, dotProduct]

theorem Split.Fits.isLinear (fit : S.Fits g α) {β h} (l : FarPoint.IsLinear ⟨g, β⟩) (mem : h ∈ linearGL (base n)) : FarPoint.IsLinear ⟨g * S.gl h, β⟩ :=
  S.isLinear l fun c => ⟨_, fit.proj c, fit.sect c, by simpa only [multIn_eq] using mem_linearIn.1 mem c⟩

theorem eventually_jointCount_le (t : JointTest L n (base n)) (pos : 0 < ε) : ∀ᶠ z in recedingFilter n ×ˢ distant (base n), ∀ α (S : Split n (base n)), S.Fits z.1 α →
    ∀ᶠ h in distant (base n), jointCount W t ⟨z.1 * S.gl h, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ (onePoint (z.2 * h)) ≤ jointCount W t ⟨z.1, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ (onePoint z.2) + ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt pos (weightOf ((constants L).incl t.coeff) + 3 * Fintype.card t.Slots + 1)
  obtain ⟨far, lin⟩ := tendsto_distant.1 (tendsto_id (x := distant (base n)))
  filter_upwards [(eventually_all.2 fun a => eventually_congruent W (fun s => (t.label s).1) ((t.kind a).elim id id) d).prod_mk
    (lin.and (far.eventually (eventually_all.2 fun a => eventually_congruent W (fun s => (t.label s).2) ((t.kind a).elim id id) d)))]
  rintro ⟨g, y⟩ ⟨first, lin, second⟩ α S fit
  obtain ⟨c, lim⟩ : ∃ c, Tendsto (fun h => jointCount W t ⟨g * S.gl h, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ (onePoint (y * h))) (distant (base n)) (𝓝 c) := by
    obtain ⟨r, f, e⟩ := S.exists_relabel W g (onePoint y)
    refine ⟨_, ((tendsto_count W (t.relabel (Sum.elim r id) (Sum.elim (fun _ l => f l.1) fun _ l => l.2))).comp
      ((tendsto_onePoint W rfl).comp (tendsto_mul_distant lin))).congr fun h => ?_⟩
    rw [jointCount, ← fit.embedding_unitDir_vecMul, e h]
    exact (t.value_relabel ..).trans (congrArg _ (funext fun b => by cases b <;> rfl))
  refine lim.eventually_le_const ?_
  choose H first using (first · α)
  choose H' second using (second · (unitDir _))
  obtain ⟨D, deep, low⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_div_atTop
    (∑ s, (t.kind (t.frame s)).elim (fun _ => H (t.frame s)) (fun _ => H' (t.frame s)) + ht ((constants L).incl t.coeff))).eventually_le_const d)).exists
  obtain ⟨h, 𝔭, K, k, far, large, near, pole⟩ := exists_refinements (m := base n) rfl
  have near₁ : Tendsto (fun t => g * S.gl (h t)) atBot (comap Units.val (𝓝 g.1)) := tendsto_comap_iff.2 <|
    ((show Continuous fun X : Matrix (Fin (base n)) (Fin (base n)) 𝔸 => g.1 * (1 + S.Q.map (algebraMap ℚ 𝔸) * (X - 1) * S.P.map (algebraMap ℚ 𝔸)) by fun_prop).tendsto' 1 _ (by simp)).comp near
  have near₂ : Tendsto (y * h ·) atBot (comap Units.val (𝓝 y.1)) := tendsto_comap_iff.2 (by simpa [Function.comp_def] using near.const_mul y.1)
  refine (le_of_tendsto (lim.comp far) ?_).trans_lt (add_lt_add_right small _)
  filter_upwards [pole, (near₁.prodMk large).eventually (eventually_all.2 fun a =>
    first a D deep _ (k.image (f := fun u => (finiteGL g).1 *ᵥ S.Q.map (algebraMap ℚ 𝔸f) *ᵥ u) (by fun_prop))),
    (near₂.prodMk large).eventually (eventually_all.2 fun a => second a D deep _ (k.image (f := ((finiteGL y).1 *ᵥ ·)) (by fun_prop)))] with s ⟨re, v, mem, lt⟩ first second
  have finite {a b : ℕ} (A : Matrix (Fin a) (Fin b) 𝔸) (u) : finite (A *ᵥ u) = A.map (RingHom.snd ℝ 𝔸f) *ᵥ finite u := funext ((RingHom.snd ℝ 𝔸f).map_mulVec A u)
  replace first a := first a (by simp [S.realGL_gl re]) (S.Q *ᵥ v) ⟨_, mem, by rw [S.address_gl, S.cancel, sub_self, map_zero, zero_add, finite, finite]; rfl⟩ <| by
    have e : ∑ i, (S.Q *ᵥ v) i * α i = ∑ i, v i * unitDir (base n) i := by
      have map {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (u) : (fun i => ((A *ᵥ u) i : Fld n)) = A.map (↑) *ᵥ fun i => (u i : Fld n) := funext ((Rat.castHom _).map_mulVec A u)
      refine (dotProduct_comm _ α).trans (Eq.trans ?_ (dotProduct_comm (unitDir (base n)) _))
      rw [← fit.dir, ← dotProduct_mulVec, ← map, S.cancel]
    rw [e, density_mul, S.density_gl, mul_comm]
    exact mul_lt_mul_of_pos_right lt (density_pos g)
  replace second a := second a (by simp [re]) v ⟨_, mem, by rw [address_mul, finite]; rfl⟩
    (by rw [density_mul, mul_comm]; exact mul_lt_mul_of_pos_right lt (density_pos y))
  rw [show FPrime.divisors W (embeddingInAlgebraicClosure₂ (base n)) = FPrime.divisors W (embeddingInAlgebraicClosure₂ n) by unfold embeddingInAlgebraicClosure₂; rfl] at second
  refine (value_le_of_congruent (δ := δ) (H := fun a => (t.kind a).elim (fun _ => H a) fun _ => H' a) (T := joint (FarPoint.model W ⟨g, (embeddingInAlgebraicClosure₂ n <| α ·)⟩) ((onePoint y).model W)) t
    (Reduction.posDiv_prime (FPrime.divisors W (embeddingInAlgebraicClosure₂ n)) (𝔭 s) deep) fun a => ?_).trans ?_
  · have both := And.intro (first a) (second a)
    generalize t.kind a = b at both
    cases b; exacts [both.1, both.2]
  · simp only [map_smul, (FPrime.divisors W (embeddingInAlgebraicClosure₂ n)).divisorDegree_div, smul_eq_mul, mul_one, id, jointCount] at low ⊢; linarith

end FormsAsCovers.Powers.Points
