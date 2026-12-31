import Gln.GaussianModel.FormsAsCovers.FibrePowers.Points.RankOne

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Powers.Joint
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology
open Grand.𝔸 Matrix RankTwoForms.Planes Points
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)
open RamanujanBound.Cusp (GA global)
open FormsAsCovers.Graph (base)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n m : ℕ} {I : Type} {δ ε H : ℝ}

def Close (V : L.Div) (δ H : ℝ) (T T' : I → L.Sub Unit) : Prop :=
  ∃ K K', Akin δ K T ∧ Akin δ K' T' ∧ ∀ i, Bdl (K i) ∧ ht (K i) ≤ H ∧ distAt V (K' i) (K i) ≤ 3 * δ

open Finset in
theorem value_le_of_close {B Λ : Type} (t : RankTest (Const L) B Λ) {T T' : B → Λ → L.Sub Unit} {V : L.Div} {H : t.Frames → ℝ} (v : PosDiv V)
    (h : ∀ a, Close V δ (H a) (T (t.kind a) <| t.label ·) (T' (t.kind a) <| t.label ·)) : t.value (constants L).incl T' ≤ t.value (constants L).incl T +
      (2 * weightOf ((constants L).incl t.coeff) + 3 * Fintype.card t.Slots) * δ + (∑ s, H (t.frame s) + ht ((constants L).incl t.coeff)) / ddeg V := by
  choose K K' akin alike cong using h
  have x (a) (s : {s // t.frame s = a}) : t.frame s = a := s.2
  have a := solCount_le_of_below (ε := δ) t.frame ((constants L).incl t.coeff) (K := t.kernels T') (K' := fun s => K' (t.frame s) s)
    fun a => by simp only [Layout.kernels, x a]; exact (alike a).ge.comp (Subtype.val (p := (t.frame · = a)))
  have b := solCount_le_of_below (ε := δ) t.frame ((constants L).incl t.coeff) (K' := t.kernels T) (K := fun s => K (t.frame s) s)
    fun a => by simp only [Layout.kernels, x a]; exact (akin a).le.comp (Subtype.val (p := (t.frame · = a)))
  have c := solCount_le_of_distAt t.frame (K := fun s => K (t.frame s) s) (fun s => K' (t.frame s) s) v ((constants L).incl_mem t.coeff).1 fun s => (cong ..).1
  have := v.pos
  grw [sum_le_sum fun s _ => (cong (t.frame s) s).2.1, sum_le_sum fun s _ => (cong (t.frame s) s).2.2] at c
  simp only [sum_const, card_univ, nsmul_eq_mul] at c
  simp only [RankTest.value]; linarith

theorem eventually_jointCount_near (t : JointTest L n m) (pos : 0 < ε) : ∀ᶠ q in (𝓝 1 ×ˢ recedingFilter n) ×ˢ (𝓝 1 ×ˢ recedingFilter m), ∀ α β,
    jointCount W t ⟨q.1.1⁻¹ * q.1.2, α⟩ ⟨q.2.1⁻¹ * q.2.2, β⟩ ≤ jointCount W t ⟨q.1.2, α⟩ ⟨q.2.2, β⟩ + ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt pos (weightOf ((constants L).incl t.coeff))
  filter_upwards [(eventually_all.2 fun a => eventually_akin_act W (fun s => (t.label s).1) ((t.kind a).elim id id) d).prod_mk
    (eventually_all.2 fun a => eventually_akin_act W (fun s => (t.label s).2) ((t.kind a).elim id id) d)] with q ⟨first, second⟩ α β
  have x (a) (s : {s // t.frame s = a}) : t.frame s = a := s.2
  refine (solCount_le_of_below (ε := δ) t.frame _ fun a => ?_).trans (add_le_add le_rfl (by linarith))
  have both := And.intro (first a α) (second a β)
  simp only [Layout.kernels, x a, ← FarPoint.model_act W ⟨q.1.2, α⟩, ← FarPoint.model_act W ⟨q.2.2, β⟩]
  generalize t.kind a = b at both
  cases b; exacts [both.1.le.comp (Subtype.val (p := (t.frame · = a))), both.2.le.comp (Subtype.val (p := (t.frame · = a)))]

variable [HasField n]

theorem eventually_close [Finite I] (l : I → Cond n) (w : Pos) (d : 0 < δ) : ∀ᶠ g in recedingFilter n, ∀ α : Fin n → Fld n, ∃ H, ∀ D > (0 : ℝ), ∀ K, IsCompact K →
    ∀ᶠ z : _ × FPrime (Fld n) in comap Units.val (𝓝 g.1) ×ˢ cofinite, ∀ v, finite (address z.1 v) ∈ K →
      density z.1 < 3 / 2 * ‖z.2.hom (∑ i, v i * α i)‖ * density g → Close (D • (FPrime.divisors W (embeddingInAlgebraicClosure₂ n)).div z.2) δ H
        (FarPoint.model W ⟨g, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ w <| l ·) (FarPoint.model W ⟨z.1, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ w <| l ·) := by
  obtain ⟨V, v, S, s, near⟩ := eventually_prod_iff.1 (eventually_akin_act W l w d)
  filter_upwards [s.recedingFilter_near, eventually_congruent W l w d] with g s fine α
  refine (fine α).imp fun H fine D deep K k => ?_
  let h (g' : GL (Fin n) 𝔸) := joinGL (realGL g * (realGL g')⁻¹) 1
  have one : Tendsto h (comap Units.val (𝓝 g.1)) (𝓝 1) :=
    ((continuous_joinGL (g := fun A => realGL g * A⁻¹) (k := fun _ => 1) (by fun_prop) continuous_const).tendsto' _ _ (by simp)).comp (tendsto_realGL_near g)
  have move : Tendsto (fun g' => h g' * g') (comap Units.val (𝓝 g.1)) (comap Units.val (𝓝 g.1)) :=
    tendsto_comap_iff.2 (by simpa [Function.comp_def] using ((Units.continuous_val.tendsto _).comp one).mul (tendsto_comap (f := Units.val) (x := 𝓝 g.1)))
  filter_upwards [(move.prodMap tendsto_id).eventually (fine D deep K k), s.prod_inl _, (one.inv.eventually (p := V) (by rwa [inv_one])).prod_inl _,
    (((continuous_density.tendsto _).comp one).eventually_lt_const (u := 4 / 3) (by norm_num)).prod_inl _]
  rintro ⟨g', 𝔭⟩ fine s small dense v m l
  obtain ⟨K, K', a, b, c⟩ := fine (by simp [h]) v (by simpa [finite_address_eq, h] using m)
    ((density_mul ..).trans_lt ((mul_lt_mul'' dense l (density_pos _).le (density_pos _).le).trans_eq (by simp only [Prod.map_apply, id]; ring)))
  have near := near small s (embeddingInAlgebraicClosure₂ n <| α ·)
  rw [FarPoint.model_act, inv_inv] at near
  exact ⟨K, K', a, (near.symm.trans_alike b.symm).symm, c⟩

theorem eventually_jointCount_step (t : JointTest L n (base n)) (pos : 0 < ε) : ∀ᶠ z in recedingFilter n ×ˢ recedingFilter (base n),
    ∀ (α : Fin n → Fld n) {I : Type} {l : Filter I} {g : I → GL (Fin n) 𝔸} {h : I → GL (Fin (base n)) 𝔸} {𝔭 : I → FPrime (Fld n)} {K K'}, IsCompact K → IsCompact K' →
      Tendsto g l (comap Units.val (𝓝 z.1.1)) → Tendsto h l (comap Units.val (𝓝 z.2.1)) → Tendsto 𝔭 l cofinite → ∀ᶠ i in l, ∀ v v',
        finite (address (g i) v) ∈ K → finite (address (h i) v') ∈ K' → density (g i) < 3 / 2 * ‖(𝔭 i).hom (∑ j, v j * α j)‖ * density z.1 →
          density (h i) < 3 / 2 * ‖(𝔭 i).hom (∑ j, v' j * unitDir (base n) j)‖ * density z.2 →
            jointCount W t ⟨g i, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ (onePoint (h i)) ≤ jointCount W t ⟨z.1, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ (onePoint z.2) + ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt pos (2 * weightOf ((constants L).incl t.coeff) + 3 * Fintype.card t.Slots + 1)
  filter_upwards [(eventually_all.2 fun a => eventually_close W (fun s => (t.label s).1) ((t.kind a).elim id id) d).prod_mk
    (eventually_all.2 fun a => eventually_close W (fun s => (t.label s).2) ((t.kind a).elim id id) d)]
  rintro ⟨x, y⟩ ⟨first, second⟩ α I l g h 𝔭 K K' k k' near near' large
  choose H first using (first · α)
  choose H' second using (second · (unitDir _))
  obtain ⟨D, deep, low⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_div_atTop
    (∑ s, (t.kind (t.frame s)).elim (fun _ => H (t.frame s)) (fun _ => H' (t.frame s)) + ht ((constants L).incl t.coeff))).eventually_le_const d)).exists
  filter_upwards [(near.prodMk large).eventually (eventually_all.2 fun a => first a D deep _ k),
    (near'.prodMk large).eventually (eventually_all.2 fun a => second a D deep _ k')] with i first second v v' mem mem' lt lt'
  replace first a := first a v mem lt
  replace second a := second a v' mem' lt'
  rw [show FPrime.divisors W (embeddingInAlgebraicClosure₂ (base n)) = FPrime.divisors W (embeddingInAlgebraicClosure₂ n) by unfold embeddingInAlgebraicClosure₂; rfl] at second
  refine (value_le_of_close (δ := δ) (H := fun a => (t.kind a).elim (fun _ => H a) fun _ => H' a) (T := joint (FarPoint.model W ⟨x, (embeddingInAlgebraicClosure₂ n <| α ·)⟩) ((onePoint y).model W)) t
    (Reduction.posDiv_prime (FPrime.divisors W (embeddingInAlgebraicClosure₂ n)) (𝔭 i) deep) fun a => ?_).trans ?_
  · have both := And.intro (first a) (second a)
    generalize t.kind a = b at both
    cases b; exacts [both.1, both.2]
  · simp only [map_smul, (FPrime.divisors W (embeddingInAlgebraicClosure₂ n)).divisorDegree_div, smul_eq_mul, mul_one, id, jointCount] at low ⊢; linarith

variable (n) in
def detOne : GA (frank n) (Fld n) →* GA (frank (base n)) (Fld (base n)) := (GeneralLinearGroup.scalar (Fin 1)).comp GeneralLinearGroup.det

variable (n) in
@[irreducible] def detGL : GA (frank n) (Fld n) →* GL (Fin (base n)) 𝔸 := (resGL (base n)).comp (detOne n)

instance : Unique (Fin (frank (base n))) := inferInstanceAs (Unique (Fin 1))

theorem val_detOne (g : GA (frank n) (Fld n)) (i j) : (detOne n g).1 i j = g.1.det := by
  rw [Subsingleton.elim i j]; exact diagonal_apply_eq ..

theorem continuous_detOne : Continuous (detOne n) := by
  have : Continuous fun g => (detOne n g).1 := continuous_matrix fun i j => by simp only [val_detOne]; exact Units.continuous_val.matrix_det
  exact Units.continuous_iff.2 ⟨this, by simpa only [← map_inv] using! this.comp continuous_inv⟩

theorem detGL_eq (g) : detGL n g = resGL (base n) (detOne n g) := by unfold detGL; rfl

theorem detGL_mem (g) : detGL n g ∈ linearGL (base n) := detGL_eq g ▸ restrictScalarsGL_mem ..

theorem continuous_detGL : Continuous (detGL n) := ((continuous_restrictScalarsGL _).comp continuous_detOne).congr fun g => (detGL_eq g).symm

theorem exists_detGL_global (γ : GL (Fin (frank n)) (Fld n)) : ∃ δ, detGL n (global γ) = ratGL δ := by
  rw [detGL_eq]
  refine ⟨_, Eq.trans (congrArg (resGL (base n)) (Units.ext (Matrix.ext fun i j => ?_))) (restrictScalarsGL_global (base n) (GeneralLinearGroup.scalar _ γ.det))⟩
  rw [val_detOne, Subsingleton.elim i j]
  exact (RingHom.map_det ..).symm.trans (congrArg _ (diagonal_apply_eq (fun _ => γ.1.det) j).symm)

theorem absDet_detGL (g : GA (frank n) (Fld n)) : absDet (detGL n g) = absDet (resGL n g) := by
  rw [detGL_eq, absDet_restrictScalarsGL, absDet_restrictScalarsGL]
  exact congrArg Ideles.inorm (Units.ext ((det_unique (detOne n g).1).trans (val_detOne ..)))

theorem density_detGL (g : GA (frank n) (Fld n)) : density (detGL n g) = density (resGL n g) := by simp only [density, absDet_detGL]

theorem detOne_ray (t : ℝ) : detOne n (Refine.ray t) = Refine.ray (frank n * t) := by
  have (j : ℕ) : (Refine.ray (j * t) : GA (frank (base n)) (Fld (base n))) = Refine.ray t ^ j := by
    induction j with
    | zero => exact mul_left_cancel (a := Refine.ray t) (by simp [Refine.ray, ← RamanujanBound.Cusp.torus_add, Pi.add_def])
    | succ j ih => rw [pow_succ, ← ih]; simp [Refine.ray, ← RamanujanBound.Cusp.torus_add, Pi.add_def, add_mul]
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [val_detOne, this, Subsingleton.elim i j]
  simp [Refine.ray, RamanujanBound.Cusp.coe_torus, diagonal_pow]; rfl

theorem tendsto_detGL {l : Filter I} {g : I → GA _ (Fld n)} {A : GA _ (Fld n)} (t : Tendsto (fun i => (g i).1) l (𝓝 A.1)) :
    Tendsto (fun i => detGL n (g i)) l (comap Units.val (𝓝 (detGL n A).1)) := by
  simp only [detGL_eq]
  exact Refine.tendsto_res (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by simpa only [val_detOne] using! (continuous_id.matrix_det.tendsto _).comp t)

variable (n) in
def both : Filter (GA (frank n) (Fld n)) := comap (fun g => (resGL n g, detGL n g)) (recedingFilter n ×ˢ recedingFilter (base n))

theorem tendsto_ray_recedingFilter : Tendsto (fun t => resGL n (Refine.ray t)) atBot (recedingFilter n) := by
  simp only [Refine.restrictScalarsGL_torus]; exact tendsto_torus.comp (tendsto_atBot.2 fun b => eventually_all.2 fun i => eventually_le_atBot (b i))

theorem tendsto_ray : Tendsto Refine.ray atBot (both n) := tendsto_comap_iff.2 <| tendsto_ray_recedingFilter.prodMk <| by
  simpa only [detGL_eq, detOne_ray, Function.comp_def] using! (tendsto_ray_recedingFilter (n := base n)).comp (tendsto_id.const_mul_atBot (Nat.cast_pos.2 (fieldRank_pos n)))

instance : (both n).NeBot := tendsto_ray.neBot

theorem tendsto_mul_both (g) : Tendsto (g * ·) (both n) (both n) := tendsto_comap_iff.2 <|
  (((tendsto_mul_recedingFilter (resGL n g)).prodMap (tendsto_mul_recedingFilter (detGL n g))).comp tendsto_comap).congr (by simp)

def leastJoint (t : JointTest L n (base n)) (g : GA (frank n) (Fld n)) : ℝ := ⨅ α : linearAt (1 : GL (Fin n) 𝔸), jointCount W t ⟨resGL n g, α⟩ (onePoint (detGL n g))

variable (t : JointTest L n (base n))

theorem leastJoint_le (g) {α} (m : α ∈ linearAt (1 : GL (Fin n) 𝔸)) : leastJoint W t g ≤ jointCount W t ⟨resGL n g, α⟩ (onePoint (detGL n g)) :=
  ciInf_le (f := fun α : linearAt (1 : GL (Fin n) 𝔸) => jointCount W t ⟨resGL n g, α⟩ _) ⟨0, Set.forall_mem_range.2 fun _ => t.value_nonneg ..⟩ ⟨α, m⟩

theorem directions_lt (g) (p : 0 < ε) : ∀ᶠ α in directions (1 : GL (Fin n) 𝔸), jointCount W t ⟨resGL n g, α⟩ (onePoint (detGL n g)) < leastJoint W t g + ε :=
  (exists_lt_of_ciInf_lt (lt_add_of_pos_right (leastJoint W t g) p)).elim fun α => (lineOpen_jointCount W t _ _ _).eventually α.2

theorem linDir_eq_smul [HasField m] (one : frank m = 1) (β : Fin (frank m) → Qbar) (i) : linDir m β = β i • (embeddingInAlgebraicClosure₂ m <| unitDir m ·) := by
  have : Unique (Fin (frank m)) := one ▸ inferInstance
  rw [Unique.eq_default i]
  ext; simp [linDir_apply, unitDir, algebraMap_eq_fieldEmb, mul_comm, Unique.eq_default]

omit [HasField n] in
theorem value_le_of_alike (t : JointTest L n m) (T : FarModel L n) {S S' : FarModel L m} (h : ∀ w, Alike (S w) (S' w)) :
    t.value (constants L).incl (joint T S) ≤ t.value (constants L).incl (joint T S') := by
  have x (a) (s : {s // t.frame s = a}) : t.frame s = a := s.2
  refine (solCount_le_of_below (ε := 0) t.frame _ fun a => ?_).trans_eq (add_eq_left.2 (by simp))
  simp only [Layout.kernels, x a]
  obtain w | w := t.kind a
  exacts [(Alike.refl _).le, (h w).le.comp fun s : {s // t.frame s = a} => (t.label s).2]

theorem alike_det (g) (γ : GL (Fin (frank n)) (Fld n)) (w) : Alike ((onePoint (detGL n (g * global γ))).model W w) ((onePoint (detGL n g)).model W w) := by
  have lin (g) : (onePoint (detGL n g)).IsLinear :=
    (FarPoint.isLinear_iff_isLinDir (detGL_mem _)).2 ((isLinDir_linDir _ (1 : Fin (frank (base n)) → Fld (base n))).map (Algebra.ofId _ _))
  obtain ⟨δ, e⟩ := exists_detGL_global γ
  have mem := ((lin g).mul_rat δ).2
  rw [← FarPoint.model_mul_rat W (onePoint (detGL n g)) δ]
  dsimp only at mem ⊢
  rw [← e, ← map_mul] at mem ⊢
  obtain ⟨β, eq⟩ := mem_linearAt_one.1 ((linearAt_of_mem (detGL_mem _)).le mem)
  rw [show linDir (base n) β = β default • (embeddingInAlgebraicClosure₂ (base n) <| unitDir (base n) ·) from linDir_eq_smul rfl β _] at eq
  rw [← eq]
  refine (onePoint _).alike_smul (l := id) _ (fun z => ?_) (by simp) (by simp) (by simp)
  obtain ⟨c, sum, -⟩ := exists_coord (m := base n) rfl
  have := FarPoint.site_mul_rat (onePoint (detGL n g)) δ (δ⁻¹.1 *ᵥ c.symm 1)
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec, ← eq, z] at this
  simpa [FarPoint.site] using this.trans (show _ = embeddingInAlgebraicClosure₂ (base n) 1 from Eq.trans (by simp [FarPoint.site]) (congrArg (embeddingInAlgebraicClosure₂ (base n)) ((sum _).symm.trans (c.apply_symm_apply 1))))

theorem leastJoint_mul_le (g) (γ : GL (Fin (frank n)) (Fld n)) : leastJoint W t (g * global γ) ≤ leastJoint W t g := le_ciInf fun α => by
  have mem := (isStable_of_mem (restrictScalarsGL_mem n g)).vecMul_mem ((linearAt_of_mem (restrictScalarsGL_mem n g)).ge α.2) (restrictScalarsRat₂ n γ)
  rw [← restrictScalarsGL_global, ← map_mul, linearAt_of_mem (restrictScalarsGL_mem ..)] at mem
  refine (leastJoint_le W t _ mem).trans ?_
  rw [jointCount, jointCount, map_mul (resGL n), restrictScalarsGL_global, FarPoint.model_mul_rat W ⟨resGL n g, α⟩]
  exact value_le_of_alike t _ (alike_det W g γ)

theorem leastJoint_refine (p : 0 < ε) : ∀ᶠ A in both n, ∀ {I : Type} {l : Filter I} {g}, Refine.Approaches l g A → ∀ᶠ i in l, leastJoint W t (g i) ≤ leastJoint W t A + ε := by
  filter_upwards [(eventually_jointCount_step W t (half_pos p)).comap _]
  rintro A step I l g ⟨⟨X, bounded⟩, M, 𝔭, ρ, large, near, det, pole⟩
  obtain ⟨K, k, m⟩ := exists_compact_mem_nhds X
  obtain ⟨K', k', m'⟩ := exists_compact_mem_nhds (A.1.adjugate * X)
  obtain ⟨α, mem, good⟩ := exists_int ((directions_mem 1).and (directions_lt W t A (half_pos p)))
  let β (a) : Fin n → Fld n := linDir n (Pi.single a 1)
  choose c z good' using fun a => ((eventually_cofinite_ne 0).and
    ((embeddingInAlgebraicClosure₂ n).injective.tendsto_cofinite.eventually (lineOpen_jointCount W t _ _ _ _ good (embeddingInAlgebraicClosure₂ n <| β a ·)))).exists
  replace step α a b := step α (k.image (f := fun Y => finite (adelicCoordinates n (Y *ᵥ Pi.single b 1)))
      (continuous_finite.comp ((continuous_adelicCoordinates₃ n).comp (continuous_id.matrix_mulVec continuous_const))))
    (k'.image (f := fun Y => finite (adelicCoordinates (base n) fun _ => Y a b)) (continuous_finite.comp ((continuous_adelicCoordinates₃ _).comp (continuous_pi fun _ => continuous_id.matrix_elem a b))))
    (Refine.tendsto_res near) (tendsto_detGL near) large
  filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b => (step (α ·) a b).and (step (fun i => α i + c a * β a i) a b), pole, bounded.eventually_mem m,
    (((continuous_id.matrix_adjugate.tendsto _).comp near).mul bounded).eventually_mem m', large.eventually (eventually_all.2 fun a => FPrime.eventually_norm (z a)),
    (det.const_mul (3 / 2)).eventually_const_lt (lt_mul_left (Ideles.inorm_pos A.det) (by norm_num))] with i h ⟨a, b, pole⟩ m m' unit index
  refine le_trans (by simpa using leastJoint_mul_le W t (g i * global (M i)) (M i)⁻¹) (?_ : leastJoint W t (g i * global (M i)) ≤ _)
  have lt : density (resGL n (g i * global (M i))) < 3 / 2 * ‖(𝔭 i).hom ((M i)⁻¹.1 a b)‖ * density (resGL n A) := by
    simp only [map_mul (resGL n), restrictScalarsGL_global, density, map_mul absDet, absDet_rationalGL, absDet_restrictScalarsGL, mul_one]
    rw [lt_mul_inv_iff₀ (Ideles.inorm_pos _), inv_mul_lt_iff₀ (Ideles.inorm_pos _)]
    linarith [mul_le_mul_of_nonneg_left pole (Ideles.inorm_pos (g i).det).le]
  have back : g i = g i * global (M i) * global (M i)⁻¹ := by simp
  have sum := sum_linDir n ((M i)⁻¹.1 · b) (Pi.single a (1 : Fld n))
  simp only [Rat.smul_def, Pi.single_apply, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', Algebra.algebraMap_self_apply] at sum
  have sum' := sum_linDir (base n) (fun _ => (M i)⁻¹.1 a b) (1 : Fin (frank (base n)) → Fld (base n))
  simp only [Rat.smul_def, Pi.one_apply, mul_one, Fintype.sum_unique, Algebra.algebraMap_self_apply] at sum'
  have first : finite (address (resGL n (g i * global (M i))) (restrictionCoordinates n ((M i)⁻¹.1 · b))) ∈ (fun Y => finite (adelicCoordinates n (Y *ᵥ Pi.single b 1))) '' K := by
    refine ⟨_, m, congrArg finite ?_⟩
    rw [address_apply, ← adelicCoordinates_rat, restrictScalarsGL_adelicCoordinates, mulVec_single_one]
    exact congrArg (fun x : GA _ (Fld n) => adelicCoordinates n (x.1 · b)) back
  have second : finite (address (detGL n (g i * global (M i))) (restrictionCoordinates (base n) fun _ => (M i)⁻¹.1 a b)) ∈ (fun Y => finite (adelicCoordinates (base n) fun _ => Y a b)) '' K' := by
    refine ⟨_, m', congrArg finite ?_⟩
    rw [address_apply, ← adelicCoordinates_rat, detGL_eq, restrictScalarsGL_adelicCoordinates]
    refine congrArg _ (funext fun j => ?_)
    rw [mulVec, dotProduct, Fintype.sum_unique]
    have e : (g i * global (M i)).1.adjugate * (g i).1 = (g i * global (M i)).1.det • (global (M i)⁻¹).1 :=
      (congrArg (_ * Units.val ·) back).trans (by rw [Units.val_mul _ (global (M i)⁻¹), ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul])
    exact (congrFun₂ e a b).trans (congrArg (· * _) (val_detOne ..).symm)
  have lt' : density (detGL n (g i * global (M i))) <
      3 / 2 * ‖(𝔭 i).hom (∑ j, restrictionCoordinates (base n) (fun _ => (M i)⁻¹.1 a b) j * unitDir (base n) j)‖ * density (detGL n A) := by
    rw [density_detGL, density_detGL]; exact lt.trans_eq (congrArg (3 / 2 * ‖(𝔭 i).hom ·‖ * _) sum'.symm)
  have r := density_pos (resGL n A)
  rw [← sum] at lt
  generalize restrictionCoordinates n ((M i)⁻¹.1 · b) = v at first lt
  have : ‖(𝔭 i).hom (∑ j, v j * β a j)‖ ≤ max ‖(𝔭 i).hom (∑ j, v j * (α j + c a * β a j))‖ ‖-(𝔭 i).hom (∑ j, v j * (α j : Fld n))‖ := by
    refine le_of_eq_of_le ?_ (IsUltrametricDist.norm_add_le_max ..)
    rw [← one_mul ‖_‖, ← unit a, ← norm_mul, ← map_mul, ← map_neg, ← map_add]; congr 2
    simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  obtain le | le := le_max_iff.1 this
  · have b := (h a b).2 _ _ first second (lt.trans_le (by gcongr)) lt'
    rw [show (fun j => embeddingInAlgebraicClosure₂ n (α j + c a * β a j)) = intDir α + embeddingInAlgebraicClosure₂ n (c a) • (embeddingInAlgebraicClosure₂ n <| β a ·) by ext; simp] at b
    exact (leastJoint_le W t _ (add_mem mem (Submodule.smul_mem _ _ (mem_linearAt_one.2 ((isLinDir_linDir ..).map (Algebra.ofId _ _)))))).trans
      (b.trans (by linarith [good' a]))
  · rw [norm_neg] at le
    exact (leastJoint_le W t _ mem).trans (((h a b).1 _ _ first second (lt.trans_le (by gcongr)) lt').trans (by linarith))

theorem refinable : Refine.Refinable (both n) (leastJoint W t) := by
  have split {P : GA (frank n) (Fld n) → Prop} (h : ∀ᶠ g in both n, P g) : ∃ p : GL (Fin n) 𝔸 → Prop, (∀ᶠ g in recedingFilter n, p g) ∧
      ∃ q : GL (Fin (base n)) 𝔸 → Prop, (∀ᶠ g in recedingFilter (base n), q g) ∧ ∀ g, p (resGL n g) → q (detGL n g) → P g :=
    have ⟨p, a, q, b, h⟩ := eventually_prod_iff.1 (eventually_comap.1 h)
    ⟨p, a, q, b, fun g x y => h x y g rfl⟩
  have far : Tendsto (fun g => (resGL n g, detGL n g)) (both n) _ := tendsto_comap
  refine ⟨tendsto_ray, fun e c => ?_, fun j b => ?_, fun e => ?_, ⟨_, fun g => ⟨le_ciInf fun _ => t.value_nonneg ..,
    (leastJoint_le W t g (zero_mem _)).trans (t.value_le_rk ..)⟩⟩,
    fun g γ => (leastJoint_mul_le W t g γ).antisymm (by simpa using leastJoint_mul_le W t (g * global γ) γ⁻¹), fun p => ?_, leastJoint_refine W t⟩
  · obtain ⟨p, a, q, b, h⟩ := split e
    refine (far.eventually ((a.recedingFilter_rat.recedingFilter_compact (c.image (continuous_restrictScalarsGL n))).prod_mk
      (b.recedingFilter_rat.recedingFilter_compact (c.image continuous_detGL)))).mono fun g ⟨x, y⟩ c m γ => h _ ?_ ?_
    · simpa only [map_mul, restrictScalarsGL_global] using x _ ⟨c, m, rfl⟩ (restrictScalarsRat₂ n γ)
    · obtain ⟨δ, e⟩ := exists_detGL_global γ
      simpa only [map_mul, e] using y _ ⟨c, m, rfl⟩ δ
  · exact (far.fst.eventually (Refine.eventually_torus (restrictionIndexEquiv n (j, 0)) b)).mono fun g h t e =>
      (congrArg (t ·.1) ((restrictionIndexEquiv n).symm_apply_apply (j, 0))).ge.trans (h _ (e ▸ (Refine.restrictScalarsGL_torus t).symm))
  · obtain ⟨p, a, q, b, h⟩ := split e
    refine (far.eventually (a.recedingFilter_rat.recedingFilter_near.prod_mk b.recedingFilter_rat.recedingFilter_near)).mono fun A ⟨x, y⟩ I l g ⟨_, M, _, _, _, near, _⟩ => ?_
    filter_upwards [(Refine.tendsto_res near).eventually x, (tendsto_detGL near).eventually y] with i x y
    obtain ⟨δ, e⟩ := exists_detGL_global (M i)⁻¹
    refine h _ ?_ ?_
    · have := x (restrictScalarsRat₂ n (M i)⁻¹); rwa [← restrictScalarsGL_global, ← map_mul, map_inv, mul_inv_cancel_right] at this
    · have := y δ; rwa [← e, ← map_mul, map_inv, mul_inv_cancel_right] at this
  refine ((((((continuous_restrictScalarsGL n).inv.tendsto' 1 1 (by simp)).prodMap far.fst).prodMk
    ((continuous_detGL.inv.tendsto' 1 1 (by simp)).prodMap far.snd))).eventually (eventually_jointCount_near W t p)).mono fun q h => ?_
  exact sub_le_iff_le_add.1 (le_ciInf fun α => sub_le_iff_le_add.2 ((leastJoint_le W t _ α.2).trans (by simpa using h α _)))

def genericJoint : ℝ := limUnder (both n) (leastJoint W t)

theorem tendsto_leastJoint : Tendsto (leastJoint W t) (both n) (𝓝 (genericJoint W t)) := tendsto_nhds_limUnder ⟨_, (refinable W t).tendsto⟩

abbrev actTest (g : GA (frank n) (Fld n)) : JointTest L n (base n) :=
  t.relabel (Sum.map (Pos.det (resGL n g) * ·) (Pos.det (detGL n g) * ·)) fun _ => Prod.map (Cond.move (resGL n g)) (Cond.move (detGL n g))

theorem value_actTest {Ω : Lin} [Sited Ω] (j : SitedFieldEmbedding (Const L) Ω) (T : FarModel Ω n) (T' : FarModel Ω (base n)) (g) :
    (actTest t g).value j (joint T T') = t.value j (joint (T.act (resGL n g)) (T'.act (detGL n g))) :=
  (t.value_relabel ..).trans (congrArg _ (funext fun b => by cases b <;> rfl))

theorem genericJoint_act (g) : genericJoint W (actTest t g) = genericJoint W t :=
  tendsto_nhds_unique ((tendsto_leastJoint W _).congr fun A => by
    simp only [Function.comp, leastJoint, jointCount, value_actTest, FarPoint.model_act, map_mul, map_inv]) ((tendsto_leastJoint W t).comp (tendsto_mul_both g⁻¹))

def IsPair {Ω : Lin} [Sited Ω] (j : SitedFieldEmbedding (Const L) Ω) (T : FarModel Ω n) (T' : FarModel Ω (base n)) : Prop := ∀ t, t.value j (joint T T') = genericJoint W t

theorem IsPair.act {Ω : Lin} [Sited Ω] {W : AllFields τ L} {j : SitedFieldEmbedding (Const L) Ω} {T : FarModel Ω n} {T'} (h : IsPair W j T T') (g) :
    IsPair W j (T.act (resGL n g)) (T'.act (detGL n g)) := fun t => by rw [← value_actTest, h, genericJoint_act]

end FormsAsCovers.Powers.Joint
