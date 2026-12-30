import Gln.GaussianModel.FormsAsCovers.FibrePowers.JointVariety.GenericCount
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Points.Density

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Powers.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology
open Grand.Far Grand.𝔸 Matrix Points Shtuka Joint
open GaussianFoundations.Integers (constants)
open RamanujanBound.Cusp (GA global)
open FormsAsCovers.Graph (base)
open GaussianFoundations.Ideles (inorm inorm_pos)
open RankTwoForms.Planes

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] (W : AllFields τ L) {n m : ℕ} {ι : Type} [Finite ι] {ε : ℝ}

theorem solCount_le_sum {σ A : Type} [Fintype σ] [Fintype A] (p : σ → A) (C : Ω.Sub σ) {K K' : σ → Ω.Sub Unit} {δ : A → ℝ}
    (h : ∀ a, Below (δ a) (fun s : {s // p s = a} => K s) (K' ·)) : solCount p C K ≤ solCount p C K' + ∑ s, δ (p s) := by
  classical
  have (F : Finset A) : solCount p C K ≤ solCount p C (fun s => if p s ∈ F then K' s else K s) + ∑ a ∈ F, ∑ s : {s // p s = a}, δ (p s) := by
    induction F using Finset.induction with
    | empty => simp
    | insert a F n ih =>
      obtain ⟨D, c, -, e⟩ := exists_one_frame p C (fun s => if p s ∈ F then K' s else K s) a
      have x (s : {s // p s = a}) : p s = a := s.2
      have b := h a _ id D
      have : δ a * weightOf D ≤ ∑ _ : {s // p s = a}, δ a := by
        rw [weightOf, Finset.mul_sum]; exact Finset.sum_le_sum fun s _ => mul_le_of_le_one_right ((h a).nonneg s) (rk_le_one _)
      rw [e _ fun _ _ => rfl] at ih
      rw [e (fun s => if p s ∈ insert a F then K' s else K s) fun s x => by simp [x], Finset.sum_insert n]
      simp only [x, n, Finset.mem_insert_self, ite_true, ite_false, id] at ih b ⊢; linarith
  simpa [Fintype.sum_fiberwise p fun s => δ (p s)] using this .univ

open Finset in
theorem value_le_sum {B Λ : Type} (t : RankTest (Const L) B Λ) {T T' : B → Λ → L.Sub Unit} {V : L.Div} {δ H : t.Frames → ℝ} (v : PosDiv V)
    (h : ∀ a, Close V (δ a) (H a) (T (t.kind a) <| t.label ·) (T' (t.kind a) <| t.label ·)) : t.value (constants L).incl T' ≤ t.value (constants L).incl T +
      5 * ∑ s, δ (t.frame s) + (∑ s, H (t.frame s) + ht ((constants L).incl t.coeff)) / ddeg V := by
  choose K K' akin alike cong using h
  have x (a) (s : {s // t.frame s = a}) : t.frame s = a := s.2
  have a := solCount_le_sum (δ := δ) t.frame ((constants L).incl t.coeff) (K := t.kernels T') (K' := fun s => K' (t.frame s) s)
    fun a => by simp only [Layout.kernels, x a]; exact (alike a).ge.comp (Subtype.val (p := (t.frame · = a)))
  have b := solCount_le_sum (δ := δ) t.frame ((constants L).incl t.coeff) (K' := t.kernels T) (K := fun s => K (t.frame s) s)
    fun a => by simp only [Layout.kernels, x a]; exact (akin a).le.comp (Subtype.val (p := (t.frame · = a)))
  have c := solCount_le_of_distAt t.frame (K := fun s => K (t.frame s) s) (fun s => K' (t.frame s) s) v ((constants L).incl_mem t.coeff).1 fun s => (cong ..).1
  have := v.pos
  grw [sum_le_sum fun s _ => (cong (t.frame s) s).2.1, sum_le_sum fun s _ => (cong (t.frame s) s).2.2, ← mul_sum] at c
  simp only [RankTest.value]; linarith

abbrev meetFormula (e : FarFormula L n ι) (e' : FarFormula L m ι) : Formula (Const L) (Pos ⊕ Pos) (Cond n × Cond m) ι :=
  (e.relabel .inl fun _ => (·, 0)).inf (e'.relabel .inr fun _ => (0, ·))

theorem abs_rk_inf_sub_le (e : FarFormula L n ι) (e' : FarFormula L m ι) (j : SitedFieldEmbedding (Const L) Ω) (T T') (X Y : Ω.Sub ι) :
    |rk (X ⊓ Y) - ((meetFormula e e').domain.value j (joint T T') - (e.kernel.value j T + e'.kernel.value j T') + rk ((meetFormula e e').rel.comap .inr))| ≤
      e.gap j T X + e'.gap j T' Y := by
  have h := ((meetFormula e e').abs_rank_sub_le j (joint T T') (X ⊓ Y)).trans (Formula.gap_inf_le ..)
  have sum (a b : Formula (Const L) (Pos ⊕ Pos) (Cond n × Cond m) ι) : (a.inf b).kernel = a.kernel.sum b.kernel :=
    congrArg (RankTest.mk (a.toLayout.sum b.toLayout)) (SetLike.ext fun v => by
      have e : (a.inf b).rel.Rel v 0 ↔ a.rel.Rel (v ∘ .inl) 0 ∧ b.rel.Rel (v ∘ .inr) 0 := by simp [Function.comp_def, Pi.zero_def]
      simpa [Lin.Sub.Rel, Function.comp_def] using e)
  rwa [Formula.rank, sum, RankTest.value_sum] at h

theorem close_meet (e : FarFormula L n ι) (e' : FarFormula L m ι) {T T' : FarModel L n} {S S' : FarModel L m} {V δ δ'} {H : e.Frames → ℝ} {H' : e'.Frames → ℝ}
    (h : ∀ a, Close V δ (H a) (fun s => T (e.kind a) (Option.elim s 0 e.label)) fun s => T' (e.kind a) (Option.elim s 0 e.label))
    (h' : ∀ a, Close V δ' (H' a) (fun s => S (e'.kind a) (Option.elim s 0 e'.label)) fun s => S' (e'.kind a) (Option.elim s 0 e'.label)) (a) :
    letI t := (meetFormula e e').domain
    Close V (Sum.elim (fun _ => δ) (fun _ => δ') a) (Sum.elim H H' a) (joint T S (t.kind a) <| t.label ·) (joint T' S' (t.kind a) <| t.label ·) := by
  have comp {I J : Type} {δ H} {T T' : I → L.Sub Unit} {S S' : J → L.Sub Unit} (f : J → I) (h : Close V δ H T T') (e : ∀ j, S j = T (f j)) (e' : ∀ j, S' j = T' (f j)) : Close V δ H S S' := by
    obtain ⟨_, _, a, b, c⟩ := h
    rw [funext e, funext e']; exact ⟨_, _, a.comp f, b.comp f, (c <| f ·)⟩
  obtain a | a := a
  · refine comp (Sum.elim some fun _ => none) (h a) ?_ ?_ <;> rintro (_ | _) <;> rfl
  · refine comp (Sum.elim (fun _ => none) some) (h' a) ?_ ?_ <;> rintro (_ | _) <;> rfl

variable [HasField n]

def Refines (t : JointTest L n (base n)) (ε : ℝ) (x : GL (Fin n) 𝔸) (y : GL (Fin (base n)) 𝔸) : Prop :=
  ∀ (α : Fin n → Fld n) {I : Type} {l : Filter I} {g : I → GL (Fin n) 𝔸} {h : I → GL (Fin (base n)) 𝔸} {𝔭 : I → FPrime (Fld n)} {K K'}, IsCompact K → IsCompact K' →
    Tendsto g l (comap Units.val (𝓝 x.1)) → Tendsto h l (comap Units.val (𝓝 y.1)) → Tendsto 𝔭 l cofinite → ∀ᶠ i in l, ∀ v v',
      finite (address (g i) v) ∈ K → finite (address (h i) v') ∈ K' → density (g i) < 3 / 2 * ‖(𝔭 i).hom (∑ j, v j * α j)‖ * density x →
        density (h i) < 3 / 2 * ‖(𝔭 i).hom (∑ j, v' j * unitDir (base n) j)‖ * density y →
          jointCount W t ⟨g i, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ (onePoint (h i)) ≤ jointCount W t ⟨x, (embeddingInAlgebraicClosure₂ n <| α ·)⟩ (onePoint y) + ε

theorem exists_refines (e : FarFormula L n ι) (pos : 0 < ε) :
    ∃ U ∈ recedingFilter n, ∀ e' : FarFormula L (base n) ι, ∀ᶠ y in recedingFilter (base n), ∀ x ∈ U, Refines W (meetFormula e e').domain ε x y := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos pos) (5 * Fintype.card e.Slots + 1)
  refine ⟨_, eventually_all.2 fun a => eventually_close W (Option.elim · 0 e.label) (e.kind a) d, fun e' => ?_⟩
  obtain ⟨δ', d', small'⟩ := exists_pos_mul_lt (half_pos pos) (5 * Fintype.card e'.Slots)
  filter_upwards [eventually_all.2 fun a => eventually_close W (Option.elim · 0 e'.label) (e'.kind a) d'] with y second x first α I l g h 𝔭 K K' k k' near near' large
  choose H first using (first · α)
  choose H' second using (second · (unitDir _))
  let t := (meetFormula e e').domain
  obtain ⟨D, deep, low⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_div_atTop
    (∑ s, Sum.elim H H' (t.frame s) + ht ((constants L).incl t.coeff))).eventually_le_const d)).exists
  filter_upwards [(near.prodMk large).eventually (eventually_all.2 fun a => first a D deep _ k),
    (near'.prodMk large).eventually (eventually_all.2 fun a => second a D deep _ k')] with i first second v v' mem mem' lt lt'
  replace first a := first a v mem lt
  replace second a := second a v' mem' lt'
  rw [show FPrime.divisors W (embeddingInAlgebraicClosure₂ (base n)) = FPrime.divisors W (embeddingInAlgebraicClosure₂ n) by unfold embeddingInAlgebraicClosure₂; rfl] at second
  refine (value_le_sum t (δ := Sum.elim (fun _ => δ) fun _ => δ') (H := Sum.elim H H') (T := joint (FarPoint.model W ⟨x, (embeddingInAlgebraicClosure₂ n <| α ·)⟩) ((onePoint y).model W))
    (Reduction.posDiv_prime (FPrime.divisors W (embeddingInAlgebraicClosure₂ n)) (𝔭 i) deep) ?_).trans ?_
  · exact close_meet e e' first second
  · have : ∑ s, Sum.elim (fun _ => δ) (fun _ => δ') (t.frame s) = Fintype.card e.Slots * δ + Fintype.card e'.Slots * δ' := by simp [t]
    simp only [map_smul, (FPrime.divisors W (embeddingInAlgebraicClosure₂ n)).divisorDegree_div, smul_eq_mul, mul_one, id, jointCount] at low ⊢; linarith

theorem Refines.eventually_le {t A} (step : Refines W t (ε / 2) (resGL n A) (detGL n A)) (p : 0 < ε) {I : Type} {l : Filter I} {g} :
    Refine.Approaches l g A → ∀ᶠ i in l, leastJoint W t (g i) ≤ leastJoint W t A + ε := by
  rintro ⟨⟨X, bounded⟩, M, 𝔭, ρ, large, near, det, pole⟩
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

theorem exists_genericJoint_le (e : FarFormula L n ι) (pos : 0 < ε) : ∃ U ∈ recedingFilter n, ∀ e' : FarFormula L (base n) ι, ∀ᶠ y in recedingFilter (base n),
    ∀ A, resGL n A ∈ U → detGL n A = y → genericJoint W (meetFormula e e').domain ≤ leastJoint W (meetFormula e e').domain A + ε :=
  (exists_refines W e (half_pos pos)).imp fun _ => .imp_right fun h e' => (h e').mono fun _ h A m eq =>
    le_of_tendsto ((tendsto_leastJoint W _).comp ((tendsto_mul_both A).comp Joint.tendsto_ray))
      (Refines.eventually_le W (eq ▸ h _ m) pos (by simpa [Function.comp_def] using Refine.approaches_one.mul_left (tendsto_const_nhds (x := A))))

end FormsAsCovers.Powers.Canonical
