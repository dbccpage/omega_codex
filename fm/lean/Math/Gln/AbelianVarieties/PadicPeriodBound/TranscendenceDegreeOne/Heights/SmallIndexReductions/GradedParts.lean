import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.SmallIndexReductions.MeanLength
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Lattices.LengthsOfValues.Statement
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PrimePowerLengths.MostPlaces
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.AllLaws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open ValLat PeriodBoundGradedLattices PP
section
variable {R G ι κ ν Ω : Type} [CommRing R] [Group G] [Fintype ι] [Fintype κ] [Fintype ν] [Fintype Ω] {M : FiniteLengthSystem.{0} R} {α : FiniteLengthSystem.Act G M}
omit [Fintype ι] [Fintype ν] in
theorem mul_indexMatrix_apply (A : Matrix ν κ R) (e : ι → κ) (a c) : (A * mx R e) a c = A a (e c) := by simp [Matrix.mul_apply, mx]
omit [Fintype κ] [Fintype ν] in
theorem indexMatrix_mul_apply {e : ι → κ} (i : Function.Injective e) (A : Matrix ι ν R) (c) : (∀ a, (mx R e * A) (e a) c = A a c) ∧ ∀ k, (∀ a, e a ≠ k) → (mx R e * A) k c = 0 :=
  ⟨fun a => by simp [Matrix.mul_apply, mx, i.eq_iff], fun k h => by simp [Matrix.mul_apply, mx, fun a => (h a).symm]⟩
omit [Fintype ι] [Fintype ν] in
theorem blockInclusion_eq_indexMatrix (q : ν) : inB R ι q = mx R fun a => (a, q) := Matrix.ext fun a c => by simp [inB, mx]
theorem map_le_map_of_le_vanishingOnSubmodule {E : ι → Prop} {y : M.Sub ι} (h : y ≤ vanishingOnSubmodule M E) {s s' : Matrix κ ι R} (e : ∀ k a, ¬E a → s k a = s' k a) : y.map s ≤ y.map s' := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, hx, funext fun k => ?_⟩
  simp only [act_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases c : E a
  · simp [mem_vanishingOnSubmodule.1 (h hx) a c]
  · rw [e k a c]
theorem rel_map_le₂ (t : Matrix κ ι R) (x y : M.Sub ι) : rel (x.map t : M.Sub κ) (y.map t) ≤ rel x y := (rel_lip (L := M.Sub ι) (L' := M.Sub κ)
  (f := fun x => x.map t) (C := 1) (fun _ _ => Sub.map_mono t) (fun a c l => by
    rw [← ValLat.d1_of_le l, ← ValLat.d1_of_le (Sub.map_mono t l), one_mul]; exact d1_map _ _ _) x y).trans_eq (one_mul _)
theorem rel_comap_le₂ (t : Matrix κ ι R) (x y : M.Sub κ) : rel (x.comap t : M.Sub ι) (y.comap t) ≤ rel x y := (rel_lip (L := M.Sub κ) (L' := M.Sub ι)
  (f := fun x => x.comap t) (C := 1) (fun _ _ => Sub.comap_mono t) (fun a c l => by
    rw [← ValLat.d1_of_le l, ← ValLat.d1_of_le (Sub.comap_mono t l), one_mul]; exact d1_comap _ _ _) x y).trans_eq (one_mul _)
theorem comap_pi (q : ν) (S : ν → M.Sub ι) : (Sub.pi S).comap (inB R ι q) = S q := by
  refine le_antisymm (fun x h => ?_) (Sub.map_le_iff.1 (pi_le.1 le_rfl q))
  simpa only [act_blockInclusion_apply, if_true] using Sub.mem_pi.1 (Sub.mem_comap.1 h) q
theorem act_matrixOfMap {e : ι → κ} (i : Function.Injective e) (x : ι → M.W) : (∀ a, act M.W (mx R e) x (e a) = x a) ∧ ∀ k, (∀ a, e a ≠ k) → act M.W (mx R e) x k = 0 :=
  ⟨fun a => by simp [act_apply, mx, ite_smul, i.eq_iff], fun k h => by simp [act_apply, mx, ite_smul, fun a => (h a).symm]⟩
theorem length_map_indexMatrix {e : ι → κ} (i : Function.Injective e) (x : M.Sub ι) : lg (x.map (mx R e) : M.Sub κ) = lg x := by
  rw [length_eq_map_add_ker (mx R e) x, show x ⊓ Sub.comap (mx R e) ⊥ = ⊥ from le_bot_iff.1 fun y h => funext fun a =>
    ((act_matrixOfMap i y).1 a).symm.trans (congrFun (show act M.W (mx R e) y = 0 from h.2) _), length_bot₂, add_zero]
abbrev swapLastFactors (a : (ι × ν) × Ω) : (ι × Ω) × ν := ((a.1.1, a.2), a.1.2)
abbrev jn (q : ν) (a : ι × Ω) : (ι × ν) × Ω := ((a.1, q), a.2)
omit [Fintype ι] [Fintype ν] [Fintype Ω] in
theorem swapLastFactors_injective : Function.Injective (swapLastFactors : (ι × ν) × Ω → _) := fun a c h => by simp only [Prod.ext_iff] at h ⊢; tauto
theorem gradedTranslateSubmodule_swapLastFactors_comap (d : ν → ℕ) (q : ν) (x : M.Sub ((ι × ν) × Ω)) : (gradedTranslateSubmodule α (fun a => d a.2) (fun _ => 1) (x.map (mx R swapLastFactors) : M.Sub _)).comap (inB R _ q) =
    (gradedTranslateSubmodule α (fun a => d a.1.2) (fun _ => 1) x).comap (mx R (jn q)) := by
  have e : ((gradedTranslateSubmodule α (fun a => d a.1.2) (fun _ => 1) x).map (mx R swapLastFactors) : M.Sub _) = gradedTranslateSubmodule α (fun a => d a.2) (fun _ => 1) (x.map (mx R swapLastFactors) : M.Sub _) :=
    eq_of_le_of_val_le (L := M.Sub _) (map_gradedTranslateSubmodule_le_of_triangular (fun _ _ _ => rfl) (fun a c => by by_cases h : a = swapLastFactors c <;> simp [mx, h]) fun _ _ _ => rfl) (show lg _ ≤ lg _ by
      rw [length_graded_over_ring fun _ _ _ => rfl, length_map_indexMatrix swapLastFactors_injective, length_map_indexMatrix swapLastFactors_injective, length_graded_over_ring fun _ _ _ => rfl])
  have e' : inB R (ι × Ω) q = mx R swapLastFactors * mx R (jn q) := Matrix.ext fun a c => Eq.symm ((mul_indexMatrix_apply _ _ _ _).trans (by rw [blockInclusion_eq_indexMatrix]; rfl))
  rw [← e, e']
  refine (Sub.comap_comap _ _ _).symm.trans ?_
  rw [Sub.comap_map]
  congr 1
  exact sup_eq_left.2 (le_trans (b := ⊥) (fun y h => funext fun a => ((act_matrixOfMap swapLastFactors_injective y).1 a).symm.trans (congrFun (show act M.W (mx R swapLastFactors) y = 0 from h) _)) bot_le)
variable {K : Type} [Field K] [NumberField K] [DecidableEq Ω] (ψ : P2 K →+* Matrix Ω Ω R) {n δ : ℕ}
def mn (K : Type) [Field K] (e : Fin n × Fin δ) : P2 K := .X false ^ (e.1 : ℕ) * .X true ^ (e.2 : ℕ)
def evaluationColumnMatrix (κ : Type) (w : Ω) : Matrix (κ × Ω) (κ × Fin n × Fin δ) R := fun y z => if y.1 = z.1 then ψ (mn K z.2) y.2 w else 0
variable {ψ} {y y' : M.Sub (ι × Fin n × Fin δ)}
omit [NumberField K]
theorem valueOnModule_le_iff {Y} : valueOnModule ψ y ≤ Y ↔ ∀ w, y.map (evaluationColumnMatrix ψ ι w) ≤ Y := ⟨fun h w => by
  have e : evaluationColumnMatrix ψ ι w = evJ ψ ι n δ * inB R (ι × Fin n × Fin δ) w := Matrix.ext fun a c => Eq.symm ((congrFun₂ (congrArg (evJ ψ ι n δ * ·) (blockInclusion_eq_indexMatrix w)) a c).trans (mul_indexMatrix_apply _ _ _ _))
  rw [e]
  exact (Sub.map_map _ _ _).ge.trans ((Sub.map_mono (evJ ψ ι n δ) ((pi_le (S := fun _ => y)).1 le_rfl w)).trans h), fun h => pi_map_le h⟩
theorem le_valueOnModule (w) : y.map (evaluationColumnMatrix ψ ι w) ≤ valueOnModule ψ y := valueOnModule_le_iff.1 le_rfl w
theorem volume_mono₂ (h : y ≤ y') : valueOnModule ψ y ≤ valueOnModule ψ y' := Sub.map_mono _ (Sub.pi_mono fun _ => h)
theorem valueOnModule_sup_le : valueOnModule ψ (y ⊔ y') ≤ valueOnModule ψ y ⊔ valueOnModule ψ y' := valueOnModule_le_iff.2 fun w => (Sub.map_sup _ _ _).trans_le (sup_le_sup (le_valueOnModule w) (le_valueOnModule w))
theorem rel_valueOnModule_le : rel (valueOnModule ψ y) (valueOnModule ψ y') ≤ card Ω * rel y y' := (rel_map_le₂ _ _ _).trans_eq (by
  change lg _ - lg (Sub.pi _ ⊓ Sub.pi _ : M.Sub _) = _ * (lg y - lg (y ⊓ y'))
  rw [← Sub.pi_inf, length_pi₂, length_pi₂]; simp [mul_sub])
theorem valueOnModule_pi_le (x : M.Sub ι) : valueOnModule ψ (Sub.pi fun _ : Fin n × Fin δ => x) ≤ Sub.pi fun _ => x := valueOnModule_le_iff.2 fun w => pi_map_pi fun s e =>
  le_trans (by congr! 1; exact Matrix.ext fun a c => by simp [evaluationColumnMatrix, one_apply]) ((sub_map_smul_le (ψ (mn K e) s w) (1 : Matrix ι ι R) x).trans (Sub.map_one _).le)
theorem valueOnModule_pow_le (U : M.Sub Unit) : valueOnModule ψ (U.pow (ι × Fin n × Fin δ)) ≤ U.pow _ := valueOnModule_le_iff.2 fun _ => Sub.map_pow_le _ _
theorem valueOnModule_gradedTranslate_le {d : ι → ℕ} {s : ι → G} (f : ∀ a a', d a = d a' → s a = s a') :
    valueOnModule ψ (gradedTranslateSubmodule α (fun a => d a.1) (fun a => s a.1) y) ≤ gradedTranslateSubmodule α (fun a => d a.1) (fun a => s a.1) (valueOnModule ψ y) := valueOnModule_le_iff.2 fun w =>
  (map_gradedTranslateSubmodule_le_of_triangular (t := evaluationColumnMatrix ψ ι w) (fun _ _ => f _ _) (fun a c => by by_cases h : a.1 = c.1 <;> simp [evaluationColumnMatrix, h]) fun a c h => by
    rw [show a.1 = c.1 from by_contra fun k => h (if_neg k)]).trans (gradedTranslateSubmodule_mono (le_valueOnModule w))
theorem valueOnModule_comap_le (q : ν) (x : M.Sub ((ι × ν) × Fin n × Fin δ)) : valueOnModule ψ (x.comap (mx R (jn q)) : M.Sub _) ≤ (valueOnModule ψ x).comap (mx R (jn q)) :=
  valueOnModule_le_iff.2 fun w => Sub.map_le_iff.1 (by
    have e : mx R (jn q) * evaluationColumnMatrix (n := n) (δ := δ) ψ ι w = evaluationColumnMatrix ψ (ι × ν) w * mx R (jn q) := Matrix.ext fun ⟨⟨a, p⟩, s⟩ c => by
      have k := indexMatrix_mul_apply (e := jn q) (fun a c h => by simp only [Prod.ext_iff] at h ⊢; tauto) (evaluationColumnMatrix (n := n) (δ := δ) ψ ι w) c
      refine Eq.trans ?_ (mul_indexMatrix_apply _ _ _ _).symm
      by_cases h : p = q
      · exact h ▸ (k.1 (a, s)).trans (by simp [evaluationColumnMatrix])
      · exact (k.2 _ fun _ e => h (congrArg (·.1.2) e).symm).trans (by simp [evaluationColumnMatrix, h])
    exact (Sub.map_map _ _ _).le.trans <| (congrArg (Sub.map · _) e).le.trans <| (Sub.map_map _ _ _).ge.trans <| (Sub.map_mono _ (Sub.map_le_iff.2 le_rfl)).trans (le_valueOnModule w))
theorem valueOnModule_map {f : P2 K} {ρ : 𝓞 K →+* R} (o : ψ f = 0 ∧ ∀ a, ψ (.C a) = ρ a • 1) {t : Matrix κ ι (P2 K)} {θ : Matrix (κ × Fin n × Fin δ) (ι × Fin n × Fin δ) (𝓞 K)}
    {E : Fin n × Fin δ → Prop} (h : ∀ k a e, ¬E e → f ∣ t k a * mn K e - ∑ e', .C (θ (k, e') (a, e)) * mn K e') (l : y ≤ vanishingOnSubmodule M fun a => E a.2) :
    valueOnModule ψ (y.map (θ.map ρ) : M.Sub _) = (valueOnModule ψ y).map (fun y x => ψ (t y.1 x.1) y.2 x.2 : Matrix (κ × Ω) (ι × Ω) R) := by
  have e : ∀ w (k : κ × Ω) (a : ι × Fin n × Fin δ), ¬E a.2 → ∑ x, evaluationColumnMatrix ψ κ w k x * ρ (θ x a) = ∑ x : ι × Ω, ψ (t k.1 x.1) k.2 x.2 * evaluationColumnMatrix ψ ι w x a := by
    intro w k a c
    obtain ⟨g, u⟩ := h k.1 a.1 a.2 c
    have := congrFun₂ (sub_eq_zero.1 ((map_sub ψ _ _).symm.trans ((congrArg ψ u).trans ((map_mul ψ f g).trans ((congrArg (· * ψ g) o.1).trans (zero_mul _)))))) k.2 w
    simp only [map_sum, map_mul ψ (MvPolynomial.C _), map_mul ψ (t _ _), o.2, smul_mul_assoc, one_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_apply] at this
    simp only [evaluationColumnMatrix, Fintype.sum_prod_type (α₁ := κ), Fintype.sum_prod_type (α₁ := ι), ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, this, mul_comm (ρ _)]
  exact le_antisymm (valueOnModule_le_iff.2 fun w => (Sub.map_map _ _ _).le.trans ((map_le_map_of_le_vanishingOnSubmodule l (e w)).trans ((Sub.map_map _ _ _).ge.trans (Sub.map_mono _ (le_valueOnModule w)))))
    (Sub.map_le_iff.2 (valueOnModule_le_iff.2 fun w => Sub.map_le_iff.1 ((Sub.map_map _ _ _).le.trans ((map_le_map_of_le_vanishingOnSubmodule l fun k a c => (e w k a c).symm).trans
      ((Sub.map_map (evaluationColumnMatrix ψ κ w) (θ.map ρ) y).ge.trans (le_valueOnModule w))))))
end
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] (S : UltrafilterModuleSystem b R G) {ι κ ν Ω : ExponentialSizeIndexSets b}
theorem most_all {C : ℝ} (c : ∀ j, (card (ν.ι j) : ℝ) ≤ C) : ⊤ ≤ most ν := le_countableGenerate_iff_of_countableInterFilter.2 (by
  rintro _ ⟨f, p, h, rfl⟩
  exact Filter.mem_top.2 <| Set.eq_univ_of_forall fun q => ⟨C, h.mono fun j a => (Finset.single_le_sum (fun q _ => p j q) (Finset.mem_univ _)).trans (a.trans (c j))⟩)
theorem rel_e {j} (x y : S.T ι j) : rel x y = (card (ι.ι j) : ℝ)⁻¹ * rel (S.e x) (S.e y) := by
  rw [rel, S.val_e, S.val_e, OrderIso.map_inf, ← mul_sub]; rfl
def cmT {j} (θ : Matrix (κ.ι j) (ι.ι j) (R j)) : S.T κ j →o S.T ι j :=
  ⟨fun x => S.e.symm ((S.e x).comap θ), fun _ _ l => S.e.symm.monotone (Sub.comap_mono _ (S.e.monotone l))⟩
theorem equiv_levelComap_eq_comap {j} (θ : Matrix (κ.ι j) (ι.ι j) (R j)) (x) : S.e (cmT S θ x) = (S.e x).comap θ := S.e.apply_symm_apply _
theorem rel_levelComap_le {j} (θ : Matrix (κ.ι j) (ι.ι j) (R j)) {C : ℝ} (c : (card (κ.ι j) : ℝ) ≤ C * card (ι.ι j)) (x y) : rel (cmT S θ x) (cmT S θ y) ≤ C * rel x y := by
  rw [rel_e, rel_e, equiv_levelComap_eq_comap, equiv_levelComap_eq_comap, ← mul_assoc]
  exact mul_le_mul (by rwa [le_mul_inv_iff₀ (κ.pos j), inv_mul_le_iff₀ (ι.pos j), mul_comm]) (rel_comap_le₂ _ _ _) (rel_nonneg _ _)
    (mul_nonneg (nonneg_of_mul_nonneg_left ((κ.pos j).le.trans c) (ι.pos j)) (inv_pos.2 (κ.pos j)).le)
theorem component_step_eq_levelComap {C : ℝ} (c : ∀ j, (card (ν.ι j) : ℝ) ≤ C) {x : S.X (ι.mul ν)} {y} (h : S.IsDirectSumOfPieces x y) (q : ∀ j, ν.ι j) {a v} (e : (S.U _).cls v = x.step a) :
    (y q).step a = (S.U ι).cls fun j => cmT S (κ := ι.mul ν) (inB _ _ (q j)) (v j) := by
  obtain ⟨z, u, rfl, h⟩ := h
  obtain ⟨u', h⟩ := eventually_top.1 (h.filter_mono (most_all c)) q
  have p : 0 < C := (ν.pos 0).trans_le (c 0)
  obtain ⟨F, f, l⟩ := (S.U (ι.mul ν)).exists_map (S.U ι) (fun j => cmT S (κ := ι.mul ν) (inB _ _ (q j))) C (.of_forall fun j => ⟨OrderHom.monotone _, fun s t k => by
    simpa only [rel, inf_eq_right.2 k, inf_eq_right.2 ((cmT S _).monotone k)] using rel_levelComap_le S (κ := ι.mul ν) (inB _ _ (q j))
      (by rw [card_prod, Nat.cast_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (c j) (ι.pos j).le) s t⟩)
  have k : ∀ s, F ((S.U _).cls fun j => (S.ps z j).step s) = (S.U ι).cls fun j => (z j (q j)).step s := fun s => (f _).trans (congrArg _ (funext fun j =>
    S.ext' ((equiv_levelComap_eq_comap S _ _).trans ((congrArg _ (S.e_pi' fun p => (z j p).step s)).trans (comap_pi _ _)))))
  rw [← f, e, ← h]
  refine le_antisymm (le_of_rel (le_of_forall_pos_le_add fun ε r => ?_)) ?_
  · obtain ⟨s, m, n⟩ := left_near ((S.U _).lim (S.ps z)) a (div_pos r p)
    exact (rel_mono_left ((lim_le_cls _ u' m).trans ((k s).ge.trans (F.monotone (cls_le_lim _ u s)))) _).trans
      ((rel_lip F.monotone l _ _).trans (((le_div_iff₀' p).1 n).trans_eq (zero_add _).symm))
  · exact (le_iInf₂ fun s m => (F.monotone (lim_le_cls _ u m)).trans ((k s).le.trans (cls_le_lim _ u' s))).trans (Fil.left _ a).ge
def pcT (ι ν Ω : ExponentialSizeIndexSets b) (j : ℕ) (p : ν.ι j) : S.T ((ι.mul ν).mul Ω) j →o S.T (ι.mul Ω) j :=
  (cmT S (ι := ι.mul Ω) (κ := (ι.mul ν).mul Ω) (mx _ (jn p))).comp (S.grV ((ι.mul ν).mul Ω) j (fun a => equivFin _ a.1.2) fun _ => 1).f
theorem equiv_levelComponent_eq_comap {j p} (x) : S.e (pcT S ι ν Ω j p x) = (gradedTranslateSubmodule (S.a j) (fun a : (ι.ι j × Ω.ι j) × ν.ι j => (equivFin _ a.2 : ℕ)) (fun _ => 1) ((S.e x).map (mx _ swapLastFactors))).comap (inB _ _ p) :=
  (equiv_levelComap_eq_comap S _ _).trans ((congrArg _ (S.e_gr _ _ _ fun _ _ _ => rfl)).trans (gradedTranslateSubmodule_swapLastFactors_comap (fun q => (equivFin _ q : ℕ)) p _).symm)
theorem indexMap_injective₂ (j) : Function.Injective fun q : ν.ι j => (equivFin _ q : ℕ) := Fin.val_injective.comp (equivFin _).injective
theorem pieces_of_graded_parts : Pcs (pcT S ι ν Ω) := fun j x => by
  simp only [S.val_e, ← Finset.mul_sum]
  rw [← length_pi₂, (congrArg Sub.pi (funext fun p => equiv_levelComponent_eq_comap S (p := p) x)).trans (pi_comap_blockInclusion_gradedTranslateSubmodule (indexMap_injective₂ j) _), length_graded_over_ring fun _ _ _ => rfl, length_map_indexMatrix swapLastFactors_injective]
  have := ι.pos j; have := ν.pos j; have := Ω.pos j
  simp only [card_prod, Nat.cast_mul]; field_simp
def componentAtIndex (ι ν Ω : ExponentialSizeIndexSets b) (q : ∀ j, ν.ι j) (x : S.X ((ι.mul ν).mul Ω)) : S.X (ι.mul Ω) :=
  @epsilon _ ⟨fun _ => 0⟩ (S.IsDirectSumOfPieces (S.gr (ι := (ι.mul Ω).mul ν) (fun _ a => equivFin _ a.2) 1 (S.op (swM _ ι ν Ω) x))) q
theorem componentAtIndex_step {C : ℝ} (c : ∀ j, (card (ν.ι j) : ℝ) ≤ C) (q x) {a v} (e : (S.U _).cls v = x.step a) :
    (componentAtIndex S ι ν Ω q x).step a = (S.U _).cls fun j => pcT S ι ν Ω j (q j) (v j) := by
  have s : S.AsymptoticMatrixCondition (swM R ι ν Ω) := UltrafilterModuleSystem.AsymptoticMatrixCondition.mx (.of_forall fun _ => swapLastFactors_injective) (.of_eq (.of_forall fun _ => by simp only [card_prod]; ring))
  refine (component_step_eq_levelComap S c (epsilon_spec ((S.exists_pieces_iff_graded _ _ indexMap_injective₂).2 (((moduleSystemLawsStatement_holds _ _ _ S).gr_fine _ _ fun _ _ _ h => h) _))) q
    (S.gr_step _ _ _ (S.op_step s _ e).symm).symm).trans (congrArg _ (funext fun j => S.ext' ?_))
  rw [equiv_levelComap_eq_comap, equiv_levelComponent_eq_comap, S.embed_graded_one_eq_gradedTranslateSubmodule, S.e_mp]; rfl
variable {A : Arith} {dg : Degree A} {F : PeriodBoundJetGap.Fld} {W : BoundedHeightWordSystem dg b F} (m : LevelwiseModuleStructure W.L) {H : ℕ → ℝ}
open GK in
theorem low_of_eventually_height_le {P : ℕ → Type} (θ : ∀ j, P j → Matrix (κ.ι j) (ι.ι j) (𝓞 (F.L j))) (C₀ D : ℝ) (h : Bud b H)
    (s : ∀ᶠ j in (b.U : Filter ℕ), (card (κ.ι j) : ℝ) ≤ D * card (ι.ι j) ∧ ∀ p, HasEntriesOfHouseLe (C₀ * H j) (θ j p)) : W.Lw H fun j p => cmT m.ms (up (θ j p)) := by
  obtain ⟨T, ⟨C, H', Fl⟩, -⟩ := head.2.2.2 A dg
  obtain ⟨c, ⟨hc, hc'⟩, c0⟩ := (((eventually_size_bound_atTop W.small ι).and (eventually_size_bound_atTop W.small κ)).and (eventually_ge_atTop 0)).exists
  have D0 := mul_nonneg (zero_le_one.trans H'.one_le) c0
  have k := abs_nonneg C₀
  refine fun a => ⟨D * |a| + D * |C₀| + (1 + D) * (51 * C * c + 1), ?_⟩
  filter_upwards [hc, hc', s] with j u u' ⟨n, s⟩ q x hx
  rw [low W h] at hx ⊢
  obtain ⟨p, p'⟩ := H_le h j
  rw [show W.L.e (cmT m.ms (up (θ j q)) x) = (W.L.e x).comap (ratM (up (θ j q))) by
    rw [← m.ε_e, ← m.ε_e, ← FieldMatrixRepresentation.nf_m, ← StableSubobjectModule.ε_comap]; exact congrArg _ (equiv_levelComap_eq_comap m.ms _ _)]
  have l := height_comap_le₂ T H' (Fl _) (head.2.2.1 _) (heightBound_mono u le_rfl p) (heightBound_mono u' le_rfl p) (hs_abs (s q) p') (mul_nonneg k p') hx.1
  have t := mul_le_mul_of_nonneg_left (two (X := B (F.L j)) ((one_mul _).trans_le n)) p'
  have r := mul_le_mul (le_abs_self a) t (by positivity) (abs_nonneg a)
  exact ⟨Arith.word_comap _ hx.1, by linarith [hx.2, mul_le_mul_of_nonneg_left t D0, mul_le_mul_of_nonneg_left t k]⟩

end TranscendenceDegreeOne.E
