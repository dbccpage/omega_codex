import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Tower.FiniteSpanOfInvariants
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Steps.DetectingSubgroup


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.To
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A) {K : Type} [Field K] [Algebra (Qb p) K] (f : ∀ l, Φ.J l → K)

open Classical in
def to_N_atEveryPrime (l : ℕ) (e : CrossedProductAtEveryPrime A) : Matrix (Φ.J l) (Φ.J l) (Qb p) :=
  Matrix.of fun i j => Classical.epsilon fun a : Qb p => Φ.N l e i j = algebraMap (Qb p) ℂ_[p] a

theorem to_N_map_atEveryPrime (l : ℕ) {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) : (to_N_atEveryPrime Φ l e).map (algebraMap (Qb p) ℂ_[p]) = Φ.N l e :=
  Matrix.ext fun i j => (Classical.epsilon_spec (levelMatrix_entry_algebraic₂_atEveryPrime _ l he i j)).symm

theorem to_N_eq_atEveryPrime (l : ℕ) {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) {N : Matrix (Φ.J l) (Φ.J l) (Qb p)}
    (h : Φ.N l e = N.map (algebraMap (Qb p) ℂ_[p])) : to_N_atEveryPrime Φ l e = N :=
  Matrix.map_injective (algebraMap (Qb p) ℂ_[p]).injective ((to_N_map_atEveryPrime Φ l he).trans h)

theorem to_N_mul_atEveryPrime (l : ℕ) {e e' : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) (he' : e' ∈ Φ.E0) :
    to_N_atEveryPrime Φ l (e * e') = to_N_atEveryPrime Φ l e * (to_N_atEveryPrime Φ l e').map (glAtEveryPrime e) := by
  refine to_N_eq_atEveryPrime Φ l (mul_mem he he') ?_
  rw [levelMatrix_mul₂_atEveryPrime _ l he he', Matrix.map_mul, to_N_map_atEveryPrime Φ l he, ← to_N_map_atEveryPrime Φ l he']
  congr 1
  ext i j
  exact padicAbsGalois_smul_coe _ _

theorem to_N_one_atEveryPrime (l : ℕ) {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) (h : Φ.N l e = 1) : to_N_atEveryPrime Φ l e = 1 :=
  to_N_eq_atEveryPrime Φ l he (h.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)

theorem to_N_inv_atEveryPrime (l : ℕ) {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) : (to_N_atEveryPrime Φ l e⁻¹).map (glAtEveryPrime e) * to_N_atEveryPrime Φ l e = 1 := by
  refine mul_eq_one_comm.1 ?_
  rw [← to_N_mul_atEveryPrime Φ l he (inv_mem he), mul_inv_cancel]
  exact to_N_one_atEveryPrime Φ l (one_mem _) (levelMatrix_inl_eq_one₄_atEveryPrime _ l (one_mem _))

def to_v_atEveryPrime {R : Type} [Field R] (i : Qb p →+* R) {l : ℕ} (N : Matrix (Φ.J l) (Φ.J l) (Qb p)) (w : Φ.J l → R) :
    Φ.J l → R := N.map i *ᵥ w

theorem to_v_map_atEveryPrime {R S : Type} [Field R] [Field S] (i : Qb p →+* R) (i' : Qb p →+* S) (g : R →+* S) (σ : Qb p →+* Qb p)
    (h : ∀ s, g (i s) = i' (σ s)) {l : ℕ} (N : Matrix (Φ.J l) (Φ.J l) (Qb p)) (w : Φ.J l → R) (j : Φ.J l) :
    g (to_v_atEveryPrime Φ i N w j) = to_v_atEveryPrime Φ i' (N.map σ) (fun k => g (w k)) j := by
  simp only [to_v_atEveryPrime, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, h]

theorem to_v_mul_atEveryPrime {R : Type} [Field R] (i : Qb p →+* R) {l : ℕ} (N N' : Matrix (Φ.J l) (Φ.J l) (Qb p)) (w : Φ.J l → R) :
    to_v_atEveryPrime Φ i (N * N') w = to_v_atEveryPrime Φ i N (to_v_atEveryPrime Φ i N' w) := by
  simp only [to_v_atEveryPrime, Matrix.map_mul, Matrix.mulVec_mulVec]

theorem to_v_one_atEveryPrime {R : Type} [Field R] (i : Qb p →+* R) {l : ℕ} (w : Φ.J l → R) : to_v_atEveryPrime Φ i 1 w = w := by
  rw [to_v_atEveryPrime, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem levelAction_eq_matrixAction_atEveryPrime (l : ℕ) {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) (w : Φ.J l → Φ.C 0) :
    Φ.nv l e w = to_v_atEveryPrime Φ (algebraMap (Qb p) (Φ.C 0)) (to_N_atEveryPrime Φ l e) w := by
  rw [ScAtEveryPrime.nv, ← to_N_map_atEveryPrime Φ l he, Matrix.map_map]
  rfl

def to_Rel_atEveryPrime {R : Type} [Field R] (i : Qb p →+* R) (w : ∀ l, Φ.J l → R) (e : CrossedProductAtEveryPrime A) (g : K →+* R) : Prop :=
  (∀ s, g (algebraMap (Qb p) K s) = i (glAtEveryPrime e s)) ∧ ∀ l, to_v_atEveryPrime Φ i (to_N_atEveryPrime Φ l e) (fun j => g (f l j)) = w l

theorem to_rel_f_atEveryPrime {R : Type} [Field R] {i : Qb p →+* R} {w : ∀ l, Φ.J l → R} {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) {g : K →+* R}
    (h : to_Rel_atEveryPrime Φ f i w e g) (l : ℕ) (j : Φ.J l) : g (f l j) = to_v_atEveryPrime Φ i ((to_N_atEveryPrime Φ l e⁻¹).map (glAtEveryPrime e)) (w l) j := by
  rw [← h.2 l, ← to_v_mul_atEveryPrime, to_N_inv_atEveryPrime Φ l he, to_v_one_atEveryPrime]
variable (hf : IntermediateField.adjoin (Qb p) {u : K | ∃ l j, u = f l j} = ⊤)
include hf

theorem to_ind_atEveryPrime (P : K → Prop) (h1 : ∀ s, P (algebraMap (Qb p) K s)) (h2 : ∀ l j, P (f l j))
    (h3 : ∀ x y, P x → P y → P (x + y)) (h4 : ∀ x y, P x → P y → P (x * y)) (h5 : ∀ x, P x → P x⁻¹) (z : K) : P z := by
  have hz : z ∈ IntermediateField.adjoin (Qb p) {u : K | ∃ l j, u = f l j} := hf ▸ IntermediateField.mem_top
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨l, j, rfl⟩ := hx; exact h2 l j
  | algebraMap x => exact h1 x
  | add x y _ _ hx hy => exact h3 x y hx hy
  | inv x _ hx => exact h5 x hx
  | mul x y _ _ hx hy => exact h4 x y hx hy

theorem to_uniq_atEveryPrime {R : Type} [Field R] {i : Qb p →+* R} {w : ∀ l, Φ.J l → R} {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0)
    {g g' : K →+* R} (h : to_Rel_atEveryPrime Φ f i w e g) (h' : to_Rel_atEveryPrime Φ f i w e g') : g = g' :=
  RingHom.ext (to_ind_atEveryPrime Φ f hf _ (fun s => (h.1 s).trans (h'.1 s).symm)
    (fun l j => (to_rel_f_atEveryPrime Φ f he h l j).trans (to_rel_f_atEveryPrime Φ f he h' l j).symm)
    (fun x y a b => by rw [map_add, map_add, a, b]) (fun x y a b => by rw [map_mul, map_mul, a, b])
    fun x a => by rw [map_inv₀, map_inv₀, a])

theorem to_mk_atEveryPrime {R : Type} [Field R] (i : Qb p →+* R) {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) (t g : K →+* R)
    (ht : ∀ s, t (algebraMap (Qb p) K s) = i s) (hg : to_Rel_atEveryPrime Φ f i (fun l j => t (f l j)) e g) :
    ∃ α : RingAut K, to_Rel_atEveryPrime Φ f (algebraMap (Qb p) K) f e α.toRingHom ∧ ∀ u, g u = t (α u) := by
  have tv : ∀ {l : ℕ} (N : Matrix (Φ.J l) (Φ.J l) (Qb p)) (w : Φ.J l → K) (j : Φ.J l),
      t (to_v_atEveryPrime Φ (algebraMap (Qb p) K) N w j) = to_v_atEveryPrime Φ i N (fun k => t (w k)) j := fun N w j =>
    to_v_map_atEveryPrime Φ _ i t (RingHom.id _) ht N w j
  have h1 : ∀ u, g u ∈ t.fieldRange := to_ind_atEveryPrime Φ f hf _ (fun s => ⟨_, (ht _).trans (hg.1 s).symm⟩)
    (fun l j => ⟨_, (tv _ _ j).trans (to_rel_f_atEveryPrime Φ f he hg l j).symm⟩)
    (fun x y a b => map_add g x y ▸ add_mem a b) (fun x y a b => map_mul g x y ▸ mul_mem a b)
    fun x a => map_inv₀ g x ▸ inv_mem a
  have h2 : ∀ u, t u ∈ g.fieldRange := to_ind_atEveryPrime Φ f hf _
    (fun s => ⟨algebraMap (Qb p) K ((glAtEveryPrime e).symm s), by rw [hg.1, ht, AlgEquiv.apply_symm_apply]⟩)
    (fun l j => by
      rw [show t (f l j) = _ from (congrFun (hg.2 l) j).symm]
      change ∑ k, i (to_N_atEveryPrime Φ l e j k) * g (f l k) ∈ _
      exact Subfield.sum_mem _ fun k _ => Subfield.mul_mem _ (RingHom.mem_fieldRange.2
        ⟨algebraMap (Qb p) K ((glAtEveryPrime e).symm (to_N_atEveryPrime Φ l e j k)), by rw [hg.1, AlgEquiv.apply_symm_apply]⟩)
        (RingHom.mem_fieldRange.2 ⟨_, rfl⟩))
    (fun x y a b => map_add t x y ▸ add_mem a b) (fun x y a b => map_mul t x y ▸ mul_mem a b)
    fun x a => map_inv₀ t x ▸ inv_mem a
  choose a ha using h1
  let α : K →+* K :=
    { toFun := a
      map_one' := t.injective (by rw [ha, map_one, map_one])
      map_mul' := fun x y => t.injective (by rw [map_mul, ha, ha, ha, map_mul])
      map_zero' := t.injective (by rw [ha, map_zero, map_zero])
      map_add' := fun x y => t.injective (by rw [map_add, ha, ha, ha, map_add]) }
  refine ⟨RingEquiv.ofBijective α ⟨α.injective, fun w => ?_⟩, ⟨fun s => t.injective ?_,
    fun l => funext fun j => t.injective ?_⟩, fun u => (ha u).symm⟩
  · obtain ⟨u, hu⟩ := h2 w
    exact ⟨u, t.injective ((ha u).trans hu)⟩
  · exact (ha _).trans ((hg.1 s).trans (ht _).symm)
  · refine (tv _ _ j).trans (Eq.trans ?_ (congrFun (hg.2 l) j))
    exact congrFun (congrArg _ (funext fun k => ha _)) j

omit hf in
theorem to_comp_atEveryPrime {R S : Type} [Field R] [Field S] [Algebra (Qb p) R] {i : Qb p →+* S} {w : ∀ l, Φ.J l → R}
    {w' : ∀ l, Φ.J l → S} {e e' : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) (he' : e' ∈ Φ.E0) {g : R →+* S} {g' : K →+* R}
    (h : to_Rel_atEveryPrime Φ w i w' e g) (h' : to_Rel_atEveryPrime Φ f (algebraMap (Qb p) R) w e' g') :
    to_Rel_atEveryPrime Φ f i w' (e * e') (g.comp g') := by
  refine ⟨fun s => by rw [RingHom.comp_apply, h'.1, h.1]; rfl, fun l => ?_⟩
  rw [to_N_mul_atEveryPrime Φ l he he', to_v_mul_atEveryPrime, ← h.2 l]
  congr 1
  funext j
  rw [← h'.2 l]
  exact (to_v_map_atEveryPrime Φ _ i g (glAtEveryPrime e : Qb p →+* Qb p) h.1 _ _ j).symm

omit hf in
theorem to_inv_atEveryPrime {R : Type} [Field R] [Algebra (Qb p) R] {w : ∀ l, Φ.J l → R} {e : CrossedProductAtEveryPrime A} (he : e ∈ Φ.E0) {g : K ≃+* R}
    (h : to_Rel_atEveryPrime Φ f (algebraMap (Qb p) R) w e g.toRingHom) :
    to_Rel_atEveryPrime Φ w (algebraMap (Qb p) K) f e⁻¹ g.symm.toRingHom := by
  refine ⟨fun s => g.injective ?_, fun l => funext fun j => g.injective ?_⟩
  · exact (g.apply_symm_apply _).trans ((congrArg _ (AlgEquiv.apply_symm_apply (glAtEveryPrime e) s).symm).trans (h.1 _).symm)
  · refine (to_v_map_atEveryPrime Φ _ _ g.toRingHom (glAtEveryPrime e : Qb p →+* Qb p) h.1 _ _ j).trans ?_
    refine Eq.trans ?_ (to_rel_f_atEveryPrime Φ f he h l j).symm
    exact congrFun (congrArg _ (funext fun k => g.apply_symm_apply _)) j

omit hf in
def to_E_atEveryPrime : Subgroup (CrossedProductAtEveryPrime A) where
  carrier := {e | e ∈ Φ.E0 ∧ ∃ α : RingAut K, to_Rel_atEveryPrime Φ f (algebraMap (Qb p) K) f e α.toRingHom}
  mul_mem' := fun ⟨a, α, h⟩ ⟨b, β, h'⟩ => ⟨mul_mem a b, α * β, to_comp_atEveryPrime Φ f a b h h'⟩
  one_mem' := ⟨one_mem _, 1, fun _ => rfl, fun l => by
    rw [to_N_one_atEveryPrime Φ l (one_mem _) (levelMatrix_inl_eq_one₄_atEveryPrime _ l (one_mem _)), to_v_one_atEveryPrime]; rfl⟩
  inv_mem' := fun ⟨a, α, h⟩ => ⟨inv_mem a, α⁻¹, to_inv_atEveryPrime Φ f a h⟩

def to_act_atEveryPrime : to_E_atEveryPrime Φ f →* RingAut K := MonoidHom.mk' (fun e => e.2.2.choose) fun e e' =>
  RingEquiv.toRingHom_injective (to_uniq_atEveryPrime Φ f hf (e * e').2.1 (e * e').2.2.choose_spec
    (to_comp_atEveryPrime Φ f e.2.1 e'.2.1 e.2.2.choose_spec e'.2.2.choose_spec))

theorem to_act_rel_atEveryPrime (e : to_E_atEveryPrime Φ f) : to_Rel_atEveryPrime Φ f (algebraMap (Qb p) K) f e (to_act_atEveryPrime Φ f hf e).toRingHom :=
  e.2.2.choose_spec

theorem to_act_f_atEveryPrime (e : to_E_atEveryPrime Φ f) (l : ℕ) (h : Φ.N l e = 1) (j : Φ.J l) : to_act_atEveryPrime Φ f hf e (f l j) = f l j := by
  have := (to_act_rel_atEveryPrime Φ f hf e).2 l
  rw [to_N_one_atEveryPrime Φ l e.2.1 h, to_v_one_atEveryPrime] at this
  exact congrFun this j

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.To

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.To
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A) {K : Type} [Field K] [Algebra (Qb p) K] (f : ∀ l, Φ.J l → K)

theorem to_anti_atEveryPrime {l m : ℕ} (h : l ≤ m) : Φ.V m ≤ Φ.V l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (scale_subgroup_succ_le_atEveryPrime _ _).trans ih

def factorSystemOpenSubgroup₂AtEveryPrime (l : ℕ) : Subgroup (padicAbsGaloisGroup p) := Classical.choose (A.co_small (Φ.V l) (exists_pair_foxDerivationMatrix₂_atEveryPrime (Φ.M l)).1)

theorem isOpen_factorSystemOpenSubgroup₂_atEveryPrime (l : ℕ) : IsOpen (factorSystemOpenSubgroup₂AtEveryPrime Φ l : Set (padicAbsGaloisGroup p)) :=
  (Classical.choose_spec (A.co_small (Φ.V l) (exists_pair_foxDerivationMatrix₂_atEveryPrime (Φ.M l)).1)).1

theorem factorSystem_mem_levelSubgroup₂_atEveryPrime (l : ℕ) : ∀ s t : A.G1, (s : padicAbsGaloisGroup p) ∈ factorSystemOpenSubgroup₂AtEveryPrime Φ l → (t : padicAbsGaloisGroup p) ∈ factorSystemOpenSubgroup₂AtEveryPrime Φ l →
    A.co s t ∈ Φ.V l :=
  (Classical.choose_spec (A.co_small (Φ.V l) (exists_pair_foxDerivationMatrix₂_atEveryPrime (Φ.M l)).1)).2.2

def to_G_atEveryPrime (l : ℕ) (U : Subgroup (padicAbsGaloisGroup p)) : Subgroup (CrossedProductAtEveryPrime A) where
  carrier := {e | e ∈ Φ.E0 ∧ e.left ∈ Φ.V l ∧ glAtEveryPrime e ∈ U ⊓ factorSystemOpenSubgroup₂AtEveryPrime Φ l}
  mul_mem' := fun {e e'} ⟨a, b, c⟩ ⟨a', b', c'⟩ => ⟨mul_mem a a', by
    have := mul_mem (mul_mem (Φ.N_eq l e a _ b').1 b) (factorSystem_mem_levelSubgroup₂_atEveryPrime Φ l _ _ c.2 c'.2)
    simpa [cjAtEveryPrime] using this, mul_mem c c'⟩
  one_mem' := ⟨one_mem _, one_mem _, one_mem _⟩
  inv_mem' := fun {e} ⟨a, b, c⟩ => ⟨inv_mem a, by
    have hci : ((e.right⁻¹ : A.G1) : padicAbsGaloisGroup p) ∈ factorSystemOpenSubgroup₂AtEveryPrime Φ l := by
      rw [Subgroup.coe_inv]; exact inv_mem c.2
    have := mul_mem (Φ.N_eq l e⁻¹ (inv_mem a) _ (inv_mem b)).1 (inv_mem (factorSystem_mem_levelSubgroup₂_atEveryPrime Φ l _ _ hci c.2))
    simpa [cjAtEveryPrime] using this, inv_mem c⟩

theorem to_G_nhds_atEveryPrime (l : ℕ) {U : Subgroup (padicAbsGaloisGroup p)} (hU : IsOpen (U : Set (padicAbsGaloisGroup p))) (e : CrossedProductAtEveryPrime A) :
    ∀ᶠ q : X.F × A.G1 in 𝓝 (e.left, e.right), e⁻¹ * ⟨q.1, q.2⟩ ∈ to_G_atEveryPrime Φ l U := by
  have c1 : Continuous fun q : X.F × A.G1 => (e⁻¹ * ⟨q.1, q.2⟩ : CrossedProductAtEveryPrime A).left := by
    show Continuous fun q : X.F × A.G1 => e⁻¹.left * A.ρ1 e⁻¹.right q.1 * A.co e⁻¹.right q.2
    refine (continuous_const.mul ?_).mul ?_
    · exact A.cont.comp (continuous_const.prodMk continuous_fst)
    · exact A.co_cont.comp (continuous_const.prodMk continuous_snd)
  have c2 : Continuous fun q : X.F × A.G1 => glAtEveryPrime (e⁻¹ * ⟨q.1, q.2⟩ : CrossedProductAtEveryPrime A) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_snd)
  have e1 : e⁻¹ * ⟨e.left, e.right⟩ = 1 := inv_mul_cancel e
  filter_upwards [((exists_pair_foxDerivationMatrix₂_atEveryPrime (Φ.M l)).1.preimage c1).mem_nhds (by simp only [Set.mem_preimage, e1]; exact one_mem _),
    (((hU.inter (isOpen_factorSystemOpenSubgroup₂_atEveryPrime Φ l)).inter Φ.U0_open).preimage c2).mem_nhds
      (by simp only [Set.mem_preimage, e1]; exact ⟨⟨one_mem _, one_mem _⟩, one_mem _⟩)]
    with q h1 h2
  exact ⟨(Φ.mem0 _).2 ⟨scale_subgroup_le_zero_atEveryPrime _ l h1, h2.2⟩, h1, h2.1⟩
variable (hf : IntermediateField.adjoin (Qb p) {u : K | ∃ l j, u = f l j} = ⊤)
include hf

theorem exists_open_subgroup_fixing_atEveryPrime (z : K) : ∃ (l : ℕ) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ e : to_E_atEveryPrime Φ f, (e : CrossedProductAtEveryPrime A) ∈ to_G_atEveryPrime Φ l U → to_act_atEveryPrime Φ f hf e z = z := by
  have two : ∀ (x y : K) (op : K), (∀ α : RingAut K, α x = x → α y = y → α op = op) →
      (∃ (l : ℕ) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
        ∀ e : to_E_atEveryPrime Φ f, (e : CrossedProductAtEveryPrime A) ∈ to_G_atEveryPrime Φ l U → to_act_atEveryPrime Φ f hf e x = x) →
      (∃ (l : ℕ) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
        ∀ e : to_E_atEveryPrime Φ f, (e : CrossedProductAtEveryPrime A) ∈ to_G_atEveryPrime Φ l U → to_act_atEveryPrime Φ f hf e y = y) →
      ∃ (l : ℕ) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
        ∀ e : to_E_atEveryPrime Φ f, (e : CrossedProductAtEveryPrime A) ∈ to_G_atEveryPrime Φ l U → to_act_atEveryPrime Φ f hf e op = op :=
    fun x y op h ⟨l, U, a, b⟩ ⟨m, U', a', b'⟩ => ⟨max l m, U ⊓ U' ⊓ (factorSystemOpenSubgroup₂AtEveryPrime Φ l ⊓ factorSystemOpenSubgroup₂AtEveryPrime Φ m),
      (a.inter a').inter ((isOpen_factorSystemOpenSubgroup₂_atEveryPrime Φ l).inter (isOpen_factorSystemOpenSubgroup₂_atEveryPrime Φ m)), fun e he => h _
      (b e ⟨he.1, to_anti_atEveryPrime Φ (le_max_left _ _) he.2.1, ⟨he.2.2.1.1.1, he.2.2.1.2.1⟩⟩)
      (b' e ⟨he.1, to_anti_atEveryPrime Φ (le_max_right _ _) he.2.1, ⟨he.2.2.1.1.2, he.2.2.1.2.2⟩⟩)⟩
  refine to_ind_atEveryPrime Φ f hf (fun z => ∃ (l : ℕ) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ e : to_E_atEveryPrime Φ f, (e : CrossedProductAtEveryPrime A) ∈ to_G_atEveryPrime Φ l U → to_act_atEveryPrime Φ f hf e z = z) (fun s => ⟨0, MulAction.stabilizer _ s, stabilizer_isOpen_of_isIntegral s, fun e he => ?_⟩)
    (fun l j => ?_) (fun x y => two x y _ fun α a b => by rw [map_add, a, b])
    (fun x y => two x y _ fun α a b => by rw [map_mul, a, b])
    (fun x h => two x x _ (fun α a _ => by rw [map_inv₀, a]) h h) z
  · exact ((to_act_rel_atEveryPrime Φ f hf e).1 s).trans (congrArg _ he.2.2.1)
  · obtain ⟨U, h1, -, h2⟩ := exists_open_subgroup_levelMatrix_eq_one₃_atEveryPrime Φ.toScAtEveryPrime l
    exact ⟨l, U, h1, fun e he => to_act_f_atEveryPrime Φ f hf e l (h2 e he.2.1 he.2.2.1).2 j⟩

theorem to_cont_atEveryPrime (z : K) : ∃ (l : ℕ) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ e : to_E_atEveryPrime Φ f, (e : CrossedProductAtEveryPrime A).left ∈ Φ.V l → glAtEveryPrime (e : CrossedProductAtEveryPrime A) ∈ U → to_act_atEveryPrime Φ f hf e z = z := by
  obtain ⟨l, U, h1, h2⟩ := exists_open_subgroup_fixing_atEveryPrime Φ f hf z
  exact ⟨l, U ⊓ factorSystemOpenSubgroup₂AtEveryPrime Φ l, h1.inter (isOpen_factorSystemOpenSubgroup₂_atEveryPrime Φ l), fun e a b => h2 e ⟨e.2.1, a, b⟩⟩

theorem to_closed_atEveryPrime : IsClosed {q : X.F × A.G1 | (⟨q.1, q.2⟩ : CrossedProductAtEveryPrime A) ∈ to_E_atEveryPrime Φ f} := by
  refine isClosed_of_closure_subset fun q hq => ?_
  set S := {q : X.F × A.G1 | (⟨q.1, q.2⟩ : CrossedProductAtEveryPrime A) ∈ to_E_atEveryPrime Φ f}
  haveI : (𝓝[S] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq
  let e : CrossedProductAtEveryPrime A := ⟨q.1, q.2⟩
  have hS : ∀ᶠ r in 𝓝[S] q, r ∈ S := self_mem_nhdsWithin
  have hG : ∀ (l : ℕ) {U : Subgroup (padicAbsGaloisGroup p)}, IsOpen (U : Set (padicAbsGaloisGroup p)) →
      ∀ᶠ r : X.F × A.G1 in 𝓝[S] q, e⁻¹ * ⟨r.1, r.2⟩ ∈ to_G_atEveryPrime Φ l U := fun l U hU =>
    (to_G_nhds_atEveryPrime Φ l hU e).filter_mono nhdsWithin_le_nhds
  have he : e ∈ Φ.E0 := by
    obtain ⟨r, h1, h2⟩ := (hS.and (hG 0 (U := ⊤) isOpen_univ)).exists
    have := mul_mem h1.1 (inv_mem h2.1)
    rwa [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
  have hw : ∀ z, ∃ w, ∀ᶠ r in 𝓝[S] q, ∀ h : r ∈ S, to_act_atEveryPrime Φ f hf ⟨_, h⟩ z = w := fun z => by
    obtain ⟨l, U, h1, h2⟩ := exists_open_subgroup_fixing_atEveryPrime Φ f hf z
    obtain ⟨r0, a1, a2⟩ := (hS.and (hG l h1)).exists
    refine ⟨to_act_atEveryPrime Φ f hf ⟨_, a1⟩ z, (hG l h1).mono fun r hr h => ?_⟩
    have := h2 (⟨_, a1⟩⁻¹ * ⟨_, h⟩) (by
      have := mul_mem (inv_mem a2) hr
      simpa [mul_assoc] using this)
    rw [map_mul, map_inv, RingAut.mul_apply] at this
    exact ((to_act_atEveryPrime Φ f hf ⟨_, a1⟩).symm_apply_eq.1 this)
  choose w hw using hw
  have key : ∀ (x y : K), (∀ᶠ r in 𝓝[S] q, r ∈ S → x = y) → x = y := fun x y h =>
    let ⟨_, h1, h2⟩ := (hS.and h).exists; h2 h1
  let g : K →+* K :=
    { toFun := w
      map_one' := key _ _ ((hw 1).mono fun r a h => by rw [← a h, map_one])
      map_mul' := fun x y => key _ _ (by
        filter_upwards [hw (x * y), hw x, hw y] with r a b c h using by rw [← a h, ← b h, ← c h, map_mul])
      map_zero' := key _ _ ((hw 0).mono fun r a h => by rw [← a h, map_zero])
      map_add' := fun x y => key _ _ (by
        filter_upwards [hw (x + y), hw x, hw y] with r a b c h using by rw [← a h, ← b h, ← c h, map_add]) }
  have hg : to_Rel_atEveryPrime Φ f (algebraMap (Qb p) K) f e g := by
    refine ⟨fun s => key _ _ ?_, fun l => funext fun j => key _ _ ?_⟩
    · filter_upwards [hw (algebraMap (Qb p) K s), hG 0 (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) s)] with r a b h
      refine (a h).symm.trans (((to_act_rel_atEveryPrime Φ f hf ⟨_, h⟩).1 s).trans (congrArg _ ?_))
      exact (glAtEveryPrime e).symm_apply_eq.1 b.2.2.1
    · obtain ⟨U, h1, -, h2⟩ := exists_open_subgroup_levelMatrix_eq_one₃_atEveryPrime Φ.toScAtEveryPrime l
      filter_upwards [eventually_all.2 fun k => hw (f l k), hG l h1] with r a b h
      have e1 := to_N_mul_atEveryPrime Φ l he b.1
      rw [mul_inv_cancel_left, to_N_one_atEveryPrime Φ l b.1 (h2 _ b.2.1 b.2.2.1).2, Matrix.map_one _ (map_zero _) (map_one _),
        mul_one] at e1
      rw [← e1]
      refine Eq.trans ?_ (congrFun ((to_act_rel_atEveryPrime Φ f hf ⟨_, h⟩).2 l) j)
      exact congrFun (congrArg _ (funext fun k => (a k h).symm)) j
  obtain ⟨α, h1, -⟩ := to_mk_atEveryPrime Φ f hf _ he (RingHom.id K) g (fun _ => rfl) hg
  exact ⟨he, α, h1⟩

theorem to_img_atEveryPrime (hI : InAtEveryPrime p) (hyy : LimitPointPropertiesAtEveryPrime p) (hcnt : OrbitCountBoundAtEveryPrime p) (hG : G0AtEveryPrime X) {a : Φ.J 0} (τ : K →+* Φ.C 0)
    (hτ : Φ.IsEmbeddingOverAlgClosure τ) (hch : Φ.Chain a fun l j => τ (f l j)) (l : ℕ) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ σ ∈ U, ∃ e : to_E_atEveryPrime Φ f, (e : CrossedProductAtEveryPrime A).left ∈ Φ.V l ∧ glAtEveryPrime (e : CrossedProductAtEveryPrime A) = σ := by
  classical
  let Z : Subgroup A.G1 := (to_E_atEveryPrime Φ f ⊓ to_G_atEveryPrime Φ l ⊤).map AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.rightHom
  let U1 : Subgroup A.G1 := (Φ.U0 ⊓ factorSystemOpenSubgroup₂AtEveryPrime Φ l).subgroupOf A.G1
  haveI : CompactSpace A.G1 := isCompact_iff_compactSpace.1 (A.G1.isClosed_of_isOpen A.G1_open).isCompact
  have hZc : IsClosed (Z : Set A.G1) := by
    have := isClosedMap_snd_of_compactSpace _ ((to_closed_atEveryPrime Φ f hf).inter
      (((Φ.V l).isClosed_of_isOpen (exists_pair_foxDerivationMatrix₂_atEveryPrime (Φ.M l)).1).preimage continuous_fst) |>.inter
      (((factorSystemOpenSubgroup₂AtEveryPrime Φ l).isClosed_of_isOpen (isOpen_factorSystemOpenSubgroup₂_atEveryPrime Φ l)).preimage (continuous_subtype_val.comp continuous_snd)))
    convert this using 1
    exact Set.ext fun σ => ⟨fun ⟨e, h, h'⟩ => ⟨(e.left, e.right), ⟨⟨h.1, h.2.2.1⟩, h.2.2.2.2⟩, h'⟩,
      fun ⟨q, h, h'⟩ => ⟨⟨q.1, q.2⟩, ⟨h.1.1, h.1.1.1, h.1.2, trivial, h.2⟩, h'⟩⟩
  have hle : Z ≤ U1 := fun σ ⟨e, h, h'⟩ => h' ▸
    (show ((e.right : A.G1) : padicAbsGaloisGroup p) ∈ Φ.U0 ⊓ factorSystemOpenSubgroup₂AtEveryPrime Φ l from ⟨((Φ.mem0 e).1 h.1.1).2, h.2.2.2.2⟩)
  have hn : ∀ i j : Φ.J 0, ‖(1 : Matrix (Φ.J 0) (Φ.J 0) ℂ_[p]) i j‖ ≤ 1 := fun i j => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have hfin : Finite (U1 ⧸ Z.subgroupOf U1) := by
    by_contra hc
    haveI := not_finite_iff_infinite.1 hc
    let s : Fin (Φ.M l).R → U1 := fun i => ((Infinite.natEmbedding (U1 ⧸ Z.subgroupOf U1) i).out)
    let e : Fin (Φ.M l).R → CrossedProductAtEveryPrime A := fun i => AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inr (s i)
    have he : ∀ i, e i ∈ Φ.E0 := fun i => (Φ.mem0 _).2 ⟨one_mem _, (s i).2.1⟩
    choose γ0 g1 g2 g3 g4 using fun i => (hI.emb _ _ (Φ.z 0).G (Φ.z 0).G (glAtEveryPrime (e i)) 1 1 hn hn (mul_one _)).1
    let γ := fun i => RingEquiv.ofBijective (γ0 i) ⟨(γ0 i).injective, g4 i (mul_one _)⟩
    have hs : ∀ i s, γ0 i (algebraMap (Qb p) (Φ.C 0) s) = algebraMap (Qb p) (Φ.C 0) (glAtEveryPrime (e i) s) := fun i s =>
      (g2 i _).trans (congrArg _ (padicAbsGalois_smul_coe _ _))
    have hι : ∀ m j, τ (f m (Φ.ι0 m j)) = τ (f 0 j) := fun m j => by
      induction m with
      | zero => rfl
      | succ m ih => exact ((hch m).2 _).trans ih
    let y : Fin (Φ.M l).R → ∀ m, Φ.J m → Φ.C 0 := fun i m => Φ.nv m (e i) fun j => γ0 i (τ (f m j))
    have hy : ∀ i, Φ.Chain a (y i) := fun i m => by
      have h1 := (hyy X A hG Φ a m).2 _ (hch m).1
      refine ⟨h1.1 _ (he i) K (f m) τ ((γ0 i).comp τ) hτ (fun _ => rfl) (fun s => (congrArg _ (hτ s)).trans (hs i s)) ?_,
        fun j => (levelMatrix_action_succ_restrict_atEveryPrime _ m (he i) _ j).trans (by simp only [(hch m).2, y])⟩
      have := congrArg (γ0 i) h1.2.2.2.2.1
      simpa [g3, Matrix.one_apply, apply_ite] using this
    refine absurd ((hcnt X A hG Φ a).2.1 l _ y hy fun i j v hv h => ?_) (lt_irrefl _)
    have hv0 := (inl_mem_iff_mem_level_zero_atEveryPrime Φ.toScAtEveryPrime v).2 (scale_subgroup_le_zero_atEveryPrime _ l hv)
    have r1 : to_Rel_atEveryPrime Φ f (algebraMap (Qb p) (Φ.C 0)) (y j) (AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl v * e i) ((γ0 i).comp τ) :=
      ⟨fun s => (congrArg _ (hτ s)).trans (hs i s), fun m => by
        rw [h m, to_N_mul_atEveryPrime Φ m hv0 (he i), to_v_mul_atEveryPrime, ScAtEveryPrime.nF, levelAction_eq_matrixAction_atEveryPrime Φ m hv0]
        simp only [y, levelAction_eq_matrixAction_atEveryPrime Φ m (he i)]
        rfl⟩
    have r2 : to_Rel_atEveryPrime Φ (fun m k => τ (f m k)) (algebraMap (Qb p) (Φ.C 0)) (y j) (e j) (γ j).toRingHom :=
      ⟨hs j, fun m => (levelAction_eq_matrixAction_atEveryPrime Φ m (he j) _).symm⟩
    have r3 := to_comp_atEveryPrime Φ f (inv_mem (he j)) (mul_mem hv0 (he i)) (to_inv_atEveryPrime Φ _ (he j) r2) r1
    have hm := mul_mem (inv_mem (he j)) (mul_mem hv0 (he i))
    obtain ⟨α, h1, -⟩ := to_mk_atEveryPrime Φ f hf (algebraMap (Qb p) (Φ.C 0)) hm τ _ hτ r3
    have hz : ((s j)⁻¹ * s i : U1) ∈ Z.subgroupOf U1 := ⟨_, ⟨⟨hm, α, h1⟩, (to_G_atEveryPrime Φ l ⊤).mul_mem
      ((to_G_atEveryPrime Φ l ⊤).inv_mem ⟨he j, one_mem _, trivial, (s j).2.2⟩)
      ((to_G_atEveryPrime Φ l ⊤).mul_mem ⟨hv0, hv, trivial, one_mem _⟩ ⟨he i, one_mem _, trivial, (s i).2.2⟩)⟩, by simp [e]⟩
    have := QuotientGroup.eq.2 hz
    simp only [s, QuotientGroup.out_eq'] at this
    exact Fin.ext ((Infinite.natEmbedding _).injective this).symm
  haveI : U1.FiniteIndex := by
    haveI := Subgroup.quotient_finite_of_isOpen U1
      ((Φ.U0_open.inter (isOpen_factorSystemOpenSubgroup₂_atEveryPrime Φ l)).preimage continuous_subtype_val)
    exact Subgroup.finiteIndex_of_finite_quotient
  haveI : Z.FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index hle]
    exact mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.FiniteIndex.index_ne_zero⟩
  refine ⟨Z.map A.G1.subtype, A.G1_open.isOpenMap_subtype_val _ (Z.isOpen_of_isClosed_of_finiteIndex hZc), ?_⟩
  rintro _ ⟨_, ⟨e, h, rfl⟩, rfl⟩
  exact ⟨⟨e, h.1⟩, h.2.2.1, rfl⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.To

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.To
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Nl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A) {K : Type} [Field K] [Algebra (Qb p) K] (f : ∀ l, Φ.J l → K)
  (hf : IntermediateField.adjoin (Qb p) {u : K | ∃ l j, u = f l j} = ⊤)
include hf

theorem to_max_atEveryPrime {v : X.F} (hv : v ∈ Φ.V 0) (t g : K →+* Φ.C 0) (ht : Φ.IsEmbeddingOverAlgClosure t) (hg : Φ.IsEmbeddingOverAlgClosure g)
    (h : ∀ l, Φ.nF l v (fun j => g (f l j)) = fun j => t (f l j)) :
    ∃ h : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl v ∈ to_E_atEveryPrime Φ f, ∀ u, g u = t (to_act_atEveryPrime Φ f hf ⟨_, h⟩ u) := by
  have hv0 := (inl_mem_iff_mem_level_zero_atEveryPrime Φ.toScAtEveryPrime v).2 hv
  obtain ⟨α, h1, h2⟩ := to_mk_atEveryPrime Φ f hf (algebraMap (Qb p) (Φ.C 0)) hv0 t g ht
    ⟨hg, fun l => (levelAction_eq_matrixAction_atEveryPrime Φ l hv0 _).symm.trans (h l)⟩
  refine ⟨⟨hv0, α, h1⟩, fun u => (h2 u).trans (congrArg t ?_)⟩
  exact DFunLike.congr_fun (to_uniq_atEveryPrime Φ f hf hv0 h1 (to_act_rel_atEveryPrime Φ f hf ⟨_, hv0, α, h1⟩)) u

theorem levelAction_embedding_act_eq_atEveryPrime (t : K →+* Φ.C 0) (ht : Φ.IsEmbeddingOverAlgClosure t) (e : to_E_atEveryPrime Φ f) (l : ℕ) :
    Φ.nv l e (fun j => t (to_act_atEveryPrime Φ f hf e (f l j))) = fun j => t (f l j) := by
  funext j
  rw [levelAction_eq_matrixAction_atEveryPrime Φ l e.2.1, ← congrFun ((to_act_rel_atEveryPrime Φ f hf e).2 l) j]
  exact (to_v_map_atEveryPrime Φ (algebraMap (Qb p) K) (algebraMap (Qb p) (Φ.C 0)) t (RingHom.id _) ht _ _ j).symm
variable [Algebra (RatFunc (Qb p)) K] [IsScalarTower (Qb p) (RatFunc (Qb p)) K] {j0 : Φ.J 0}
  (hx : algebraMap (RatFunc (Qb p)) K RatFunc.X = f 0 j0)
include hx

theorem act_ratFunc_eq_of_right_eq_one_atEveryPrime (e : to_E_atEveryPrime Φ f) (he : (e : CrossedProductAtEveryPrime A).right = 1) (r : RatFunc (Qb p)) :
    to_act_atEveryPrime Φ f hf e (algebraMap (RatFunc (Qb p)) K r) = algebraMap (RatFunc (Qb p)) K r := by
  have h1 : ∀ q : Polynomial (Qb p), to_act_atEveryPrime Φ f hf e (algebraMap (RatFunc (Qb p)) K (algebraMap _ _ q)) =
      algebraMap (RatFunc (Qb p)) K (algebraMap _ _ q) := fun q => by
    induction q using Polynomial.induction_on with
    | C s =>
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
      refine ((to_act_rel_atEveryPrime Φ f hf e).1 s).trans ?_
      rw [glAtEveryPrime, he]
      rfl
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial n s h =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, map_mul, h, RatFunc.algebraMap_X, hx,
        to_act_f_atEveryPrime Φ f hf e 0 (Φ.N_zero _ e.2.1)]
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀, h1, h1]

theorem to_fin_atEveryPrime (hyy : LimitPointPropertiesAtEveryPrime p) (hcnt : OrbitCountBoundAtEveryPrime p) (hG : G0AtEveryPrime X) {a : Φ.J 0} (τ : K →+* Φ.C 0)
    (hτ : Φ.IsEmbeddingOverAlgClosure τ) (hch : Φ.Chain a fun l j => τ (f l j)) [Algebra.IsAlgebraic (RatFunc (Qb p)) K] :
    ∃ B : Finset K, ∀ z : K, (∀ e : to_E_atEveryPrime Φ f, (e : CrossedProductAtEveryPrime A).right = 1 → to_act_atEveryPrime Φ f hf e z = z) →
      z ∈ Submodule.span (RatFunc (Qb p)) (B : Set K) := by
  classical
  let L0 : IntermediateField (RatFunc (Qb p)) K := IntermediateField.adjoin _ (Set.range (f 0))
  haveI : FiniteDimensional (RatFunc (Qb p)) L0 :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hL0 : ∀ e : to_E_atEveryPrime Φ f, (e : CrossedProductAtEveryPrime A).right = 1 → ∀ z ∈ L0, to_act_atEveryPrime Φ f hf e z = z := fun e he z hz => by
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact to_act_f_atEveryPrime Φ f hf e 0 (Φ.N_zero _ e.2.1) j
    | algebraMap x => exact act_ratFunc_eq_of_right_eq_one_atEveryPrime Φ f hf hx e he x
    | add x y _ _ a b => rw [map_add, a, b]
    | inv x _ a => rw [map_inv₀, a]
    | mul x y _ _ a b => rw [map_mul, a, b]
  let L : IntermediateField L0 K :=
    { carrier := {z | ∀ e : to_E_atEveryPrime Φ f, (e : CrossedProductAtEveryPrime A).right = 1 → to_act_atEveryPrime Φ f hf e z = z}
      mul_mem' := fun a b e he => by rw [map_mul, a e he, b e he]
      add_mem' := fun a b e he => by rw [map_add, a e he, b e he]
      algebraMap_mem' := fun r e he => hL0 e he r r.2
      inv_mem' := fun z a e he => by rw [map_inv₀, a e he] }
  letI : Algebra L0 (Φ.C 0) := (τ.comp (algebraMap L0 K)).toAlgebra
  haveI : CharZero L0 := (τ.comp (algebraMap L0 K)).charZero
  haveI : Algebra.IsAlgebraic L0 K := Algebra.IsAlgebraic.tower_top (K := RatFunc (Qb p)) L0
  have hι : ∀ m j, f m (Φ.ι0 m j) = f 0 j := fun m j => τ.injective (by
    induction m with
    | zero => rfl
    | succ m ih => exact ((hch m).2 _).trans ih)
  haveI : FiniteDimensional L0 L := to_fd (Ω := Φ.C 0) L (Φ.M 0).R fun ψ => by
    have h0 : ∀ i, ∀ z ∈ L0, ψ i z = τ z := fun i z hz => (ψ i).commutes ⟨z, hz⟩
    have hQ : ∀ i, Φ.IsEmbeddingOverAlgClosure (ψ i : K →+* Φ.C 0) := fun i s => (h0 i _ (by
      rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) K]
      exact L0.algebraMap_mem _)).trans (hτ s)
    have hy : ∀ i, Φ.Chain a fun m j => ψ i (f m j) := fun i m => by
      have h1 := (hyy X A hG Φ a m).2 _ (hch m).1
      refine ⟨?_, fun j => congrArg (ψ i) (τ.injective ((hch m).2 j))⟩
      have h2 := h1.1 1 (one_mem _) K (f m) τ (ψ i) hτ (fun _ => rfl) (hQ i) (by
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1.2.2.2.2.1
        exact congrArg _ (h0 i _ (IntermediateField.subset_adjoin _ _ ⟨j, (hι m j).symm⟩)))
      rwa [levelAction_eq_matrixAction_atEveryPrime Φ m (one_mem _), to_N_one_atEveryPrime Φ m (one_mem _) (levelMatrix_inl_eq_one₄_atEveryPrime _ m (one_mem _)), to_v_one_atEveryPrime] at h2
    by_contra hc
    refine absurd ((hcnt X A hG Φ a).2.1 0 _ _ hy fun i j v hv h => ?_) (lt_irrefl _)
    obtain ⟨h1, h2⟩ := to_max_atEveryPrime Φ f hf hv (ψ j) (ψ i) (hQ j) (hQ i) fun m => (h m).symm
    by_contra hne
    exact hc ⟨i, j, hne, fun z hz => (h2 z).trans (congrArg (ψ j) (hz ⟨_, h1⟩ rfl))⟩
  haveI : Module.Finite (RatFunc (Qb p)) L := Module.Finite.trans L0 L
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := RatFunc (Qb p)) (M := L)
  refine ⟨S.image Subtype.val, fun z hz => ?_⟩
  rw [Finset.coe_image]
  exact Submodule.apply_mem_span_image_of_mem_span (L.val.toLinearMap.restrictScalars (RatFunc (Qb p)))
    (x := ⟨z, hz⟩) (hS ▸ Submodule.mem_top)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.To

end
