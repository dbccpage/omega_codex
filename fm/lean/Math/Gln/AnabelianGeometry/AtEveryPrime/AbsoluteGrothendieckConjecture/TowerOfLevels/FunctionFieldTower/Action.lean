import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FunctionFieldTower.Action
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.Main


namespace AbsoluteGrothendieck.LevelTower.To
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A) {K : Type} [Field K] [Algebra (Qb p) K] (f : ∀ l, Φ.J l → K)

open Classical in
def to_N_atEveryPrime (l : ℕ) (e : ArithSemidirectProduct₂AtEveryPrime A) : Matrix (Φ.J l) (Φ.J l) (Qb p) :=
  Matrix.of fun i j => Classical.epsilon fun a : Qb p => Φ.N l e i j = algebraMap (Qb p) ℂ_[p] a

theorem to_N_map_atEveryPrime (l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) : (to_N_atEveryPrime Φ l e).map (algebraMap (Qb p) ℂ_[p]) = Φ.N l e :=
  Matrix.ext fun i j => (Classical.epsilon_spec (levelMatrix_entry_mem_range_algebraMap₃_atEveryPrime _ l he i j)).symm

theorem to_N_eq_atEveryPrime (l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) {N : Matrix (Φ.J l) (Φ.J l) (Qb p)}
    (h : Φ.N l e = N.map (algebraMap (Qb p) ℂ_[p])) : to_N_atEveryPrime Φ l e = N :=
  Matrix.map_injective (algebraMap (Qb p) ℂ_[p]).injective ((to_N_map_atEveryPrime Φ l he).trans h)

theorem to_N_mul_atEveryPrime (l : ℕ) {e e' : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) (he' : e' ∈ Φ.E0) :
    to_N_atEveryPrime Φ l (e * e') = to_N_atEveryPrime Φ l e * (to_N_atEveryPrime Φ l e').map (glAtEveryPrime e) := by
  refine to_N_eq_atEveryPrime Φ l (mul_mem he he') ?_
  rw [levelMatrix_mul_cocycle₃_atEveryPrime _ l he he', Matrix.map_mul, to_N_map_atEveryPrime Φ l he, ← to_N_map_atEveryPrime Φ l he']
  congr 1
  ext i j
  exact padicAbsGalois_smul_coe _ _

theorem to_N_one_atEveryPrime (l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) (h : Φ.N l e = 1) : to_N_atEveryPrime Φ l e = 1 :=
  to_N_eq_atEveryPrime Φ l he (h.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)

theorem to_N_inv_atEveryPrime (l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) : (to_N_atEveryPrime Φ l e⁻¹).map (glAtEveryPrime e) * to_N_atEveryPrime Φ l e = 1 := by
  refine mul_eq_one_comm.1 ?_
  rw [← to_N_mul_atEveryPrime Φ l he (inv_mem he), mul_inv_cancel]
  exact to_N_one_atEveryPrime Φ l (one_mem _) (levelMatrix_inl_eq_one₆_atEveryPrime _ l (one_mem _))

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

theorem nv_eq_algebraic_matrix_action₂_atEveryPrime (l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) (w : Φ.J l → Φ.C 0) :
    Φ.nv l e w = to_v_atEveryPrime Φ (algebraMap (Qb p) (Φ.C 0)) (to_N_atEveryPrime Φ l e) w := by
  rw [ScAtEveryPrime.nv, ← to_N_map_atEveryPrime Φ l he, Matrix.map_map]
  rfl

def to_Rel_atEveryPrime {R : Type} [Field R] (i : Qb p →+* R) (w : ∀ l, Φ.J l → R) (e : ArithSemidirectProduct₂AtEveryPrime A) (g : K →+* R) : Prop :=
  (∀ s, g (algebraMap (Qb p) K s) = i (glAtEveryPrime e s)) ∧ ∀ l, to_v_atEveryPrime Φ i (to_N_atEveryPrime Φ l e) (fun j => g (f l j)) = w l

theorem to_rel_f_atEveryPrime {R : Type} [Field R] {i : Qb p →+* R} {w : ∀ l, Φ.J l → R} {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) {g : K →+* R}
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

theorem to_uniq_atEveryPrime {R : Type} [Field R] {i : Qb p →+* R} {w : ∀ l, Φ.J l → R} {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0)
    {g g' : K →+* R} (h : to_Rel_atEveryPrime Φ f i w e g) (h' : to_Rel_atEveryPrime Φ f i w e g') : g = g' :=
  RingHom.ext (to_ind_atEveryPrime Φ f hf _ (fun s => (h.1 s).trans (h'.1 s).symm)
    (fun l j => (to_rel_f_atEveryPrime Φ f he h l j).trans (to_rel_f_atEveryPrime Φ f he h' l j).symm)
    (fun x y a b => by rw [map_add, map_add, a, b]) (fun x y a b => by rw [map_mul, map_mul, a, b])
    fun x a => by rw [map_inv₀, map_inv₀, a])

theorem to_mk_atEveryPrime {R : Type} [Field R] (i : Qb p →+* R) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) (t g : K →+* R)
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
    {w' : ∀ l, Φ.J l → S} {e e' : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) (he' : e' ∈ Φ.E0) {g : R →+* S} {g' : K →+* R}
    (h : to_Rel_atEveryPrime Φ w i w' e g) (h' : to_Rel_atEveryPrime Φ f (algebraMap (Qb p) R) w e' g') :
    to_Rel_atEveryPrime Φ f i w' (e * e') (g.comp g') := by
  refine ⟨fun s => by rw [RingHom.comp_apply, h'.1, h.1]; rfl, fun l => ?_⟩
  rw [to_N_mul_atEveryPrime Φ l he he', to_v_mul_atEveryPrime, ← h.2 l]
  congr 1
  funext j
  rw [← h'.2 l]
  exact (to_v_map_atEveryPrime Φ _ i g (glAtEveryPrime e : Qb p →+* Qb p) h.1 _ _ j).symm

omit hf in
theorem to_inv_atEveryPrime {R : Type} [Field R] [Algebra (Qb p) R] {w : ∀ l, Φ.J l → R} {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ Φ.E0) {g : K ≃+* R}
    (h : to_Rel_atEveryPrime Φ f (algebraMap (Qb p) R) w e g.toRingHom) :
    to_Rel_atEveryPrime Φ w (algebraMap (Qb p) K) f e⁻¹ g.symm.toRingHom := by
  refine ⟨fun s => g.injective ?_, fun l => funext fun j => g.injective ?_⟩
  · exact (g.apply_symm_apply _).trans ((congrArg _ (AlgEquiv.apply_symm_apply (glAtEveryPrime e) s).symm).trans (h.1 _).symm)
  · refine (to_v_map_atEveryPrime Φ _ _ g.toRingHom (glAtEveryPrime e : Qb p →+* Qb p) h.1 _ _ j).trans ?_
    refine Eq.trans ?_ (to_rel_f_atEveryPrime Φ f he h l j).symm
    exact congrFun (congrArg _ (funext fun k => g.apply_symm_apply _)) j

omit hf in
def to_E_atEveryPrime : Subgroup (ArithSemidirectProduct₂AtEveryPrime A) where
  carrier := {e | e ∈ Φ.E0 ∧ ∃ α : RingAut K, to_Rel_atEveryPrime Φ f (algebraMap (Qb p) K) f e α.toRingHom}
  mul_mem' := fun ⟨a, α, h⟩ ⟨b, β, h'⟩ => ⟨mul_mem a b, α * β, to_comp_atEveryPrime Φ f a b h h'⟩
  one_mem' := ⟨one_mem _, 1, fun _ => rfl, fun l => by
    rw [to_N_one_atEveryPrime Φ l (one_mem _) (levelMatrix_inl_eq_one₆_atEveryPrime _ l (one_mem _)), to_v_one_atEveryPrime]; rfl⟩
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

end AbsoluteGrothendieck.LevelTower.To
