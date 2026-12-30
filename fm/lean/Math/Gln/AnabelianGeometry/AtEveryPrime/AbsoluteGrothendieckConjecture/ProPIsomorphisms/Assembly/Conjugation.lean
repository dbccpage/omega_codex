import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.Conjugation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements


namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def semidirectConjAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) : X.F →* X.F := (MulAut.conj e.left).toMonoidHom.comp (A.ρ1 e.right).toMonoidHom

theorem semidirectConj_def_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) : semidirectConjAtEveryPrime e v = e.left * A.ρ1 e.right v * e.left⁻¹ := rfl

theorem semidirectConj_mul₂_atEveryPrime (e f : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) : semidirectConjAtEveryPrime (e * f) v = semidirectConjAtEveryPrime e (semidirectConjAtEveryPrime f v) := by
  simp [semidirectConj_def_atEveryPrime, mul_assoc]

theorem semidirectConj_one₂_atEveryPrime (v : X.F) : semidirectConjAtEveryPrime (1 : ArithSemidirectProduct₂AtEveryPrime A) v = v := by simp [semidirectConj_def_atEveryPrime]

theorem semidirectConj_cont_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) : Continuous (semidirectConjAtEveryPrime e) :=
  (continuous_const.mul (A.cont.comp (continuous_const.prodMk continuous_id))).mul continuous_const

theorem semidirectConj_le_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) (c : Fin X.n) (t : X.F) :
    ∃ t' : X.F, ∀ v ∈ Cyc (t * X.x c * t⁻¹), semidirectConjAtEveryPrime e v ∈ Cyc (t' * X.x c * t'⁻¹) := by
  obtain ⟨ε, e1, e2, e3⟩ := A.marked c
  obtain ⟨s, hs⟩ := e3 e.right
  refine ⟨e.left * A.ρ1 e.right t * s, fun v hv => TowerReduction₂.procyclic_le_of_mem₂ ?_ (GM.map_mem_procyclic_map₃ _ (semidirectConj_cont_atEveryPrime e) hv)⟩
  rw [mem_cyc_conj_iff_conj_mem₂, semidirectConj_def_atEveryPrime, map_mul, map_mul, hs]
  simpa [mul_assoc] using GM.padicHom_apply_mem_procyclic ε e1 _ e2 _

theorem semidirectConj_cusp_atEveryPrime (hC : Cus_Cut_atEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) (e : ArithSemidirectProduct₂AtEveryPrime A) (c : Fin X.n) (t : X.F) :
    ∃ t' : X.F, ∀ v : X.F, v ∈ Cyc (t * X.x c * t⁻¹) ↔ semidirectConjAtEveryPrime e v ∈ Cyc (t' * X.x c * t'⁻¹) := by
  obtain ⟨t', h1⟩ := semidirectConj_le_atEveryPrime e c t
  obtain ⟨t2, h2⟩ := semidirectConj_le_atEveryPrime e⁻¹ c t'
  have k : ∀ v, semidirectConjAtEveryPrime e⁻¹ (semidirectConjAtEveryPrime e v) = v := fun v => by rw [← semidirectConj_mul₂_atEveryPrime, inv_mul_cancel, semidirectConj_one₂_atEveryPrime]
  have h3 := h2 _ (h1 _ (GM.mem_procyclic_self₃ _))
  rw [k] at h3
  have h4 := ((hC X A ⊤ isOpen_univ).1 c c t t2 _ (by simpa [mul_inv_eq_iff_eq_mul] using (hZ X).1 c)
    (GM.mem_procyclic_self₃ _) h3).2
  refine ⟨t', fun v => ⟨h1 v, fun hv => ?_⟩⟩
  have h5 := h2 _ hv
  rw [k, mem_cyc_conj_iff_conj_mem₂] at h5
  rw [mem_cyc_conj_iff_conj_mem₂]
  have := mul_mem (mul_mem h4 h5) (inv_mem h4)
  simpa [mul_assoc] using this

section
variable (V : Subgroup X.F) (hN : V.Normal) (hS : ∀ (σ : A.G1), ∀ v ∈ V, A.ρ1 σ v ∈ V)

def semidirectConjActionAtEveryPrime : ArithSemidirectProduct₂AtEveryPrime A →* MulAut V := MonoidHom.mk' (fun e =>
  { toFun := fun v => ⟨semidirectConjAtEveryPrime e v, hN.conj_mem _ (hS _ _ v.2) _⟩
    invFun := fun v => ⟨semidirectConjAtEveryPrime e⁻¹ v, hN.conj_mem _ (hS _ _ v.2) _⟩
    left_inv := fun v => Subtype.ext (by
      show semidirectConjAtEveryPrime e⁻¹ (semidirectConjAtEveryPrime e v) = v
      rw [← semidirectConj_mul₂_atEveryPrime, inv_mul_cancel, semidirectConj_one₂_atEveryPrime])
    right_inv := fun v => Subtype.ext (by
      show semidirectConjAtEveryPrime e (semidirectConjAtEveryPrime e⁻¹ v) = v
      rw [← semidirectConj_mul₂_atEveryPrime, mul_inv_cancel, semidirectConj_one₂_atEveryPrime])
    map_mul' := fun a b => Subtype.ext (map_mul (semidirectConjAtEveryPrime e) (a : X.F) b) })
  fun e f => MulEquiv.ext fun v => Subtype.ext (semidirectConj_mul₂_atEveryPrime e f v)

theorem semidirectConjAction_val_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) (v : V) : ((semidirectConjActionAtEveryPrime V hN hS e v : V) : X.F) = semidirectConjAtEveryPrime e v := rfl

theorem mem_cyc_iff_coe_of_compactSpace_atEveryPrime [CompactSpace V] (w v : V) : v ∈ Cyc w ↔ (v : X.F) ∈ Cyc (w : X.F) := by
  refine ⟨GM.map_mem_procyclic_map₃ V.subtype continuous_subtype_val, fun h => ?_⟩
  obtain ⟨z, h1, h2⟩ := GM.exists_mem_procyclic_map_eq V.subtype continuous_subtype_val (x := w) h
  exact (Subtype.ext h2 : z = v) ▸ h1

theorem semidirectConjAction_keep_atEveryPrime [CompactSpace V] (hC : Cus_Cut_atEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) {n : ℕ} {y : Fin n → V}
    (hy : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x V y) (e : ArithSemidirectProduct₂AtEveryPrime A) : PreservesCuspClasses y y (semidirectConjActionAtEveryPrime V hN hS e) := by
  have key : ∀ (e : ArithSemidirectProduct₂AtEveryPrime A) (c : Fin n), ∃ (c' : Fin n) (t : V), ∀ v : V,
      v ∈ Cyc (y c) ↔ semidirectConjActionAtEveryPrime V hN hS e v ∈ Cyc (t * y c' * t⁻¹) := by
    intro e c
    obtain ⟨c0, t, h1⟩ := hy.1 c
    obtain ⟨t', h2⟩ := semidirectConj_cusp_atEveryPrime hC hZ e c0 t
    obtain ⟨c', v, hv, h3⟩ := hy.2 c0 t'
    refine ⟨c', ⟨v, hv⟩, fun w => ?_⟩
    rw [mem_cyc_iff_coe_of_compactSpace_atEveryPrime, mem_cyc_iff_coe_of_compactSpace_atEveryPrime, h1]
    show _ ↔ _ ∈ Cyc (v * y c' * v⁻¹)
    rw [← h3, Subgroup.mem_inf, Subgroup.mem_inf, h2]
    exact ⟨fun h => ⟨h.1, Subtype.property _⟩, fun h => ⟨h.1, w.2⟩⟩
  refine ⟨key e, fun c' => ?_⟩
  obtain ⟨c, t, h⟩ := key e⁻¹ c'
  refine ⟨c, (semidirectConjActionAtEveryPrime V hN hS e t)⁻¹, fun w => ?_⟩
  rw [mem_cyc_conj_iff_conj_mem₂, h, mem_cyc_conj_iff_conj_mem₂]
  simp [mul_assoc]

theorem semidirectConjAction_mor_atEveryPrime (hV : IsOpen (V : Set X.F)) {G3 : Subgroup (padicAbsGaloisGroup p)} (h3 : G3 ≤ A.G1) {ρ1 : G3 →* MulAut V}
    (hρ : ∀ (τ : G3) (σ : A.G1) (v : V), (τ : padicAbsGaloisGroup p) = σ → ((ρ1 τ v : V) : X.F) = A.ρ1 σ v) (e : ArithSemidirectProduct₂AtEveryPrime A) :
    IsOpenOuterEquivariant p ((e.right : A.G1) : padicAbsGaloisGroup p) ρ1 ρ1 (semidirectConjActionAtEveryPrime V hN hS e) := by
  have c1 : Continuous fun τ : A.G1 => e.right * τ * e.right⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  have c2 : Continuous fun τ : A.G1 => ((e.right * τ * e.right⁻¹, e.left) : A.G1 × X.F) := c1.prodMk continuous_const
  have c3 : Continuous fun τ : A.G1 => A.ρ1 (e.right * τ * e.right⁻¹) e.left := A.cont.comp c2
  have c4 : Continuous fun τ : A.G1 => e.left * (A.ρ1 (e.right * τ * e.right⁻¹) e.left)⁻¹ :=
    continuous_const.mul c3.inv
  obtain ⟨U, u1, u2⟩ := TowerReduction₂.exists_open_subgroup_map_mem A.G1_open c4 (by simp) hV
  refine ⟨U, u1, fun τ τ' k1 k2 => ?_⟩
  let τ1 : A.G1 := ⟨τ, h3 τ.2⟩
  have k3 : (τ' : padicAbsGaloisGroup p) = (e.right * τ1 * e.right⁻¹ : A.G1) := k2
  refine ⟨⟨_, u2 τ1 k1⟩, fun v => Subtype.ext ?_⟩
  have k4 := hρ τ τ1 v rfl
  have k5 := hρ τ' _ (semidirectConjActionAtEveryPrime V hN hS e v) k3
  rw [semidirectConjAction_val_atEveryPrime, k4, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, k5, semidirectConjAction_val_atEveryPrime]
  simp only [semidirectConj_def_atEveryPrime, map_mul, map_inv, MulAut.mul_apply, MulAut.inv_apply_self, mul_inv_rev, inv_inv, mul_assoc,
    inv_mul_cancel_left]

end

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
