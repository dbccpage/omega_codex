import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Descent.LocalRestriction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Crys.Desc
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S S' : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {X : Geo S} {X' : Geo S'} (E : X.Step X') {χ : S.X} (R : S.H S.v → Matrix ν ν A)

def pr : S'.V A →ₗ[A] S'.H S'.v × ν → A where
  toFun c x := (∑ k : Fin p, R (E.σ ^ k.1) *ᵥ fun j => c (S'.v, j) (cj E (E.σ ^ k.1) x.1)) x.2
  map_add' _ _ := by ext; simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

def res : S.V A →ₗ[A] S'.H S'.v × ν → A := ⟨⟨fun c x => c (S.v, x.2) (inc E x.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def cob : (ν → A) →ₗ[A] S'.H S'.v × ν → A := .pi fun x => .proj x.2 ∘ₗ ((R (inc E x.1)).mulVecLin - .id)

theorem pr_twist_eq_add_coboundary (k : Fin p) {c : S.H S.v → ν → A}
    (h : ∀ g h, c (g * h) = c g + (E.ω (X.dec _ g) : C) ^ k.1 • R g *ᵥ c h) {c' : S'.V A} (e : ∀ j g, c' (S'.v, j) g = c (inc E g) j) :
    ∃ t, pr E R c' = (if k = 0 then (p : C) else 0) • (fun x : S'.H S'.v × ν => c (inc E x.1) x.2) + cob E R t := by
  set z : C := ((E.ω (X.dec _ E.σ) : C) ^ k.1)⁻¹ with hz
  have one (m : ℕ) (g) : R (E.σ ^ m) *ᵥ c (inc E (cj E (E.σ ^ m) g)) =
      z ^ m • (c (inc E g) + (R (inc E g) *ᵥ c (E.σ ^ m) - c (E.σ ^ m))) := by
    have := h (E.σ ^ m) (inc E (cj E (E.σ ^ m) g))
    nth_rw 1 [inc_cj_eq_inv_mul_mul] at this
    rw [mul_assoc, mul_inv_cancel_left, h, ω_inc, Units.val_one, one_pow, one_smul] at this
    rw [← add_sub_assoc, this, add_sub_cancel_left, smul_smul]
    simp [hz, pow_right_comm _ m]
  have geom : ∑ m : Fin p, z ^ m.1 = if k = 0 then (p : C) else 0 := by
    split_ifs with k0
    · simp [hz, k0]
    have ne : z ≠ 1 := fun h => pow_ne_one_of_lt_orderOf (x := E.ω (X.dec _ E.σ)) (n := k.1) (by simpa using k0)
      (by rw [orderOf_eq_prime (E.pow _) E.ω_σ]; exact k.2) (Units.ext (by simpa [hz] using h))
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq ne, hz, inv_pow, pow_right_comm, ← Units.val_pow_eq_pow_val, E.pow]; simp
  refine ⟨∑ m : Fin p, z ^ m.1 • c (E.σ ^ m.1), funext fun x => ?_⟩
  simp only [pr, LinearMap.coe_mk, AddHom.coe_mk, e, one, ← geom]
  simp [cob, Finset.sum_add_distrib, Finset.sum_smul, smul_sub, Matrix.mulVec_smul]

variable {L : Lift p A ν} {N : S.Comp L.U} {N' : S'.Comp L.U}

abbrev tw (χ : S.X) (U : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A) (g : S.H S.v) : Matrix ν ν A := (χ (S.π S.v g) : C) • U g

theorem adaptedLift_mem_cocycles (g : χ ∈ S.gen) {w : S.V A} (hw : ∀ b, w b ∈ S.Z b χ) :
    (fun (g : S.H S.v) i => N.m χ w (S.v, i) g) ∈ Blk.cocycles (tw χ L.U) :=
  ⟨continuous_pi fun i => (N.coc χ g w hw i).1, fun a b => by rw [Matrix.smul_mulVec]; exact funext fun i => (N.coc χ g w hw i).2.2 a b⟩

theorem map_eq (h : L.Adapted S) (n : L.IsMap N) (g : χ ∈ S.gen) {w : S.V A} (hw : ∀ b, w b ∈ S.Z b χ) {c : ν → S.H S.v → A}
    (z : ∀ i, c i (S.base _) = 0) (m : L.Maps S (fun g => χ (S.π S.v g)) (fun j => w (S.v, j)) c)
    (k : (fun g i => c i g) ∈ Blk.cocycles (tw χ L.U)) (j) : N.m χ w (S.v, j) = c j := by
  have e (g : S.H S.v) : (χ (S.π S.v g) : C) * ((1 : S.H S.v →ₜ* Cˣ) g : Cˣ) = χ (S.π S.v g) := mul_one _
  have := h.maps g 1 .one (w := fun j => w (S.v, j)) (by simp only [e]; exact fun j => hw (S.v, j))
  simp only [e] at this
  exact congrFun (this.unique (y₁ := fun j => N.m χ w (S.v, j)) ⟨fun i => (N.coc χ g w hw i).2.1, (n χ g w hw).1, adaptedLift_mem_cocycles g hw⟩ ⟨z, m, k⟩) j

theorem map_away (h : L.Adapted S) (n : L.IsMap N) (g : χ ∈ S.gen) {w : S.V A} (hw : ∀ b, w b ∈ S.Z b χ) (z : ∀ j, w (S.v, j) = 0) :
    res E (N.m χ w) = 0 := funext fun x =>
  congrFun (map_eq h n g hw (c := fun _ => 0) (fun _ => rfl) (by simpa [z] using (n χ g 0 fun _ => zero_mem _).1) (zero_mem _) x.2) _

theorem projection_liftMap (h : L.Adapted S) (n : L.IsMap N) (n' : L.IsMap N') (f : E.Fine χ) (k : Fin p) {w : S.V A} {w' : S'.V A}
    (hw : ∀ j, w (S.v, j) ∈ coc (S.base S.v) fun g => (χ (S.π _ g) * E.ω (X.dec _ g) ^ k.1 : C) • (S.ψ (S.v, j) g : A))
    (w0 : k = 0 → ∀ b, w b ∈ S.Z b χ) (hw' : ∀ b, w' b ∈ S'.Z b (χ.comp E.φ)) (e : ∀ j, w' (S'.v, j) = fun g => w (S.v, j) (inc E g)) :
    ∃ t, pr E (tw χ L.U) (N'.m (χ.comp E.φ) w') = (if k = 0 then (p : C) else 0) • res E (N.m χ w) + cob E (tw χ L.U) t := by
  have η (g) : (((E.ω.comp (X.dec S.v)) ^ k.1) g : C) = E.ω (X.dec _ g) ^ k.1 := by simp
  have fin : IsOfFinOrder (E.ω.comp (X.dec S.v)) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨p, (Fact.out : p.Prime).pos, ContinuousMonoidHom.ext fun g => by simpa using E.pow _⟩
  have := h.maps f.gen _ (fin.pow (n := k.1)) (w := fun j => w (S.v, j)) (by simpa only [η] using hw)
  simp only [η] at this
  obtain ⟨c, ⟨z, m, cc⟩, -⟩ := this
  have mul (a b : S.H S.v) : (fun i => c i (a * b)) = (fun i => c i a) + (E.ω (X.dec _ a) : C) ^ k.1 • tw χ L.U a *ᵥ fun i => c i b :=
    (cc.2 a b).trans (by rw [← Matrix.smul_mulVec, smul_smul, mul_comm])
  have up := map_eq (h.up E.below) n' f.gen' hw' (c := fun j g => c j (inc E g))
    (fun i => zero_base E (z i) fun g => by simpa [z, Matrix.mulVec] using congrFun (mul g (S.base _)) i)
    (by simpa only [ω_inc, χ_inc, e, Units.val_one, one_pow, mul_one] using maps_inc E m)
    ⟨cc.1.comp (inc E).continuous, fun a b => by simp only [map_mul, mul, ω_inc, tw, χ_inc, Units.val_one, one_pow, one_smul]; rfl⟩
  obtain ⟨t, ht⟩ := pr_twist_eq_add_coboundary E (tw χ L.U) k (c := fun g i => c i g) mul (c' := N'.m (χ.comp E.φ) w') fun j g => congrFun (up j) g
  refine ⟨t, ht.trans (congrArg (· + _) ?_)⟩
  split_ifs with k0
  swap
  · simp
  simp only [k0, Fin.val_zero, pow_zero, mul_one] at m cc
  exact congrArg _ (funext fun x => (congrFun (map_eq h n f.gen (w0 k0) z m cc x.2) _).symm)

end ArtinSoluble.L.Crys.Desc
