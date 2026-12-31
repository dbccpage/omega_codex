import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Basic
import Gln.AnabelianGeometry.CoveringTowers.Surface.Definitions

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Matrix

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {D : Type} [Group D] [TopologicalSpace D]

variable (p ι D) in
@[ext]
structure Fox.MagnusGroup where
  vector : ι → Iwasawa p D
  base : D

namespace Fox.MagnusGroup

instance instMul : Mul (MagnusGroup p ι D) :=
  ⟨fun x y => ⟨x.vector + Iwasawa.of p x.base • y.vector, x.base * y.base⟩⟩

instance instOne : One (MagnusGroup p ι D) := ⟨⟨0, 1⟩⟩

instance instInv : Inv (MagnusGroup p ι D) := ⟨fun x => ⟨-(Iwasawa.of p x.base⁻¹ • x.vector), x.base⁻¹⟩⟩

theorem mul_def (x y : MagnusGroup p ι D) :
    x * y = ⟨x.vector + Iwasawa.of p x.base • y.vector, x.base * y.base⟩ := rfl

theorem one_def : (1 : MagnusGroup p ι D) = ⟨0, 1⟩ := rfl

theorem inv_def (x : MagnusGroup p ι D) : x⁻¹ = ⟨-(Iwasawa.of p x.base⁻¹ • x.vector), x.base⁻¹⟩ := rfl

instance instGroup : Group (MagnusGroup p ι D) :=
  .ofLeftAxioms (by simp [mul_def, mul_assoc, add_assoc, mul_smul]) (by simp [mul_def, one_def])
    (by simp [mul_def, one_def, inv_def])

instance instTopologicalSpace : TopologicalSpace (MagnusGroup p ι D) := .induced (fun x => (x.vector, x.base)) inferInstance

def homeomorph : MagnusGroup p ι D ≃ₜ (ι → Iwasawa p D) × D :=
  Equiv.toHomeomorphOfIsInducing
    { toFun x := (x.vector, x.base), invFun x := ⟨x.1, x.2⟩ } ⟨rfl⟩

@[fun_prop]
theorem continuous_vector : Continuous (vector : MagnusGroup p ι D → _) := homeomorph.continuous.fst

@[fun_prop]
theorem continuous_base : Continuous (base : MagnusGroup p ι D → _) := homeomorph.continuous.snd

theorem continuous_mk {X : Type*} [TopologicalSpace X] {v : X → ι → Iwasawa p D} {d : X → D}
    (hv : Continuous v) (hd : Continuous d) : Continuous fun x => mk (v x) (d x) :=
  continuous_induced_rng.2 (hv.prodMk hd)

def baseHom : MagnusGroup p ι D →ₜ* D := ⟨.mk' base fun _ _ => rfl, continuous_base⟩

variable [IsTopologicalGroup D] [CompactSpace D]

instance instIsTopologicalGroup : IsTopologicalGroup (MagnusGroup p ι D) where
  continuous_mul := continuous_mk (by fun_prop) (by fun_prop)
  continuous_inv := continuous_mk (by fun_prop) (by fun_prop)

instance instCompactSpace : CompactSpace (MagnusGroup p ι D) := homeomorph.symm.compactSpace

variable [TotallyDisconnectedSpace D]

instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (MagnusGroup p ι D) := homeomorph.symm.totallyDisconnectedSpace

instance instIsProP [IsProP p D] : IsProP p (MagnusGroup p ι D) :=
  .of_ker p baseHom <| .of_surjective p (H := Multiplicative (ι → Iwasawa p D))
    ⟨.mk' (fun v => ⟨⟨v.toAdd, 1⟩, rfl⟩) fun _ _ => Subtype.ext <|
        show (⟨_, 1⟩ : MagnusGroup p ι D) = ⟨_, 1⟩ * ⟨_, 1⟩ by simp [mul_def],
      (continuous_mk continuous_toAdd continuous_const).subtype_mk _⟩
    fun x => ⟨.ofAdd x.1.vector, Subtype.ext (MagnusGroup.ext rfl (Eq.symm x.2))⟩

end Fox.MagnusGroup

variable [DecidableEq ι] (π : FreeProP p ι →ₜ* D)

theorem Fox.isDerivative : IsDerivative (Classical.epsilon (IsDerivative (p := p) (ι := ι))) := by
  let f : FreeProP p ι →ₜ* MagnusGroup p ι (FreeProP p ι) :=
    FreeProP.lift p fun i => ⟨Pi.single i 1, FreeProP.gen p i⟩
  have hf : MagnusGroup.baseHom.comp f = .id _ :=
    FreeProP.hom_ext fun i => congrArg MagnusGroup.base (FreeProP.lift_gen p _ i)
  have hf (u) : (f u).base = u := DFunLike.congr_fun hf u
  exact Classical.epsilon_spec ⟨fun u => (f u).vector, by fun_prop,
    fun u v => by rw [map_mul, MagnusGroup.mul_def, hf], fun i => by simp [f]⟩

@[fun_prop]
theorem continuous_fox : Continuous (fox π) :=
  continuous_pi fun i =>
    (Iwasawa.continuous_map π).comp ((continuous_apply i).comp Fox.isDerivative.continuous)

theorem fox_mul (u v : FreeProP p ι) : fox π (u * v) = fox π u + Iwasawa.of p (π u) • fox π v :=
  funext fun i => by simp [fox, Fox.isDerivative.map_mul]

@[simp]
theorem fox_gen (i : ι) : fox π (FreeProP.gen p i) = Pi.single i 1 :=
  funext fun j => by simp [fox, Fox.isDerivative.map_gen, Pi.single_apply]

@[simp]
theorem fox_one : fox π 1 = 0 := by
  simpa using fox_mul π 1 1

theorem fox_inv (u : FreeProP p ι) : fox π u⁻¹ = -(Iwasawa.of p (π u)⁻¹ • fox π u) := by
  rw [eq_neg_iff_add_eq_zero, ← map_inv, ← fox_mul, inv_mul_cancel, fox_one]

theorem fox_mul_of_eq_one {u : FreeProP p ι} (hu : π u = 1) (v : FreeProP p ι) :
    fox π (u * v) = fox π u + fox π v := by
  rw [fox_mul, hu, map_one, one_smul]

theorem fox_conj (u : FreeProP p ι) {v : FreeProP p ι} (hv : π v = 1) :
    fox π (u * v * u⁻¹) = Iwasawa.of p (π u) • fox π v := by
  rw [fox_mul, fox_mul, map_mul π, hv, mul_one, add_right_comm, ← fox_mul, mul_inv_cancel, fox_one,
    zero_add]

theorem augmentation_fox (u : FreeProP p ι) (i : ι) :
    Iwasawa.augmentation p D (fox π u i) = exponents u i := by
  let f : FreeProP p ι →ₜ* Multiplicative (ι → ℤ_[p]) :=
    ⟨.mk' (fun u => .ofAdd fun i => Iwasawa.augmentation p _ (fox (.id _) u i)) fun u v => by
      ext; simp [fox_mul], continuous_ofAdd.comp (by fun_prop)⟩
  have hf (u i) : (f u).toAdd i = Iwasawa.augmentation p _ (fox (.id _) u i) := rfl
  have : f = FreeProP.abelianize p ι := FreeProP.hom_ext fun j => by ext; simp [hf, Pi.single_apply]
  simp [exponents, ← this, hf, fox]

variable [Fintype ι]

theorem Fox.eq_sum_smul {M : Type*} [AddCommGroup M] [Module (Iwasawa p D) M] [TopologicalSpace M]
    [T2Space M] [ContinuousAdd M] [ContinuousSMul (Iwasawa p D) M] {d : FreeProP p ι → M}
    (hd : Continuous d) (h : ∀ u v, d (u * v) = d u + Iwasawa.of p (π u) • d v) (u : FreeProP p ι) :
    d u = ∑ i, fox π u i • d (FreeProP.gen p i) := by
  let L := Fintype.linearCombination (Iwasawa p D) fun i => d (FreeProP.gen p i)
  have h₁ : d 1 = 0 := by simpa using h 1 1
  let S : Subgroup (FreeProP p ι) :=
    { carrier := {u | d u = L (fox π u)}
      one_mem' := by simpa
      mul_mem' {u v} (hu : _ = _) (hv : _ = _) := by simp [h, fox_mul, hu, hv]
      inv_mem' {u} (hu : _ = _) := by
        simpa [fox_inv, h₁, hu, eq_neg_iff_add_eq_zero] using (h u⁻¹ u).symm }
  exact (FreeProP.topologicallyGenerates p ι).mem (U := S)
    (isClosed_eq hd (by simp only [L, Fintype.linearCombination_apply]; fun_prop))
    (Set.range_subset_iff.2 fun i => by simp [S, L]) u

omit [DecidableEq ι] in
theorem Fox.boundary_apply (v : ι → Iwasawa p D) :
    Fox.boundary π v = ∑ i, v i * (Iwasawa.of p (π (FreeProP.gen p i)) - 1) := rfl

theorem boundary_fox (u : FreeProP p ι) : Fox.boundary π (fox π u) = Iwasawa.of p (π u) - 1 := by
  have := Fox.eq_sum_smul (.id _) (d := fun u : FreeProP p ι => Iwasawa.of p u - 1) (by fun_prop)
    (fun u v => by simp [mul_sub]) u
  simpa [Fox.boundary_apply, fox] using congrArg (Iwasawa.map p π) this.symm

omit [Fintype ι] in
theorem fox_apply [Fintype κ] [DecidableEq κ] (φ : FreeProP p κ →ₜ* FreeProP p ι) (u : FreeProP p κ) :
    fox π (φ u) = fox (π.comp φ) u ᵥ* Fox.jacobian π φ := by
  funext i
  have := Fox.eq_sum_smul φ (d := fun u => fox (.id _) (φ u) i) (by fun_prop)
    (fun u v => by simp [fox_mul]) u
  simpa [Fox.jacobian, vecMul, dotProduct, fox, Iwasawa.map_map] using congrArg (Iwasawa.map p π) this

omit [Fintype ι] [DecidableEq ι] in
theorem FreeProP.exists_comp_eq [T2Space D] (f : FreeProP p κ →ₜ* D) (h : ∀ u, ∃ v, π v = f u) :
    ∃ φ : FreeProP p κ →ₜ* FreeProP p ι, π.comp φ = f := by
  choose v hv using h
  exact ⟨lift p fun j => v (gen p j), hom_ext fun j => by simp [hv]⟩

end MainClauses.AnabelianReciprocity.Tower
