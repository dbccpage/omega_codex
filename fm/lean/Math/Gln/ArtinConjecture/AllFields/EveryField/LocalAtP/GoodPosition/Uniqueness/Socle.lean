import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Uniqueness.OrdinaryCharacters
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.GoodPositionUniqueness
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] (F : Frame K) {V : MatRep K.fixingSubgroup ν C} {h : ν → ℤ} {i j : ν} {k : ℕ}
  {U U' : MatRep K.fixingSubgroup ν S} {δ : K.fixingSubgroup →* Sˣ} (r : S →ₐ[C] C)

def ml (a : S) : Module.End C (Module.Dual C S) := (LinearMap.mulLeft C a).dualMap
@[simp] theorem ml_apply_eq_apply_mul (a s : S) (μ : Module.Dual C S) : ml a μ s = μ (a * s) := rfl

variable (U δ k) in
def IsRow (X : Module.Dual C S →ₗ[C] ν → Per p C) : Prop :=
  ∀ (w : weil K) μ j, w.1 • X (ml (δ (weilToGalois w) : S) μ) j = nrm C w ^ k • ∑ a, X (ml (U (weilToGalois w) a j) μ) a

theorem IsRow.mem {X} (e : IsRow k U δ X) (hV : ∀ g i j, r (U g i j) = V g i j) (res : ∀ g, r (δ g) = V g i i) :
    X r.toLinearMap ∈ rows V i k := fun w j => by
  have this (a) : ml a r.toLinearMap = r a • r.toLinearMap := by ext; simp
  simpa only [this, map_smul, Pi.smul_apply, hV, res, smul_comm w.1 (_ : C)] using e w r.toLinearMap j

variable [Module.Finite C S] [IsLocalRing S]

section
variable {B : Type} [CommRing B] [Algebra C B]
theorem co_smul (μ) (a : S) (x : S ⊗[C] B) : Crys.CrystallineLifts.co μ (a • x) = Crys.CrystallineLifts.co (ml a μ) x := by
  induction x <;> simp [TensorProduct.smul_tmul', *]
theorem exists_co (x : S ⊗[C] B) : ∃ X : Module.Dual C S →ₗ[C] B, ∀ μ, Crys.CrystallineLifts.co μ x = X μ := by
  induction x with
  | zero => exact ⟨0, by simp⟩
  | tmul a b => exact ⟨(Module.Dual.eval C S a).smulRight b, by simp⟩
  | add _ _ a b => obtain ⟨X, a⟩ := a; obtain ⟨Y, b⟩ := b; exact ⟨X + Y, by simp [a, b]⟩
end

theorem ker_aug (s) : r s = 0 ↔ s ∈ IsLocalRing.maximalIdeal S :=
  SetLike.ext_iff.1 (IsLocalRing.ker_eq_maximalIdeal r.toRingHom fun a => ⟨_, r.commutes a⟩) s

variable (hp : p ≠ 2)
include hp

theorem eventually_row (a : HasPeriod C (U.dual.twist δ)) : ∀ᶠ k in .atTop, ∃ X, IsRow k U δ X ∧ X r.toLinearMap ≠ 0 := by
  obtain ⟨k, x, e, r', i, ne⟩ := a
  obtain rfl : r' = r := AlgHom.ext fun s => by
    simpa [sub_eq_zero] using (ker_aug r' (s - algebraMap C S (r s))).2 ((ker_aug r _).1 (by simp))
  obtain ⟨F⟩ := nonempty_frame K hp
  choose X hX using fun i => exists_co (x i)
  refine (Filter.eventually_ge_atTop k).mono fun n le => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' le
  refine ⟨.pi fun i => LinearMap.mulLeft C (lk C F fun _ => n) ∘ₗ X i, fun w μ j => ?_,
    fun z => ne ((hX ..).trans ((eigen_ellMonomial C F (fun _ => n) hp).2.injective ((congrFun z i).trans (mul_zero _).symm)))⟩
  have m : (U (weilToGalois w))ᵀ * (U.dual.twist δ) (weilToGalois w) = (δ (weilToGalois w) : S) • 1 := by
    change _ * ((δ (weilToGalois w) : S) • (U (weilToGalois w)⁻¹)ᵀ) = _
    rw [Matrix.mul_smul, ← Matrix.transpose_mul, ← map_mul]; simp
  have := congrFun (matVec_mul (U (weilToGalois w))ᵀ ((U.dual.twist δ) (weilToGalois w)) fun j => periodTensorAction C S w.1 (x j)) j
  simp only [m, mvec, e, Matrix.smul_one_eq_diagonal, Matrix.diagonal_apply, ite_smul, zero_smul, Fintype.sum_ite_eq] at this
  replace := congrArg (Crys.CrystallineLifts.co μ) this
  simp only [map_sum, co_smul, map_smul, periodTensorAction, Crys.CrystallineLifts.coord_tensorMap, hX, MulSemiringAction.toAlgHom_apply, ← Finset.smul_sum] at this
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_mul', weil_smul_periodPower F hp, this, ← Finset.mul_sum,
    smul_mul_smul_comm, pow_add, Matrix.transpose_apply]

theorem exists_lift (o : IsOrd V h) (hV : ∀ g i j, r (U g i j) = V g i j) (res : ∀ g, r (δ g) = V g i i)
    (a : HasPeriod C (U.dual.twist δ)) (b : HasPeriod C (U'.dual.twist δ)) {ϑ : S} (ne : ϑ ≠ 0) (r0 : r ϑ = 0) (soc : ∀ s, s * ϑ = r s • ϑ)
    {c : K.fixingSubgroup → Matrix ν ν C} (e : ∀ g i j, U' g i j = U g i j + c g i j • ϑ) :
    ∃ k, ∃ y ∈ rows V i k, y ≠ 0 ∧ ∃ z : ν → Per p C, ∀ w j,
      V (weilToGalois w) i i • w.1 • z j = nrm C w ^ k • ∑ a, (V (weilToGalois w) a j • z a + c (weilToGalois w) a j • y a) := by
  obtain ⟨k, ⟨X, hX, X0⟩, X', hX', X1⟩ := ((eventually_row r hp a).and (eventually_row r hp b)).exists
  have m := hX'.mem r (by simp [e, r0, hV]) res
  have : IsArtinianRing S := .of_finite C S
  let R : Crys.CrystallineLifts.Aug C S := ⟨r, fun s z => Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.2 ((ker_aug r s).1 z)⟩
  by_contra no
  refine ne (Crys.CrystallineLifts.devissage C (fun I => ϑ ∈ I ∧ ∃ Y : Module.Dual C S →ₗ[C] ν → Per p C, (∀ μ : Module.Dual C S, (∀ s ∈ I, μ s = 0) → Y μ = 0) ∧
    ∀ (w : weil K) μ j, w.1 • Y (ml (δ (weilToGalois w) : S) μ) j =
      nrm C w ^ k • ∑ a, (Y (ml (U (weilToGalois w) a j) μ) a + c (weilToGalois w) a j • μ ϑ • X' r.toLinearMap a)) ⊤
    ⟨trivial, X', fun μ z => by rw [show μ = 0 from LinearMap.ext (z · trivial), map_zero], fun w μ j => ?_⟩ ?_).1
  · have this (g a) : ml (U' g a j) μ = ml (U g a j) μ + c g a j • μ ϑ • r.toLinearMap := by
      ext s; simp [e, add_mul, mul_comm ϑ s, soc, mul_comm (μ ϑ)]
    simp only [hX' w μ j, this, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
  rintro I - J μ θ cut ⟨mem, Y, z, hY⟩
  have Z (μ' : Module.Dual C S) (t : C) (k : ∀ s ∈ I, μ' s = t * μ s) : Y μ' = t • Y μ := by
    rw [← sub_eq_zero, ← map_smul, ← map_sub]; exact z _ fun s m => sub_eq_zero.2 (k s m)
  have E := (hY · μ)
  simp only [fun a => Z (ml a μ) (r a) fun s m => cut.small s m a, Pi.smul_apply, hV, res, smul_comm (_ : Weil p) (_ : C)] at E
  have μ0 : μ ϑ = 0 := by_contra fun n => no ⟨k, _, Submodule.smul_mem _ _ m, smul_ne_zero n X1, _, E⟩
  simp only [μ0, zero_smul, smul_zero, add_zero] at E
  obtain ⟨t, ht⟩ := row_line (z := Y μ) o hp (hX.mem r hV res) X0 E
  refine ⟨cut.ker _ mem μ0, Y - X ∘ₗ ml (t • θ), fun μ' k => ?_, fun w μ j => ?_⟩
  · have q (s) (m : s ∈ I) : μ' s = μ' θ * μ s := by
      simpa [sub_eq_zero, mul_comm] using k _ (cut.ker (s - μ s • θ) (sub_mem m (I.smul_of_tower_mem _ cut.mem)) (by simp [cut.one]))
    have : ml (t • θ) μ' = μ' θ • t • r.toLinearMap := by
      ext s; rw [ml_apply_eq_apply_mul, smul_mul_assoc, map_smul, q _ (I.mul_mem_right s cut.mem), cut.mul]; exact mul_left_comm ..
    rw [LinearMap.sub_apply, LinearMap.comp_apply, this, Z _ _ q, ht, map_smul, map_smul, sub_self]
  · generalize t • θ = u
    have this (a) : ml u (ml a μ) = ml a (ml u μ) := by ext; simp [mul_left_comm]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply, this, smul_sub, hY, hX w _ j, sub_add_eq_add_sub, Finset.sum_sub_distrib]

end ArtinAllFields.EF.LocalAtP.GoodPositionUniqueness
