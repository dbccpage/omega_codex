import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.LevelGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_isIntertwiner_of_forall_schrod_eta_apply_eq_of_bijective

set_option autoImplicit false

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

namespace HeisenbergIntertwiner

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (B : Type) [CommRing B] (ω : B)

theorem two_d_pos : 0 < 2 * d := Nat.mul_pos two_pos (Nat.pos_of_ne_zero (NeZero.ne d))

noncomputable def bE {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ) : Module.Basis (Fin n) B (LevelGroupAuxType δ → B) := (Pi.basisFun B (LevelGroupAuxType δ)).reindex e.symm

theorem bE_apply {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ) (j : Fin n) : bE δ B e j = Pi.single (e j) 1 := by
  rw [bE, Module.Basis.reindex_apply, Equiv.symm_symm, Pi.basisFun_apply]

theorem reindexedPiBasis_repr {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ) (x : LevelGroupAuxType δ → B) (i : Fin n) : (bE δ B e).repr x i = x (e i) := by
  rw [bE, Module.Basis.repr_reindex_apply, Equiv.symm_symm, Pi.basisFun_repr]

theorem schrod_single (hω2d : ω ^ (2 * d) = 1) (z : Heis δ d) (y : LevelGroupAuxType δ) :
    schrod δ d B ω z (Pi.single y 1) = omegaPow d B ω (z.a + pair δ d z.k y) • Pi.single (y + z.h) 1 := by
  classical
  funext x
  rw [schrod_apply, Pi.smul_apply, smul_eq_mul, thetaChar]
  by_cases hx : x = y + z.h
  · subst hx
    rw [add_sub_cancel_right, Pi.single_eq_same, Pi.single_eq_same, mul_one, mul_one, omegaPow_add d B ω hω2d]
  · have hx' : x - z.h ≠ y := fun h' => hx (by rw [← h', sub_add_cancel])
    rw [Pi.single_eq_of_ne hx', Pi.single_eq_of_ne hx, mul_zero, mul_zero, mul_zero]

theorem toMatrix_schrod (hω2d : ω ^ (2 * d) = 1) {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ) (z : Heis δ d) :
    LinearMap.toMatrix (bE δ B e) (bE δ B e) (schrod δ d B ω z) = schrodMat δ d B ω e z := by
  classical
  ext i j
  rw [LinearMap.toMatrix_apply, bE_apply, schrod_single δ d B ω hω2d, reindexedPiBasis_repr, schrodMat_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases hij : e i = e j + z.h
  · rw [if_pos hij, hij, Pi.single_eq_same, mul_one]
  · rw [if_neg hij, Pi.single_eq_of_ne hij, mul_zero]

theorem schrod_cen (c : ZMod (2 * d)) (u : LevelGroupAuxType δ → B) : schrod δ d B ω (Heis.cen c) u = omegaPow d B ω c • u := by
  funext x
  rw [schrod_apply, Pi.smul_apply, smul_eq_mul, Heis.cen_a, Heis.cen_h, Heis.cen_k, sub_zero, thetaChar, pair_zero_left,
    omegaPow_zero, one_mul]

theorem mul_theta_eq (z : Heis δ d) (y : LevelGroupAuxType δ) :
    z * Heis.theta y = Heis.cen (z.a + pair δ d z.k y) * Heis.theta (z.h + y) * Heis.eta z.k := by
  refine Heis.ext ?_ ?_ ?_ <;> simp [Heis.theta, Heis.eta, Heis.cen, pair_zero_left, pair_zero_right]

noncomputable def AuxiliaryLinearMap₂ (γ : MulAut (Heis δ d)) (v : LevelGroupAuxType δ → B) : (LevelGroupAuxType δ → B) →ₗ[B] (LevelGroupAuxType δ → B) where
  toFun c := ∑ x : LevelGroupAuxType δ, c x • schrod δ d B ω (γ (Heis.theta x)) v
  map_add' c c' := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem auxiliaryLinearMap_apply (γ : MulAut (Heis δ d)) (v : LevelGroupAuxType δ → B) (c : LevelGroupAuxType δ → B) :
    AuxiliaryLinearMap₂ δ d B ω γ v c = ∑ x : LevelGroupAuxType δ, c x • schrod δ d B ω (γ (Heis.theta x)) v := rfl

theorem intertwiner_single (γ : MulAut (Heis δ d)) (v : LevelGroupAuxType δ → B) (y : LevelGroupAuxType δ) :
    AuxiliaryLinearMap₂ δ d B ω γ v (Pi.single y 1) = schrod δ d B ω (γ (Heis.theta y)) v := by
  classical
  rw [auxiliaryLinearMap_apply, Finset.sum_eq_single y]
  · rw [Pi.single_eq_same, one_smul]
  · intro x _ hx; rw [Pi.single_eq_of_ne hx, zero_smul]
  · intro hy; exact absurd (Finset.mem_univ y) hy

theorem intertwiner_comp_schrodinger (hω2d : ω ^ (2 * d) = 1) (γ : MulAut (Heis δ d)) (hγ : ∀ a, γ (Heis.cen a) = Heis.cen a)
    (v : LevelGroupAuxType δ → B) (hv : ∀ k : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k)) v = v) (z : Heis δ d) :
    AuxiliaryLinearMap₂ δ d B ω γ v ∘ₗ schrod δ d B ω z = schrod δ d B ω (γ z) ∘ₗ AuxiliaryLinearMap₂ δ d B ω γ v := by
  classical
  refine (Pi.basisFun B (LevelGroupAuxType δ)).ext fun y => ?_
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, schrod_single δ d B ω hω2d, map_smul,
    intertwiner_single, intertwiner_single]

  have hmul : schrod δ d B ω (γ z) (schrod δ d B ω (γ (Heis.theta y)) v) = schrod δ d B ω (γ (z * Heis.theta y)) v := by
    rw [map_mul, schrod_mul δ d B ω hω2d, LinearMap.comp_apply]
  rw [hmul, mul_theta_eq, map_mul, map_mul, hγ, schrod_mul δ d B ω hω2d, schrod_mul δ d B ω hω2d,
    LinearMap.comp_apply, LinearMap.comp_apply, hv, schrod_cen, add_comm z.h y]

theorem main (hδd : ∏ i, δ i = d) (ζ : B) (hζ : ζ ^ d = 1) (hω : ω ^ 2 = ζ) {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)
    (γ : MulAut (Heis δ d)) (hγ : γ ∈ Heis.Gam δ d)
    (v : LevelGroupAuxType δ → B) (hv : ∀ k : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k)) v = v)
    (hbij : Function.Bijective fun c : LevelGroupAuxType δ → B => ∑ x : LevelGroupAuxType δ, c x • schrod δ d B ω (γ (Heis.theta x)) v) :
    ∃ U : Matrix (Fin n) (Fin n) B, IsIntertwiner δ d B ω e γ U := by
  classical
  have hω2d : ω ^ (2 * d) = 1 := by rw [pow_mul, hω, hζ]
  have hγ' : ∀ a, γ (Heis.cen a) = Heis.cen a := hγ
  have hbijT : Function.Bijective (AuxiliaryLinearMap₂ δ d B ω γ v) := hbij
  obtain ⟨Te, hTe⟩ : ∃ Te : (LevelGroupAuxType δ → B) ≃ₗ[B] (LevelGroupAuxType δ → B), (Te : (LevelGroupAuxType δ → B) →ₗ[B] (LevelGroupAuxType δ → B)) = AuxiliaryLinearMap₂ δ d B ω γ v :=
    ⟨LinearEquiv.ofBijective (AuxiliaryLinearMap₂ δ d B ω γ v) hbijT, rfl⟩
  refine ⟨LinearMap.toMatrix (bE δ B e) (bE δ B e) (AuxiliaryLinearMap₂ δ d B ω γ v), ?_, fun z => ?_⟩
  ·
    have h1 : LinearMap.toMatrix (bE δ B e) (bE δ B e) (AuxiliaryLinearMap₂ δ d B ω γ v) *
        LinearMap.toMatrix (bE δ B e) (bE δ B e) (Te.symm : (LevelGroupAuxType δ → B) →ₗ[B] (LevelGroupAuxType δ → B)) = 1 := by
      rw [← LinearMap.toMatrix_comp, ← hTe, ← LinearEquiv.coe_trans, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
    have hdet := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_exists_inv.mpr ⟨_, hdet⟩)
  · rw [← toMatrix_schrod δ d B ω hω2d e z, ← toMatrix_schrod δ d B ω hω2d e (γ z), ← LinearMap.toMatrix_comp,
      ← LinearMap.toMatrix_comp, intertwiner_comp_schrodinger δ d B ω hω2d γ hγ' v hv z]

end HeisenbergIntertwiner

theorem solution
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (hδd : ∏ i, δ i = d)
    (B : Type) [CommRing B] (hd : IsUnit ((d : ℕ) : B)) (ζ ω : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)
    (γ : MulAut (Heis δ d)) (hγ : γ ∈ Heis.Gam δ d)
    (v : LevelGroupAuxType δ → B) (hv : ∀ k : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k)) v = v)
    (hbij : Function.Bijective fun c : LevelGroupAuxType δ → B => ∑ x : LevelGroupAuxType δ, c x • schrod δ d B ω (γ (Heis.theta x)) v) :
    ∃ U : Matrix (Fin n) (Fin n) B, IsIntertwiner δ d B ω e γ U :=
  HeisenbergIntertwiner.main δ d B ω hδd ζ hζ hω e γ hγ v hv hbij
end S_AlgebraicGeometry_ThetaLevel_exists_isIntertwiner_of_forall_schrod_eta_apply_eq_of_bijective
end FermatProofs
end
section

set_option autoImplicit false

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

theorem AlgebraicGeometry.ThetaLevel.exists_isIntertwiner_of_forall_schrod_eta_apply_eq_of_bijective
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (hδd : ∏ i, δ i = d)
    (B : Type) [CommRing B] (hd : IsUnit ((d : ℕ) : B)) (ζ ω : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)
    (γ : MulAut (Heis δ d)) (hγ : γ ∈ Heis.Gam δ d)
    (v : LevelGroupAuxType δ → B) (hv : ∀ k : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k)) v = v)
    (hbij : Function.Bijective fun c : LevelGroupAuxType δ → B => ∑ x : LevelGroupAuxType δ, c x • schrod δ d B ω (γ (Heis.theta x)) v) :
    ∃ U : Matrix (Fin n) (Fin n) B, IsIntertwiner δ d B ω e γ U := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_isIntertwiner_of_forall_schrod_eta_apply_eq_of_bijective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_isUnit_sum_schrod_eta_single_apply_of_mem_gam

set_option autoImplicit false

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

noncomputable section

namespace SchrodingerSumIsUnit

theorem sum_eq_zero_of_isUnit_one_sub {K : Type} [AddCommGroup K] [Fintype K] {R : Type} [CommRing R]
    (χ : K → R) (hχ : ∀ k k' : K, χ (k + k') = χ k * χ k') (k₁ : K) (hk₁ : IsUnit (1 - χ k₁)) :
    ∑ k, χ k = 0 := by
  have h : ∑ k, χ k = χ k₁ * ∑ k, χ k := by
    rw [Finset.mul_sum]
    exact (Fintype.sum_equiv (Equiv.addLeft k₁) (fun k => χ k₁ * χ k) (fun k => χ k) (fun k => by
      show χ k₁ * χ k = χ (k₁ + k); rw [hχ])).symm
  have h2 : (1 - χ k₁) * ∑ k, χ k = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  exact (hk₁.mul_right_eq_zero).1 h2

theorem pow_a_h_k {g : ℕ} {δ : Fin g → ℕ} {d : ℕ} (z : AlgebraicGeometry.ThetaLevel.Heis δ d) (hz : z.h = 0) (m : ℕ) :
    (z ^ m).a = m • z.a ∧ (z ^ m).h = 0 ∧ (z ^ m).k = m • z.k := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ha, hh, hk⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ, AlgebraicGeometry.ThetaLevel.Heis.mul_a, ha, hz, AlgebraicGeometry.ThetaLevel.pair_zero_right, add_zero, succ_nsmul]
    · rw [pow_succ, AlgebraicGeometry.ThetaLevel.Heis.mul_h, hh, hz, add_zero]
    · rw [pow_succ, AlgebraicGeometry.ThetaLevel.Heis.mul_k, hk, succ_nsmul]

theorem exists_eq_two_mul_of_nsmul_eq_zero {d : ℕ} [NeZero d] (a : ZMod (2 * d)) (ha : d • a = 0) :
    ∃ j : ℕ, a = ((2 * j : ℕ) : ZMod (2 * d)) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne _)
  haveI : NeZero (2 * d) := ⟨by omega⟩
  rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at ha
  obtain ⟨c, hc⟩ := ha
  have h2 : 2 ∣ a.val := ⟨c, by nlinarith [hc]⟩
  obtain ⟨j, hj⟩ := h2
  exact ⟨j, by rw [← hj, ZMod.natCast_zmod_val]⟩

end SchrodingerSumIsUnit

end

open SchrodingerSumIsUnit in

theorem solution
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (hδd : ∏ i, δ i = d)
    (B : Type) [CommRing B] (hd : IsUnit ((d : ℕ) : B)) (ζ ω : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)
    (γ : MulAut (Heis δ d)) (hγ : γ ∈ Heis.Gam δ d)
    :
    ∃ y₀ : LevelGroupAuxType δ, IsUnit ((∑ k : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k)) (Pi.single y₀ 1)) y₀) := by
  classical
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne _)
  have hω2d : ω ^ (2 * d) = 1 := by rw [pow_mul, hω, hζ]

  have hδdvd : ∀ i, δ i ∣ d := fun i => hδd ▸ Finset.dvd_prod_of_mem δ (Finset.mem_univ i)

  set q : LevelGroupAuxType δ → ZMod (2 * d) := fun k => (γ (Heis.eta k)).a with hq
  set α : LevelGroupAuxType δ → LevelGroupAuxType δ := fun k => (γ (Heis.eta k)).h with hα
  set β : LevelGroupAuxType δ → LevelGroupAuxType δ := fun k => (γ (Heis.eta k)).k with hβ
  have heta_add : ∀ k k' : LevelGroupAuxType δ, (Heis.eta (k + k') : Heis δ d) = Heis.eta k * Heis.eta k' := by
    intro k k'
    refine Heis.ext ?_ ?_ ?_ <;> simp [Heis.eta, pair_zero_right]
  have hγmul : ∀ k k', γ (Heis.eta (k + k')) = γ (Heis.eta k) * γ (Heis.eta k') := by
    intro k k'; rw [heta_add, map_mul]
  have hα_add : ∀ k k', α (k + k') = α k + α k' := by
    intro k k'; simp only [hα]; rw [hγmul, Heis.mul_h]
  have hβ_add : ∀ k k', β (k + k') = β k + β k' := by
    intro k k'; simp only [hβ]; rw [hγmul, Heis.mul_k]
  have hq_add : ∀ k k', α k' = 0 → q (k + k') = q k + q k' := by
    intro k k' hk'
    simp only [hq]; rw [hγmul, Heis.mul_a]
    have : (γ (Heis.eta k')).h = 0 := hk'
    rw [this, pair_zero_right, add_zero]
  have hα0 : α 0 = 0 := by
    have := hα_add 0 0; rw [add_zero] at this; exact left_eq_add.mp this |>.symm ▸ (by simpa using this)

  let αHom : LevelGroupAuxType δ →+ LevelGroupAuxType δ := { toFun := α, map_zero' := hα0, map_add' := hα_add }
  let K₀ : AddSubgroup (LevelGroupAuxType δ) := αHom.ker
  have hK₀ : ∀ k, k ∈ K₀ ↔ α k = 0 := fun k => AddMonoidHom.mem_ker

  have hcoord : ∀ y : LevelGroupAuxType δ, (∑ k : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k)) (Pi.single y 1)) y =
      ∑ k : K₀, omegaPow d B ω (q k + pair δ d (β k) y) := by
    intro y
    rw [Finset.sum_apply]
    have hterm : ∀ k : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k)) (Pi.single y 1) y =
        if α k = 0 then omegaPow d B ω (q k + pair δ d (β k) y) else 0 := by
      intro k
      rw [schrod_apply]
      simp only [thetaChar]
      by_cases hk : α k = 0
      · have hh : (γ (Heis.eta k)).h = 0 := hk
        rw [if_pos hk, hh, sub_zero, Pi.single_eq_same, mul_one, ← omegaPow_add d B ω hω2d]
      · have hh : (γ (Heis.eta k)).h ≠ 0 := hk
        rw [if_neg hk, Pi.single_eq_of_ne (by intro h'; exact hh (by simpa [sub_eq_self] using h')), mul_zero, mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (p := fun k => k ∈ K₀) (Finset.univ.filter fun k => α k = 0) (fun k => by simp [K₀, αHom])
      (fun k => omegaPow d B ω (q k + pair δ d (β k) y))

  let Ev : ZMod (2 * d) → Prop := fun a => ∃ m : ℕ, a = ((2 * m : ℕ) : ZMod (2 * d))
  have hEv_add : ∀ a b, Ev a → Ev b → Ev (a + b) := by
    rintro a b ⟨m, rfl⟩ ⟨m', rfl⟩; exact ⟨m + m', by push_cast; ring⟩
  have hEv_zero : Ev 0 := ⟨0, by simp⟩
  have hEv_sum : ∀ (s : Finset (Fin g)) (f : Fin g → ZMod (2 * d)), (∀ i, Ev (f i)) → Ev (∑ i ∈ s, f i) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using hEv_zero
    | insert i s hi ih => rw [Finset.sum_insert hi]; exact hEv_add _ _ (hf i) ih

  have hiota : ∀ (i : Fin g) (x : ZMod (δ i)), iota δ d i x = ((2 * ((d / δ i) * x.val) : ℕ) : ZMod (2 * d)) := by
    intro i x
    have h2 : δ i ∣ 2 * d := (hδdvd i).mul_left 2
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [iota_natCast δ d i h2, ← Nat.cast_mul]
    congr 1
    rw [Nat.mul_div_assoc 2 (hδdvd i)]; ring
  have hEv_pair : ∀ k h : LevelGroupAuxType δ, Ev (pair δ d k h) := by
    intro k h
    simp only [pair]
    exact hEv_sum _ _ fun i => ⟨(d / δ i) * (k i * h i).val, hiota i _⟩

  have hunit : ∀ a, Ev a → a ≠ 0 → IsUnit (1 - omegaPow d B ω a) := by
    rintro a ⟨m, rfl⟩ hne
    rw [omegaPow_natCast d B ω hω2d, pow_mul, hω, ← Nat.mod_add_div m d, pow_add, pow_mul, hζ, one_pow, mul_one]
    refine hζu _ (Nat.pos_of_ne_zero fun h0 => hne ?_) (Nat.mod_lt _ hd0)

    obtain ⟨c, hc⟩ := (Nat.dvd_iff_mod_eq_zero).2 h0
    rw [hc, show 2 * (d * c) = (2 * d) * c by ring, Nat.cast_mul, ZMod.natCast_self, zero_mul]

  have heta_nsmul : ∀ (m : ℕ) (k : LevelGroupAuxType δ), (Heis.eta (m • k) : Heis δ d) = Heis.eta k ^ m := by
    intro m k
    induction m with
    | zero => simp only [zero_smul, pow_zero]; rfl
    | succ m ih => rw [succ_nsmul, heta_add, ih, pow_succ]
  have hdk : ∀ k : LevelGroupAuxType δ, d • k = 0 := by
    intro k; funext i
    show (d • k) i = 0
    rw [Pi.smul_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff d (δ i)).2 (hδdvd i), zero_mul]
  have hEv_q : ∀ k : K₀, Ev (q k) := by
    intro k
    have hk0 : α k = 0 := (hK₀ k).1 k.2
    have hpow : (γ (Heis.eta (k : LevelGroupAuxType δ))) ^ d = 1 := by
      rw [← map_pow, ← heta_nsmul, hdk]; exact map_one γ
    have := (SchrodingerSumIsUnit.pow_a_h_k (γ (Heis.eta (k : LevelGroupAuxType δ))) hk0 d).1
    rw [hpow, Heis.one_a] at this
    exact SchrodingerSumIsUnit.exists_eq_two_mul_of_nsmul_eq_zero _ this.symm

  have hcardH : (Fintype.card (LevelGroupAuxType δ) : B) = (d : B) := by
    rw [Fintype.card_pi]; simp only [ZMod.card]; rw [hδd]
  have hinner : ∀ k' : LevelGroupAuxType δ, ∑ y : LevelGroupAuxType δ, omegaPow d B ω (pair δ d k' y) = if k' = 0 then (d : B) else 0 := by
    intro k'
    by_cases hk' : k' = 0
    · rw [if_pos hk', hk']
      simp only [pair_zero_left, omegaPow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcardH]
    · rw [if_neg hk']
      obtain ⟨i, hi⟩ : ∃ i, k' i ≠ 0 := by
        by_contra h; push Not at h; exact hk' (funext h)
      refine SchrodingerSumIsUnit.sum_eq_zero_of_isUnit_one_sub (fun y => omegaPow d B ω (pair δ d k' y))
        (fun y y' => by rw [pair_add_right, omegaPow_add d B ω hω2d]) (Pi.single i 1) (hunit _ (hEv_pair _ _) ?_)

      have hp : pair δ d k' (Pi.single i 1) = iota δ d i (k' i) := by
        simp only [pair]
        rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero, map_zero]) (fun h => absurd (Finset.mem_univ i) h),
          Pi.single_eq_same, mul_one]
      rw [hp, hiota]
      intro h0
      haveI : NeZero (2 * d) := ⟨by omega⟩
      rw [ZMod.natCast_eq_zero_iff] at h0

      have hx0 : 0 < (k' i).val := Nat.pos_of_ne_zero fun h => hi ((ZMod.val_eq_zero _).1 h)
      have hxlt : (k' i).val < δ i := ZMod.val_lt _
      have hq' : 0 < d / δ i := Nat.div_pos (Nat.le_of_dvd hd0 (hδdvd i)) (Nat.pos_of_ne_zero (NeZero.ne _))
      have h1 : d ∣ (d / δ i) * (k' i).val := by
        have := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) h0; exact this
      have h2 : (d / δ i) * (k' i).val < d := by
        calc (d / δ i) * (k' i).val < (d / δ i) * δ i := Nat.mul_lt_mul_of_pos_left hxlt hq'
          _ = d := Nat.div_mul_cancel (hδdvd i)
      exact absurd (Nat.le_of_dvd (Nat.mul_pos hq' hx0) h1) (not_le.2 h2)

  have hK₀β : ∀ k : K₀, β k = 0 → (k : LevelGroupAuxType δ) = 0 := by
    intro k hb
    have hk0 : α k = 0 := (hK₀ k).1 k.2
    have hz : γ (Heis.eta (k : LevelGroupAuxType δ)) = Heis.cen (q k) := by
      refine Heis.ext ?_ ?_ ?_
      · rfl
      · exact hk0
      · exact hb
    rw [← hγ (q k)] at hz
    have := γ.injective hz
    have := congrArg Heis.k this
    simpa [Heis.eta, Heis.cen] using this

  set S : LevelGroupAuxType δ → B := fun y => ∑ k : K₀, omegaPow d B ω (q k + pair δ d (β k) y) with hS
  have htotal : ∑ y, S y = (d : B) := by
    simp only [hS]
    rw [Finset.sum_comm]
    simp_rw [omegaPow_add d B ω hω2d, ← Finset.mul_sum, hinner]
    rw [Fintype.sum_eq_single (⟨0, K₀.zero_mem⟩ : K₀) (fun k hk => by
      rw [if_neg (fun hb => hk (Subtype.ext (hK₀β k hb))), mul_zero])]
    have hq0 : q (0 : LevelGroupAuxType δ) = 0 := by
      simp only [hq]
      rw [show (Heis.eta (0 : LevelGroupAuxType δ) : Heis δ d) = 1 from rfl, map_one, Heis.one_a]
    have hβ0 : β (0 : LevelGroupAuxType δ) = 0 := by
      simp only [hβ]
      rw [show (Heis.eta (0 : LevelGroupAuxType δ) : Heis δ d) = 1 from rfl, map_one, Heis.one_k]
    show omegaPow d B ω (q (0 : LevelGroupAuxType δ)) * (if β (0 : LevelGroupAuxType δ) = 0 then (d : B) else 0) = (d : B)
    rw [hq0, hβ0, if_pos rfl, omegaPow_zero, one_mul]

  have hψ_add : ∀ (y : LevelGroupAuxType δ) (k k' : K₀),
      q ((k + k' : K₀) : LevelGroupAuxType δ) + pair δ d (β ((k + k' : K₀) : LevelGroupAuxType δ)) y =
        (q k + pair δ d (β k) y) + (q k' + pair δ d (β k') y) := by
    intro y k k'
    rw [AddSubgroup.coe_add, hq_add _ _ ((hK₀ _).1 k'.2), hβ_add, pair_add_left]
    abel

  by_cases hA : ∃ y₀ : LevelGroupAuxType δ, ∀ k : K₀, q k + pair δ d (β k) y₀ = 0
  · obtain ⟨y₀, hy₀⟩ := hA
    refine ⟨y₀, ?_⟩
    rw [hcoord]
    simp_rw [hy₀, omegaPow_zero]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

    obtain ⟨m, hm⟩ := K₀.card_addSubgroup_dvd_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hm
    have hdm : (d : B) = (Fintype.card K₀ : B) * (m : B) := by rw [← hcardH, hm, Nat.cast_mul]
    rw [hdm] at hd
    exact isUnit_of_mul_isUnit_left hd
  · push Not at hA
    have hS0 : ∀ y, S y = 0 := by
      intro y
      obtain ⟨k₁, hk₁⟩ := hA y
      simp only [hS]
      refine SchrodingerSumIsUnit.sum_eq_zero_of_isUnit_one_sub (fun k : K₀ => omegaPow d B ω (q k + pair δ d (β k) y))
        (fun k k' => by rw [hψ_add, omegaPow_add d B ω hω2d]) k₁ (hunit _ ?_ hk₁)
      exact hEv_add _ _ (hEv_q k₁) (hEv_pair _ _)
    have hd0' : (d : B) = 0 := by rw [← htotal]; exact Finset.sum_eq_zero fun y _ => hS0 y
    rw [hd0'] at hd
    haveI : Subsingleton B := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hd)
    exact ⟨0, isUnit_of_subsingleton _⟩
end S_AlgebraicGeometry_ThetaLevel_exists_isUnit_sum_schrod_eta_single_apply_of_mem_gam
end FermatProofs
end
section

set_option autoImplicit false

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

theorem AlgebraicGeometry.ThetaLevel.exists_isUnit_sum_schrod_eta_single_apply_of_mem_gam
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (hδd : ∏ i, δ i = d)
    (B : Type) [CommRing B] (hd : IsUnit ((d : ℕ) : B)) (ζ ω : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)
    (γ : MulAut (Heis δ d)) (hγ : γ ∈ Heis.Gam δ d)
    :
    ∃ y₀ : LevelGroupAuxType δ, IsUnit ((∑ k : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k)) (Pi.single y₀ 1)) y₀) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_isUnit_sum_schrod_eta_single_apply_of_mem_gam.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ThetaLevel_forall_schrod_eta_apply_eq_and_bijective_of_isUnit_sum_schrod_eta_single_apply

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

namespace SchrodingerSumBijective

variable {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (B : Type) [CommRing B] (ω : B)

omit [NeZero d] in
theorem eta_mul_eta (k k' : LevelGroupAuxType δ) : (Heis.eta k * Heis.eta k' : Heis δ d) = Heis.eta (k + k') := by
  refine Heis.ext ?_ ?_ ?_ <;> simp [Heis.eta, pair_zero_right]

omit [NeZero d] in
theorem theta_zero : (Heis.theta (0 : LevelGroupAuxType δ) : Heis δ d) = 1 := by
  refine Heis.ext ?_ ?_ ?_ <;> simp [Heis.theta]

omit [NeZero d] in

theorem mul_theta_eq (w : Heis δ d) (x : LevelGroupAuxType δ) :
    w * Heis.theta x = Heis.cen (w.a + pair δ d w.k x) * Heis.theta (w.h + x) * Heis.eta w.k := by
  refine Heis.ext ?_ ?_ ?_ <;> simp [Heis.cen, Heis.theta, Heis.eta, pair_zero_left, pair_zero_right]

omit [NeZero d] in
theorem schrod_cen (a : ZMod (2 * d)) : schrod δ d B ω (Heis.cen a) = omegaPow d B ω a • LinearMap.id := by
  refine LinearMap.ext fun v => funext fun x => ?_
  simp [schrod_apply, thetaChar, pair_zero_left, omegaPow_zero]

omit [NeZero d] in
theorem schrod_eta_apply (k : LevelGroupAuxType δ) (v : LevelGroupAuxType δ → B) (x : LevelGroupAuxType δ) :
    schrod δ d B ω (Heis.eta k) v x = thetaChar δ d B ω k x * v x := by
  simp [schrod_apply, omegaPow_zero]

omit [NeZero d] in
theorem schrod_theta_single (h y : LevelGroupAuxType δ) :
    schrod δ d B ω (Heis.theta h) (Pi.single y 1) = Pi.single (y + h) 1 := by
  classical
  funext x
  simp only [schrod_apply, Heis.theta_a, Heis.theta_h, Heis.theta_k, thetaChar, pair_zero_left, omegaPow_zero,
    one_mul]
  by_cases hx : x = y + h
  · subst hx; rw [add_sub_cancel_right, Pi.single_eq_same, Pi.single_eq_same]
  · have : x - h ≠ y := fun h' => hx (by rw [← h']; abel)
    simp [Pi.single_eq_of_ne this, Pi.single_eq_of_ne hx]

theorem thetaChar_add_left (hω2d : ω ^ (2 * d) = 1) (k k' x : LevelGroupAuxType δ) :
    thetaChar δ d B ω (k + k') x = thetaChar δ d B ω k x * thetaChar δ d B ω k' x := by
  simp only [thetaChar, pair_add_left, omegaPow_add d B ω hω2d]

theorem thetaChar_add_right (hω2d : ω ^ (2 * d) = 1) (k x x' : LevelGroupAuxType δ) :
    thetaChar δ d B ω k (x + x') = thetaChar δ d B ω k x * thetaChar δ d B ω k x' := by
  simp only [thetaChar, pair_add_right, omegaPow_add d B ω hω2d]

omit [NeZero d] in
theorem thetaChar_zero_right (k : LevelGroupAuxType δ) : thetaChar δ d B ω k 0 = 1 := by
  simp [thetaChar, pair_zero_right, omegaPow_zero]

omit [NeZero d] in
theorem pair_single (i : Fin g) (x : LevelGroupAuxType δ) : pair δ d (Pi.single i 1) x = iota δ d i (x i) := by
  classical
  unfold pair
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    rw [Pi.single_eq_of_ne hj, zero_mul, map_zero]

theorem exists_isUnit_thetaChar_sub (hδd : ∏ i, δ i = d) (ζ : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ)
    {x y : LevelGroupAuxType δ} (hxy : x ≠ y) :
    ∃ k : LevelGroupAuxType δ, IsUnit (thetaChar δ d B ω k x - thetaChar δ d B ω k y) := by
  classical
  have hω2d : ω ^ (2 * d) = 1 := by rw [pow_mul, hω, hζ]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
  refine ⟨Pi.single i 1, ?_⟩
  have hdvd : δ i ∣ d := hδd ▸ Finset.dvd_prod_of_mem δ (Finset.mem_univ i)
  have hdvd2 : δ i ∣ 2 * d := Dvd.dvd.mul_left hdvd 2
  set z : ZMod (δ i) := x i - y i with hz
  have hz0 : z ≠ 0 := sub_ne_zero.mpr hi
  have hsplit : thetaChar δ d B ω (Pi.single i 1) x =
      thetaChar δ d B ω (Pi.single i 1) y * omegaPow d B ω (iota δ d i z) := by
    simp only [thetaChar, pair_single]
    rw [← omegaPow_add d B ω hω2d, ← map_add]
    congr 2
    rw [hz]; abel
  set m : ℕ := d / δ i * z.val with hm
  have hpos : 0 < d / δ i := Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hdvd) (NeZero.pos (δ i))
  have hm0 : 0 < m := Nat.mul_pos hpos ((ZMod.val_pos).mpr hz0)
  have hmd : m < d := by
    calc m = d / δ i * z.val := rfl
      _ < d / δ i * δ i := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt z) hpos
      _ = d := Nat.div_mul_cancel hdvd
  have hval : omegaPow d B ω (iota δ d i z) = ζ ^ m := by
    have : z = ((z.val : ℕ) : ZMod (δ i)) := (ZMod.natCast_zmod_val z).symm
    rw [this, iota_natCast δ d i hdvd2, ← Nat.cast_mul, omegaPow_natCast d B ω hω2d,
      Nat.mul_div_assoc 2 hdvd, mul_assoc, pow_mul, hω]
  have hu1 : IsUnit (thetaChar δ d B ω (Pi.single i 1) y) := by
    simp only [thetaChar, omegaPow]
    exact (IsUnit.of_pow_eq_one hω2d (mul_ne_zero two_ne_zero (NeZero.ne d))).pow _
  rw [hsplit, hval, ← mul_sub_one, ← neg_sub, mul_neg]
  exact (hu1.mul (hζu m hm0 hmd)).neg

omit [NeZero d] in
theorem card_indexGroup_eq (hδd : ∏ i, δ i = d) : Fintype.card (LevelGroupAuxType δ) = d := by
  rw [← hδd]
  simp [LevelGroupAuxType, Fintype.card_pi, ZMod.card]

theorem sum_thetaChar (hδd : ∏ i, δ i = d) (ζ : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) (x : LevelGroupAuxType δ) :
    ∑ k : LevelGroupAuxType δ, thetaChar δ d B ω k x = if x = 0 then ((d : ℕ) : B) else 0 := by
  classical
  have hω2d : ω ^ (2 * d) = 1 := by rw [pow_mul, hω, hζ]
  by_cases hx : x = 0
  · subst hx
    simp [thetaChar_zero_right, card_indexGroup_eq δ d hδd]
  · rw [if_neg hx]
    obtain ⟨k₀, hk₀⟩ := exists_isUnit_thetaChar_sub δ d B ω hδd ζ hζ hζu hω hx
    rw [thetaChar_zero_right] at hk₀
    set S := ∑ k : LevelGroupAuxType δ, thetaChar δ d B ω k x with hS
    have hinv : thetaChar δ d B ω k₀ x * S = S := by
      rw [hS, Finset.mul_sum]
      simp_rw [← thetaChar_add_left δ d B ω hω2d]
      exact Fintype.sum_equiv (Equiv.addLeft k₀) _ _ (fun k => rfl)
    have h0 : (thetaChar δ d B ω k₀ x - 1) * S = 0 := by rw [sub_mul, one_mul, hinv, sub_self]
    exact hk₀.mul_right_eq_zero.mp h0

end SchrodingerSumBijective

open SchrodingerSumBijective in
theorem solution
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (hδd : ∏ i, δ i = d)
    (B : Type) [CommRing B] (hd : IsUnit ((d : ℕ) : B)) (ζ ω : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)
    (γ : MulAut (Heis δ d)) (hγ : γ ∈ Heis.Gam δ d)
    (y₀ : LevelGroupAuxType δ) (hy₀ : IsUnit ((∑ k : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k)) (Pi.single y₀ 1)) y₀)) :
    (∀ k : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k)) (∑ k' : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k')) (Pi.single y₀ 1)) =
        ∑ k' : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k')) (Pi.single y₀ 1)) ∧
      Function.Bijective fun c : LevelGroupAuxType δ → B =>
        ∑ x : LevelGroupAuxType δ, c x • schrod δ d B ω (γ (Heis.theta x)) (∑ k' : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k')) (Pi.single y₀ 1)) := by
  classical
  have hω2d : ω ^ (2 * d) = 1 := by rw [pow_mul, hω, hζ]
  set v : LevelGroupAuxType δ → B := ∑ k' : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k')) (Pi.single y₀ 1) with hv

  have hmul : ∀ z z' : Heis δ d, schrod δ d B ω (γ (z * z')) = schrod δ d B ω (γ z) ∘ₗ schrod δ d B ω (γ z') := by
    intro z z'; rw [map_mul, schrod_mul δ d B ω hω2d]
  have descentField1 : ∀ a : ZMod (2 * d), schrod δ d B ω (γ (Heis.cen a)) = omegaPow d B ω a • LinearMap.id := by
    intro a; rw [hγ a, schrod_cen]

  have hfix : ∀ k : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k)) v = v := by
    intro k
    rw [hv, map_sum]
    have hterm : ∀ k', schrod δ d B ω (γ (Heis.eta k)) (schrod δ d B ω (γ (Heis.eta k')) (Pi.single y₀ 1)) =
        schrod δ d B ω (γ (Heis.eta (k + k'))) (Pi.single y₀ 1) := by
      intro k'
      rw [← LinearMap.comp_apply, ← hmul, eta_mul_eta]
    simp_rw [hterm]
    exact Fintype.sum_equiv (Equiv.addLeft k) _ _ (fun k' => rfl)
  refine ⟨hfix, ?_⟩

  let Φ : (LevelGroupAuxType δ → B) →ₗ[B] (LevelGroupAuxType δ → B) :=
    ∑ x : LevelGroupAuxType δ, (LinearMap.proj x : (LevelGroupAuxType δ → B) →ₗ[B] B).smulRight (schrod δ d B ω (γ (Heis.theta x)) v)
  have hΦ : ∀ c : LevelGroupAuxType δ → B, Φ c = ∑ x : LevelGroupAuxType δ, c x • schrod δ d B ω (γ (Heis.theta x)) v := by
    intro c
    simp [Φ, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hΦ' : (fun c : LevelGroupAuxType δ → B => ∑ x : LevelGroupAuxType δ, c x • schrod δ d B ω (γ (Heis.theta x)) v) = ⇑Φ :=
    funext fun c => (hΦ c).symm
  rw [hΦ']

  have hstab : ∀ (w : Heis δ d) (c : LevelGroupAuxType δ → B), ∃ c' : LevelGroupAuxType δ → B, schrod δ d B ω (γ w) (Φ c) = Φ c' := by
    intro w c
    refine ⟨fun x' => omegaPow d B ω (w.a + pair δ d w.k (x' - w.h)) * c (x' - w.h), ?_⟩
    rw [hΦ, hΦ, map_sum]
    have key : ∀ x, schrod δ d B ω (γ w) (c x • schrod δ d B ω (γ (Heis.theta x)) v) =
        (omegaPow d B ω (w.a + pair δ d w.k x) * c x) • schrod δ d B ω (γ (Heis.theta (w.h + x))) v := by
      intro x
      rw [map_smul, ← LinearMap.comp_apply, ← hmul, mul_theta_eq, hmul, hmul, descentField1, LinearMap.comp_apply,
        LinearMap.comp_apply, hfix, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, mul_comm]
    simp_rw [key]
    symm
    exact Fintype.sum_equiv (Equiv.subRight w.h) _ _ (fun x => by rw [Equiv.subRight_apply, add_sub_cancel])
  set W : Submodule B (LevelGroupAuxType δ → B) := LinearMap.range Φ with hW
  have hWstab : ∀ (z : Heis δ d) (u : LevelGroupAuxType δ → B), u ∈ W → schrod δ d B ω z u ∈ W := by
    intro z u hu
    obtain ⟨c, rfl⟩ := hu
    obtain ⟨c', hc'⟩ := hstab (γ.symm z) c
    rw [MulEquiv.apply_symm_apply] at hc'
    exact ⟨c', hc'.symm⟩

  have hvW : v ∈ W := by
    refine ⟨Pi.single 0 1, ?_⟩
    rw [hΦ, Fintype.sum_eq_single (0 : LevelGroupAuxType δ)]
    · rw [Pi.single_eq_same, one_smul, theta_zero, map_one, schrod_one, LinearMap.id_apply]
    · intro x hx; rw [Pi.single_eq_of_ne hx, zero_smul]

  have hproj : ∑ k : LevelGroupAuxType δ, thetaChar δ d B ω k (-y₀) • schrod δ d B ω (Heis.eta k) v =
      (((d : ℕ) : B) * v y₀) • Pi.single y₀ 1 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, schrod_eta_apply, smul_eq_mul]
    have : ∀ k, thetaChar δ d B ω k (-y₀) * (thetaChar δ d B ω k x * v x) = thetaChar δ d B ω k (x + -y₀) * v x := by
      intro k; rw [thetaChar_add_right δ d B ω hω2d]; ring
    simp_rw [this]
    rw [← Finset.sum_mul, sum_thetaChar δ d B ω hδd ζ hζ hζu hω]
    by_cases hx : x = y₀
    · subst hx; simp
    · rw [if_neg (fun h => hx (by rwa [← sub_eq_add_neg, sub_eq_zero] at h)), Pi.single_eq_of_ne hx, mul_zero,
        zero_mul]
  have hprojW : (((d : ℕ) : B) * v y₀) • (Pi.single y₀ 1 : LevelGroupAuxType δ → B) ∈ W := by
    rw [← hproj]
    exact W.sum_mem fun k _ => W.smul_mem _ (hWstab _ _ hvW)
  have hδ₀W : (Pi.single y₀ 1 : LevelGroupAuxType δ → B) ∈ W := by
    have hu : IsUnit (((d : ℕ) : B) * v y₀) := hd.mul (by simpa [hv] using hy₀)
    obtain ⟨b, hb⟩ := hu.exists_left_inv
    have : (Pi.single y₀ 1 : LevelGroupAuxType δ → B) = b • ((((d : ℕ) : B) * v y₀) • Pi.single y₀ 1) := by
      rw [smul_smul, hb, one_smul]
    rw [this]
    exact W.smul_mem b hprojW
  have hallW : ∀ y : LevelGroupAuxType δ, (Pi.single y 1 : LevelGroupAuxType δ → B) ∈ W := by
    intro y
    have : (Pi.single y 1 : LevelGroupAuxType δ → B) = schrod δ d B ω (Heis.theta (y - y₀)) (Pi.single y₀ 1) := by
      rw [schrod_theta_single]; congr 1; abel
    rw [this]
    exact hWstab _ _ hδ₀W
  have htop : W = ⊤ := by
    refine eq_top_iff.mpr fun c _ => ?_
    rw [← Finset.univ_sum_single c]
    refine W.sum_mem fun y _ => ?_
    have : (Pi.single y (c y) : LevelGroupAuxType δ → B) = c y • Pi.single y 1 := by
      funext x
      by_cases hx : x = y
      · subst hx; simp
      · simp [Pi.single_eq_of_ne hx]
    rw [this]
    exact W.smul_mem _ (hallW y)
  have hsurj : Function.Surjective Φ := LinearMap.range_eq_top.mp (hW ▸ htop)
  exact ⟨OrzechProperty.injective_of_surjective_endomorphism Φ hsurj, hsurj⟩
end S_AlgebraicGeometry_ThetaLevel_forall_schrod_eta_apply_eq_and_bijective_of_isUnit_sum_schrod_eta_single_apply
end FermatProofs
end
section

set_option autoImplicit false

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

theorem AlgebraicGeometry.ThetaLevel.forall_schrod_eta_apply_eq_and_bijective_of_isUnit_sum_schrod_eta_single_apply
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (hδd : ∏ i, δ i = d)
    (B : Type) [CommRing B] (hd : IsUnit ((d : ℕ) : B)) (ζ ω : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)
    (γ : MulAut (Heis δ d)) (hγ : γ ∈ Heis.Gam δ d)
    (y₀ : LevelGroupAuxType δ) (hy₀ : IsUnit ((∑ k : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k)) (Pi.single y₀ 1)) y₀)) :
    (∀ k : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k)) (∑ k' : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k')) (Pi.single y₀ 1)) =
        ∑ k' : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k')) (Pi.single y₀ 1)) ∧
      Function.Bijective fun c : LevelGroupAuxType δ → B =>
        ∑ x : LevelGroupAuxType δ, c x • schrod δ d B ω (γ (Heis.theta x)) (∑ k' : LevelGroupAuxType δ, schrod δ d B ω (γ (Heis.eta k')) (Pi.single y₀ 1)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ThetaLevel_forall_schrod_eta_apply_eq_and_bijective_of_isUnit_sum_schrod_eta_single_apply.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_isIntertwiner_of_mem_gam

set_option autoImplicit false

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

theorem solution
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (hδd : ∏ i, δ i = d)
    (B : Type) [CommRing B] (hd : IsUnit ((d : ℕ) : B)) (ζ ω : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)
    (γ : MulAut (Heis δ d)) (hγ : γ ∈ Heis.Gam δ d) :
    ∃ U : Matrix (Fin n) (Fin n) B, IsIntertwiner δ d B ω e γ U := by
  obtain ⟨y₀, hy₀⟩ := AlgebraicGeometry.ThetaLevel.exists_isUnit_sum_schrod_eta_single_apply_of_mem_gam δ d hδd B hd ζ ω hζ hζu hω e γ hγ
  obtain ⟨hv, hbij⟩ := AlgebraicGeometry.ThetaLevel.forall_schrod_eta_apply_eq_and_bijective_of_isUnit_sum_schrod_eta_single_apply
    δ d hδd B hd ζ ω hζ hζu hω e γ hγ y₀ hy₀
  exact AlgebraicGeometry.ThetaLevel.exists_isIntertwiner_of_forall_schrod_eta_apply_eq_of_bijective δ d hδd B hd ζ ω hζ hζu hω e γ hγ _ hv hbij
end S_AlgebraicGeometry_ThetaLevel_exists_isIntertwiner_of_mem_gam
end FermatProofs
end
section

set_option autoImplicit false

open scoped BigOperators
open AlgebraicGeometry AlgebraicGeometry.ThetaLevel

theorem AlgebraicGeometry.ThetaLevel.exists_isIntertwiner_of_mem_gam
    {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (d : ℕ) [NeZero d] (hδd : ∏ i, δ i = d)
    (B : Type) [CommRing B] (hd : IsUnit ((d : ℕ) : B)) (ζ ω : B) (hζ : ζ ^ d = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j)) (hω : ω ^ 2 = ζ) {n : ℕ} (e : Fin n ≃ LevelGroupAuxType δ)
    (γ : MulAut (Heis δ d)) (hγ : γ ∈ Heis.Gam δ d) :
    ∃ U : Matrix (Fin n) (Fin n) B, IsIntertwiner δ d B ω e γ U := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ThetaLevel_exists_isIntertwiner_of_mem_gam.solution
end
