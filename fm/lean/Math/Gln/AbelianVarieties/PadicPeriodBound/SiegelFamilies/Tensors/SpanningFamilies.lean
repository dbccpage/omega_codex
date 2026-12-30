import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Tensors.WeightZero
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.Fields

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open Raw
namespace V
variable {K₀ : IntermediateField ℚ ℂ} {n g k q l : ℕ} [Fact q.Prime] [Fact l.Prime] {Φ : Raw K₀ n g}

def Sp (k : ℕ) {G L : Type} [Field L] (μ : G → Mx g L) : Prop :=
  Submodule.span L {v : TensorCoordinates₂ g k L | ∃ (u : G) (w : TensorCoordinates₂ g k ℚ), W0 (StandardAlternatingMatrix₂ ℚ g) w ∧ v = slotwiseTensorAction (fun _ => μ u) fun s => (w s : L)} = ⊤

theorem Sp.top {G L : Type} [Field L] {μ : G → Mx g L} (h : Sp k μ) {U : Mx g L} (hU : IsUnit U.det) {S : Set (TensorCoordinates₂ g k L)}
    (e : ∀ u w, W0 (StandardAlternatingMatrix₂ ℚ g) w → ∃ c ≠ (0 : L), c • slotwiseTensorAction (fun _ => U * μ u) (fun s => (w s : L)) ∈ S) : Submodule.span L S = ⊤ := by
  let f : TensorCoordinates₂ g k L →ₗ[L] TensorCoordinates₂ g k L := ⟨⟨slotwiseTensorAction fun _ => U, Z.tensorProdAction_add _⟩, Z.tensorProdAction_smul _⟩
  have a : ⊤ ≤ (Submodule.span L S).comap f := by
    rw [← h]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, w, hw, rfl⟩
    obtain ⟨c, c0, m⟩ := e u w hw
    rw [tensorPower_mul₃, ← Z.tensorProdAction_smul] at m
    exact (Submodule.smul_mem_iff _ c0).1 (Submodule.subset_span m)
  refine eq_top_iff.2 fun v _ => ?_
  have : slotwiseTensorAction (fun _ => U) (slotwiseTensorAction (fun _ => U⁻¹) v) ∈ Submodule.span L S := a trivial
  rwa [← tensorPower_mul₃, mul_nonsing_inv _ hU, tensorProdAction_one] at this

theorem fin_top {ι L M : Type} [Field L] [AddCommGroup M] [Module L M] [Module.Finite L M] {v : ι → M}
    (h : Submodule.span L (Set.range v) = ⊤) : ∃ s : Set ι, s.Finite ∧ Submodule.span L (v '' s) = ⊤ := by
  obtain ⟨b, hb, e, i⟩ := exists_linearIndependent L (Set.range v)
  obtain ⟨s, -, f, rfl⟩ := i.setFinite.exists_subset_finite_image_eq (hb.trans_eq Set.image_univ.symm)
  exact ⟨s, f, e.trans h⟩

theorem w0_conj {χ : Mx g ℚ} (u : IsUnit χ.det) {w : TensorCoordinates₂ g k ℚ} (h : W0 (StandardAlternatingMatrix₂ ℚ g) w) : W0 (χ * StandardAlternatingMatrix₂ ℚ g * χ⁻¹) (slotwiseTensorAction (fun _ => χ) w) := fun a b e => by
  rw [← tensorPower_mul₃, show (a • (1 : Mx g ℚ) + b • (χ * StandardAlternatingMatrix₂ ℚ g * χ⁻¹)) * χ = χ * (a • (1 : Mx g ℚ) + b • StandardAlternatingMatrix₂ ℚ g) by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      nonsing_inv_mul_cancel_right _ _ u], tensorPower_mul₃, h a b e]

theorem cast_chi (L : Type) [Field L] [CharZero L] (N : ℕ) (ψ : Mx g ℤ) (D : Mx g ℚ) :
    ((N : ℚ)⁻¹ • zq ψ * D).map (Rat.castHom L) = (N : L)⁻¹ • (ψ.map ((↑) : ℤ → L) * D.map ((↑) : ℚ → L)) := by
  ext i j
  simp [zq, mul_apply, Finset.mul_sum, mul_assoc]
theorem cast_e (L : Type) [Field L] [CharZero L] {M : ℕ} {e : TensorCoordinates₂ g k ℤ} {χ : Mx g ℚ} {w : TensorCoordinates₂ g k ℚ}
    (h : ∀ s, (e s : ℚ) = M * slotwiseTensorAction (fun _ => χ) w s) :
    (fun s => (e s : L)) = (M : L) • slotwiseTensorAction (fun _ => χ.map (Rat.castHom L)) fun s => (w s : L) := by
  funext s
  have := congrArg (Rat.castHom L) (h s)
  rwa [map_mul, map_intCast, map_natCast, congrFun (tensorProdAction_map (Rat.castHom L) χ w) s] at this

theorem den_of (hL : LefRow) {Y c} (hS : Std Φ Y c) (hF : Φ.Fam l) (j : ℂ →+* ℂ_[q]) {y₀} (h0 : y₀ ∈ Φ.T) {δ : Mx g ℚ} {G : Type}
    {μ : G → Mx g ℚ_[l]} {μ' : G → Mx g ℂ_[q]} (hδ : IsSymplecticMatrix δ) (hP : Φ.P y₀ * (δ⁻¹ * StandardAlternatingMatrix₂ ℚ g * δ).map ((↑) : ℚ → ℂ) = I • Φ.P y₀)
    (s1 : Sp k μ) (s2 : Sp k μ')
    (H : ∀ u, ∃ (y : _) (ψ : Mx g ℤ) (N : ℕ) (γ : Mx g ℤ_[l]), N ≠ 0 ∧ Alg Φ y ∧ Φ.Good j y ∧ Tr Φ j y y₀ γ ∧ Hom Φ y₀ y ψ ∧
      ψᵀ * StandardAlternatingMatrix₂ ℤ g * ψ = N ^ 2 • StandardAlternatingMatrix₂ ℤ g ∧ δ.map ((↑) : ℚ → ℚ_[l]) * (ql γ * ψ.map ((↑) : ℤ → ℚ_[l])) = N • (μ u * δ.map ((↑) : ℚ → ℚ_[l])) ∧
      Jm Φ j y (j ∘ Φ.y y₀) * (Φ.per y * ψ.map ((↑) : ℤ → ℂ) * δ⁻¹.map ((↑) : ℚ → ℂ) : Mx g ℂ).map j =
        N • ((Φ.per y₀ * δ⁻¹.map ((↑) : ℚ → ℂ) : Mx g ℂ).map j * μ' u)) :
    ∃ (s : ℕ) (y : Fin s → Fin n → ℂ) (c : Fin s → TensorCoordinates₂ g k ℤ) (γ : Fin s → Mx g ℤ_[l]),
      (∀ i, Alg Φ (y i) ∧ Lef Φ (y i) (c i) ∧ Tr Φ j (y i) y₀ (γ i)) ∧
      Submodule.span ℚ_[l] (Set.range fun i t => (act (γ i) (c i) t : ℚ_[l])) = ⊤ ∧
      Submodule.span ℂ_[q] (Set.range fun i t => Φ.val j (y i) (j ∘ Φ.y y₀) (Φ.deRhamFormOfTensor (c i) t)) = ⊤ := by
  let ι := {p : (Fin n → ℂ) × TensorCoordinates₂ g k ℤ × Mx g ℤ_[l] // Alg Φ p.1 ∧ Lef Φ p.1 p.2.1 ∧ Tr Φ j p.1 y₀ p.2.2}
  let v : ι → TensorCoordinates₂ g k ℚ_[l] := fun p t => act p.1.2.2 p.1.2.1 t
  let v' : ι → TensorCoordinates₂ g k ℂ_[q] := fun p t => Φ.val j p.1.1 (j ∘ Φ.y y₀) (Φ.deRhamFormOfTensor p.1.2.1 t)
  have ud := (isUnit_iff_isUnit_det _).1 hδ.isUnit
  have di : ∀ (L : Type) [Field L] [CharZero L], δ⁻¹.map ((↑) : ℚ → L) * δ.map ((↑) : ℚ → L) = 1 := fun L _ _ =>
    (Matrix.map_mul (f := Rat.castHom L)).symm.trans (by rw [nonsing_inv_mul _ ud, Matrix.map_one _ (map_zero _) (map_one _)])
  have key : ∀ u w, W0 (StandardAlternatingMatrix₂ ℚ g) w → ∃ (p : ι) (M : ℕ), M ≠ 0 ∧
      v p = (M : ℚ_[l]) • slotwiseTensorAction (fun _ => δ⁻¹.map ((↑) : ℚ → ℚ_[l]) * μ u) (fun s => (w s : ℚ_[l])) ∧
      v' p = (j (2 * Real.pi * I) ^ k * M) • slotwiseTensorAction (fun _ => (Φ.per y₀ * δ⁻¹.map ((↑) : ℚ → ℂ) : Mx g ℂ).map j * μ' u) fun s => (w s : ℂ_[q]) := by
    intro u w hw
    obtain ⟨y, ψ, N, γ, N0, a, ⟨-, -, -, C, sl⟩, t, ⟨A, hA⟩, m, e1, e2⟩ := H u
    have sp : IsSymplecticMatrix ((N : ℚ)⁻¹ • zq ψ * δ⁻¹) := IsSymplecticMatrix.mul (by
      have := congrArg (fun X : Mx g ℤ => (Int.castRingHom ℚ).mapMatrix X) m
      simp only [map_mul, map_nsmul, RingHom.mapMatrix_apply, symplecticForm_map, transpose_map] at this
      rw [IsSymplecticMatrix, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, show (zq ψ)ᵀ * StandardAlternatingMatrix₂ ℚ g * zq ψ = _ from this,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul, Nat.cast_pow, ← sq, inv_pow, inv_mul_cancel₀ (by simpa using N0), one_smul]) hδ.inv
    have cc := fun L [Field L] [CharZero L] => cast_chi L N ψ δ⁻¹
    set χ := (N : ℚ)⁻¹ • zq ψ * δ⁻¹
    have uχ := (isUnit_iff_isUnit_det _).1 sp.isUnit
    obtain ⟨M, e, M0, le, he⟩ := hL K₀ n g Φ Y c l hS hF k y χ⁻¹ (slotwiseTensorAction (fun _ => χ) w) sp.inv (by
      have p0 : Φ.P y₀ * δ⁻¹.map ((↑) : ℚ → ℂ) * StandardAlternatingMatrix₂ ℂ g = I • (Φ.P y₀ * δ⁻¹.map ((↑) : ℚ → ℂ)) := by
        rw [← Matrix.smul_mul, ← hP, Matrix.mul_assoc, Matrix.mul_assoc, ← symplecticForm_map (Rat.castHom ℂ)]
        congr 1
        refine (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans (Eq.trans ?_ (Matrix.map_mul (f := Rat.castHom ℂ)))
        rw [mul_nonsing_inv_cancel_right _ _ ud]
      have p1 : Φ.P y * χ.map (Rat.castHom ℂ) = (N : ℂ)⁻¹ • A * (Φ.P y₀ * δ⁻¹.map ((↑) : ℚ → ℂ)) := by
        rw [cc, Matrix.mul_smul, ← Matrix.mul_assoc, show Φ.P y * ψ.map ((↑) : ℤ → ℂ) = _ from hA, Matrix.smul_mul, Matrix.mul_assoc]
      rw [nonsing_inv_nonsing_inv _ uχ]
      show Φ.P y * (χ * StandardAlternatingMatrix₂ ℚ g * χ⁻¹).map (Rat.castHom ℂ) = _
      rw [Matrix.map_mul, Matrix.map_mul, symplecticForm_map, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p1, Matrix.mul_assoc _ _ (StandardAlternatingMatrix₂ ℂ g), p0,
        Matrix.mul_smul, ← p1, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.map_mul, mul_nonsing_inv _ uχ,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]) a.1 (by
      rw [nonsing_inv_nonsing_inv _ uχ]; exact w0_conj uχ hw)
    refine ⟨⟨(y, e, γ), a, le, t⟩, M, M0, ?_, ?_⟩
    · refine (tensorProdAction_map PadicInt.Coe.ringHom γ _).trans ?_
      simp only [map_intCast]
      rw [cast_e _ he, Z.tensorProdAction_smul, ← tensorPower_mul₃, cc]
      congr 2
      funext _
      have : ql γ * ψ.map ((↑) : ℤ → ℚ_[l]) = δ⁻¹.map (↑) * N • (μ u * δ.map ((↑) : ℚ → ℚ_[l])) := by
        rw [← e1, ← Matrix.mul_assoc, di, Matrix.one_mul]
      show ql γ * _ = _
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, this, ← Nat.cast_smul_eq_nsmul ℚ_[l], Matrix.mul_smul, Matrix.smul_mul,
        inv_smul_smul₀ (Nat.cast_ne_zero.2 N0), Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.1 (di ℚ_[l]), Matrix.mul_one]
    · refine (funext fun s => (hF.value_deRham_eq_tensorPower a.1 sl t.2.1 e s).2).trans ?_
      have : (fun t => j (Φ.deRhamFormOfTensor e t y)) = (j (2 * Real.pi * I) ^ k * M) •
          slotwiseTensorAction (fun _ => (Φ.per y * χ.map (Rat.castHom ℂ)).map j) fun s => (w s : ℂ_[q]) := by
        funext t
        rw [Raw.deRhamFormOfTensor, cast_e ℂ he, Z.tensorProdAction_smul, ← tensorPower_mul₃, Pi.smul_apply, smul_eq_mul, map_mul, map_mul j (M : ℂ), map_pow, map_natCast,
          congrFun (tensorProdAction_map j _ _) t, ← mul_assoc]
        simp only [map_ratCast, Pi.smul_apply, smul_eq_mul]
      show slotwiseTensorAction (fun _ => Jm Φ j y (j ∘ Φ.y y₀)) _ = _
      rw [this, Z.tensorProdAction_smul, ← tensorPower_mul₃, cc, Matrix.mul_smul, Matrix.map_smul' _ _ _ (map_mul j), Matrix.mul_smul, ← Matrix.mul_assoc (Φ.per y),
        e2, ← Nat.cast_smul_eq_nsmul ℂ_[q], map_inv₀, map_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 N0)]
  obtain ⟨s, f, hs⟩ := fin_top (v := v) (s1.top (isUnit_det_of_right_inverse (di _)) fun u w hw => by
    obtain ⟨p, M, M0, e, -⟩ := key u w hw
    exact ⟨M, Nat.cast_ne_zero.2 M0, p, e⟩)
  obtain ⟨s', f', hs'⟩ := fin_top (v := v') (s2.top (U := (Φ.per y₀ * δ⁻¹.map ((↑) : ℚ → ℂ) : Mx g ℂ).map j) (by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_mul]
      exact ((hF.per_unit h0).mul (isUnit_det_of_right_inverse (di _))).map j) fun u w hw => by
    obtain ⟨p, M, M0, -, e⟩ := key u w hw
    exact ⟨_, mul_ne_zero (pow_ne_zero _ ((map_ne_zero j).2 AH.two_mul_pi_mul_I_ne_zero₂)) (Nat.cast_ne_zero.2 M0), p, e⟩)
  obtain ⟨r, p, -, hp⟩ := (f.union f').fin_param
  refine ⟨r, fun i => (p i).1.1, fun i => (p i).1.2.1, fun i => (p i).1.2.2, fun i => (p i).2,
    eq_top_iff.2 (hs.ge.trans (Submodule.span_mono ?_)), eq_top_iff.2 (hs'.ge.trans (Submodule.span_mono ?_))⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, rfl⟩ := hp.ge (.inl hx)
    exact ⟨i, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, rfl⟩ := hp.ge (.inr hx)
    exact ⟨i, rfl⟩

theorem value_at_centre (hF : Φ.Fam l) (j : ℂ →+* ℂ_[q]) {z} (hz : z ∈ Φ.T) (F : Fn n) : Φ.val j z (j ∘ Φ.y z) F = j (F z) := by
  rw [Raw.val, tsum_eq_single 0]
  · have : MvPowerSeries.coeff 0 (Φ.ser z F) = F (Φ.sec z 0) := by simp [MvPowerSeries.coeff_apply, Raw.ser, tc]
    simp only [this, (hF.chart.2 z hz).2.1, Finsupp.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
  · intro d h
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Function.comp_apply, sub_self, zero_pow hi]), mul_zero]

theorem spanning_dimension_zero (L : Type) [Field L] : Sp k fun _ : Unit => (1 : Mx 0 L) := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [pi_eq_sum_univ v]
  refine sum_mem fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), fun t => if s = t then 1 else 0, fun a b _ => ?_, ?_⟩)
  · rw [show a • (1 : Mx 0 ℚ) + b • StandardAlternatingMatrix₂ ℚ 0 = 1 from funext fun i => i.elim0, tensorProdAction_one]
  · rw [tensorProdAction_one]
    funext t
    simp only [apply_ite ((↑) : ℚ → L), Rat.cast_one, Rat.cast_zero]
end V
open V

theorem denJoin : DenJoin := by
  intro hW hA hO hT hL K₀ n g Φ Y c l _ hS hF k
  rcases g.eq_zero_or_pos with rfl | g0
  · obtain ⟨z, hz⟩ := hA K₀ n 0 Φ Y c l hS hF
    obtain ⟨C, hC⟩ := hW K₀ n 0 Φ Y c l hS hF z hz
    obtain ⟨q, le, hq⟩ := Nat.exists_infinite_primes C
    haveI := Fact.mk hq
    obtain ⟨j⟩ := (fieldRow.1 q).1
    have G := (hC q j.toRingHom le).1
    obtain ⟨s, y, e, γ, H⟩ := den_of (k := k) hL hS hF j.toRingHom hz.1 isSymplectic_one (funext fun i => i.elim0) (spanning_dimension_zero _) (spanning_dimension_zero _) fun _ =>
      ⟨z, 1, 1, 1, one_ne_zero, hz, G, ⟨hz.1, fun i => by simp, value_at_centre hF _ hz.1 _, fun a m m' _ => ⟨1, fun i => by
        rw [value_at_centre hF _ hz.1, one_mul, show m = m' from funext fun i => i.elim0]⟩⟩, ⟨1, funext fun i => i.elim0⟩,
        funext fun i => i.elim0, funext fun i => i.elim0, funext fun i => i.elim0⟩
    exact ⟨q, _, _, z, s, y, e, γ, hz, G, H⟩
  · obtain ⟨q, _, j, z, δ, G, _, m, m', a, b, d, p, ns, i1, i2, H⟩ := hO K₀ n g Φ Y c l hS hF g0
    obtain ⟨s, y, e, γ, H⟩ := den_of (k := k) hL hS hF j a.1 d p (hT G _ m g k i1 ns) (hT G _ m' g k i2 ns) H
    exact ⟨q, _, _, z, s, y, e, γ, a, b, H⟩

end MumfordTateTateForms.LG.LevelRing
