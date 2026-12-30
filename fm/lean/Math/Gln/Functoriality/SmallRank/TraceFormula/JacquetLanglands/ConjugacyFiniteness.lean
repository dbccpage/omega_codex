import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.CentralDivisionAlgebra
import Gln.Functoriality.SmallRank.Adeles.DivisionAlgebra.ArchimedeanData
open scoped NumberField TensorProduct Topology Pointwise DefiniteUnitaryGroup
open MeasureTheory Filter Polynomial
noncomputable section
set_option linter.unusedSectionVars false
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
theorem cover {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] (Γ : Subgroup H)
    (fin : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ : Set H).Finite) {D Q₀ : Set H} (DQ : D ⊆ Q₀) (cQ : IsCompact Q₀)
    (fd : ∀ μ : Measure H, IsFundamentalDomain Γ D μ) (x : H) : ∃ γ ∈ Γ, ∃ q ∈ Q₀, x = γ * q := by
  let F : Γ → Set H := fun γ => (fun y => (γ : H) * y) ⁻¹' Q₀
  have cl : IsClosed (⋃ γ, F γ) := by
    refine LocallyFinite.isClosed_iUnion (f := F) (fun y => ?_) fun γ => cQ.isClosed.preimage (continuous_const.mul continuous_id)
    obtain ⟨N, cN, hN⟩ := exists_compact_mem_nhds y
    refine ⟨N, hN, ?_⟩
    refine ((fin _ (cQ.mul cN.inv)).preimage Subtype.val_injective.injOn).subset ?_
    rintro γ ⟨z, hz, hzN⟩
    exact ⟨⟨_, hz, _, Set.inv_mem_inv.2 hzN, by simp⟩, γ.2⟩
  let μ : Measure H := Measure.haar
  have ae : ∀ᵐ y ∂μ, y ∈ ⋃ γ, F γ := (fd μ).ae_covers.mono fun y ⟨γ, h⟩ =>
    Set.mem_iUnion.2 ⟨γ, DQ h⟩
  have z : μ (⋃ γ, F γ)ᶜ = 0 := mem_ae_iff.1 ae
  have e := cl.isOpen_compl.measure_eq_zero_iff μ |>.1 z
  have hx : x ∈ ⋃ γ, F γ := by
    by_contra h
    have : x ∈ (⋃ γ, F γ)ᶜ := h
    rw [e] at this
    exact this
  obtain ⟨γ, h⟩ := Set.mem_iUnion.1 hx
  exact ⟨_, Γ.inv_mem γ.2, _, h, by simp⟩
theorem fsb (h : DivisionIdeleGroupProperties) : FiniteClassesMeetCompact := by
  intro n E _ _ _ B _ _ _ A S hn hc hd hS hN Q hQ
  obtain ⟨-, lg, -, -, -, -, -, -, fin, uq, ⟨D, -, ⟨Q₀, cQ₀, DQ⟩, fd⟩, -⟩ := h n E B A S hn hc hd hS hN
  have := lg
  classical
  let θ : DivisionAlgebraAdelicUnits A → E[X] × ℤ := fun g => if h : ∃ p : Bˣ × ℤ, g = rationalUnits A p.1 * two A ^ p.2 then
    (minpoly E h.choose.1.val, h.choose.2) else 0
  have hF := (fin _ ((cQ₀.mul hQ).mul cQ₀.inv)).image θ
  refine hF.subset ?_
  rintro ⟨p, k⟩ ⟨c, hp, x, hx⟩
  change minpoly E c.val = p at hp
  subst hp
  change x⁻¹ * (rationalUnits A c * two A ^ k) * x ∈ Q at hx
  obtain ⟨γ, hγ, q, hq, rfl⟩ := cover (RationalUnitsLattice A) fin DQ cQ₀ fd x
  obtain ⟨⟨a, m⟩, ha, -⟩ := (uq γ).1 hγ
  simp only at ha
  subst ha
  have cT : ∀ y, two A ^ m * y = y * two A ^ m := fun y => ((DivisionAlgebraAdeles.two_comm A y).zpow_left m).eq
  have cU : ∀ y, two A ^ k * y = y * two A ^ k := fun y => ((DivisionAlgebraAdeles.two_comm A y).zpow_left k).eq
  have e : (rationalUnits A a * two A ^ m)⁻¹ * (rationalUnits A c * two A ^ k) * (rationalUnits A a * two A ^ m) =
      rationalUnits A (a⁻¹ * c * a) * two A ^ k := by
    rw [map_mul, map_mul, map_inv, mul_inv_rev]
    calc _ = (two A ^ m)⁻¹ * (((rationalUnits A a)⁻¹ * rationalUnits A c * (two A ^ k * rationalUnits A a)) * two A ^ m) := by
          simp only [mul_assoc]
      _ = _ := by rw [← cT, inv_mul_cancel_left, cU]; simp only [mul_assoc]
  have mem : rationalUnits A (a⁻¹ * c * a) * two A ^ k ∈ RationalUnitsLattice A :=
    mul_mem (Subgroup.mem_sup_left (MonoidHom.mem_range.2 ⟨_, rfl⟩))
      (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ _))
  refine ⟨rationalUnits A (a⁻¹ * c * a) * two A ^ k, ⟨?_, mem⟩, ?_⟩
  · rw [← e]
    have := Set.mul_mem_mul (Set.mul_mem_mul hq hx) (Set.inv_mem_inv.2 hq)
    convert this using 1
    group
  · have hh : ∃ p : Bˣ × ℤ, rationalUnits A (a⁻¹ * c * a) * two A ^ k = rationalUnits A p.1 * two A ^ p.2 := ⟨(a⁻¹ * c * a, k), rfl⟩
    have e2 : hh.choose = (a⁻¹ * c * a, k) := ((uq _).1 mem).unique hh.choose_spec rfl
    simp only [θ, dif_pos hh]
    rw [e2]
    simp only [Units.val_mul]
    rw [minpoly_conj]
end SimpleTraceFormula.JacquetLanglandsGeometricSide
