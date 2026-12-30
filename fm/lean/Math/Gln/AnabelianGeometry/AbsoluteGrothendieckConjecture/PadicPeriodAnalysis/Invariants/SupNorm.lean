import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SpectralNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA MvPowerSeries Finset Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def tateRepresentableSubring : Subring S.Ainf :=
  ((Ideal.Quotient.mk (Ideal.span S.rel)).comp
    (AddMonoidAlgebra.mapRingHom (padicRationalSpace p S.h) (S.PolydiscTateAlgebra ⊤).subtype)).range

theorem tateRepresentableSubring_rep {x : S.Ainf} (hx : x ∈ tateRepresentableSubring S) : (tateRepresentatives S x).Nonempty := by
  obtain ⟨z, rfl⟩ := hx
  refine ⟨AddMonoidAlgebra.mapRingHom (padicRationalSpace p S.h) (S.PolydiscTateAlgebra ⊤).subtype z, fun a => ?_, rfl⟩
  rw [AddMonoidAlgebra.coeff_mapRingHom]
  exact (z.coeff a).2

theorem A_le_R0 (n : ℕ) : S.A n ⊤ ≤ tateRepresentableSubring S := by
  refine Subring.closure_le.2 ?_
  rintro x ⟨a, -, f, hf, rfl⟩
  refine ⟨AddMonoidAlgebra.single a ⟨f, hf⟩, ?_⟩
  rw [RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single]
  rfl

def quotientRingSeminorm : RingSeminorm (tateRepresentableSubring S) where
  toFun x := S.qnorm (x : S.Ainf)
  map_zero' := qnorm_zero S
  add_le' x y := (qnorm_add_le S (tateRepresentableSubring_rep S x.2) (tateRepresentableSubring_rep S y.2)).trans
    (max_le_add_of_nonneg (zero_le_qnorm S _) (zero_le_qnorm S _))
  neg' x := qnorm_neg S x
  mul_le' x y := qnorm_mul_le S (tateRepresentableSubring_rep S x.2) (tateRepresentableSubring_rep S y.2)

theorem quotientRingSeminorm_apply (x : tateRepresentableSubring S) : quotientRingSeminorm S x = S.qnorm x := rfl

theorem quotientRingSeminorm_one : quotientRingSeminorm S 1 ≤ 1 := qnorm_one_le S

theorem isNonarchimedean_quotientRingSeminorm : IsNonarchimedean (quotientRingSeminorm S) := fun x y =>
  qnorm_add_le S (tateRepresentableSubring_rep S x.2) (tateRepresentableSubring_rep S y.2)

theorem snorm_eq_smoothingFun₂ (x : tateRepresentableSubring S) : S.snorm x = smoothingFun (quotientRingSeminorm S) x := by
  rw [W4Base.snorm, smoothingFun, ← (Equiv.pnatEquivNat.symm).iInf_comp]
  congr 1
  funext k
  simp [quotientRingSeminorm_apply, Equiv.pnatEquivNat]

theorem snorm_add_le {x y : S.Ainf} (hx : x ∈ tateRepresentableSubring S) (hy : y ∈ tateRepresentableSubring S) :
    S.snorm (x + y) ≤ max (S.snorm x) (S.snorm y) := by
  have h := isNonarchimedean_smoothingFun (quotientRingSeminorm S) (quotientRingSeminorm_one S) (isNonarchimedean_quotientRingSeminorm S)
    ⟨x, hx⟩ ⟨y, hy⟩
  rw [← snorm_eq_smoothingFun₂, ← snorm_eq_smoothingFun₂, ← snorm_eq_smoothingFun₂] at h
  exact h

theorem snorm_mul_le {x y : S.Ainf} (hx : x ∈ tateRepresentableSubring S) (hy : y ∈ tateRepresentableSubring S) :
    S.snorm (x * y) ≤ S.snorm x * S.snorm y := by
  have h := map_mul_le_mul (smoothingSeminorm (quotientRingSeminorm S) (quotientRingSeminorm_one S)
    (isNonarchimedean_quotientRingSeminorm S)) ⟨x, hx⟩ ⟨y, hy⟩
  have e : ∀ z : tateRepresentableSubring S, smoothingSeminorm (quotientRingSeminorm S) (quotientRingSeminorm_one S)
      (isNonarchimedean_quotientRingSeminorm S) z = S.snorm z := fun z => (snorm_eq_smoothingFun₂ S z).symm
  rw [e, e, e] at h
  exact h

theorem snorm_pow {x : S.Ainf} (hx : x ∈ tateRepresentableSubring S) {m : ℕ} (hm : 1 ≤ m) :
    S.snorm (x ^ m) = S.snorm x ^ m := by
  have h := isPowMul_smoothingFun (quotientRingSeminorm S) (quotientRingSeminorm_one S) ⟨x, hx⟩ hm
  rw [← snorm_eq_smoothingFun₂, ← snorm_eq_smoothingFun₂] at h
  exact h

theorem snorm_neg (x : S.Ainf) : S.snorm (-x) = S.snorm x := by
  simp only [W4Base.snorm]
  congr 1
  funext k
  rw [neg_pow]
  rcases neg_one_pow_eq_or S.Ainf (k + 1) with h | h <;> rw [h]
  · rw [one_mul]
  · rw [neg_one_mul, qnorm_neg]

theorem snorm_one (D : LeafData S) : S.snorm 1 = 1 := by
  refine le_antisymm ((tate_snorm_le_qnorm S 1).trans (qnorm_one_le S)) ?_
  have h := D.ev_le D.n0 le_rfl 1 (one_mem _)
  rwa [map_one, norm_one] at h

theorem act_mem_lat (σ : G) {n : ℕ} {a : padicRationalSpace p S.h} (ha : a ∈ S.lat n) :
    S.act σ a ∈ S.lat n := by
  have ha' : ∀ i, ‖a i‖ ≤ (p : ℝ) ^ n := ha
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hb : ∀ j, ‖((p : ℚ_[p]) ^ n • a) j‖ ≤ 1 := by
    intro j
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Padic.norm_p, inv_pow,
      inv_mul_le_iff₀ hp, mul_one]
    exact ha' j
  show ∀ i, ‖(S.act σ a) i‖ ≤ (p : ℝ) ^ n
  intro i
  have h := S.act_lat σ _ hb i
  rw [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Padic.norm_p, inv_pow,
    inv_mul_le_iff₀ hp, mul_one] at h
  exact h

theorem actA_mem_levelAlgebra (D : LeafData S) (σ : G) {n : ℕ} {x : S.Ainf} (hx : x ∈ S.A n ⊤) :
    D.actA σ x ∈ S.A n ⊤ := by
  have hle : S.A n ⊤ ≤ (S.A n ⊤).comap (D.actA σ).toRingHom := by
    refine Subring.closure_le.2 ?_
    rintro y ⟨a, ha, f, hf, rfl⟩
    show D.actA σ (S.mono a f) ∈ S.A n ⊤
    rw [D.actA_mono]
    exact Subring.subset_closure ⟨S.act σ a, act_mem_lat S σ ha, S.semilinearActPowerSeries σ f,
      semilinearActPowerSeries_mem_restricted_top S σ hf, rfl⟩
  exact hle hx

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem supNormProperties_thm {S : W4Base p Cp G} (D : LeafData S) : supNormProperties D := by
  intro _ n _
  refine ⟨fun x hx y hy => Snorm.snorm_add_le S (Snorm.A_le_R0 S n hx)
      (Snorm.A_le_R0 S n hy), fun x hx m => ?_, fun x _ c => Snorm.snorm_mono_C_mul S c x,
    fun x _ σ => Snorm.snorm_actA S D σ x,
    fun s f hf M hM hfM => Snorm.snorm_sum_mono_le S s f hf hM hfM,
    fun x hx σ => Snorm.actA_mem_levelAlgebra S D σ hx⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, pow_zero]
    exact Snorm.snorm_one S D
  · exact Snorm.snorm_pow S (Snorm.A_le_R0 S n hx) hm

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
