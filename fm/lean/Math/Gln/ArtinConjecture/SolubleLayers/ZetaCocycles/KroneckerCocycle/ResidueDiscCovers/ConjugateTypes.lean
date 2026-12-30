import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FlipDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.ClassicalVectors
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Local
noncomputable section
open NumberField Filter Topology
namespace ArtinSoluble.Z.K.ResidueDiscCover
open ArtinSoluble.P ArtinSoluble.P.Phase
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {C : Type} [NormedField C]
  [NormedAlgebra (PadicAlgCl p) C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p]
  (T : FlipDat X B f) (L : Cover B f κ)

theorem types_conj (r) : ∃ s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ u x, X.j (T.τ u r x) = s (X.j (T.τ u 0 x)) := by
  let := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) C := .of_algebraMap_eq fun _ => rfl
  let g : C ≃ₐ[ℚ_[p]] C := .ofRingEquiv (f := B.ς) (congrFun ((Padic.denseRange_ratCast p).equalizer
    ((AddMonoidHomClass.isometry_of_norm B.ς B.norm_ς).continuous.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _) (by ext; simp)))
  induction r with
  | zero => exact ⟨1, fun _ _ => rfl⟩
  | succ r h =>
    obtain ⟨s, h⟩ := h
    refine ⟨g.restrictNormal _ * s, fun u x => (algebraMap _ C).injective ?_⟩
    rw [AlgEquiv.mul_apply, g.restrictNormal_commutes, ← h, ← T.c_coe, ← T.c_coe]
    exact T.succ u r x

theorem types_same (b₀ r) : ∃ b : (Af k)ˣ, ∀ b' : (Af k)ˣ, (∀ w ∉ (X.flip (T.τ true 0) b₀).mixed, b'.val w = b.val w) →
    (X.flip (T.τ true 0) b₀).Same (X.flip (T.τ true r) b') := by
  obtain ⟨s, h⟩ := types_conj T r
  refine CMTypeData.exists_same (X.flip (T.τ true 0) b₀) (X.flip (T.τ true r) 1) rfl s fun σ σ' (e : ∀ x, X.j (σ' x) = s (X.j (σ x))) => ?_
  have A (u) : σ' = T.τ u r ↔ σ = T.τ u 0 := by simp only [RingHom.ext_iff, ← X.j.injective.eq_iff, e, h, s.injective.eq_iff]
  have D (σ r) : ComplexEmbedding.conjugate σ = T.τ true r ↔ σ = T.τ false r := by rw [T.conj]; exact star_involutive.eq_iff
  obtain ⟨w, i, -⟩ := existsUnique_induces X.ι σ
  have i' : Induces X.ι σ' w := fun x => by
    have N (x) : ‖s x‖ = ‖x‖ := (spectralNorm_eq_of_equiv s x).symm
    simp only [i x, CMTypeData.ι, RingHom.comp_apply, norm_algebraMap', RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e, N]
  have O {σ σ'} (i : Induces X.ι σ w) (i' : Induces X.ι σ' w) (m : σ ∈ X.Φ) : σ' ∈ X.Φ :=
    by_contra fun n => Set.eq_empty_iff_forall_notMem.1 T.ordinary w ⟨⟨σ, m, i⟩, σ', n, i'⟩
  simp only [CMTypeData.flip, Finset.mem_filter, Finset.mem_univ, ne_eq, D, A, Iff.intro (O i i') (O i' i)]

theorem locFn_analytic {n : Type} [Fintype n] [DecidableEq n] (r s : ℕ) (x : n → Af k) {m : ℕ} (hm : m ≠ 0) (e) :
    L.IsAnalytic r (T.locFn L r s x m e) := by
  classical
  have := B.complete
  have := IsUltrametricDist.of_normedAlgebra (PadicAlgCl p) (L := C)
  have := LubinTateResidues.charZero B
  have A (d : (n × Bool) × Fin (f - 1) →₀ ℕ) : LubinTateResidues.Ana L r fun z => ∏ i, (z i / p ^ s) ^ d i := .of_forall fun h b => by
    have : LubinTateResidues.Ser ((p : ℝ)⁻¹ ^ 0) fun z : _ → C => ∏ i, (z i / p ^ s) ^ d i := ⟨.monomial d (∏ i, ((p : C) ^ s)⁻¹ ^ d i),
      tendsto_const_nhds.congr' ((eventually_cofinite_ne d).mono fun _ n => by simp [MvPowerSeries.coeff_monomial, n]),
      fun z _ => by simp [sumAt, MvPowerSeries.coeff_monomial, div_eq_inv_mul, mul_pow, Finset.prod_mul_distrib]⟩
    exact (this.subst (by simp) (g := 1) (fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp) (w := LubinTateResidues.movingEmbeddings L r b) ((LubinTateResidues.norm_zz_le_iff_dvd ..).2 (by simp))
      (by simp [add_comm])).shrink h.zero_le
  have ps : 0 < ‖(p : C) ^ s‖ := norm_pos_iff.2 (NeZero.ne _)
  obtain ⟨h, l⟩ := exists_pow_lt_of_lt_one (mul_pos (norm_pos_iff.2 (Nat.cast_ne_zero (R := C).2 hm)) ps) (LubinTateResidues.inv_prime_lt_one₆ (p := p))
  convert (A (Finsupp.equivFunOnFinite.symm fun i => e i.1.1 (T.τ i.1.2 (r + 1 + i.2)))).isAnalytic.indicator
    {y | ∀ a, ‖B.type L.τ₀ 0 (y a) / p ^ s - T.c (padicEmb X.ι (T.τ a.2 0) (x a.1))‖ ≤ ‖(m : C)‖} h fun b m a d i => by
      rw [Pi.add_apply, map_add, add_div, add_sub_right_comm]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (m i) ?_)
      rw [norm_div, div_le_iff₀ ps]
      exact ((LubinTateResidues.norm_type_le_iff ..).2 (d i)).trans l.le
  ext y
  rw [FlipDat.locFn, Fintype.prod_ite_zero, Set.indicator_apply]
  exact if_congr .rfl (Eq.symm (Fintype.prod_prod_type _)) rfl

theorem tendsto_tv_cofinite_zero {d : Type} [Fintype d] [DecidableEq d] (h7 : 7 ≤ p) {r} {Φ : (d → WittVector p κ) → C} (h : L.IsAnalytic r Φ) (e) :
    Tendsto (L.tv r Φ e) cofinite (𝓝 0) := by
  classical
  obtain ⟨a, b⟩ : ‖L.ξ‖ < ‖L.rad 0‖ ^ 2 ∧ ‖L.rad 0‖ < 1 := Phase.LT.rad_zero_bounds _ h7
  replace a := a.trans_le (pow_le_of_le_one (norm_nonneg _) b.le two_ne_zero)
  refine squeeze_zero_norm (fun α => le_mul_of_one_le_right (norm_nonneg _) ?_)
    (Cover.testVector_converges_and_decays h7 h 0 (by simp) (ρ := fun _ => L.rad 0) (by simp [a]) (fun _ => b) e).1
  rw [Teich.normTeichmuller₂, Phase.norm_mon]
  refine Real.one_le_rpow (Finset.one_le_prod₀ fun i _ => Real.one_le_rpow_of_pos_of_le_one_of_nonpos ((norm_nonneg _).trans_lt a) b.le ?_) (Teich.e_pos _).le
  simpa using show (0 : ℚ) ≤ α.1 i from (α.2 i).le

end ArtinSoluble.Z.K.ResidueDiscCover
