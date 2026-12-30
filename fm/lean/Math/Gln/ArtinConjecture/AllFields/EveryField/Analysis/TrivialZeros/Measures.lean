import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TrivialZeros.Coordinates
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModulusChange.EulerFactorCancellation
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.TrivialZeros
open ArtinSoluble ArtinSoluble.L Filter Topology Iwasawa
variable {p : ℕ} [Fact p.Prime] {O B C A G Λ P : Type} [DecidableEq P] [CommRing O] [CommRing Λ] [Ring B] [Algebra O B] [NormedField C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C]
  [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {j : O →+* C}

def zm (Z : (G → P → B) → Λ) (α : P) (v : B) : Iwasawa Λ G := Classical.epsilon fun x => ∀ (U : OpenSubgroup G) (g : G),
  (proj U x).coeff g = Z fun c β => if g⁻¹ * c ∈ U ∧ β = α then v else 0

theorem exists_dat (ok : Ok p j) (b : PadicOrthonormalBasis p O B) (cpl : Diag.IsPadicallyComplete p B) (sep : ∀ v : B, (∀ n : ℕ, (p : B) ^ n ∣ v) → v = 0) (Z : (G → P → B) →+ Λ) {ι : Λ →+* A} {M : ℝ}
    (le : ∀ a, ‖ι a‖ ≤ M) (lin : ∀ (a : O) t, ι (Z (a • t)) = j a • ι (Z t)) (χ : Chars G C) :
    ∃ D : Dat p B A j χ P, (∀ t, D.Y t = ι (Z t)) ∧ ∀ α v, D.ζ α v = ev ι (zm Z α v) χ := by
  have (U : OpenSubgroup G) := Fintype.ofFinite (G ⧸ U.toSubgroup)
  obtain ⟨Y, hY⟩ : ∃ Y : (G → P → B) →ₛₗ[j] A, ∀ t, Y t = ι (Z t) := ⟨⟨⟨fun t => ι (Z t), by simp⟩, lin⟩, fun _ => rfl⟩
  let δ {U : OpenSubgroup G} (q : G ⧸ U.toSubgroup) (α : P) : B →ₗ[O] G → P → B := .pi fun c => .pi fun β => if q = c ∧ β = α then .id else 0
  have hδ {U : OpenSubgroup G} (q : G ⧸ U.toSubgroup) (α v c β) : δ q α v c β = if q = c then if β = α then v else 0 else 0 := by
    simp only [δ, LinearMap.pi_apply, ite_and]; split_ifs <;> rfl
  clear_value δ
  have spec (α v U q) : (proj U (zm Z α v)).coeff q = Z (δ q α v) := by
    have e (U : OpenSubgroup G) (g : G) : (fun c β => if g⁻¹ * c ∈ U ∧ β = α then v else 0) = δ (U := U) g α v := by ext; simp [hδ, ite_and, QuotientGroup.eq]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [zm, e]
    refine Classical.epsilon_spec (RankInduction₂.Purity₃.ModulusChange.Dist.exists_meas (a := fun U (g : G) => Z (δ (U := U) g α v)) fun U V s g h => ?_) U g
    simp only [← map_sum]; congr 1; ext c β
    simp only [Finset.sum_apply, hδ, QuotientGroup.out_eq', Finset.sum_ite_eq', h, eq_comm (a := (c : G ⧸ V.toSubgroup))]
  have lim (α v) : Tendsto (fun U : OpenSubgroup G => ∑ q : G ⧸ U.toSubgroup, (χ q.out).val • Y (δ q α v)) atBot (𝓝 (ev ι (zm Z α v) χ)) := by
    refine (Integ.tendsto_riemannSum_integral (p := p) le (Chars.continuous_val χ) (zm Z α v)).congr fun U => ?_
    simp only [hY, ← spec, Integ.riemannSum₃, Integ.S_mapDomain]
    exact Finsupp.sum_fintype (proj U (zm Z α v)).coeff (fun q a => (χ q.out).val • ι a) (by simp)
  refine ⟨⟨ok, b, cpl, sep, M, Y, fun α => ⟨⟨fun v => ev ι (zm Z α v) χ, fun v w => tendsto_nhds_unique (lim _ _) ?_⟩, fun a v => tendsto_nhds_unique (lim _ _) ?_⟩,
    fun t => hY t ▸ le _, fun _ _ => (let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C; norm_ev_le (p := p) le _ _),
    fun I e ℓ he fr on u hu α v => ?_⟩, hY, fun _ _ => rfl⟩
  · simpa only [map_add, smul_add, Finset.sum_add_distrib] using (lim α v).add (lim α w)
  · simpa only [map_smul, Y.map_smulₛₗ, Finset.smul_sum, smul_comm (j a)] using (lim α v).const_smul (j a)
  have one (c) : ‖χ c * u‖ ≤ 1 := mul_le (Chars.norm_eq_one χ c).le hu
  refine hasSum_near ok Y (fun t => hY t ▸ le _) he (f := fun (U : OpenSubgroup G) i => ∑ q : G ⧸ U.toSubgroup, ℓ i (χ q.out * u) • δ q α v) (fun U => ?_) ((lim α v).const_smul u) fun n => ?_
  · simp only [map_sum, Finset.smul_sum, Y.map_smulₛₗ, smul_smul, mul_comm (e _), mul_comm u]
    exact hasSum_sum fun q _ => (on _ (one _)).smul_const _
  obtain ⟨V, k⟩ := Integ.exists_oscillationLe (p := p) (Chars.continuous_val χ) (pow_pos ok.pos n)
  filter_upwards [eventually_le_atBot V] with U sub i c β
  obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup c
  have := dvd_smul ((fr i).congr (y := χ c * u) ok (one (c * x)) (by rw [norm_sub_rev, ← sub_mul, mul_comm]; exact mul_le hu (k c x (sub x.2)))) v
  by_cases h : β = α
  · simpa [hδ, h, hx, sub_smul] using this
  · simp [hδ, h]
end ArtinAllFields.EF.An.TrivialZeros
