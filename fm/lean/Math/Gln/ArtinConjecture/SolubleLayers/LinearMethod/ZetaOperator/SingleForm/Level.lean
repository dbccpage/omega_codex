import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.SingleForm.IntegralEigenvalue
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.SingleForm.BoundaryVector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.RamifiedTest
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ToralForms
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.SingleFormEigenvalue
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ Under auxiliaryObject₂)
open C.Rec (Pole)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
  {𝒱 : Weight N} {e : ℕ} {J : ∀ v, Subgroup (GL (Fin N) (𝒦 v))}

variable (Q 𝒱 e J) in
structure Fine : Prop where
  cc : ∀ v, IsCc (nebentypusIndicator (R := ℂ_[p]) (J v) 1)
  le : ∀ v, ∀ g ∈ J v, g ∈ Vec.cpt (𝒦 v) N
  free : ∀ v, ∀ g ∈ J v, IsOfFinOrder g → g = 1
  occ : ∀ (K : IntermediateField ℚ Qb) [NumberField K] [Algebra k K] (X : Frame Q K 𝒦) (f : Z.Form) (S : Set (RamanujanSelberg.Pl K)), S.Finite →
    ArtinGalois.Z.HasWeights₂ f K (fun _ => 𝒱.wt) → (∀ v : QPlace, v.char = p → Fam.ToralAt f v e) → (∀ v ∉ above p S, f.Unr v) →
    ∃ (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : IsNeat U) (η : _), (∀ a : FiniteAdelicGeneralLinear₂ K N, part (tame p K)ᶜ a ∈ U ↔ ∀ v, a.map (X.π v) ∈ J v) ∧
      (X.level 𝒱 hU 1).IsStd p S 1 ∧ IsClass (X.level 𝒱 hU 1).IsCo (fun w => (eulerAt K f w).map Q.ι) η ∧ ¬ Exact (X.level 𝒱 hU 1).IsCo η

theorem mem_cpt {K : PField p} {J : Subgroup (GL (Fin N) K)} (int : ∀ g ∈ J, ∀ a b, ‖g a b‖ ≤ 1) (g) (h : g ∈ J) : g ∈ Vec.cpt K N := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have le {g} (h : g ∈ J) : ‖g.1.det‖ ≤ 1 := by
    rw [Matrix.det_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
    rw [norm_units_zsmul, norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => int g h _ _
  refine ⟨int g h, (le h).antisymm (le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) (le (inv_mem h))))⟩
  rw [← norm_mul, ← Matrix.det_mul, g.mul_inv, Matrix.det_one, norm_one]

variable (Q 𝒦 𝒱) in
theorem exists_fine (he : 0 < e) : ∃ J, Fine (𝒦 := 𝒦) Q 𝒱 e J := by
  obtain ⟨J, h, occ⟩ := exists_toral_level Q 𝒦 𝒱 he
  have le v := mem_cpt (J := (J v).toSubgroup) fun g m => (h v g m).1
  exact ⟨fun v => J v, fun v => isCc_nebentypusIndicator₂ (J v).isOpen (Vec.RationalInterpolation.isCompact_cpt.of_isClosed_subset (J v).isClosed (le v)) (.const _),
    le, fun v g m => (h v g m).2, occ⟩

theorem Fine.exists_isInt [Nonempty P] (hJ : Fine Q 𝒱 e J) (sum : ∑ i, 𝒱.wt i = 0) {M} (lat : IsLat (𝒦 := 𝒦) (𝒱 := 𝒱) M) {C : Fam.Coef p}
    {𝔭 : Periods Q} {X : Frame Q K 𝒦} (Z : Zeta F N 𝔭 X) (A : Aux p K) (V) {f : ArtinSoluble.Z.Form} (wt : ArtinGalois.Z.HasWeights₂ f K fun _ => 𝒱.wt)
    (top : ∀ v : QPlace, v.char = p → Fam.ToralAt f v e) {e'} (toral : ∀ v, Fam.ToralAt f v e') (hq : ∀ v, Under K v A.q' → f.Unr v)
    (ae : ∀ᶠ w in cofinite, (∀ v, Under K v w → f.Unr v) ∧ ∀ i, Q.ι ((eulerAt K f w).coeff i) ∈ C.Br)
    {z} (hz : IsCentral Q.ι f z) {ω : ∀ v, Chars (𝒦 v)ˣ ℂ_[p]}
    (hω : ∀ v u, (z (X.inc v u) : ℂ_[p]) = ω v u * ((∏ σ, embIn ℂ_[p] σ u.val) * (p : ℂ_[p]) ^ (-(Algebra.norm ℚ_[p] u.val).valuation)) ^ N.choose 2) :
    (∀ y, (z y : ℂ_[p]) ∈ C.Br) ∧ ∃ G, IsInt A.S C M V G ∧ ∀ s χ f', IsTwist p A.S (toChar χ) → X.IsCrit s 𝒱 χ f f' →
      (∀ w ∈ tame p K \ A.S, ∀ ϖ, RamanujanSelberg.Unif w ϖ → (eulerAt K f' w).map Q.ι = ((eulerAt K f w).map Q.ι).comp (.C (χ (idele w ϖ) : ℂ_[p]) * .X)) →
      ∀ w : ∀ v, (𝒦 v)ˣ →₀ ℂ_[p], G (toChar χ) (X.t F s 𝒱 χ fun v => spread (w v) (nebentypusIndicator (J v) 1)) =
        (Z.sign s : ℤ) * 𝔭.value s A f' * ∏ v, mass N (w v) (ω v) := by
  have fin := A.finite.union (eventually_cofinite.1 (ae.mono fun _ h => h.1))
  obtain ⟨U₀, h₀, η₀, mem₀, std₀, cl₀, ne₀⟩ := hJ.occ K X f _ fin wt top fun v =>
    not_imp_comm.1 fun n => .inr ⟨ArtinSoluble.C.Zeta.pl K v, .inr fun h => n (h v rfl), rfl⟩
  obtain ⟨v₀⟩ := ‹Nonempty P›
  obtain ⟨U, hU, φ, std, mem, reg, -, ⟨η, cl, ne⟩, val⟩ := Z.ramified A fin Set.subset_union_left (·.elim A.notMem (· hq)) std₀
    ⟨_, ZetaEigenvalues.pl_not_mem_tame X v₀, fun u m o => by
      have := hJ.free v₀ _ ((mem₀ u).1 (std₀.prod _ u m) v₀)
      rw [ZetaEigenvalues.map_π] at this
      exact (map_eq_one_iff _ (Units.map_injective (Matrix.map_injective (X.iso v₀).injective))).1 (this (MonoidHom.isOfFinOrder _ o))⟩ wt toral cl₀ ne₀
  simp only [mem₀] at mem
  obtain ⟨cen, G, int, h⟩ := SingleFormEigenvalue.exists_isInt C V Z fin std M (fun u m i j => witt_le C <| by
    rw [← (ZetaEigenvalues.tensor_local_eq_character_smul_rep X (𝒱 := 𝒱) (χ := 1) u).trans (one_smul ℂ_[p] _)]
    exact lat _ (fun v => hJ.le v _ ((mem u).1 (std.prod _ u m) v)) i j) wt (ae.mono fun _ h => h.2) cl ne reg
  refine ⟨cen z hz, G, int, fun s χ f' tw crit eul w => h _ _ _ fun θ c => ?_⟩
  obtain ⟨cor, hk⟩ := X.cor_spread sum std (Φ := fun v => nebentypusIndicator (J v) 1) (fun a => by classical simp only [nebentypusIndicator_subgroup_eq, mem, Finset.prod_boole]; simp) w
  have := (Cl.exacts _).add_mem (val s χ f' tw crit eul _ (fun v => isCc_spread (hJ.cc v) (w v)) cor θ c)
    ((Cl.exacts _).smul_mem ((Z.sign s : ℤ) * 𝔭.value s A f') (hk f z ω wt hz hω θ c))
  rwa [smul_sub, sub_add_sub_cancel, smul_smul] at this

end ArtinSoluble.L.Op.SingleFormEigenvalue
