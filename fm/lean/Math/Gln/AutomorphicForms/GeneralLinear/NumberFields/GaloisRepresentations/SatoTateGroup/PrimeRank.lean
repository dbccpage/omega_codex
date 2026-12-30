import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateGroup.PrimeRankLattice

open Matrix MeasureTheory
open ModelCorollaries.Statement (Rep)
open Subgroup (connectedComponentOfOne)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open GeneralLinearForms.Link.ST (Irr Scalar traceNormSq)
open GeneralLinearForms.Link.SatoTateComponents (LieIrr)

namespace Prime
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [n : (connectedComponentOfOne Γ).Normal] {d : ℕ} {ρ : Rep Γ d}
theorem core (a : SatoTateComponents.St_ann) (hp : d.Prime) (irr : Irr ρ) (nf : ¬Flat ρ) (dg : ∀ y : connectedComponentOfOne Γ, (ρ y).1.IsDiag) :
    (∀ x, ∃ σ : Equiv.Perm (Fin d), ∀ i j, i ≠ σ j → (ρ x).1 i j = 0) ∧ ∀ s : UnitaryMatrixGroup₂ d, s.1.IsDiag → s.1.det = 1 → ∃ x, ρ x = s := by
  have := Fact.mk hp
  obtain ⟨χ, hχ⟩ : ∃ χ : connectedComponentOfOne Γ →* Fin d → Circle, ∀ y : connectedComponentOfOne Γ, (ρ y).1 = diagonal fun j => (χ y j : ℂ) :=
    ⟨.mk' (fun y j => ⟨_, norm_diag _ (dg y) j⟩) fun y y' => funext fun j => Subtype.ext (by
      show (ρ (y * y')).1 j j = (ρ y).1 j j * (ρ y').1 j j
      rw [map_mul, Submonoid.coe_mul, ← (dg y).diagonal_diag, diagonal_mul, diagonal_apply_eq]), fun y => (dg y).diagonal_diag.symm⟩
  have cχ : Continuous χ := continuous_pi fun j => continuous_induced_rng.2
    (((continuous_subtype_val.comp (ρ.continuous.comp continuous_subtype_val)).matrix_elem j j).congr fun y => congr($(hχ y) j j).trans (diagonal_apply_eq ..))
  have key x i j (h : (ρ x).1 i j ≠ 0) y : χ (MulAut.conjNormal x y) i = χ y j := Circle.ext (mul_right_cancel₀ h (by
    have : ρ (MulAut.conjNormal x y) * ρ x = ρ x * ρ y := by simp
    have := congr($(this).1 i j)
    rwa [Submonoid.coe_mul, Submonoid.coe_mul, hχ, hχ, diagonal_mul, mul_diagonal, mul_comm ((ρ x).1 i j)] at this))
  let G : Subgroup (Equiv.Perm (Fin d)) := ⟨⟨⟨{σ | ∃ x, ∀ y j, χ (MulAut.conjNormal x y) (σ j) = χ y j},
    fun ⟨x, h⟩ ⟨x', h'⟩ => ⟨x * x', fun y j => by simp [h, h']⟩⟩, 1, by simp⟩, fun ⟨x, h⟩ => ⟨x⁻¹, fun y j => by rw [← h]; simp⟩⟩
  choose σ hσ using fun x => exists_perm (ρ x)
  have same x i j (h : (ρ x).1 i j ≠ 0) y : χ y i = χ y (σ x j) := by
    obtain ⟨y, rfl⟩ := (MulAut.conjNormal x).surjective y
    rw [key x i j h, key x _ j (hσ x j)]
  have j₀ : Fin d := ⟨0, hp.pos⟩
  have orb : MulAction.orbit G j₀ = .univ := by
    rcases irr.2 (Submodule.pi (MulAction.orbit G j₀)ᶜ fun _ => ⊥) fun x v h i k => show ∑ j, (ρ x).1 i j * v j = 0 from Finset.sum_eq_zero fun j _ => by_contra fun z => by
      obtain ⟨g, rfl⟩ : j ∈ MulAction.orbit G j₀ := by_contra fun m => right_ne_zero_of_mul z (h j m)
      refine k ⟨⟨Equiv.swap (σ x (g • j₀)) i, 1, fun y l => ?_⟩ * ⟨σ x, x, fun y l => key x _ l (hσ x l) y⟩ * g, Equiv.swap_apply_left ..⟩
      simpa using Equiv.apply_swap_eq_self (v := χ y) (same x _ _ (left_ne_zero_of_mul z) y).symm l
      with e | e
    · simpa using (Submodule.eq_bot_iff _).1 e (Pi.single j₀ 1) fun i k => Pi.single_eq_of_ne (fun e : i = j₀ => k (e ▸ MulAction.mem_orbit_self _)) _
    · exact Set.eq_univ_of_forall fun i => by_contra fun k => one_ne_zero' ℂ (e.ge (Submodule.mem_top (x := 1)) i k)
  obtain ⟨⟨c, x, hc⟩, oc⟩ := exists_prime_orderOf_dvd_card' (G := G) d (by simpa [MulAction.index_stabilizer, orb] using (MulAction.stabilizer G j₀).index_dvd_card)
  replace oc : orderOf c = d := (Subgroup.orderOf_coe (H := G) ⟨c, x, hc⟩).trans oc
  have cy := Equiv.Perm.isCycle_of_prime_order'' (σ := c) (by simpa) (by simpa)
  have mv i : c i ≠ i := Equiv.Perm.mem_support.1 (Finset.eq_univ_of_card c.support (by simp [← cy.orderOf, oc]) ▸ Finset.mem_univ i)
  have tr i j := cy.exists_pow_eq (mv i) (mv j)
  have cst {B : Type} (k : Fin d → B) (h : k ∘ c = k) i j : k i = k j := by
    obtain ⟨m, rfl⟩ := tr i j
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', ih]; exact (congrFun h _).symm
  let R : AddSubgroup (Fin d → ℤ) := ⟨⟨⟨{k | ∀ y, ∏ b, χ y b ^ k b = 1}, fun h h' y => by simp [_root_.zpow_add, Finset.prod_mul_distrib, h y, h' y]⟩, by simp⟩,
    fun h y => by simp [h y]⟩
  have df y (m : ℤ) i j : ∏ b, χ y b ^ (m • (Pi.single i 1 - Pi.single j 1 : Fin d → ℤ)) b = (χ y i / χ y j) ^ m := by
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_comm m, _root_.zpow_mul, Finset.prod_zpow, _root_.zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    simp [Pi.single_apply, div_eq_mul_inv]
  have rel k (h : k ∈ R) : ∀ i j, k i = k j := cst k (by_contra fun ne => nf fun y hy => ⟨χ ⟨y, hy⟩ j₀, by
    have e : χ ⟨y, hy⟩ ∘ c = χ ⟨y, hy⟩ := funext fun i => by
      obtain ⟨m, m0, hm⟩ := lattice c (oc ▸ pow_orderOf_eq_one c) tr R.toIntSubmodule (fun k h y => by
        simpa only [← hc y, Function.comp] using (Equiv.prod_comp c _).trans (h _)) h ne i
      have : PreconnectedSpace (connectedComponentOfOne Γ) := Subtype.preconnectedSpace isPreconnected_connectedComponent
      have := isPreconnected_univ.constant_of_mapsTo (Polynomial.nthRootsFinset m.natAbs (1 : ℂ)).finite_toSet.isDiscrete
        (f := fun y => ((χ y i / χ y (c i) : Circle) : ℂ)) (continuous_subtype_val.comp (by fun_prop : Continuous fun y => χ y i / χ y (c i))).continuousOn (fun y _ => (Polynomial.mem_nthRootsFinset (Int.natAbs_pos.2 m0) _).2
          (congrArg (fun z : Circle => (z : ℂ)) (pow_natAbs_eq_one.2 ((df y m i _).symm.trans (hm y))))) (Set.mem_univ ⟨y, hy⟩) (Set.mem_univ 1)
      exact (div_eq_one.1 (Circle.ext (by simpa using this))).symm
    rw [hχ ⟨y, hy⟩, smul_one_eq_diagonal]
    exact congrArg diagonal (funext fun i => congrArg Subtype.val (cst _ e i j₀))⟩)
  refine ⟨fun x => ⟨σ x, fun i j ne => by_contra fun z => ?_⟩, fun s ds e => ?_⟩
  · simpa [ne, ne.symm] using rel _ (fun y => (df y 1 i (σ x j)).trans (by simp [same x i j z])) i (σ x j)
  have : CompactSpace (connectedComponentOfOne Γ) := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  obtain ⟨t, ht⟩ : ∃ t : Fin d → Circle, s.1 = diagonal fun j => (t j : ℂ) := ⟨fun j => ⟨_, norm_diag s ds j⟩, ds.diagonal_diag.symm⟩
  obtain ⟨y, rfl⟩ := (a _ χ.range (isCompact_range cχ).isClosed).le (show t ∈ _ from fun k h => by
    rw [ht, det_diagonal] at e
    simp [rel k (fun y => h _ ⟨y, rfl⟩) _ j₀, Finset.prod_zpow, show ∏ j, t j = 1 from Circle.ext ((map_prod Circle.coeHom t _).trans e)])
  exact ⟨y, Subtype.ext ((hχ y).trans ht.symm)⟩
end Prime

theorem s_prime (a : SatoTateComponents.St_ann) : SatoTateComponents.ForLie fun Γ _ _ _ => St_prime Γ := by
  intro Γ _ _ _ _ _ _ d ρ hp irr nl nf
  have : (connectedComponentOfOne Γ).Normal := GaussianFoundations.Lie.normal_component
  obtain ⟨W, st, ne⟩ : ∃ W : Submodule ℂ (Fin d → ℂ), (∀ g : connectedComponentOfOne Γ, ∀ x ∈ W, (ρ g).1 *ᵥ x ∈ W) ∧ ¬(W = ⊥ ∨ W = ⊤) :=
    by_contra fun h => nl ⟨hp.pos, fun W st => by_contra fun k => h ⟨W, st, k⟩⟩
  obtain ⟨V, dg⟩ := Prime.exists_diag (fun y : connectedComponentOfOne Γ => ρ y) (Prime.span_eigen (W := Fin d → ℂ)
    ⟨⟨fun g => toLin' (ρ g).1, by simp; rfl⟩, fun g h => by simp [toLin'_mul]; rfl⟩ _ (by simpa) irr.2 W st (not_or.1 ne).1 (not_or.1 ne).2)
  let τ : Rep Γ d := ⟨.mk' (fun x => V⁻¹ * ρ x * V) fun x y => by simp [mul_assoc], by fun_prop⟩
  have e x : ρ x = V * τ x * V⁻¹ := show _ = V * (V⁻¹ * ρ x * V) * V⁻¹ by group
  obtain ⟨h, k⟩ := Prime.core (ρ := τ) a hp (ModelCorollaries.Statement.IsIrreducible.of_semiconj irr (Unitary.toUnits V⁻¹) fun g =>
    congrArg Subtype.val (show V⁻¹ * ρ g = τ g * V⁻¹ by rw [e]; group)) (fun f => nf fun y hy => (f y hy).imp fun c s => by
      rw [e, Submonoid.coe_mul, Submonoid.coe_mul, s, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Submonoid.coe_mul, mul_inv_cancel]; rfl) dg
  exact ⟨V, fun _ ⟨x, s⟩ => s ▸ h x, fun s ds o => (k s ds o).imp fun x s => (e x).trans (by rw [s])⟩

end GeneralLinearForms.Link.SatoTateGroupIdentification
