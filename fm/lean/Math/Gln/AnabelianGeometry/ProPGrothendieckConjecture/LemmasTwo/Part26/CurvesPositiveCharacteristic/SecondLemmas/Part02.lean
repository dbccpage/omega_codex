import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F Polynomial IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
theorem u1_lin {k F V : Type} [Field k] [Field F] [Algebra k F] [AddCommGroup V] [Module k V] {M : IntermediateField k F} {E : IntermediateField M F} (l : E →ₗ[M] M) (φ : V →ₗ[k] F)
    (m : ∀ u, φ u ∈ E) : ∃ ψ : V →ₗ[k] F, ∀ u, ψ u = (l ⟨φ u, m u⟩).1 := by
  refine ⟨⟨⟨fun u => (l ⟨φ u, m u⟩).1, fun a b => ?_⟩, fun c a => ?_⟩, fun _ => rfl⟩
  · rw [show (⟨φ (a + b), m _⟩ : E) = ⟨φ a, m a⟩ + ⟨φ b, m b⟩ from Subtype.ext (map_add φ a b), map_add]
    rfl
  · show (l ⟨φ (c • a), m _⟩).1 = c • (l ⟨φ a, m a⟩).1
    rw [show (⟨φ (c • a), m _⟩ : E) = algebraMap k M c • ⟨φ a, m a⟩ from Subtype.ext ((map_smul φ c a).trans (Algebra.smul_def _ _)), map_smul]
    exact (Algebra.smul_def _ _).symm
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {x : F}
  {V : Type} [AddCommGroup V] [Module (Qb p) V] [Module.Finite (Qb p) V] (H : dsC v D L x) (φ : V →ₗ[Qb p] F)
include H
theorem u1_h0 (m : ∀ u, φ u ∈ (Qb p)⟮x⟯) (u : V) : ∃ l : V →ₗ[Qb p] Qb p, v (φ u) ≤ ‖l u‖ ∧ ∀ z, ‖l z‖ ≤ v (φ z) := by
  classical
  let b := Module.finBasis (Qb p) V
  have : ∀ i, ∃ A B : (Qb p)[X], aeval x B ≠ 0 ∧ aeval x A = φ (b i) * aeval x B := fun i => by
    obtain ⟨A, B, e⟩ := (mem_adjoin_simple_iff _ _).1 (m (b i))
    by_cases o : aeval x B = 0
    · exact ⟨0, 1, by simp, by simp [e, o]⟩
    · exact ⟨A, B, o, by rw [e, div_mul_cancel₀ _ o]⟩
  choose A B B0 e using this
  obtain ⟨c, c0, q⟩ := u0_val H (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => B0 i)
  let ψ : V →ₗ[Qb p] (Qb p)[X] := b.constr (Qb p) fun i => c⁻¹ • (A i * ∏ j ∈ Finset.univ.erase i, B j)
  have k : (aeval x).toLinearMap ∘ₗ ψ = (c⁻¹ • ∏ i, aeval x (B i)) • φ := b.ext fun i => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [ψ, LinearMap.comp_apply, Module.Basis.constr_basis, AlgHom.toLinearMap_apply, map_smul, map_mul, map_prod, e, LinearMap.smul_apply, smul_eq_mul, smul_mul_assoc]
    congr 1
    ring
  have k' : ∀ z, v (aeval x (ψ z)) = v (φ z) := fun z => by
    rw [show aeval x (ψ z) = _ from LinearMap.congr_fun k z, LinearMap.smul_apply, smul_eq_mul, map_mul, H.smul, q, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 c0), one_mul]
  obtain ⟨j, o⟩ := exists_val_aeval_le_norm_coeff H.hv H.hc H.sm.1.2.1 (ψ u)
  exact ⟨lcoeff _ j ∘ₗ ψ, (k' u).ge.trans o, fun z => (norm_coeff_le_aeval H.hv H.hc H.sm.1.2.1 (u0_x H.sm.1) (ψ z) j).trans (k' z).le⟩
theorem u1_h1 (m : ∀ u, φ u ∈ L) (u : V) : ∃ l : V →ₗ[Qb p] Qb p, v (φ u) ≤ ‖l u‖ ∧ ∀ z, ‖l z‖ ≤ v (φ z) := by
  obtain ⟨n, e, e1, e2⟩ := H.exists_orthonormal_basis_extendScalars
  have := e.index_nonempty
  obtain ⟨j, -, o⟩ := H.hv.finset_image_add_of_nonempty (fun j => (e.repr ⟨φ u, m u⟩ j).1 * (e j).1) Finset.univ_nonempty
  have s := congrArg Subtype.val (e.sum_repr ⟨φ u, m u⟩)
  rw [AddSubmonoidClass.coe_finsetSum] at s
  replace o := (congrArg v s).ge.trans (o.trans_eq (congrArg v (mul_comm _ _)))
  obtain ⟨ψ, h⟩ := u1_lin (e.coord j) φ m
  obtain ⟨l, l1, l2⟩ := u1_h0 H ψ (fun u => h u ▸ Subtype.prop _) u
  exact ⟨l, o.trans (st_mul (e1 j) ((congrArg v (h u)).ge.trans l1)), fun z => (l2 z).trans ((congrArg v (h z)).le.trans (e2 _ j))⟩
omit H in
theorem u1_holds : U1 := by
  intro p hp F _ _ v D L _ hv hc g x gn ga _ gd L' g' le gn' _ h
  have H := u0_C hv hc gn gd
  have := u0_fd (fg_and_trdeg_eq_one_of_genus gn').1 le
  have : Normal L (extendScalars le) := normal_iff_forall_map_le'.2 fun σ => by
    rintro _ ⟨a, m, rfl⟩
    exact (h σ).1 a m
  have : IsGalois L (extendScalars le) := {}
  have on := AlgEquiv.restrictNormalHom_surjective (F := L) (K₁ := extendScalars le) F
  have ap := AlgEquiv.restrictNormalHom_apply (extendScalars le)
  have hI : ∀ σ : extendScalars le ≃ₐ[L] extendScalars le, (∀ a : extendScalars le, v a ≤ 1 → v (σ a - a) < 1) → σ = 1 := fun σ o => by
    obtain ⟨τ, rfl⟩ := on σ
    exact AlgEquiv.ext fun a => Subtype.ext ((ap τ a).trans ((h τ).2 (fun a m l => ap τ ⟨a, m⟩ ▸ o ⟨a, m⟩ l) a a.2))
  refine ⟨smooth_restrictScalars_of_normal_of_trivial_inertia hv (extendScalars le) hc hI gd.1, fun U hU _ => ?_⟩
  obtain ⟨-, n, b, β, -, hb, hr⟩ := exists_basis_conjugate_pow_expansion_repr_le hv _ hc hI
  have := β.index_nonempty
  let Λ : Set (U →ₗ[Qb p] Qb p) := {l | ∀ u, ∃ σ : F ≃ₐ[L] F, ‖l u‖ ≤ v (σ u)}
  have k : ∀ u : U, ∃ l ∈ Λ, ∀ σ : F ≃ₐ[L] F, v (σ u) ≤ ‖l u‖ := fun u => by
    obtain ⟨j, mx⟩ := Finite.exists_max fun j => v (β.repr ⟨u, hU u.2⟩ j)
    obtain ⟨ψ, e⟩ := u1_lin (β.coord j) U.subtype fun u => hU u.2
    obtain ⟨l, l1, l2⟩ := u1_h1 H ψ (fun u => e u ▸ Subtype.prop _) u
    refine ⟨l, fun z => ?_, fun σ => ?_⟩
    · obtain ⟨σ, o⟩ := (hr ⟨z, hU z.2⟩).2 j
      obtain ⟨τ, rfl⟩ := on σ
      rw [ap] at o
      exact ⟨τ, (l2 z).trans ((congrArg v (e z)).le.trans o)⟩
    · rw [← ap σ ⟨u, hU u.2⟩, (hr _).1]
      refine abv_sum_le_of_forall_le hv (norm_nonneg _) fun i _ => ?_
      rw [mul_comm]
      exact st_mul (st_p1 (hb _ _) p) ((mx i).trans ((congrArg v (e u)).ge.trans l1))
  have : IsUltrametricDist (Qb p) := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (PadicAlgCl.isNonarchimedean p)
  obtain ⟨a, ha⟩ := exists_orthonormal_basis_of_forms_attain_norm _ U Λ rfl fun u u0 => by
    obtain ⟨l, m, o⟩ := k u
    exact ⟨l, m, norm_pos_iff.1 ((v.pos (by simpa using u0)).trans_le (o 1)), fun l' m' => let ⟨σ, q⟩ := m' u; q.trans (o σ)⟩
  refine ⟨a, fun i => ⟨fun σ => ?_, fun c => ?_⟩⟩
  · obtain ⟨l, m, o⟩ := k (a i)
    exact (o σ).trans ((ha i).1 l m)
  · obtain ⟨l, m, o⟩ := (ha i).2 c
    obtain ⟨σ, q⟩ := m (∑ j, c j • a j)
    rw [AddSubmonoidClass.coe_finsetSum] at q
    exact ⟨σ, o.trans q⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
