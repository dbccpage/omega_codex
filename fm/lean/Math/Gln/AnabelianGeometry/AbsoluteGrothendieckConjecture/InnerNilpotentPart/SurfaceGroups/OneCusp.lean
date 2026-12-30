import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.CuspQuadraticFunctions

namespace AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Module
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : Base p} {c : Cap p B}

theorem two_mul_finrank_isotropic_le₂ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (b : V →ₗ[K] V →ₗ[K] K) (hb : Function.Injective b) (W : Submodule K V) (h : ∀ x ∈ W, ∀ y ∈ W, b x y = 0) :
    2 * finrank K W ≤ finrank K V := by
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have h2 : W.map b ≤ W.dualAnnihilator := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).2 (h x hx)
  have h3 := Submodule.finrank_mono h2
  rw [← (Submodule.equivMapOfInjective b hb W).finrank_eq] at h3
  rw [two_mul, ← h1]
  exact Nat.add_le_add_left h3 _

theorem finrank_map_eq_of_injective_on {K V Y : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    (L : V →ₗ[K] Y) (W : Submodule K V) (h : ∀ x ∈ W, L x = 0 → x = 0) : finrank K (W.map L) = finrank K W := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (h x x.2 hx))

theorem finrank_eq_genus_of_isotropic {X K : Type} [Field K] {g : ℕ} (α β : Fin g → X) (U W : Submodule K (X → K))
    (hi : ∀ φ : X → K, φ ∈ U ∨ φ ∈ W → (∀ i, φ (α i) = 0 ∧ φ (β i) = 0) → φ = 0)
    (hs : ∀ a b : Fin g → K, ∃ φ ∈ U, ∃ ψ ∈ W, ∀ i, (φ + ψ) (α i) = a i ∧ (φ + ψ) (β i) = b i)
    (hU : ∀ φ ∈ U, ∀ ψ ∈ U, ∑ i, (φ (α i) * ψ (β i) - φ (β i) * ψ (α i)) = 0)
    (hW : ∀ φ ∈ W, ∀ ψ ∈ W, ∑ i, (φ (α i) * ψ (β i) - φ (β i) * ψ (α i)) = 0) :
    finrank K U = g ∧ finrank K W = g := by
  classical
  let L : (X → K) →ₗ[K] (Fin g → K) × (Fin g → K) := (LinearMap.funLeft K K α).prod (LinearMap.funLeft K K β)
  let b : (Fin g → K) × (Fin g → K) →ₗ[K] (Fin g → K) × (Fin g → K) →ₗ[K] K :=
    LinearMap.mk₂ K (fun x y => ∑ i, (x.1 i * y.2 i - x.2 i * y.1 i))
      (fun x x' y => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp; ring)
      (fun a x y => by rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring)
      (fun x y y' => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp; ring)
      (fun a x y => by rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring)
  have hb : Function.Injective b := (injective_iff_map_eq_zero _).2 fun x hx => by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simpa [b, Pi.single_apply] using LinearMap.congr_fun hx (0, Pi.single i 1)
    · simpa [b, Pi.single_apply] using LinearMap.congr_fun hx (Pi.single i 1, 0)
  have hz : ∀ φ : X → K, L φ = 0 → ∀ i, φ (α i) = 0 ∧ φ (β i) = 0 := fun φ h i =>
    ⟨congrFun (congrArg Prod.fst h) i, congrFun (congrArg Prod.snd h) i⟩
  have h1 := two_mul_finrank_isotropic_le₂ b hb (U.map L) (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact hU x hx y hy)
  have h2 := two_mul_finrank_isotropic_le₂ b hb (W.map L) (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact hW x hx y hy)
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (U.map L) (W.map L)
  have h4 : U.map L ⊔ W.map L = ⊤ := eq_top_iff.2 fun z _ => by
    obtain ⟨φ, hφ, ψ, hψ, e⟩ := hs z.1 z.2
    rw [show z = L φ + L ψ from Prod.ext (funext fun i => (e i).1.symm) (funext fun i => (e i).2.symm)]
    exact Submodule.add_mem_sup ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
  rw [h4, finrank_top] at h3
  rw [finrank_map_eq_of_injective_on L U fun x hx h => hi x (Or.inl hx) (hz x h)] at h1 h3
  rw [finrank_map_eq_of_injective_on L W fun x hx h => hi x (Or.inr hx) (hz x h)] at h2 h3
  simp only [finrank_prod, finrank_fin_fun] at h1 h2 h3
  omega

theorem exists_homsKillingCusps_generators_eq (hc : c.n = 1) (a b : Fin c.g → ℂ_[p]) :
    ∃ φ ∈ HomsKillingCusps p (⊤ : Subgroup c.F), ∀ i, φ (ta c i) = a i ∧ φ (tb c i) = b i := by
  obtain ⟨f, hf, h⟩ := exists_bl_with_values_on_generators hc (n := 0) Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) a b
  have ha : ∀ u v : c.F, f (u * v) = f u + f v := fun u v => by simpa using map_mul_of_hasBilinearPart_top hf u v
  exact ⟨fun v => f v, ⟨⟨hf.1.1.comp continuous_subtype_val, fun u v => ha u v⟩,
    fun r hr => additive_eq_zero_of_pr_eq_one c hc f hf.1.1 ha r ((c.pr_ker r).2 hr)⟩, h⟩

theorem norm_homsKillingCusps_le_of_generators (hc : c.n = 1) : ∀ φ ∈ HomsKillingCusps p (⊤ : Subgroup c.F), ∀ C : ℝ, 0 ≤ C →
    (∀ i, ‖φ (ta c i)‖ ≤ C ∧ ‖φ (tb c i)‖ ≤ C) → ∀ v, ‖φ v‖ ≤ C := by
  intro φ hφ C hC h v
  have hm : ∀ u w : c.F, φ ⟨u * w, trivial⟩ - φ ⟨u, trivial⟩ = φ ⟨w, trivial⟩ := fun u w => by
    rw [show φ ⟨u * w, trivial⟩ = _ from hφ.1.2 ⟨u, trivial⟩ ⟨w, trivial⟩]; ring
  exact norm_le_of_generator_differences_le hc (fun w => φ ⟨w, trivial⟩) (hφ.1.1.comp (continuous_id.subtype_mk _)) (WeightFrameBasis.frame_hom_one p hφ.1) C hC
    (fun i w => by rw [hm, hm]; exact h i) v

theorem isSurfaceGroupQuotient_of_one_cusp (hB : BasicProperties₂ p) (hc : One c) : IsSurfaceGroupQuotient p c.ρ ⊤ c.g (ta c) (tb c) := by
  obtain ⟨T, hT⟩ := SenOperatorExistence.ext_main p c.hyp.1.1 c.F (ac p c.ρ)
  have b := hB B c T hT ⊤ ⟨inferInstance, by simp, le_top⟩
  let i0 : Fin c.n := ⟨0, by rw [hc.1]; exact Nat.one_pos⟩
  have iso : ∀ k : ℤ, ∀ φ ∈ WeightHomSpan p c.ρ ⊤ k, ∀ ψ ∈ WeightHomSpan p c.ρ ⊤ k, om p (ta c) (tb c) φ ψ = 0 := by
    intro k φ hφ ψ hψ
    have h1 : ∀ i : Fin 1, ![φ] i ∈ HomsKillingCusps p ⊤ := by simpa using (b.sub k).2 φ hφ
    have h2 : ∀ i : Fin 1, ![ψ] i ∈ HomsKillingCusps p ⊤ := by simpa using (b.sub k).2 ψ hψ
    obtain ⟨f, hf, -⟩ := exists_bl_with_values_on_generators hc.1 ![φ] ![ψ] (fun i => (h1 i).1) (fun i => (h2 i).1) 0 0
    have h3 := b.hom k k 1 _ _ f (by simpa using hφ) (by simpa using hψ) hf
    have h4 := additive_eq_zero_of_pr_eq_one c hc.1 (fun y => T f y - (k + k) * f y) (h3.1.comp (f := fun y : c.F => (⟨y, trivial⟩ : (⊤ : Subgroup c.F)))
      (continuous_id.subtype_mk _)) (fun u v => h3.2 ⟨u, trivial⟩ ⟨v, trivial⟩) (c.x i0) ((c.pr_ker _).2 (cusp_mem_cuspNormalSubgroup i0))
    rw [senOperator_apply_cusp_eq_self hc hT h2 hf, apply_cusp_eq_neg_sum_om hc.1 h1 h2 hf] at h4
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_fin_one] at h4
    have h5 : ((2 * k - 1 : ℤ) : ℂ_[p]) ≠ 0 := Int.cast_ne_zero.2 (by omega)
    refine (mul_eq_zero.1 (?_ : ((2 * k - 1 : ℤ) : ℂ_[p]) * _ = 0)).resolve_left h5
    push_cast
    linear_combination h4
  have dim := finrank_eq_genus_of_isotropic (ta c) (tb c) (WeightHomSpan p c.ρ ⊤ 0) (WeightHomSpan p c.ρ ⊤ 1)
    (fun φ hφ h => funext fun v => norm_le_zero_iff.1 (norm_homsKillingCusps_le_of_generators hc.1 φ (hφ.elim ((b.sub 0).2 φ) ((b.sub 1).2 φ)) 0 le_rfl
      (fun i => by simp [h i]) v))
    (fun a a' => by
      obtain ⟨φ, hφ, h⟩ := exists_homsKillingCusps_generators_eq hc.1 a a'
      obtain ⟨φ0, h0, φ1, h1, e⟩ := b.dec φ hφ
      exact ⟨φ0, h0, φ1, h1, e ▸ h⟩) (iso 0) (iso 1)
  refine ⟨fun a a' => ?_, fun W hW _ h v _ => ?_, exists_homsKillingCusps_generators_eq hc.1, norm_homsKillingCusps_le_of_generators hc.1, fun n φ ψ h h0 => ?_,
    fun n φ ψ f h hf hk => ?_, fun k hk => ⟨iso k, by rcases hk with rfl | rfl; exacts [dim.1, dim.2]⟩⟩
  · obtain ⟨l, h1, h2, h3⟩ := exists_padicInt_hom_generators_eq hc.1 a a'
    exact ⟨l, ⟨h1.continuousOn, fun x _ y _ => h2 x y⟩, fun r hr => additive_eq_zero_of_pr_eq_one c hc.1 l h1 h2 r ((c.pr_ker r).2 hr), h3⟩
  · exact mem_of_isClosed_of_mul_generators hc.1 W hW W.one_mem (fun u hu i => ⟨W.mul_mem hu (h i).1, W.mul_mem hu (h i).2⟩) v
  · obtain ⟨f, hf, h1⟩ := exists_bl_with_values_on_generators hc.1 φ ψ (fun i => (h i).1.1) (fun i => (h i).2.1) 0 0
    refine ⟨f, hf, kil_of_bl_of_apply_cusp_eq_zero (fun i => (h i).1) (fun i => (h i).2) hf fun i => by
      rw [apply_cusp_eq_neg_sum_om hc.1 (fun i => (h i).1) (fun i => (h i).2) hf, h0, neg_zero], fun C hC hb => ?_⟩
    refine norm_le_of_generator_differences_le hc.1 f hf.1.1 hf.2.1 C hC fun i w => ?_
    simp only [map_mul_of_hasBilinearPart_top hf w, h1 i, Pi.zero_apply, add_zero, add_sub_cancel_left]
    exact ⟨IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun k _ => hb k _ _,
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun k _ => hb k _ _⟩
  · have h1 := hk 1 _ (cusp_mem_cuspNormalSubgroup i0)
    rw [one_mul, hf.2.1, apply_cusp_eq_neg_sum_om hc.1 (fun i => (h i).1) (fun i => (h i).2) hf] at h1
    exact neg_eq_zero.1 h1
end
end AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
