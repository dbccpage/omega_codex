import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsAtReading
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.ResidueDisc
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.SizeInTower
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.IteratedDerivatives
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.LevelInvertible

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
theorem finiteType_of_coordinates {R₀ S S₀ G : Type} [CommRing R₀] [CommRing S] [CommRing S₀] [IsNoetherianRing R₀] [IsDomain S] [Fintype G] (y : R₀ →+* S) (e : S₀ →+* S) (s : Finset S)
    {h : S₀} (b : G → S₀) (h0 : e h ≠ 0) (top : ∀ U : Subring S, (∀ f, e f ∈ U) → (∀ p, y p ∈ U) → ∀ x, x ∈ U)
    (co : ∀ f, ∃ q : G → S₀, h * f = ∑ a, q a * b a ∧ ∀ U : Subring S, (∀ p, y p ∈ U) → (∀ x ∈ s, x ∈ U) → ∀ a, e (q a) ∈ U) : y.FiniteType := by
  letI := y.toAlgebra
  let R := Algebra.adjoin R₀ (s : Set S)
  have fg : R.FG := ⟨_, rfl⟩
  haveI : IsNoetherianRing R := isNoetherianRing_of_fg fg
  let M := Submodule.span R (Set.range fun x => e (b x))
  haveI : Module.Finite R M := .span_of_finite _ (Set.finite_range _)
  have a : ∀ s, LinearMap.mulLeft R (e h) s ∈ M := fun s => by
    have : s ∈ Subalgebra.toSubmodule (Algebra.adjoin R (MonoidHom.mrange e : Set S)) :=
      top (Algebra.adjoin R (MonoidHom.mrange e : Set S)).toSubring (fun f => Algebra.subset_adjoin (MonoidHom.mem_mrange.2 ⟨f, rfl⟩))
        (fun p => (Algebra.adjoin R (MonoidHom.mrange e : Set S)).algebraMap_mem ⟨_, R.algebraMap_mem p⟩) s
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at this
    refine (Submodule.span_le (p := M.comap _)).2 ?_ this
    rintro _ ⟨f, rfl⟩
    obtain ⟨q, u, w⟩ := co f
    change e h * e f ∈ M
    rw [← map_mul, u, map_sum]
    exact sum_mem fun x _ => map_mul e _ _ ▸ M.smul_mem (⟨_, w R.toSubring R.algebraMap_mem (fun _ m => Algebra.subset_adjoin m) x⟩ : R) (Submodule.subset_span ⟨x, rfl⟩)
  haveI : Module.Finite R S := .of_injective (LinearMap.codRestrict M _ a) fun s s' e => mul_left_cancel₀ h0 (congrArg Subtype.val e)
  exact Algebra.FiniteType.trans (S := R) ((Subalgebra.fg_iff_finiteType R).1 fg) inferInstance
def renameInlRingHom (R V W : Type) [CommRing R] : MvPolynomial V R →+* MvPolynomial (V ⊕ W) R := (rename Sum.inl).toRingHom
theorem renameInlRingHom_degree_coeff {R V W : Type} [CommRing R] (p : MvPolynomial V R) : (∀ i, (renameInlRingHom R V W p).degreeOf i ≤ p.totalDegree) ∧ (∀ i, (renameInlRingHom R V W p).degreeOf (.inr i) ≤ 0) ∧
    ∀ μ, (renameInlRingHom R V W p).coeff μ = 0 ∨ ∃ x, (renameInlRingHom R V W p).coeff μ = p.coeff x := by
  refine ⟨fun i => (degreeOf_le_totalDegree _ _).trans (totalDegree_rename_le _ _), fun i => degreeOf_le_iff.2 fun μ w => ?_, fun μ => or_iff_not_imp_left.2 fun w => ?_⟩
  · obtain ⟨x, rfl, -⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 w)
    exact (Finsupp.mapDomain_notin_range _ _ fun ⟨_, q⟩ => Sum.inl_ne_inr q).le
  · obtain ⟨x, rfl, -⟩ := coeff_rename_ne_zero _ _ _ w
    exact ⟨x, coeff_rename_mapDomain _ Sum.inl_injective _ _⟩
theorem exists_lift_renameInlRingHom {O k V W S S' T : Type} [CommRing O] [CommRing k] [CommRing S'] [CommRing T] [Algebra k T] {B : Subring (S → T)} (f : O →+* k) (y : S → V → T) (Λ : B →+* S')
    (Y : MvPolynomial (V ⊕ W) k →+* S') (a : ∀ r, ∃ q : B, q.1 = (fun _ => algebraMap k T r) ∧ Λ q = Y (C r)) (b : ∀ i, ∃ q : B, q.1 = (y · i) ∧ Λ q = Y (X (.inl i)))
    (p : MvPolynomial V O) : ∃ q : B, (∀ τ, q.1 τ = aeval (y τ) (p.map f)) ∧ Λ q = Y ((renameInlRingHom O V W p).map f) := by
  induction p using MvPolynomial.induction_on with
  | C r => exact (a (f r)).imp fun q h => ⟨by simp [h.1], by simp [h.2, renameInlRingHom]⟩
  | add _ _ u w => exact let ⟨q, u⟩ := u; let ⟨q', w⟩ := w; ⟨q + q', by simp [u.1, w.1], by simp [u.2, w.2]⟩
  | mul_X _ i u => exact let ⟨q, u⟩ := u; let ⟨q', w⟩ := b i; ⟨q * q', by simp [u.1, w.1], by simp [u.2, w.2, renameInlRingHom]⟩
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
namespace Cx
variable (c : Cx A Φ K l k δ Ax) (j : ℕ)
theorem stM (c : Cx A Φ K l k δ Ax) : Std Φ K l := ⟨c.std.2.1, c.std.2.2.1, inferInstance⟩
theorem exists_side_of_le_pow (V : Type) [Fintype V] [DecidableEq V] {m : ℕ → ℕ} {i : ℕ} (h : ∀ᶠ j in c.UU, 1 ≤ m j ∧ m j ≤ c.Q j ^ i) : ∃ e : BoxSides c.b V, Side e fun _ => m :=
  ⟨⟨fun j _ => max 1 (m j), fun _ _ => lt_max_of_lt_left one_pos, card V * (i * 2), by
    filter_upwards [h, c.eventually_logScale_le₂, c.H₀_ge, c.τ_pos] with j a p q r
    have e : Real.log (m j) ≤ i * c.lg j := (Real.log_le_log (Nat.cast_pos.2 a.1) (Nat.cast_le.2 a.2)).trans_eq (by rw [Nat.cast_pow, Real.log_pow]; rfl)
    have r : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 r
    simp only [max_eq_right a.1, card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_pow, Real.log_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left (by nlinarith) i.cast_nonneg)) (Nat.cast_nonneg _)⟩, h.mono fun _ a _ => max_eq_right a.1⟩
theorem exists_cover_good : ∃ e, c.cov.Good e := let ⟨e, h⟩ := c.exists_side_of_le_pow c.V (m := (c.τ · ^ 3)) (i := 1) ((c.τ_pos.and (c.τ_Q 3 1)).mono fun _ a => ⟨pow_pos a.1 _, by have := a.2; simp only [pow_one] at this ⊢; omega⟩)
  ⟨e, c.good e (h.mono fun _ a _ => (a _).ge)⟩
def inM : (c.X j).S →+* TowerFunctionSubring (c.X j) := Subring.inclusion fun _ h => Subring.subset_closure (.inl h)
def isC : TowerFunctionSubring (c.X j) →+* c.cov.S j := (c.iso j).toRingHom.comp C
def emM : (c.X j).S →+* c.cov.S j := (c.isC j).comp (c.inM j)
theorem embed_eq_embedHom (f : (c.X j).S) : c.em j f = c.emM j f := dif_pos (c.inM j f).2
def cM : K →+* TowerFunctionSubring (c.X j) := ((cst Φ).comp (algebraMap K ℂ)).codRestrict _ fun r => Subring.subset_closure (.inr ⟨r, rfl⟩)
theorem isC_C (r) : c.isC j (c.cM j r) = c.cov.y j (C r) := ((c.iso_eq j).2 _).2.1 r rfl
theorem embedHom_coord_eq_X (i) : c.emM j ((c.X j).y i) = c.cov.y j (.X (.inl i)) := ((c.iso_eq j).2 _).1 i rfl
def aS : (c.X j).S := ⟨fun τ => Φ.a τ, (c.X j).le (Subring.subset_closure (.inr (.inl rfl)))⟩
theorem dom : IsDomain (c.cov.S j) := let ⟨_, G⟩ := c.exists_cover_good; (G.2 j).1
def bS : (c.X j).S := ⟨bd Φ, (c.X j).le (Subring.subset_closure (.inl (bd_mem c.stM)))⟩
theorem embedHom_injective : Function.Injective (c.emM j) := (c.iso j).injective.comp ((C_injective _ _).comp (Subring.inclusion_injective _))
theorem h_ne : c.emM j (c.fr j).h ≠ 0 := fun z => by
  obtain ⟨_, G⟩ := c.exists_cover_good
  obtain ⟨s, -, e⟩ := c.h_eq j
  refine (G.2 j).2.1 ((e (c.inM j (c.bS j ^ s * (c.fr j).h)) rfl).symm.trans ?_)
  change c.emM j _ = 0
  rw [map_mul, z, mul_zero]
theorem b_ne : c.emM j (c.bS j) ≠ 0 := fun z => let ⟨τ, _⟩ := c.Z_finite_nonempty_le.2.1
  bd_ne c.std.2.1 τ (congrFun (congrArg Subtype.val (c.embedHom_injective j (z.trans (map_zero _).symm))) τ)
theorem embedHom_const_eq_C {f : (c.X j).S} {r : K} (e : f.1 = fun _ => (r : ℂ)) : c.emM j f = c.cov.y j (C r) := ((c.iso_eq j).2 (c.inM j f)).2.1 r e
theorem top_of (U : Subring (c.cov.S j)) (a : ∀ f, c.emM j f ∈ U) (b : ∀ p, c.cov.y j p ∈ U) (s) : s ∈ U := by
  obtain ⟨p, rfl⟩ := (c.iso j).surjective s
  induction p using MvPolynomial.induction_on with
  | C f =>
    have : TowerFunctionSubring (c.X j) ≤ (U.comap (c.isC j)).map (TowerFunctionSubring (c.X j)).subtype := Subring.closure_le.2 fun f m => m.elim
      (fun m => ⟨c.inM j ⟨f, m⟩, a ⟨f, m⟩, rfl⟩) fun ⟨r, e⟩ => ⟨c.cM j r, (congrArg (· ∈ U) (c.isC_C j r)).mpr (b _), e⟩
    obtain ⟨f', m, e⟩ := this f.2
    exact (Subtype.ext e : f' = f) ▸ m
  | add p q u w => exact map_add (c.iso j) p q ▸ add_mem u w
  | mul_X p i u => rw [map_mul, (c.iso_eq j).1]; exact mul_mem u (b _)
theorem eventually_scale_pow_le_two_pow (i : ℕ) : ∀ᶠ j in c.UU, c.Q j ^ i ≤ 2 ^ (4 * i * c.τ j) := (c.two_pow.and c.τ_pos).mono fun j a => by
  rw [mul_right_comm, pow_mul]
  exact Nat.pow_le_pow_left (a.1.2.trans ((Nat.pow_le_pow_left (by norm_num : 3 ≤ 2 ^ 2) _).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)))) _
theorem eventually_level_le_two_pow : ∀ᶠ j in c.UU, l ^ c.ν j ≤ 2 ^ (4 * (3 * c.lam) * c.τ j) ∧ c.ν j ≤ 4 * (3 * c.lam) * c.τ j := (c.ν_eq.and (c.eventually_scale_pow_le_two_pow _)).mono fun _ a =>
  ⟨a.1.2.1.trans a.2, (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left c.std.1.two_le _).trans (a.1.2.1.trans a.2))⟩
theorem cover_coordinateHom_finiteType : (c.cov.y j).FiniteType := by
  haveI := c.dom j
  have i : (bd Φ)⁻¹ ∈ RegK Φ K := Subring.subset_closure (.inr (.inr (.inl rfl)))
  refine finiteType_of_coordinates _ (c.emM j) {c.emM j (c.aS j), c.emM j ⟨_, (c.X j).le i⟩} (c.fr j).b (c.h_ne j) (c.top_of j) fun f => ⟨_, (c.fr j).sum f, fun U p s x => ?_⟩
  have q : ∀ f ∈ RegK Φ K, ∀ r : K, f = (fun _ => (r : ℂ)) → f ∈ (U.comap (c.emM j)).map (c.X j).S.subtype := fun f m r e =>
    ⟨⟨f, (c.X j).le m⟩, (congrArg (· ∈ U) (c.embedHom_const_eq_C j (f := ⟨f, _⟩) e)).mpr (p _), rfl⟩
  have o : IntegersAwayFrom₂ K 1 ≤ K.toSubring := Subring.closure_le.2 (Set.insert_subset (K.inv_mem (natCast_mem K 1)) fun _ h => h.1)
  have a : RegK Φ K ≤ (U.comap (c.emM j)).map (c.X j).S.subtype := Subring.closure_le.2 (Set.union_subset (Subring.closure_le.2 (by
    rintro f (⟨r, m, e⟩ | ⟨u, rfl⟩)
    · exact q f (Subring.subset_closure (.inl (Subring.subset_closure (.inl ⟨r, m, e⟩)))) ⟨r, o m⟩ e
    · exact ⟨(c.X j).y u, (congrArg (· ∈ U) (c.embedHom_coord_eq_X j u)).mpr (p _), rfl⟩)) (by
    rintro f (rfl | rfl | rfl)
    · exact ⟨c.aS j, s _ (Finset.mem_insert_self _ _), rfl⟩
    · exact ⟨⟨_, (c.X j).le i⟩, s _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), rfl⟩
    · exact q _ (Subring.subset_closure (.inr (.inr (.inr rfl)))) ⟨_, inv_mem (natCast_mem K Φ.b)⟩ rfl))
  obtain ⟨f', m, e⟩ := a ((c.fr j).mem f x)
  exact (Subtype.ext e : f' = _) ▸ m
end Cx

end TranscendenceDegreeOne.E
