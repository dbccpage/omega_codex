import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.ExtensionByZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.GroupSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.SO.P
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Module
open scoped MvPowerSeries.WithPiTopology Classical
theorem foldr_sub_eq_zero_of_unipotent {C Γ : Type} [Field C] [IsAlgClosed C] [CharZero C] [Group Γ] (l : List Γ) : ∀ (V : Type) [AddCommGroup V] [Module C V] [FiniteDimensional C V] (ρ : Γ →* End C V), (∀ k, IsNilpotent (ρ k - 1)) → finrank C V ≤ l.length →
    ∀ v, l.foldr (fun k b => ρ k b - b) v = 0 := by
  induction l with
  | nil => exact fun V _ _ _ _ _ h v => finrank_zero_iff_forall_zero.1 (Nat.le_zero.1 h) v
  | cons k l I =>
    intro V _ _ _ ρ n h v
    cases subsingleton_or_nontrivial V
    · exact Subsingleton.elim ..
    obtain ⟨x, x0, f⟩ := exists_fixed_vector_of_unipotent₂ n
    obtain ⟨τ, t⟩ := exists_monoidHom_pair_mem (ρ := ρ) (eq_zero_of_zero_pair_mem_intertwined_mkQ (C ∙ x)) fun k => exists_mem_intertwinedPairsOutOf_mkQ fun v m => by obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 m; rwa [map_smul, f]
    have := I _ τ (fun k => isNilpotent_sub_one_of_pair_mem (eq_zero_of_zero_pair_mem_intertwined_mkQ _) t (n k)) (by have := (C ∙ x).finrank_quotient_add_finrank; rw [finrank_span_singleton x0] at this; simp at h; omega) ((C ∙ x).mkQ v)
    rw [List.foldr_hom (C ∙ x).mkQ (g₁ := fun k b => ρ k b - b) fun k b => by rw [map_sub]; congr 1; first | exact t k b | exact (t k b).symm] at this
    obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 this)
    rw [List.foldr_cons, ← e, map_smul, f, sub_self]
theorem exists_or_of_or_mul {k : Type} [Field k] {h : PolynomialPowerSeries k⟦X⟧} (h0 : h ≠ 0) : ∃ c, ∀ n f, HasOrderAtLeast (n + c) (h * f) → HasOrderAtLeast n f := by
  have L (f : PolynomialPowerSeries k⟦X⟧) (o : f ≠ 0) : ∃ i m j, cf i m j f ≠ 0 ∧ ∀ a b c, cf a b c f ≠ 0 → i + j ≤ a + c ∧ (a + c = i + j → j ≤ c ∧ (c = j → m ≤ b)) := by
    obtain ⟨⟨s, j, m⟩, ⟨i, e, u⟩, w⟩ := (wellFounded_lt (α := ℕ ×ₗ ℕ ×ₗ ℕ)).has_min {x | ∃ i, i + x.2.1 = x.1 ∧ cf i x.2.2 x.2.1 f ≠ 0} (by
      by_contra q
      exact o (polynomialPowerSeries_coeff_ext fun i m j => by_contra fun z => q ⟨(i + j, j, m), i, rfl, by simpa using z⟩))
    refine ⟨i, m, j, u, fun a b c z => ?_⟩
    have : ¬ (a + c < s ∨ a + c = s ∧ (c < j ∨ c = j ∧ b < m)) := fun y => w (a + c, c, b) ⟨a, rfl, z⟩ (Prod.Lex.lt_iff.2 (y.imp_right (.imp_right Prod.Lex.lt_iff.2)))
    change i + j = s at e
    omega
  obtain ⟨i, m, j, u, w⟩ := L h h0
  refine ⟨i + j, fun n f o a b c l => by_contra fun z => ?_⟩
  obtain ⟨i', m', j', u', w'⟩ := L f (by rintro rfl; simp at z)
  have := o (i + i') (m + m') (j + j') (by have := (w' a b c z).1; omega)
  have q {x y s : ℕ × ℕ} (a : x ∈ Finset.HasAntidiagonal.antidiagonal (j + j')) (b : y ∈ Finset.HasAntidiagonal.antidiagonal (m + m')) (c : s ∈ Finset.HasAntidiagonal.antidiagonal (i + i'))
      (e : x ≠ (j, j') ∨ y ≠ (m, m') ∨ s ≠ (i, i')) : cf s.1 y.1 x.1 h * cf s.2 y.2 x.2 f = 0 := by_contra fun z => by
    have := w _ _ _ (left_ne_zero_of_mul z); have := w' _ _ _ (right_ne_zero_of_mul z)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at a b c
    simp only [Ne, Prod.ext_iff] at e; omega
  rw [polynomialPowerSeries_coeff_mul, Finset.sum_eq_single_of_mem (j, j') (by simp) fun x a e => Finset.sum_eq_zero fun y b => Finset.sum_eq_zero fun s c => q a b c (.inl e),
    Finset.sum_eq_single_of_mem (m, m') (by simp) fun y b e => Finset.sum_eq_zero fun s c => q (by simp) b c (.inr (.inl e)), Finset.sum_eq_single_of_mem (i, i') (by simp) fun s c e => q (x := (j, j')) (y := (m, m')) (by simp) (by simp) c (.inr (.inr e))] at this
  exact mul_ne_zero u u' this
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {U : Subgroup Q} {h : ℕ} {z : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h}
  (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter z χ) {G K : Subgroup (MulAut Q)}
include hQ u
theorem character_eq_of_mem_Nn {k} (m : k ∈ HomologyTrivialStabilizer p G U) {y y' : U} (e : y'.1 = k y) : χ y' = χ y := by
  refine universal_character_eq_of_padicInt_homs_eq u (fun θ d o => (exists_continuous_eval_mvPowerSeries (fun i => θ (z i) - 1) fun i => by simp [o]).imp fun v w => ⟨w.1, MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ (ub_of_uv hQ u) ((v.toMonoidHom.comp χ).eqLocus θ)
      (isClosed_eq (w.1.comp u.2.2.1) d) fun i => show v (χ _) = _ by simp [u.2.2.2, w.2])⟩) fun t d => ?_
  obtain ⟨l', h', f⟩ := exists_extension_of_additive_on_open u.1 (fun y : U => zC p (t y).toAdd) (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (continuous_toAdd.comp d)) fun _ _ => by simp
  exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (((f y').symm.trans (e ▸ congrFun ((mem_nn_iff.1 m).2.2 l' h') y)).trans (f y)))
include p2
theorem foldr_comp_sub_eq_zero_of_mem_Zc (le : K ≤ HomologyTrivialStabilizer p G U) (ct : ∀ k ∈ K, Continuous k) (un : ∀ ψ ∈ FiniteOrderCharacters₂ p U, IsUnipotentOnCocycles K ψ) (l : List Kᵐᵒᵖ) (a : l.length = 2 * h) (s) (o : s ∈ ContinuousTwistedCocycles χ) :
    l.foldr (fun k b => (b ∘ fun y : U => (⟨_, ((mem_nn_iff.1 (le k.unop.2)).2.1 y).2 y.2⟩ : U)) - b) s = 0 := by
  choose α f1 f2 using exists_foxVector p2 hQ u
  let r : Kᵐᵒᵖ → U → U := fun k y => ⟨_, ((mem_nn_iff.1 (le k.unop.2)).2.1 y).2 y.2⟩
  exact show l.foldr (fun k b => b ∘ r k - b) s = 0 from funext fun y => MvPowerSeries.ext fun i => norm_eq_zero.1 ((SenTheoryCharts.norm_zC₂ _).symm.trans (norm_eq_zero.2 (by
    refine .trans (by simp) (seriesVanishingAtTorsionPoints_holds p _ Unit (fun _ => l.foldr (fun k b => b ∘ r k - b) s y) 1 (fun e ce ⟨q, hq⟩ => ?_) i)
    let ψ := e.toMonoidHom.comp χ
    have cψ : Continuous ψ := ce.comp u.2.2.1
    have t : ∀ y, ψ y ^ p ^ q = 1 := mem_closed_subgroup_of_generators_mem₄ (ub_of_uv hQ u) ((ψ ^ p ^ q).eqLocus 1) (isClosed_eq (cψ.pow _) continuous_const) fun i => show e (χ (z i)) ^ _ = 1 by rw [u.2.2.2, map_add, map_one, hq]
    have lc : IsLocallyConstant ψ := by
      have : Finite (Set.range ψ) := ((Polynomial.nthRoots (p ^ q) (1 : ℂ_[p])).finite_toSet.subset (t := Set.range ψ) (by rintro _ ⟨y, rfl⟩; exact (Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos q)).2 (t y)) :)
      exact ((IsLocallyConstant.iff_continuous (Set.rangeFactorization ψ)).2 cψ.rangeFactorization).comp Subtype.val
    let ρ : Kᵐᵒᵖ →* End ℂ_[p] (ContinuousTwistedCocycles ψ) := ⟨⟨fun k => (LinearMap.funLeft _ _ (r k)).restrict fun c o => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 o).1.comp (((ct _ k.unop.2).comp continuous_subtype_val).subtype_mk _), fun x y => by
      change c (r k _) = c (r k x) + e (χ x) * c (r k y)
      rw [show r k (x * y) = r k x * r k y from Subtype.ext (map_mul k.unop.1 _ _), (mem_Zc_iff_continuous_cocycle.1 o).2, ← character_eq_of_mem_Nn hQ u (le k.unop.2) (y' := r k x) rfl]; rfl⟩, rfl⟩, fun _ _ => rfl⟩
    have ij : Function.Injective (LinearMap.funLeft ℂ_[p] ℂ_[p] z ∘ₗ (ContinuousTwistedCocycles ψ).subtype) := (injective_iff_map_eq_zero _).2 fun b o => Subtype.ext (funext fun y => by rw [f1 y _ _ ce b b.2]; simp [show ∀ i, b.1 (z i) = 0 from congrFun o])
    have := Module.Finite.of_injective _ ij
    have := congrFun (congrArg Subtype.val (foldr_sub_eq_zero_of_unipotent l _ ρ (fun k => (End.isNilpotent_iff_of_finite ..).2 fun b => (un ψ lc _ k.unop.2 (r k) (fun _ => rfl) _ b.2).imp fun n o => Subtype.ext (by
      rw [End.pow_apply]; exact (Function.Semiconj.iterate_right (f := Subtype.val) (fun _ => rfl) n b).trans o)) ((LinearMap.finrank_le_finrank_of_injective ij).trans (by simpa [two_mul] using a.ge))
      ⟨e ∘ s, mem_Zc_iff_continuous_cocycle.2 ⟨ce.comp (mem_Zc_iff_continuous_cocycle.1 o).1, fun s t => by simp [(mem_Zc_iff_continuous_cocycle.1 o).2, ψ]⟩⟩)) y
    rw [← List.foldr_hom Subtype.val (g₂ := fun k b => b ∘ r k - b) fun _ _ => rfl, List.foldr_hom (e ∘ ·) (g₁ := fun k b => b ∘ r k - b) fun _ _ => funext fun _ => (map_sub e ..).symm] at this
    simpa using this)))
theorem long_words_kill_cocycles (le : K ≤ HomologyTrivialStabilizer p G U) (ct : ∀ k ∈ K, Continuous k) (un : ∀ ψ ∈ FiniteOrderCharacters₂ p U, IsUnipotentOnCocycles K ψ) {ev : SurfacePowerSeriesRing p h →+* PolynomialPowerSeries ℂ_[p]⟦X⟧} (ce : Continuous ev) {i} (n : ev (.X i) ≠ 0) : PlaneCocycles (ev ∘ χ) ≤ WordKilledCocycles K (ev ∘ χ) (2 * h) := fun c m => Submodule.subset_span ⟨m, fun l a b => by
  choose α f1 f2 using exists_foxVector p2 hQ u
  let r : Kᵐᵒᵖ → U → U := fun k y => ⟨_, ((mem_nn_iff.1 (le k.unop.2)).2.1 y).2 y.2⟩
  obtain ⟨l, rfl⟩ : ∃ l' : List Kᵐᵒᵖ, l'.map r = l := (Set.range_list_map r).ge fun k' o => (b k' o).elim fun k w => ⟨.op ⟨k, w.1⟩, funext fun y => Subtype.ext (w.2 y).symm⟩
  rw [List.foldr_map]
  have A (s) (o : s ∈ ContinuousTwistedCocycles χ) : l.foldr (fun k b => b ∘ r k - b) s = 0 := foldr_comp_sub_eq_zero_of_mem_Zc p2 hQ u le ct un l (by simpa using a) s o
  let W : End (PolynomialPowerSeries ℂ_[p]⟦X⟧) (U → PolynomialPowerSeries ℂ_[p]⟦X⟧) := (l.map fun k => LinearMap.funLeft (PolynomialPowerSeries ℂ_[p]⟦X⟧) (PolynomialPowerSeries ℂ_[p]⟦X⟧) (r k) - LinearMap.id).prod
  have w (s) : l.foldr (fun k b => b ∘ r k - b) s = W s := by
    simp only [W]
    clear a b A W
    induction l with
    | nil => rfl
    | cons k l I => rw [List.foldr_cons, I]; rfl
  let δ : _ → SurfacePowerSeriesRing p h := fun j => SurfaceGroupOuterActions.mu MvPowerSeries.X (Pi.single j 1)
  have d {R : Type} [CommRing R] (e : SurfacePowerSeriesRing p h →+* R) (v) : SurfaceGroupOuterActions.mu (e.toMonoidHom.comp χ ∘ z - 1) v = ∑ j, e (δ j) * v j := by simp [SurfaceGroupOuterActions.mu, δ, u.2.2.2, Pi.single_apply, sub_eq_add_neg, Finset.sum_add_distrib, add_comm, apply_ite e]
  choose s s1 s2 using fun j => (mu_eq_zero_iff_exists_cocycle p2 hQ u (e := .id _) continuous_id (Pi.single j (δ i.swap) - Pi.single i.swap (δ j))).1 ((d _ _).trans (by simp [-Fintype.sum_sum_type, mul_sub, Pi.single_apply, mul_comm]))
  have m' : c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) := mem_Zc_iff_continuous_cocycle.2 (mem_planeCocycles_iff.1 m)
  have e : ev (δ i.swap) • c = ∑ j, c (z j) • ev ∘ s j := funext fun y => by
    have o := (mu_eq_zero_iff_exists_cocycle p2 hQ u ce _).2 ⟨c, m', rfl⟩
    rw [d] at o
    have q (j) : s j y = α y j * δ i.swap - α y i.swap * δ j := (f1 y _ (.id _) continuous_id _ (s1 j)).trans (by
      simp [-Fintype.sum_sum_type, show ∀ i, s j (z i) = _ from congrFun (s2 j), mul_sub, Pi.single_apply])
    simp only [Pi.smul_apply, Finset.sum_apply, Function.comp, smul_eq_mul, q, map_sub, map_mul] at o ⊢
    rw [f1 y _ _ ce c m', ← sub_zero (_ * _), ← mul_zero (ev (α y i.swap)), ← o, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [w, ← smul_eq_zero_iff_right (show ev (δ i.swap) ≠ 0 by cases i <;> simpa [δ, SurfaceGroupOuterActions.mu, Pi.single_apply] using n), ← map_smul, e, map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul, ← w, List.foldr_hom (ev ∘ ·) (g₁ := fun k b => b ∘ r k - b) fun _ _ => funext fun _ => (map_sub ev ..).symm, A _ (s1 j)]; ext1; simp⟩
end ProPGrothendieck.SO.P
