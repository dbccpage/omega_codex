import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.LargestUnramifiedQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.LevelCompletedGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.CurveSurfaceGroup
variable {p : ℕ} [Fact p.Prime]
def reductionModPrimePow₄ (i : ℕ) : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ i)) := (PadicInt.toZModPow i).toAddMonoidHom.toMultiplicative
theorem isLocallyConstant_reduction_comp {E : Type} [Group E] [TopologicalSpace E] {m : E →* Multiplicative ℤ_[p]} (h : Continuous m) (i : ℕ) :
    IsLocallyConstant ((reductionModPrimePow₄ i).comp m) := ((isLocallyConstant_toZModPow₄ p i).comp_continuous (continuous_toAdd.comp h)).comp Multiplicative.ofAdd
theorem padicInt_ext_of_reduction_eq {x y : Multiplicative ℤ_[p]} (h : ∀ i, reductionModPrimePow₄ i x = reductionModPrimePow₄ i y) : x = y :=
  (PadicInt.ext_of_toZModPow.1 h : x.toAdd = y.toAdd)
theorem exists_basis_padic_characters {E : Type} [Group E] [TopologicalSpace E] {n : ℕ} {α β : Fin n → E} {x : Fin 0 → E} (h : Pre p α β x) :
    ∃ e : Fin (2 * n) → E, ∀ v, ∃! m : E →* Multiplicative ℤ_[p], Continuous m ∧ m ∘ e = v := by
  have k : ∀ (i : ℕ) (w : Fin n ⊕ Fin n → Multiplicative (ZMod (p ^ i))), ∃! t : E →* Multiplicative (ZMod (p ^ i)),
      IsLocallyConstant t ∧ ∀ j, t (Sum.elim α β j) = w j := fun i w => by
    obtain ⟨t, ⟨a, b, c, -⟩, u⟩ := h.2 _ (isPGroup_multiplicative_zmod_pow₃ p i) (w ∘ .inl) (w ∘ .inr) Fin.elim0 (by rw [ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators]; simp)
    exact ⟨t, ⟨a, fun j => j.casesOn b c⟩, fun s o => u s ⟨o.1, fun j => o.2 (.inl j), fun j => o.2 (.inr j), fun j => j.elim0⟩⟩
  let σ : Fin (2 * n) ≃ Fin n ⊕ Fin n := (finCongr (two_mul n)).trans finSumFinEquiv.symm
  refine ⟨Sum.elim α β ∘ σ, fun v => existsUnique_of_exists_of_unique ?_ fun m m' a b => ?_⟩
  · obtain ⟨l, ⟨a, b⟩, c⟩ := exists_isHom_of_isAbelianPPowerBasis p (V := ⊤) (e := fun j => ⟨Sum.elim α β j, trivial⟩) (fun i w => by
      obtain ⟨t, ⟨a, b⟩, u⟩ := k i fun j => .ofAdd (w j)
      refine ⟨t.comp (⊤ : Subgroup E).subtype, ⟨a.comp_continuous continuous_subtype_val, b⟩, fun s o => ?_⟩
      rw [← u (s.comp ((MonoidHom.id E).codRestrict ⊤ fun _ => trivial)) ⟨o.1.comp_continuous (continuous_id.subtype_mk _), o.2⟩]
      rfl) fun j => (v (σ.symm j)).toAdd
    refine ⟨.mk' (fun y => .ofAdd (l y)) fun y z => b y trivial z trivial, continuous_ofAdd.comp (continuousOn_univ.1 a), funext fun j => ?_⟩
    exact (c (σ j)).trans (by rw [σ.symm_apply_apply]; rfl)
  · refine MonoidHom.ext fun y => padicInt_ext_of_reduction_eq fun i => DFunLike.congr_fun ((k i _).unique ⟨isLocallyConstant_reduction_comp a.1 i, fun _ => rfl⟩ ⟨isLocallyConstant_reduction_comp b.1 i, fun j => ?_⟩) y
    obtain ⟨j, rfl⟩ := σ.surjective j
    exact congrArg (reductionModPrimePow₄ i) (congrFun (b.2.trans a.2.symm) j)
variable {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω]
theorem existsUnique_continuous_padicInt_character [IsAlgClosure M Ω] (hι : Nonempty (k →+* PadicAlgCl p)) {n : ℕ} (hn : IsFunctionFieldOfGenus k M n) {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    (ρ : (Ω ≃ₐ[M] Ω) →* G) (c : Continuous ρ) (s : Function.Surjective ρ) (a : ∀ γ, ρ γ = 1 → FixesMaxProPUnramifiedExtension p (∅ : Finset (Place k M)) γ)
    (b : ∀ (V : Place k M) O δ, Ine V O δ → ∃ N ≠ 0, ρ δ ^ N = 1) :
    ∃ e : Fin (2 * n) → G, ∀ v, ∃! m : G →* Multiplicative ℤ_[p], Continuous m ∧ m ∘ e = v := by
  obtain ⟨_, _, _, rfl⟩ := hn
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsGalois M Ω := {}
  obtain ⟨-, ⟨E, _, _, _, _, _, _, π, hπ⟩, -⟩ := curveGroupExists_holds p k M Ω ∅
  obtain ⟨α, β, x, h⟩ := pk p k M Ω E π ∅ hι hπ
  obtain ⟨e, he⟩ := exists_basis_padic_characters (x := x) h
  obtain ⟨q, q1, q2⟩ := as_lift ρ π c s hπ.1 fun γ o => (hπ.2.2 γ).2 (a γ o)
  choose y hy using fun j => hπ.2.1 (e j)
  refine ⟨ρ ∘ y, fun v => ?_⟩
  obtain ⟨m, ⟨m1, m2⟩, u⟩ := he v
  refine ⟨m.comp q, ⟨m1.comp q1, m2 ▸ funext fun j => congrArg m ((q2 _).trans (hy j))⟩, fun l ⟨l1, l2⟩ => ?_⟩
  obtain ⟨r, r1, r2⟩ := as_lift π (l.comp ρ) hπ.1 hπ.2.1 (l1.comp c) fun γ o => padicInt_ext_of_reduction_eq fun i =>
    (eq_one_of_kills_inertia_of_mem_unramifiedKernel (isPGroup_multiplicative_zmod_pow₃ p i) _ (isLocallyConstant_reduction_comp (m := l.comp ρ) (l1.comp c) i) (fun V O δ _ w => by
      obtain ⟨N, z, o⟩ := b V O δ w
      have : l (ρ δ) = 1 := (pow_eq_one_iff_left z).1 (by rw [← map_pow, o, map_one])
      exact (congrArg (reductionModPrimePow₄ i) this).trans (map_one _)) ((hπ.2.2 γ).1 o)).trans (map_one _).symm
  rw [← u r ⟨r1, l2 ▸ funext fun j => (congrArg r (hy j).symm).trans (r2 _)⟩]
  ext g
  obtain ⟨γ, rfl⟩ := s g
  rw [MonoidHom.comp_apply, q2, r2]; rfl
omit [CharZero k] [IsAlgClosed k] in
theorem unramified_proP_kernel_restrict_subfield {M' : Type} [Field M'] [Algebra k M'] [Algebra M' Ω] [Algebra k Ω] [IsScalarTower k M Ω] [IsScalarTower k M' Ω] [IsGalois M Ω] [IsGalois M' Ω]
    (r : (Ω ≃ₐ[M'] Ω) →* (Ω ≃ₐ[M] Ω)) (h : ∀ γ x, r γ x = γ x) {γ} (o : FixesMaxProPUnramifiedExtension p (∅ : Finset (Place k M')) γ) : FixesMaxProPUnramifiedExtension p (∅ : Finset (Place k M)) (r γ) := by
  rintro N _ a ⟨e, b⟩ c
  refine o (N.comap r) inferInstance (a.preimage (continuous_galois_monoidHom_of_apply_eq r h)) ?_ fun V O δ _ w => ?_
  · obtain ⟨i, -, u⟩ := (Nat.dvd_prime_pow Fact.out).1 (b ▸ Subgroup.relIndex_dvd_index_of_normal N r.range)
    exact ⟨i, by rw [Subgroup.index_comap, u]⟩
  · obtain ⟨O', u⟩ := (exists_ine_iff_exists_stable_place δ).1 ⟨V, O, w⟩
    obtain ⟨V', O'', u'⟩ := (exists_ine_iff_exists_stable_place (k := k) (r δ)).2 ⟨O', fun z => by rw [h]; exact u z⟩
    exact c V' O'' _ (Finset.notMem_empty _) u'
end ProPGrothendieck.TowerLevels₃
