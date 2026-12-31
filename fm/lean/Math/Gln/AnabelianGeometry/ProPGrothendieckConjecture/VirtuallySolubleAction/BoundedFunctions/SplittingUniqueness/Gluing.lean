import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.CharacterPreservingGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.PointData
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {N : Set (V → V)} {ψ χ : Pt p V} {A C D Y : Submodule ℂ_[p] (V → ℂ_[p])}
theorem sum_smul_comp_mem_of_st (s : IsStableCocycleSubmodule N ψ C) {b : (V → V) →₀ ℂ_[p]} (m : ↑b.support ⊆ N) {c} (n : c ∈ C) : (b.sum fun k a => a • c ∘ k) ∈ C := sum_mem fun _ o => smul_mem _ _ (s.2.2 _ (m o) _ n)
omit [Group V] [TopologicalSpace V] in
theorem map_sum_smul_comp_sub_mem {T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p]} {c} (e : ∀ k ∈ N, T (c ∘ k) - T c ∘ k ∈ D) {b : (V → V) →₀ ℂ_[p]} (m : ↑b.support ⊆ N) : T (b.sum fun k a => a • c ∘ k) - (b.sum fun k a => a • T c ∘ k) ∈ D := by
  rw [Finsupp.sum, Finsupp.sum, map_sum, ← Finset.sum_sub_distrib]
  exact sum_mem fun k o => by rw [map_smul, ← smul_sub]; exact smul_mem _ _ (e k (m o))
theorem le_comap_of_equivariant_mod [FiniteDimensional ℂ_[p] C] (sC : IsStableCocycleSubmodule N ψ C) (sD : IsStableCocycleSubmodule N χ D) (y : yk N ψ C = C) (j : OnlyTrivialCommonConstituent N ψ χ) (T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p]) (z : ∀ c ∈ C, T c ∈ ContinuousTwistedCocycles χ) (b : ∀ c ∈ TwistedCoboundaries ψ, T c ∈ D)
    (e : ∀ c ∈ C, ∀ k ∈ N, T (c ∘ k) - T c ∘ k ∈ D) : C ≤ D.comap T := by
  have s1 : ∀ W, IsStableCocycleSubmodule N χ W → D ≤ W → IsStableCocycleSubmodule N ψ (C ⊓ W.comap T) := fun W w l => ⟨le_inf sC.1 fun c m => l (b c m), inf_le_left.trans sC.2.1, fun k m c n =>
    ⟨sC.2.2 k m c n.1, by simpa using add_mem (l (e c n.1 k m)) (w.2.2 k m _ n.2)⟩⟩
  have s2 : ∀ S, IsStableCocycleSubmodule N ψ S → S ≤ C → IsStableCocycleSubmodule N χ (D ⊔ S.map T) := fun S s l => ⟨sD.1.trans le_sup_left, sup_le sD.2.1 (map_le_iff_le_comap.2 fun c m => z c (l m)), fun k m c n => by
    obtain ⟨d, d1, _, ⟨w, w1, rfl⟩, rfl⟩ := mem_sup.1 n
    exact mem_sup.2 ⟨_, sub_mem (sD.2.2 k m d d1) (e w (l w1) k m), _, ⟨_, s.2.2 k m w w1, rfl⟩, by rw [Pi.add_comp]; abel⟩⟩
  by_contra n
  obtain ⟨S, l, q⟩ := exists_cn_ge_of_lt (s1 D sD le_rfl) sC (inf_lt_left.2 n)
  have le := q.2.2.1.le
  have k : ∀ c ∈ C, T c ∈ D ⊔ S.map T → c ∈ S := fun c m o => by
    obtain ⟨d, d1, _, ⟨w, w1, rfl⟩, u⟩ := mem_sup.1 o
    simpa using add_mem (l (show c - w ∈ _ from ⟨sub_mem m (le w1), show T _ ∈ D by rwa [map_sub, ← u, add_sub_cancel_right]⟩)) w1
  refine q.2.2.1.not_ge (y.ge.trans (j S C _ _ q ⟨s2 S q.1 le, s2 C sC le_rfl, (sup_le_sup_left (map_mono le) D).lt_of_ne fun o => q.2.2.1.not_ge fun c m => k c m (o.ge (mem_sup_right ⟨c, m, rfl⟩)), fun W w a a' => ?_⟩
    (Set.ext fun β => and_congr_right fun m => ⟨fun h c o => ?_, fun h c o => k _ (sum_smul_comp_mem_of_st sC m o) (by simpa using add_mem (mem_sup_left (map_sum_smul_comp_sub_mem (e c o) m)) (h _ (mem_sup_right ⟨c, o, rfl⟩)))⟩)))
  · have d := le_sup_left.trans a.le
    refine a'.antisymm (sup_le d (map_le_iff_le_comap.2 (inf_eq_left.1 (q.2.2.2 _ (s1 W w d) ((le_inf le (map_le_iff_le_comap.1 (le_sup_right.trans a.le))).lt_of_ne fun o => a.not_ge fun c m => ?_) inf_le_left))))
    obtain ⟨x, x1, _, ⟨v, v1, rfl⟩, rfl⟩ := mem_sup.1 (a' m)
    exact add_mem_sup x1 ⟨v, o.ge ⟨v1, by simpa using sub_mem m (d x1)⟩, rfl⟩
  · obtain ⟨d, d1, _, ⟨w, w1, rfl⟩, rfl⟩ := mem_sup.1 o
    exact mem_sup.2 ⟨_, sub_mem (sum_smul_comp_mem_of_st sD m d1) (map_sum_smul_comp_sub_mem (e w w1) m), _, ⟨_, h w w1, rfl⟩, by simp only [Pi.add_comp, smul_add, Finsupp.sum_add]; abel⟩
theorem sq_splitting_mono {A' C' C₁} (h : HasInvariantPrimitives N ψ χ A C' C D) (a : A' ≤ A) (c : C₁ ≤ C) : HasInvariantPrimitives N ψ χ A' C' C₁ D := h.imp fun _ h v m w n => h v (a m) w (c n)
def hbI (ψ : Pt p V) : Pt p V := ⟨⟨fun y => ψ y⁻¹, by simp⟩, fun u v => by simp [mul_comm]⟩
omit [TopologicalSpace V] in
theorem hb_ne (ψ : Pt p V) (y) : ψ y ≠ 0 := ((Group.isUnit y).map ψ).ne_zero
omit [TopologicalSpace V] in
theorem hbI_apply (y) : hbI ψ y = (ψ y)⁻¹ := map_inv ψ y
omit [TopologicalSpace V] in
theorem mul_hbI_eq_one (ψ : Pt p V) : ψ * hbI ψ = 1 := MonoidHom.ext fun y => by simp [hbI_apply, hb_ne]
omit [TopologicalSpace V] in
theorem inverse_point_ne_one (n : ψ ≠ 1) : hbI ψ ≠ 1 := fun e => n (by simpa [e] using mul_hbI_eq_one ψ)
theorem exists_finiteOrderCharacter_and {R R' : Pt p V → Prop} (h : HoldsAtGeneralFiniteOrderPoints R) (h' : HoldsAtGeneralFiniteOrderPoints R') : ∃ ψ ∈ FiniteOrderCharacters₂ p V, R ψ ∧ R' ψ := by
  obtain ⟨S, a, b⟩ := h
  obtain ⟨S', a', b'⟩ := h'
  obtain ⟨l, c, n⟩ := exists_padicInt_hom_ne_one_on_finset (p := p) (S ∪ S') fun y m => (Finset.mem_union.1 m).elim (a y) (a' y)
  obtain ⟨k, d⟩ := ((Filter.eventually_all_finset _).2 fun y m => eventually_dvd_prime_pow_padicInt (a := (l y).toAdd) (n y m)).exists
  obtain ⟨E, e, -, f⟩ := exists_padicInt_character_isPrimitiveRoot (p := p) (k + 1)
  have m : E.comp l ∈ FiniteOrderCharacters₂ p V := IsLocallyConstant.comp_continuous (g := E) (f := l) e c
  have t : ∀ y ∈ S ∪ S', E.comp l y ≠ 1 := fun y o q => by simpa using (pow_dvd_pow_iff PadicInt.irreducible_p.ne_zero PadicInt.irreducible_p.not_isUnit).1 (((f _).1 q).trans (d y o))
  exact ⟨_, m, b _ m (fun y o => by simp [o l c]) fun y o => t y (Finset.mem_union_left _ o), b' _ m (fun y o => by simp [o l c]) fun y o => t y (Finset.mem_union_right _ o)⟩
theorem splitting_glue_of_hasUniqueSplitting (H : hbN p N) (c1 : Continuous ψ) (c2 : Continuous χ) (n1 : ψ ≠ 1) (n2 : χ ≠ 1) (sA : IsStableCocycleSubmodule N ψ A) (sC : IsStableCocycleSubmodule N χ C) (sD : IsStableCocycleSubmodule N (ψ * χ) D)
    (h1 : HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) Y D) (le : C ≤ Y) (h2 : HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) C (TwistedCoboundaries (ψ * χ))) (u : HasUniqueSplitting N ψ χ A (TwistedCoboundaries χ) C D) : HasInvariantPrimitives N ψ χ A C Y D := by
  obtain ⟨S, s⟩ := h1
  obtain ⟨T, t⟩ := h2
  obtain ⟨l, l1⟩ := exists_linearMap_sub_one_eq_one n1
  obtain ⟨m, m1⟩ := exists_linearMap_sub_one_eq_one n2
  have bA := sA.1 (sub_one_mem_coboundaries₂ ψ)
  have bC := sC.1 (sub_one_mem_coboundaries₂ χ)
  have z : ∀ v ∈ A, ∀ c ∈ C, T v c - S v c ∈ ContinuousTwistedCocycles (ψ * χ) := fun v a c b => pr_zero_iff_mem_cocycles.1 (sub_self v ▸ pr_sub₂ (t v a c b).1 (s v a c (le b)).1)
  have b1 : ∀ c ∈ C, T (⇑ψ - 1) c - S (⇑ψ - 1) c ∈ TwistedCoboundaries (ψ * χ) := fun c b => by simpa using sub_mem ((t _ bA c b).2.1 rfl n1) ((s _ bA c (le b)).2.1 rfl n1)
  have b2 : ∀ v ∈ A, T v (⇑χ - 1) - S v (⇑χ - 1) ∈ TwistedCoboundaries (ψ * χ) := fun v a => by simpa using sub_mem ((t v a _ bC).2.2.1 rfl) ((s v a _ (le bC)).2.2.1 rfl)
  let Δ := (T - S).compl₁₂ (LinearMap.id - l.smulRight (⇑ψ - 1)) (LinearMap.id - m.smulRight (⇑χ - 1))
  have d : ∀ v ∈ A, ∀ c ∈ C, T v c - S v c - Δ v c ∈ TwistedCoboundaries (ψ * χ) := fun v a c b => by
    convert sub_mem (add_mem (smul_mem _ (l v) (b1 c b)) (smul_mem _ (m c) (b2 v a))) (smul_mem _ (m c * l v) (b2 _ bA)) using 1
    unfold Δ
    generalize ⇑ψ - 1 = x
    generalize ⇑χ - 1 = y
    simp only [LinearMap.compl₁₂_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, map_sub, map_smul, LinearMap.smul_apply]
    module
  have bE : ∀ c, TwistedCoboundaries (ψ * χ) ≤ D ⊓ if c ∈ TwistedCoboundaries χ then TwistedCoboundaries (ψ * χ) else ⊤ := fun c => le_inf sD.1 (by split_ifs; exacts [le_rfl, le_top])
  have w : ∀ v ∈ A, ∀ c ∈ C, T v c - S v c ∈ D := fun v a c b => by
    simpa using add_mem (sD.1 (d v a c b)) (u Δ _ (fun _ => rfl) (fun v a c b => ⟨by simpa using sub_mem (z v a c b) (bc_le_zc_of_continuous (c1.mul c2) (d v a c b)), fun o => by
      rcases o with o | o <;> obtain ⟨r, rfl⟩ := mem_bc_iff_smul.1 o <;> simp only [Δ, LinearMap.compl₁₂_apply, LinearMap.sub_apply (LinearMap.id), LinearMap.id_apply, LinearMap.smulRight_apply, l.map_smul, m.map_smul, l1, m1,
        smul_eq_mul, mul_one, sub_self, map_zero, LinearMap.zero_apply], fun k o => by
      convert add_mem (sub_mem (bE c ((t v a c b).2.2.2 k o).1) ((s v a c (le b)).2.2.2 k o)) (bE c (sub_mem ((st_bc_of_hbN H (c1.mul c2)).2.2 k o _ (d v a c b)) (d _ (sA.2.2 k o v a) _ (sC.2.2 k o c b)))) using 1
      simp only [Pi.sub_comp]; abel⟩) v a c b).1
  obtain ⟨r, e⟩ := C.subtype.exists_leftInverse_of_injective C.ker_subtype
  have e' : ∀ c ∈ C, (r c).1 = c := fun c b => congrArg Subtype.val (LinearMap.congr_fun e ⟨c, b⟩)
  refine ⟨S + (T - S).compl₂ (C.subtype ∘ₗ r), fun v a c b => ?_⟩
  have f : ∀ v c, (S + (T - S).compl₂ (C.subtype ∘ₗ r)) v c = S v c + (T v (r c) - S v (r c)) := fun _ _ => rfl
  simp only [f]
  obtain ⟨s1, s2, s3, s4⟩ := s v a c b
  refine ⟨by simpa only [sub_zero, sub_neg_eq_add] using pr_sub₂ s1 (pr_zero_iff_mem_cocycles.2 (neg_mem (z v a _ (r c).2))), fun o n => ?_, fun o => ?_, fun k o => ⟨?_, ?_⟩⟩
  · rw [add_right_comm]; exact add_mem (s2 o n) (o ▸ b1 _ (r c).2)
  · rw [add_sub_right_comm, e' c (o ▸ bC)]; exact add_mem (s3 o) (o ▸ b2 v a)
  · exact Set.mem_of_eq_of_mem (by rw [Pi.add_comp]; abel) (add_mem (s4 k o).1 (sub_mem (w _ (sA.2.2 k o v a) _ (r (c ∘ k)).2) (sD.2.2 k o _ (w v a _ (r c).2))))
  · split_ifs with q
    · rw [e' c q, e' _ (sC.2.2 k o c q), add_sub_cancel, add_sub_cancel]; exact ((t v a c q).2.2.2 k o).1
    · trivial
variable [IsTopologicalGroup V] (f : HasFreeFiniteRankHomology p V) {U : Type} [Group U] [TopologicalSpace U] [CompactSpace U] (j : U → V) {ω : Pt p V → Pt p U} {ζ : Pt p U} (z : ζ ∈ FiniteOrderCharacters₂ p U) (c : Continuous j) (e : ∀ Ψ y, ω Ψ y = Ψ (j y) * ζ y)
theorem continuous_hbI (c : Continuous ψ) : Continuous (hbI ψ) := c.comp continuous_inv
include f z c e
theorem th_pullback_of_surjective (s : ∀ ψ : Pt p U, Continuous ψ → ∃ Ψ : Pt p V, Continuous Ψ ∧ ω Ψ = ψ) {R} (h : HoldsOffThinSet R) : HoldsOffThinSet fun Ψ => R (ω Ψ) := by
  obtain ⟨φ, m, ⟨ψ, -, d, n⟩, h⟩ := h
  obtain ⟨Ψ, g, rfl⟩ := s ψ d
  exact ⟨_, (boundedRingNoetherianFactorial_holds p V f).2.2.2.2.2 U j ω ζ z c e φ m, ⟨Ψ, trivial, g, n⟩, fun Ψ _ g => h _ trivial (((g.comp c).mul z.continuous).congr fun y => (e Ψ y).symm)⟩
theorem sb_pullback_of_sat {N} {X : Fa p U} (r : sat X = X) (s : ∀ ψ : Pt p U, Continuous ψ → IsStableCocycleSubmodule N ψ (X ψ)) : IsBoundedStableFamily N ω fun Ψ => X (ω Ψ) := by
  refine ⟨(· ∘ ω) '' {s | (∀ y, (s · y) ∈ BoundedCharacterFunctions p U) ∧ (∀ χ : Pt p U, Continuous χ → s χ ∈ ContinuousTwistedCocycles χ) ∧ HoldsOffThinSet (fun χ => s χ ∈ X χ)}, ?_, fun Ψ g => ⟨(congrFun r _).symm.trans (congrArg (fun t => TwistedCoboundaries (ω Ψ) ⊔ span ℂ_[p] t) (Set.ext fun w => ?_)),
    s _ (((g.comp c).mul z.continuous).congr fun y => (e Ψ y).symm)⟩⟩
  · rintro _ ⟨t, m, rfl⟩ y
    exact (boundedRingNoetherianFactorial_holds p V f).2.2.2.2.2 U j ω ζ z c e _ (m.1 y)
  · exact ⟨fun ⟨t, a, b, d, o⟩ => ⟨_, ⟨t, ⟨a, b, d⟩, rfl⟩, o.symm⟩, by rintro ⟨_, ⟨t, ⟨a, b, d⟩, rfl⟩, rfl⟩; exact ⟨t, a, b, d, rfl⟩⟩
end ProPGrothendieck.VirtuallySolubleAction
