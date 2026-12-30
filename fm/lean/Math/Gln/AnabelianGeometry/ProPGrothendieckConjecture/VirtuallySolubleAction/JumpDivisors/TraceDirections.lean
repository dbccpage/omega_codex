import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Components
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.CharacterPreservingGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Constituents.ImagesSpannedBySections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Sections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Module Submodule
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {N : Set (V → V)} {ψ ω : Pt p V} {A B : Fa p V}
omit [TopologicalSpace V] in
theorem finrank_coboundaries_of_ne_one₂ (n : ψ ≠ 1) : finrank ℂ_[p] (TwistedCoboundaries ψ) = 1 := finrank_span_singleton fun o => n (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun o y))
theorem finrank_quotient_coboundaries_add_one [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] {Y} (s : IsStableCocycleSubmodule N ψ Y) (n : ψ ≠ 1) : finrank ℂ_[p] (tvB ψ Y) + 1 = finrank ℂ_[p] Y := by
  have := finrank_map_add_finrank_inf_ker₂ (Y.submoduleOf (ContinuousTwistedCocycles ψ)) (mkQ ((TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)))
  rwa [ker_mkQ, inf_eq_right.2 (show (TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ) ≤ Y.submoduleOf (ContinuousTwistedCocycles ψ) from comap_mono s.1), (submoduleOfEquivOfLe (s.1.trans s.2.1)).finrank_eq, (submoduleOfEquivOfLe s.2.1).finrank_eq, finrank_coboundaries_of_ne_one₂ n] at this
theorem mem_coboundaries_of_invariant_of_trace_eq (h : hbN p N) (c : Continuous ψ) (d : Continuous ω) [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ω)] (n : ψ ≠ 1) (n' : ω ≠ 1) {Y Y'} (s : IsStableCocycleSubmodule N ψ Y) (s' : IsStableCocycleSubmodule N ω Y')
    (y : yk N ψ (ContinuousTwistedCocycles ψ) ≤ Y) (y' : yk N ω (ContinuousTwistedCocycles ω) ≤ Y') (r : finrank ℂ_[p] Y = finrank ℂ_[p] Y') (t : ∀ S', ∀ S ≤ Y, IsSimpleStep₃ N ψ S' S → ¬ yk N ψ S ≤ S')
    (tr : ∀ k ∈ N, ∀ A B, IsActionOnCohomology ω k A → IsActionOnCohomology ψ k B → LinearMap.trace _ _ A = LinearMap.trace _ _ B) {v} (m : v ∈ Y') (f : ∀ k ∈ N, v ∘ k - v ∈ TwistedCoboundaries ω) : v ∈ TwistedCoboundaries ω := by
  have z := fun (ψ : Pt p V) c => stable_cocycles_of_characterPreserving (ψ := ψ) h c
  have b := fun (ψ : Pt p V) c => st_bc_of_hbN (ψ := ψ) h c
  obtain ⟨Γ, e, -⟩ := h
  have mN : ∀ k : Γ, ⇑k.1 ∈ N := fun k => e ▸ ⟨k, k.2, rfl⟩
  let σ : Representation ℂ_[p] Γ (V → ℂ_[p]) := ⟨⟨fun k => LinearMap.funLeft _ _ k⁻¹.1, by ext; simp [LinearMap.funLeft]⟩, fun x y => by ext; simp [LinearMap.funLeft]⟩
  have R : ∀ (ψ : Pt p V) (c : Continuous ψ), ∃ ρ : Representation ℂ_[p] Γ (IR.TwistedFirstCohomology ψ), ∀ k (w : ContinuousTwistedCocycles ψ), ρ k (Submodule.Quotient.mk w) = Submodule.Quotient.mk ⟨_, (z ψ c).2.2 _ (mN k⁻¹) _ w.2⟩ := fun ψ c =>
    ⟨(σ.subrepresentation _ fun k => (z ψ c).2.2 _ (mN k⁻¹)).quotient _ fun k w => (b ψ c).2.2 _ (mN k⁻¹) w.1, fun _ _ => rfl⟩
  obtain ⟨ρ, h⟩ := R ψ c
  obtain ⟨ρ', h'⟩ := R ω d
  refine (Submodule.Quotient.mk_eq_zero ((TwistedCoboundaries ω).submoduleOf (ContinuousTwistedCocycles ω)) (x := ⟨v, s'.2.1 m⟩)).1 (fixed_vector_eq_zero_of_character_eq ρ ρ' (Y := tvB ψ Y) (fun k => (tr _ (mN k⁻¹) _ _ (fun w => ⟨_, rfl, h' k w⟩) fun w => ⟨_, rfl, h k w⟩).symm)
    (fun k => (Submodule.Quotient.mk_surjective _).forall.2 fun w => by rw [h, ← Submodule.Quotient.mk_sub]; exact (quotient_mk_mem_iff_of_coboundaries_le s.1 _).2 (y (comp_sub_mem_yk (mN _) w.2)))
    (fun k => (Submodule.Quotient.mk_surjective _).forall.2 fun w => by rw [h', ← Submodule.Quotient.mk_sub]; exact (quotient_mk_mem_iff_of_coboundaries_le s'.1 _).2 (y' (comp_sub_mem_yk (mN _) w.2)))
    (by have := finrank_quotient_coboundaries_add_one s n; have := finrank_quotient_coboundaries_add_one s' n'; omega) (fun T le st => ?_) ((quotient_mk_mem_iff_of_coboundaries_le s'.1 ⟨v, s'.2.1 m⟩).2 m) fun k => (h' k _).trans ((Submodule.Quotient.eq _).2 (f _ (mN _))))
  let U (T : Submodule ℂ_[p] (IR.TwistedFirstCohomology ψ)) := (T.comap (mkQ _)).map (ContinuousTwistedCocycles ψ).subtype
  have u0 : ∀ T, TwistedCoboundaries ψ ≤ U T := fun T w o => ⟨⟨w, (z ψ c).1 o⟩, le_comap_mkQ _ T o, rfl⟩
  have u : IsStableCocycleSubmodule N ψ (U T) := ⟨u0 T, map_subtype_le _ _, by
    rw [e]
    rintro _ ⟨k, o, rfl⟩ _ ⟨w, l, rfl⟩
    exact ⟨_, mem_comap.2 (Set.mem_of_eq_of_mem (h (⟨k, o⟩ : Γ)⁻¹ w).symm (st _ _ l)), by simp⟩⟩
  have := finiteDimensional_of_le u.2.1
  have q : U T ≤ yk N ψ (U T) := by_contra fun o => (exists_cn_ge_of_lt (st_of_yk_le u le_rfl (movingPart_le_of_stable u)) u ((movingPart_le_of_stable u).lt_of_not_ge o)).elim fun S a => t S _ (by
    rintro _ ⟨w, l, rfl⟩; exact (quotient_mk_mem_iff_of_coboundaries_le s.1 w).1 (le l)) a.2 a.1
  refine (Submodule.Quotient.mk_surjective _).forall.2 fun w o => ?_
  obtain ⟨w', l, e'⟩ : w.1 ∈ U (.span _ {d | ∃ g, ∃ c ∈ T, d = ρ g c - c}) := (q.trans (sup_le (u0 _) (span_le.2 (by
    rw [e]
    rintro _ ⟨_, ⟨k, o, rfl⟩, _, ⟨w, l, rfl⟩, rfl⟩
    exact ⟨_ - w, mem_comap.2 (subset_span ⟨(⟨k, o⟩ : Γ)⁻¹, _, l, congrArg (· - Submodule.Quotient.mk w) (h _ w).symm⟩), by simp⟩)))) ⟨w, o, rfl⟩
  exact Subtype.ext e' ▸ l
theorem yk_sat_le_sat [IsDomain (Br p V)] (h : hbN p N) (t : HoldsOffThinSet fun ψ => yk N ψ (A ψ) ≤ B ψ) (c : Continuous ψ) : yk N ψ (sat A ψ) ≤ sat B ψ := by
  refine sup_le le_sup_left (span_le.2 ?_)
  rintro _ ⟨k, m, v, o, rfl⟩
  refine (show sat A ψ ≤ (sat B ψ).comap (LinearMap.funLeft _ _ k - .id) from sup_le (fun w l => ?_) (span_le.2 ?_)) o
  · exact mem_comap.2 (Set.mem_of_eq_of_mem (sub_eq_zero.2 (comp_eq_self_of_mem_bc (point_comp_eq_of_hbN h c m) l)) (zero_mem (sat B ψ)))
  · rintro _ ⟨s, a, b, d, rfl⟩
    exact mem_sup_right (subset_span ⟨fun χ => s χ ∘ k - s χ, fun y => sub_mem (a (k y)) (a y), fun χ e => sub_mem ((stable_cocycles_of_characterPreserving h e).2.2 k m _ (b χ e)) (b χ e), holdsOffThinSubset_mono (Th_and_of_isDomain t d) fun _ _ _ o => o.1 (comp_sub_mem_yk m o.2), rfl⟩)
def inversePoint (ψ : Pt p V) : Pt p V := ⟨⟨fun y => ψ y⁻¹, by simp⟩, fun _ _ => by simp [mul_comm]⟩
omit [TopologicalSpace V] in
theorem inversePoint_mul_self (ψ : Pt p V) : inversePoint ψ * ψ = 1 := MonoidHom.ext fun y => (map_mul ψ _ _).symm.trans (by simp)
variable [IsTopologicalGroup V]
theorem continuous_inversePoint (c : Continuous ψ) : Continuous (inversePoint ψ) := c.comp continuous_inv
theorem th_comp_of_surjective_continuous (v : HasFreeFiniteRankHomology p V) {U : Type} [Group U] [TopologicalSpace U] [CompactSpace U] {j : U → V} (c : Continuous j) (T : Pt p V → Pt p U) (h : ∀ Ψ y, T Ψ y = Ψ (j y))
    (s : ∀ ψ : Pt p U, Continuous ψ → ∃ Ψ : Pt p V, Continuous Ψ ∧ T Ψ = ψ) {R : Pt p U → Prop} : HoldsOffThinSet R → HoldsOffThinSet fun Ψ => R (T Ψ) := by
  rintro ⟨φ, m, ⟨ψ, -, a, b⟩, k⟩
  obtain ⟨Ψ, d, rfl⟩ := s ψ a
  exact ⟨_, (boundedRingNoetherianFactorial_holds p V v).2.2.2.2.2 U j T 1 (.const 1) c (by simpa using h) φ m, ⟨Ψ, trivial, d, b⟩, fun Φ _ e => k _ trivial ((e.comp c).congr fun y => (h Φ y).symm)⟩
theorem th_inversePoint (v : HasFreeFiniteRankHomology p V) {R : Pt p V → Prop} : HoldsOffThinSet R → HoldsOffThinSet fun ψ => R (inversePoint ψ) :=
  have := v.1; th_comp_of_surjective_continuous v continuous_inv inversePoint (fun _ _ => rfl) fun ψ c => ⟨_, continuous_inversePoint c, MonoidHom.ext fun y => congrArg ψ (inv_inv y)⟩
variable (p V) in
structure jtL : Prop where
  v : HasFreeFiniteRankHomology p V
  w : HasFreeFiniteRankHomology p (V × V)
  ne : HoldsOffThinSet fun ψ : Pt p V => ψ ≠ 1
  fd : ∀ ψ : Pt p V, FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)
  kp : ∀ ψ χ : Pt p V, Continuous ψ → Continuous χ → ψ * χ = 1 → pq χ (ContinuousTwistedCocycles ψ) = TwistedCoboundaries χ ∧ pq χ (TwistedCoboundaries ψ) = ContinuousTwistedCocycles χ
  kz : ∀ ψ : Pt p V, Continuous ψ → ψ ≠ 1 → ContinuousTwistedCocycles ψ ≤ sat ContinuousTwistedCocycles ψ
  sb : HoldsOffThinSet fun ψ : Pt p V => sat TwistedCoboundaries ψ = TwistedCoboundaries ψ
  rk : ∀ (M : Fa p V) r S ψ, (∀ ψ : Pt p V, Continuous ψ → TwistedCoboundaries ψ ≤ M ψ) → HoldsOffThinSet (fun ψ => finrank ℂ_[p] (sat M ψ) = r) → IsPrimeDivisorOfDisc S → IsGenericPointOf S ψ → finrank ℂ_[p] (sat M ψ) = r
  ss : ∀ M : Fa p V, (∀ ψ : Pt p V, Continuous ψ → TwistedCoboundaries ψ ≤ M ψ) → sat (sat M) = sat M
  ks : ∀ M M' : Fa p V, sat M = M → sat M' = M' → HoldsOffThinSet (fun ψ => sat (M ⊔ M') ψ = M ψ ⊔ M' ψ ∧ ∀ χ, χ * ψ = 1 → pp M ψ = pq ψ (M χ)) ∧ pp (pp M) = M
variable (L : jtL p V)
include L
theorem th_cocycles_le_sup_pp (a : sat A = A) (b : sat (pp A) = pp A) (h : HoldsOffThinSet fun ψ => A ψ ⊓ pp A ψ = TwistedCoboundaries ψ) : HoldsOffThinSet fun ψ => ContinuousTwistedCocycles ψ ≤ A ψ ⊔ pp A ψ := by
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p V L.v
  have s := L.ss (A ⊔ pp A) fun ψ _ => le_sup_of_le_right le_sup_left
  have s' : sat (pp (sat (A ⊔ pp A))) = _ := L.ss _ fun ψ c => le_iInf₂ fun χ e => ?_
  · refine holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain (L.ks _ _ a b).1 (L.ks _ _ s' s').1) (th_inversePoint L.v h)) fun ψ _ c ⟨⟨u, v⟩, w⟩ => ?_
    rw [← u.1, ← (L.ks _ _ s s).2, v.2 _ (inversePoint_mul_self ψ), ← (L.kp _ _ (continuous_inversePoint c) c (inversePoint_mul_self ψ)).2, ← w]
    refine fun d m => mem_pq_iff₂.2 ⟨(mem_pq_iff₂.1 m).1, fun e o => (mem_pq_iff₂.1 m).2 e ⟨?_, annihilatorFamily_anti (a.ge.trans (i1_sat fun _ _ _ => mem_sup_left)) _ o⟩⟩
    exact (L.ks _ _ a a).2.le _ (annihilatorFamily_anti (b.ge.trans (i1_sat fun _ _ _ => mem_sup_right)) _ o)
  obtain rfl : χ = inversePoint ψ := by rw [← mul_one χ, ← inversePoint_mul_self ψ, mul_left_comm, e, mul_one]
  rw [← (L.kp _ _ (continuous_inversePoint c) c e).1]
  exact fun d m => mem_pq_iff₂.2 ⟨(mem_pq_iff₂.1 m).1, fun e o => (mem_pq_iff₂.1 m).2 e ((show sat _ _ ≤ ContinuousTwistedCocycles _ from sup_le (bc_le_zc_of_continuous (continuous_inversePoint c)) (span_le.2 (by rintro _ ⟨s, -, b, -, rfl⟩; exact b _ (continuous_inversePoint c)))) o)⟩
theorem th_sq_pp_inl_inr (h : hbN p N) (a : sat A = A) (s : ∀ ψ : Pt p V, Continuous ψ → IsStableCocycleSubmodule N ψ (A ψ) ∧ IsStableCocycleSubmodule N ψ (pp A ψ))
    (sw : ∀ (ψ χ ω : Pt p V) A C D, Continuous ψ → Continuous χ → χ ≠ 1 → ω ≠ 1 → ψ * χ * ω = 1 → IsStableCocycleSubmodule N ψ A → IsStableCocycleSubmodule N χ C → IsStableCocycleSubmodule N (ψ * χ) D → HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) C D → HasInvariantPrimitives N ψ ω A (TwistedCoboundaries ω) (pq ω D) (pq (ψ * ω) C))
    (t : HoldsOffThinSet fun Ψ : Pt p (V × V) => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = Ψ.comp (.inr _ _) → HasInvariantPrimitives N ψ χ (ContinuousTwistedCocycles ψ) (TwistedCoboundaries χ) (A χ) (A (ψ * χ))) :
    HoldsOffThinSet fun Ψ : Pt p (V × V) => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = Ψ.comp (.inr _ _) → HasInvariantPrimitives N ψ χ (pp A ψ) (A χ) (A χ) (A (ψ * χ)) := by
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p V L.v
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ L.w
  have := L.v.1
  have l : ∀ {R : Pt p V → Prop}, HoldsOffThinSet R → HoldsOffThinSet fun Ψ : Pt p (V × V) => R (Ψ.comp (.inl _ _)) := th_comp_of_surjective_continuous L.w (.prodMk_left 1) _ (fun _ _ => rfl) fun ψ c => ⟨ψ.comp (.fst _ _), c.comp continuous_fst, rfl⟩
  let T (Ψ : Pt p (V × V)) := (inversePoint (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _))).coprod (Ψ.comp (.inr _ _))
  have hT : ∀ Ψ y, T Ψ y = Ψ (y.1⁻¹, y.1⁻¹ * y.2) := fun Ψ y => by simp [T, inversePoint, ← map_mul]
  have cj : Continuous fun y : V × V => (y.1⁻¹, y.1⁻¹ * y.2) := by fun_prop
  refine holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain (l (Th_and_of_isDomain L.ne (L.ks _ _ a a).1)) (th_comp_of_surjective_continuous L.w (.prodMk_right 1) (·.comp (.inr _ _)) (fun _ _ => rfl) (fun ψ c => ⟨ψ.comp (.snd _ _), c.comp continuous_snd, rfl⟩) L.ne))
    (th_comp_of_surjective_continuous L.w cj T hT (fun Ψ c => ⟨T Ψ, (c.comp cj).congr fun y => (hT Ψ y).symm, MonoidHom.ext fun y => by simp [hT]⟩) (Th_and_of_isDomain t (l L.ne)))) ?_
  rintro Ψ - c ⟨⟨⟨n1, -, e⟩, n2⟩, q, n3⟩ ω χ e1 e2
  have c1 : Continuous ω := e1 ▸ c.comp (.prodMk_left 1)
  have c2 : Continuous χ := e2 ▸ c.comp (.prodMk_right 1)
  replace q := q _ _ rfl rfl
  simp only [T, MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr, ← e1, ← e2] at n1 n2 n3 q e
  have c3 := continuous_inversePoint (ψ := ω * χ) (c1.mul c2)
  have i := inversePoint_mul_self (ω * χ)
  generalize inversePoint (ω * χ) = ψ at *
  have i' : χ * ψ * ω = 1 := by rw [← i]; ac_rfl
  have f : ∀ {a b : Pt p V}, Continuous a → Continuous b → ∀ k ∈ N, ∀ y, a (k y) = a y ∧ b (k y) = b y := fun a b k m y => ⟨point_comp_eq_of_hbN h a m y, point_comp_eq_of_hbN h b m y⟩
  have := sw χ ψ ω _ _ _ c2 c3 n3 n1 i' (s _ c2).1 (stable_cocycles_of_characterPreserving h c3) (s _ (c2.mul c3)).1 (mul_comm ψ χ ▸ splitting_swap (f c3 c2) (stable_cocycles_of_characterPreserving h c3) (s _ c2).1 q n3)
  rw [← e _ i', mul_comm χ, (L.kp ψ (ω * χ) c3 (c1.mul c2) i).1] at this
  obtain ⟨S, k⟩ := splitting_swap (f c2 c1) (s _ c2).1 (s _ c1).2 this n2
  exact ⟨S, fun v m c o => ⟨(k v m c o).1, (k v m c o).2.1, (k v m c o).2.2.1, fun g u => ⟨(s _ (c1.mul c2)).1.1 ((k v m c o).2.2.2 g u).1, by rw [if_pos o]; exact ((k v m c o).2.2.2 g u).1⟩⟩⟩
theorem eq_zero_on_stabiliserTranslationKernel_of_trace_invariant (h : hbN p N) (a : sat A = A) (b : sat (pp A) = pp A) (s : ∀ ψ : Pt p V, Continuous ψ → IsStableCocycleSubmodule N ψ (A ψ) ∧ IsStableCocycleSubmodule N ψ (pp A ψ)) {r : ℕ} (t1 : HoldsOffThinSet fun ψ => finrank ℂ_[p] (A ψ) = r) (t2 : HoldsOffThinSet fun ψ => yk N ψ (ContinuousTwistedCocycles ψ) ≤ A ψ)
    (t3 : HoldsOffThinSet fun ψ => A ψ ⊓ pp A ψ = TwistedCoboundaries ψ) (t4 : HoldsOffThinSet fun ψ => ∀ S', ∀ S ≤ A ψ, IsSimpleStep₃ N ψ S' S → ¬ yk N ψ S ≤ S') {S} (d : IsPrimeDivisorOfDisc S) (m : HoldsOffThinSubset S fun ψ => A ψ ⊓ pp A ψ ≠ TwistedCoboundaries ψ)
    (w : ¬ ∃ y, HoldsOffThinSet (fun χ : Pt p V => χ y ≠ 1) ∧ ∀ χ ∈ S, χ y = 1) {l : V → ℂ_[p]} (c : Continuous l) (ad : ∀ u v, l (u * v) = l u + l v) (k : TracesInvariantUnderHull N l) : ∀ y ∈ stabiliserTranslationKernel S, l y = 0 := by
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p V L.v
  refine additive_eq_zero_on_stabiliserTranslationKernel L.v d (Th_and_of_isDomain (Th_and_of_isDomain L.ne t1) (Th_and_of_isDomain t2 t4)) c ad fun ζ z e χ g ⟨⟨u1, u2⟩, u3, u4⟩ => g.2.2 _ m (le_antisymm (fun v o => ?_) (le_inf (s _ g.2.1).1.1 (s _ g.2.1).2.1))
  have ti : ∀ (S : Set (Pt p V)) y, ∀ θ ∈ S, Continuous θ → θ y ≠ 1 → HoldsOffThinSubset S (· y ≠ 1) := fun S y θ a b c => ⟨_, sub_mem (character_apply_mem_boundedFunctions y) (character_apply_mem_boundedFunctions 1), ⟨θ, a, b, by simpa [sub_eq_zero] using c⟩, fun _ _ _ o => by simpa [sub_eq_zero] using o⟩
  have n : χ ≠ 1 := by
    obtain ⟨θ, -, a, b⟩ := exists_point_of_holdsOffThinSubset L.ne
    obtain ⟨y, b⟩ := DFunLike.ne_iff.1 b
    rintro rfl
    exact w ⟨y, ti _ y θ trivial a b, fun θ l => by_contra fun o => g.2.2 _ (ti S y θ l (d.1.elim fun _ e => (e.2.le l).1) o) rfl⟩
  have := L.fd
  have c' := g.2.1.mul z.continuous
  refine mem_coboundaries_of_invariant_of_trace_eq h c' g.2.1 u1 n (s _ c').1 (s _ g.2.1).1 u3 (((movingPart_mono (L.kz _ g.2.1 n)).trans (yk_sat_le_sat h t2 g.2.1)).trans (a.le _)) (u2.trans (a ▸ L.rk A r S χ (fun ψ c => (s ψ c).1.1) (a.symm ▸ t1) d g).symm) u4
    (fun j o A B => k j o χ ζ A B g.2.1 z.continuous n u1 e) o.1 fun j q => ?_
  have := yk_sat_le_sat (A := pp A) (B := TwistedCoboundaries) h (holdsOffThinSubset_mono (Th_and_of_isDomain t2 t3) fun ψ _ c o => o.2 ▸ le_inf ((movingPart_mono (s ψ c).2.2.1).trans o.1) (movingPart_le_of_stable (s ψ c).2)) g.2.1 (comp_sub_mem_yk q (b.ge _ o.2))
  have r1 := L.rk TwistedCoboundaries 1 S χ (fun _ _ => le_rfl) (holdsOffThinSubset_mono (Th_and_of_isDomain L.sb L.ne) fun ψ _ _ o => by rw [o.1, finrank_coboundaries_of_ne_one₂ o.2]) d g
  have := FiniteDimensional.of_finrank_eq_succ r1
  rwa [eq_of_le_of_finrank_eq (show TwistedCoboundaries χ ≤ sat TwistedCoboundaries χ from le_sup_left) ((finrank_coboundaries_of_ne_one₂ n).trans r1.symm)]
end ProPGrothendieck.VirtuallySolubleAction
