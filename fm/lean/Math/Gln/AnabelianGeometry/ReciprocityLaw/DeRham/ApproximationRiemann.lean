import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.ApproximationDefs
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.ApproximationGenus
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistence
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.HomologyField
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.KummerField

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation
open IntermediateField Function

namespace Riemann
variable (p : ℕ) [Fact p.Prime]

theorem exists_hom_padicInt {G : Type} [Group G] [TopologicalSpace G] {g : ℕ} {a b : Fin g → G}
    {c : Fin 0 → G} (h : IsSurfacePresentation a b c) (v : Fin g ⊕ Fin g → ℤ_[p]) :
    ∃ f : G → ℤ_[p], Continuous f ∧ (∀ x y, f (x * y) = f x + f y) ∧
      ∀ i, f (Sum.elim a b i) = v i := by
  have H (m : ℕ) : ∃! f : G →* Multiplicative (ZMod (p ^ m)), IsLocallyConstant f ∧
      ∀ i, f (Sum.elim a b i) = .ofAdd ((v i).toZModPow m) := by
    simpa [funext_iff] using h.2 (Multiplicative (ZMod (p ^ m)))
      (fun i => .ofAdd ((v (.inl i)).toZModPow m)) (fun i => .ofAdd ((v (.inr i)).toZModPow m)) 1
      (by simp [surfaceWord])
  choose f hf unique using H
  have limit (x) : ∃ z : ℤ_[p], ∀ m, z.toZModPow m = (f m x).toAdd := by
    let F (m) := Polynomial.eval₂RingHom (Int.castRingHom _) (f m x).toAdd
    have hF (m n) (hmn : m ≤ n) : (ZMod.castHom (pow_dvd_pow p hmn) _).comp (F n) = F m := by
      let r := (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))).toAddMonoidHom.toMultiplicative
      have := unique m (r.comp (f n))
        ⟨(hf n).1.comp r, fun i => by simp [r, (hf n).2, PadicInt.cast_toZModPow m n hmn]⟩
      exact Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [F, ← this, r])
    exact ⟨PadicInt.lift hF .X, fun m =>
      (RingHom.congr_fun (PadicInt.lift_spec hF m) _).trans (Polynomial.eval₂_X _ _)⟩
  choose l hl using limit
  refine ⟨l, Metric.continuous_iff'.2 fun x ε hε => ?_,
    fun x y => PadicInt.ext_of_toZModPow.1 fun m => by simp [hl],
    fun i => PadicInt.ext_of_toZModPow.1 fun m => by simp [hl, (hf m).2]⟩
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ((hf m).1.eventually_eq x).mono fun y hy => lt_of_le_of_lt ?_ hm
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.sub_mem_ker_iff, hl, hl, hy]

variable {k : Type} [Field k] (C : FieldCurve k)

def ContainsInertia (U : Subgroup C.geometric) : Prop :=
  ∀ V ∈ C.places, ∀ s : C.geometric, s.1 ∈ C.inertia V → s ∈ U

theorem exists_normal : ∃ N : Subgroup C.geometric, N.Normal ∧ IsClosed (N : Set C.geometric) ∧
    ∀ U : Subgroup C.geometric, IsClosed (U : Set C.geometric) → (N ≤ U ↔ ContainsInertia C U) := by
  let N := Subgroup.normalClosure {s : C.geometric | ∃ V ∈ C.places, s.1 ∈ C.inertia V}
  refine ⟨N.topologicalClosure, N.is_normal_topologicalClosure, isClosed_closure, fun U hU =>
    ⟨fun h V hV s hs => h (subset_closure (Subgroup.subset_normalClosure ⟨V, hV, hs⟩)), fun h =>
      N.topologicalClosure_minimal ((Subgroup.normalClosure_le_normal ?_).trans U.normalCore_le) hU⟩⟩
  rintro s ⟨V, hV, hs⟩ t
  exact h _ (C.smul_mem_places hV t) _ (by simpa [C.mem_inertia_smul, mul_assoc] using hs)

variable {C}

theorem hasRank_of_presentation {N : Subgroup C.geometric} [N.Normal]
    [CompactSpace (C.geometric ⧸ N)] [TotallyDisconnectedSpace (C.geometric ⧸ N)]
    (hc : IsClosed (N : Set C.geometric))
    (hN : ∀ U : Subgroup C.geometric, IsClosed (U : Set C.geometric) → (N ≤ U ↔ ContainsInertia C U))
    {g : ℕ} {a b : Fin g → C.geometric ⧸ N} {c : Fin 0 → C.geometric ⧸ N}
    (h : IsSurfacePresentation a b c) : HasRank C p (2 * g) := by
  have e : Fin (2 * g) ≃ Fin g ⊕ Fin g := Fintype.equivOfCardEq (by simp [two_mul])
  refine ⟨fun i => (Sum.elim a b (e i)).out, fun v => ?_, fun U hU ha hI => ?_⟩
  · choose f hf hmul hval using fun i => exists_hom_padicInt p h (Pi.single (e i) 1)
    refine ⟨∑ i, v i • fun s : C.geometric => (f i s : ℚ_[p]),
      sum_mem fun i _ => Submodule.smul_mem _ _ ⟨?_, by simp [hmul], fun V hV s hs => ?_⟩,
      funext fun j => by
        rw [comp_apply, Finset.sum_apply, Finset.sum_eq_single j] <;> simp +contextual [hval]⟩
    · exact continuous_subtype_val.comp ((hf i).comp QuotientGroup.continuous_mk)
    · simpa [(QuotientGroup.eq_one_iff s).2 ((hN N hc).1 le_rfl V hV s hs)] using hmul i 1 1
  · let q := QuotientGroup.mk' N
    have hmem : ∀ i, Sum.elim a b i ∈ U.map q := e.surjective.forall.2 fun i => ⟨_, ha i, by simp [q]⟩
    have htop := Layers.Cusps.topologicalClosure_eq_top h (H := U.map q) (fun i => hmem (.inl i))
      (fun i => hmem (.inr i)) (·.elim0)
    have hker : q.ker ≤ U := (QuotientGroup.ker_mk' N).trans_le ((hN U (U.isClosed_of_isOpen hU)).2 hI)
    rw [← Subgroup.comap_map_eq_self hker, top_unique (htop.ge.trans
      ((U.map q).topologicalClosure_minimal le_rfl
        ((U.map q).isClosed_of_isOpen (QuotientGroup.isOpenMap_coe _ hU)))), Subgroup.comap_top]

open Reduction in
theorem hasRank_of_isGeometricField [CharZero k] {κ M : Type} [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Field M] [Algebra κ M] [Algebra M C.Ω] (h : IsGeometricField C κ (algebraMap M C.Ω)) {g : ℕ}
    (hg : ProPGrothendieck.IsFunctionFieldOfGenus κ M g) : HasRank C p (2 * g) := by
  have : Algebra.IsIntegral M C.Ω := ⟨Kummer.isIntegral h⟩
  have : CompactSpace C.geometric := isCompact_iff_compactSpace.1 C.isClosed_geometric.isCompact
  let ψ : (C.Ω ≃ₐ[M] C.Ω) ≃* C.geometric :=
    { toFun δ := ⟨AlgEquiv.ofRingEquiv (f := δ.toRingEquiv) fun x => by
        obtain ⟨f, hf⟩ := Kummer.exists_eq_of_mem h x.2
        simp [← hf], (Kummer.mem_geometric_iff h _).2 δ.commutes⟩
      invFun s := AlgEquiv.ofRingEquiv (f := s.1.toRingEquiv) ((Kummer.mem_geometric_iff h _).1 s.2)
      map_mul' _ _ := rfl }
  have hψ : Continuous ψ := continuous_induced_rng.2
    (ProPGrothendieck.continuous_galois_monoidHom_of_apply_eq (C.geometric.subtype.comp ψ.toMonoidHom) fun _ _ => rfl)
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap κ M).injective
  have := (ProPGrothendieck.isGalois_and_compactSpace_of_isAlgClosed M C.Ω).2
  have inertia {V} (hV : V ∈ C.places) (δ) : (∀ z, z ∈ V ↔ δ z ∈ V) ↔ (ψ δ).1 ∈ C.inertia V := by
    have : IsAlgClosed (algebraicClosure k C.Ω) := IsAlgClosure.isAlgClosed k
    exact (ProPGrothendieck.geometricGroup_comparison 2 k C.Ω C.F C.cusps ⟨C.fg, C.trdeg, C.constants, C.algebraic, C.finite⟩).2.2.2.1
      V hV (ψ δ)
  obtain ⟨N, _, hc, hN⟩ := exists_normal C
  have := AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup.totallyDisconnected_quotient_of_isClosed N hc
  obtain ⟨a, b, c, habc, -⟩ := Layers.Riemann.exists_presentation (Ω := C.Ω) inferInstance hg
    (injective_of_subsingleton Fin.elim0) ((QuotientGroup.mk' N).comp ψ.toMonoidHom)
    (QuotientGroup.continuous_mk.comp hψ) (QuotientGroup.mk_surjective.comp ψ.surjective)
    fun U hU => by
    refine ⟨fun hle P V δ _ ⟨e, hδ⟩ => ?_, fun hI δ hδ => ?_⟩
    · have hV : V ∈ C.places := ⟨fun hV => P.2.2 (by rw [← e, hV]; rfl), fun z hz => by
        obtain ⟨c, rfl⟩ := (Kummer.isAlgebraic_iff h z).1 hz
        exact e.ge (P.2.1 c)⟩
      exact hle ((QuotientGroup.eq_one_iff _).2 ((hN N hc).1 le_rfl V hV _ ((inertia hV δ).1 hδ)))
    refine (Subgroup.mem_map_iff_mem (f := ψ.toMonoidHom) ψ.injective).1
      ((hN _ (hψ.isClosedMap _ hU)).2 (fun V hV s hs => ?_) ((QuotientGroup.eq_one_iff _).1 hδ))
    obtain ⟨γ, rfl⟩ := ψ.surjective s
    exact ⟨γ, hI ⟨V.comap (algebraMap M C.Ω),
      fun c => hV.2 _ ((Kummer.isAlgebraic_iff h _).2 ⟨c, rfl⟩),
      fun e => hV.1 (ProPGrothendieck.valuationSubring_eq_top_of_isAlgebraic (A := M) V fun f => e.ge (ValuationSubring.mem_top f))⟩ V γ
      (fun ⟨i, _⟩ => i.elim0) ⟨rfl, (inertia hV γ).2 hs⟩, rfl⟩
  exact hasRank_of_presentation p hc hN habc

theorem isGeometricField_adjoin {κ : Type} [Field κ] [Algebra k κ] [IsAlgClosure k κ] [Algebra κ C.Ω]
    [IsScalarTower k κ C.Ω] [Algebra (RatFunc κ) C.Ω] [IsScalarTower κ (RatFunc κ) C.Ω] {J : Set C.Ω}
    (hx : coordinate κ C.Ω ∈ J) (hJ : adjoin k J = C.F) :
    Reduction.IsGeometricField C κ (algebraMap (adjoin (RatFunc κ) J) C.Ω) := by
  have hκ : Set.range (algebraMap κ C.Ω) = _ :=
    Reduction.Homology.range_eq_setOf_isAlgebraic (IsScalarTower.toAlgHom k κ C.Ω)
  refine ⟨hκ, (Subfield.fieldRange_subtype (adjoin (RatFunc κ) J).toSubfield).trans ?_⟩
  rw [← hκ, Set.union_comm, ← hJ]
  have hle : J ⊆ adjoin κ (adjoin k J : Set C.Ω) := (subset_adjoin k J).trans (subset_adjoin κ _)
  refine le_antisymm (adjoin_le_subfield _ _ ?_ hle) ?_
  · rintro _ ⟨f, rfl⟩
    have : adjoin κ {(.X : RatFunc κ)} ≤ (adjoin κ (adjoin k J : Set C.Ω)).comap
      (IsScalarTower.toAlgHom κ (RatFunc κ) C.Ω) := adjoin_simple_le_iff.2 (hle hx)
    exact this (RatFunc.adjoin_X.ge mem_top)
  · exact (adjoin_le_iff (T := (adjoin (RatFunc κ) J).restrictScalars κ)).2
      ((adjoin_le_iff (T := ((adjoin (RatFunc κ) J).restrictScalars κ).restrictScalars k)).2
        (subset_adjoin (RatFunc κ) J))

end Riemann

theorem hasRank_genus {k : Type} [Field k] [CharZero k] (C : FieldCurve k) (p : ℕ) [Fact p.Prime]
    (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ] [Algebra κ C.Ω]
    [IsScalarTower k κ C.Ω] [Algebra (RatFunc κ) C.Ω] [IsScalarTower κ (RatFunc κ) C.Ω]
    [IsAlgClosure (RatFunc κ) C.Ω] (J : Finset C.Ω) (hx : coordinate κ C.Ω ∈ J)
    (hJ : adjoin k (J : Set C.Ω) = C.F) : HasRank C p (2 * genus κ J) :=
  Riemann.hasRank_of_isGeometricField p (Riemann.isGeometricField_adjoin hx hJ)
    ⟨inferInstance, finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
      inferInstance, rfl⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation
