import Gln.AnabelianGeometry.CoveringTowers.Example.LineSteps
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Basic
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.Model

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Example.DoubleCover

open Function Polynomial AnabelianReciprocity.Forms.HyperbolicCurveLGroup AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
open AnabelianReciprocity.Forms.HyperbolicCurveLGroup.SurfaceGroup (c)

theorem exists_factorisation {A B G : Type} [Group A] [Group B] [Group G] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace G] [CompactSpace A] [T2Space B] (ν : A →* B) (hν : Continuous ν)
    (onto : Surjective ν) (f : A →* G) (hf : Continuous f) (h : ν.ker ≤ f.ker) :
    ∃ q : B →ₜ* G, ∀ x, q (ν x) = f x :=
  ⟨_, Profinite.descend_apply ⟨ν, hν⟩ onto ⟨f, hf⟩ h⟩

variable {n : ℕ}

variable (n) in
noncomputable def loopSquares : Subgroup (ProSurface 0 n) :=
  (Subgroup.normalClosure (Set.range fun i => η (c i) ^ 2)).topologicalClosure

instance instNormalProSurfaceOfNatNatLoopSquares : (loopSquares n).Normal := Subgroup.is_normal_topologicalClosure _

theorem isClosed_loopSquares : IsClosed (loopSquares n : Set (ProSurface 0 n)) := isClosed_closure

theorem mem_loopSquares {ε : ProSurface 0 n →ₜ* ℤˣ} {i : Fin n} (hε : ε (η (c i)) = -1) {x}
    (hx : x ∈ inertia 0 i) : ε x = 1 → x ∈ loopSquares n := by
  refine closure_minimal (t := {x | ε x = 1 → x ∈ loopSquares n}) ?_
    (isClosed_imp ((isOpen_discrete {1}).preimage (map_continuous ε)) isClosed_loopSquares) hx
  rintro _ ⟨m, rfl⟩ h
  obtain ⟨m, rfl⟩ | hm := m.even_or_odd
  · have : η (c i) ^ 2 ∈ loopSquares n := subset_closure (Subgroup.subset_normalClosure ⟨i, rfl⟩)
    simpa only [← two_mul, zpow_mul, zpow_ofNat] using zpow_mem this m
  · obtain ⟨m, rfl⟩ := hm
    rw [map_zpow, hε, zpow_add_one, zpow_mul, zpow_ofNat, Int.units_sq, one_zpow] at h
    exact absurd h (by decide)

variable {K k : Type} [Field K] [CharZero K] [Field k] [Algebra K k] [Algebra.IsAlgebraic K k] [IsAlgClosed k]
  {Y : AnabelianReciprocityLaw.Extension K} (M : Y.Model K) {p : Fin n → Option k} {ε : ProSurface 0 n →ₜ* ℤˣ}

theorem toGeometric_eq_one_iff {θ : k →ₐ[K] M.C.Ω} [Algebra k[X] M.C.Ω] [Algebra (RatFunc k) M.C.Ω]
    [IsScalarTower k[X] (RatFunc k) M.C.Ω] [IsAlgClosure (RatFunc k) M.C.Ω] (P : IsProjection θ)
    (complete : M.C.cusps = ∅) {μ} (hμ : IsMarking (Ω := M.C.Ω) p μ) (hε : ∀ i, ε (η (c i)) = -1)
    (range : ∀ γ, γ ∈ P.toLine.range ↔ ε (μ γ) = 1) (s : M.C.geometric) :
    toGeometric M s = 1 ↔ μ (P.toLine s) ∈ loopSquares n := by
  have : CompactSpace M.C.geometric := isCompact_iff_compactSpace.1 M.C.isClosed_geometric.isCompact
  have unramified {z V γ} (hz : z ∉ Set.range p) (hV : LiesOver V z) (hγ : γ ∈ inertiaAt k V) : μ γ = 1 :=
    hμ.ker.ge (inertiaAt_subset_inertiaOff hz hV hγ)
  constructor
  · refine fun h => ker_toGeometric_le M ((loopSquares n).comap (μ.1.comp P.toLine))
      (isClosed_loopSquares.preimage (μ.continuous.comp P.continuous_toLine)) (fun V _ t ht => ?_) h
    change μ (P.toLine t) ∈ loopSquares n
    obtain ⟨z, hz⟩ := P.mem_places.1 V.2
    by_cases hp : z ∈ Set.range p
    · obtain ⟨i, rfl⟩ := hp
      obtain ⟨d, hd⟩ := hμ.cusp i V hz
      obtain ⟨x, hx, e⟩ := hd.le ⟨P.toLine t, ht, rfl⟩
      have even := (range _).1 ⟨t, rfl⟩
      rw [← e] at even ⊢
      exact Subgroup.Normal.conj_mem inferInstance _ (mem_loopSquares (hε i) hx
        (by rwa [innerAut_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm] at even)) d
    · exact (unramified hp hz (γ := P.toLine t) ht).symm ▸ one_mem _
  let B := (M.C.kernel.subgroupOf M.C.geometric).map P.toLine
  have compact : IsCompact (B : Set (M.C.Ω ≃ₐ[RatFunc k] M.C.Ω)) :=
    (isClosed_closure.preimage continuous_subtype_val).isCompact.image P.continuous_toLine
  have mem {z : Option k} {V γ} (hV : LiesOver V z) (hγ : γ ∈ inertiaAt k V) (h : ε (μ γ) = 1) : γ ∈ B := by
    obtain ⟨t, rfl⟩ := (range γ).2 h
    exact ⟨t, subset_closure (Subgroup.subset_closure ⟨V, P.mem_places.2 ⟨z, hV⟩, by simp [complete], hγ⟩), rfl⟩
  have ker : μ.1.ker ≤ B := hμ.ker.trans_le <| inertiaOff_le compact.isClosed fun z hz V hV γ hγ =>
    mem hV hγ (by rw [unramified hz hV hγ, map_one])
  have squares : loopSquares n ≤ B.map μ.1 := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun x hx => ?_)
      (compact.image μ.continuous).isClosed
    obtain ⟨_, ⟨i, rfl⟩, hx⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨u, rfl⟩ := isConj_iff.1 hx
    obtain ⟨V, hV⟩ := exists_liesOver (Ω := M.C.Ω) (p i)
    obtain ⟨d, hd⟩ := hμ.cusp i V hV
    obtain ⟨γ, hγ, e⟩ := hd.ge ⟨η (c i) ^ 2, subset_closure (Subgroup.npow_mem_zpowers _ 2), rfl⟩
    obtain ⟨δ, hδ⟩ := hμ.surjective (u * d⁻¹)
    have image : μ (δ * γ * δ⁻¹) = u * η (c i) ^ 2 * u⁻¹ := by simp [hδ, e, mul_assoc]
    exact ⟨_, mem (hV.smul δ) ((inertiaAt_smul δ).ge ⟨γ, hγ, rfl⟩) ((congrArg ε image).trans (by simp [hε])), image⟩
  exact fun h => (toGeometric_eq_one M).2 <| Subgroup.mem_subgroupOf.1 <|
    (Subgroup.mem_map_iff_mem P.toLine_injective).1 ((Subgroup.comap_map_eq_self ker).le (squares h))

theorem exists_isDoubleCover [NeZero n] {D : AnabelianReciprocityLaw.FieldCurve K} (hM : M.C = D) {θ : k →ₐ[K] D.Ω} [Algebra k[X] D.Ω]
    [Algebra (RatFunc k) D.Ω] [IsScalarTower k[X] (RatFunc k) D.Ω] [IsAlgClosure (RatFunc k) D.Ω]
    (P : IsProjection θ) (complete : D.cusps = ∅) {μ} (hμ : IsMarking (Ω := D.Ω) p μ)
    (hε : ∀ i, ε (η (c i)) = -1) (range : ∀ γ, γ ∈ P.toLine.range ↔ ε (μ γ) = 1) :
    ∃ (N : Subgroup (ProSurface 0 n)) (q : N →ₜ* Y.Δ), IsDoubleCover N q ∧
      ∀ τ e β, Line.Acts μ τ e β → (∀ x ∈ D.F, e x = x) →
        ∃ y : Y.E, ∀ x x' : N, β x = x' → q x' = MulAut.conjNormal y (q x) := by
  subst hM
  have : CompactSpace M.C.geometric := isCompact_iff_compactSpace.1 M.C.isClosed_geometric.isCompact
  have kernel := toGeometric_eq_one_iff M P complete hμ hε range
  let ν := (μ.1.comp P.toLine).codRestrict ε.1.ker fun s => (range _).1 ⟨s, rfl⟩
  have onto : Surjective ν := fun ⟨x, hx⟩ => by
    obtain ⟨γ, rfl⟩ := hμ.surjective x
    obtain ⟨s, rfl⟩ := (range γ).2 hx
    exact ⟨s, rfl⟩
  obtain ⟨q, hq⟩ := exists_factorisation ν ((μ.continuous.comp P.continuous_toLine).subtype_mk _) onto
    (toGeometric M) ((M.continuous.comp continuous_subtype_val).subtype_mk _) fun s hs =>
      (kernel s).2 ((show μ (P.toLine s) = 1 from congrArg Subtype.val hs).symm ▸ one_mem _)
  refine ⟨_, q, ⟨(isOpen_discrete {1}).preimage (map_continuous ε), ?_, fun i h => ?_, fun x => ?_,
    onto.forall.2 fun s => hq s ▸ kernel s⟩, fun τ e β h he => ?_⟩
  · have : Surjective ε.1 := fun u => (Int.units_eq_one_or u).elim (fun h => ⟨1, h ▸ map_one _⟩)
      fun h => ⟨_, h ▸ hε 0⟩
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 this]
    simp
  · exact absurd ((hε i).symm.trans h) (by decide)
  · obtain ⟨s, hs, e⟩ := M.map.ge x.2
    exact ⟨ν ⟨s, hs⟩, (hq _).trans (Subtype.ext e)⟩
  · obtain ⟨s, hs⟩ : ∃ s : M.C.Ω ≃ₐ[M.C.F] M.C.Ω, ∀ x, e x = s x :=
      ⟨.ofRingEquiv (f := e) fun x => he x x.2, fun _ => rfl⟩
    refine ⟨M.f s, onto.forall.2 fun t x' hx => ?_⟩
    obtain rfl : x' = ν (MulAut.conjNormal s t) :=
      Subtype.ext (hx.symm.trans (h.conj (P.toLine t) (P.toLine _) (by simp [hs])))
    rw [hq, hq]
    exact Subtype.ext (by simp)

end MainClauses.AnabelianReciprocity.Tower.Example.DoubleCover
