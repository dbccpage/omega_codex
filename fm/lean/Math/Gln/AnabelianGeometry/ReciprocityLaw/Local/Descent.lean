import Gln.AnabelianGeometry.ReciprocityLaw.Local.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlace
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.CanonicalGeneratorsModels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
open Weights.CurvePlace Layers.Places
open Layers.Riemann (image_closure_zpowers)
open scoped Pointwise

namespace Descent

def decomposition (M : Type) {Ω : Type} [Field M] [Field Ω] [Algebra M Ω] (V : ValuationSubring Ω) :
    Set (Ω ≃ₐ[M] Ω) := {δ | ∀ z, z ∈ V ↔ δ z ∈ V}

section geometric
variable {κ M : Type} [Field κ] [Field M] [Algebra κ M]

theorem isPlace_of_comap {P : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ M} {V : ValuationSubring (AlgebraicClosure M)}
    (h : V.comap (algebraMap M _) = P.1) : V ≠ ⊤ ∧ ∀ c, algebraMap κ _ c ∈ V := by
  refine ⟨?_, fun c => h.ge (P.2.1 c)⟩
  rintro rfl
  exact P.2.2 h.symm

theorem inAll_iff (S : Finset (AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ M)) (γ : GaloisGroup M) :
    AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.InAll S γ ↔ ∀ U : Subgroup (GaloisGroup M), U.Normal → IsOpen (U : Set (GaloisGroup M)) →
      (∀ V : ValuationSubring (AlgebraicClosure M), (V ≠ ⊤ ∧ ∀ c, algebraMap κ _ c ∈ V) →
        (¬ ∃ P ∈ S, V.comap (algebraMap M _) = P.1) → decomposition M V ⊆ U) → γ ∈ U := by
  refine forall₃_congr fun U _ _ => imp_congr_left ⟨fun h V hV hS δ hδ => ?_, ?_⟩
  · exact h ⟨V.comap (algebraMap M _), hV.2,
      fun e => hV.1 (valuationSubring_eq_top M fun m => e.ge (ValuationSubring.mem_top m))⟩
      V δ (fun hP => hS ⟨_, hP, rfl⟩) ⟨rfl, hδ⟩
  · rintro h P V δ hP ⟨e, hδ⟩
    refine h V (isPlace_of_comap e) ?_ hδ
    rintro ⟨Q, hQ, e'⟩
    obtain rfl : P = Q := Subtype.ext (e.symm.trans e')
    exact hP hQ

variable [CharZero κ] [IsAlgClosed κ] [Algebra (RatFunc κ) M] [FiniteDimensional (RatFunc κ) M]
  [IsScalarTower κ (RatFunc κ) M]

theorem exists_decomposition_eq {ε : ℕ+ → κ} (hε : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.IsCompatiblePrimitiveRootSystem₃ ε) {P : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ M}
    {γ : GaloisGroup M} (h : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.NuA ε P γ) :
    ∃ O : ValuationSubring (AlgebraicClosure M), O.comap (algebraMap M _) = P.1 ∧
      ∀ d : GaloisGroup M, decomposition M (d • O) = procyclicClosure (d * γ * d⁻¹) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap κ M).injective
  obtain ⟨O, hO, hγ⟩ := h
  let H : Subgroup (GaloisGroup M) :=
    { carrier := decomposition M O
      one_mem' := fun _ => Iff.rfl
      mul_mem' := fun ha hb z => (hb z).trans (ha _)
      inv_mem' := fun {a} ha z => by
        refine Iff.trans ?_ (ha _).symm
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] }
  have hle : procyclicClosure γ ≤ H := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hO.2)
    (isClosed_setOf_forall_apply fun x y => x ∈ O ↔ y ∈ O)
  have e : decomposition M O = procyclicClosure γ :=
    Set.Subset.antisymm (fun _ hδ => AbsoluteGrothendieck.ProLQuotientsDensityOne.RestrictionField.qc_gen hε hO hγ hδ) hle
  refine ⟨O, hO.1, fun d => ?_⟩
  refine (Layers.Riemann.image_decomposition (O := O) d fun z => ?_).symm.trans
    ((congrArg (d.autCongr '' ·) e).trans (image_closure_zpowers (MulAut.conj d).toMonoidHom
      (IsTopologicalGroup.continuous_conj d) γ))
  rw [mem_smul_iff, d.symm_apply_apply]

end geometric

section datum
variable {k κ M Ω E : Type} [Field k] [Field κ] [Field M] [Field Ω] [Algebra k κ] [Algebra κ M]
  [Algebra M Ω] [Algebra κ Ω] [Algebra k Ω] [Group E] [TopologicalSpace E] [IsScalarTower k κ Ω]
  [IsScalarTower κ M Ω] [IsTopologicalGroup E] [CompactSpace E] [Algebra.IsAlgebraic M Ω]
  [CharZero k] [IsAlgClosed Ω] [IsAlgClosed κ] [Algebra.IsAlgebraic k κ] (D : DescentDatum k κ M Ω E)

abbrev punctured {T : Set (ValuationSubring D.field)} (hT : T.Finite) : FieldCurve k :=
  { D.curve with cusps := T, finite := hT }

theorem inertia_eq {V : ValuationSubring Ω} (hV : V ≠ ⊤ ∧ ∀ c, algebraMap κ Ω c ∈ V) :
    D.curve.inertia V = D.inclusion '' decomposition M V := by
  refine Set.Subset.antisymm (fun s hs => ?_) ?_
  · obtain ⟨γ, rfl⟩ := (D.mem_geometric s).1
      (D.curve.inertia_subset_geometric ((D.mem_places V).2 hV) hs)
    refine ⟨γ, fun z => ?_, rfl⟩
    have e := ValuationSubring.smul_mem_pointwise_smul_iff (g := D.inclusion γ) (S := V) (x := z)
    rw [D.curve.smul_eq_of_mem_inertia hs] at e
    exact e.symm
  · rintro _ ⟨δ, hδ, rfl⟩ x
    exact valuation_sub_lt_one D.trdeg hV.1 hV.2 (δ.restrictScalars κ) hδ

theorem comap_eq_iff [IsGalois M Ω] {O : ValuationSubring Ω}
    (h : ∀ e m, algebraMap M Ω m ∈ O ↔ (D.act e (algebraMap M _ m) : Ω) ∈ O)
    (V : ValuationSubring Ω) : O.comap (algebraMap D.field Ω) = V.comap (algebraMap D.field Ω) ↔
      V.comap (algebraMap M Ω) = O.comap (algebraMap M Ω) := by
  refine ⟨fun hV => ?_, fun hV => ?_⟩
  · obtain ⟨s, rfl⟩ := D.curve.exists_smul_eq hV
    ext m
    have hm := h (D.hom s.symm) m
    rw [D.act_hom] at hm
    exact (mem_smul_iff s O _).trans hm.symm
  · obtain ⟨γ, rfl⟩ := exists_smul_eq_of_comap_eq hV.symm rfl
    exact (comap_smul_eq (D.inclusion γ) O).symm

theorem ker_hom [T2Space E] {T : Set (ValuationSubring D.field)} (hT : T.Finite)
    (h : ∀ γ, D.restrict γ = 1 ↔ ∀ U : Subgroup (Ω ≃ₐ[M] Ω), U.Normal → IsOpen (U : Set (Ω ≃ₐ[M] Ω)) →
      (∀ V : ValuationSubring Ω, (V ≠ ⊤ ∧ ∀ c, algebraMap κ Ω c ∈ V) →
        V.comap (algebraMap D.field Ω) ∉ T → decomposition M V ⊆ U) → γ ∈ U) :
    D.hom.ker = (punctured D hT).kernel := by
  have : IsAlgClosure D.field Ω := ⟨inferInstance, inferInstance⟩
  refine le_antisymm (fun s hs => ?_) (Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 ?_) (isClosed_singleton.preimage D.continuous_hom))
  · rw [MonoidHom.mem_ker] at hs
    obtain ⟨γ, rfl⟩ : ∃ γ, D.inclusion γ = s := ⟨.ofRingEquiv (f := s.toRingEquiv) fun m =>
      (D.act_hom s (algebraMap M _ m)).symm.trans (by rw [hs, map_one]; rfl), rfl⟩
    have hc : Continuous D.inclusion := continuous_of_isOpen_preimage _
      (fun z : Ω => MulAction.stabilizer _ z) stabilizer_isOpen_of_isIntegral
      (fun _ h => AlgEquiv.ext h) (stabilizer_isOpen_of_isIntegral (K := M))
    have := (punctured D hT).normal_kernel
    refine mem_of_forall_open_normal (punctured D hT).kernel (Subgroup.isClosed_topologicalClosure _)
      fun U hn ho hU => ?_
    refine (h γ).1 (D.hom_inclusion γ ▸ hs) (U.comap D.inclusion) (hn.comap _) (ho.preimage hc)
      fun V hV hVT δ hδ => hU (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ?_))
    exact ⟨V, (D.mem_places V).2 hV, hVT, (inertia_eq D hV).ge ⟨δ, hδ, rfl⟩⟩
  · rintro s ⟨V, hV, hVT, hs⟩
    replace hV := (D.mem_places V).1 hV
    obtain ⟨γ, hγ, rfl⟩ := (inertia_eq D hV).le hs
    exact (D.hom_inclusion γ).trans ((h γ).2 fun U _ _ hU => hU V hV hVT hγ)

end datum

theorem nonempty_model {L κ M E : Type} [Field L] [CharZero L] [Field κ] [IsAlgClosed κ] [Field M]
    [Algebra L κ] [Algebra.IsAlgebraic L κ] [Algebra κ M] [Algebra L M] [IsScalarTower L κ M]
    [Algebra (RatFunc κ) M] [FiniteDimensional (RatFunc κ) M] [IsScalarTower κ (RatFunc κ) M] [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {Y : Extension L}
    (D : DescentDatum L κ M (AlgebraicClosure M) E) (θ : AlgebraicClosure L →ₐ[L] κ) (j : E ≃ₜ* Y.E)
    (hθ : ∀ e z, θ (Y.proj (j e) z) = D.proj e (θ z)) (ρ : GaloisGroup M →* Y.E) (hc : Continuous ρ)
    (hρ : ∀ δ, j (D.restrict δ) = ρ δ) (hΔ : ρ.range = Y.Δ) {n : ℕ}
    {b : Fin n → AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ M} {S : Finset (AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ M)}
    (hS : ∀ P, P ∈ S ↔ ∃ i, b i = P) (hker : ∀ δ, D.restrict δ = 1 ↔ AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.InAll S δ)
    (hb : ∀ e m, ∃ m', D.act e (algebraMap M _ m) = algebraMap M _ m' ∧
      ∀ i, m ∈ (b i).1 ↔ m' ∈ (b i).1)
    {ε : ℕ+ → κ} (hε : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.IsCompatiblePrimitiveRootSystem₃ ε) {γ : Fin n → GaloisGroup M}
    (hγ : ∀ i, AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.NuA ε (b i) (γ i))
    (hY : ∀ I, I ∈ Y.cuspGroups ↔ ∃ i d, I = procyclicClosure (ρ (d * γ i * d⁻¹))) :
    Nonempty (Y.Model L) := by
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap L κ).injective
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap κ M).injective
  choose O hO hdec using fun i => exists_decomposition_eq hε (hγ i)
  obtain ⟨T, hfin, hT⟩ : ∃ T : Set (ValuationSubring D.field), T.Finite ∧
      ∀ V : ValuationSubring (AlgebraicClosure M),
        V.comap (algebraMap D.field _) ∈ T ↔ ∃ i, V.comap (algebraMap M _) = (b i).1 := by
    refine ⟨_, Set.finite_range fun i => (O i).comap (algebraMap D.field _),
      fun V => exists_congr fun i => ?_⟩
    rw [← hO]
    refine comap_eq_iff D (fun e m => ?_) V
    obtain ⟨m', hm, h⟩ := hb e m
    rw [hm]
    have hi := h i
    rwa [← hO] at hi
  have hk := ker_hom D hfin fun δ => by
    simp only [hker, inAll_iff, hT, hS, exists_exists_eq_and]
  let f : (AlgebraicClosure M ≃ₐ[D.field] AlgebraicClosure M) →* Y.E :=
    j.toMulEquiv.toMonoidHom.comp D.hom
  have hf (δ) : f (D.inclusion δ) = ρ δ := (congrArg j (D.hom_inclusion δ)).trans (hρ δ)
  have hover (i) (d : GaloisGroup M) := (comap_smul_eq d (O i)).trans (hO i)
  have hI (i) (d : GaloisGroup M) :
      f '' D.curve.inertia (d • O i) = procyclicClosure (ρ (d * γ i * d⁻¹)) := by
    rw [inertia_eq D (isPlace_of_comap (hover i d)), Set.image_image, hdec]
    exact (Set.image_congr' hf).trans (image_closure_zpowers ρ hc _)
  refine ⟨⟨punctured D hfin, (algebraMap κ (AlgebraicClosure M)).comp θ.toRingHom, fun x => ?_, f,
    j.continuous.comp D.continuous_hom, fun s y => ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_, ?_⟩⟩
  · exact ((IsScalarTower.toAlgHom L κ (AlgebraicClosure M)).comp θ).commutes x
  · exact (congrArg (algebraMap κ (AlgebraicClosure M)) (hθ _ y)).trans (D.proj_hom s _)
  · exact fun s h => hk.le (j.toMulEquiv.map_eq_one_iff.1 h.1)
  · exact le_inf (fun s h => j.toMulEquiv.map_eq_one_iff.2 (hk.ge h))
      (punctured D hfin).kernel_le_geometric
  · rintro _ ⟨s, h, rfl⟩
    obtain ⟨δ, rfl⟩ := (D.mem_geometric s).1 h
    exact hΔ.le ⟨δ, (hf δ).symm⟩
  · intro y hy
    obtain ⟨δ, rfl⟩ := hΔ.ge hy
    exact ⟨D.inclusion δ, (D.mem_geometric _).2 ⟨δ, rfl⟩, hf δ⟩
  · refine Set.ext fun I => (hY I).trans ⟨?_, ?_⟩
    · rintro ⟨i, d, rfl⟩
      exact ⟨d • O i, (D.mem_places _).2 (isPlace_of_comap (hover i d)), (hT _).2 ⟨i, hover i d⟩,
        (hI i d).symm⟩
    · rintro ⟨V, -, hV, h⟩
      obtain ⟨i, hi⟩ := (hT V).1 hV
      obtain ⟨d, rfl⟩ := exists_smul_eq_of_comap_eq (hO i) hi
      exact ⟨i, d, SetLike.coe_injective (h.trans (hI i d))⟩

end Descent

theorem curveDescends (p : ℕ) [Fact p.Prime] : CurveDescends p := by
  intro L _ Y Γ F E _ _ _ _ _ _ _ _ _ _ _ _ ι π g n x m h
  obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ,
    ⟨-, -, hS, hc, hρ, hunr, ha, hinj, hopen, hΦρ, hΦa, hΦ, hε, hx⟩, -, hfull⟩ := h
  let _ : Algebra L (PadicAlgCl p) := (m.θ.toRingHom.comp (algebraMap L _)).toAlgebra
  let θ : AlgebraicClosure L ≃ₐ[L] PadicAlgCl p := .ofRingEquiv (f := m.θ) fun _ => rfl
  have : Algebra.IsAlgebraic L (PadicAlgCl p) := θ.isAlgebraic
  have : CharZero L := (algebraMap L (PadicAlgCl p)).charZero
  let _ : Algebra L M := ((algebraMap (PadicAlgCl p) M).comp (algebraMap L _)).toAlgebra
  have : IsScalarTower L (PadicAlgCl p) M := .of_algebraMap_eq' rfl
  have hr (e c) : θ.autCongr (Y.proj (m.j e)) c = (π e).1 c :=
    (m.apply e _).trans (congrArg (π e).1 (θ.apply_symm_apply c))
  have hgeom (e) : (∀ c, θ.autCongr (Y.proj (m.j e)) c = c) ↔ ∃ δ, ι (ρ δ) = e := by
    rw [← hρ.exists (p := fun d => ι d = e), ← MonoidHom.mem_range, m.range]
    simp only [hr]
    exact ⟨fun h => Subtype.ext (AlgEquiv.ext h), fun h c => by rw [MonoidHom.mem_ker.1 h]; rfl⟩
  let D : DescentDatum L (PadicAlgCl p) M (AlgebraicClosure M) E :=
    { fg := fg_top_of_ratFunc _ M
      trdeg := trdeg_algebraicClosure _ M
      N := AbsoluteGrothendieck.CrossedProductExtension.Fx ρ
      act := Φ
      injective := hinj
      isOpen := hopen
      exists_act := fun T hT => hΦ T fun z hz => hT _ fun e => by rw [hΦa, hz]
      proj := fun e => θ.autCongr (Y.proj (m.j e))
      surjective := θ.autCongr.surjective.comp (Y.surjective.comp m.j.surjective)
      act_constant := fun e c z hz => by
        obtain rfl : z = algebraMap M _ (algebraMap _ M c) := Subtype.ext hz
        rw [hΦa, (ha _).1, hr]
        rfl
      restrict := fun δ => ι (ρ δ)
      act_restrict := hΦρ
      exists_restrict := fun e => (hgeom e).1 }
  choose γ hγ hconj using hx
  refine Descent.nonempty_model D θ.toAlgHom m.j (fun e z => (m.apply e z).trans (hr e _).symm)
    (m.j.toMulEquiv.toMonoidHom.comp (ι.comp ρ)) (m.j.continuous.comp (m.continuous_ι.comp hc))
    (fun _ => rfl) ?_ hS (fun δ => (map_eq_one_iff ι m.injective).trans ⟨hfull trivial δ, hunr δ⟩)
    (fun e z => ⟨_, hΦa e z, fun i => (ha _).2 i z⟩) hε hγ fun I => ?_
  · refine Subgroup.ext (m.j.surjective.forall.2 fun e => ?_)
    refine (exists_congr fun δ => m.j.injective.eq_iff).trans ((hgeom e).symm.trans ?_)
    exact (AlgEquiv.ext_iff (g := 1)).symm.trans θ.autCongr.map_eq_one_iff
  · rw [m.cuspGroups]
    refine exists_congr fun i => ?_
    obtain ⟨u, hu⟩ := isConj_iff.1 (hconj i)
    refine ((mul_right_surjective u⁻¹).comp hρ).exists.trans (exists_congr fun d => ?_)
    have e : ρ d * u⁻¹ * x i * (ρ d * u⁻¹)⁻¹ = ρ (d * γ i * d⁻¹) := by
      rw [← hu, map_mul, map_mul, map_inv]
      group
    exact (congrArg (fun y => I = procyclicClosure (m.j (ι y))) e).to_iff

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
