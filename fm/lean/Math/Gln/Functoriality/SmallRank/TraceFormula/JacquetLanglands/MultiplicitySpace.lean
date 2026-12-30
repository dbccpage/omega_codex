import Gln.Functoriality.SmallRank.AutomorphicForms.FiniteMultiplicity.ShellOperatorMatrix
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.Lemmas
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.ApproximateIdentities
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.FixedVectorProjections
section
open scoped Topology InnerProductSpace
open MeasureTheory Filter
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
open LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction SimpleTraceFormula.Sep
section
variable {H G G' : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G'] (e : H ≃ₜ* G × G')
  (X : URep G) (π : UnitaryContinuousRep H)
def RR : Representation ℂ G' (BoundedIntertwiners X π (j1 e)) where
  toFun b := MultiplicitySpaceRep e X π b
  map_one' := LinearMap.ext fun T => Subtype.ext (ContinuousLinearMap.ext fun u => by
    show π.ρ (j2 e 1) _ = _
    rw [map_one, π.one]; rfl)
  map_mul' a b := LinearMap.ext fun T => Subtype.ext (ContinuousLinearMap.ext fun u => by
    show π.ρ (j2 e (a * b)) _ = _
    rw [map_mul, π.mul]; rfl)
theorem multiplicitySpaceRep_apply (b T u) : (RR e X π b T).1 u = π.ρ (j2 e b) (T.1 u) := rfl
theorem eventually_RR_eq_one (lg : HasCompactOpenSubgroupBasis G') [h : FiniteDimensional ℂ (BoundedIntertwiners X π (j1 e))] : ∀ᶠ x in 𝓝 1, RR e X π x = 1 :=
  by
  obtain ⟨u, u0⟩ := @exists_ne _ X.nontriv 0
  let ι : BoundedIntertwiners X π (j1 e) →ₗ[ℂ] π.E := ⟨⟨fun T => T.1 u, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have inj : Function.Injective ι := (injective_iff_map_eq_zero _).2 fun T z => Subtype.ext (hom_zero T.2 u0 z)
  let b := Module.finBasis ℂ (BoundedIntertwiners X π (j1 e))
  have : ∀ᶠ x in 𝓝 1, ∀ k, (π.comp (j2 e) (j2_cont e)).ρ x (ι (b k)) = ι (b k) := eventually_all.2 fun k =>
    GlobalFlathSymplectic.nss lg _ univ_mem (Submodule.finiteDimensional_of_le (S₂ := LinearMap.range ι) (Submodule.span_le.2 (by
      rintro _ ⟨x, -, rfl⟩; exact ⟨RR e X π x (b k), rfl⟩)))
  exact this.mono fun x hx => b.ext fun k => inj (hx k)
variable {π} {Z : Submodule ℂ π.E}
def pZ (j : G →* H) (h : π.IsClosedInvariant Z) : Module.End ℂ (BoundedIntertwiners X π j) :=
  haveI := h.hop
  { toFun := fun T => ⟨Z.starProjection ∘L T.1, fun g u => by
      show Z.starProjection (T.1 _) = π.ρ _ (Z.starProjection _)
      rw [T.2, h.proj]; rfl⟩
    map_add' := fun _ _ => Subtype.ext (ContinuousLinearMap.comp_add _ _ _)
    map_smul' := fun _ _ => Subtype.ext (ContinuousLinearMap.comp_smul _ _ _) }
theorem pZ_apply_mem {j : G →* H} (h : π.IsClosedInvariant Z) (T u) : (pZ X j h T).1 u ∈ Z :=
  haveI := h.hop
  Z.starProjection_apply_mem _
theorem pZ_idempotent {j : G →* H} (h : π.IsClosedInvariant Z) (T) : pZ X j h (pZ X j h T) = pZ X j h T :=
  haveI := h.hop
  Subtype.ext (ContinuousLinearMap.ext fun u => Submodule.starProjection_eq_self_iff.2 (pZ_apply_mem X h T u))
theorem pZ_mul_RR_comm (h : π.IsClosedInvariant Z) (b) : pZ X (j1 e) h * RR e X π b = RR e X π b * pZ X (j1 e) h :=
  haveI := h.hop
  LinearMap.ext fun _ => Subtype.ext (ContinuousLinearMap.ext fun _ => h.proj _ _)
theorem exZ (dc : π.Disc) {j : G →* H} {T : BoundedIntertwiners X π j} (T0 : T ≠ 0) : ∃ Z, ∃ h : π.IrrSub Z, pZ X j h.1 T ≠ 0 := by
  obtain ⟨u, u0⟩ := DFunLike.ne_iff.1 fun z : T.1 = 0 => T0 (Subtype.ext z)
  obtain ⟨Z, le, h⟩ := dc.gelfandGraevPiatetskiShapiro_irreducible_le_of_discrete (π.cyc_ci (T.1 u)) fun z => u0 (z.le (π.mem_cyc _))
  refine ⟨Z, h, fun z => h.2.1 (eq_bot_iff.2 fun x hx => (inner_self_eq_zero (𝕜 := ℂ)).1 ?_)⟩
  have := h.1.hop
  exact UnitaryContinuousRep.cyc_le h.1.orth ((Submodule.starProjection_apply_eq_zero_iff _).1
    (DFunLike.congr_fun (congrArg Subtype.val z) u)) (le hx) x hx
theorem occurs_of_projection_ne_zero {j : G →* H} (h : π.IsClosedInvariant Z) {T} (n : pZ X j h T ≠ 0) : Has X π j Z :=
  ⟨_, (pZ X j h T).2, fun z => n (Subtype.ext z), pZ_apply_mem X h T⟩
theorem adj_hom {j : G →* H} {T} (h : T ∈ BoundedIntertwiners X π j) (g v) : adjoint T (π.ρ (j g) v) = X.ρ g (adjoint T v) :=
  ext_inner_left ℂ fun u => by
    have a1 := (ur X).adj g⁻¹ u (adjoint T v)
    have a2 := π.adj (j g⁻¹) (T u) v
    rw [inv_inv] at a1
    rw [map_inv, inv_inv, ← map_inv] at a2
    rw [ContinuousLinearMap.adjoint_inner_right, ← a2]
    refine .trans ?_ a1
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (⟪·, v⟫_ℂ) (h g⁻¹ u).symm
variable {e X} (dc : π.Disc) (hZ : π.IrrSub Z) (a : Has X π (j1 e) Z)
include dc hZ a
theorem on_iso {W : Submodule ℂ π.E} (c : IsClosed (W : Set π.E)) (h : ∀ T ∈ BoundedIntertwiners X π (j1 e), ∀ u, T u ∈ W) : Z ≤ W :=
  ((res H G G' _ _ (generates_factorInclusions e) π dc Z hZ X).1 a).trans (iso_le X c fun T u => h T.1 T.2 u)
theorem ex_T {x} (hx : x ∈ Z) (x0 : x ≠ 0) : ∃ T ∈ BoundedIntertwiners X π (j1 e), ∃ u, ⟪x, T u⟫_ℂ ≠ 0 := by
  by_contra! h
  exact x0 (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1
    (on_iso dc hZ a (W := (ℂ ∙ x)ᗮ) (Submodule.isClosed_orthogonal _)
      (fun T m u => Submodule.mem_orthogonal_singleton_iff_inner_right.2 (h T m u)) hx)))
theorem has_tr {G₁ H' : Type} [Group G₁] [TopologicalSpace G₁] [Group H'] [TopologicalSpace H'] {i : G₁ →* G}
    {j : G₁ →* H} (ij : ∀ g, j g = j1 e (i g)) {X₁ : URep G₁} (b : Has X₁ π j Z) {π' : UnitaryContinuousRep H'} {j' : G →* H'}
    {Z' : Submodule ℂ π'.E} (c : Has X π' j' Z') {k : G₁ →* H'} (ik : ∀ g, k g = j' (i g)) : Has X₁ π' k Z' := by
  obtain ⟨T₁, m₁, n₁, z₁⟩ := b
  obtain ⟨T', m', n', z'⟩ := c
  obtain ⟨u, u0⟩ := DFunLike.ne_iff.1 n₁
  obtain ⟨T, m, v, h⟩ := ex_T dc hZ a (z₁ u) u0
  refine ⟨T' ∘L adjoint T ∘L T₁, fun g y => ?_, fun z => n' (hom_zero m' (a := adjoint T (T₁ u)) (fun k => h ?_)
    (DFunLike.congr_fun z u)), fun y => z' _⟩
  · simp only [ContinuousLinearMap.comp_apply]
    rw [m₁, ij, adj_hom X m, m', ik]
  · rw [← ContinuousLinearMap.adjoint_inner_left, k, inner_zero_left]
theorem toM [FiniteDimensional ℂ (BoundedIntertwiners X π (j1 e))] {Y : Type} [AddCommGroup Y] [Module ℂ Y] (φ : Y →ₗ[ℂ] π.E)
    (φ0 : φ ≠ 0) (iZ : ∀ y, φ y ∈ Z) : ∃ ψ : Y →ₗ[ℂ] BoundedIntertwiners X π (j1 e), pZ X _ hZ.1 ∘ₗ ψ ≠ 0 ∧
      ∀ b y y', φ y' = π.ρ (j2 e b) (φ y) → ψ y' = RR e X π b (ψ y) := by
  obtain ⟨y, y0⟩ := DFunLike.ne_iff.1 φ0
  obtain ⟨T, m, u, h⟩ := ex_T dc hZ a (iZ y) y0
  have u0 : u ≠ 0 := fun z => h (by simp [z])
  let ι : BoundedIntertwiners X π (j1 e) →ₗ[ℂ] π.E := ⟨⟨fun T => T.1 u, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have inj : Function.Injective ι := (injective_iff_map_eq_zero _).2 fun T z => Subtype.ext (hom_zero T.2 u0 z)
  have ci : (π.comp (j2 e) (j2_cont e)).IsClosedInvariant (LinearMap.range ι) := ⟨Submodule.closed_of_finiteDimensional _, by
    rintro g _ ⟨T, rfl⟩; exact ⟨RR e X π g T, rfl⟩⟩
  have := ci.hop
  have := hZ.1.hop
  let q := (LinearEquiv.ofInjective ι inj).symm.toLinearMap ∘ₗ (LinearMap.range ι).orthogonalProjectionOnto.toLinearMap
  have hq : ∀ x, ι (q x) = (LinearMap.range ι).starProjection x := fun x =>
    congrArg Subtype.val ((LinearEquiv.ofInjective ι inj).apply_symm_apply _)
  refine ⟨q ∘ₗ φ, fun z => h ?_, fun b y y' k => inj ?_⟩
  · have z1 : Z.starProjection (ι (q (φ y))) = 0 := congrArg (fun T => T.1 u) (DFunLike.congr_fun z y)
    have z2 := (Submodule.starProjection_apply_eq_zero_iff _).1 z1 _ (iZ y)
    have z3 := (LinearMap.range ι).sub_starProjection_mem_orthogonal (φ y)
    rw [hq] at z2
    have z4 := z3 _ ((LinearMap.range ι).starProjection_apply_mem (φ y))
    rw [inner_sub_right, inner_eq_zero_symm.1 z2, zero_sub, neg_eq_zero, inner_self_eq_zero] at z4
    rw [z4, sub_zero] at z3
    exact inner_eq_zero_symm.1 (z3 _ ⟨⟨T, m⟩, rfl⟩)
  · show ι (q _) = π.ρ _ (ι (q _))
    rw [hq, hq, k]; exact ci.proj b _
omit dc hZ a
theorem exists_ultrafilter_central_scalar_tendsto (X : URep G) {α : Type} (l : Filter α) [l.NeBot] (a : α → G) (h : ∀ i g, a i * g = g * a i) :
    ∃ (c : ℂ) (U : Ultrafilter α) (s : α → ℂ), U ≤ l ∧ Tendsto s U (𝓝 c) ∧ ∀ i u, X.ρ (a i)⁻¹ u = s i • u := by
  choose s hs using fun i => WhittakerFunctionals.schur_op X ((ur X).L (a i)⁻¹) fun g x => by
    show X.ρ _ (X.ρ _ _) = X.ρ _ (X.ρ _ _)
    rw [← (ur X).mul, ← (ur X).mul, (Commute.inv_left (h i g)).eq]
  obtain ⟨u, u0⟩ := @exists_ne _ X.nontriv 0
  obtain ⟨c, -, k⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds' ((Ultrafilter.of l).map s)
    (mem_map.2 (univ_mem' fun i => by
      have := (X.ρ (a i)⁻¹).norm_map u
      rw [show X.ρ (a i)⁻¹ u = _ from hs i u, norm_smul] at this
      simpa [u0] using this))
  exact ⟨c, Ultrafilter.of l, s, Ultrafilter.of_le l, k, hs⟩
theorem central_limit_acts_by_scalar {α : Type} {U : Filter α} [U.NeBot] {γ : α → H} {s : α → ℂ} {c : ℂ} {z : G'} (hs : Tendsto s U (𝓝 c))
    (h : ∀ i u, X.ρ (e (γ i)).1⁻¹ u = s i • u) (t : ∀ i v, π.ρ (γ i) v = v) (hz : Tendsto (fun i => (e (γ i)).2) U (𝓝 z))
    {T} (m : T ∈ BoundedIntertwiners X π (j1 e)) (u) : π.ρ (j2 e z) (T u) = c • T u := by
  refine tendsto_nhds_unique ((((π.cont (T u)).comp (j2_cont e)).tendsto z).comp hz)
    ((hs.smul_const (T u)).congr fun i => ?_)
  have : j2 e (e (γ i)).2 = γ i * j1 e (e (γ i)).1⁻¹ := e.injective (by simp [e_j1, e_j2, Prod.ext_iff])
  simp only [Function.comp, this, π.mul, t, ← map_smul, ← h, m _ u]
theorem spread {Γ : Subgroup H} {P : Set G} (hP : ∀ a ∈ P, ∀ g, g⁻¹ * a⁻¹ * g ∈ P) {O : Set G'}
    (hO : ∀ a ∈ O, ∀ g, g * a * g⁻¹ ∈ O) (cl : O ⊆ closure {s | ∃ γ ∈ Γ, (e γ).1 ∈ P ∧ (e γ).2 = s}) {f : H → ℂ}
    (c : Continuous f) (l : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (r : ∀ a ∈ P, ∀ g, f (g * j1 e a) = f g) :
    ∀ s ∈ O, ∀ g, f (g * j2 e s) = f g := fun s hs g => by
  have : g * j2 e s = j2 e ((e g).2 * s * (e g).2⁻¹) * g := e.injective (by simp [e_j2, Prod.ext_iff])
  rw [this]
  refine closure_minimal (t := {s | f (j2 e s * g) = f g}) ?_
    (isClosed_eq (c.comp ((j2_cont e).mul continuous_const)) continuous_const) (cl (hO s hs _))
  rintro _ ⟨γ, m, p, rfl⟩
  have : j2 e (e γ).2 * g = γ * g * j1 e ((e (γ * g)).1⁻¹ * (e γ).1⁻¹ * (e (γ * g)).1) :=
    e.injective (by simp [e_j1, e_j2, Prod.ext_iff, mul_assoc])
  show f _ = _
  rw [this, r _ (hP _ p _), l _ m]
theorem fl (lg : HasCompactOpenSubgroupBasis G') : Fl (j1 e) (j2 e) := ⟨generates_factorInclusions e, lg, fun J o =>
  mem_of_superset ((o.preimage e.continuous.snd).mem_nhds (by simp)) fun h m =>
    ⟨(e h).1, (e h).2, m, by rw [j_mul]; simp⟩⟩
end
section md
open EisensteinContinuation.N UnitaryTraceComparison.CommonComponents
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [IsTwoSidedHaarMeasure μ] {D : Set H} {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
  (hD : IsFundamentalDomain Γ D μ) (h : CuspRep Γ 𝒩 μ D σ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite)
def jσ : σ →ₗ[ℂ] (LC 𝒩 hD).E := jH (cuspidalL2Space_closed_invariant hD) ∘ₗ Submodule.inclusion fun _ a => h.1.1 a
theorem jσ_mem (φ) : jσ hD h φ ∈ fwd (cuspidalL2Space_closed_invariant hD) σ := (CuspidalSpectrum.mem_fwd hD h.1 ⟨φ.1, h.1.1 φ.2⟩).2 φ.2
def modelOfIrreducibleSub {nrm} (π : UnitaryContinuousRep H) {Z} (hZ : π.IrrSub Z) (ca : CompactApproximateIdentity π μ) (j : σ →ₗ[ℂ] π.E) (m : ∀ φ, j φ ∈ Z)
    (r : H → σ →ₗ[ℂ] σ) (r1 : ∀ g φ, (r g φ).1 = SymplecticTransfer.rt g φ.1) (inj : Function.Injective j)
    (eqv : ∀ g φ, π.ρ g (j φ) = j (r g φ)) (nm : ∀ φ : σ, nrm φ.1 = ‖j φ‖ₑ)
    (sm : ∀ W ≤ Z, IsClosed (W : Set π.E) → ∀ U ∈ nhds (1 : H), ∀ w, (∀ g ∈ U, π.ρ g w ∈ W) → w ≠ 0 →
      ∃ φ, j φ ∈ W ∧ φ ≠ 0) : L2ClosureModel σ nrm where
  π := hZ.irreducibleSubrep
  j := j.codRestrict _ m
  rt := r
  rightTranslateVal := r1
  inj _ _ k := inj (congrArg Subtype.val k)
  eqv g φ := Subtype.ext (eqv g φ)
  nm := nm
  sm W c U hU w k w0 := by
    obtain ⟨φ, ⟨y, m, q⟩, φ0⟩ := sm (W.map Z.subtype) (Z.map_subtype_le W)
      (hZ.1.1.isClosedEmbedding_subtypeVal.isClosedMap _ c) U hU w.1 (fun g hg => ⟨_, k g hg, rfl⟩)
      fun z => w0 (Subtype.ext z)
    exact ⟨φ, (Subtype.ext q : y = j.codRestrict _ ‹∀ φ, j φ ∈ Z› φ) ▸ m, φ0⟩
  fl G1 G2 _ _ _ _ _ j1 j2 f := by
    have ca' := CuspidalSpectrum.compactApproximateIdentity_sub ca hZ.1
    obtain ⟨E, k⟩ := (unitaryFlathProperty_holds G1 G2 j1 j2 f hZ.irreducibleSubrep μ ca').1
    obtain ⟨_, p⟩ := flath_of f.toGen2 f.lg _ E k (admissible_JRep f ca' E)
    exact ⟨E, k, p.adm, p.irr⟩
def md (ca : CompactApproximateIdentity (LC 𝒩 hD) μ) : L2ClosureModel σ fun f => eLpNorm f 2 (μ.restrict D) :=
  modelOfIrreducibleSub (LC 𝒩 hD) (CuspidalSpectrum.fwd_irr hD h hΓ) ca (jσ hD h) (jσ_mem hD h) (rtL h.1) (fun _ _ => rfl)
    (fun _ _ k => Submodule.inclusion_injective _ (hilbertEmbedding_injective (cuspidalL2Space_closed_invariant hD) hD (by exact k))) (fun g φ => π0_j (cuspidalL2Space_closed_invariant hD) hD g ⟨φ.1, h.1.1 φ.2⟩)
    (fun φ => by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_toReal (MeasureTheory.MemLp.eLpNorm_ne_top (h.1.1 φ.2).2.2.1)).symm.trans
        (congrArg _ (norm_hilbertEmbedding (cuspidalL2Space_closed_invariant hD) ⟨φ.1, h.1.1 φ.2⟩).symm))
    fun W le c U hU w k w0 => by
      obtain ⟨φ, m, φ0⟩ := UnitaryTraceComparison.Spec.exists_smooth_vector_mem_ne_zero (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) hD hΓ c hU k w0
      exact ⟨⟨φ.1, (CuspidalSpectrum.mem_fwd hD h.1 φ).1 (le m)⟩, m, fun z => φ0 (Subtype.ext (Subtype.ext_iff.1 z :))⟩
variable {G1 G2 : Type} [Group G1] [TopologicalSpace G1] [Group G2] [TopologicalSpace G2] [IsTopologicalGroup G2]
  {k1 : G1 →* H} {k2 : G2 →* H} (f : Fl k1 k2) {X : URep G1}
omit [MeasurableSpace H] [LG H] in
include f in
theorem occ_of_model_of_hom_ne_zero {nrm} (M : L2ClosureModel σ nrm) {T} (m : T ∈ BoundedIntertwiners X (ur M.π) k1) (T0 : T ≠ 0) : UnitaryTraceComparison.OccursIn X k1 σ nrm := by
  obtain ⟨u, u0⟩ := DFunLike.ne_iff.1 T0
  obtain ⟨J, o, -, y, a, b⟩ := fix_near f.c2 f.lg (ur M.π) u0
  have ci := fixedVectorsAlongHom_closed_invariant f.toGen2 (ur M.π) J
  have := ci.hop
  have m' : (FixedVectorsAlongHom (ur M.π) k2 J).starProjection ∘L T ∈ JSp X (ur M.π) k1 k2 := ⟨fun g u => by
    show (FixedVectorsAlongHom (ur M.π) k2 J).starProjection (T _) = _
    rw [m]; exact ci.proj g _, mem_of_superset (o.mem_nhds J.one_mem) fun k hk u =>
      (FixedVectorsAlongHom (ur M.π) k2 J).starProjection_apply_mem (T u) k hk⟩
  obtain ⟨u, φ, a, b⟩ := M.smT f ⟨_, m'⟩ fun e => b (inner_eq_zero_symm.1
    ((Submodule.starProjection_apply_eq_zero_iff _).1 (DFunLike.congr_fun (congrArg Subtype.val e) u) y a))
  have u0 : u ≠ 0 := fun e => a (by rw [e, map_zero])
  obtain ⟨s, hs⟩ := co_smul (E := M.π) u0 a fun g => intertwinerValues_matrixCoefficient (π := ur M.π) ⟨⟨_, m'.1⟩, rfl⟩ ⟨⟨_, m'.1⟩, rfl⟩ g
  obtain ⟨T', t1, t2⟩ := gns X (ur M.π) k1 u _ u0 hs
  exact M.occ k1 T' t2 u0 (φ := s • φ) (by rw [t1, map_smul, ← b])
include h hΓ f
theorem occ_eLpNorm_of_has (ca : CompactApproximateIdentity (LC 𝒩 hD) μ) (a : Has X (LC 𝒩 hD) k1 (fwd (cuspidalL2Space_closed_invariant hD) σ)) :
    UnitaryTraceComparison.OccursIn X k1 σ fun f => eLpNorm f 2 (μ.restrict D) := by
  obtain ⟨T, m, T0, z⟩ := a
  exact occ_of_model_of_hom_ne_zero f (md hD h hΓ ca) (T := T.codRestrict _ z) (fun g u => Subtype.ext (m g u)) fun e =>
    T0 (ContinuousLinearMap.ext fun u => Subtype.ext_iff.1 (show (⟨T u, z u⟩ : fwd (cuspidalL2Space_closed_invariant hD) σ) = 0 from DFunLike.congr_fun e u))
omit f
theorem toH {Y : Type} [AddCommGroup Y] [Module ℂ Y] {j : Y →ₗ[ℂ] H → ℂ} (j0 : j ≠ 0) (jm : ∀ y, j y ∈ σ) :
    ∃ φ : Y →ₗ[ℂ] (LC 𝒩 hD).E, φ ≠ 0 ∧ (∀ y, φ y ∈ fwd (cuspidalL2Space_closed_invariant hD) σ) ∧
      ∀ x y y', j y' = SymplecticTransfer.rt x (j y) → φ y' = (LC 𝒩 hD).ρ x (φ y) :=
  ⟨jσ hD h ∘ₗ j.codRestrict σ jm, fun e => j0 (LinearMap.ext fun y => congrArg Subtype.val
    (hilbertEmbedding_injective (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) hD ((DFunLike.congr_fun e y).trans (map_zero _).symm))), fun _ => jσ_mem hD h _,
    fun x y _ e => .trans (congrArg (jH _) (Subtype.ext (by exact e))) (π0_j (cuspidalL2Space_closed_invariant hD) hD x ⟨j y, h.1.1 (jm y)⟩).symm⟩
include f in
theorem ofM {Y : Type} [AddCommGroup Y] [Module ℂ Y] {G : Type} [Group G] {τ : Representation ℂ G Y}
    (ir : ∀ W : Submodule ℂ Y, (∀ g, ∀ y ∈ W, τ g y ∈ W) → W = ⊥ ∨ W = ⊤) (i : G →* H)
    (ψ : Y →ₗ[ℂ] BoundedIntertwiners X (LC 𝒩 hD) k1) (ψ0 : ψ ≠ 0) (z : ∀ y u, (ψ y).1 u ∈ fwd (cuspidalL2Space_closed_invariant hD) σ)
    (sm : ∀ y, ∀ᶠ k in 𝓝 1, ∀ u, (LC 𝒩 hD).ρ (k2 k) ((ψ y).1 u) = (ψ y).1 u)
    (eq : ∀ g y u, (ψ (τ g y)).1 u = (LC 𝒩 hD).ρ (i g) ((ψ y).1 u)) :
    ∃ j : Y →ₗ[ℂ] H → ℂ, j ≠ 0 ∧ (∀ y, j y ∈ σ) ∧ ∀ g y, j (τ g y) = SymplecticTransfer.rt (i g) (j y) := by
  obtain ⟨y, y0⟩ := DFunLike.ne_iff.1 ψ0
  obtain ⟨u, u0⟩ := DFunLike.ne_iff.1 fun e : (ψ y).1 = 0 => y0 (Subtype.ext e)
  obtain ⟨J, Jo, -, hJ⟩ := f.lg _ (sm y)
  obtain ⟨φ, ⟨v, hv⟩, φ0⟩ := UnitaryTraceComparison.Spec.exists_smooth_vector_mem_ne_zero (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) hD hΓ (Z := LinearMap.range (ψ y).1.toLinearMap)
    (hom_range (ψ y).2) (f.nb J Jo) (w := (ψ y).1 u) (by
      rintro _ ⟨a, b, hb, rfl⟩
      exact ⟨X.ρ a u, ((ψ y).2 a u).trans (((LC 𝒩 hD).mul _ _ _).trans (congrArg _ (hJ hb u))).symm⟩) u0
  let χ : Y →ₗ[ℂ] (LC 𝒩 hD).E := ⟨⟨fun y => (ψ y).1 v, fun _ _ => by simp⟩, fun _ _ => by simp⟩
  obtain ⟨g, hg⟩ := (jH (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (hilbertEmbedding_injective _ hD))
  have hb : ∀ φ, g (jH _ φ) = φ := DFunLike.congr_fun hg
  have all : ∀ y, ∃ φ, jH (cuspidalL2Space_closed_invariant hD) φ = χ y := fun y' => by
    rcases ir ((LinearMap.range (jH (cuspidalL2Space_closed_invariant hD))).comap χ) (fun g y ⟨φ, e⟩ => ⟨rtL _ (i g) φ,
      (π0_j _ hD _ _).symm.trans ((congrArg _ e).trans (eq g y v).symm)⟩) with e | e
    · exact (y0 (by rw [show y = 0 from e.le (show y ∈ _ from ⟨φ, hv.symm⟩)]; simp)).elim
    · exact e.ge (trivial : y' ∈ ⊤)
  refine ⟨Submodule.subtype _ ∘ₗ g ∘ₗ χ, fun e => φ0 (Subtype.ext ?_), fun y => ?_, fun x y => ?_⟩
  · have : (g (χ y)).1 = 0 := DFunLike.congr_fun e y
    rwa [show χ y = _ from hv, hb] at this
  · obtain ⟨φ, e⟩ := all y
    show (g (χ y)).1 ∈ σ
    rw [← e, hb]; exact (CuspidalSpectrum.mem_fwd hD h.1 φ).1 (e ▸ z y v)
  · obtain ⟨φ, e⟩ := all y
    show (g (χ _)).1 = SymplecticTransfer.rt _ (g (χ y)).1
    rw [show χ (τ x y) = jH _ (rtL _ (i x) φ) from (eq x y v).trans
      ((congrArg _ e.symm).trans (π0_j _ hD _ _)), ← e, hb, hb]; rfl
end md
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
end
end
section
open scoped Topology InnerProductSpace
open MeasureTheory Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
open LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction SimpleTraceFormula.Sep EisensteinContinuation.N UnitaryTraceComparison.CommonComponents
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [IsTwoSidedHaarMeasure μ] {D : Set H} {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
  (hD : IsFundamentalDomain Γ D μ)
theorem gam_triv {γ} (m : γ ∈ Γ) (c : ∀ x, γ * x = x * γ) (v) : (LC 𝒩 hD).ρ γ v = v :=
  (denseRange_jH (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD)).induction_on (p := fun v => (LC 𝒩 hD).ρ γ v = v) v
    (isClosed_eq ((LC 𝒩 hD).ρ γ).continuous continuous_id) fun φ =>
    (π0_j _ hD γ φ).trans (congrArg (jH _) (Subtype.ext (funext fun x => (congrArg φ.1 (c x).symm).trans (φ.2.2.1 γ m x))))
theorem compactApproximateIdentity_of_cocompact (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) {D₀ Q : Set H} (h₀ : IsFundamentalDomain Γ D₀ μ)
    (hQ : IsCompact Q) (s : D₀ ⊆ Q) : CompactApproximateIdentity (LC 𝒩 hD) μ := by
  refine compactApproximateIdentity_of_smoother _ hD hΓ ((hD.measure_eq h₀).trans_lt ((measure_mono s).trans_lt hQ.measure_lt_top)) fun U hU => ?_
  obtain ⟨α, a, b, c, d, e, f⟩ := UnitaryTraceComparison.Spec.smoother (𝒩 := 𝒩) h₀ ⟨Q, hQ, s⟩ U hU
  refine ⟨α, a, b, c, d, e, fun φ hφ => f φ ⟨hφ.1, hφ.2.1, ?_, hφ.2.2.2⟩⟩
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn hφ.1.continuousOn
  have : IsFiniteMeasure (μ.restrict D₀) := ⟨by simpa using (measure_mono s).trans_lt hQ.measure_lt_top⟩
  exact MemLp.of_bound hφ.1.aestronglyMeasurable M ((ae_restrict_mem₀ h₀.nullMeasurableSet).mono fun x hx => hM x (s hx))
theorem on_iso' {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G']
    [MeasurableSpace G'] [LG G'] {e : H ≃ₜ* G × G'} {π : UnitaryContinuousRep H} {X : URep G} {Z} (dc : π.Disc) (hZ : π.IrrSub Z)
    (a : Has X π (j1 e) Z) (g : H) (c : ℂ) (k : ∀ T ∈ BoundedIntertwiners X π (j1 e), ∀ u, π.ρ g (T u) = c • T u) :
    ∀ x ∈ Z, π.ρ g x = c • x := fun _ hx => sub_eq_zero.1
  (on_iso dc hZ a (W := (π.L g - c • 1).ker) (ContinuousLinearMap.isClosed_ker _) (fun T m u => sub_eq_zero.2 (k T m u)) hx)
theorem occurs_of_norm_eq_mul {G H : Type} [Group G] [TopologicalSpace G] [Group H] {X : URep G} {i : G → H} {V : Submodule ℂ (H → ℂ)}
    {a b : (H → ℂ) → ENNReal} (h : UnitaryTraceComparison.OccursIn X i V a) {k : ENNReal} (k1 : k ≠ ⊤) (e : ∀ f ∈ V, a f = k * b f)
    (s : ∀ (c : ℂ) f, b (c • f) = ‖c‖ₑ * b f) : UnitaryTraceComparison.OccursIn X i V b := by
  obtain ⟨X₀, j, x0, h⟩ := h
  refine ⟨X₀, (k.toReal : ℂ) • j, x0, fun y hy => ⟨V.smul_mem _ (h y hy).1, ?_, fun g => ⟨((h y hy).2.2 g).1, ?_⟩⟩⟩
  · rw [LinearMap.smul_apply, s, ← (h y hy).2.1, e _ (h y hy).1, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal k1]
  · rw [LinearMap.smul_apply, ((h y hy).2.2 g).2]; rfl
variable (h : CuspRep Γ 𝒩 μ D σ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) (ca : CompactApproximateIdentity (LC 𝒩 hD) μ)
include h hΓ ca
section
variable {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G']
  [MeasurableSpace G'] [LG G'] {e : H ≃ₜ* G × G'}
theorem exists_unitaryRep_occurs (lg : HasCompactOpenSubgroupBasis G') : ∃ X : URep G, Has X (LC 𝒩 hD) (j1 e) (fwd (cuspidalL2Space_closed_invariant hD) σ) :=
  exX (fl lg) _ (CuspidalSpectrum.fwd_irr hD h hΓ) μ (CuspidalSpectrum.compactApproximateIdentity_sub ca _)
theorem ntriv {X : URep G} (a : Has X (LC 𝒩 hD) (j1 e) (fwd (cuspidalL2Space_closed_invariant hD) σ)) {P : Set G}
    (hP : ∀ a ∈ P, ∀ g, g⁻¹ * a⁻¹ * g ∈ P) {O : Set G'} (hO : ∀ a ∈ O, ∀ g, g * a * g⁻¹ ∈ O)
    (cl : O ⊆ closure {s | ∃ γ ∈ Γ, (e γ).1 ∈ P ∧ (e γ).2 = s}) (t : ∀ g ∈ P, X.ρ g = 1) {f} (hf : f ∈ σ) :
    ∀ s ∈ O, rt (j2 e s) f = f := fun s hs => funext (spread hP hO cl (h.1.1 hf).1 (h.1.1 hf).2.1 (fun g hg => by
  have := on_iso' ca.disc (CuspidalSpectrum.fwd_irr hD h hΓ) a (j1 e g) 1
    (fun T m u => (m g u).symm.trans (by rw [t g hg, one_smul]; rfl)) _ (jσ_mem hD h ⟨f, hf⟩)
  rw [one_smul] at this
  exact congrFun (Subtype.ext_iff.1 (hilbertEmbedding_injective (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) hD
    ((π0_j (cuspidalL2Space_closed_invariant hD) hD (j1 e g) ⟨f, h.1.1 hf⟩).symm.trans this)))) s hs)
end
omit h hΓ ca in
structure TotallyDisconnectedFactor (H G : Type) [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] (i : G →* H) : Prop where
  ci : Continuous i
  lg : HasCompactOpenSubgroupBasis G
  ex : ∃ p : H →* G, Continuous p ∧ (∀ g, p (i g) = g) ∧ ∀ x g, p x = 1 → x * i g = i g * x
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (ν : Measure G) [IsTwoSidedHaarMeasure ν] {i : G →* H}
  (P : TotallyDisconnectedFactor H G i)
include P
omit h hΓ ca in
theorem TotallyDisconnectedFactor.fl : ∃ K : Subgroup H, Fl K.subtype i := by
  obtain ⟨p, c, a, b⟩ := P.ex
  have k : ∀ g, g * (i (p g))⁻¹ ∈ p.ker := fun g => by simp [MonoidHom.mem_ker, a]
  exact ⟨p.ker, ⟨continuous_subtype_val, P.ci, fun x g => b x g x.2, fun x => ⟨⟨_, k x⟩, p x, by simp⟩⟩, P.lg,
    fun J o => mem_of_superset ((o.preimage c).mem_nhds (by simp)) fun x m => ⟨⟨_, k x⟩, p x, m, by simp⟩⟩
include ν
omit ca in
theorem loc_iso {ρ ρ' : Rp G} (g : ρ.Good) (ad : Admis ρ.π) (g' : ρ'.Good) {j : ρ.Y →ₗ[ℂ] H → ℂ} (j0 : j ≠ 0)
    (jm : ∀ y, j y ∈ σ) (je : ∀ g y, j (ρ.π g y) = rt (i g) (j y)) {φ : ρ'.Y →ₗ[ℂ] (LC 𝒩 hD).E} (φ0 : φ ≠ 0)
    (φm : ∀ y, φ y ∈ fwd (cuspidalL2Space_closed_invariant hD) σ) (φe : ∀ g y, φ (ρ'.π g y) = (LC 𝒩 hD).ρ (i g) (φ y)) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  obtain ⟨K, f⟩ := P.fl
  obtain ⟨ψ, a, b, c⟩ := toH hD h hΓ j0 jm
  exact (fac traceCalculus_holds H K G ν _ _ f.toGen2 P.lg _ _ (CuspidalSpectrum.fwd_irr hD h hΓ) ρ ψ g ad a b fun g y => c _ _ _ (je g y)).1
    ρ' φ g' φ0 φm φe
theorem loc_tr {ρ : Rp G} (g : ρ.Good) {φ : ρ.Y →ₗ[ℂ] (LC 𝒩 hD).E} (φ0 : φ ≠ 0)
    (φm : ∀ y, φ y ∈ fwd (cuspidalL2Space_closed_invariant hD) σ) (φe : ∀ g y, φ (ρ.π g y) = (LC 𝒩 hD).ρ (i g) (φ y)) :
    ∃ j : ρ.Y →ₗ[ℂ] H → ℂ, j ≠ 0 ∧ (∀ y, j y ∈ σ) ∧ ∀ g y, j (ρ.π g y) = rt (i g) (j y) := by
  obtain ⟨K, f⟩ := P.fl
  obtain ⟨Y, _, _, τ, ad, ir, ⟨j, j0, jm, je⟩, -⟩ := (md hD h hΓ ca).loc f
  obtain ⟨q, hq⟩ := loc_iso hD h hΓ ν P (ρ := ⟨Y, τ⟩) ⟨ad.1, ir⟩ ad g j0 jm je φ0 φm φe
  refine ⟨j ∘ₗ q.symm.toLinearMap, fun z => j0 (LinearMap.ext fun y => by simpa using DFunLike.congr_fun z (q y)),
    fun y => jm _, fun g y => ?_⟩
  obtain ⟨y, rfl⟩ := q.surjective y
  simp only [← hq, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact je g y
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
end
end
