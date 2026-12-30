import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.CyclicBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Gln.Functoriality.SmallRank.TraceFormula.ConjugationCharts.DeterminantBaseChange
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.TraceFormula.LocalBaseChangeMatching.FiniteRingNorm
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
import Gln.Functoriality.SmallRank.TraceFormula.LocalBaseChangeMatching.UltrametricMatrixNorm
section
open scoped Topology
open Filter Finset
noncomputable section
namespace SimpleTraceFormula.Desc
section grp
variable {G : Type} [Group G]
theorem nrm_zero (θ : G → G) (δ : G) : nrm θ 0 δ = 1 := rfl
theorem nrm_succ (θ : G → G) (d : ℕ) (δ : G) : nrm θ (d + 1) δ = θ^[d] δ * nrm θ d δ := by
  rw [nrm, nrm, List.ofFn_succ', List.concat_eq_append, List.reverse_append]; simp
theorem nrm_tw (θ : G →* G) (d : ℕ) (x δ : G) :
    nrm θ d ((θ x)⁻¹ * δ * x) = ((⇑θ)^[d] x)⁻¹ * nrm θ d δ * x := by
  induction d with
  | zero => simp [nrm_zero]
  | succ d ih =>
    rw [nrm_succ, nrm_succ, ih, iterate_map_mul, iterate_map_mul, iterate_map_inv,
      ← Function.iterate_succ_apply θ d x]
    group
theorem nrm_cont [TopologicalSpace G] [IsTopologicalGroup G] {θ : G → G} (h : Continuous θ) (d : ℕ) :
    Continuous (nrm θ d) := by
  induction d with
  | zero => exact continuous_const
  | succ d ih => rw [show nrm θ (d + 1) = fun δ => θ^[d] δ * nrm θ d δ from funext (nrm_succ θ d)]
                 exact (h.iterate d).mul ih
end grp
theorem lift_cpt {X Y : Type} [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {ψ : X → Y} (ho : IsOpenMap ψ) {K : Set Y} (hK : IsCompact K) (hr : K ⊆ Set.range ψ) :
    ∃ C, IsCompact C ∧ K ⊆ ψ '' C := by
  choose V hV using fun x : X => exists_compact_mem_nhds x
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => ψ '' interior (V x)) (fun x => ho _ isOpen_interior)
    fun y hy => by
      obtain ⟨x, rfl⟩ := hr hy
      exact Set.mem_iUnion.2 ⟨x, x, mem_interior_iff_mem_nhds.2 (hV x).2, rfl⟩
  refine ⟨⋃ x ∈ t, V x, t.isCompact_biUnion fun x _ => (hV x).1, fun y hy => ?_⟩
  obtain ⟨x, hx, z, hz, e⟩ := Set.mem_iUnion₂.1 (ht hy)
  exact ⟨z, Set.mem_iUnion₂.2 ⟨x, hx, interior_subset hz⟩, e⟩
section h90
open LocalCoefficients.Lift
variable {L R Ω : Type} [Field L] [CharZero L] [CommRing R] [Field Ω] [CharZero Ω]
theorem pw (s : L ≃+* L) (j : ℕ) (t : L) : (s : L →+* L)^[j] t = (s ^ j) t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, ih, pow_succ]; rfl
theorem cc_mul (s : R →+* R) (x y : R) (d : ℕ) : cc s (x * y) d = cc s x d * cc s y d := by
  simp only [cc, iterate_map_mul, prod_mul_distrib]
theorem ex_Y (s : L ≃+* L) (sR : R →+* R) (i : L →+* R) (hi : ∀ y, i (s y) = sR (i y)) (x : R) (hd : 0 < orderOf s)
    {ι : Type} [Fintype ι] (p : ι → R →+* Ω) (hp : ∀ k, Function.Injective (p k ∘ i)) :
    ∃ t : L, ∀ k, p k (HilbertNinetyResolvent sR x (i t) (orderOf s)) ≠ 0 := by
  classical
  have ne : ∀ k, ∃ W : Submodule ℚ L, W ≠ ⊤ ∧ ∀ t ∉ W, p k (HilbertNinetyResolvent sR x (i t) (orderOf s)) ≠ 0 := fun k => by
    have hi' := map_iterate_of_semiconj₂ (s := (s : L →+* L)) i hi
    let f : L →+ Ω := ⟨⟨fun t => p k (HilbertNinetyResolvent sR x (i t) (orderOf s)), by simp [HilbertNinetyResolvent]⟩, fun a b => by
      simp [HilbertNinetyResolvent, ← hi', mul_add, sum_add_distrib]⟩
    refine ⟨LinearMap.ker f.toRatLinearMap, fun e => ?_, fun t n => n⟩
    let m : Fin (orderOf s) → (L →* Ω) := fun j => ((p k).comp (i.comp (s ^ j.val : L ≃+* L).toRingHom)).toMonoidHom
    have := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom L Ω).comp m fun a b e =>
      Fin.ext (pow_injOn_Iio_orderOf a.2 b.2 (RingEquiv.ext fun z => (hp k) (DFunLike.congr_fun e z))))
      (fun j => p k (cc sR x j)) (funext fun t => by
        have : f t = 0 := (show t ∈ LinearMap.ker f.toRatLinearMap from e ▸ trivial)
        rw [Pi.zero_apply, ← this]
        simp [f, m, HilbertNinetyResolvent, ← hi', pw, sum_range]) ⟨0, hd⟩
    simp [cc] at this
  choose W hW hY using ne
  have : ⋃ P ∈ univ.image W, (P : Set L) ≠ Set.univ := Subspace.biUnion_ne_univ_of_top_notMem (by simpa using hW)
  obtain ⟨t, -, ht⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.2 this)
  exact ⟨t, fun k => hY k t fun h => ht (Set.mem_biUnion (mem_image_of_mem W (mem_univ k)) h)⟩
end h90
end SimpleTraceFormula.Desc
end
end
section
open Topology
noncomputable section
namespace SimpleTraceFormula.Desc
theorem lift_tw {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (T : Subgroup G) (hT : IsClosed (T : Set G)) (hc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (θ : G →* G) (hθ : Continuous θ) (hθT : ∀ t ∈ T, θ t ∈ T) (N : G → G) (hN : Continuous N)
    (himg : ∀ c ∈ T, N c = 1 → ∃ t ∈ T, (θ t)⁻¹ * t = c) (hN1 : ∀ t ∈ T, N ((θ t)⁻¹ * t) = 1)
    (Q : Set G) (hQ : IsCompact Q) :
    ∃ C, IsCompact C ∧ C ⊆ T ∧ ∀ t ∈ T, (θ t)⁻¹ * t ∈ Q → ∃ c ∈ C, (θ c)⁻¹ * c = (θ t)⁻¹ * t := by
  have : LocallyCompactSpace T := hT.locallyCompactSpace
  let ψ : T →* T := { toFun := fun t => ⟨(θ t)⁻¹ * t, T.mul_mem (T.inv_mem (hθT _ t.2)) t.2⟩
                      map_one' := by ext; simp
                      map_mul' := fun a b => by
                        ext; simp only [Subgroup.coe_mul, map_mul, mul_inv_rev]
                        have h1 := hc _ (T.inv_mem (hθT _ a.2)) _ (T.inv_mem (hθT _ b.2))
                        have h2 := hc _ (T.inv_mem (hθT _ b.2)) _ a.2
                        rw [← h1, mul_assoc, ← mul_assoc (θ b)⁻¹ (a : G) b, h2]; simp only [mul_assoc] }
  have hψc : Continuous ψ := Continuous.subtype_mk
    (((hθ.comp continuous_subtype_val).inv).mul continuous_subtype_val) _
  have hr : (ψ.range : Set T) = {c : T | N (c : G) = 1} := Set.ext fun c => ⟨by rintro ⟨t, rfl⟩; exact hN1 _ t.2,
    fun h => by obtain ⟨t, ht, e⟩ := himg _ c.2 h; exact ⟨⟨t, ht⟩, Subtype.ext e⟩⟩
  have hrc : IsClosed (ψ.range : Set T) := hr ▸ isClosed_eq (hN.comp continuous_subtype_val) continuous_const
  have : LocallyCompactSpace ψ.range := hrc.locallyCompactSpace
  have ho := ψ.rangeRestrict.isOpenMap_of_sigmaCompact ψ.rangeRestrict_surjective (hψc.subtype_mk _)
  have emb : IsClosedEmbedding (fun y : ψ.range => ((y : T) : G)) :=
    hT.isClosedEmbedding_subtypeVal.comp hrc.isClosedEmbedding_subtypeVal
  obtain ⟨C, hC, hKC⟩ := lift_cpt ho (emb.isCompact_preimage hQ)
    fun y _ => ψ.rangeRestrict_surjective y
  refine ⟨Subtype.val '' C, hC.image continuous_subtype_val, fun _ ⟨c, _, e⟩ => e ▸ c.2, fun t ht hq => ?_⟩
  obtain ⟨c, hc', e⟩ := hKC (show ψ.rangeRestrict ⟨t, ht⟩ ∈ _ from hq)
  exact ⟨c, ⟨c, hc', rfl⟩, congrArg (fun y : ψ.range => ((y : T) : G)) e⟩
end SimpleTraceFormula.Desc
end
end
section
open Polynomial Matrix Finset
open scoped Classical
noncomputable section
namespace SimpleTraceFormula.Desc
open LocalCoefficients.Lift
variable {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
abbrev RR := AdjoinRoot M.charpoly
def ev : RR M →+* Matrix (Fin n) (Fin n) K :=
  Ideal.Quotient.lift _ (aeval M).toRingHom fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [Matrix.aeval_self_charpoly]
theorem ev_mk (q : K[X]) : ev M (AdjoinRoot.mk _ q) = aeval M q := Ideal.Quotient.lift_mk _ _ _
theorem ev_of (a : K) : ev M (AdjoinRoot.of _ a) = algebraMap K _ a := by
  rw [← AdjoinRoot.mk_C, ev_mk, aeval_C]
theorem ev_root : ev M (AdjoinRoot.root _) = M := by rw [AdjoinRoot.root, ev_mk, aeval_X]
theorem charpoly_eq_minpoly_of_separable (h : M.charpoly.Separable) : M.charpoly = minpoly K M :=
  eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral M)) (charpoly_monic M)
    (minpoly.dvd K M (aeval_self_charpoly M)) (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin, SupercuspidalOrbitalVanishing.minpoly_deg h])
theorem ev_inj (h : M.charpoly.Separable) : Function.Injective (ev M) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  induction x using AdjoinRoot.induction_on with
  | ih q =>
    rw [ev_mk] at hx
    exact AdjoinRoot.mk_eq_zero.2 (by rw [charpoly_eq_minpoly_of_separable M h]; exact minpoly.dvd K M hx)
theorem ev_range (a : Matrix (Fin n) (Fin n) K) : a ∈ Algebra.adjoin K {M} ↔ ∃ r, ev M r = a := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨_, ev_mk M q⟩
  · rintro ⟨r, rfl⟩
    induction r using AdjoinRoot.induction_on with
    | ih q => exact ⟨q, (ev_mk M q).symm⟩
variable {M}
def sR (s : K →+* K) (hs : M.map s = M) : RR M →+* RR M :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp s) (AdjoinRoot.root _) (by
    rw [← Polynomial.eval₂_map, ← charpoly_map, hs, AdjoinRoot.eval₂_root])
theorem sR_of (s : K →+* K) (hs : M.map s = M) (a : K) : sR s hs (AdjoinRoot.of _ a) = AdjoinRoot.of _ (s a) :=
  AdjoinRoot.lift_of _
theorem ev_sR (s : K →+* K) (hs : M.map s = M) (r : RR M) : ev M (sR s hs r) = (ev M r).map s := by
  have : (ev M).comp (sR s hs) = s.mapMatrix.comp (ev M) := AdjoinRoot.ringHom_ext
    (RingHom.ext fun a => by
      simp only [RingHom.comp_apply, sR_of, ev_of, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal]
      rw [Matrix.diagonal_map (map_zero s)]; rfl)
    (by simp only [RingHom.comp_apply, sR, AdjoinRoot.lift_root, ev_root, RingHom.mapMatrix_apply, hs])
  exact RingHom.congr_fun this r
variable (M)
def charpolyRoots : Finset (AlgebraicClosure K) := (M.charpoly.aroots (AlgebraicClosure K)).toFinset
def pr (a : charpolyRoots M) : RR M →+* AlgebraicClosure K := AdjoinRoot.lift (algebraMap K _) a.1 (by
  have := (mem_aroots'.1 (Multiset.mem_toFinset.1 a.2)).2; rwa [aeval_def] at this)
theorem rootProj_comp_of_injective (a : charpolyRoots M) : Function.Injective (pr M a ∘ AdjoinRoot.of _) := by
  have : pr M a ∘ AdjoinRoot.of _ = algebraMap K _ := funext fun _ => AdjoinRoot.lift_of _
  rw [this]; exact (algebraMap K _).injective
theorem unit_of (y : RR M) (h : ∀ a, pr M a y ≠ 0) : IsUnit y := by
  induction y using AdjoinRoot.induction_on with
  | ih q =>
    have : IsCoprime M.charpoly q := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K) _ _).2 fun a => by
      by_cases e : aeval a M.charpoly = 0
      · right
        have := h ⟨a, Multiset.mem_toFinset.2 (mem_aroots'.2 ⟨(charpoly_monic M).map _ |>.ne_zero, e⟩)⟩
        rwa [pr, AdjoinRoot.lift_mk, ← aeval_def] at this
      · left; exact e
    obtain ⟨u, v, e⟩ := this
    have h1 := congrArg (AdjoinRoot.mk M.charpoly) e
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at h1
    exact isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans h1⟩
variable {M}
theorem hilbert90_generated_algebra [CharZero K] (s : K ≃+* K) (hd : 0 < orderOf s) (hs : M.map (s : K →+* K) = M) (x : RR M)
    (hx : cc (sR (s : K →+* K) hs) x (orderOf s) = 1) : ∃ y, IsUnit y ∧ x * sR (s : K →+* K) hs y = y := by
  have : CharZero (AlgebraicClosure K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have hi : ∀ y, AdjoinRoot.of M.charpoly (s y) = sR (s : K →+* K) hs (AdjoinRoot.of _ y) := fun y => (sR_of (s : K →+* K) hs y).symm
  obtain ⟨t, ht⟩ := ex_Y s (sR (s : K →+* K) hs) (AdjoinRoot.of _) hi x hd (pr M) (rootProj_comp_of_injective M)
  refine ⟨_, unit_of M _ ht, h90 hx ?_⟩
  rw [← map_iterate_of_semiconj₂ (s := (s : K →+* K)) (AdjoinRoot.of _) hi, pw, pow_orderOf_eq_one]; rfl
end SimpleTraceFormula.Desc
end
end
section
open Polynomial Matrix Filter Topology
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace SimpleTraceFormula.Desc
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d) {n : ℕ}
theorem s_ι (a : Fv F u) : e.s (e.ι a) = e.ι a := (e.fix _).2 ⟨a, rfl⟩
theorem s_pow : e.s ^ d = 1 := by have := pow_orderOf_eq_one e.s; rwa [e.ord] at this
theorem ι_cont (hd : 0 < d) : Continuous e.ι := continuous_iff_continuousAt.2 fun x0 =>
  tendsto_iff_norm_sub_tendsto_zero.2 (by
    simp only [← map_sub, e.nι]
    simpa [zero_pow hd.ne'] using ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_id (x := 𝓝 x0))).pow d))
theorem s_cont : Continuous e.s := continuous_iff_continuousAt.2 fun x0 =>
  tendsto_iff_norm_sub_tendsto_zero.2 (by
    simp only [← map_sub, e.ns]
    exact tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_id (x := 𝓝 x0)))
theorem ι_ind (hd : 0 < d) : IsInducing e.ι := by
  refine isInducing_iff_nhds.2 fun x => le_antisymm ((ι_cont e hd).tendsto x).le_comap ?_
  intro U hU
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨Metric.ball (e.ι x) (ε ^ d), Metric.ball_mem_nhds _ (pow_pos hε d), fun y hy => hb ?_⟩
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ← map_sub, e.nι] at hy ⊢
  exact lt_of_pow_lt_pow_left₀ d hε.le hy
theorem isClosedEmbedding_field_inclusion (hd : 0 < d) : IsClosedEmbedding e.ι := by
  refine ⟨⟨ι_ind e hd, e.ι.injective⟩, ?_⟩
  have : Set.range e.ι = {x | e.s x = x} := Set.ext fun x => (e.fix x).symm
  rw [this]; exact isClosed_eq (s_cont e) continuous_id
end SimpleTraceFormula.Desc
end
end
section
open Polynomial Matrix Filter Topology
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace SimpleTraceFormula.Desc
theorem isClosedEmbedding_of_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y}
    {g : Y → Z} (hg : IsClosedEmbedding g) (h : IsClosedEmbedding (g ∘ f)) : IsClosedEmbedding f := by
  refine ⟨(hg.isEmbedding.of_comp_iff).1 h.isEmbedding, ?_⟩
  have : Set.range f = g ⁻¹' Set.range (g ∘ f) := Set.ext fun y =>
    ⟨fun ⟨x, hx⟩ => ⟨x, by simp [hx]⟩, fun ⟨x, hx⟩ => ⟨x, hg.injective hx⟩⟩
  rw [this]; exact h.isClosed_range.preimage hg.continuous
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d) {n : ℕ}
theorem θ_val (g : GLv (Fin n) w) : (e.θ n g).val = g.val.map e.s := rfl
theorem j_val (x : GLv (Fin n) u) : (e.j n x).val = x.val.map e.ι := rfl
theorem θ_j (x : GLv (Fin n) u) : e.θ n (e.j n x) = e.j n x :=
  Units.ext (by rw [θ_val, j_val, Matrix.map_map]; congr 1; funext a; exact s_ι e a)
theorem galoisGL_iterate_val (k : ℕ) (g : GLv (Fin n) w) : ((e.θ n)^[k] g).val = g.val.map (e.s ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', θ_val, ih, Matrix.map_map, pow_succ']; rfl
theorem θ_d (g : GLv (Fin n) w) : (e.θ n)^[d] g = g := Units.ext (by rw [galoisGL_iterate_val, s_pow]; simp)
theorem θ_cont : Continuous (e.θ n) := Continuous.units_map _ (continuous_id.matrix_map (s_cont e))
theorem fix_mat (m : Matrix (Fin n) (Fin n) (Fv L w)) (h : m.map e.s = m) : ∃ x : Matrix (Fin n) (Fin n) (Fv F u), x.map e.ι = m := by
  choose x hx using fun a b => (e.fix (m a b)).1 (congrFun (congrFun h a) b)
  exact ⟨Matrix.of x, Matrix.ext fun a b => hx a b⟩
theorem fix_j (g : GLv (Fin n) w) (h : e.θ n g = g) : ∃ x, e.j n x = g := by
  have h' : e.θ n g⁻¹ = g⁻¹ := by rw [map_inv, h]
  obtain ⟨x, hx⟩ := fix_mat e g.val (congrArg Units.val h)
  obtain ⟨y, hy⟩ := fix_mat e (g⁻¹).val (congrArg Units.val h')
  have inj : Function.Injective (fun m : Matrix (Fin n) (Fin n) (Fv F u) => m.map e.ι) :=
    Matrix.map_injective e.ι.injective
  have h1 : x * y = 1 := inj (by simp only [Matrix.map_mul, hx, hy, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)])
  have h2 : y * x = 1 := inj (by simp only [Matrix.map_mul, hx, hy, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)])
  exact ⟨⟨x, y, h1, h2⟩, Units.ext hx⟩
theorem isClosedEmbedding_baseChangeGL (hd : 0 < d) : IsClosedEmbedding (e.j n) := by
  have eB := SymplecticTransfer.gl_closedEmb (A := Fv L w) (ι := Fin n)
  refine isClosedEmbedding_of_comp eB ?_
  have : ((fun g : GLv (Fin n) w => (g.val, (g⁻¹).val)) ∘ e.j n) =
      Prod.map (fun m : Matrix (Fin n) (Fin n) (Fv F u) => m.map e.ι) (fun m => m.map e.ι) ∘
        (fun g : GLv (Fin n) u => (g.val, (g⁻¹).val)) := by
    funext g; refine Prod.ext rfl ?_; show ((e.j n g)⁻¹).val = _; rw [← map_inv]; rfl
  rw [this]
  exact ((isClosedEmbedding_field_inclusion e hd).matrix_map.prodMap (isClosedEmbedding_field_inclusion e hd).matrix_map).comp SymplecticTransfer.gl_closedEmb
end SimpleTraceFormula.Desc
end
end
section
open Polynomial Matrix Finset
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace SimpleTraceFormula.Desc
open LocalCoefficients.Lift
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d) {n : ℕ}
theorem sep_j {γ : GLv (Fin n) u} (h : Sep γ) : (e.j n γ).val.charpoly.Separable := by
  rw [j_val, charpoly_map]; exact h.map
theorem hs_j (γ : GLv (Fin n) u) : (e.j n γ).val.map (e.s : Fv L w →+* Fv L w) = (e.j n γ).val :=
  congrArg Units.val (θ_j e γ)
theorem mem_j {γ : GLv (Fin n) u} (hn : 0 < n) (h : Sep γ) {g : GLv (Fin n) w} (hg : Commute g (e.j n γ)) :
    ∃ r, ev (e.j n γ).val r = g.val :=
  (ev_range _ _).1 ((SupercuspidalOrbitalVanishing.mem_elementCentralizer_iff_adjoin_local hn (sep_j e h) g).1 (Subgroup.mem_centralizer_singleton_iff.2 hg.eq))
theorem eval_iterate_eq_galoisGL_iterate (γ : GLv (Fin n) u) {g : GLv (Fin n) w} {r} (hr : ev (e.j n γ).val r = g.val) (k : ℕ) :
    ev (e.j n γ).val ((sR _ (hs_j e γ))^[k] r) = ((e.θ n)^[k] g).val := by
  induction k with
  | zero => exact hr
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ev_sR, ih]; rfl
theorem nrm_ev (γ : GLv (Fin n) u) {g : GLv (Fin n) w} {r} (hr : ev (e.j n γ).val r = g.val) (k : ℕ) :
    ev (e.j n γ).val (cc (sR _ (hs_j e γ)) r k) = (nrm (e.θ n) k g).val := by
  induction k with
  | zero => simp [cc, nrm_zero]
  | succ k ih => rw [nrm_succ, Units.val_mul, ← ih, ← eval_iterate_eq_galoisGL_iterate e γ hr k, ← map_mul, cc, prod_range_succ, mul_comm]; rfl
theorem hilbert90_twisted_conj_of_norm_eq (hn : 0 < n) (hd : 0 < d) {γ : GLv (Fin n) u} (hγ : Sep γ) {δ δ' : GLv (Fin n) w}
    (h1 : Commute δ (e.j n γ)) (h2 : nrm (e.θ n) d δ = e.j n γ)
    (h1' : Commute δ' (e.j n γ)) (h2' : nrm (e.θ n) d δ' = e.j n γ) :
    ∃ k, Commute k (e.j n γ) ∧ δ' = (e.θ n k)⁻¹ * δ * k := by
  have : CharZero (Fv L w) := charZero_of_injective_algebraMap (algebraMap L (Fv L w)).injective
  set M := (e.j n γ).val
  have inj := ev_inj M (sep_j e hγ)
  obtain ⟨r, hr⟩ := mem_j e hn hγ h1
  obtain ⟨r', hr'⟩ := mem_j e hn hγ h1'
  obtain ⟨b, hb⟩ := mem_j e hn hγ (h1.inv_left)
  have rb : r * b = 1 := inj (by rw [map_mul, hr, hb, map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one])
  have cr : cc (sR _ (hs_j e γ)) r d = AdjoinRoot.root _ := inj (by rw [nrm_ev e γ hr, h2, ev_root])
  have cr' : cc (sR _ (hs_j e γ)) r' d = AdjoinRoot.root _ := inj (by rw [nrm_ev e γ hr', h2', ev_root])
  have hx : cc (sR _ (hs_j e γ)) (r' * b) (orderOf e.s) = 1 := by
    rw [e.ord, cc_mul, cr', ← cr, ← cc_mul, rb]; simp [cc]
  obtain ⟨y, hy, hxy⟩ := hilbert90_generated_algebra e.s (lt_of_lt_of_eq hd e.ord.symm) (hs_j e γ) _ hx
  have hk := hy.map (ev M)
  have hyc : ev M (sR _ (hs_j e γ) y) = (e.θ n hk.unit).val := by rw [ev_sR, θ_val, hk.unit_spec]; rfl
  refine ⟨hk.unit, ?_, ?_⟩
  · have := (SupercuspidalOrbitalVanishing.mem_elementCentralizer_iff_adjoin_local hn (sep_j e hγ) hk.unit).2 ((ev_range _ _).2 ⟨y, hk.unit_spec.symm⟩)
    exact Subgroup.mem_centralizer_singleton_iff.1 this
  · have key : sR _ (hs_j e γ) y * r' = r * y := by
      calc _ = (r * b) * (r' * sR _ (hs_j e γ) y) := by rw [rb, one_mul, mul_comm]
        _ = r * (r' * b * sR _ (hs_j e γ) y) := by simp only [mul_comm, mul_left_comm, mul_assoc]
        _ = r * y := by rw [hxy]
    have e1 : e.θ n hk.unit * δ' = δ * hk.unit := Units.ext (by
      rw [Units.val_mul, Units.val_mul, ← hyc, ← hr', ← hr, ← map_mul, key, map_mul, hk.unit_spec])
    rw [mul_assoc, ← e1, inv_mul_cancel_left]
end SimpleTraceFormula.Desc
end
end
section
open Polynomial Matrix Finset Topology
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace SimpleTraceFormula.Desc
open LocalCoefficients.Lift
theorem nrm_one {G : Type} [Group G] (θ : G →* G) (d : ℕ) : nrm θ d 1 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [nrm_succ, ih, iterate_map_one, one_mul]
theorem tw_aux {G : Type} [Group G] {a b c t : G} (hab : a * b = b * a) (hta : t * a = a * t) (htb : t * b = b * t)
    (hce : a⁻¹ * c = b⁻¹ * t) : a⁻¹ * b = c⁻¹ * t := by
  have hc : c = a * (b⁻¹ * t) := by rw [← hce, mul_inv_cancel_left]
  have h1 : Commute t (b * a⁻¹) := Commute.mul_right htb (Commute.inv_right hta)
  have h2 : Commute a⁻¹ b := Commute.inv_left hab
  have h3 : (a * (b⁻¹ * t))⁻¹ * t = t⁻¹ * (b * a⁻¹) * t := by group
  rw [hc, h3, mul_assoc, ← h1.eq, ← mul_assoc, inv_mul_cancel, one_mul, h2.eq]
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d) {n : ℕ}
theorem θT (γ : GLv (Fin n) u) {t : GLv (Fin n) w} (ht : t ∈ ElementCentralizer (e.j n γ)) : e.θ n t ∈ ElementCentralizer (e.j n γ) := by
  rw [Subgroup.mem_centralizer_singleton_iff] at ht ⊢
  rw [← θ_j e γ, ← map_mul, ← map_mul, ht]
theorem hilbert90_centraliser (hn : 0 < n) (hd : 0 < d) {γ : GLv (Fin n) u} (hγ : Sep γ) {c : GLv (Fin n) w}
    (hc : c ∈ ElementCentralizer (e.j n γ)) (h : nrm (e.θ n) d c = 1) : ∃ k ∈ ElementCentralizer (e.j n γ), (e.θ n k)⁻¹ * k = c := by
  have : CharZero (Fv L w) := charZero_of_injective_algebraMap (algebraMap L (Fv L w)).injective
  set M := (e.j n γ).val
  have inj := ev_inj M (sep_j e hγ)
  obtain ⟨r, hr⟩ := mem_j e hn hγ (Subgroup.mem_centralizer_singleton_iff.1 hc)
  have hx : cc (sR _ (hs_j e γ)) r (orderOf e.s) = 1 := inj (by rw [e.ord, nrm_ev e γ hr, h, map_one, Units.val_one])
  obtain ⟨y, hy, hxy⟩ := hilbert90_generated_algebra e.s (lt_of_lt_of_eq hd e.ord.symm) (hs_j e γ) _ hx
  have hk := hy.map (ev M)
  have hyc : ev M (sR _ (hs_j e γ) y) = (e.θ n hk.unit).val := by rw [ev_sR, θ_val, hk.unit_spec]; rfl
  have hkT : hk.unit ∈ ElementCentralizer (e.j n γ) := (SupercuspidalOrbitalVanishing.mem_elementCentralizer_iff_adjoin_local hn (sep_j e hγ) hk.unit).2 ((ev_range _ _).2 ⟨y, hk.unit_spec.symm⟩)
  have e1 : c * e.θ n hk.unit = hk.unit := Units.ext (by rw [Units.val_mul, ← hyc, ← hr, ← map_mul, hxy, hk.unit_spec])
  refine ⟨hk.unit, hkT, ?_⟩
  calc (e.θ n hk.unit)⁻¹ * hk.unit = (e.θ n hk.unit)⁻¹ * (c * e.θ n hk.unit) := by rw [e1]
    _ = c := by rw [SupercuspidalOrbitalVanishing.elementCentralizer_comm_local hn (sep_j e hγ) _ hc _ (θT e γ hkT), inv_mul_cancel_left]
end SimpleTraceFormula.Desc
end
end
section
open Polynomial Matrix Topology
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace SimpleTraceFormula.Desc
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d) {n : ℕ}
theorem isClosed_elementCentralizer (g : GLv (Fin n) w) : IsClosed (ElementCentralizer g : Set (GLv (Fin n) w)) := by
  have : (ElementCentralizer g : Set (GLv (Fin n) w)) = {x | x * g = g * x} := Set.ext fun _ => Subgroup.mem_centralizer_singleton_iff
  rw [this]; exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
theorem twistedConjugation_proper (hn : 0 < n) (hd : 0 < d) {γ : GLv (Fin n) u} (hγ : Sep γ) {δ : GLv (Fin n) w}
    (h1 : Commute δ (e.j n γ)) (h2 : nrm (e.θ n) d δ = e.j n γ) :
    IsTwistedConjProperMod ((e.j n).comp (ElementCentralizer γ).subtype) (e.θ n) δ := by
  intro Q hQ
  have hlg := @gl_borel L _ _ w n
  have : LocallyCompactSpace (GLv (Fin n) w) := hlg.toLocallyCompactSpace
  have : SecondCountableTopology (GLv (Fin n) w) := hlg.toSecondCountableTopology
  have hsep := sep_j e hγ
  have comm := SupercuspidalOrbitalVanishing.elementCentralizer_comm_local hn hsep
  have Nc : Continuous (nrm (e.θ n) d) := nrm_cont (θ_cont e) d
  have hδ : δ ∈ ElementCentralizer (e.j n γ) := Subgroup.mem_centralizer_singleton_iff.2 h1.eq
  obtain ⟨C1, hC1, h1C⟩ := SupercuspidalOrbitalVanishing.isTwistedConjProperMod_of_separable_local hn hsep _ (hQ.image Nc)
  let f2 : GLv (Fin n) w × GLv (Fin n) w → GLv (Fin n) w := fun p => e.θ n p.1 * p.2 * p.1⁻¹ * δ⁻¹
  have hf2 : Continuous f2 :=
    ((((θ_cont e).comp continuous_fst).mul continuous_snd).mul continuous_fst.inv).mul continuous_const
  obtain ⟨C3, hC3, hC3T, h3⟩ := lift_tw (ElementCentralizer (e.j n γ)) (isClosed_elementCentralizer _) comm (e.θ n) (θ_cont e) (fun t ht => θT e γ ht)
    (nrm (e.θ n) d) Nc (fun c hc h => hilbert90_centraliser e hn hd hγ hc h)
    (fun t _ => by rw [show (e.θ n t)⁻¹ * t = (e.θ n t)⁻¹ * 1 * t by group, nrm_tw, nrm_one, θ_d]; group)
    (f2 '' (C1 ×ˢ Q)) ((hC1.prod hQ).image hf2)
  refine ⟨(fun p : GLv (Fin n) w × GLv (Fin n) w => p.1 * p.2) '' (C3 ×ˢ C1), (hC3.prod hC1).image continuous_mul,
    fun x hx => ?_⟩
  have hxN : (id x)⁻¹ * e.j n γ * x ∈ nrm (e.θ n) d '' Q := ⟨_, hx, by rw [nrm_tw, θ_d, h2]; rfl⟩
  obtain ⟨t, q, hq, rfl⟩ := h1C x hxN
  have htd : (t : GLv (Fin n) w) * δ = δ * t := comm _ t.2 _ hδ
  have hQ2 : (e.θ n t)⁻¹ * t ∈ f2 '' (C1 ×ˢ Q) := ⟨(q, _), ⟨hq, hx⟩, by
    simp only [f2, Subgroup.coe_subtype, map_mul]
    calc _ = (e.θ n t)⁻¹ * (δ * t) * δ⁻¹ := by group
      _ = _ := by rw [← htd]; group⟩
  obtain ⟨c, hc3, hce⟩ := h3 t t.2 hQ2
  have hcT := hC3T hc3
  have hθt := θT e γ t.2
  have hθc := θT e γ hcT
  have hfix : e.θ n (c⁻¹ * t) = c⁻¹ * t := by
    rw [map_mul, map_inv]
    exact tw_aux (comm _ hθc _ hθt) (comm _ t.2 _ hθc) (comm _ t.2 _ hθt) hce
  obtain ⟨z, hz⟩ := fix_j e _ hfix
  have hzT : e.j n z ∈ ElementCentralizer (e.j n γ) := hz ▸ (ElementCentralizer (e.j n γ)).mul_mem ((ElementCentralizer _).inv_mem hcT) t.2
  have hzγ : z ∈ ElementCentralizer γ := Subgroup.mem_centralizer_singleton_iff.2 ((isClosedEmbedding_baseChangeGL e hd).injective (by
    rw [map_mul, map_mul]; exact Subgroup.mem_centralizer_singleton_iff.1 hzT))
  refine ⟨⟨z, hzγ⟩, c * q, ⟨(c, q), ⟨hc3, hq⟩, rfl⟩, ?_⟩
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, hz]
  rw [← mul_assoc, ← comm _ hcT _ ((ElementCentralizer _).mul_mem ((ElementCentralizer _).inv_mem hcT) t.2), mul_inv_cancel_left]
end SimpleTraceFormula.Desc
open SimpleTraceFormula.Desc in
theorem SimpleTraceFormula.localTwistedProperness_holds : SimpleTraceFormula.LocalTwistedCentraliserProperties := fun _ _ _ _ _ _ _ _ _ e _ _ _ hn hd _ _ => ⟨isClosedEmbedding_baseChangeGL e hd, fun γ hγ δ h1 h2 =>
  ⟨twistedConjugation_proper e hn hd hγ h1 h2, fun t ht => SupercuspidalOrbitalVanishing.elementCentralizer_comm_local hn (sep_j e hγ) _ (Subgroup.mem_centralizer_singleton_iff.2 h1.eq) _
      (Subgroup.mem_centralizer_singleton_iff.2 (by rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.1 ht])),
    fun _ h1' h2' => hilbert90_twisted_conj_of_norm_eq e hn hd hγ h1 h2 h1' h2'⟩⟩
end
end
section
open scoped NumberField
open Finset
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace SimpleTraceFormula.Unit
open SimpleTraceFormula.AdelicGroupAwayFromS (Ov)
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d)
theorem ι_int (hd : 0 < d) {x : Fv F u} : ‖e.ι x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [e.nι]; exact pow_le_one_iff_of_nonneg (norm_nonneg _) hd.ne'
def ιO (hd : 0 < d) : Ov u →+* Ov w where
  toFun x := ⟨e.ι x, (SymplecticTransfer.mem_int_iff _).2 ((ι_int e hd).2 ((SymplecticTransfer.mem_int_iff _).1 x.2))⟩
  map_one' := Subtype.ext (map_one e.ι)
  map_mul' a b := Subtype.ext (map_mul e.ι _ _)
  map_zero' := Subtype.ext (map_zero e.ι)
  map_add' a b := Subtype.ext (map_add e.ι _ _)
def sO : Ov w ≃+* Ov w where
  toFun x := ⟨e.s x, (SymplecticTransfer.mem_int_iff _).2 (by rw [e.ns]; exact (SymplecticTransfer.mem_int_iff _).1 x.2)⟩
  invFun x := ⟨e.s.symm x, (SymplecticTransfer.mem_int_iff _).2 (by
    rw [← e.ns, RingEquiv.apply_symm_apply]; exact (SymplecticTransfer.mem_int_iff _).1 x.2)⟩
  left_inv x := Subtype.ext (e.s.symm_apply_apply _)
  right_inv x := Subtype.ext (e.s.apply_symm_apply _)
  map_mul' a b := Subtype.ext (map_mul e.s _ _)
  map_add' a b := Subtype.ext (map_add e.s _ _)
theorem galoisIntegers_val (x : Ov w) : (sO e x : Fv L w) = e.s x := rfl
theorem ιO_val (hd : 0 < d) (x : Ov u) : (ιO e hd x : Fv L w) = e.ι x := rfl
theorem galoisIntegers_pow_val (k : ℕ) (x : Ov w) : (((sO e) ^ k) x : Fv L w) = (e.s ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact ih (sO e x)
theorem galoisIntegers_pow_degree : (sO e) ^ d = 1 := RingEquiv.ext fun x => Subtype.ext (by rw [galoisIntegers_pow_val, SimpleTraceFormula.Desc.s_pow]; rfl)
theorem fix_O (hd : 0 < d) {x : Ov w} (h : sO e x = x) : ∃ z, ιO e hd z = x := by
  obtain ⟨z, hz⟩ := (e.fix x).1 (congrArg Subtype.val h)
  refine ⟨⟨z, (SymplecticTransfer.mem_int_iff _).2 ((ι_int e hd).1 ?_)⟩, Subtype.ext hz⟩
  rw [show e.ι z = (x : Fv L w) from hz]; exact (SymplecticTransfer.mem_int_iff _).1 x.2
theorem unit_of_norm {v : Pl L} {x : Ov v} (h : ‖(x : Fv L v)‖ = 1) : IsUnit x := by
  have h0 : (x : Fv L v) ≠ 0 := fun h' => by rw [h', norm_zero] at h; exact zero_ne_one h
  refine IsUnit.of_mul_eq_one (⟨(x : Fv L v)⁻¹, (SymplecticTransfer.mem_int_iff _).2 (by rw [norm_inv, h, inv_one])⟩ : Ov v) (Subtype.ext ?_)
  exact mul_inv_cancel₀ h0
theorem unit_of_norm' {v : Pl F} {x : Ov v} (h : ‖(x : Fv F v)‖ = 1) : IsUnit x := by
  have h0 : (x : Fv F v) ≠ 0 := fun h' => by rw [h', norm_zero] at h; exact zero_ne_one h
  refine IsUnit.of_mul_eq_one (⟨(x : Fv F v)⁻¹, (SymplecticTransfer.mem_int_iff _).2 (by rw [norm_inv, h, inv_one])⟩ : Ov v) (Subtype.ext ?_)
  exact mul_inv_cancel₀ h0
theorem ιO_loc (hd : 0 < d) : IsLocalHom (ιO e hd) := ⟨fun a ha => by
  have h1 := SimpleTraceFormula.AdelicGroupAwayFromS.norm_unit ha
  rw [ιO_val, e.nι] at h1
  exact unit_of_norm' ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne').1 h1)⟩
theorem exists_y (hp : d.Prime) (hq : SymplecticTransfer.qv w = SymplecticTransfer.qv u ^ d) : ∃ y : Ov w, IsUnit (sO e y - y) := by
  classical
  by_contra hcon
  simp only [not_exists] at hcon
  have hd := hp.pos
  have := ιO_loc e hd
  let rw' := IsLocalRing.residue (Ov w)
  have h1 : ∀ x, rw' (sO e x) = rw' x := fun x => by
    have : rw' (sO e x - x) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 (hcon x))
    rwa [map_sub, sub_eq_zero] at this
  have h2 : ∀ i x, rw' ((sO e ^ i) x) = rw' x := fun i x => by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [pow_succ]; exact (ih (sO e x)).trans (h1 x)
  let φ : IsLocalRing.ResidueField (Ov u) →+* IsLocalRing.ResidueField (Ov w) := IsLocalRing.ResidueField.map (ιO e hd)
  have hφ : ∀ z, φ (IsLocalRing.residue _ z) = rw' (ιO e hd z) := fun z => rfl
  have hfu : Finite (IsLocalRing.ResidueField (Ov u)) := LocalHarmonicAnalysis.JacquetGenericSupport.res_fin u
  have hfw : Finite (IsLocalRing.ResidueField (Ov w)) := LocalHarmonicAnalysis.JacquetGenericSupport.res_fin w
  have hs : Function.Surjective φ := fun yb => by
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective yb
    change ∃ a, φ a = rw' y
    obtain ⟨z, hz⟩ := fix_O e hd (tr_fix (sO e) (galoisIntegers_pow_degree e) y)
    obtain ⟨z', hz'⟩ := fix_O e hd (map_cyclicNorm_eq_self (sO e) (galoisIntegers_pow_degree e) y)
    have e1 : φ (IsLocalRing.residue _ z) = d * rw' y := by
      rw [hφ, hz, map_sum, Finset.sum_congr rfl (fun i _ => h2 i y)]; simp
    have e2 : φ (IsLocalRing.residue _ z') = rw' y ^ d := by
      rw [hφ, hz', CyclicNorm, map_prod, Finset.prod_congr rfl (fun i _ => h2 i y)]; simp
    by_cases h0 : ((d : ℕ) : IsLocalRing.ResidueField (Ov w)) = 0
    · have hc : ringChar (IsLocalRing.ResidueField (Ov w)) = d := CharP.ringChar_of_prime_eq_zero hp h0
      have : CharP (IsLocalRing.ResidueField (Ov w)) d := hc ▸ ringChar.charP _
      have : CharP (IsLocalRing.ResidueField (Ov u)) d := (RingHom.charP_iff φ φ.injective d).2 this
      have : Fact d.Prime := ⟨hp⟩
      have : ExpChar (IsLocalRing.ResidueField (Ov u)) d := ExpChar.prime hp
      have : ExpChar (IsLocalRing.ResidueField (Ov w)) d := ExpChar.prime hp
      obtain ⟨x, hx⟩ := Finite.surjective_of_injective (frobenius (IsLocalRing.ResidueField (Ov u)) d).injective (IsLocalRing.residue _ z')
      refine ⟨x, ?_⟩
      have hx' : x ^ d = IsLocalRing.residue _ z' := by rw [← frobenius_def]; exact hx
      have e3 : (rw' y - φ x) ^ d = 0 := by
        have e4 : (rw' y - φ x) ^ d = rw' y ^ d - φ x ^ d :=
          sub_pow_char (R := IsLocalRing.ResidueField (Ov w)) (p := d) _ _
        rw [e4, ← map_pow φ, hx', e2, sub_self]
      exact (sub_eq_zero.1 (pow_eq_zero_iff hp.ne_zero |>.1 e3)).symm
    · refine ⟨IsLocalRing.residue _ z * (d : IsLocalRing.ResidueField (Ov u))⁻¹, ?_⟩
      rw [map_mul, map_inv₀, map_natCast, e1, mul_comm (d : IsLocalRing.ResidueField (Ov w)), mul_assoc,
        mul_inv_cancel₀ h0, mul_one]
  have hle := Nat.card_le_card_of_surjective φ hs
  rw [AutomorphyLiftingStatement.card_res, AutomorphyLiftingStatement.card_res] at hle
  have h3 : (Ideal.absNorm w.asIdeal : ℝ) = (Ideal.absNorm u.asIdeal : ℝ) ^ d := hq
  have h4 : Ideal.absNorm w.asIdeal = Ideal.absNorm u.asIdeal ^ d := by exact_mod_cast h3
  have h5 : 1 < Ideal.absNorm u.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm u
  rw [h4] at hle
  have h6 := Nat.pow_le_pow_right (by omega : 0 < Ideal.absNorm u.asIdeal) (hp.two_le)
  nlinarith
end SimpleTraceFormula.Unit
end
end
section
open scoped NumberField Topology
open Finset Polynomial Matrix Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
noncomputable section
namespace SimpleTraceFormula.Unit
open SimpleTraceFormula.AdelicGroupAwayFromS (Ov)
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d n : ℕ}
  (e : LocalCyclicExtension u w d)
instance compactSpace_localIntegers₂ : CompactSpace (Ov w) := by
  have : ((Ov w : Set (Fv L w))) = {x : Fv L w | ‖x‖ ≤ 1} := Set.ext fun x => SymplecticTransfer.mem_int_iff x
  exact isCompact_iff_compactSpace.1 (this ▸ SymplecticTransfer.isCompact_int w)
def NormBoundedIdeal (w : Pl L) (r : ℝ) (hr : 0 ≤ r) : Ideal (Ov w) where
  carrier := {x | ‖(x : Fv L w)‖ ≤ r}
  zero_mem' := by simpa using hr
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  smul_mem' c x hx := by
    change ‖(c : Fv L w) * x‖ ≤ r
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((SymplecticTransfer.mem_int_iff _).1 c.2)).trans hx
theorem mem_normBoundedIdeal {r : ℝ} {hr : 0 ≤ r} {x : Ov w} : x ∈ NormBoundedIdeal w r hr ↔ ‖(x : Fv L w)‖ ≤ r := Iff.rfl
theorem finite_quotient_normBoundedIdeal {r : ℝ} (hr : 0 < r) : Finite (Ov w ⧸ NormBoundedIdeal w r hr.le) := by
  have ho : IsOpen ((NormBoundedIdeal w r hr.le).toAddSubgroup : Set (Ov w)) := by
    have : ((NormBoundedIdeal w r hr.le).toAddSubgroup : Set (Ov w)) = Subtype.val ⁻¹' Metric.closedBall (0 : Fv L w) r := by
      ext x; simp [mem_normBoundedIdeal]
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ hr.ne').preimage continuous_subtype_val
  exact AddSubgroup.quotient_finite_of_isOpen _ ho
theorem aeval_conj {K : Type} [Field K] (x : GL (Fin n) K) (M : Matrix (Fin n) (Fin n) K) (q : K[X]) :
    (x⁻¹).val * aeval M q * x.val = aeval ((x⁻¹).val * M * x.val) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, mul_add, add_mul, hp, hq]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial]
    have e1 : ∀ k : ℕ, ((x⁻¹).val * M * x.val) ^ k = (x⁻¹).val * M ^ k * x.val := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        have : x.val * (x⁻¹).val = 1 := Units.mul_inv x
        calc _ = (x⁻¹).val * M ^ k * (x.val * (x⁻¹).val) * M * x.val := by noncomm_ring
          _ = _ := by rw [this, mul_one]; noncomm_ring
    rw [e1]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul]
theorem aeval_comm {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (q : R[X]) : M * aeval M q = aeval M q * M := by
  have : aeval M (X * q) = aeval M (q * X) := by rw [mul_comm]
  simpa only [map_mul, aeval_X] using this
theorem det_conj {K : Type} [Field K] (x y : GL (Fin n) K) : (x⁻¹ * y * x).val.det = y.val.det := by
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, Units.mul_inv_of_eq rfl]
  simp
variable (hp : d.Prime) (hq : SymplecticTransfer.qv w = SymplecticTransfer.qv u ^ d)
include hp hq
theorem approx (g : GLv (Fin n) u) (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n)) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ δ : GLv (Fin n) w, δ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧ Commute δ (e.j n g) ∧
      (∀ x : GLv (Fin n) w, x⁻¹ * e.j n g * x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) → x⁻¹ * δ * x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) ∧
      ∀ a b, ‖((nrm (e.θ n) d δ).val - (e.j n g).val) a b‖ ≤ r := by
  classical
  have hd := hp.pos
  obtain ⟨y, hy⟩ := exists_y e hp hq
  obtain ⟨c, hc⟩ := tr_one (sO e) hp (galoisIntegers_pow_degree e) hy
  have hint := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hg)
  let φ : Ov w →+* Fv L w := algebraMap (Ov w) (Fv L w)
  have hφ : Function.Injective φ := Subtype.val_injective
  let g₀ : Matrix (Fin n) (Fin n) (Ov u) := of fun a b => ⟨g.val a b, (SymplecticTransfer.mem_int_iff _).2 (hint.1 a b)⟩
  let M : Matrix (Fin n) (Fin n) (Ov w) := g₀.map (ιO e hd)
  have hMφ : M.map φ = (e.j n g).val := by ext a b; rfl
  have hfixO : ∀ a b, sO e (M a b) = M a b := fun a b => Subtype.ext (SimpleTraceFormula.Desc.s_ι e (g.val a b))
  have hM : M.map (sO e) = M := Matrix.ext fun a b => hfixO a b
  have hMi : ∀ i : ℕ, M.map (sO e ^ i : Ov w ≃+* Ov w) = M := fun i =>
    Matrix.ext fun a b => pow_apply_eq_self_of_fixed₂ (sO e) (hfixO a b) i
  have hdet : ‖φ M.det‖ = 1 := by
    rw [RingHom.map_det]
    change ‖(M.map φ).det‖ = 1
    rw [hMφ, show (e.j n g).val.det = e.ι g.val.det from (RingHom.map_det e.ι g.val).symm, e.nι, hint.2, one_pow]
  have hu : IsUnit M.det := unit_of_norm hdet
  have hI : ∀ x, x ∈ NormBoundedIdeal w r hr.le ↔ sO e x ∈ NormBoundedIdeal w r hr.le := fun x => by
    rw [mem_normBoundedIdeal, mem_normBoundedIdeal, galoisIntegers_val, e.ns]
  have := finite_quotient_normBoundedIdeal (w := w) hr
  obtain ⟨p, hpI⟩ := mat_norm (sO e) hp (galoisIntegers_pow_degree e) hy hc (NormBoundedIdeal w r hr.le) hI M hM hu
  let Qk : ℕ → (Ov w)[X] := fun k => ∏ i ∈ range k, Polynomial.mapEquiv (sO e ^ i) p
  let A0 := aeval M p
  have hAi : ∀ i : ℕ, A0.map (sO e ^ i : Ov w ≃+* Ov w) = aeval M (Polynomial.mapEquiv (sO e ^ i) p) := fun i => by
    have := aeval_map_mat ((sO e ^ i : Ov w ≃+* Ov w) : Ov w →+* Ov w) M p
    have h2 : M.map ((sO e ^ i : Ov w ≃+* Ov w) : Ov w →+* Ov w) = M := hMi i
    rw [h2] at this
    exact this
  have hdetk : ∀ k, (aeval M (Qk k)).det = ∏ i ∈ range k, (sO e ^ i) A0.det := fun k => by
    induction k with
    | zero => simp [Qk]
    | succ k ih =>
      simp only [Qk] at ih ⊢
      rw [Finset.prod_range_succ, map_mul, det_mul, ih, Finset.prod_range_succ, ← hAi k]
      congr 1
      exact (RingHom.map_det ((sO e ^ k : Ov w ≃+* Ov w) : Ov w →+* Ov w) A0).symm
  have hdiff : ∀ a b, (aeval M (Qk d) - M) a b ∈ NormBoundedIdeal w r hr.le := hpI
  let ψ := Ideal.Quotient.mk (NormBoundedIdeal w r hr.le)
  have hXM : (aeval M (Qk d)).det - M.det ∈ NormBoundedIdeal w r hr.le := by
    refine Ideal.Quotient.eq.1 ?_
    change ψ _ = ψ _
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext a b
    exact Ideal.Quotient.eq.2 (hdiff a b)
  have hle : NormBoundedIdeal w r hr.le ≤ IsLocalRing.maximalIdeal (Ov w) := fun x hx =>
    (IsLocalRing.mem_maximalIdeal _).2 fun hu' => by
      have := SimpleTraceFormula.AdelicGroupAwayFromS.norm_unit hu'
      have h2 : ‖(x : Fv L w)‖ ≤ r := hx
      linarith
  have hXu : IsUnit (aeval M (Qk d)).det := by
    by_contra hnu
    have h1 : (aeval M (Qk d)).det ∈ IsLocalRing.maximalIdeal (Ov w) := (IsLocalRing.mem_maximalIdeal _).2 hnu
    have h2 := Ideal.sub_mem _ h1 (hle hXM)
    rw [sub_sub_cancel] at h2
    exact (IsLocalRing.mem_maximalIdeal _).1 h2 hu
  have hA0 : IsUnit A0.det := by
    rw [hdetk, IsUnit.prod_iff] at hXu
    exact hXu 0 (by simpa using hd)
  let δ : GLv (Fin n) w := GeneralLinearGroup.map φ (nonsingInvUnit A0 hA0)
  have hδ : δ.val = A0.map φ := rfl
  have hval : ∀ k, (nrm (e.θ n) k δ).val = (aeval M (Qk k)).map φ := fun k => by
    induction k with
    | zero =>
      simp only [SimpleTraceFormula.Desc.nrm_zero, Qk, Finset.range_zero, Finset.prod_empty, map_one, Units.val_one]
      exact (Matrix.map_one φ (map_zero φ) (map_one φ)).symm
    | succ k ih =>
      have e1 : Qk (k + 1) = Polynomial.mapEquiv (sO e ^ k) p * Qk k := by
        simp only [Qk]; rw [Finset.prod_range_succ, mul_comm]
      rw [SimpleTraceFormula.Desc.nrm_succ, Units.val_mul, ih, e1, map_mul, Matrix.map_mul, SimpleTraceFormula.Desc.galoisGL_iterate_val, hδ, ← hAi k]
      congr 1
      exact Matrix.ext fun a b => (galoisIntegers_pow_val e k (A0 a b)).symm
  have hδdet : ‖δ.val.det‖ = 1 := by
    rw [hδ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact SimpleTraceFormula.AdelicGroupAwayFromS.norm_unit hA0
  refine ⟨δ, SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun a b => (SymplecticTransfer.mem_int_iff _).1 (A0 a b).2, hδdet⟩, ?_, fun x hx => ?_, fun a b => ?_⟩
  · refine Units.ext ?_
    change A0.map φ * (e.j n g).val = (e.j n g).val * A0.map φ
    rw [← hMφ, ← Matrix.map_mul, ← Matrix.map_mul, aeval_comm]
  · have hY := SymplecticTransfer.mem_integralGL_iff_norm_det.1 hx
    let Y₀ : Matrix (Fin n) (Fin n) (Ov w) := of fun a b => ⟨_, (SymplecticTransfer.mem_int_iff _).2 (hY.1 a b)⟩
    have hY₀ : Y₀.map φ = (x⁻¹ * e.j n g * x).val := by ext a b; rfl
    have e1 : (x⁻¹ * δ * x).val = (aeval Y₀ p).map φ := by
      rw [aeval_map_mat, hY₀, Units.val_mul, Units.val_mul, hδ, aeval_map_mat, hMφ, aeval_conj]
      rfl
    refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, by rw [det_conj]; exact hδdet⟩
    rw [e1]
    exact (SymplecticTransfer.mem_int_iff _).1 (aeval Y₀ p a b).2
  · rw [hval, ← hMφ]
    exact hdiff a b
theorem norm_inert (g : GLv (Fin n) u) (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n)) :
    ∃ δ : GLv (Fin n) w, Commute δ (e.j n g) ∧ nrm (e.θ n) d δ = e.j n g ∧
      ∀ x : GLv (Fin n) w, x⁻¹ * e.j n g * x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) → x⁻¹ * δ * x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  have hd := hp.pos
  have hlg := @gl_borel L _ _ w n
  have : T2Space (GLv (Fin n) w) := hlg.toT2Space
  have : SecondCountableTopology (GLv (Fin n) w) := hlg.toSecondCountableTopology
  have : IsTopologicalGroup (GLv (Fin n) w) := hlg.toIsTopologicalGroup
  let W : Set (GLv (Fin n) w) := (SymplecticTransfer.IntegralGLSubgroup w (Fin n) : Set (GLv (Fin n) w)) ∩
    ({δ | δ * e.j n g = e.j n g * δ} ∩ ⋂ x : GLv (Fin n) w, {δ | x⁻¹ * e.j n g * x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) →
      x⁻¹ * δ * x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)})
  have hKc : IsClosed (SymplecticTransfer.IntegralGLSubgroup w (Fin n) : Set (GLv (Fin n) w)) := SymplecticTransfer.integralGLSubgroup_compact.isClosed
  have hWc : IsCompact W := SymplecticTransfer.integralGLSubgroup_compact.inter_right (by
    refine (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)).inter
      (isClosed_iInter fun x => ?_)
    by_cases h : x⁻¹ * e.j n g * x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)
    · simp only [h, true_imp_iff]
      exact hKc.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    · simp only [h, false_imp_iff, Set.setOf_true, isClosed_univ])
  have hNc : Continuous (nrm (e.θ n) d) := SimpleTraceFormula.Desc.nrm_cont (SimpleTraceFormula.Desc.θ_cont e) d
  have hr : ∀ k : ℕ, ∃ δ ∈ W, ∀ a b, ‖((nrm (e.θ n) d δ).val - (e.j n g).val) a b‖ ≤ (1 / 2) ^ (k + 1) := fun k => by
    obtain ⟨δ, h1, h2, h3, h4⟩ := approx e hp hq g hg (r := (1 / 2) ^ (k + 1)) (by positivity)
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    exact ⟨δ, ⟨h1, h2.eq, Set.mem_iInter.2 fun x => h3 x⟩, h4⟩
  choose δ hδW hδ using hr
  obtain ⟨z, ⟨δ₀, hδ₀, rfl⟩, φ, hφ, hlim⟩ := (hWc.image hNc).tendsto_subseq (x := fun k => nrm (e.θ n) d (δ k))
    fun k => ⟨_, hδW k, rfl⟩
  have h1 : Tendsto (fun k => (nrm (e.θ n) d (δ (φ k))).val) atTop (𝓝 (nrm (e.θ n) d δ₀).val) :=
    (Units.continuous_val.tendsto _).comp hlim
  have h0 : Tendsto (fun k : ℕ => ((1 / 2 : ℝ)) ^ (φ k + 1)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)).comp
      hφ.tendsto_atTop
  have h2 : Tendsto (fun k => (nrm (e.θ n) d (δ (φ k))).val) atTop (𝓝 (e.j n g).val) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h0)
    exact hδ (φ k) a b
  have h3 : nrm (e.θ n) d δ₀ = e.j n g := Units.ext (tendsto_nhds_unique h1 h2)
  exact ⟨δ₀, hδ₀.2.1, h3, fun x hx => (Set.mem_iInter.1 hδ₀.2.2 x) hx⟩
end SimpleTraceFormula.Unit
end
end
section
open scoped NumberField Topology
open Finset Polynomial Matrix Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
noncomputable section
namespace SimpleTraceFormula.Unit
open SimpleTraceFormula.AdelicGroupAwayFromS (Ov)
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d n : ℕ}
  (e : LocalCyclicExtension u w d)
theorem norm_mulVec_le_one_of_integral {A : Matrix (Fin n) (Fin n) (Fv L w)} (hA : SymplecticTransfer.IsIntegralMatrix₃ w A) {v : Fin n → Fv L w} (hv : ∀ i, ‖v i‖ ≤ 1)
    (i : Fin n) : ‖(A *ᵥ v) i‖ ≤ 1 := by
  rw [← SymplecticTransfer.mem_int_iff]
  refine Subring.sum_mem (Ov w).toSubring fun j _ => Subring.mul_mem _ ?_ ?_
  · exact (SymplecticTransfer.mem_int_iff _).2 (hA i j)
  · exact (SymplecticTransfer.mem_int_iff _).2 (hv j)
def Lam (x : GLv (Fin n) w) : Set (Fin n → Fv L w) := {v | ∀ i, ‖((x⁻¹).val *ᵥ v) i‖ ≤ 1}
variable {e}
theorem Lam_add {x : GLv (Fin n) w} {v v' : Fin n → Fv L w} (h : v ∈ Lam x) (h' : v' ∈ Lam x) : v + v' ∈ Lam x := fun i => by
  rw [mulVec_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i) (h' i))
theorem Lam_smul {x : GLv (Fin n) w} {v : Fin n → Fv L w} {a : Fv L w} (ha : ‖a‖ ≤ 1) (h : v ∈ Lam x) : a • v ∈ Lam x := fun i => by
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_one₀ ha (norm_nonneg _) (h i)
theorem Lam_sum {x : GLv (Fin n) w} {ι : Type} (I : Finset ι) (f : ι → Fin n → Fv L w) (h : ∀ i ∈ I, f i ∈ Lam x) :
    ∑ i ∈ I, f i ∈ Lam x := by
  classical
  induction I using Finset.induction_on with
  | empty => intro i; simp
  | insert a I ha ih =>
    rw [Finset.sum_insert ha]
    exact Lam_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem Lam_s {x : GLv (Fin n) w} (hx : (e.θ n x)⁻¹ * x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) {v : Fin n → Fv L w} (h : v ∈ Lam x) :
    (fun i => e.s (v i)) ∈ Lam x := fun i => by
  have hk := (SymplecticTransfer.mem_integralGLSubgroup.1 hx).2
  have e1 : (x⁻¹).val *ᵥ (fun i => e.s (v i)) = (((e.θ n x)⁻¹ * x)⁻¹).val *ᵥ (fun i => e.s (((x⁻¹).val *ᵥ v) i)) := by
    have e2 : (fun i => e.s (((x⁻¹).val *ᵥ v) i)) = (e.θ n x⁻¹).val *ᵥ (fun i => e.s (v i)) := by
      have := RingHom.map_mulVec (e.s : Fv L w →+* Fv L w) (x⁻¹).val v
      exact funext fun i => this i
    rw [e2, mulVec_mulVec, ← Units.val_mul]
    congr 2
    simp
  rw [e1]
  exact norm_mulVec_le_one_of_integral hk (fun j => by rw [e.ns]; exact h j) i
theorem Lam_pow {x : GLv (Fin n) w} (hx : (e.θ n x)⁻¹ * x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) {v : Fin n → Fv L w} (h : v ∈ Lam x) (k : ℕ) :
    (fun i => (e.s ^ k) (v i)) ∈ Lam x := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih => rw [pow_succ]; exact ih (Lam_s hx h)
theorem int_of_Lam {x : GLv (Fin n) w} (hI : SymplecticTransfer.IsIntegralMatrix₃ w x.val) {v : Fin n → Fv L w} (h : v ∈ Lam x) (i : Fin n) : ‖v i‖ ≤ 1 := by
  have : v = x.val *ᵥ ((x⁻¹).val *ᵥ v) := by
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel]; simp
  rw [this]
  exact norm_mulVec_le_one_of_integral hI h i
variable (e) (hp : d.Prime) (hq : SymplecticTransfer.qv w = SymplecticTransfer.qv u ^ d)
include hp hq
theorem h1k_int (x : GLv (Fin n) w) (hx : (e.θ n x)⁻¹ * x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (hI : SymplecticTransfer.IsIntegralMatrix₃ w x.val) {c : Ov u} (hc : c ≠ 0)
    (hcx : SymplecticTransfer.IsIntegralMatrix₃ w ((e.ι c) • (x⁻¹).val)) : ∃ h : GLv (Fin n) u, ∃ κ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), x = e.j n h * κ := by
  classical
  have hd := hp.pos
  obtain ⟨y, hy⟩ := exists_y e hp hq
  obtain ⟨Nn, a, ha⟩ := gal (sO e) hp (galoisIntegers_pow_degree e) hy
  let J : (Fin n → Ov u) → Fin n → Fv L w := fun z i => e.ι (z i)
  have hJadd : ∀ z z', J (z + z') = J z + J z' := fun z z' => funext fun i => map_add e.ι _ _
  have hJsmul : ∀ (a : Ov u) z, J (a • z) = e.ι a • J z := fun a z => funext fun i => map_mul e.ι _ _
  let N : Submodule (Ov u) (Fin n → Ov u) :=
    { carrier := {z | J z ∈ Lam x}
      zero_mem' := by
        have : J 0 = 0 := funext fun i => map_zero e.ι
        change J 0 ∈ Lam x
        rw [this]; intro i; simp
      add_mem' := fun {z z'} h h' => by
        change J (z + z') ∈ Lam x
        rw [hJadd]; exact Lam_add h h'
      smul_mem' := fun a z h => by
        change J (a • z) ∈ Lam x
        rw [hJsmul]
        exact Lam_smul ((ι_int e hd).2 ((SymplecticTransfer.mem_int_iff _).1 a.2)) h }
  have hJint : ∀ z i, ‖J z i‖ ≤ 1 := fun z i => (ι_int e hd).2 ((SymplecticTransfer.mem_int_iff _).1 (z i).2)
  have hcN : ∀ z : Fin n → Ov u, c • z ∈ N := fun z i => by
    change ‖((x⁻¹).val *ᵥ J (c • z)) i‖ ≤ 1
    rw [hJsmul, mulVec_smul, ← smul_mulVec]
    exact norm_mulVec_le_one_of_integral hcx (hJint z) i
  obtain ⟨B, hB0, hBN, hBv⟩ := lat_basis N hc hcN
  let φu : Ov u →+* Fv F u := algebraMap (Ov u) (Fv F u)
  let Bf : Matrix (Fin n) (Fin n) (Fv F u) := B.map φu
  have hBf : Bf.det ≠ 0 := by
    have : Bf.det = φu B.det := (RingHom.map_det φu B).symm
    rw [this]; exact fun h => hB0 (Subtype.val_injective h)
  let H : GLv (Fin n) u := GeneralLinearGroup.mkOfDetNeZero Bf hBf
  let Bw : Matrix (Fin n) (Fin n) (Fv L w) := (e.j n H).val
  let ιφ : Ov u →+* Fv L w := e.ι.comp φu
  have hBJ : ∀ z, Bw *ᵥ J z = J (B *ᵥ z) := fun z =>
    funext fun i => (RingHom.map_mulVec ιφ B z i).symm
  have c1 : ∀ z, Bw *ᵥ J z ∈ Lam x := fun z => by rw [hBJ]; exact hBN z
  have nsk : ∀ (k : ℕ) (t : Fv L w), ‖(e.s ^ k) t‖ = ‖t‖ := fun k t => by
    induction k generalizing t with
    | zero => rfl
    | succ k ih => rw [pow_succ]; exact (ih (e.s t)).trans (e.ns t)
  let ŷ : Fv L w := y
  have hŷ : ‖ŷ‖ ≤ 1 := (SymplecticTransfer.mem_int_iff _).1 y.2
  have ha' : ∀ k < d, ∑ i ∈ range Nn, (a i : Fv L w) * (e.s ^ k) (ŷ ^ i) = if k = 0 then 1 else 0 := fun k hk => by
    have := congrArg Subtype.val (ha k hk)
    have e2 : ∀ i, (((sO e ^ k) (y ^ i) : Ov w) : Fv L w) = (e.s ^ k) (ŷ ^ i) := fun i => galoisIntegers_pow_val e k (y ^ i)
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, e2] at this
    rw [this]; split_ifs <;> rfl
  have c2 : ∀ v ∈ Lam x, ∃ ξ : Fin n → Fv L w, (∀ i, ‖ξ i‖ ≤ 1) ∧ v = Bw *ᵥ ξ := fun v hv => by
    let t : ℕ → Fin n → Fv L w := fun i l => ∑ k ∈ range d, (e.s ^ k) (ŷ ^ i * v l)
    have ht : ∀ i, t i ∈ Lam x := fun i => by
      have : t i = ∑ k ∈ range d, ((e.s ^ k) (ŷ ^ i)) • (fun l => (e.s ^ k) (v l)) := by
        refine funext fun l => ?_
        simp only [t, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [this]
      refine Lam_sum _ _ fun k _ => Lam_smul ?_ (Lam_pow hx hv k)
      rw [nsk, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hŷ
    have hz : ∀ i, ∃ ξ : Fin n → Ov u, t i = Bw *ᵥ J ξ := fun i => by
      have h1 : ∀ l, ∃ z : Ov u, e.ι z = t i l := fun l => by
        obtain ⟨z, hz⟩ := (e.fix (t i l)).1 (tr_fix e.s (SimpleTraceFormula.Desc.s_pow e) _)
        refine ⟨⟨z, (SymplecticTransfer.mem_int_iff _).2 ((ι_int e hd).1 ?_)⟩, hz⟩
        rw [show e.ι z = t i l from hz]; exact int_of_Lam hI (ht i) l
      choose z hz using h1
      have hzN : J z ∈ Lam x := by rw [show J z = t i from funext hz]; exact ht i
      obtain ⟨ξ, rfl⟩ := hBv z hzN
      exact ⟨ξ, by rw [hBJ]; exact (funext hz).symm⟩
    choose ξ hξ using hz
    refine ⟨∑ i ∈ range Nn, (a i : Fv L w) • J (ξ i), fun l => ?_, ?_⟩
    · rw [Finset.sum_apply, ← SymplecticTransfer.mem_int_iff]
      refine Subring.sum_mem (Ov w).toSubring fun i _ => Subring.mul_mem _ (a i).2 ((SymplecticTransfer.mem_int_iff _).2 (hJint _ _))
    · have e1 : Bw *ᵥ ∑ i ∈ range Nn, (a i : Fv L w) • J (ξ i) = ∑ i ∈ range Nn, (a i : Fv L w) • t i := by
        have := map_sum (Matrix.mulVecLin Bw) (fun i => (a i : Fv L w) • J (ξ i)) (range Nn)
        simp only [map_smul, Matrix.mulVecLin_apply] at this
        rw [this]
        exact Finset.sum_congr rfl fun i _ => by rw [hξ]
      rw [e1]
      refine funext fun l => ?_
      simp only [t, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, map_mul]
      rw [Finset.sum_comm]
      have e3 : ∀ k ∈ range d, ∑ i ∈ range Nn, (a i : Fv L w) * ((e.s ^ k) (ŷ ^ i) * (e.s ^ k) (v l)) =
          (if k = 0 then 1 else 0) * (e.s ^ k) (v l) := fun k hk => by
        rw [← ha' k (by simpa using hk), Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_congr rfl e3]
      simp [hd]
  have col : ∀ (A : Matrix (Fin n) (Fin n) (Fv L w)) a b, A a b = (A *ᵥ Pi.single b 1) a := fun A a b => by simp
  have hJs : ∀ b : Fin n, J (Pi.single b 1) = Pi.single b 1 := fun b => funext fun i => by
    simp only [J, Pi.single_apply]
    split_ifs
    · subst_vars; simp
    · simp
  refine ⟨H, (e.j n H)⁻¹ * x, SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun r b => ?_, fun r b => ?_⟩, by group⟩
  · have h1 : x.val *ᵥ Pi.single b 1 ∈ Lam x := fun i => by
      rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
      simp only [Pi.single_apply]
      split_ifs <;> simp
    obtain ⟨ξ, hξ, hv⟩ := c2 _ h1
    rw [col (((e.j n H)⁻¹ * x).val) r b, Units.val_mul, ← mulVec_mulVec, hv, mulVec_mulVec, ← Units.val_mul]
    change ‖(((e.j n H)⁻¹ * e.j n H).val *ᵥ ξ) r‖ ≤ 1
    rw [inv_mul_cancel, Units.val_one, one_mulVec]
    exact hξ r
  · rw [col ((((e.j n H)⁻¹ * x)⁻¹).val) r b, _root_.mul_inv_rev, inv_inv, Units.val_mul, ← mulVec_mulVec, ← hJs]
    exact c1 _ r
end SimpleTraceFormula.Unit
end
end
section
open scoped NumberField Topology
open Finset Polynomial Matrix Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
noncomputable section
namespace SimpleTraceFormula.Unit
open SimpleTraceFormula.AdelicGroupAwayFromS (Ov)
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d n : ℕ}
  (e : LocalCyclicExtension u w d)
theorem scale (hd : 0 < d) (x : GLv (Fin n) w) : ∃ (P : GLv (Fin n) u) (c : Ov u), c ≠ 0 ∧ (∀ g, P * g = g * P) ∧
    SymplecticTransfer.IsIntegralMatrix₃ w (e.j n P * x).val ∧ SymplecticTransfer.IsIntegralMatrix₃ w ((e.ι c) • ((e.j n P * x)⁻¹).val) := by
  let ϖ := SymplecticTransfer.unif u
  set t : Fv L w := e.ι ϖ.val with ht
  have hρ : ‖t‖ < 1 := by
    rw [ht, e.nι, SymplecticTransfer.norm_unif]
    exact pow_lt_one₀ (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ u).le) (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ u)) hd.ne'
  set Mx : ℝ := 1 + ∑ a, ∑ b, (‖x.val a b‖ + ‖(x⁻¹).val a b‖) with hMx
  have hs : ∀ a b, ‖x.val a b‖ + ‖(x⁻¹).val a b‖ ≤ Mx := fun a b => by
    have h1 : ‖x.val a b‖ + ‖(x⁻¹).val a b‖ ≤ ∑ b, (‖x.val a b‖ + ‖(x⁻¹).val a b‖) :=
      Finset.single_le_sum (f := fun b => ‖x.val a b‖ + ‖(x⁻¹).val a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)
    have h2 : ∑ b, (‖x.val a b‖ + ‖(x⁻¹).val a b‖) ≤ ∑ a, ∑ b, (‖x.val a b‖ + ‖(x⁻¹).val a b‖) :=
      Finset.single_le_sum (f := fun a => ∑ b, (‖x.val a b‖ + ‖(x⁻¹).val a b‖))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a)
    linarith
  have hMp : 0 < Mx := by
    have : 0 ≤ ∑ a, ∑ b, (‖x.val a b‖ + ‖(x⁻¹).val a b‖) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hMp) hρ
  have hb : ∀ a b, ‖t‖ ^ m * ‖x.val a b‖ ≤ 1 ∧ ‖t‖ ^ m * ‖(x⁻¹).val a b‖ ≤ 1 := fun a b => by
    have h1 : ‖t‖ ^ m * Mx ≤ 1 := by
      calc ‖t‖ ^ m * Mx ≤ Mx⁻¹ * Mx := by gcongr
        _ = 1 := inv_mul_cancel₀ hMp.ne'
    have h2 := hs a b
    have h3 : 0 ≤ ‖t‖ ^ m := by positivity
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ h3) h1
      linarith [norm_nonneg ((x⁻¹).val a b)]
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ h3) h1
      linarith [norm_nonneg (x.val a b)]
  let P : GLv (Fin n) u := GeneralLinearGroup.scalar (Fin n) (ϖ ^ m)
  have hPv : ∀ p : (Fv F u)ˣ, (e.j n (GeneralLinearGroup.scalar (Fin n) p)).val = (e.ι p.val) • (1 : Matrix (Fin n) (Fin n) (Fv L w)) := fun p => by
    refine Matrix.ext fun a b => ?_
    change e.ι ((Matrix.scalar (Fin n) p.1) a b) = _
    rw [Matrix.scalar_apply, diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  have htm : e.ι ((ϖ ^ m : (Fv F u)ˣ)).val = t ^ m := by
    rw [Units.val_pow_eq_pow_val, map_pow]
  have htn : t ≠ 0 := (map_ne_zero e.ι).2 ϖ.ne_zero
  have hinv : e.ι (((ϖ ^ m)⁻¹ : (Fv F u)ˣ)).val = (t ^ m)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, htm]
  have hϖ : ‖ϖ.val‖ ≤ 1 := by
    rw [SymplecticTransfer.norm_unif]; exact inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ u).le
  let c : Ov u := ⟨ϖ.val ^ (2 * m), (SymplecticTransfer.mem_int_iff _).2 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hϖ)⟩
  have hcι : e.ι (c : Fv F u) = t ^ (2 * m) := map_pow e.ι _ _
  refine ⟨P, c, fun h => pow_ne_zero _ ϖ.ne_zero (congrArg Subtype.val h), fun g => GeneralLinearGroup.scalar_commute _ g, ?_, ?_⟩
  · intro a b
    rw [Units.val_mul, hPv, htm, Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow]
    exact (hb a b).1
  · intro a b
    have hPi : (e.j n P)⁻¹ = e.j n (GeneralLinearGroup.scalar (Fin n) (ϖ ^ m)⁻¹) := by
      rw [← map_inv, ← map_inv]
    rw [_root_.mul_inv_rev, hPi, Units.val_mul, hPv, hinv, Matrix.mul_smul, mul_one, smul_smul, hcι,
      show t ^ (2 * m) * (t ^ m)⁻¹ = t ^ m by
        rw [two_mul, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ htn), mul_one],
      Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow]
    exact (hb a b).2
variable (hp : d.Prime) (hq : SymplecticTransfer.qv w = SymplecticTransfer.qv u ^ d)
include hp hq
theorem h1k (x : GLv (Fin n) w) (hx : (e.θ n x)⁻¹ * x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) :
    ∃ h : GLv (Fin n) u, ∃ κ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), x = e.j n h * κ := by
  obtain ⟨P, c, hc, -, h1, h2⟩ := scale e hp.pos x
  obtain ⟨h, κ, hκ, he⟩ := h1k_int e hp hq (e.j n P * x) (by
    rw [map_mul, SimpleTraceFormula.Desc.θ_j]
    convert hx using 1
    group) h1 hc h2
  exact ⟨P⁻¹ * h, κ, hκ, by rw [map_mul, mul_assoc, ← he, map_inv]; group⟩
omit hq in
theorem exists_conj_mem_integralGL_of_baseChange (g : GLv (Fin n) u) (x : GLv (Fin n) w) (hx : x⁻¹ * e.j n g * x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) :
    ∃ h : GLv (Fin n) u, h⁻¹ * g * h ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) := by
  classical
  have hd := hp.pos
  obtain ⟨P, c, hc, hP, hI, hcx⟩ := scale e hd x
  set x₁ := e.j n P * x with hx₁
  have hx1 : x₁⁻¹ * e.j n g * x₁ = x⁻¹ * e.j n g * x := by
    have : (e.j n P)⁻¹ * e.j n g * e.j n P = e.j n g := by
      rw [← map_inv, ← map_mul, ← map_mul, mul_assoc, ← hP g]; simp
    rw [hx₁, _root_.mul_inv_rev]
    calc _ = x⁻¹ * ((e.j n P)⁻¹ * e.j n g * e.j n P) * x := by group
      _ = _ := by rw [this]
  rw [← hx1] at hx
  have hKst : ∀ (A : GLv (Fin n) w), x₁⁻¹ * A * x₁ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) → ∀ v ∈ Lam x₁, A.val *ᵥ v ∈ Lam x₁ := fun A hA v hv i => by
    have e1 : (x₁⁻¹).val *ᵥ (A.val *ᵥ v) = (x₁⁻¹ * A * x₁).val *ᵥ ((x₁⁻¹).val *ᵥ v) := by
      rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
      congr 2
      group
    rw [e1]
    exact norm_mulVec_le_one_of_integral (SymplecticTransfer.mem_integralGLSubgroup.1 hA).1 hv i
  let J : (Fin n → Fv F u) → Fin n → Fv L w := fun z i => e.ι (z i)
  let φu : Ov u →+* Fv F u := algebraMap (Ov u) (Fv F u)
  let J' : (Fin n → Ov u) → Fin n → Fv F u := fun z i => φu (z i)
  have hJJ : ∀ z z', J (J' (z + z')) = J (J' z) + J (J' z') := fun z z' => funext fun i => map_add e.ι _ _
  have hJs : ∀ (a : Ov u) z, J (J' (a • z)) = e.ι a • J (J' z) := fun a z => funext fun i => map_mul e.ι _ _
  have hJint : ∀ z i, ‖J (J' z) i‖ ≤ 1 := fun z i => (ι_int e hd).2 ((SymplecticTransfer.mem_int_iff _).1 (z i).2)
  let N : Submodule (Ov u) (Fin n → Ov u) :=
    { carrier := {z | J (J' z) ∈ Lam x₁}
      zero_mem' := by
        have : J (J' 0) = 0 := funext fun i => by simp [J, J']
        change J (J' 0) ∈ Lam x₁
        rw [this]; intro i; simp
      add_mem' := fun {z z'} h h' => by
        change J (J' (z + z')) ∈ Lam x₁
        rw [hJJ]; exact Lam_add h h'
      smul_mem' := fun a z h => by
        change J (J' (a • z)) ∈ Lam x₁
        rw [hJs]
        exact Lam_smul ((ι_int e hd).2 ((SymplecticTransfer.mem_int_iff _).1 a.2)) h }
  have hcN : ∀ z : Fin n → Ov u, c • z ∈ N := fun z i => by
    change ‖((x₁⁻¹).val *ᵥ J (J' (c • z))) i‖ ≤ 1
    rw [hJs, mulVec_smul, ← smul_mulVec]
    exact norm_mulVec_le_one_of_integral hcx (hJint z) i
  obtain ⟨B, hB0, hBN, hBv⟩ := lat_basis N hc hcN
  let Bf : Matrix (Fin n) (Fin n) (Fv F u) := B.map φu
  have hBf : Bf.det ≠ 0 := by
    have : Bf.det = φu B.det := (RingHom.map_det φu B).symm
    rw [this]; exact fun h => hB0 (Subtype.val_injective h)
  let H : GLv (Fin n) u := GeneralLinearGroup.mkOfDetNeZero Bf hBf
  have hHB : ∀ z, H.val *ᵥ J' z = J' (B *ᵥ z) := fun z => funext fun i => (RingHom.map_mulVec φu B z i).symm
  have hJg : ∀ (A : GLv (Fin n) u) v, J (A.val *ᵥ v) = (e.j n A).val *ᵥ J v := fun A v =>
    funext fun i => RingHom.map_mulVec e.ι A.val v i
  have key : ∀ A : GLv (Fin n) u, x₁⁻¹ * e.j n A * x₁ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) → SymplecticTransfer.IsIntegralMatrix₃ u (H⁻¹ * A * H).val := fun A hA a b => by
    have h1 : J (A.val *ᵥ J' (B *ᵥ Pi.single b 1)) ∈ Lam x₁ := by
      rw [hJg]; exact hKst _ hA _ (hBN _)
    have h2 : ∀ i, ‖(A.val *ᵥ J' (B *ᵥ Pi.single b 1)) i‖ ≤ 1 := fun i =>
      (ι_int e hd).1 (int_of_Lam hI h1 i)
    let z : Fin n → Ov u := fun i => ⟨_, (SymplecticTransfer.mem_int_iff _).2 (h2 i)⟩
    have hz : J' z = A.val *ᵥ J' (B *ᵥ Pi.single b 1) := rfl
    obtain ⟨ξ, hξ⟩ := hBv z (show J (J' z) ∈ Lam x₁ from hz ▸ h1)
    have h3 : (H⁻¹ * A * H).val *ᵥ J' (Pi.single b 1) = J' ξ := by
      rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, hHB, ← mulVec_mulVec, ← hz, hξ, ← hHB, mulVec_mulVec,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    have h4 : J' (Pi.single b 1) = Pi.single b 1 := funext fun i => by
      simp only [J', Pi.single_apply]
      split_ifs <;> simp [φu]
    rw [h4] at h3
    have h5 : (H⁻¹ * A * H).val a b = J' ξ a := by rw [← h3]; simp
    rw [h5]
    exact (SymplecticTransfer.mem_int_iff _).1 (ξ a).2
  refine ⟨H, SymplecticTransfer.mem_integralGLSubgroup.2 ⟨key g hx, ?_⟩⟩
  have : (H⁻¹ * g * H)⁻¹ = H⁻¹ * g⁻¹ * H := by group
  rw [this]
  refine key g⁻¹ ?_
  have e2 : x₁⁻¹ * e.j n g⁻¹ * x₁ = (x₁⁻¹ * e.j n g * x₁)⁻¹ := by rw [map_inv]; group
  rw [e2]; exact inv_mem hx
end SimpleTraceFormula.Unit
end
end
section
open scoped NumberField Topology
open Finset Polynomial Matrix Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
noncomputable section
namespace SimpleTraceFormula.Unit
open SimpleTraceFormula.AdelicGroupAwayFromS (Ov Good)
structure PlacesAboveData {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (n d : ℕ) {S : Finset (Pl F)}
    {SL : Finset (Pl L)} (jS : FiniteAdelicGLAwayFrom₂ n S →* FiniteAdelicGLAwayFrom₂ n SL) (θS : FiniteAdelicGLAwayFrom₂ n SL → FiniteAdelicGLAwayFrom₂ n SL) (u : Pl F) where
  H : Type
  grp : Group H
  θ : H →* H
  j : GLv (Fin n) u →* H
  K : Subgroup H
  ρ : FiniteAdelicGLAwayFrom₂ n SL →* H
  I : Type
  fin : Finite I
  pl : I → Pl L
  placeInjective : Function.Injective pl
  placeExtension₃ : ∀ i, ∃ ι : Fv F u →+* Fv L (pl i), IsExt ι
  placeExhaustive : ∀ (y : Pl L) (ι : Fv F u →+* Fv L y), IsExt ι → ∃ i, pl i = y
  ev : ∀ i, H →* GLv (Fin n) (pl i)
  ρθ : ∀ x, ρ (θS x) = θ (ρ x)
  ρj : ∀ g, ρ (jS g) = j (cp u g.1)
  ρev : ∀ x i, ev i (ρ x) = cp (pl i) x.1
  ext : ∀ a b : H, (∀ i, ev i a = ev i b) → a = b
  memK : ∀ a, a ∈ K ↔ ∀ i, ev i a ∈ SymplecticTransfer.IntegralGLSubgroup (pl i) (Fin n)
  θd : ∀ a, θ^[d] a = a
  embeddingInjective₂ : Function.Injective j
  θj : ∀ g, θ (j g) = j g
  jK : ∀ g, j g ∈ K ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n)
  θK : ∀ a ∈ K, θ a ∈ K
  h1k : ∀ a, (θ a)⁻¹ * a ∈ K → ∃ h, ∃ κ ∈ K, a = j h * κ
  norm : ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n), ∃ D, Commute D (j g) ∧ nrm θ d D = j g ∧ ∀ x, x⁻¹ * j g * x ∈ K → x⁻¹ * D * x ∈ K
  h90 : ∀ g : GLv (Fin n) u, Sep g → ∀ δ δ' : H, Commute δ (j g) → nrm θ d δ = j g → Commute δ' (j g) → nrm θ d δ' = j g →
    ∃ k, Commute k (j g) ∧ δ' = (θ k)⁻¹ * δ * k
  comm : ∀ g : GLv (Fin n) u, Sep g → ∀ a ∈ ElementCentralizer (j g), ∀ b ∈ ElementCentralizer (j g), a * b = b * a
  integral_conj_factor : ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n), Good g.val.charpoly → ∀ x, x⁻¹ * j g * x ∈ K → ∃ t ∈ ElementCentralizer (j g), ∃ κ ∈ K, x = t * κ
  conjK : ∀ (g : GLv (Fin n) u) x, x⁻¹ * j g * x ∈ K → ∃ h, h⁻¹ * g * h ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n)
  fix : ∀ a, θ a = a → ∃ h, j h = a
attribute [instance] PlacesAboveData.grp PlacesAboveData.fin
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d n : ℕ}
theorem good_j (e : LocalCyclicExtension u w d) (hd : 0 < d) {g : GLv (Fin n) u} (h : Good g.val.charpoly) : Good (e.j n g).val.charpoly := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have e1 : (e.j n g).val.charpoly = g.val.charpoly.map e.ι := Matrix.charpoly_map _ _
  refine ⟨a.map e.ι, b.map e.ι, fun i => ?_, fun i => ?_, ?_⟩
  · rw [coeff_map]; exact (ι_int e hd).2 (ha i)
  · rw [coeff_map]; exact (ι_int e hd).2 (hb i)
  · rw [e1, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hab, Polynomial.map_one]
theorem j_mem_integralGL_iff (e : LocalCyclicExtension u w d) (hd : 0 < d) (g : GLv (Fin n) u) : e.j n g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) := by
  rw [SymplecticTransfer.mem_integralGL_iff_norm_det, SymplecticTransfer.mem_integralGL_iff_norm_det]
  refine and_congr (forall₂_congr fun a b => ι_int e hd) ?_
  rw [show (e.j n g).val.det = e.ι g.val.det from (RingHom.map_det e.ι g.val).symm, e.nι]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne'
variable [Algebra F L] {S : Finset (Pl F)} {SL : Finset (Pl L)} {jS : FiniteAdelicGLAwayFrom₂ n S →* FiniteAdelicGLAwayFrom₂ n SL} {θS : FiniteAdelicGLAwayFrom₂ n SL → FiniteAdelicGLAwayFrom₂ n SL}
def inertPlaceData (e : LocalCyclicExtension u w d) (hp : d.Prime) (hq : SymplecticTransfer.qv w = SymplecticTransfer.qv u ^ d) (hn : 0 < n) (hext : IsExt e.ι)
    (hw : ∀ (y : Pl L) (ι : Fv F u →+* Fv L y), IsExt ι → y = w)
    (hθ : ∀ x : FiniteAdelicGLAwayFrom₂ n SL, cp w (θS x).1 = e.θ n (cp w x.1))
    (hj : ∀ g : FiniteAdelicGLAwayFrom₂ n S, cp w (jS g).1 = e.j n (cp u g.1)) : PlacesAboveData n d jS θS u where
  H := GLv (Fin n) w
  grp := inferInstance
  θ := e.θ n
  j := e.j n
  K := SymplecticTransfer.IntegralGLSubgroup w (Fin n)
  ρ := (cp w).comp (FiniteAdelicGLAwayFrom₂ n SL).subtype
  I := Unit
  fin := inferInstance
  pl _ := w
  placeInjective _ _ _ := rfl
  placeExtension₃ _ := ⟨e.ι, hext⟩
  placeExhaustive y ι h := ⟨(), (hw y ι h).symm⟩
  ev _ := MonoidHom.id _
  ρθ := hθ
  ρj := hj
  ρev _ _ := rfl
  ext a b h := h ()
  memK a := ⟨fun h _ => h, fun h => h ()⟩
  θd := SimpleTraceFormula.Desc.θ_d e
  embeddingInjective₂ := (SimpleTraceFormula.Desc.isClosedEmbedding_baseChangeGL e hp.pos).injective
  θj := SimpleTraceFormula.Desc.θ_j e
  jK g := j_mem_integralGL_iff e hp.pos g
  θK a ha := by
    rw [SymplecticTransfer.mem_integralGL_iff_norm_det] at ha ⊢
    refine ⟨fun r c => ?_, ?_⟩
    · change ‖e.s (a.val r c)‖ ≤ 1
      rw [e.ns]; exact ha.1 r c
    · rw [show (e.θ n a).val.det = e.s a.val.det from (RingHom.map_det (e.s : Fv L w →+* Fv L w) a.val).symm, e.ns]
      exact ha.2
  h1k a ha := h1k e hp hq a ha
  norm g hg := norm_inert e hp hq g hg
  h90 g hg δ δ' h1 h2 h1' h2' := SimpleTraceFormula.Desc.hilbert90_twisted_conj_of_norm_eq e hn hp.pos hg h1 h2 h1' h2'
  comm g hg := SimpleTraceFormula.SupercuspidalOrbitalVanishing.elementCentralizer_comm_local hn (SimpleTraceFormula.Desc.sep_j e hg)
  integral_conj_factor g hg hG x hx := by
    obtain ⟨t, k, ht, hk, he⟩ := SimpleTraceFormula.AdelicGroupAwayFromS.exists_commute_mul_integralGL_of_conj_mem hn ((j_mem_integralGL_iff e hp.pos g).2 hg) (good_j e hp.pos hG) hx
    exact ⟨t, Subgroup.mem_centralizer_singleton_iff.2 ht, k, hk, he⟩
  conjK g x hx := exists_conj_mem_integralGL_of_baseChange e hp g x hx
  fix a ha := SimpleTraceFormula.Desc.fix_j e a ha
end SimpleTraceFormula.Unit
end
end
section
open Matrix
open scoped Fin.NatCast Fin.CommRing
noncomputable section
namespace SimpleTraceFormula.Unit
open SimpleTraceFormula.Desc (nrm_succ nrm_zero)
variable {G : Type} [Group G] {m : ℕ}
def sh (G : Type) [Group G] (m : ℕ) : (Fin (m + 1) → G) →* (Fin (m + 1) → G) where
  toFun e k := e (k + 1)
  map_one' := rfl
  map_mul' _ _ := rfl
def dj (G : Type) [Group G] (m : ℕ) : G →* (Fin (m + 1) → G) where
  toFun g _ := g
  map_one' := rfl
  map_mul' _ _ := rfl
theorem cyclicShift_iterate (i : ℕ) (e : Fin (m + 1) → G) (k) : (sh G m)^[i] e k = e (k + i) := by
  induction i generalizing e k with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    change e (k + i + 1) = _
    congr 1
    push_cast; ring
theorem sh_d (e : Fin (m + 1) → G) : (sh G m)^[m + 1] e = e := funext fun k => by
  rw [cyclicShift_iterate]; simp
theorem nrm_app (i : ℕ) (e : Fin (m + 1) → G) (k) : nrm (sh G m) (i + 1) e k = e (k + i) * nrm (sh G m) i e k := by
  rw [nrm_succ, Pi.mul_apply, cyclicShift_iterate]
theorem cast_inj {i l : ℕ} (hi : i ≤ m) (hl : l ≤ m) (h : (i : Fin (m + 1)) = l) : i = l := by
  have := congrArg Fin.val h
  simpa [Fin.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi), Nat.mod_eq_of_lt (Nat.lt_succ_of_le hl)] using this
theorem nrm_single (g : G) (i : ℕ) (hi : i ≤ m + 1) (k : Fin (m + 1)) :
    nrm (sh G m) i (Pi.mulSingle 0 g) k = if ∃ l < i, k + (l : Fin (m + 1)) = 0 then g else 1 := by
  induction i with
  | zero => simp [nrm_zero]
  | succ i ih =>
    rw [nrm_app, ih (by omega)]
    by_cases h0 : k + (i : Fin (m + 1)) = 0
    · have h1 : ¬ ∃ l < i, k + (l : Fin (m + 1)) = 0 := fun ⟨l, hl, e⟩ => by
        have := cast_inj (m := m) (by omega) (by omega) (add_left_cancel (h0.trans e.symm))
        omega
      rw [if_neg h1, if_pos ⟨i, by omega, h0⟩, mul_one, h0]
      simp
    · rw [Pi.mulSingle_eq_of_ne h0, one_mul]
      refine if_congr ⟨fun ⟨l, hl, e⟩ => ⟨l, by omega, e⟩, fun ⟨l, hl, e⟩ => ⟨l, ?_, e⟩⟩ rfl rfl
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
      · exact h
      · exact absurd (h ▸ e) h0
theorem nrm_single' (g : G) : nrm (sh G m) (m + 1) (Pi.mulSingle 0 g) = dj G m g := funext fun k => by
  rw [nrm_single g _ le_rfl, if_pos ⟨((-k : Fin (m + 1)) : ℕ), Fin.is_lt _, by simp⟩]
  rfl
theorem hilbert90_cyclicShift {g : G} (hc : ∀ a ∈ ElementCentralizer g, ∀ b ∈ ElementCentralizer g, a * b = b * a) {δ δ' : Fin (m + 1) → G} (h1 : Commute δ (dj G m g))
    (h1' : Commute δ' (dj G m g)) (h2 : nrm (sh G m) (m + 1) δ = dj G m g) (h2' : nrm (sh G m) (m + 1) δ' = dj G m g) :
    ∃ κ, Commute κ (dj G m g) ∧ δ' = (sh G m κ)⁻¹ * δ * κ := by
  have hz : ∀ (e : Fin (m + 1) → G), Commute e (dj G m g) → ∀ k, e k ∈ ElementCentralizer g := fun e h k =>
    Subgroup.mem_centralizer_singleton_iff.2 (congrFun h.eq k)
  let c : ℕ → G := fun i => Nat.rec 1 (fun i ci => δ i * ci * (δ' i)⁻¹) i
  have hcs : ∀ i, c (i + 1) = δ i * c i * (δ' i)⁻¹ := fun i => rfl
  have hNz : ∀ (e : Fin (m + 1) → G), Commute e (dj G m g) → ∀ i, nrm (sh G m) i e 0 ∈ ElementCentralizer g := fun e h i => by
    induction i with
    | zero => exact one_mem _
    | succ i ih => rw [nrm_app]; exact mul_mem (hz e h _) ih
  have hcN : ∀ i, c i = nrm (sh G m) i δ 0 * (nrm (sh G m) i δ' 0)⁻¹ := fun i => by
    induction i with
    | zero => simp [c, nrm_zero]
    | succ i ih =>
      rw [hcs, ih, nrm_app, nrm_app, zero_add]
      rw [_root_.mul_inv_rev]; simp only [mul_assoc]
  have hcz : ∀ i, c i ∈ ElementCentralizer g := fun i => by
    rw [hcN]; exact mul_mem (hNz δ h1 i) (inv_mem (hNz δ' h1' i))
  have hc0 : c (m + 1) = 1 := by
    have := hcN (m + 1)
    rw [h2, h2'] at this
    simpa using this
  let κ : Fin (m + 1) → G := fun k => c k.val
  have hκ1 : ∀ k : Fin (m + 1), κ (k + 1) = c (k.val + 1) := fun k => by
    rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
    · simp only [κ]
      simp
    · simp only [κ, Fin.val_last, Fin.last_add_one]
      rw [hc0]; rfl
  refine ⟨κ, funext fun k => Subgroup.mem_centralizer_singleton_iff.1 (hcz k.val), funext fun k => ?_⟩
  change δ' k = (κ (k + 1))⁻¹ * δ k * κ k
  rw [hκ1, hcs, Fin.cast_val_eq_self]
  simp only [κ]
  group
theorem h1k_sh {K : Subgroup G} (a : Fin (m + 1) → G) (h : ∀ k, (a (k + 1))⁻¹ * a k ∈ K) : ∀ k, (a 0)⁻¹ * a k ∈ K := by
  have h1 : ∀ i : ℕ, (a 0)⁻¹ * a (i : Fin (m + 1)) ∈ K := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := mul_mem ih (inv_mem (h i))
      simpa [mul_assoc] using this
  exact fun k => by simpa using h1 k.val
theorem fix_sh (a : Fin (m + 1) → G) (h : sh G m a = a) : dj G m (a 0) = a := by
  have h1 : ∀ i : ℕ, a (i : Fin (m + 1)) = a 0 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := congrFun h (i : Fin (m + 1))
      change a (i + 1) = a i at this
      rw [Nat.cast_succ, this, ih]
  exact funext fun k => by
    have := h1 k.val
    rw [Fin.cast_val_eq_self] at this
    exact this.symm
end SimpleTraceFormula.Unit
end
end
section
open scoped NumberField Topology
open Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
noncomputable section
namespace SimpleTraceFormula.Unit
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {n m : ℕ}
abbrev mp (ι : Fv F u ≃+* Fv L w) : GLv (Fin n) u →* GLv (Fin n) w := GeneralLinearGroup.map ι.toRingHom
abbrev mapGLSymm (ι : Fv F u ≃+* Fv L w) : GLv (Fin n) w →* GLv (Fin n) u := GeneralLinearGroup.map ι.symm.toRingHom
theorem mapGL_mapGL_symm (ι : Fv F u ≃+* Fv L w) (z : GLv (Fin n) w) : mp ι (mapGLSymm ι z) = z :=
  Units.ext (Matrix.ext fun a b => ι.apply_symm_apply (z.val a b))
theorem mapGL_symm_mapGL (ι : Fv F u ≃+* Fv L w) (z : GLv (Fin n) u) : mapGLSymm ι (mp ι z) = z :=
  Units.ext (Matrix.ext fun a b => ι.symm_apply_apply (z.val a b))
theorem map_mem_integralGL_iff₄ (ι : Fv F u ≃+* Fv L w) (hn : ∀ a, ‖ι a‖ = ‖a‖) (g : GLv (Fin n) u) :
    mp ι g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) := by
  rw [SymplecticTransfer.mem_integralGL_iff_norm_det, SymplecticTransfer.mem_integralGL_iff_norm_det]
  refine and_congr (forall₂_congr fun a b => ?_) ?_
  · change ‖ι (g.val a b)‖ ≤ 1 ↔ _
    rw [hn]
  · rw [show (mp ι g).val.det = ι g.val.det from (RingHom.map_det ι.toRingHom g.val).symm, hn]
variable [Algebra F L] {S : Finset (Pl F)} {SL : Finset (Pl L)} {jS : FiniteAdelicGLAwayFrom₂ n S →* FiniteAdelicGLAwayFrom₂ n SL} {θS : FiniteAdelicGLAwayFrom₂ n SL → FiniteAdelicGLAwayFrom₂ n SL}
def pkT (hn : 0 < n) {wT : Fin (m + 1) → Pl L} (ιT : ∀ k, Fv F u ≃+* Fv L (wT k)) (hext : ∀ k, IsExt (ιT k).toRingHom)
    (hnorm : ∀ k a, ‖ιT k a‖ = ‖a‖) (hall : ∀ (y : Pl L) (ι : Fv F u →+* Fv L y), IsExt ι → ∃! k, y = wT k)
    (hθ : ∀ (x : FiniteAdelicGLAwayFrom₂ n SL) k, mapGLSymm (ιT k) (cp (wT k) (θS x).1) = mapGLSymm (ιT (k + 1)) (cp (wT (k + 1)) x.1))
    (hj : ∀ (g : FiniteAdelicGLAwayFrom₂ n S) k, cp (wT k) (jS g).1 = mp (ιT k) (cp u g.1)) : PlacesAboveData n (m + 1) jS θS u where
  H := Fin (m + 1) → GLv (Fin n) u
  grp := inferInstance
  θ := sh _ m
  j := dj _ m
  K := Subgroup.pi Set.univ fun _ => SymplecticTransfer.IntegralGLSubgroup u (Fin n)
  ρ := { toFun := fun x k => mapGLSymm (ιT k) (cp (wT k) x.1)
         map_one' := funext fun k => by simp
         map_mul' := fun a b => funext fun k => by simp }
  I := Fin (m + 1)
  fin := inferInstance
  pl := wT
  placeInjective a b h := ((hall _ _ (hext a)).unique rfl (h.trans rfl)).symm ▸ rfl
  placeExtension₃ k := ⟨_, hext k⟩
  placeExhaustive y ι h := by
    obtain ⟨k, hk, -⟩ := hall y ι h
    exact ⟨k, hk.symm⟩
  ev k := (mp (ιT k)).comp (Pi.evalMonoidHom _ k)
  ρθ x := funext fun k => hθ x k
  ρj g := funext fun k => by
    change mapGLSymm (ιT k) (cp (wT k) (jS g).1) = _
    rw [hj, mapGL_symm_mapGL]; rfl
  ρev x k := mapGL_mapGL_symm _ _
  ext a b h := funext fun k => by
    have := congrArg (mapGLSymm (ιT k)) (h k)
    simpa [mapGL_symm_mapGL] using this
  memK a := by
    rw [Subgroup.mem_pi]
    exact ⟨fun h k => (map_mem_integralGL_iff₄ _ (hnorm k) _).2 (h k trivial), fun h k _ => (map_mem_integralGL_iff₄ _ (hnorm k) _).1 (h k)⟩
  θd := sh_d
  embeddingInjective₂ a b h := congrFun h 0
  θj _ := rfl
  jK g := by
    rw [Subgroup.mem_pi]
    exact ⟨fun h => h 0 trivial, fun h _ _ => h⟩
  θK a ha := by
    rw [Subgroup.mem_pi] at ha ⊢
    exact fun k _ => ha (k + 1) trivial
  h1k a ha := by
    rw [Subgroup.mem_pi] at ha
    have := h1k_sh (K := SymplecticTransfer.IntegralGLSubgroup u (Fin n)) a fun k => ha k trivial
    exact ⟨a 0, fun k => (a 0)⁻¹ * a k, (Subgroup.mem_pi _).2 fun k _ => this k, funext fun k => by simp [dj]⟩
  norm g hg := by
    refine ⟨Pi.mulSingle 0 g, funext fun k => ?_, nrm_single' g, fun x hx => ?_⟩
    · by_cases h : k = 0
      · subst h; simp [dj]
      · simp [Pi.mulSingle_eq_of_ne h, dj]
    · rw [Subgroup.mem_pi] at hx ⊢
      intro k _
      by_cases h : k = 0
      · subst h
        simpa [dj] using hx 0 trivial
      · simp [Pi.mulSingle_eq_of_ne h]
  h90 g hg δ δ' h1 h2 h1' h2' := hilbert90_cyclicShift (SimpleTraceFormula.SupercuspidalOrbitalVanishing.elementCentralizer_comm_local hn hg) h1 h1' h2 h2'
  comm g hg a ha b hb := funext fun k => SimpleTraceFormula.SupercuspidalOrbitalVanishing.elementCentralizer_comm_local hn hg _
    (Subgroup.mem_centralizer_singleton_iff.2 (congrFun (Subgroup.mem_centralizer_singleton_iff.1 ha) k)) _
    (Subgroup.mem_centralizer_singleton_iff.2 (congrFun (Subgroup.mem_centralizer_singleton_iff.1 hb) k))
  integral_conj_factor g hg hG x hx := by
    rw [Subgroup.mem_pi] at hx
    choose t κ ht hκ he using fun k => SimpleTraceFormula.AdelicGroupAwayFromS.exists_commute_mul_integralGL_of_conj_mem hn hg hG (hx k trivial)
    exact ⟨t, Subgroup.mem_centralizer_singleton_iff.2 (funext ht), κ, (Subgroup.mem_pi _).2 fun k _ => hκ k, funext he⟩
  conjK g x hx := ⟨x 0, ((Subgroup.mem_pi _).1 hx) 0 trivial⟩
  fix a ha := ⟨a 0, fix_sh a ha⟩
end SimpleTraceFormula.Unit
end
end
section
open scoped NumberField Topology Classical
open Matrix Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL (GA)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Unit
variable {F L : Type} [Field F] [NumberField F] [IsTotallyComplex F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)}
theorem cjT (b : BaseChangeDecomposition σ m n T N) {T₁ N₁ : Finset (Pl F)} (b₁ : BaseChangeDecomposition σ m n T₁ N₁) (u : T₁) (x : FiniteAdelicGLAwayFrom₂ n b.SL) (k : Fin (m + 1)) :
    mapGLSymm (b₁.ιT u k) (cp (b₁.wT u k) (b.θS x).1) = mapGLSymm (b₁.ιT u (k + 1)) (cp (b₁.wT u (k + 1)) x.1) := by
  have h1 := b.θ_S x
  have h2 := b₁.L_T (AutomorphicRepresentationsGL.cjE σ.toRingEquiv ((1, x.1) : GA L (Fin n))) u k
  have h3 := b₁.cj ((1, x.1) : GA L (Fin n))
  have h4 := b₁.L_T ((1, x.1) : GA L (Fin n)) u (k + 1)
  rw [← h1] at h2 h3
  change cp (b₁.wT u k) (b.θS x).1 = _ at h2
  change cp (b₁.wT u (k + 1)) x.1 = _ at h4
  rw [h2, h4, h3]
  simp only [mapGL_symm_mapGL]
theorem cjN (b : BaseChangeDecomposition σ m n T N) {T₁ N₁ : Finset (Pl F)} (b₁ : BaseChangeDecomposition σ m n T₁ N₁) (u : N₁) (x : FiniteAdelicGLAwayFrom₂ n b.SL) :
    cp (b₁.w u) (b.θS x).1 = (b₁.le u).θ n (cp (b₁.w u) x.1) := by
  have h1 := b.θ_S x
  have h2 := b₁.L_N (AutomorphicRepresentationsGL.cjE σ.toRingEquiv ((1, x.1) : GA L (Fin n))) u
  have h3 := b₁.cj ((1, x.1) : GA L (Fin n))
  have h4 := b₁.L_N ((1, x.1) : GA L (Fin n)) u
  rw [← h1] at h2 h3
  change _ = cp (b₁.w u) (b.θS x).1 at h2
  change _ = cp (b₁.w u) x.1 at h4
  rw [← h2, ← h4, h3]
theorem nonempty_placesAboveData (hL : LF) (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1) (ho : orderOf σ = m + 1) (hn : 0 < n)
    (b : BaseChangeDecomposition σ m n T N) (u : Pl F) (hU : Unram L u) : Nonempty (PlacesAboveData n (m + 1) b.jS b.θS u) := by
  obtain ⟨-, -, -, -, hq, hbc⟩ := hL F L σ m n hp hd ho hn
  by_cases hs : Splits L u
  · obtain ⟨b₁⟩ := hbc {u} ∅ (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact hs) (by simp)
    let u₀ : ({u} : Finset (Pl F)) := ⟨u, Finset.mem_singleton_self u⟩
    exact ⟨pkT hn (b₁.ιT u₀) (fun k => (b₁.ιT_ext u₀ k).1) (fun k => (b₁.ιT_ext u₀ k).2.1) (fun y ι h => b₁.wT_all u₀ y ι h)
      (cjT b b₁ u₀) (fun g k => b.j_S g u _ _ (b₁.ιT_ext u₀ k).1)⟩
  · obtain ⟨b₁⟩ := hbc ∅ {u} (by simp) (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact hs)
    let u₀ : ({u} : Finset (Pl F)) := ⟨u, Finset.mem_singleton_self u⟩
    have hq' : SymplecticTransfer.qv (b₁.w u₀) = SymplecticTransfer.qv u ^ (m + 1) := by
      have := hq _ u _ (b₁.le_ext u₀) hU
      rwa [if_neg hs] at this
    exact ⟨inertPlaceData (b₁.le u₀) hp hq' hn (b₁.le_ext u₀) (fun y ι h => b₁.w_uniq u₀ y ι h) (cjN b b₁ u₀)
      (fun g => b.j_S g u _ _ (b₁.le_ext u₀))⟩
end SimpleTraceFormula.Unit
end
end
section
open scoped Topology
open Topology
noncomputable section
namespace SimpleTraceFormula.Unit
open SimpleTraceFormula.Desc
section abs
variable {G G' : Type} [Group G] [Group G']
theorem isClosedEmbedding_of_compact_open_subgroups [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G']
    (j : G →* G') (hc : Continuous j) (hi : Function.Injective j) (K : Subgroup G) (K' : Subgroup G') (hK : IsCompact (K : Set G))
    (hK' : IsOpen (K' : Set G')) (hjK : ∀ g, j g ∈ K' → g ∈ K) : IsClosedEmbedding j := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap hc hi fun C hC => ?_
  refine isClosed_of_closure_subset fun x hx => ?_
  let W : Set G' := {z | x⁻¹ * z ∈ K'}
  have hWo : IsOpen W := hK'.preimage (continuous_const.mul continuous_id)
  have hxW : x ∈ W := by simp [W, one_mem]
  obtain ⟨_, hz1, c₀, hc₀, rfl⟩ := mem_closure_iff.1 hx W hWo hxW
  let Z : Set G := (fun k => c₀ * k) '' K
  have hZ : IsCompact Z := hK.image (continuous_const.mul continuous_id)
  have hD : IsCompact (C ∩ Z) := hZ.inter_left hC
  have hjD : IsClosed (j '' (C ∩ Z)) := (hD.image hc).isClosed
  have hsub : W ∩ j '' C ⊆ j '' (C ∩ Z) := by
    rintro _ ⟨h1, c, hc', rfl⟩
    refine ⟨c, ⟨hc', c₀⁻¹ * c, hjK _ ?_, by simp⟩, rfl⟩
    have h1' : x⁻¹ * j c ∈ K' := h1
    have hz' : x⁻¹ * j c₀ ∈ K' := hz1
    have := mul_mem (inv_mem hz') h1'
    simpa [mul_assoc] using this
  have h3 : x ∈ closure (W ∩ j '' C) := hWo.inter_closure ⟨hxW, hx⟩
  have h4 := closure_minimal hsub hjD h3
  exact Set.image_mono Set.inter_subset_left h4
theorem nrm_hom {θ : G → G} {θ' : G' → G'} (ρ : G →* G') (h : ∀ x, ρ (θ x) = θ' (ρ x)) (d : ℕ) (x : G) :
    ρ (nrm θ d x) = nrm θ' d (ρ x) := by
  have hit : ∀ k, ρ (θ^[k] x) = θ'^[k] (ρ x) := fun k => Function.Semiconj.iterate_right h k x
  induction d with
  | zero => simp [nrm_zero]
  | succ d ih => rw [nrm_succ, nrm_succ, map_mul, ih, hit]
theorem nrm_mul_T (θ : G →* G) (T : Subgroup G) (hc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) (hθ : ∀ t ∈ T, θ t ∈ T) (d : ℕ) {a b : G}
    (ha : a ∈ T) (hb : b ∈ T) : nrm θ d (a * b) = nrm θ d a * nrm θ d b ∧ nrm θ d a ∈ T ∧ nrm θ d b ∈ T := by
  have hit : ∀ (k : ℕ) t, t ∈ T → θ^[k] t ∈ T := fun k t ht => by
    induction k generalizing t with
    | zero => exact ht
    | succ k ih => rw [Function.iterate_succ_apply]; exact ih _ (hθ t ht)
  induction d with
  | zero => simp [nrm_zero, one_mem]
  | succ d ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [nrm_succ, nrm_succ, nrm_succ, h1, iterate_map_mul]
    refine ⟨?_, mul_mem (hit d _ ha) h2, mul_mem (hit d _ hb) h3⟩
    have e := hc _ (hit d _ hb) _ h2
    calc _ = θ^[d] a * (θ^[d] b * nrm θ d a) * nrm θ d b := by group
      _ = _ := by rw [e]; group
theorem isTwistedConjProperMod_of_fixed_centralizer [TopologicalSpace G'] [IsTopologicalGroup G'] [LocallyCompactSpace G'] [T2Space G'] [SecondCountableTopology G']
    (j : G →* G') (θ : G' →* G') (hθ : Continuous θ) (d : ℕ) (hd : ∀ x, θ^[d] x = x) {γ : G} {δ : G'}
    (h1 : Commute δ (j γ)) (h2 : nrm θ d δ = j γ) (hcl : IsClosed (ElementCentralizer (j γ) : Set G'))
    (comm : ∀ a ∈ ElementCentralizer (j γ), ∀ b ∈ ElementCentralizer (j γ), a * b = b * a) (hθT : ∀ t ∈ ElementCentralizer (j γ), θ t ∈ ElementCentralizer (j γ))
    (hprp : IsTwistedConjProperMod (ElementCentralizer (j γ)).subtype id (j γ)) (h90 : ∀ c ∈ ElementCentralizer (j γ), nrm θ d c = 1 → ∃ k ∈ ElementCentralizer (j γ), (θ k)⁻¹ * k = c)
    (hfix : ∀ z ∈ ElementCentralizer (j γ), θ z = z → ∃ h ∈ ElementCentralizer γ, j h = z) : IsTwistedConjProperMod (j.comp (ElementCentralizer γ).subtype) θ δ := by
  intro Q hQ
  have Nc : Continuous (nrm θ d) := nrm_cont hθ d
  have hδ : δ ∈ ElementCentralizer (j γ) := Subgroup.mem_centralizer_singleton_iff.2 h1.eq
  obtain ⟨C1, hC1, h1C⟩ := hprp _ (hQ.image Nc)
  let f2 : G' × G' → G' := fun p => θ p.1 * p.2 * p.1⁻¹ * δ⁻¹
  have hf2 : Continuous f2 :=
    (((hθ.comp continuous_fst).mul continuous_snd).mul continuous_fst.inv).mul continuous_const
  obtain ⟨C3, hC3, hC3T, h3⟩ := lift_tw (ElementCentralizer (j γ)) hcl comm θ hθ hθT (nrm θ d) Nc h90
    (fun t _ => by rw [show (θ t)⁻¹ * t = (θ t)⁻¹ * 1 * t by group, nrm_tw, nrm_one, hd]; group)
    (f2 '' (C1 ×ˢ Q)) ((hC1.prod hQ).image hf2)
  refine ⟨(fun p : G' × G' => p.1 * p.2) '' (C3 ×ˢ C1), (hC3.prod hC1).image continuous_mul, fun x hx => ?_⟩
  have hxN : (id x)⁻¹ * j γ * x ∈ nrm θ d '' Q := ⟨_, hx, by rw [nrm_tw, hd, h2]; rfl⟩
  obtain ⟨t, q, hq, rfl⟩ := h1C x hxN
  have htd : (t : G') * δ = δ * t := comm _ t.2 _ hδ
  have hQ2 : (θ t)⁻¹ * t ∈ f2 '' (C1 ×ˢ Q) := ⟨(q, _), ⟨hq, hx⟩, by
    simp only [f2, Subgroup.coe_subtype, map_mul]
    calc _ = (θ t)⁻¹ * (δ * t) * δ⁻¹ := by group
      _ = _ := by rw [← htd]; group⟩
  obtain ⟨c, hc3, hce⟩ := h3 t t.2 hQ2
  have hcT := hC3T hc3
  have hθt := hθT _ t.2
  have hθc := hθT _ hcT
  have hfx : θ (c⁻¹ * t) = c⁻¹ * t := by
    rw [map_mul, map_inv]
    exact tw_aux (comm _ hθc _ hθt) (comm _ t.2 _ hθc) (comm _ t.2 _ hθt) hce
  obtain ⟨z, hzγ, hz⟩ := hfix _ ((ElementCentralizer _).mul_mem ((ElementCentralizer _).inv_mem hcT) t.2) hfx
  refine ⟨⟨z, hzγ⟩, c * q, ⟨(c, q), ⟨hc3, hq⟩, rfl⟩, ?_⟩
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, hz]
  rw [← mul_assoc, ← comm _ hcT _ ((ElementCentralizer _).mul_mem ((ElementCentralizer _).inv_mem hcT) t.2), mul_inv_cancel_left]
end abs
section pk
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {n d : ℕ} {S : Finset (AdelicSymplecticBasics.Pl F)}
  {SL : Finset (AdelicSymplecticBasics.Pl L)} {jS : FiniteAdelicGLAwayFrom₂ n S →* FiniteAdelicGLAwayFrom₂ n SL} {θS : FiniteAdelicGLAwayFrom₂ n SL → FiniteAdelicGLAwayFrom₂ n SL} {u : AdelicSymplecticBasics.Pl F}
theorem PlacesAboveData.good (p : PlacesAboveData n d jS θS u) (hn : 0 < n) {g : AutomorphicComparison.GLv (Fin n) u} (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n)) (hS : Sep g)
    (hG : SimpleTraceFormula.AdelicGroupAwayFromS.Good g.val.charpoly) {δ δ' k : p.H} (hδ : δ ∈ p.K) (hδ' : δ' ∈ p.K) (h1 : Commute δ (p.j g))
    (hk : Commute k (p.j g)) (he : δ' = (p.θ k)⁻¹ * δ * k) :
    ∃ k' ∈ p.K, Commute k' (p.j g) ∧ δ' = (p.θ k')⁻¹ * δ * k' := by
  have comm := p.comm g hS
  have hδT : δ ∈ ElementCentralizer (p.j g) := Subgroup.mem_centralizer_singleton_iff.2 h1.eq
  have hkT : k ∈ ElementCentralizer (p.j g) := Subgroup.mem_centralizer_singleton_iff.2 hk.eq
  have e1 : (p.θ k)⁻¹ * k ∈ p.K := by
    have : (p.θ k)⁻¹ * k = δ' * δ⁻¹ := by
      rw [he, mul_assoc (p.θ k)⁻¹, comm _ hδT _ hkT]; group
    rw [this]; exact mul_mem hδ' (inv_mem hδ)
  obtain ⟨h, κ, hκ, hkh⟩ := p.h1k k e1
  have hjg : p.j g ∈ p.K := (p.jK g).2 hg
  have e2 : h⁻¹ * g * h ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) := by
    refine (p.jK _).1 ?_
    have e3 : p.j (h⁻¹ * g * h) = κ * (k⁻¹ * p.j g * k) * κ⁻¹ := by
      rw [map_mul, map_mul, map_inv, show p.j h = k * κ⁻¹ by rw [hkh]; group]
      group
    rw [e3, show k⁻¹ * p.j g * k = p.j g by rw [mul_assoc, ← hk.eq]; group]
    exact mul_mem (mul_mem hκ hjg) (inv_mem hκ)
  obtain ⟨t, κ₀, ht, hκ₀, hh⟩ := SimpleTraceFormula.AdelicGroupAwayFromS.exists_commute_mul_integralGL_of_conj_mem hn hg hG e2
  have hjt : p.j t ∈ ElementCentralizer (p.j g) := Subgroup.mem_centralizer_singleton_iff.2 (by rw [← map_mul, ← map_mul, ht])
  have hk'T : (p.j t)⁻¹ * k ∈ ElementCentralizer (p.j g) := mul_mem (inv_mem hjt) hkT
  refine ⟨(p.j t)⁻¹ * k, ?_, Subgroup.mem_centralizer_singleton_iff.1 hk'T, ?_⟩
  · have : (p.j t)⁻¹ * k = p.j κ₀ * κ := by rw [hkh, hh, map_mul]; group
    rw [this]; exact mul_mem ((p.jK _).2 hκ₀) hκ
  · rw [map_mul, map_inv, p.θj, he]
    have e4 := comm _ hjt _ hδT
    calc (p.θ k)⁻¹ * δ * k = (p.θ k)⁻¹ * (p.j t * δ) * (p.j t)⁻¹ * k := by rw [e4]; group
      _ = _ := by group
end pk
end SimpleTraceFormula.Unit
end
end
section
open Matrix Filter Topology Metric
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace SimpleTraceFormula.Desc
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}
theorem mul_near {A B : SquareMatrix₆ K n} {ρ : ℝ} (h1 : ρ ≤ 1) (ha : ‖A - 1‖ ≤ ρ) (hb : ‖B - 1‖ ≤ ρ) : ‖A * B - 1‖ ≤ ρ := by
  have : A * B - 1 = (A - 1) * (B - 1) + ((A - 1) + (B - 1)) := by noncomm_ring
  rw [this]
  refine (matrix_norm_add_le_max _ _).trans (max_le ((matrix_norm_mul_le _ _).trans ?_) ((matrix_norm_add_le_max _ _).trans (max_le ha hb)))
  nlinarith [norm_nonneg (A - 1), norm_nonneg (B - 1)]
def GLNormBall (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : Subgroup (GL (Fin n) K) where
  carrier := {g | ‖(g : SquareMatrix₆ K n) - 1‖ ≤ ρ ∧ ‖((g⁻¹ : GL (Fin n) K) : SquareMatrix₆ K n) - 1‖ ≤ ρ}
  one_mem' := by simp [h0]
  mul_mem' := fun {a b} ha hb => ⟨by rw [Units.val_mul]; exact mul_near h1 ha.1 hb.1,
    by rw [_root_.mul_inv_rev, Units.val_mul]; exact mul_near h1 hb.2 ha.2⟩
  inv_mem' := fun {a} ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩
theorem mem_glNormBall {ρ : ℝ} {h0 : 0 ≤ ρ} {h1 : ρ ≤ 1} {g : GL (Fin n) K} :
    g ∈ GLNormBall ρ h0 h1 ↔ ‖(g : SquareMatrix₆ K n) - 1‖ ≤ ρ ∧ ‖((g⁻¹ : GL (Fin n) K) : SquareMatrix₆ K n) - 1‖ ≤ ρ := Iff.rfl
theorem mem_glNormBall_of_norm_sub_one_le {ρ : ℝ} {h0 : 0 ≤ ρ} {h1 : ρ ≤ 1} (h1' : ρ < 1) {g : GL (Fin n) K} (h : ‖(g : SquareMatrix₆ K n) - 1‖ ≤ ρ) :
    g ∈ GLNormBall ρ h0 h1 := ⟨h, (inv_near _ _ g.mul_inv (h.trans_lt h1')).1.trans h⟩
theorem norm_le_one_of_mem_glNormBall {ρ : ℝ} {h0 : 0 ≤ ρ} {h1 : ρ ≤ 1} {g : GL (Fin n) K} (h : g ∈ GLNormBall ρ h0 h1) :
    ‖(g : SquareMatrix₆ K n)‖ ≤ 1 := matrix_norm_le_one_of_norm_sub_one_le (h.1.trans h1)
theorem conj_mem_glNormBall {ρ : ℝ} {h0 : 0 ≤ ρ} {h1 : ρ ≤ 1} {k g : GL (Fin n) K} (hk : k ∈ GLNormBall 1 zero_le_one le_rfl)
    (hg : g ∈ GLNormBall ρ h0 h1) : k * g * k⁻¹ ∈ GLNormBall ρ h0 h1 := by
  have hk' := (GLNormBall 1 zero_le_one le_rfl).inv_mem hk
  have key : ∀ a b : GL (Fin n) K, a ∈ GLNormBall 1 zero_le_one le_rfl → b ∈ GLNormBall 1 zero_le_one le_rfl → ∀ x : GL (Fin n) K,
      ‖(x : SquareMatrix₆ K n) - 1‖ ≤ ρ → a * b = 1 → ‖((a * x * b : GL (Fin n) K) : SquareMatrix₆ K n) - 1‖ ≤ ρ := by
    intro a b ha hb x hx hab
    have hab' : (a : SquareMatrix₆ K n) * b = 1 := by rw [← Units.val_mul, hab, Units.val_one]
    have : ((a * x * b : GL (Fin n) K) : SquareMatrix₆ K n) - 1 = a * ((x : SquareMatrix₆ K n) - 1) * b := by
      rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, hab']
    rw [this]
    refine (matrix_norm_mul_le _ _).trans ?_
    have := matrix_norm_mul_le (a : SquareMatrix₆ K n) ((x : SquareMatrix₆ K n) - 1)
    nlinarith [norm_le_one_of_mem_glNormBall ha, norm_le_one_of_mem_glNormBall hb, norm_nonneg (a : SquareMatrix₆ K n), norm_nonneg ((x : SquareMatrix₆ K n) - 1),
      norm_nonneg (b : SquareMatrix₆ K n), norm_nonneg ((a : SquareMatrix₆ K n) * ((x : SquareMatrix₆ K n) - 1))]
  refine ⟨key k k⁻¹ hk hk' g hg.1 (mul_inv_cancel k), ?_⟩
  rw [show (k * g * k⁻¹)⁻¹ = k * g⁻¹ * k⁻¹ by group]
  exact key k k⁻¹ hk hk' g⁻¹ hg.2 (mul_inv_cancel k)
theorem isOpen_norm_sub_one_le {ρ : ℝ} (hρ : 0 < ρ) : IsOpen {A : SquareMatrix₆ K n | ‖A - 1‖ ≤ ρ} := by
  have : {A : SquareMatrix₆ K n | ‖A - 1‖ ≤ ρ} = ⋂ i, ⋂ j, (fun A : SquareMatrix₆ K n => (A - 1) i j) ⁻¹' closedBall 0 ρ := by
    ext A; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, mem_closedBall, dist_zero_right]
    exact norm_le_iff hρ.le
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (IsUltrametricDist.isOpen_closedBall 0 hρ.ne').preimage
      (((continuous_id.sub continuous_const).matrix_elem i j))
theorem isOpen_glNormBall {ρ : ℝ} {h0 : 0 ≤ ρ} {h1 : ρ ≤ 1} (hρ : 0 < ρ) : IsOpen (GLNormBall (K := K) (n := n) ρ h0 h1 : Set (GL (Fin n) K)) :=
  ((isOpen_norm_sub_one_le hρ).preimage Units.continuous_val).inter ((isOpen_norm_sub_one_le hρ).preimage
    (Units.continuous_val.comp continuous_inv))
theorem isCompact_glNormBall [ProperSpace K] {ρ : ℝ} {h0 : 0 ≤ ρ} {h1 : ρ ≤ 1} : IsCompact (GLNormBall (K := K) (n := n) ρ h0 h1 : Set (GL (Fin n) K)) := by
  have e := SymplecticTransfer.gl_closedEmb (A := K) (ι := Fin n)
  have : ProperSpace (SquareMatrix₆ K n) := inferInstanceAs (ProperSpace (Fin n → Fin n → K))
  have : (GLNormBall (K := K) (n := n) ρ h0 h1 : Set (GL (Fin n) K)) = (fun g : GL (Fin n) K => ((g : SquareMatrix₆ K n), ((g⁻¹ : GL (Fin n) K) : SquareMatrix₆ K n))) ⁻¹'
      (closedBall (1 : SquareMatrix₆ K n) ρ ×ˢ closedBall (1 : SquareMatrix₆ K n) ρ) := by
    ext g; simp [mem_glNormBall, dist_eq_norm]
  rw [this]; exact e.isCompact_preimage ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
theorem glNormBall_subset_of_mem_nhds {U : Set (GL (Fin n) K)} (hU : U ∈ 𝓝 1) : ∃ ε > 0, ∀ ρ (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1), ρ < ε →
    (GLNormBall (K := K) (n := n) ρ h0 h1 : Set (GL (Fin n) K)) ⊆ U := by
  have e := SymplecticTransfer.gl_closedEmb (A := K) (ι := Fin n)
  rw [e.isInducing.nhds_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨ε, hε, fun ρ h0 h1 hρ g hg => hVU (hb ?_)⟩
  simp only [mem_ball, Prod.dist_eq, dist_eq_norm, Units.val_one, inv_one]
  exact max_lt (hg.1.trans_lt hρ) (hg.2.trans_lt hρ)
end SimpleTraceFormula.Desc
end
end
section
open Matrix Filter Topology Metric
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace SimpleTraceFormula.Desc
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}
theorem dle (d : ℕ) : ‖(d : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K d
theorem gl_root [CompleteSpace K] {d : ℕ} (hd : 0 < d) (hdK : (d : K) ≠ 0) {ρ0 : ℝ} (h0 : 0 ≤ ρ0)
    (hρd : ρ0 < ‖(d : K)‖) {γ : GL (Fin n) K} (hγ : ‖(γ : SquareMatrix₆ K n) - 1‖ ≤ ‖(d : K)‖ * ρ0) :
    ∃ v : GL (Fin n) K, ‖(v : SquareMatrix₆ K n) - 1‖ ≤ ρ0 ∧ v ^ d = γ := by
  have hdn : 0 < ‖(d : K)‖ := norm_pos_iff.2 hdK
  obtain ⟨v, hv, hvd⟩ := root_ex (q := ρ0 / ‖(d : K)‖) hd hdK (by positivity) ((div_lt_one hdn).2 hρd)
    (le_of_eq (by field_simp))
    (by rw [mul_div_cancel_left₀ _ hdn.ne']; exact (le_div_iff₀ hdn).2 (mul_le_of_le_one_right h0 (dle d))) hγ
  rw [mul_div_cancel_left₀ _ hdn.ne'] at hv
  have hu : IsUnit v := unit_near v (hv.trans_lt (hρd.trans_le (dle d)))
  exact ⟨hu.unit, by rw [hu.unit_spec]; exact hv, Units.ext (by rw [Units.val_pow_eq_pow_val, hu.unit_spec, hvd])⟩
theorem pow_ball {d : ℕ} (hd : 0 < d) {ρ0 : ℝ} (h0 : 0 ≤ ρ0) (hρd : ρ0 ≤ ‖(d : K)‖) {A : SquareMatrix₆ K n}
    (hA : ‖A - 1‖ ≤ ρ0) : ‖A ^ d - 1‖ ≤ ‖(d : K)‖ * ρ0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h1 : ρ0 ≤ 1 := hρd.trans (dle _)
  have hb := binom2 (v := 1) (h := A - 1) (Commute.one_left _) matrix_norm_one_le (hA.trans h1) m
  simp only [add_sub_cancel, one_pow, one_mul] at hb
  have e : A ^ (m + 1) - 1 = (A ^ (m + 1) - 1 - (m + 1) • (A - 1)) + (m + 1) • (A - 1) := by abel
  rw [e]
  refine (matrix_norm_add_le_max _ _).trans (max_le (hb.trans ?_) ?_)
  · rw [sq]; exact mul_le_mul (hA.trans hρd) hA (norm_nonneg _) (norm_nonneg _)
  · rw [← Nat.cast_smul_eq_nsmul K, matrix_norm_smul]; exact mul_le_mul_of_nonneg_left hA (norm_nonneg _)
theorem hv1 {c : K} (hc0 : c ≠ 0) (v : SquareMatrix₆ K n) : 1 + c • (c⁻¹ • (v - 1)) = v := by
  rw [smul_smul, mul_inv_cancel₀ hc0, one_smul, add_sub_cancel]
theorem isPowerBounded_smul_sub_one_of_conj {c : K} (hc0 : c ≠ 0) {v h w : GL (Fin n) K} (hw : ‖(w : SquareMatrix₆ K n) - 1‖ ≤ ‖c‖) (e : h⁻¹ * v * h = w) :
    IsPowerBounded (c⁻¹ • ((v : SquareMatrix₆ K n) - 1)) := by
  have eG : v = h * w * h⁻¹ := by rw [← e]; group
  have ev : (v : SquareMatrix₆ K n) - 1 = (h : SquareMatrix₆ K n) * ((w : SquareMatrix₆ K n) - 1) * ((h⁻¹ : GL (Fin n) K) : SquareMatrix₆ K n) := by
    rw [mul_sub, sub_mul, mul_one, ← Units.val_mul h h⁻¹, mul_inv_cancel, Units.val_one, eG, Units.val_mul,
      Units.val_mul]
  rw [ev, ← smul_mul_assoc, ← mul_smul_comm]
  refine isPowerBounded_conj (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) (isPowerBounded_of_norm_le_one ?_)
  rw [matrix_norm_smul, norm_inv]
  exact inv_mul_le_one_of_le₀ hw (norm_nonneg _)
theorem gl_tors {d : ℕ} (hdK : (d : K) ≠ 0) {c : K} (hc0 : c ≠ 0) (hc1 : ‖c‖ ≤ 1) (hcd : ‖c / d‖ < 1)
    {v v' : GL (Fin n) K} (hvv : Commute v v') (hv : ∃ h, h⁻¹ * v * h ∈ GLNormBall ‖c‖ (norm_nonneg c) hc1)
    (hv' : ∃ h, h⁻¹ * v' * h ∈ GLNormBall ‖c‖ (norm_nonneg c) hc1) (hp : v ^ d = v' ^ d) : v = v' := by
  obtain ⟨h, hh⟩ := hv
  obtain ⟨h', hh'⟩ := hv'
  have pa := isPowerBounded_smul_sub_one_of_conj hc0 hh.1 rfl
  have pa' := isPowerBounded_smul_sub_one_of_conj hc0 hh'.1 rfl
  have pb := isPowerBounded_smul_sub_one_of_conj (v := v⁻¹) (h := h) hc0 hh.2 (by group)
  have cvals : ∀ x y : GL (Fin n) K, Commute x y → Commute (c⁻¹ • ((x : SquareMatrix₆ K n) - 1)) (c⁻¹ • ((y : SquareMatrix₆ K n) - 1)) :=
    fun x y hxy => by
      have hc : Commute (x : SquareMatrix₆ K n) (y : SquareMatrix₆ K n) := by
        show (x : SquareMatrix₆ K n) * y = y * x; rw [← Units.val_mul, hxy.eq, Units.val_mul]
      exact ((hc.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)).smul_left _ |>.smul_right _
  have := tors hdK hc1 hcd pa' pb (cvals _ _ hvv.symm.inv_right) (cvals _ _ (Commute.inv_right (Commute.refl v)))
    (by rw [hv1 hc0, hv1 hc0, ← Units.val_mul, mul_inv_cancel, Units.val_one])
    (by rw [hv1 hc0, hv1 hc0, ← Units.val_pow_eq_pow_val, hp, Units.val_pow_eq_pow_val])
  rw [hv1 hc0, hv1 hc0] at this
  exact Units.ext this
end SimpleTraceFormula.Desc
end
end
section
open Matrix Filter Topology Metric
open scoped Matrix.Norms.Elementwise
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace SimpleTraceFormula.Desc
theorem isOpen_norm_sub_le {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ} (C : SquareMatrix₆ K n) {ρ : ℝ} (hρ : 0 < ρ) :
    IsOpen {A : SquareMatrix₆ K n | ‖A - C‖ ≤ ρ} := by
  have : {A : SquareMatrix₆ K n | ‖A - C‖ ≤ ρ} = ⋂ i, ⋂ j, (fun A : SquareMatrix₆ K n => (A - C) i j) ⁻¹' closedBall 0 ρ := by
    ext A; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, mem_closedBall, dist_zero_right]
    exact norm_le_iff hρ.le
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (IsUltrametricDist.isOpen_closedBall 0 hρ.ne').preimage (((continuous_id.sub continuous_const).matrix_elem i j))
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d) {n : ℕ}
theorem norm_map_le_pow_iff (hd : 0 < d) (A : SquareMatrix₆ (Fv F u) n) {ρ : ℝ} (h0 : 0 ≤ ρ) : ‖A.map e.ι‖ ≤ ρ ^ d ↔ ‖A‖ ≤ ρ := by
  rw [norm_le_iff (pow_nonneg h0 d), norm_le_iff h0]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Matrix.map_apply, e.nι]; exact pow_le_pow_iff_left₀ (norm_nonneg _) h0 hd.ne'
theorem j_sub (g : GLv (Fin n) u) : ((e.j n g : GLv (Fin n) w) : SquareMatrix₆ (Fv L w) n) - 1 = ((g : SquareMatrix₆ (Fv F u) n) - 1).map e.ι := by
  rw [j_val]; show e.ι.mapMatrix (g : SquareMatrix₆ (Fv F u) n) - 1 = e.ι.mapMatrix ((g : SquareMatrix₆ (Fv F u) n) - 1)
  rw [map_sub, map_one]
theorem baseChange_mem_glNormBall_iff (hd : 0 < d) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (g : GLv (Fin n) u) :
    e.j n g ∈ GLNormBall (ρ ^ d) (pow_nonneg h0 d) (pow_le_one₀ h0 h1) ↔ g ∈ GLNormBall ρ h0 h1 := by
  rw [mem_glNormBall, mem_glNormBall, ← map_inv, j_sub, j_sub, norm_map_le_pow_iff e hd _ h0, norm_map_le_pow_iff e hd _ h0]
theorem j_Bl' (hd : 0 < d) {ρ r : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hr : r = ρ ^ d) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (g : GLv (Fin n) u) : e.j n g ∈ GLNormBall r hr0 hr1 ↔ g ∈ GLNormBall ρ h0 h1 := by
  subst hr; exact baseChange_mem_glNormBall_iff e hd h0 h1 g
end SimpleTraceFormula.Desc
end
end
section
open Matrix Filter Topology Metric
open scoped Matrix.Norms.Elementwise
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace SimpleTraceFormula.Desc
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d : ℕ}
  (e : LocalCyclicExtension u w d) {n : ℕ}
theorem S_open (hd : 0 < d) {ρ0 : ℝ} (h0 : 0 < ρ0) (h1 : ρ0 < 1)
    (hO : ρ0 ^ d < ‖((d : ℕ) : Fv L w)‖ ^ 2) :
    IsOpen {y : GLv (Fin n) w | ∃ k ∈ GLNormBall (K := Fv L w) (n := n) 1 zero_le_one le_rfl, ∃ v ∈ GLNormBall ρ0 h0.le h1.le,
      y = (e.θ n k)⁻¹ * e.j n v * k} := by
  have : CharZero (Fv L w) := charZero_of_injective_algebraMap (algebraMap L (Fv L w)).injective
  have hdK : ((d : ℕ) : Fv L w) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  set D := ‖((d : ℕ) : Fv L w)‖
  have hD : 0 < D := norm_pos_iff.2 hdK
  have hD1 : D ≤ 1 := dle d
  have hsd : ∀ x, (e.s : Fv L w →+* Fv L w)^[d] x = x := fun x => by rw [pw, s_pow]; rfl
  have hsn : ∀ x, ‖(e.s : Fv L w →+* Fv L w) x‖ = ‖x‖ := e.ns
  have hρd : 0 < ρ0 ^ d := pow_pos h0 d
  have hρd1 : ρ0 ^ d < 1 := hO.trans_le (pow_le_one₀ hD.le hD1)
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨k0, hk0, v0, hv0, rfl⟩
  set C : SquareMatrix₆ (Fv L w) n := Units.val (e.j n v0)
  set ε := ρ0 ^ d * D ^ 2
  have hε : 0 < ε := by positivity
  have hεle : ε ≤ ρ0 ^ d := mul_le_of_le_one_right hρd.le (pow_le_one₀ hD.le hD1)
  set N := {y : GLv (Fin n) w | ‖((e.θ n k0 * y * k0⁻¹ : GLv (Fin n) w) : SquareMatrix₆ (Fv L w) n) - C‖ ≤ ε}
  refine ⟨N, fun y hy => ?_, (isOpen_norm_sub_le C hε).preimage (Units.continuous_val.comp
    (((continuous_const.mul continuous_id).mul continuous_const))), ?_⟩
  · set z := e.θ n k0 * y * k0⁻¹ with hzdef
    have hzC : ‖(z : SquareMatrix₆ (Fv L w) n) - C‖ ≤ ε := hy
    have hCfix : C.map (e.s : Fv L w →+* Fv L w) = C := by
      have := congrArg Units.val (θ_j e v0); rw [θ_val] at this; exact this
    have hC1 : ‖C - 1‖ ≤ ρ0 ^ d := by rw [show C - 1 = _ from j_sub e v0]; exact (norm_map_le_pow_iff e hd _ h0.le).2 hv0.1
    have hz1 : ‖(z : SquareMatrix₆ (Fv L w) n) - 1‖ ≤ ρ0 ^ d := by
      have : (z : SquareMatrix₆ (Fv L w) n) - 1 = ((z : SquareMatrix₆ (Fv L w) n) - C) + (C - 1) := by abel
      rw [this]; exact (matrix_norm_add_le_max _ _).trans (max_le (hzC.trans hεle) hC1)
    have hZ : MatrixTraceZeroPart (e.s : Fv L w →+* Fv L w) d (z : SquareMatrix₆ (Fv L w) n) = MatrixTraceZeroPart (e.s : Fv L w →+* Fv L w) d ((z : SquareMatrix₆ (Fv L w) n) - C) := by
      have : (z : SquareMatrix₆ (Fv L w) n) = ((z : SquareMatrix₆ (Fv L w) n) - C) + C := by abel
      conv_lhs => rw [this]
      rw [ZM_map_add hsd hdK, ZM_eq_zero_of_map_eq_self hsd hdK C hCfix, add_zero]
    have hZle : ‖MatrixTraceZeroPart (e.s : Fv L w →+* Fv L w) d (z : SquareMatrix₆ (Fv L w) n)‖ / D ≤ ρ0 ^ d := by
      rw [hZ]
      calc _ ≤ (‖(z : SquareMatrix₆ (Fv L w) n) - C‖ / D) / D := div_le_div_of_nonneg_right (norm_ZM_le_div hsn hdK _) hD.le
        _ ≤ (ε / D) / D := by gcongr
        _ = ρ0 ^ d := by simp only [ε]; field_simp
    obtain ⟨k', y', hk', hy', hfix, hrel⟩ := newton hsd hsn hdK (z : SquareMatrix₆ (Fv L w) n) (q := ρ0 ^ d / D ^ 2) hρd.le hρd1
      (by positivity) ((div_lt_one (by positivity)).2 hO) (le_of_eq (by simp only [D]; field_simp)) hz1 hZle
    have hk'1 : ‖k' - 1‖ < 1 := (hk'.trans hZle).trans_lt hρd1
    have hu := unit_near k' hk'1
    have hK1 : hu.unit ∈ GLNormBall (K := Fv L w) (n := n) 1 zero_le_one le_rfl := by
      refine ⟨by rw [hu.unit_spec]; exact hk'1.le, ?_⟩
      have := (inv_near _ _ hu.unit.mul_inv (by rw [hu.unit_spec]; exact hk'1)).1
      rw [hu.unit_spec] at this; exact this.trans hk'1.le
    obtain ⟨W0, hW0⟩ := fix_mat e y' hfix
    have hW1 : ‖W0 - 1‖ ≤ ρ0 := by
      have : y' - 1 = (W0 - 1).map e.ι := by
        rw [← hW0]; show e.ι.mapMatrix W0 - 1 = e.ι.mapMatrix (W0 - 1); rw [map_sub, map_one]
      rw [this] at hy'; exact (norm_map_le_pow_iff e hd _ h0.le).1 hy'
    have hWu := unit_near W0 (hW1.trans_lt h1)
    have hW : hWu.unit ∈ GLNormBall ρ0 h0.le h1.le := mem_glNormBall_of_norm_sub_one_le h1 (by rw [hWu.unit_spec]; exact hW1)
    have hjW : ((e.j n hWu.unit : GLv (Fin n) w) : SquareMatrix₆ (Fv L w) n) = y' := by rw [j_val, hWu.unit_spec, hW0]
    have hrelG : e.θ n hu.unit * z = e.j n hWu.unit * hu.unit := Units.ext (by
      rw [Units.val_mul (e.θ n hu.unit) z, Units.val_mul (e.j n hWu.unit), θ_val, hu.unit_spec, hjW]; exact hrel)
    refine ⟨hu.unit * k0, (GLNormBall _ _ _).mul_mem hK1 hk0, hWu.unit, hW, ?_⟩
    have hz' : y = (e.θ n k0)⁻¹ * z * k0 := by rw [hzdef]; group
    rw [hz', map_mul, show e.j n hWu.unit = e.θ n hu.unit * z * hu.unit⁻¹ by rw [hrelG]; group]
    group
  · show ‖((e.θ n k0 * ((e.θ n k0)⁻¹ * e.j n v0 * k0) * k0⁻¹ : GLv (Fin n) w) : SquareMatrix₆ (Fv L w) n) - C‖ ≤ ε
    rw [show e.θ n k0 * ((e.θ n k0)⁻¹ * e.j n v0 * k0) * k0⁻¹ = e.j n v0 by group, sub_self, norm_zero]
    exact hε.le
end SimpleTraceFormula.Desc
end
end
