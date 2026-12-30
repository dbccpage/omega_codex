import Gln.GaussianModel.FormsAsCovers.FibrePowers.Points.RankOne
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Points

noncomputable section
namespace FormsAsCovers.Powers.Points
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology
open Grand.𝔸 Matrix Shtuka
open GaussianFoundations.Integers (constants)
open FormsAsCovers.Graph (base)
open scoped NumberField Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {ε : ℝ} {B : Base}

theorem ultrapower_ultralimit {F Ω : Lin} [Tensor F] [Tensor Ω] (σ : SitedFieldEmbedding F Ω) (𝒰 : Ultrafilter ℕ) (X : ℕ → F.Sub ι) : σ.upow 𝒰 (ulim 𝒰 X) = ulim 𝒰 fun i => σ (X i) := by simp

variable (B n) in
def standard (i : ℕ) : GL (Fin (base n)) 𝔸 := shrink _ (B.ξ i / base n).exp

theorem density_standard (i) : density (standard n B i) = (B.ξ i).exp := by
  rw [standard, density_shrink (Real.exp_pos _), ← Real.exp_nat_mul, mul_div_cancel₀ _ (NeZero.ne _)]

theorem tendsto_standard : Tendsto (standard n B) B.𝒰 (distant _) := tendsto_distant.2
  ⟨tendsto_shrink.comp (Real.tendsto_exp_atTop.comp (B.tendsto.atTop_div_const (Nat.cast_pos.2 (NeZero.pos _)))), .of_forall fun _ => shrink_mem _⟩

variable (L n B) in
def rankOne : B.Point L (base n) := ⟨(onePoint <| standard n B ·), (tendsto_onePoint _ rfl).comp tendsto_standard, by simp [density_standard]⟩

theorem base_rankOne (X : (Sht (matrices L) (base n)).Sub ι) : B.base L ((rankOne L n B).emb X) :=
  B.base_iff.2 ⟨fun ξ => val X (onePoint (shrink _ (ξ / base n).exp)), ((rankOne L n B).emb_eq X).symm⟩

structure Stretches (x : B.Point L n) where
  𝒲 : Ultrafilter ℕ
  le_atTop : (𝒲 : Filter ℕ) ≤ atTop
  pt : ℕ → ℕ → FarPoint n
  generic : Tendsto (fun p => pt p.1 p.2) (𝒲.toFilter.curry B.𝒰) (generic (matrices L) n)
  density : Tendsto (fun p => (density (pt p.1 p.2).g).log - B.ξ p.2) (𝒲.toFilter.curry B.𝒰) (𝓝 0)
  relabel : ∀ᶠ ω in 𝒲, ∃ (r : Pos → Pos) (f : Cond n → Cond (base n)), ∀ i,
    (pt ω i).model (matrices L) = fun w l => ((rankOne L n B).pt i).model (matrices L) (r w) (f l)
  lattice : ∀ᶠ ω in 𝒲, ∃ (i α : _) (S : Split n (base n)), S.Fits (x.pt i).g α ∧ ∀ j, (pt ω j).g = (x.pt i).g * S.gl ((standard n B i)⁻¹ * standard n B j)
  count (t : JointTest L n (base n)) {ε : ℝ} : 0 < ε → ∀ᶠ ω in 𝒲, ∀ᶠ i in B.𝒰,
    jointCount (matrices L) t (pt ω i) ((rankOne L n B).pt i) ≤ t.value x.generic.const (joint x.generic.model (rankOne L n B).generic.model) + ε

theorem tendsto_jointCount {m} [HasField m] (x : B.Point L n) (y : B.Point L m) (t) :
    Tendsto (fun i => jointCount (matrices L) t (x.pt i) (y.pt i)) B.𝒰 (𝓝 (t.value x.generic.const (joint x.generic.model y.generic.model))) := by
  refine (t.tendsto_value B.𝒰 (fun _ => (constants L).incl) _).trans_eq (congrArg _ ?_)
  rw [SitedFieldEmbedding.ulim_const_eq_udiag_comp]
  exact congrArg _ (funext fun b => by cases b <;> rfl)

theorem nonempty_stretches [NeZero n] (x : B.Point L n) : Nonempty (Stretches x) := by
  have : Countable (𝓞 (Fld n)) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  obtain ⟨𝒲, i, α, all⟩ : ∃ (𝒲 : Ultrafilter ℕ) (i : ℕ → ℕ) (α : ℕ → Fin n → 𝓞 (Fld n)), ∀ {P : ℕ → _ → Prop},
      (∀ᶠ i in B.𝒰, ∀ᶠ α in directions (x.pt i).g, P i α) → ∀ᶠ ω in 𝒲, P (i ω) (intDir (α ω)) := by
    obtain ⟨e, onto⟩ := exists_surjective_nat (ℕ × (Fin n → 𝓞 (Fld n)))
    have : ((B.𝒰.toFilter.bind fun i => (directions (x.pt i).g).map (i, ·)).comap fun ω => ((e ω).1, intDir (e ω).2)).NeBot := comap_neBot fun U u => by
      obtain ⟨i, h⟩ := Eventually.exists (show ∀ᶠ i in B.𝒰, ∀ᶠ α in directions (x.pt i).g, (i, α) ∈ U from u)
      obtain ⟨α, h⟩ := Far.exists_int h
      exact (onto (i, α)).imp fun _ e => by rwa [e]
    obtain ⟨𝒲, le⟩ := @exists_ultrafilter_le _ _ this
    exact ⟨𝒲, (e · |>.1), (e · |>.2), fun {P} h => (tendsto_iff_comap.2 le).eventually (p := fun p : ℕ × _ => P p.1 p.2) (eventually_bind.2 h)⟩
  have index : Tendsto i 𝒲 B.𝒰 := fun U u => all (P := fun i _ => i ∈ U) (Eventually.mono u fun _ h => .of_forall fun _ => h)
  have lin := all (x.generic.isLinear.mono fun _ l => directions_isLinear l.stable)
  obtain ⟨S, fit⟩ : ∃ S : ℕ → Split n (base n), ∀ᶠ ω in 𝒲, (S ω).Fits (x.pt (i ω)).g (α ω ·) := by
    have h := (lin.and (all (.of_forall fun i => directions_site_ne (x.pt i).g (t := Pi.single 0 1) (by simp)))).mono fun ω h =>
      exists_fits (α := (α ω ·)) h.1.mem fun z => h.2 (by simp [FarPoint.site, intDir, show ∀ j, (α ω j : Fld n) = 0 from congrFun z])
    have := h.exists.choose_spec.nonempty
    exact skolem.1 h
  have far := ((tendsto_lattice _).comp x.tendsto).comp index
  have long ω := (tendsto_mul_distant (inv_mem (show standard n B (i ω) ∈ _ from shrink_mem _))).comp (tendsto_standard (B := B))
  let γ (ω j : ℕ) : FarPoint n := ⟨(x.pt (i ω)).g * (S ω).gl ((standard n B (i ω))⁻¹ * standard n B j), intDir (α ω)⟩
  have count t {ε} (p : 0 < ε) : ∀ᶠ ω in 𝒲, ∀ᶠ j in B.𝒰,
      jointCount (matrices L) t (γ ω j) ((rankOne L n B).pt j) ≤ t.value x.generic.const (joint x.generic.model (rankOne L n B).generic.model) + ε := by
    filter_upwards [fit, (far.prodMk (tendsto_standard.comp index)).eventually (eventually_jointCount_le (matrices L) t (half_pos p)),
      all ((x.generic.isLinear.and ((tendsto_jointCount x (rankOne L n B) t).eventually_lt_const (lt_add_of_pos_right _ (half_pos p)))).mono fun i h =>
        (lineOpen_jointCount _ t (x.pt i).g _ _).eventually h.1.mem h.2)] with ω fit le lt
    filter_upwards [(long ω).eventually (le _ _ fit)] with j le
    simp only [Function.comp_apply, mul_inv_cancel_left] at le
    exact le.trans ((add_le_add_left lt.le _).trans_eq (by ring))
  have recede : Tendsto (fun p => (γ p.1 p.2).g) (𝒲.toFilter.curry B.𝒰) (recedingFilter n) := fun U u => eventually_curry_iff.2 <|
    (far.eventually (Split.eventually_recedingFilter u)).mono fun ω h => (tendsto_distant.1 (long ω)).1.eventually (h (S ω))
  have linear : ∀ᶠ p in 𝒲.toFilter.curry B.𝒰, (γ p.1 p.2).IsLinear := eventually_curry_iff.2 <|
    (fit.and lin).mono fun ω h => (tendsto_distant.1 (long ω)).2.mono fun _ => h.1.isLinear h.2
  refine ⟨𝒲, ?_, γ, (tendsto_generic_iff _).2 ⟨recede, linear, fun K k => eventually_curry_iff.2 ?_, fun t ε p => ?_⟩, fun U u => eventually_curry_iff.2 ?_,
    fit.mono fun ω fit => ?_, fit.mono fun _ fit => ⟨_, _, _, fit, fun _ => rfl⟩, count⟩
  · rw [← Nat.cofinite_eq_atTop, le_cofinite_iff_eventually_ne]
    exact fun a => ((index.mono_right B.le_atTop).eventually_ne_atTop (i a)).mono fun _ => mt (congrArg i)
  · filter_upwards [fit, all (.of_forall fun i => directions_injOn (x.pt i).g (finite_address (x.pt i).g ((k.add k.neg).insert 0)))] with ω fit inj
    refine .of_forall fun j s a t b e => sub_eq_zero.1 ?_
    rw [← sub_eq_zero, ← FarPoint.site_sub] at e
    obtain ⟨c, sum, -⟩ := exists_coord (m := base n) rfl
    have ker : (S ω).P *ᵥ (s - t) = 0 := c.map_eq_zero_iff.1 <| by
      refine (sum _).trans (Eq.trans (b := ∑ l, (s - t) l * (α ω l : Fld n)) ?_ ((embeddingInAlgebraicClosure₂ n).injective (by simpa [FarPoint.site, γ, intDir] using e)))
      simp only [← congrFun fit.dir, mulVec, vecMul, dotProduct, Rat.cast_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Rat.cast_mul, map_apply]; ring)
    have same : address (γ ω j).g (s - t) = address (x.pt (i ω)).g (s - t) := by rw [Split.address_gl, ker]; simp
    refine inj (.inr ?_) (.inl (map_zero _)) (e.trans (by simp [FarPoint.site]))
    rw [← same, map_sub, sub_eq_add_neg]; exact Set.add_mem_add a (Set.neg_mem_neg.2 b)
  · filter_upwards [((tendsto_leastCount (matrices L) t).comp (tendsto_stableRecedingFilter.2 ⟨recede, linear.mono fun _ l => l.stable⟩)).eventually_const_le (sub_lt_self _ (half_pos p)),
      (eventually_curry_iff (p := fun p => jointCount _ _ (γ p.1 p.2) ((rankOne L n B).pt p.2) ≤ _)).2 (count (t.relabel .inl fun _ => (·, 0)) (half_pos p))] with q lo hi
    change (γ q.1 q.2).count _ t ≤ t.value x.generic.const x.generic.model + _ at hi
    rw [x.generic.isGeneric t] at hi
    dsimp only [Function.comp] at lo; linarith
  · refine ((x.density.comp index).eventually_mem u).mono fun ω h => .of_forall fun j => Set.mem_of_eq_of_mem ?_ h
    have := (density_pos (x.pt (i ω)).g).ne'
    simp only [γ, density_mul, Split.density_gl, density_inv, show absDet (standard n B (i ω)) = (density _)⁻¹ from (inv_inv _).symm, density_standard]
    simp [Real.log_mul, this]; ring
  · obtain ⟨r, f, e⟩ := (S ω).exists_relabel (matrices L) (x.pt (i ω)).g (onePoint (standard n B (i ω)))
    refine ⟨r, f, fun j => ?_⟩
    simpa only [fit.embedding_unitDir_vecMul, mul_inv_cancel_left] using! e ((standard n B (i ω))⁻¹ * standard n B j)

namespace Stretches
variable {x : B.Point L n} (s : Stretches x) (X : (Sht (matrices L) n).Sub ι)

theorem eventually_near (p : 0 < ε) : ∀ᶠ ω in s.𝒲, ∃ Y, dist (ulim B.𝒰 fun i => val X (s.pt ω i)) ((rankOne L n B).emb Y) ≤ ε := by
  obtain ⟨e, small⟩ := Sht.exists_gap_lt X (ε := ε / 5) (by positivity)
  filter_upwards [s.relabel, eventually_curry_iff.1 ((((hasValues_val X).tendsto e).comp s.generic).eventually_le_const small)] with ω ⟨r, f, same⟩ near
  let y := (rankOne L n B).generic
  have gap : (e.relabel r fun _ => f).gap y.const y.model (ulim B.𝒰 fun i => (Kbar L).incl (val X (s.pt ω i))) ≤ ε / 5 :=
    le_of_tendsto (y.tendsto_gap _ _) (near.mono fun i h => by simpa only [Function.comp_apply, same] using! h)
  obtain ⟨Z, mem, le⟩ := (e.relabel r fun _ => f).exists_invariant y.const y.model
  obtain ⟨Y, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 (y.isGeneric.range_emb.ge mem)
  refine ⟨Y, ?_⟩
  rw [← ((Kbar L).incl.upow B.𝒰).isometry.dist_eq, Base.Point.incl_emb, ultrapower_ultralimit]
  have a := (e.relabel r fun _ => f).apart_le_gap (e.relabel r fun _ => f) y.const y.model (ulim B.𝒰 fun i => (Kbar L).incl (val X (s.pt ω i)))
  exact ((e.relabel r fun _ => f).dist_le_gap y.const y.model _ _).trans (by linarith)

abbrev toBase : Base := ⟨(uiter s.𝒲 fun _ => B.𝒰).map fun p => p.1.pair p.2, fun a => B.ξ a.unpair.2,
  fun U u => eventually_uiter.2 (.of_forall fun _ => by simpa using B.tendsto.eventually_mem u)⟩

theorem tendsto_unpair : Tendsto Nat.unpair s.toBase.𝒰 (s.𝒲.toFilter.curry B.𝒰) := fun _ u => eventually_uiter.2 (by simpa using! eventually_curry_iff.1 u)

def toPoint : s.toBase.Point L n := ⟨_, s.generic.comp s.tendsto_unpair, s.density.comp s.tendsto_unpair⟩

theorem tendsto_pair : Tendsto (fun p : ℕ × ℕ => p.1.pair p.2) (uiter s.𝒲 fun _ => B.𝒰) s.toBase.𝒰 := tendsto_map

variable (L) in
def iterate : SitedFieldEmbedding (s.toBase.Field L) (FieldUltrapower s.𝒲 (B.Field L)) :=
  (FieldUltraproduct.iterate s.𝒲 (fun _ => B.𝒰) fun _ _ => (Kbar L).lin).comp (FieldUltraproduct.reindex (fun _ => (Kbar L).lin) s.tendsto_pair)

@[simp] theorem iterate_ultralimit (Y : ℕ → (Kbar L).lin.Sub ι) : s.iterate L (ulim _ Y) = ulim s.𝒲 fun ω => ulim B.𝒰 fun i => Y (ω.pair i) := by
  rw [iterate, SitedFieldEmbedding.comp_apply, FieldUltraproduct.reindex_ultralimit, FieldUltraproduct.iterate_ultralimit]

theorem iterate_emb : s.iterate L (s.toPoint.emb X) = ulim s.𝒲 fun ω => ulim B.𝒰 fun i => val X (s.pt ω i) := by
  rw [Base.Point.emb_eq, iterate_ultralimit]; simp [toPoint]

theorem exists_emb : ∃ p : SitedFieldEmbedding (Sht (matrices L) n) (FieldUltrapower s.𝒲 (Sht (matrices L) (base n))), ∀ {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι),
    (rankOne L n B).emb.upow s.𝒲 (p X) = s.iterate L (s.toPoint.emb X) := ((rankOne L n B).emb.upow s.𝒲).exists_lift ((s.iterate L).comp s.toPoint.emb) fun ι _ X => by
  refine (((rankOne L n B).emb.upow s.𝒲).range.closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨Y, near⟩ := skolem.1 (s.eventually_near X (half_pos p))
  refine ⟨_, SitedFieldEmbedding.range_self _ (ulim s.𝒲 Y), lt_of_le_of_lt ?_ (half_lt_self p)⟩
  rw [SitedFieldEmbedding.comp_apply, iterate_emb, ultrapower_ultralimit]
  exact le_of_tendsto (tendsto_dist_ultralimit ..) near

theorem rk_inf_le (Y : (Sht (matrices L) (base n)).Sub ι) :
    rk (s.iterate L (s.toPoint.emb X) ⊓ udiag s.𝒲 _ ((rankOne L n B).emb Y)) ≤ rk (x.emb X ⊓ (rankOne L n B).emb Y) := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨e, a⟩ := Sht.exists_gap_lt X (ε := ε / 7) (by positivity)
  obtain ⟨e', b⟩ := Sht.exists_gap_lt Y (ε := ε / 7) (by positivity)
  obtain ⟨t, c, test⟩ := exists_test e e'
  let y := (rankOne L n B).generic
  have old := neg_le_of_abs_le (test x.generic.const x.generic.model y.model (x.generic.emb X) (y.emb Y))
  rw [x.generic.isGeneric e.kernel, show e'.kernel.value x.generic.const y.model = _ from y.isGeneric _, IsGeneric.gap_emb,
    show e'.gap x.generic.const y.model (y.emb Y) = _ from y.isGeneric.gap_emb Y e'] at old
  rw [← ((Kbar L).incl.upow B.𝒰).toEmb.rk_eq (x.emb X ⊓ _), iterate_emb, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf]
  refine le_of_tendsto (tendsto_rk_ultralimit ..) ?_
  filter_upwards [s.count t (ε := ε / 7) (by positivity), eventually_curry_iff.1 (s.generic.eventually ((((hasValues_val X).tendsto e).eventually_le_const a).and
    ((tendsto_count _ e.kernel).eventually_const_le (sub_lt_self _ (show 0 < ε / 7 by positivity)))))] with ω count near
  conv_lhs => rw [Base.Point.emb_eq, ← ultralimit_inf]
  refine le_of_tendsto (tendsto_rk_ultralimit ..) ?_
  filter_upwards [count, near, y.tendsto.eventually ((((hasValues_val Y).tendsto e').eventually_le_const b).and
    ((tendsto_count _ e'.kernel).eventually_const_le (sub_lt_self _ (show 0 < ε / 7 by positivity))))] with i count near near'
  have new := le_of_abs_le (test (constants L).incl ((s.pt ω i).model (matrices L)) ((y.pt i).model (matrices L)) ((Kbar L).incl (val X (s.pt ω i))) ((Kbar L).incl (val Y (y.pt i))))
  rw [← (Kbar L).incl.toEmb.rk_eq]
  simp only [Hom.map_inf, Base.Point.incl_emb]
  simp only [FarPoint.count, jointCount] at count near near'
  linarith [near.1, near.2, near'.1, near'.2]

end Stretches

variable (L n) in
structure Dense [NeZero n] where
  𝒲 : Ultrafilter ℕ
  le_atTop : (𝒲 : Filter ℕ) ≤ atTop
  emb : SitedFieldEmbedding (Sht (matrices L) n) (FieldUltrapower 𝒲 (Sht (matrices L) (base n)))
  flow {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι) (t : ℝ) : emb ((Sht.scaling _ n).emb t X) = ((Sht.scaling _ (base n)).emb t).upow 𝒲 (emb X)
  const {ι : Type} [Finite ι] (C : (Const L).Sub ι) : emb (Sht.const _ n C) = udiag 𝒲 _ (Sht.const _ (base n) C)
  legs {ι : Type} [Finite ι] {Z : L.Sub ι} : legField L n Z →
    emb (Sht.leg₁ L n Z) = udiag 𝒲 _ (Sht.leg₁ L (base n) Z) ∧ emb (Sht.leg₂ L n Z) = udiag 𝒲 _ (Sht.leg₂ L (base n) Z)

theorem legField_base [NeZero n] : legField L (base n) = legField L n := by unfold legField embeddingInAlgebraicClosure₂; rfl

theorem Stretches.exists_dense [NeZero n] {x : B.Point L n} (s : Stretches x) : ∃ p : Dense L n, p.𝒲 = s.𝒲 ∧ ∀ {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι),
    ((rankOne L n B).emb.upow p.𝒲 (p.emb X) = ulim p.𝒲 fun ω => ulim B.𝒰 fun i => val X (s.pt ω i)) ∧
      ∀ Y, rk (p.emb X ⊓ udiag p.𝒲 _ Y) ≤ rk (x.emb X ⊓ (rankOne L n B).emb Y) := by
  obtain ⟨p, e⟩ := s.exists_emb
  have inj {ι : Type} [Finite ι] {X Y : Lin.Sub _ ι} (e : (rankOne L n B).emb.upow s.𝒲 X = (rankOne L n B).emb.upow s.𝒲 Y) : X = Y :=
    ((rankOne L n B).emb.upow s.𝒲).isometry.injective e
  have diag {ι : Type} [Finite ι] (Y : (Sht (matrices L) (base n)).Sub ι) : (rankOne L n B).emb.upow s.𝒲 (udiag _ _ Y) = udiag s.𝒲 _ ((rankOne L n B).emb Y) := by simp
  have same {ι : Type} [Finite ι] (Z : (Kbar L).lin.Sub ι) : s.iterate L (udiag _ _ Z) = udiag s.𝒲 _ (udiag B.𝒰 _ Z) := by
    simp only [← ulim_const_eq_ultrapowerDiagonal]; exact s.iterate_ultralimit _
  refine ⟨⟨s.𝒲, s.le_atTop, p, fun X t => inj ?_, fun C => inj ?_, fun {ι _ Z} z => ?_⟩, rfl, fun X => ⟨(e X).trans (s.iterate_emb X), fun Y => ?_⟩⟩
  · obtain ⟨Y, _, eq⟩ := exists_ultralimit_eq (p X)
    trans ((B.flow L).emb t).upow s.𝒲 ((rankOne L n B).emb.upow s.𝒲 (p X))
    · rw [e, e, Base.Point.emb_flow, Base.Point.emb_eq]
      simp only [Base.flow, CoverField.powScaling_emb, ultrapower_ultralimit]
      rw [s.iterate_ultralimit, s.iterate_ultralimit]; simp only [ultrapower_ultralimit]
    · simp only [← eq, ultrapower_ultralimit, Base.Point.emb_flow]
  · rw [e, diag, Base.Point.emb_const, Base.Point.emb_const]; exact same _
  · obtain ⟨Z, -, rfl⟩ := (SubField.range_incl (Kbar L).field).ge (legField_le_closure L n z)
    have w : legField L (base n) ((Kbar L).incl Z) := by rwa [legField_base]
    constructor <;> apply inj <;> rw [e, diag]
    · exact (congrArg _ (s.toPoint.emb_leg₁ z)).trans ((same _).trans (congrArg _ ((rankOne L n B).emb_leg₁ w).symm))
    · refine (congrArg _ (s.toPoint.emb_leg₂ z)).trans (Eq.trans ?_ (congrArg _ ((rankOne L n B).emb_leg₂ w).symm))
      rw [s.iterate_ultralimit]; simp
  · rw [← ((rankOne L n B).emb.upow s.𝒲).toEmb.rk_eq]
    simpa only [Hom.map_inf, e, diag] using s.rk_inf_le X Y

theorem exists_dense [NeZero n] (x : B.Point L n) : ∃ p : Dense L n, ∀ (X : (Sht (matrices L) n).Sub Unit) Y,
    rk (p.emb X ⊓ udiag p.𝒲 _ Y) ≤ rk (x.emb X ⊓ (rankOne L n B).emb Y) := (nonempty_stretches x).elim fun s => s.exists_dense.imp fun _ h X => (h.2 X).2

end FormsAsCovers.Powers.Points
