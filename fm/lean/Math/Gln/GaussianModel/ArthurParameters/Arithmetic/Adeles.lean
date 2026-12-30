import Gln.GaussianModel.ArthurParameters.Statement
import Gln.GaussianModel.ArthurParameters.Arithmetic.Points
import Gln.GaussianModel.ArthurParameters.Arithmetic.Completion
import Gln.GaussianModel.Foundations.Ideles.Volume

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters
open NumberField MeasureTheory Matrix GaussianFoundations.Ideles Topology
open GaussianFoundations.Ideles renaming ev → evAt
open scoped AdeleRing
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable {E : Type} [Field E] [NumberField E] (v : Place E)

namespace Arithmetic
variable {v} {w : Place E}

def adele (y : mixedEmbedding.mixedSpace E) (x : ∀ v : Place E, v.adicCompletion E) (h : ∀ᶠ v in .cofinite, x v ∈ v.adicCompletionIntegers E) : 𝔸[E] :=
  withArch y (0, ⟨x, h⟩)

@[simp] theorem arch_adele (y x h) : arch (adele (E := E) y x h) = y := arch_withArch ..
@[simp] theorem ev_adele (y x h) : evAt v (adele y x h) = x v := rfl
@[simp] theorem arch_adeleAt (x) : arch (adeleAt v x) = 0 := map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace E)
@[simp] theorem ev_adeleAt (x) : evAt v (adeleAt v x) = x := by classical exact Pi.single_eq_same (M := fun v : Place E => v.adicCompletion E) v x
@[simp] theorem ev_adeleAt_ne (h : w ≠ v) (x) : evAt w (adeleAt v x) = 0 := by classical exact Pi.single_eq_of_ne (M := fun v : Place E => v.adicCompletion E) h x

@[fun_prop] theorem continuous_adeleAt : Continuous (adeleAt v) := by
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, hasBasis_small.tendsto_right_iff]
  intro N ne
  filter_upwards [Metric.closedBall_mem_nhds 0 (norm_pos_iff.2 (Nat.cast_ne_zero.2 ne : (N : v.adicCompletion E) ≠ 0))] with x hx
  refine ⟨by classical simp, fun w => ?_⟩
  obtain rfl | h := eq_or_ne w v
  · simpa using hx
  · simp [h]

theorem matrixAt_apply (h : GL n (v.adicCompletion E)) (a b) :
    matrixAt v h a b = (if a = b then 1 else 0) + adeleAt v (h a b - if a = b then 1 else 0) := rfl

@[simp] theorem ev_matrixAt (h : GL n _) : GeneralLinearGroup.map (evAt v) (matrixAt v h) = h := by
  ext a b : 2; by_cases a = b <;> simp [matrixAt_apply, *]
@[simp] theorem ev_matrixAt_ne (ne : w ≠ v) (h : GL n _) : GeneralLinearGroup.map (evAt w) (matrixAt v h) = 1 := by
  ext a b : 2; by_cases a = b <;> simp [matrixAt_apply, *]
@[simp] theorem arch_matrixAt (h : GL n _) : GeneralLinearGroup.map arch (matrixAt v h) = 1 := by
  ext a b : 2; by_cases a = b <;> simp [matrixAt_apply, *]

theorem ext_adeles {g h : GL n 𝔸[E]} (p : GeneralLinearGroup.map arch g = .map arch h) (q : ∀ v, GeneralLinearGroup.map (evAt v) g = .map (evAt v) h) :
    g = h := Units.ext <| Matrix.ext fun a b => Adele.ext congr($p a b) fun v => congr($(q v) a b)

instance instSecondCountableTopologyAdicCompletionRingOfIntegers : SecondCountableTopology (v.adicCompletion E) :=
  (Function.LeftInverse.isEmbedding (ev_adeleAt (v := v)) (continuous_ev v) continuous_adeleAt).secondCountableTopology

end Arithmetic

namespace Chevalley
open Arithmetic

def rootWord {d} (α : Fin d → C.Root) (c : Fin d → R) : GL n R := (List.ofFn fun j => G.x (α j) (c j)).prod

theorem map_rootWord {d} (α : Fin d → C.Root) (f : R →+* S) (c) : GeneralLinearGroup.map f (G.rootWord α c) = G.rootWord α fun j => f (c j) := by
  simp [rootWord, map_list_prod, Function.comp_def, map_x]

theorem exists_rootWord {d} (α : Fin d → C.Root) {I J : Type} (p : ∀ g ∈ G.scheme R, ∃ c, G.rootWord α c = g) (q : ∀ g ∈ G.scheme S, ∃ c, G.rootWord α c = g)
    {g} (m : g ∈ G.scheme ((I → R) × (J → S))) : ∃ c, G.rootWord α c = g := by
  choose r hr using fun w => p _ (G.map_mem_scheme ((Pi.evalRingHom _ w).comp (RingHom.fst _ _)) m)
  choose c hc using fun w => q _ (G.map_mem_scheme ((Pi.evalRingHom _ w).comp (RingHom.snd _ _)) m)
  let y (j : Fin d) : (I → R) × (J → S) := ((r · j), (c · j))
  refine ⟨y, Units.ext <| Matrix.ext fun a b => Prod.ext (funext fun w => ?_) (funext fun w => ?_)⟩
  · have := hr w
    rw [show r w = fun j => (Pi.evalRingHom _ w).comp (RingHom.fst _ _) (y j) from rfl, ← map_rootWord] at this
    simpa using congr($this a b)
  · have := hc w
    rw [show c w = fun j => (Pi.evalRingHom _ w).comp (RingHom.snd _ _) (y j) from rfl, ← map_rootWord] at this
    simpa using congr($this a b)

theorem scheme_adeles : G.scheme 𝔸[E] = G.points 𝔸[E] := by
  refine le_antisymm (fun g m => ?_) G.points_le_scheme
  obtain ⟨d, α, word : ∀ (R : Type) [CommRing R] [IsLocalRing R], ∀ g ∈ G.scheme R, ∃ c, G.rootWord α c = g⟩ := G.exists_covering_word
  obtain ⟨y, hy⟩ := G.exists_rootWord α (word ℝ) (word ℂ) (G.map_mem_scheme arch m)
  have (v : Place E) : ∃ x, G.rootWord α x = GeneralLinearGroup.map (evAt v) g ∧ ((∀ a b, ‖evAt v (g a b)‖ ≤ 1) → ∀ j, x j ∈ v.adicCompletionIntegers E) := by
    by_cases h : ∀ a b, ‖evAt v (g a b)‖ ≤ 1
    · obtain ⟨k, l, e⟩ := G.exists_of_entries (v.adicCompletionIntegers E).subtype Subtype.val_injective (G.map_mem_scheme (evAt v) m)
        fun a b => ⟨⟨_, mem_integers.2 (h a b)⟩, rfl⟩
      obtain ⟨x, rfl⟩ := word _ k l
      exact ⟨_, (G.map_rootWord α _ x).symm.trans e, fun _ j => (x j).2⟩
    · exact (word _ _ (G.map_mem_scheme (evAt v) m)).imp fun _ e => ⟨e, (absurd · h)⟩
  choose x hx int using this
  have all := Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => eventually_norm_le (g a b)
  rw [show g = G.rootWord α fun j => adele (y j) (x · j) (all.mono fun v h => int v h j) from
    ext_adeles (by simp [map_rootWord, hy]) (by simp [map_rootWord, hx])]
  exact list_prod_mem (by simp [x_mem])

instance : G.Generates 𝔸[E] := ⟨G.scheme_adeles⟩

theorem mem_points_adeles {g} : g ∈ G.points 𝔸[E] ↔
    GeneralLinearGroup.map arch g ∈ G.points _ ∧ ∀ v, GeneralLinearGroup.map (evAt v) g ∈ G.points _ := by
  refine ⟨fun m => ⟨G.map_mem_points _ m, fun _ => G.map_mem_points _ m⟩, fun h => G.scheme_adeles.le (G.mem_scheme.2 fun P m => ?_)⟩
  have {S : Type} [CommRing S] (f : 𝔸[E] →+* S) (h : GeneralLinearGroup.map f g ∈ G.points S) : f (ev g.1 P) = f 0 := by
    rw [map_ev, ← coe_map, G.mem_scheme.1 (G.points_le_scheme h) P m, map_zero]
  exact Adele.ext (this _ h.1) fun v => this _ (h.2 v)

theorem mem_rational {g} : g ∈ G.rational E ↔ ∀ a b, g.1 a b ∈ (algebraMap E 𝔸[E]).range :=
  G.mem_map_points _ (AdeleRing.algebraMap_injective (𝓞 E) E) g.2

theorem mem_integral_iff {g} : g ∈ G.integral v ↔ ∀ a b, g.1 a b ∈ v.adicCompletionIntegers E :=
  (G.mem_map_points _ Subtype.val_injective g.2).trans (forall₂_congr fun _ _ => ⟨fun ⟨x, e⟩ => e ▸ x.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩)

instance (μ : Measure (G.points 𝔸[E])) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := G.unimodular ((algebraMap E _).comp (Rat.castHom E)) μ
instance (μ : Measure (G.points (v.adicCompletion E))) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := G.unimodular (Rat.castHom _) μ

instance : DiscreteTopology (G.rational E) := by
  have (a b : n) : ∀ᶠ g : G.rational E in 𝓝 1, g.1.1 a b - (1 : Matrix n n _) a b ∈ cube E 2⁻¹ :=
    (((G.isClosedEmbedding_points.continuous.comp continuous_subtype_val).matrix_elem a b).sub continuous_const).tendsto' (1 : G.rational E) 0
      (sub_self _) (cube_mem_nhds (by simp))
  refine discreteTopology_of_isOpen_singleton_one (isOpen_iff_mem_nhds.2 ?_)
  rintro _ rfl
  filter_upwards [Filter.eventually_all.2 fun a => Filter.eventually_all.2 (this a)] with g h
  refine Subtype.ext (G.isClosedEmbedding_points.injective (Matrix.ext fun a b => sub_eq_zero.1 ?_))
  obtain ⟨x, e⟩ := sub_mem (G.mem_rational.1 g.2 a b) (G.mem_rational.1 (one_mem _) a b)
  exact e.symm.trans (by rw [eq_zero_of_mem_cube (Set.mem_of_eq_of_mem e (h a b)) two_inv_lt_one, map_zero])

instance : Countable (G.rational E) := countable_of_Lindelof_of_discrete
instance : IsClosed (G.rational E : Set (G.points 𝔸[E])) := Subgroup.isClosed_of_discreteTopology

theorem coe_integral : (G.integral v : Set (G.points (v.adicCompletion E))) = (·.1.1) ⁻¹' (v.adicCompletionIntegers E : Set (v.adicCompletion E)).matrix :=
  Set.ext fun _ => G.mem_integral_iff v

theorem isCompact_integral : IsCompact (G.integral v : Set (G.points (v.adicCompletion E))) :=
  G.coe_integral v ▸ G.isClosedEmbedding_points.isCompact_preimage (isCompact_integers v).matrix

theorem isOpen_integral : IsOpen (G.integral v : Set (G.points (v.adicCompletion E))) :=
  G.coe_integral v ▸ (Valued.isOpen_valuationSubring _).matrix.preimage G.isClosedEmbedding_points.continuous

def component : G.points 𝔸[E] →* G.points (v.adicCompletion E) := G.mapPoints (evAt v)

theorem coe_place (x) : (G.place v x).1 = matrixAt v x := rfl
@[simp] theorem component_place (x) : G.component v (G.place v x) = x := Subtype.ext (ev_matrixAt _)

theorem commute_place {g} (e : G.component v g = 1) (x) : Commute g (G.place v x) :=
  have e : GeneralLinearGroup.map (evAt v) g.1 = 1 := congr($e.1)
  Subtype.ext (ext_adeles (by simp [coe_place]) fun w => by obtain rfl | ne := eq_or_ne w v <;> simp [coe_place, *])

@[fun_prop] theorem continuous_place : Continuous (G.place v) := .subtype_mk (.comp
  (.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map continuous_adeleAt))) continuous_subtype_val) _

@[fun_prop] theorem continuous_component : Continuous (G.component v) := ((continuous_ev v).generalLinearGroup_map.comp continuous_subtype_val).subtype_mk _

theorem dense_component : Dense (G.component v '' G.rational E) := fun g => by
  let H := ((G.rational E).map (G.component v)).map (Subgroup.subtype _)
  have key (α c) : G.x α c ∈ H.topologicalClosure := (v.denseRange_algebraMap E).induction_on c (isClosed_closure.preimage (G.continuous_x α)) fun a =>
    subset_closure ⟨_, ⟨G.mapPoints (algebraMap E _) ⟨_, G.x_mem α a⟩, ⟨_, G.x_mem α a, rfl⟩, rfl⟩, by simp [component, map_x]⟩
  exact closure_subtype.2 (G.points_le (fun _ c => ⟨key _ c, key _ c⟩) g.2)

theorem place_smul_eq {x} {ω : G.Space E} : G.place v x • ω = ω ↔ x = 1 := by
  refine ⟨fun e => ?_, by simp +contextual⟩
  induction ω using QuotientGroup.induction_on with | _ g
  obtain ⟨γ, -, e⟩ := QuotientGroup.eq.1 e.symm
  obtain rfl : γ = 1 := map_injective' (f := arch.comp (algebraMap E 𝔸[E])) (RingHom.injective _) <|
    (congrArg (GeneralLinearGroup.map arch) e).trans (by simp [coe_place])
  have : g⁻¹ * (G.place v x * g) = 1 := Subtype.ext (e.symm.trans (map_one _))
  simpa [inv_mul_eq_one] using congr(G.component v $this)

end Chevalley
end ArthurParameters
