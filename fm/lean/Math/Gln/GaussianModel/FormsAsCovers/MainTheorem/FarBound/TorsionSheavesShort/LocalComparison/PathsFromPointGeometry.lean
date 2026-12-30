import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PointGeometry
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.GoodPrimeNode
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.ScalarInstances

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open Grand Filter NumberField FormsAsCovers.Graph FormsAsCovers.Infinity.Pole
open Grand.Limit (Divisors IsConvex)
open Wild.Base (surface Pencils)
open FormsAsCovers.Tests.Hecke (Good)
open Main (Given Choices)
open Wild (orders)
attribute [-simp] Grand.Chain.val_apply

section
variable {P : Type} {n N : ℕ} [HasField n] [NeZero n] [NeZero N] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (ℓ : Good n N) (guides : Finset (Option ℝ))

abbrev legExp (e : Bool) : Exponent (base n) := cond e (Wild.fast ℓ) (Wild.fast ℓ).exponentFieldMirror

def whole (c : P → Chain (base n)) : P → ℝ := orders c (Wild.fast ℓ) ⊓ orders c (Wild.fast ℓ).exponentFieldMirror

def guided : Set (Exponent (base n)) := ⋃ s ∈ guides, Subtype.val '' Line.PrimeToPointPath.needed ℓ s

theorem finite_guided : (guided ℓ guides).Finite := guides.finite_toSet.biUnion fun _ _ => (((Set.finite_range _).insert _).insert _).image _

theorem zeros_fast {c : Chain (base n)} (f : c.IsFixed) : c.zFin ℓ.v = (Graph.step ℓ.v)⁻¹ * max (c.val (Wild.fast ℓ)) 0 ∧ (c.z = 0 ↔ 0 ≤ c.val (Wild.fast ℓ)) := by
  rw [val_anomalyExponent, eq_inv_mul_iff_mul_eq₀ (GraphBandOrders.step_pos (v := ℓ.v)).ne', mul_comm]; exact Period.Local.zeros_fieldAnomaly ℓ f

theorem legExp_nonneg {c : Chain (base n)} (f : c.IsFixed) (z : IsFinite c) : ∀ e, 0 ≤ c.val (legExp ℓ e)
  | true => (zeros_fast ℓ f).2.1 z.1
  | false => ((zeros_fast ℓ f.isFixed_fieldMirror).2.1 (by simpa using z.2)).trans_eq (c.fieldMirror_val _)

def reference [Divisors P] {b : Far.Scales.Band P} {c : P → Chain (base n)} (chains : IsChains c) (eq : b.z = (c · |>.z)) : Far.Scales.Point b :=
  have concavity φ : IsConvex (-orders c φ) := Divisors.unit_mem (neg_mem (chains.unit φ))
  .finite (whole ℓ c ⊓ b.V) (by rw [whole, neg_inf, neg_inf]; exact Divisors.sup_mem (Divisors.sup_mem (concavity _) (concavity _)) b.concave) fun p pos =>
    ⟨(congrFun eq p).trans ((zeros_fast ℓ (chains.fixed p)).2.2 (pos.le.trans ((min_le_left ..).trans (min_le_left ..)))), min_le_right ..⟩

end

namespace Trail
variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {N : ℕ} [NeZero N] {ℓ : Good G.n N} {V inner : C.T.P → ℝ} {σ : P → C.T.P} {b : Far.Scales.Band P}
  (t : Trail ℓ (C.pr · |>.det) (fun p : C.chained.Place => p.1) V inner) (guides : Finset (Option ℝ))

def needs : Set (Exponent (base G.n)) := {t.aux, t.aux.exponentFieldMirror, t.first, t.last} ∪ t.fixed.choose ∪ .range (t.φ true) ∪ (.range (legExp ℓ) ∪ guided ℓ guides)

theorem finite_needs : (t.needs guides).Finite :=
  (((Set.toFinite _).union t.fixed.choose_spec.1).union (Set.finite_range _)).union ((Set.finite_range _).union (finite_guided ..))

set_option maxHeartbeats 3200000 in
theorem exists_path_of_point_geometry (chains : IsChains fun p => (C.pr (σ p)).det) (eq : b.z = C.fast ∘ σ ∧ b.V = V ∘ σ) {x : Far.Scales.Point b} (core : x.core = t.core (C.pr · |>.det) true ∘ σ)
    (narrow : ∀ (j : ℕ) D, (∀ i, D ≤ orders (fun p => (C.pr (σ p)).det) (t.u j i)) → x.Narrows D (1 / (j + 1))) {A : C.chained.counted.Atlas} {small} (Y : A.model.Over)
    {ord : reached A →+ P → ℝ} (same : ∀ φ : smalls A small, ord (ofSmall φ).1 = orders (fun p => (C.pr (σ p)).det) φ) (needs : t.needs guides ⊆ smalls A small)
    (late : ∀ j, C.exponent (t.v j) ∈ reached A) {E} (poles : IsConvex E ∧ 0 ≤ E ∧ ∀ p : C.chained.Place, 0 < t.core (C.pr · |>.det) true p.1 → E p = 0) :
    ∃ r : Line.PrimeToPointPath Y (small.V.comap (reached A).subtype) ord (torusOf A).ord (cond · x (reference ℓ chains eq.1)), Nonempty (r.Node ℓ (C.pr <| σ ·) guides) ∧
      r.wide false = whole ℓ (fun p => (C.pr (σ p)).det) ∧ ∀ j, E ≤ (r.X j).A ∧ (fun p : C.chained.Place => inner p.1) ≤ (r.X j).U ⊓ (r.X j).z := by
  classical
  have base := Wild.Base.isChains C.T C.target.square.full; have fixed p := (C.pr p).det_fixed; have two : Graph.base G.n = 2 := C.T.bases.two
  let c := Wild.Base.chain C.T C.target.square.full; let _ := (finite_guided ℓ guides).fintype
  let ψ : Bool ⊕ guided ℓ guides → _ := Sum.elim (legExp ℓ) Subtype.val
  have charts : ∀ i, ψ i ∈ smalls A small | .inl e => needs (.inr (.inl ⟨e, rfl⟩)) | .inr i => needs (.inr (.inr i.2))
  have regular (i p) (z : IsFinite (C.pr p).det) : 0 ≤ (C.pr p).det.val (ψ i) := by
    obtain e | ⟨φ, m⟩ := i
    · exact legExp_nonneg ℓ (fixed p) z e
    obtain ⟨_, -, φ, -, rfl⟩ := Set.mem_iUnion₂.1 m
    exact φ.2.2 ⟨fixed p, z⟩
  have layers s := (Wild.isLayered_witness (G := ℓ) s base).choose_spec
  obtain ⟨D, mild, big⟩ := Wild.exists_mild (c := c) ((Set.finite_range fun e => -orders c (legExp ℓ e)).union
    (guides.finite_toSet.image fun s => (Wild.isLayered_witness (G := ℓ) s base).choose)) (by
      rintro _ (⟨e, rfl⟩ | ⟨s, -, rfl⟩)
      exacts [⟨Divisors.unit_mem (neg_mem (base.unit _)), fun p z => neg_nonpos.2 (regular (.inl e) _ z), Wild.hasPole_legs (G := ℓ) (c := c) _ (by cases e <;> simp)⟩, (layers s).1])
  have under : ∀ i, -orders c (ψ i) ≤ D := by
    rintro (e | ⟨φ, m⟩)
    · exact big _ (.inl ⟨e, rfl⟩)
    obtain ⟨s, i, φ, k, rfl⟩ := Set.mem_iUnion₂.1 m
    exact ((layers s).2.1 φ k).trans (big _ (.inr ⟨s, i, rfl⟩))
  obtain ⟨f, g, W, parts, all⟩ := t.crosses Y ψ E (fun i => ⟨regular i, (Wild.le_of_mild two mild).imp fun _ h p q => (under i p).trans (h p q)⟩) poles
  choose R X joins zeros width first second large on using all
  have slow := mem_reached.1 (charts (.inl false)).1; have quick := mem_reached.1 (charts (.inl true)).1
  have old := Wild.Base.legs_over A ℓ Y slow quick
  let π := old.wider mild.1 fun q => mild.2.1 _ q.2
  have above : π.Over (Wild.Base.finites c) := ⟨fun q => max_le (old.1 q) (mild.2.1 _ q.2), old.2⟩
  have fast : ∃ k : ℕ, f ≤ k • (π.u⁺ + π.v⁺) := by
    obtain ⟨s, s0, fast⟩ := exists_isFast ℓ
    refine ⟨⌈s⌉₊, le_trans (b := s • π.v⁺) (fun p => ?_) ?_⟩
    · refine ((congrFun parts.1 p).symm.trans ((t.fast.2 (fixed _)).trans (fast (fixed _)).symm)).trans_le (le_of_eq ?_)
      rw [show Chain.val _ (s • _) = s * _ from map_smul (C.pr p.1).det.G s (Wild.fast ℓ).val, negPart_def, ← mul_neg]
      exact ((mul_max_of_nonneg _ _ s0.le).trans (congrArg _ (mul_zero s))).symm
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact smul_le_smul (Nat.le_ceil s) (le_add_of_nonneg_left (posPart_nonneg _)) s0.le (add_nonneg (posPart_nonneg _) (posPart_nonneg _))
  choose R' X' r y shares _ _ off holds using fun j =>
    (joins j).double.exists_holds (fun _ => fixed _) above ⟨rfl, rfl⟩ fast (Wild.le_of_mild two (Wild.sup_mild (Wild.Base.legs_mild Y slow quick) mild))
  have mem {φ} (m : φ ∈ ({t.aux, t.aux.exponentFieldMirror, t.first, t.last} : Set _) := by simp) : φ ∈ smalls A small := needs (.inl (.inl (.inl m)))
  have own i : t.φ true i ∈ smalls A small := needs (.inl (.inr ⟨i, rfl⟩))
  have curve j i := (AddSubgroup.closure_le (smalls A small)).2 (fun _ m => needs (.inl (.inl (.inr m)))) (t.fixed.choose_spec.2 j i)
  have val (φ : smalls A small) : (torusOf A).ord (ofSmall φ).1 = orders c φ := ord_exponent _
  have unit (φ : smalls A small) : Wild.Base.IsMonomial Y (-orders c φ) ((torusOf A).fn Y (ofSmall φ).1) := val φ ▸ (torusOf A).isMonomial Y (ofSmall φ).1
  have chart {f} {X : Cross (surface Y ⊤) f} {v} (h : X.Divides 0 v) : (-v)⁺ ≤ X.A := sup_le (neg_le_iff_add_nonneg'.2 <| h.le ·) X.nonneg
  have node j : (R' j).Takes (orders c <| ψ ·) (Finset.univ.map .inl) (orders c <| t.u j ·) (orders c (t.v j)) (orders c (-t.aux)) := by
    have k := (first j).within Cross.within_double
    refine .within ⟨k.clears, fun i => k.regular (.inr (.inr i)), Finset.forall_mem_map.2 fun e _ => ?_, k.den, k.kills⟩ (r j)
    obtain ⟨a, node⟩ := t.node
    refine (first j).divides (k := a * (Graph.step ℓ.v)⁻¹) ((first j).regular (.inr (.inr (.inl e)))) fun p pos => ?_
    obtain ⟨i, -, min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => (c p).val (t.φ false i)
    replace min : t.core (C.pr · |>.det) false p.1 = _ := (Finset.inf'_apply ..).trans min
    have m : Sum.inl i ∈ t.cuts (Bool ⊕ guided ℓ guides) false := Finset.mem_map_of_mem _ (Finset.mem_univ i)
    obtain ⟨-, u, v⟩ := node p.1 ((pos _ m).trans_eq min.symm)
    rw [(zeros_fast ℓ (fixed _)).1, ← mul_assoc] at u; rw [(zeros_fast ℓ (fixed _).isFixed_fieldMirror).1, ← mul_assoc, Chain.fieldMirror_val] at v
    exact ⟨_, m, min.ge.trans (by cases e; exacts [v, u])⟩
  replace first j := ((first j).within Cross.within_double).within (r j); replace second j := (second j).within (y j)
  refine ⟨{
    I := (cond · (t.I true) (Bool ⊕ guided ℓ guides))
    finite := Bool.rec (Finite.of_fintype (Bool ⊕ guided ℓ guides)) (Finite.of_fintype (t.I true))
    φ := Bool.rec (fun i : Bool ⊕ guided ℓ guides => ofSmall ⟨_, charts i⟩) fun i : t.I true => ofSmall ⟨_, own i⟩
    s := Bool.rec (Finset.univ.map (.inl : Bool ↪ Bool ⊕ guided ℓ guides)) (Finset.univ (α := t.I true))
    wide := (cond · x.core (whole ℓ fun p => (C.pr (σ p)).det))
    t := ofSmall ⟨-t.aux, neg_mem mem⟩, j₀ := t.j₀, u := fun j i => ofSmall ⟨_, curve j i⟩, v := (⟨_, late ·⟩), R := R', X := X', shares, vol := rfl, ends := ⟨rfl, rfl⟩
    ξ := (torusOf A).fn Y (ofSmall ⟨t.first, mem⟩).1, γ := (torusOf A).fn Y (ofSmall ⟨t.last, mem⟩).1, first := -orders c t.first, last := -orders c t.last
    core := Bool.forall_bool.2 ⟨⟨Finset.univ_nonempty.map, (Finset.inf'_map ..).trans (eq_of_forall_le_iff fun _ => by simp [same, whole]; rfl)⟩,
      Finset.univ_nonempty (α := t.I true), by simp only [same, core, cond]; exact funext fun _ => by simp⟩
    regular := by
      rintro (_ | _) i p pos <;> refine le_of_le_of_eq ?_ (congrFun (same _) p).symm
      · exact regular i _ ⟨(zeros_fast ℓ (fixed _)).2.2 (pos.le.trans (min_le_left ..)),
          by simpa using (zeros_fast ℓ (fixed (σ p)).isFixed_fieldMirror).2.2 ((pos.le.trans (min_le_right ..)).trans (Chain.fieldMirror_val ..).ge)⟩
      exact (pos.trans_eq (congrFun core p)).le.trans (Finset.inf'_le (orders (C.pr · |>.det) <| t.φ true ·) (Finset.mem_univ (α := t.I true) i) _)
    zeros := by rw [same, eq.1, map_neg]; exact funext fun _ => (t.fast.1 (fixed _)).symm
    on j p := by simp only [same, eq.2]; exact t.on j _
    narrow j := Bool.forall_bool.2 ⟨fun _ _ => trivial, by simpa only [same, cond] using narrow j⟩
    takes j := by
      simp only [val, ord_exponent (late j)]
      exact ⟨node j, (second j).clears, fun i => (second j).regular (.inl i), fun i _ => (second j).nil (.inl i) (Finset.mem_map_of_mem _ (Finset.mem_univ (α := t.I true) i)),
        (second j).den, (second j).kills⟩
    fibre j := by rw [val]; exact ⟨(first j).regular (.inr (.inl true)), (second j).regular (.inr (.inl true))⟩
    width := ⟨W, fun j => by rw [Cross.width, (y j).band]; exact width j⟩
    monomial := unit ⟨-t.aux.exponentFieldMirror, neg_mem mem⟩
    framed j := ⟨⟨unit ⟨t.first, mem⟩, parts.1, (zeros j).1.trans (r j).2.symm, chart ((first j).regular (.inr (.inl false)))⟩,
      unit ⟨t.last, mem⟩, parts.2, (zeros j).2.trans (y j).2.symm, chart ((second j).regular (.inr (.inl false)))⟩
    meet := t.fast.2.meets ℓ _ _ t.fast.1 }, ⟨c, base, _, holds, fun j => ⟨fun q => max_le (above.1 q) (off j q), above.2⟩, fun _ => ⟨rfl, rfl⟩,
      fun _ s m => le_sup_of_le_left (le_sup_of_le_right (big _ (.inr ⟨s, m, rfl⟩))),
      fun _ i => ⟨1, (congrArg _ (val _)).trans_le ((le_sup_of_le_left (le_sup_of_le_right (under i))).trans (one_smul ..).ge)⟩,
      fun φ => if m : φ ∈ guided ℓ guides then Sum.inr ⟨φ, m⟩ else Sum.inl true, fun s m φ k => ?_⟩, rfl,
    fun j => ⟨(large j).trans (y j).3, (on j).trans (congrArg₂ _ (y j).1 (y j).2).ge⟩⟩
  have i : φ.1 ∈ guided ℓ guides := Set.mem_iUnion₂.2 ⟨s, m, φ, k, rfl⟩
  simp only [dif_pos i]; exact ⟨same _, val _⟩

end Trail
end FormsAsCovers.Summit.Far.Boxes
