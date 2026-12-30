import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.DeterminantBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.CommonRegularSheaf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.BigPoles

noncomputable section
namespace FormsAsCovers.Summit.Total
open Filter Topology Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period NumberField Diagonal.True
open GaussianFoundations (Lin World)
open FormsAsCovers.Cover.Model (Special)
open scoped Pointwise

variable {L : Lin} [World L] [Arith L] {n o d : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} {T : Total 𝓖 𝓗 S} (full : T.IsFull) {J P α : Type} [Countable J] [Divisors P] [Fintype α]

theorem exists_leg (j) : ∃ f, ∀ p, T.val p (full.hom.exp (full.holds.half j)) = (T.place p).1.det.G f := by
  obtain ⟨r, e⟩ : ∃ r, parts 𝓖 𝓗 S (full.hom.exp (full.holds.half j)) = (0, 0, r, 0) := ⟨_, Prod.ext (by simp [parts, Core.IsFull.hom, Powers.expMap])
    (Prod.ext (by simp [parts, Core.IsFull.hom, Powers.expMap, Source.Holds.half, Core.IsFull.holds])
      (Prod.ext rfl (by simp [parts, Core.IsFull.hom, Powers.expMap, Source.Holds.half, Core.IsFull.holds])))⟩
  have k {n} [HasField n] (c : Chain n) (a) : c.val (anomalyExponent a) = c.fieldAnomaly a := by simp [anomalyExponent, Chain.fieldAnomaly]
  have leg (q : Pair n) : q.det.val (legs (Graph.base n) r) = q.chain.val (legs n r) := by
    simp only [legs, Fintype.linearCombination_apply, Fin.sum_univ_two, map_add, map_rat_smul, Matrix.cons_val, ← Chain.fieldMirror_val, k, ← Pair.first, ← Pair.second]; rfl
  exact ⟨-(legs _ r).val, fun p => by have := leg (T.place p).1; simp [val, back, e, Over.val, Pair.val] at this ⊢; linarith⟩

theorem eventually_low : ∀ᶠ A in (T.ballBase full).counted.models, ∃ v, Exact.IsBasePolytope (T.place · |>.1.det) 0 ((T.ballBase full).pull v) ∧ A.model.Pseudo (v - majorant) := by
  let B := T.ballBase full
  filter_upwards [eventually_all.2 fun j => B.counted.eventually_mem (full.holds.half j)] with A mem
  obtain ⟨k, mem⟩ := (eventually_all.2 mem).exists
  choose f e using exists_leg full
  have side (j) : IsPolytope fun G : Val (A.model.E k) => max (G ⟨_, mem j⟩) 0 := IsPolytope.sup (Toric.isPolytope_lin _) .zero
  have q := (side 0).add (side 1)
  have big : A.model.IsBig _ := ⟨A.model.isConvex q, fun _ => add_nonneg (le_max_right ..) (le_max_right ..), (Prime.Yoneda.vol_box full).trans_eq <| .symm <|
    (A.model.vol_eq q).symm.trans (((A.piece k).chart.vol_eq q).trans ((congrArg (Volume.vol · _) (A.piece k).numbers).trans (Powers.Vol.vol_comap _ _ q)))⟩
  obtain ⟨C, C0, h⟩ := big.exists_pseudo Divisors.majorant_mem
  refine ⟨_, (congrArg (Exact.IsBasePolytope _ 0) ?_).mp (.smul C0.le (.add (.sup (.unit (f 0)) (.line 0)) (.sup (.unit (f 1)) (.line 0)))), h⟩
  ext p
  refine B.cases p (fun q => ?_) fun p z => ?_
  · rw [Counted.Base.pull_val]; simp [← e]; exact .inl rfl
  have this (ψ) : T.val p (full.hom.exp ψ) = 0 := DFunLike.congr_fun (Counted.Base.val_zero z) ψ
  rw [Counted.Base.pull_zero z]; simp [← e, this]

variable (o) in
def IsLargeOrder : Prop := Graph.base n < o ∧ ∃ C ≥ 0, ∀ f p, |(T.place p).1.det.G f| ≤ f.gauge o * (C * (T.ballBase full).size p)

theorem eventually_isGauged : ∀ᶠ o in atTop, IsLargeOrder o full :=
  let ⟨C, z, h⟩ := (T.isTame full).ball; (eventually_gt_atTop _).and (h.mono fun _ h => ⟨C, z, h⟩)

def IsUnder {X : Summit.Model P d} {turn : (α → Special n) → P → P} {c} (R : Far.ModelWithoutLines o 𝓖 X turn c) (π : P → T.P) : Prop :=
  R.size = (T.ballBase full).pull majorant ∘ π ∧ (∀ ⦃D⦄, IsConvex D → R.Comes ((T.ballBase full).pull D ∘ π)) ∧ R.e = 2

theorem exists_polarisationWithoutLines (large : IsLargeOrder o full) {A₀ : (T.ballBase full).counted.Atlas} {X : Summit.Model P d} {π : P → T.P} {Γ : Set (Special n)} {turn : (α → Special n) → P → P} {label}
    (low : ∃ v, Exact.IsBasePolytope (T.place · |>.1.det) 0 ((T.ballBase full).pull v) ∧ A₀.model.Pseudo (v - majorant)) (count : Γ.Countable) (h : Ready 𝓖 X (Γ ∪ Γ⁻¹) turn label)
    {f : A₀.model.Hom X ((T.ballBase full).pull · ∘ π)} (flow_over_base : h.Φ.Footing f) (onto : Function.Surjective π) (moves : ∀ g, ∃ k : Special n, ∀ p, π (turn g p) = k • π p)
    (label_inv : ∀ g m φ, label g (label g⁻¹ ((X.chart m).x φ)) = (X.chart m).x φ) (turn_inv : ∀ g p, turn g (turn g⁻¹ p) = p) (pulls : ∀ g, Exact.Pulls (turn g))
    (glides : IsBoundedNearIdentity (𝓝 1) turn X.weak) (envelops : ∀ {u}, IsConvex u → HasConvexEnvelope (𝓝 1) turn X.weak u)
    (const : ∀ {t}, 0 < t → ∀ a, h.Φ.hom t (Variety.emb X.k _ a) = Variety.emb X.k _ a) :
    ∃ R : Far.ModelWithoutLines o 𝓖 X turn (fun p => (T.place (π p)).1.det), IsUnder full R π ∧ R.ready.B = h.B ∧ R.ready.Φ.hom = h.Φ.hom ∧ R.label = label := by
  let B := T.ballBase full
  have size : B.pull majorant = B.size := Counted.Base.descends_size.pull_eq
  refine ⟨{ Γ := _, countable := count.union (count.preimage inv_injective), inv_mem m := by simpa [or_comm] using m, label, ready := h, label_inv, turn_inv, pulls, glides, envelops, const, map := f, flow_over_base
            onto q := (onto q.1).imp fun p e u => (congrArg (B.pull u) e).trans (Counted.Base.pull_val q), fixed g u c := funext fun p => ?_, unit φ := ?_
            gauge := large.2.imp fun C => .imp_right fun l f p => (size ▸ l f (π p) : _ ≤ _ * (C * B.pull majorant (π p))), order := large.1, low := ?_ },
    ⟨rfl, fun D c => ⟨D, c, rfl⟩, rfl⟩, rfl, rfl, rfl⟩
  · obtain ⟨k, e⟩ := moves g
    have same : B.val (k • π p) = B.val (π p) := AddMonoidHom.ext fun ψ => (congrArg (T.val _) (full.symmetry_exp k ψ)).symm.trans (T.val_symmetry k _ _)
    refine (congrArg _ (e p)).trans (eq_of_forall_dist_le fun ε z => ?_)
    obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt z (weak (k • π p) + weak (π p))
    obtain ⟨Δ, -, l⟩ := Counted.Base.Descends.limit c δ pos
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith! [abs_le.1 (same ▸ l (k • π p)), abs_le.1 (l (π p))]
  · obtain ⟨ψ, e⟩ := T.exists_exp full φ
    have k := Counted.Base.descends_unit (B := B) ψ
    exact ⟨_, k.isConvex, funext fun p => (congrFun k.pull_eq _).trans (e _)⟩
  obtain ⟨v, built, k⟩ := low
  exact ⟨_, built.comp π, (congrArg X.Pseudo (congrArg (· ∘ π) (map_sub B.pull ..))).mp (k.pull f)⟩

open GaussianFoundations GaussianFoundations.Laurent Variety in
theorem flow_const {W : Source d} (f : full.source.Hom W) (flow : ∀ {t : ℝ}, 0 < t → ∀ A : Lin.Sub _ (Unit ⊕ Unit), f.emb (full.source.φ.emb t A) = W.φ.emb t (f.emb A)) {t}
    (p : 0 < t) (a) : W.flow t (emb W.K W.F a) = emb W.K W.F a := by
  obtain ⟨A, m, e⟩ := (f.const _).1 ((Volume.const_iff W.k).2 ⟨a, rfl⟩)
  obtain ⟨C, const, rfl⟩ := full.exists_const A m
  have z : (0 : ℝ) < t := mod_cast p
  rw [← W.scalars.adjoins.1, W.flow_emb p]
  refine congrArg _ (Op.graph_inj.1 ((graph_ofFEmb ..).trans ((congrArg _ e.symm).trans (.trans ?_ e))))
  rw [← flow z, ← full.source.𝓚.flow none z, (full.source.𝓕 none).φ.emb_const _ const]

theorem moves_inv (g : Special n) (j ψ) : Cover.Model.moves 𝓖 𝓗 S.factor g j (Cover.Model.moves 𝓖 𝓗 S.factor g⁻¹ j ψ) = ψ := by
  obtain _ | _ | _ := j
  exacts [rfl, rfl, by change resGL n g.toGL • resGL n g⁻¹.toGL • (show Exponent n from ψ) = _; simp]

variable (gen : Powers.HasGenerators S.F.consts)
include gen

theorem eventually_polarisationWithoutLines (large : IsLargeOrder o full) (C : J → full.source.Small) : ∀ᶠ A in T.counted.aligned, ∀ j,
    ∃ (R : Far.ModelWithoutLines o 𝓖 A.model (fun g p => (g ())⁻¹ • p) (T.place · |>.1.det)) (k : Counted.IsGood T.P (W := T.counted) full.fibres (C j) A) (S : _),
      IsUnder full R id ∧ R.ready.B = k.fibred A.places S ∧ R.ready.Φ.hom = T.counted.flow ∧ R.label = fun g => (T.symmetry (g ())).change.hom := by
  let B := T.ballBase full
  obtain ⟨⟨Γ, count, ready⟩, A₀, low, flow_over_base⟩ := And.intro (true_total (layered T.rank full.left) gen full) ((eventually_low full).and (eventually_countable_forall.2 fun j =>
    Counted.eventually_flow_over_base (P' := T.P) (W := T.counted) (W₀ := B.counted) full.fibres B.hom rfl (C j))).exists
  filter_upwards [B.eventually_hom A₀, Counted.aligned_le (eventually_countable_forall.2 fun j => ready (Γ ∪ Γ⁻¹) Set.subset_union_left (count.union (count.preimage inv_injective)) (C j))] with A ⟨f, e⟩ all j
  obtain ⟨h, good, S, a, b⟩ := all j
  refine (exists_polarisationWithoutLines full large (π := id) (f := f) low count h (flow_over_base j (Y := A.places) good S h.Φ f a b (congrArg (·.hom) e) fun ψ => (Counted.Base.descends_unit (B := B) ψ).pull_eq.symm)
    Function.surjective_id (fun _ => ⟨_, fun _ => rfl⟩) (fun g m φ => ?_) (by simp) (fun _ _ => T.moves.convex _) (T.glides ()) (T.envelops ())
    (b ▸ flow_const full full.hom fun p _ => full.fibres.flow p _)).imp fun _ ⟨u, k⟩ => ⟨good, S, u, k.1.trans a, k.2.1.trans b, k.2.2⟩
  erw [(A.piece m).x φ, (T.symmetry _).change_x, (T.symmetry _).change_x]
  exact congrArg _ (funext fun _ => moves_inv ..)

omit full in
theorem HasSquare.eventually_polarisationWithoutLines (k : T.HasSquare) (large : IsLargeOrder o k.full) (C : J → k.full.source.Small) : ∀ᶠ B in k.counted.aligned, ∀ ⦃A⦄ (above : k.Above A B) j,
    ∃ (R : Far.ModelWithoutLines o 𝓖 above.model (turn ·⁻¹) (fun p => (T.place (Twin.π 0 p)).1.det)) (good : Counted.IsGood _ k.fibres (C j) B) (S : _),
      IsUnder k.full R (Twin.π 0) ∧ R.ready.B = good.fibred above.places S ∧ R.ready.Φ.hom = k.counted.flow ∧ R.label = (k.symmetry · |>.change.hom) := by
  obtain ⟨⟨Γ, count, ready⟩, A₀, low, flow_over_base⟩ := And.intro (true_square (layered T.rank k.full.left) gen k) ((eventually_low k.full).and (eventually_countable_forall.2 fun j =>
    Counted.eventually_flow_over_base (P' := Twin T.under) (W := k.counted) (W₀ := (T.ballBase k.full).counted) k.fibres k.fibres.hom rfl (C j))).exists
  filter_upwards [square_over_ball k A₀, Counted.aligned_le (eventually_countable_forall.2 fun j => ready (Γ ∪ Γ⁻¹) Set.subset_union_left (count.union (count.preimage inv_injective)) (C j))]
    with B maps all A above j
  obtain ⟨⟨f, e, val⟩, h, good, S, a, b⟩ := And.intro (maps above) (all j above)
  refine (exists_polarisationWithoutLines k.full large low count h (flow_over_base j (Y := above.places) good S h.Φ f a b e val) (fun p => ⟨⟨fun _ => p, rfl⟩, rfl⟩) (fun _ => ⟨_, fun _ => rfl⟩)
    (fun g m φ => ?_) (fun g x => by simp [turn, Twin.π]) (T.pulls_turn ·⁻¹) T.glides_twin T.envelops_twin
    (b ▸ flow_const k.full k.fibres.hom fun p _ => k.fibres.flow p _)).imp fun _ ⟨u, k⟩ => ⟨good, S, u, k.1.trans a, k.2.1.trans b, k.2.2⟩
  erw [(B.piece m).x φ, (k.symmetry _).change_x, (k.symmetry _).change_x, (k.exists_symmetry g).choose_spec.2, (k.exists_symmetry g⁻¹).choose_spec.2]
  exact congrArg _ (funext fun _ => moves_inv ..)

end FormsAsCovers.Summit.Total
