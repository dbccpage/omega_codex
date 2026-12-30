import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.TwoModulesDistance
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.CancellationEnv

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt X
namespace FP
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
  [Fact l.Prime] {s : Bse c p} {ϱ : ℕ} (T : GaloisSheetClassesAndTurns s.π s.lam ϱ) {Λ : s.π.Loc} (o : ∀ j, Function.Surjective (Λ.sh j)) (a : Fin T.m)
theorem log_natCast_le_log_natCast {x y : ℕ} (h : x ≤ y) : Real.log x ≤ Real.log y := x.eq_zero_or_pos.elim (fun e => by simpa [e] using Real.log_natCast_nonneg y)
  fun e => Real.log_le_log (Nat.cast_pos.2 e) (Nat.cast_le.2 h)
variable (Λ) in
abbrev cS : ExponentialSizeIndexSets c.b where
  ι j := {q : Λ.Sh.ι j // (∃ q', T.cl j (Λ.sh j q') = a) → T.cl j (Λ.sh j q) = a}
  ne j := (Classical.em (∃ q', T.cl j (Λ.sh j q') = a)).elim (fun h => ⟨⟨_, fun _ => h.choose_spec⟩⟩) fun h => ⟨⟨Classical.arbitrary _, fun u => (h u).elim⟩⟩
  small := Λ.Sh.small.imp fun _ h => h.mono fun j h => le_trans (log_natCast_le_log_natCast (card_subtype_le _)) h
include o in
theorem classSheets_class_and_card : ∀ᶠ j in c.UU, ∀ a, (∀ q : (cS T Λ a).ι j, T.cl j (Λ.sh j q.1) = a) ∧ card ((cS T Λ a).ι j) * T.m = card (c.X j).G := T.cls.mono fun j h a => by
  have e : ∃ q', T.cl j (Λ.sh j q') = a := by
    obtain ⟨σ, u⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul ((h a).1.trans_ne card_ne_zero))
    obtain ⟨q, rfl⟩ := o j σ
    exact ⟨q, u⟩
  refine ⟨fun q => q.2 e, ?_⟩
  rw [← (h a).1, ← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  exact congrArg (· * _) (Nat.card_congr ((Equiv.ofBijective _ ⟨(Λ.sh j).2, o j⟩).subtypeEquiv fun q => ⟨fun u => u e, fun u _ => u⟩))
theorem cL_ex : ∃ ψ e, ∃ Λ' : s.π.Loc, Λ' = ⟨cS T Λ a, fun j => (Function.Embedding.subtype _).trans (Λ.sh j), Λ.o, Λ.a, Λ.w, ψ, Λ.N,
    ⟨T.m, (classSheets_class_and_card T o).mono fun _ h => ((mul_comm _ _).trans (h a).2).ge⟩, Λ.tame, e⟩ := s.loc.1 _ _ _ _ _ _ _ _ (Λ.eq.mono fun _ h u => (h.2 u).2)
abbrev cL : s.π.Loc := ⟨cS T Λ a, fun j => (Function.Embedding.subtype _).trans (Λ.sh j), Λ.o, Λ.a, Λ.w, (cL_ex T o a).choose, Λ.N,
    ⟨T.m, (classSheets_class_and_card T o).mono fun _ h => ((mul_comm _ _).trans (h a).2).ge⟩, Λ.tame, (cL_ex T o a).choose_spec.choose⟩
def cE (j : ℕ) : (cL T o a).B.ι j ↪ Λ.B.ι j := (Function.Embedding.subtype _).prodMap (.refl _)
theorem cL_cls : (cL T o a).Cls T.rep T.L (T.τ a) := (T.cls.and (classSheets_class_and_card T o)).mono fun j h σ => .trans
  ⟨fun ⟨q, u⟩ => u ▸ (h.2 a).1 q, fun u => by obtain ⟨q, rfl⟩ := o j σ; exact ⟨⟨q, fun _ => u⟩, rfl⟩⟩ ((h.1 a).2 σ)
theorem class_sheets_partition (r : Equiv.Perm (Fin T.m)) : Prt (ν₁ := fun a => (cL T o (r a)).B) fun a => cE T o (r a) := (classSheets_class_and_card T o).mono fun j h => ⟨fun a => by
    rw [card_prod, card_prod, mul_right_comm, (h _).2, card_of_bijective ⟨(Λ.sh j).2, o j⟩], fun ⟨a₁, q, u⟩ ⟨a', q', u'⟩ e => by
    have e : q.1 = q'.1 ∧ u = u' := Prod.mk.inj e
    obtain rfl : a₁ = a' := r.injective (((h _).1 q).symm.trans (e.1 ▸ (h _).1 q'))
    rw [Subtype.ext e.1, e.2], fun q => ⟨⟨r.symm (T.cl j (Λ.sh j q.1)), ⟨q.1, fun _ => (r.apply_symm_apply _).symm⟩, q.2⟩, rfl⟩⟩
def rtE {j : ℕ} (h : c.AffineMapsAtLevel j) : Equiv.Perm (c.F₁.ι j) := ((c.eF j).trans ((Equiv.mulRight (PeriodBoundGradedLattices.unitOrOne₂ h)).trans (c.eF j).symm)).prodCongr (.refl _)

omit [Fact l.Prime] in
theorem small_pow_four_of_extension (x : Λ.SidesAgreeExceptOrderOne s.e (· = s.i)) : Λ.SideSmallnessCondition s.e (c.Q₀ ^ 4) := by
  obtain ⟨_, h⟩ := s.num
  filter_upwards [h, x.2, c.κτ_Q₀ 4 (r := 0) (by have := c.E_pos; omega) 1] with j h x t
  have t : c.τ j ^ 4 < c.Q₀ j := by simpa [Nat.succ_le_iff] using t
  have v : ∀ u, s.e.e j u * c.τ j ^ 4 ≤ c.Q₀ j ^ 4 := fun u => by
    have : s.e.e j u ≤ c.Q₀ j := by rw [h.2.2.2.1]; rcases u with u | u; exacts [le_rfl, Nat.div_le_self _ _]
    exact (Nat.mul_le_mul this t.le).trans ((sq _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨v, fun i => le_trans (Nat.mul_le_mul_right _ ?_) (v (Sum.inl i)), fun u => le_trans (Nat.mul_le_mul (x.1 u).le (Nat.le_self_pow (by omega) _)) (v (Sum.inr u))⟩
  rw [x.2]; split_ifs; exacts [s.e.pos _ _, le_rfl]
theorem class_sheets_index_map_property {b : Base} {ι ν : ExponentialSizeIndexSets b} (ρ : RenamingFamily ν) (t : ∀ j, ι.ι j → ν.ι j) : IsConstantOnFibres (G := CoverAuxTypeFamily) (fun j x => (equivFin _ (t j x) : ℕ)) fun j x => ρ j (t j x) :=
  fun j _ _ e => congrArg (ρ j) ((equivFin _).injective (Fin.ext e))
def ClassPartsAtDistances (y y' : Λ.Y) (ch : Chain) (r : ℝ × ℝ) : Prop := ∃ u v, (IsPartOnBlocks _ (cE T o a) y u ∧ IsPartOnBlocks _ (cE T o a) y' v) ∧ dist u v = r.1 ∧ dist ((s.π.w.g ch).D.red u) ((s.π.w.g ch).D.red v) = r.2
theorem dist_sq_eq_mean_sq (e : Equiv.Perm (Fin T.m)) {y y' ch} {r : Fin T.m → ℝ × ℝ} (h : ∀ γ, ClassPartsAtDistances T o (e γ) y y' ch (r γ)) :
    dist y y' ^ 2 = (∑ γ, (r γ).1 ^ 2) / T.m ∧ dist ((s.π.w.g ch).D.red y) ((s.π.w.g ch).D.red y') ^ 2 = (∑ γ, (r γ).2 ^ 2) / T.m := by
  choose u v b d d' using h
  exact ⟨((class_sheets_partition T o e).mean (fun γ => (b γ).1) fun γ => (b γ).2).trans (congrArg (· / _) (Finset.sum_congr rfl fun γ _ => congrArg (· ^ 2) (d γ))),
    ((class_sheets_partition T o e).mean (fun γ => (b γ).1.red _) fun γ => (b γ).2.red _).trans (congrArg (· / _) (Finset.sum_congr rfl fun γ _ => congrArg (· ^ 2) (d' γ)))⟩
theorem two_readings_induction {a} {W : Type 1} {G G' : W → Λ.Y → Prop} {wd : _ → _ → W} {bx : ℝ≥0 → W → W → W} (t : ∀ ρ, ∀ u ∈ s.L, G (wd ρ u) (T.rd Λ a ρ (Λ.bar u)))
    (t' : ∀ ρ, ∀ u ∈ s.L, G' (wd ρ u) (T.rd Λ none ρ (Λ.bar u))) (q : ∀ {w w' y y'}, G w y → G w' y' → ∀ r : ℝ≥0, G (bx r w w') (r • (y ⊞₂ y')))
    (q' : ∀ {w w' y y'}, G' w y → G' w' y' → ∀ r : ℝ≥0, G' (bx r w w') (r • (y ⊞₂ y'))) {y y'} (P : T.TwoReadings₂ Λ a y y') : ∃ w, G w y ∧ G' w y' := by
  induction P with
  | atom ρ u m => exact ⟨_, t ρ u m, t' ρ u m⟩
  | box r _ _ _ _ _ _ i i' => exact ⟨_, q i.choose_spec.1 i'.choose_spec.1 r, q' i.choose_spec.2 i'.choose_spec.2 r⟩
section
variable {T o a} {κ μ : ExponentialSizeIndexSets c.b} (ψ : ∀ j, MvPolynomial Bool (𝓞 K) →+* Matrix ((one c.b).ι j) ((one c.b).ι j) (s.π.o.O j))
  (θ : Mat s.π.o.O (((cL T o a).I c.F₁).mul μ) (((c.F₁.mul Λ.a.ix).mul κ).mul (one c.b)))
def WordReadsClassPart (w : LowPointMatrixWord c.g.K ((c.F₁.mul Λ.a.ix).mul κ)) (y : Λ.Y) : Prop := ∃ z, IsPartOnBlocks _ (cE T o a) y z ∧ (s.π.w.fixedPlaceWindowReading _ ψ).Fit (c.hb (c.Q₀ ^ 4)) w ∧
  s.π.w.S.op θ ((s.π.w.fixedPlaceWindowReading _ ψ).ev w) = s.π.w.S.cp 1 z
variable {ψ θ} (q : s.π.w.S.AsymptoticMatrixCondition θ)
include q
theorem WordReadsClassPart.box {w w' y y'} (h : WordReadsClassPart ψ θ w y) (h' : WordReadsClassPart ψ θ w' y') (r : ℝ≥0) : WordReadsClassPart ψ θ (.box r w w') (r • (y ⊞₂ y')) := by
  obtain ⟨z, b, d, e⟩ := h
  obtain ⟨z', b', d', e'⟩ := h'
  have i := (s.law.op_iso _ q).1
  have i' := s.law.cp_iso (ι := (cL T o a).I c.F₁) (ν := μ) 1
  exact ⟨_, b.box b' r, ⟨d, d'⟩, ((i.2.1 _ _).trans (congrArg _ ((i.2.2 _ _).trans ((congrArg₂ _ e e').trans (i'.2.2 _ _).symm)))).trans (i'.2.1 _ _).symm⟩
theorem WordReadsClassPart.gr (sp : ∀ᶠ j in c.UU, ∀ y z, θ j y z ≠ 0 → y.1.1.1 = z.1.1.1 ∧ ∀ u, (y.1.2.2 u : ℕ) = z.1.1.2 u) {w y} (h : WordReadsClassPart ψ θ w y) (ρ : RenamingFamily (c.F₁.mul Λ.a.ix)) :
    WordReadsClassPart ψ θ (.gr (fun _ z => equivFin _ z.1) (fun j z => ρ j z.1) w)
      (s.π.w.S.gr (ι := Λ.I c.F₁) (fun j x => equivFin ((c.F₁.mul Λ.a.ix).ι j) (x.1.1, x.2.2)) (fun j x => ρ j (x.1.1, x.2.2)) y) := by
  obtain ⟨z, b, d, e⟩ := h
  refine ⟨_, b.gr (class_sheets_index_map_property (ι := Λ.I c.F₁) ρ fun j x => (x.1.1, x.2.2)), ⟨class_sheets_index_map_property (ι := (c.F₁.mul Λ.a.ix).mul κ) ρ fun j z => z.1, d⟩,
    op_gr q (class_sheets_index_map_property (ι := (cL T o a).I c.F₁) ρ fun j x => (x.1.1, x.2.2)) (class_sheets_index_map_property (ι := ((c.F₁.mul Λ.a.ix).mul κ).mul (one c.b)) ρ fun j z => z.1.1) (sp.mono fun j e y z u => ?_) e⟩
  have : (y.1.1.1, y.1.2.2) = z.1.1 := Prod.ext (e y z u).1 (funext fun v => Fin.ext ((e y z u).2 v))
  exact ⟨congrArg (fun t => (equivFin ((c.F₁.mul Λ.a.ix).ι j) t : ℕ)) this, congrArg (ρ j) this⟩
theorem WordReadsClassPart.two {w w' y y'} (h : WordReadsClassPart ψ θ w y) (h' : WordReadsClassPart ψ θ w' y') {ch : Chain} {r r' : ℝ} (t : (s.π.w.fixedPlaceWindowReading _ ψ).Fit (c.hb (c.Q₀ ^ 4)) w → (s.π.w.fixedPlaceWindowReading _ ψ).Fit (c.hb (c.Q₀ ^ 4)) w' →
    dist ((s.π.w.fixedPlaceWindowReading _ ψ).ev w) ((s.π.w.fixedPlaceWindowReading _ ψ).ev w') = r ∧ dist ((s.π.w.g ch).D.red ((s.π.w.fixedPlaceWindowReading _ ψ).ev w)) ((s.π.w.g ch).D.red ((s.π.w.fixedPlaceWindowReading _ ψ).ev w')) = r') :
    ClassPartsAtDistances T o a y y' ch (r, r') := by
  obtain ⟨z, b, d, e⟩ := h
  obtain ⟨z', b', d', e'⟩ := h'
  have k := two_eq (s.π.w.g ch) q e e'
  exact ⟨z, z', ⟨b, b'⟩, k.1.trans (t d d').1, k.2.trans (t d d').2⟩
end
theorem class_sheets_restriction_permute (x : Λ.SidesAgreeExceptOrderOne s.e (· = s.i)) (a' γ) (h : T.s a' a = γ) {u} (m : u ∈ s.L) : IsPartOnBlocks _ (cE T o a) (Λ.sheetwiseRightProduct (T.θ a') (Λ.bar u))
    (s.π.w.S.op (ι := (cL T o a).I c.F₁) (κ := (cL T o a).I c.F₁) (fun j => mx _ fun y =>
      ((rtE (Cx.θ j ((c.eG j).symm (T.d j γ * T.rep j ((cL T o a).sh j y.2.1)))) y.1.1, y.1.2), y.2)) ((cL T o a).bar u)) := by
  obtain ⟨y, b⟩ := ((s.bar Λ x).1.val _ u m.1).2.2.1
  have r : IsPartOnBlocks _ (cE T o a) (Λ.bar u) ((cL T o a).bar u) := ⟨y, b, (s.bar Λ x).1.sub (cL T o a) _ rfl rfl rfl (fun _ _ => ⟨rfl, fun _ => rfl⟩) _ u m.1 y b⟩
  refine r.pm (fun j q => (rtE (T.θ a' j (Λ.sh j q.1))).prodCongr (.refl _))
    (fun j q y => (rtE (Cx.θ j ((c.eG j).symm (T.d j γ * T.rep j (Λ.sh j q.1.1)))) y.1, y.2)) ((classSheets_class_and_card T o).mono fun j e q y => ?_)
  change (rtE (T.θ a' j (Λ.sh j q.1.1)) y.1, y.2) = _
  rw [Trn.θ, (e _).1 q.1, h]
theorem ex_wd (hOne : s.π.One s.e s.i s.x (c.Q₀ ^ 4)) (x : Λ.SidesAgreeExceptOrderOne s.e (· = s.i)) (rt : Λ.Rat (c.Q₀ ^ 4)) (γ) : ∃ (f : MvPolynomial Bool (𝓞 K)) (κ : ExponentialSizeIndexSets c.b) (wd : _ → _ → LowPointMatrixWord c.g.K ((c.F₁.mul Λ.a.ix).mul κ)),
    Prime (f.map (algebraMap _ K)) ∧ (∃ m, 0 < m ∧ (f - .X true ^ m).degreeOf true < m) ∧ ∀ a a', T.s a' a = γ → ∃ ψ μ θ,
      (s.π.w.fixedPlaceWindowReading (one c.b) ψ).IsModuleOnCurveFibre f s.π.o.ρ₀ (fun j => s.π.o.π j ⟨s.x, s.fre.2 j⟩) ∧ s.π.w.S.AsymptoticMatrixCondition θ ∧
      ∀ ρ, ∀ u ∈ s.L, WordReadsClassPart (o := o) (a := a) (μ := μ) ψ θ (wd ρ u) (T.rd Λ a' ρ (Λ.bar u)) := by
  obtain ⟨f, κ, wd, pf, mf, h⟩ := hOne T.rep T.L Λ c.F₁ (fun j σ => rtE (Cx.θ j ((c.eG j).symm (T.d j γ * σ)))) T.ok
    ⟨x.1, s.e, Sd1 _ _, x, .of_forall fun _ _ _ => rfl, fun _ => up_iff.2 (.refl _)⟩ (small_pow_four_of_extension x) rt (x.2.mono fun j h => ⟨h.1, fun i u => (h.2 i).trans (if_neg u)⟩)
  refine ⟨f, κ, fun ρ u => .gr (fun _ z => equivFin _ z.1) (fun j z => ρ j z.1) (wd u), pf, mf, fun a a' e => ?_⟩
  obtain ⟨ψ, μ, θ, on, q, sp, h⟩ := h (T.τ a) (cL T o a) s.fre.2 rfl rfl rfl (cL_cls T o a)
  exact ⟨ψ, μ, θ, on, q, fun ρ u m => WordReadsClassPart.gr q sp ⟨_, class_sheets_restriction_permute T o a x a' γ e m, h u m⟩ ρ⟩
theorem key (hOne : s.π.One s.e s.i s.x (c.Q₀ ^ 4)) (x : Λ.SidesAgreeExceptOrderOne s.e (· = s.i)) (rt : Λ.Rat (c.Q₀ ^ 4)) {a x₁ x₂ y₁ y₂} (P : T.TwoReadings₂ Λ a x₁ x₂) (P' : T.TwoReadings₂ Λ a y₁ y₂) (ch : Chain)
    (hn : ∀ᶠ j in c.UU, ch.n j * c.b.H₀ j ≤ c.Q₀ j ^ 4) (γ) : ∃ r, ClassPartsAtDistances T o ((T.s a).symm γ) x₁ y₁ ch r ∧ ClassPartsAtDistances T o ((T.s none).symm γ) x₂ y₂ ch r := by
  obtain ⟨f, κ, wd, pf, mf, h⟩ := ex_wd T o hOne x rt γ
  obtain ⟨ψ, μ, θ, on, q, t⟩ := h ((T.s a).symm γ) a (Equiv.apply_symm_apply _ _)
  obtain ⟨ψ', μ', θ', on', q', t'⟩ := h ((T.s none).symm γ) none (Equiv.apply_symm_apply _ _)
  obtain ⟨w, b₁, b₂⟩ := two_readings_induction T (bx := .box) t t' (WordReadsClassPart.box q) (WordReadsClassPart.box q') P
  obtain ⟨w', d₁, d₂⟩ := two_readings_induction T (bx := .box) t t' (WordReadsClassPart.box q) (WordReadsClassPart.box q') P'
  obtain ⟨r, r', v⟩ := gen_two s.fre.1 s.s2.2 s.fre.2 pf mf w w' ch (hn.mono fun _ h => h.trans_eq (Nat.cast_pow _ _).symm)
  exact ⟨(r, r'), b₁.two q d₁ (v _ ψ on), b₂.two q' d₂ (v _ ψ' on')⟩
theorem one_of (hOne : s.π.One s.e s.i s.x (c.Q₀ ^ 4)) (x : Λ.SidesAgreeExceptOrderOne s.e (· = s.i)) (rt : Λ.Rat (c.Q₀ ^ 4)) (o : ∀ j, Function.Surjective (Λ.sh j)) : T.One Λ := by
  refine fun a x₁ x₂ y₁ y₂ P P' => ⟨?_, fun ch hn => ?_⟩
  · obtain ⟨-, -, _, _, _, -, h⟩ := s.fre.1
    choose r b d using key T o hOne x rt P P' ch1 ((h.and (c.H₀_eq.and c.τ_pos)).mono fun j h => by
      rw [h.2.1, show ch1.n j = 1 from rfl, Nat.cast_one, one_mul]
      exact_mod_cast (Nat.pow_le_pow_right h.2.2 (by have := s.s2.2; omega)).trans h.1.2.2.2.2)
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ((dist_sq_eq_mean_sq T o _ b).1.trans (dist_sq_eq_mean_sq T o _ d).1.symm)
  · choose r b d using key T o hOne x rt P P' ch hn
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ((dist_sq_eq_mean_sq T o _ b).2.trans (dist_sq_eq_mean_sq T o _ d).2.symm)
end FP
theorem class_sheet_pairs : PairStatement := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T χ _ hOne => FP.one_of T hOne χ.ex.1 χ.ex.2.2.2.1 fun j => (χ.ex.2.2.2.2 j).1

end TranscendenceDegreeOne.E
