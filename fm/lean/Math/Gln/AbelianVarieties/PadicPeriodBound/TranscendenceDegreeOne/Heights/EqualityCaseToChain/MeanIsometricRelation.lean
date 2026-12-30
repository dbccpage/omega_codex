import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.TwoSources
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ProjectionsInCone
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.GradingProjection
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.EndpointAtPrime
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.RankLemmas

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open JetTheory (NameSampleSpace Ren)
open HadamardCones (IsometryFamily)
namespace FE
section
variable {X : Type} [MetricSpace X] [Hadamard X] [HCone X] {G : Set (X × X)}
theorem cl_box (b : ∀ (r : ℝ≥0), ∀ p ∈ G, ∀ q ∈ G, (r • (p.1 ⊞₂ q.1), r • (p.2 ⊞₂ q.2)) ∈ G) (r : ℝ≥0) :
    ∀ p ∈ closure G, ∀ q ∈ closure G, (r • (p.1 ⊞₂ q.1), r • (p.2 ⊞₂ q.2)) ∈ closure G := fun _ a _ a' => by
  have s : Continuous fun x : X => r • x := HCone.continuous_smul.comp (.prodMk_right r)
  have s' : ∀ y : X, Continuous fun x : X => y ⊞₂ x := fun y => continuous_box.comp (.prodMk_right y)
  have t : ∀ y : X, Continuous fun x : X => r • (y ⊞₂ x) := fun y => s.comp' (s' y)
  refine map_mem_closure₂' (f := fun p q : X × X => (r • (p.1 ⊞₂ q.1), r • (p.2 ⊞₂ q.2)))
    (fun p => ((t p.1).comp' continuous_fst).prodMk ((t p.2).comp' continuous_snd)) (fun q => ?_) a a' (b r)
  simp only [box_comm _ q.1, box_comm _ q.2]
  exact ((t q.1).comp' continuous_fst).prodMk ((t q.2).comp' continuous_snd)
theorem cl_dist {Z : Type} [MetricSpace Z] {f : X → Z} (i : Continuous f) (d : ∀ p ∈ G, ∀ q ∈ G, dist (f p.1) (f q.1) = dist (f p.2) (f q.2)) :
    ∀ p ∈ closure G, ∀ q ∈ closure G, dist (f p.1) (f q.1) = dist (f p.2) (f q.2) := fun p a _ a' =>
  closure_minimal (fun q b => closure_minimal (fun p a => d p a q b) (isClosed_eq (f := fun p : X × X => dist (f p.1) (f q.1)) (by fun_prop) (by fun_prop)) a)
    (isClosed_eq (f := fun q : X × X => dist (f p.1) (f q.1)) (by fun_prop) (by fun_prop)) a'
theorem mean_mem_of_isometric_relation (E : IsometryFamily X) (cl : IsClosed G) (b : ∀ (r : ℝ≥0), ∀ p ∈ G, ∀ q ∈ G, (r • (p.1 ⊞₂ q.1), r • (p.2 ⊞₂ q.2)) ∈ G)
    (d : ∀ p ∈ G, ∀ q ∈ G, dist p.1 q.1 = dist p.2 q.2) (s : ∀ σ ∈ E.S, ∀ p ∈ G, (σ p.1, σ p.2) ∈ G) {x x'} (m : (x, x') ∈ G) : (E.av x, E.av x') ∈ G := by
  have z : ((0 : X), (0 : X)) ∈ G := by simpa using b 0 _ m _ m
  obtain ⟨r, hr⟩ : ∃ r : X → X, ∀ p ∈ G, (p.1, r p.1) ∈ G := ⟨fun y => @epsilon _ ⟨0⟩ fun y' => (y, y') ∈ G, fun p a => epsilon_spec (p := fun y' => (p.1, y') ∈ G) ⟨p.2, a⟩⟩
  have e : ∀ y y', (y, y') ∈ G → r y = y' := fun y y' a => dist_eq_zero.1 ((d _ (hr _ a) _ a).symm.trans (dist_self y))
  have S : See {y | (y, r y) ∈ G} r := ⟨isSeqClosed_iff_isClosed.1 fun u y a t => by
      have : CauchySeq fun i => r (u i) := Metric.cauchySeq_iff.2 fun ε p =>
        (Metric.cauchySeq_iff.1 t.cauchySeq ε p).imp fun N q i j i' j' => (d _ (a i) _ (a i')).ge.trans_lt (q i j i' j')
      obtain ⟨y', t'⟩ := cauchySeq_tendsto_of_complete this
      exact hr _ (cl.mem_of_tendsto (t.prodMk_nhds t') (.of_forall a)),
    ⟨hr _ z, fun t y a => by simpa using hr _ (b t _ a _ z), fun y a y' a' => by simpa using hr _ (b 1 _ a _ a')⟩,
    fun y a => (d _ a _ z).symm, fun y a y' a' => (d _ a _ a').symm⟩
  obtain ⟨p, q, -⟩ := S.av (E := E) (E' := E) (hr _ m) (fun σ a y u => ⟨hr _ (s σ a _ u), σ, a, e _ _ (s σ a _ u)⟩) fun σ a y u => ⟨σ, a, e _ _ (s σ a _ u)⟩
  rw [e _ _ m] at q
  exact q ▸ p
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
  [Fact l.Prime] {s : Bse c p} {ϱ : ℕ} (T : Trn s.π s.lam ϱ) (Λ : s.π.Loc)
omit [Fact l.Prime] in
theorem fb (ρ : RenamingFamily (c.F₁.mul Λ.a.ix)) : IsConstantOnFibres (ι := Λ.I c.F₁) (G := CoverAuxTypeFamily) (fun j x => equivFin ((c.F₁.mul Λ.a.ix).ι j) (x.1.1, x.2.2)) fun j x => ρ j (x.1.1, x.2.2) :=
  fun j _ _ e => congrArg (ρ j) ((equivFin _).injective (Fin.ext e))
theorem rename_reading (a r ρ y) : s.π.w.S.ren r (T.rd Λ a ρ y) = T.rd Λ a (fun j x => r j * ρ j x) y := by
  have := s.law.grading_rename_compat _ _ r 1 (Λ.sheetwiseRightProduct (T.θ a) y) (fb Λ ρ)
  rw [s.law.rename_one₂ 1 (.of_forall fun _ => rfl)] at this
  exact this.trans (congrArg (fun t => s.π.w.S.gr _ t _) (funext₂ fun _ _ => mul_one _))
theorem pair_rename {a x x'} (r) (h : T.TwoReadings₂ Λ a x x') : T.TwoReadings₂ Λ a (s.π.w.S.ren r x) (s.π.w.S.ren r x') := by
  induction h with
  | atom ρ u m => rw [rename_reading, rename_reading]; exact .atom _ u m
  | box t x x' y y' _ _ i i' => rw [(s.law.rename_iso r).smul, (s.law.rename_iso r).smul, (s.law.rename_iso r).box, (s.law.rename_iso r).box]; exact .box _ _ _ _ _ i i'
omit [Fact l.Prime] in
theorem permutation_matrix_admissible (h : ∀ j, (c.X j).G → c.AffineMapsAtLevel j) :
    s.π.w.S.AsymptoticMatrixCondition (ι := Λ.I c.F₁) (κ := Λ.I c.F₁) fun j => mx _ fun x => ((c.rt (h j (Λ.sh j x.2.1)) x.1.1, x.1.2), x.2) :=
  s.law.quasiIso_of_unit _ (fun j => mx _ fun x => ((((c.eF j).symm (c.eF j x.1.1.1 * (PeriodBoundGradedLattices.unitOrOne₂ (h j (Λ.sh j x.2.1)))⁻¹), x.1.1.2), x.1.2), x.2))
    (.of_forall fun j => by
      constructor <;> exact (MumfordTateTateForms.N.functionMatrix_mul_functionMatrix _ _).trans ((congrArg _ (funext fun x => by simp [Cx.rt])).trans MumfordTateTateForms.N.functionMatrix_id))
omit [Fact l.Prime] in
theorem exists_const_eventually_local : ∃ C : ℝ, ∀ᶠ j in c.UU, JetTheory.Loc (fun ω α => letterCount₂ (c := c) s.T.n₁ (Uz δ) j α ω) ∧
    JetTheory.H (fun ω α => letterCount₂ (c := c) s.T.n₁ (Uz δ) j α ω) ≤ C * c.lg j := ⟨card ((Uz δ).σ g δ) * (3 * c.lam : ℕ), c.ν_eq.mono fun j a => by
  have L : JetTheory.Loc fun ω (α : (Uz δ).σ g δ) => c.LetterResidueMap j ((Uz δ).at _ α) ω := ⟨Finset.univ.image fun e => JetTheory.nm (l ^ c.ν j) (c.nl j (.inl e)), fun _ _ e => funext fun y => by
    simp only [LetterResidueMap, JetTheory.coord, e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ ((Uz δ).at _ y))))]⟩
  have f : JetTheory.FunOf (fun ω α => letterCount₂ (c := c) s.T.n₁ (Uz δ) j α ω) fun ω (α : (Uz δ).σ g δ) => c.LetterResidueMap j ((Uz δ).at _ α) ω :=
    fun _ _ e => funext fun α => by simp only [letterCount₂, congrFun e α]
  refine ⟨L.funOf f, (JetTheory.H_mono L f).trans ((U.Sh.H_card L).trans ?_)⟩
  rw [card_fun, ZMod.card, Nat.cast_pow (l ^ _), Real.log_pow, mul_assoc]
  gcongr
  exact (Real.log_le_log (Nat.cast_pos.2 (NeZero.pos _)) (Nat.cast_le.2 a.2.1)).trans_eq (by rw [Nat.cast_pow, Real.log_pow]; rfl)⟩
def AuxiliaryPairRelation₂ (a : Option (Fin ϱ)) : Set (Λ.Y × Λ.Y) := closure {q | T.TwoReadings₂ Λ a q.1 q.2}
variable {T Λ} {a : Option (Fin ϱ)} {x x' y y' : Λ.Y}
theorem reading_pair_mem_relation (ρ) {u} (m : u ∈ s.L) : (T.rd Λ a ρ (Λ.bar u), T.rd Λ none ρ (Λ.bar u)) ∈ AuxiliaryPairRelation₂ T Λ a := subset_closure (.atom ρ u m)
theorem gc_tw {u} (m : u ∈ s.L) : (T.tw Λ a (Λ.bar u), T.tw Λ none (Λ.bar u)) ∈ AuxiliaryPairRelation₂ T Λ a := reading_pair_mem_relation _ m
theorem gc_b (r : ℝ≥0) : ∀ p ∈ AuxiliaryPairRelation₂ T Λ a, ∀ q ∈ AuxiliaryPairRelation₂ T Λ a, (r • (p.1 ⊞₂ q.1), r • (p.2 ⊞₂ q.2)) ∈ AuxiliaryPairRelation₂ T Λ a := cl_box (fun r _ u _ v => .box r _ _ _ _ u v) r
theorem gc_box (u : (x, x') ∈ AuxiliaryPairRelation₂ T Λ a) (v : (y, y') ∈ AuxiliaryPairRelation₂ T Λ a) : (x ⊞₂ y, x' ⊞₂ y') ∈ AuxiliaryPairRelation₂ T Λ a := by simpa only [one_smul] using gc_b 1 _ u _ v
theorem gc_alike (O : T.One Λ) (u : (x, x') ∈ AuxiliaryPairRelation₂ T Λ a) (v : (y, y') ∈ AuxiliaryPairRelation₂ T Λ a) : Alike Λ x y x' y' :=
  ⟨cl_dist continuous_id (fun _ u _ v => (O a _ _ _ _ u v).1) _ u _ v, fun ch e =>
    cl_dist ((gradingProjectionStatement_holds (s.π.w.g ch).D).lip _).1.continuous (fun _ u _ v => (O a _ _ _ _ u v).2 ch e) _ u _ v⟩
theorem mean_pair_mem_relation (χ : s.Cut) (O : T.One Λ) (u : (x, x') ∈ AuxiliaryPairRelation₂ T Λ a) : ((χ.E _).av x, (χ.E _).av x') ∈ AuxiliaryPairRelation₂ T Λ a :=
  mean_mem_of_isometric_relation (χ.E _) isClosed_closure gc_b (fun _ u _ v => (gc_alike O u v).1) (by
    rintro _ ⟨q, rfl⟩ z m
    have i := (s.law.rename_iso (ι := Λ.I c.F₁) (χ.ξ.sw q.1 q.2)).1.continuous
    exact (map_mem_closure (t := {q : Λ.Y × Λ.Y | T.TwoReadings₂ Λ a q.1 q.2}) (i.prodMap i) m fun _ u => pair_rename T Λ _ u :)) u
theorem gc_pt (F : s.Kf) (e : Λ.SidesAgreeExceptOrderOne s.e (· = s.i)) {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) (C : ℝ) (hY : ∀ᶠ j in c.UU, JetTheory.Loc (Y j) ∧ JetTheory.H (Y j) ≤ C * c.lg j) :
    (s.π.w.pt c.lg _ Y, s.π.w.pt c.lg _ Y) ∈ AuxiliaryPairRelation₂ T Λ a := by
  have y := F.par Y C hY
  have pt : ∀ a, T.rd Λ a 1 (Λ.bar (unt s.e (par s.e Y))) = s.π.w.pt c.lg _ Y := fun a => by
    have := y.2.2.2.2.2.2.2 _ _ _ _ _ 1 (permutation_matrix_admissible Λ (T.θ a)) (fb Λ 1) (.of_forall fun _ _ => rfl)
    rw [y.2.2.2.2.2.2.1 _ e, Trn.rd, Loc.sheetwiseRightProduct, this.1]
    exact this.2
  have m := reading_pair_mem_relation (T := T) (Λ := Λ) (a := a) 1 y.2.2.2.1
  rwa [pt, pt] at m
theorem lo_mem (F : s.Kf) : s.lo ∈ s.L ∧ Spl c.S s.e s.lo := let ⟨_, u⟩ := exists_const_eventually_local (s := s); ⟨(F.par _ _ u).1, (F.par _ _ u).2.1⟩
variable (T) in
theorem eq (χ : s.Cut) (F : s.Kf) (S : T.Spt χ) (O : T.One χ.Λ) : T.Eq χ := by
  intro a Γ Y C hY
  obtain ⟨D, -, cn, bar, um, -, -, tw⟩ := S
  have lo := lo_mem F
  have hw := F.hw _ s.N s.dj
  have l₀ := bar _ lo.1 lo.2
  have h₀ := bar _ hw.1 hw.2.1
  refine gc_alike (a := a) O ?_ (gc_pt F χ.ex.1 Y C hY)
  rw [Trn.M, Trn.M, (tw a).1.box (cn.box um l₀) (cn.box h₀ l₀), (tw none).1.box (cn.box um l₀) (cn.box h₀ l₀), (tw a).1.box um l₀, (tw a).1.box h₀ l₀,
    (tw none).1.box um l₀, (tw none).1.box h₀ l₀, (tw a).2.2, (tw none).2.2]
  exact gc_box (gc_box (mean_pair_mem_relation χ O (reading_pair_mem_relation _ s.T.mem.1)) (gc_tw lo.1)) (gc_box (gc_tw hw.1) (gc_tw lo.1))
end FE
theorem mean_isometric_relation : TieToChainComparisonStatement := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T χ F => FE.eq T χ F

end TranscendenceDegreeOne.E
