import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.ModulusDegreeBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.InteriorLength
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Covers
open Grand.Variety (late)
open Far.Fine (FillsRow)
open scoped Grand.Volume NNReal

variable {P : Type} [Divisors P] {d n N k : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} {D : Data X c} {H : (convex P).Convex} {p : PolarisationChoice D H} {S : Scales}

variable (p S) in
theorem PolarisationChoice.plain_ample (q) : Summit.Transport.IsAmple (D.slow.self.all.rich H) (p.plain (S.N q)) :=
  ample_of p.ample (sub_pos.2 p.mem.1.2) (((p.cQ.smul (sub_nonneg.2 p.mem.1.2.le)).add (p.cR.smul (x := 1 - p.r) (by linarith only [p.slack.2]))).add
    (p.cZ.smul (sub_nonneg.2 (one_le_two.trans (S.two q))))).congr X.self

variable (p S) in
theorem PolarisationChoice.plain_linked (q : Level) : Join.AreLinked (X.self.all.deg H) (p.plain (S.N q)) ((p.net S).h q.1 + (p.net S).ray q) :=
  let ⟨_, φ, _, val⟩ := D.scalar D.labels.one_mem (c.mem q.1.1)
  Join.areLinked_scalar (p.κ • φ) (.trans (b := ((p.κ : ℝ) • p.ϑ q.1.1).1) (funext fun _ => by simp [map_rat_smul, val, Data.unit, c.terms q.1.1, Rat.smul_def]) (congrArg _ (by module)))

variable (p S) in
theorem PolarisationChoice.box_le {y θ : ℝ} (y0 : 0 ≤ y) (pos : 0 < θ) (i) : ∀ᶠ m in Variety.late, y • D.π D.half.B.Z ≤ (θ • (p.net S).ray (i, m)).1 := by
  obtain ⟨-, j, le⟩ := (p.net S).box_mem y y0
  refine (((S.top i).const_mul_atTop pos).eventually_ge_atTop j).mono fun m l => le.trans fun v => ?_
  rw [Pi.smul_apply, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right l (p.signs v).2.2.1).trans ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (p.R0 v)) pos.le))

theorem PolarisationChoice.StepScaleParameters.exists_isConvex_degree_le (s : p.StepScaleParameters) (κ : ℝ) (i) : ∃ U, IsConvex U ∧ ∀ q, (s.degree (S.N q) + κ • p.ϑ i).1 ≤ D.π U + ((2⁻¹ : ℝ) • s.step (S.N q)).1 := by
  obtain ⟨x0, e0, θ0⟩ := s.pos
  refine ⟨(2 * s.e) • majorant + κ • fun v => (D.χ v).G (c.Θ.γ 0 - c.Θ.γ i), Divisors.add_mem (Divisors.smul_mem (by positivity) Divisors.majorant_mem)
    (Divisors.unit_mem (Submodule.smul_mem _ _ (D.shtukas.units.unit _))), fun q v => ?_⟩
  obtain ⟨A, R, Z, -, -, h⟩ := p.signs v
  have N := sub_nonneg.2 (one_le_two.trans (S.two q)); have y0 := x0.trans_le s.le.1
  change s.e * (p.A.1 v + s.x * p.h.1 v + s.y * p.R.1 v + s.x * S.N q * p.Z.1 v) + κ * (p.ϑ i).1 v ≤
    2 * s.e * p.A.1 v + κ * (p.ϑ i).1 v + 2⁻¹ * (4 * s.θ * s.y * (p.R.1 v + p.Z.1 v) + 4 * s.θ * s.x * (S.N q - 1) * p.Z.1 v)
  grw [h, ← s.tiny]
  linarith only [mul_le_mul_of_nonneg_left (s.le.1.trans s.le.2) (mul_nonneg e0.le A), mul_le_mul_of_nonneg_left s.le.1 (mul_nonneg e0.le (add_nonneg R Z)),
    mul_le_mul_of_nonneg_left s.le.1 (mul_nonneg e0.le Z), show 0 ≤ s.e * s.y * (p.R.1 v + p.Z.1 v) by positivity, show 0 ≤ s.e * s.x * (S.N q - 1) * p.Z.1 v by positivity]

variable (D) in
theorem Data.same_turns : Values.IsTurn D.same :=
  ⟨⟨.id _, .of_forall fun k s => (congrFun (D.same_ring s) k).trans ((UltraPower.mk_surjective late (s k)).elim fun _ e => by rw [← e, UltraPower.map_mk]; rfl)⟩, fun _ => D.same_ring _,
    fun _ _ => by rw [D.same_ring, D.same_ring]⟩

variable (p S) in
abbrev PolarisationChoice.slowStage (𝕋 : Level → Summit.Near.EvenSiteBaseChange X.self) (q : Level) := Values.stage (Values.slowCopier (𝕋 q) D.slower) (p.plain_ample S q) (Values.kind _ H ∅)

def IsNearlyKilled (𝕋 : Level → Summit.Near.EvenSiteBaseChange X.self) (N l R : ℕ) (z : Fin k → Level → Deg H) (G : ∀ q, (p.slowStage S 𝕋 q).Mod) : Prop :=
  Ranks.IsFit levels (L := p.slowStage S 𝕋) N G ∧ ∀ η > 0, (∀ j ∈ Finset.Icc 1 (2 * (R + 1)), Ranks.irr (L := p.slowStage S 𝕋) levels j G < η) →
    ∃ C : ℝ, ∀ᶠ q : Level in levels, ∃ (G' : (p.slowStage S 𝕋 q).Mod) (f : G q ⟶ G'),
      Join.IsKilled (𝕋 := Values.slowCopier (𝕋 q) D.slower) l (p.plain (S.N q)) C (range fun o : Fin k => (z o q).1) G' ∧
      ∀ j ∈ Finset.Icc 1 (R + 1), RamanujanBound.isoError (f.app (j • p.plain (S.N q))) ≤ Join.torsionSplittingConstantCost d (R + 1) * η ∧
        Ranks.koszulHomologyLength₃ (p.plain_ample S q).axes (G q) (j • p.plain (S.N q)) ≤ Join.torsionSplittingConstantCost d (R + 1) * η

set_option maxHeartbeats 800000 in
theorem isNearlyKilled {𝕋 : Level → Summit.Near.EvenSiteBaseChange X.self} {l R T m U V} {rows : (p.net S).Rows N} {z : Fin k → Level → Deg H} (wide : l ≤ R ∧ 2 * (R + 1) + d + 1 ≤ N)
    (nonneg : ∀ o q, 0 ≤ (z o q).1) :
    letI := D.hosts.consts; ∀ {A : Middle.Input ((p.net S).scene D.hosts (𝕋 · |>.base.C) U V D.owns rows) T m} {F : A.Sheet} {M : Formal (Bridge.Terms D.hosts.fn) F.k}, F.IsBuilt →
      ((p.net S).scene D.hosts (𝕋 · |>.base.C) U V D.owns rows).terms.Good M.gen → (∀ x ∈ M.gen, x.src = none) → (∀ q, Nonempty (IsOdd (𝕋 q) (D.hosts.nearlyExactPairing q.1.1) (parts A F.ω q))) →
      (∀ o, ∀ j ∈ Finset.Icc 1 l, A.Absorbs F.ω R j fun q => j • ((p.net S).h q.1 + (p.net S).ray q) + z o q) →
      IsNearlyKilled (p := p) (S := S) 𝕋 N l R z fun q => (Join.slower H D.same).res (read F M q) := by
  let := D.hosts.consts
  intro A F M built good src odd absorbs
  obtain ⟨frame, blocks⟩ := exists_frame_of_absorbs built good src (K := R) (by omega) fun j : Fin k × Finset.Icc 1 l => absorbs j.1 _ j.2.2
  have beds (q) := IsOdd.isBed (𝕋 := 𝕋 q) (S := D.hosts.nearlyExactPairing q.1.1) (v := parts A F.ω q) (odd q).some p.big.nonneg (full_parts A F.ω q) (blocks q).some
  have fit : Ranks.IsFit levels (L := p.slowStage S 𝕋) N fun q => (Join.slower H D.same).res (read F M q) := (isFit_read F good.1).imp fun _ l => l.mono fun q l n m =>
    ⟨(((p.plain_linked S q).nsmul n).same (CategoryTheory.CategoryStruct.id (read F M q))).1.trans_le (l n m).1, fun _ => False.elim⟩
  refine ⟨fit, fun η pos reg => Join.eventually_killed D.same_turns (𝕋 := 𝕋) (ample := (p.net S).ample) (κ := (⟨U, V ·, ∅⟩)) frame beds
    (p.plain_ample S) (p.plain_linked S) ⟨by omega, wide.2⟩ pos (fun _ _ => val_one) (fun q => ?_) (.of_forall fun q => ⟨fun v => ?_, forall_mem_range.2 (nonneg · q)⟩)
    ((Finset.eventually_all _).2 fun j i => (fit.tendsto_irr (n := j) (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 i).1)
      (by linarith only [(Finset.mem_Icc.1 i).2, wide.2])).eventually_le_const (reg j i))⟩
  · rintro _ ⟨j, i, a, ⟨z, e⟩, rfl⟩
    obtain rfl := Subtype.ext e
    exact ⟨(z, ⟨j, i⟩), rfl⟩
  obtain ⟨-, R, Z, Q, h, -⟩ := p.signs v
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 p.mem.1.2.le) (add_nonneg Q h)) (mul_nonneg (by linarith only [p.slack.2]) R))
    (mul_nonneg (sub_nonneg.2 (one_le_two.trans (S.two q))) Z)

namespace Covering
variable {b : Numbers} {T : ℚ} (W : Covering p S b T k) (B : Heights N D b) (U : Set (X.self.all.Alg H)) (V : Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H)))

abbrev values (q : Level) := Values.slowCopier (Diagonal.flatGroundFieldEmbedding (W.Y q).flat.flat) D.slower

abbrev stage (q : Level) := Values.stage (W.values q) (p.plain_ample S q) (Values.kind _ H ∅)

theorem fixed_sub (τ : ℝ) (x y : B.𝓑) (q) : letI := D.hosts.consts
    (W.setting B U V).fixed τ x q = (W.setting B U V).fixed τ y q - (p.plane S).row (y.1 - x.1) q := by
  have K0 := two_pos.trans_le W.two
  have key (Q w : Deg H) (s t : ℝ) : τ • Q + ((s / (2 * b.K) + 3 * b.T) • (2 * b.K) • (p.R + S.N q • p.Z) + w) + (p.plane S).row (x.1.1 - s, x.1.2 - s) q =
      τ • Q + ((t / (2 * b.K) + 3 * b.T) • (2 * b.K) • (p.R + S.N q • p.Z) + w) + (p.plane S).row (y.1.1 - t, y.1.2 - t) q - (p.plane S).row (y.1 - x.1) q := by
    simp only [Plane.row, Prod.fst_sub, Prod.snd_sub]; match_scalars <;> field_simp <;> ring
  exact key ..

theorem level_sub (x y : B.𝓑) (q) : letI := D.hosts.consts; letI A := W.setting B U V
    (A.level y - A.level x) • (A.r q).Z + A.extra y q - A.extra x q = (p.plane S).row y q - (p.plane S).row x q := by
  have K0 := two_pos.trans_le W.two
  have key (s t : ℝ) : (t / (2 * b.K) + 3 * b.T - (s / (2 * b.K) + 3 * b.T)) • (2 * b.K) • (p.R + S.N q • p.Z) + (p.plane S).row (y.1.1 - t, y.1.2 - t) q -
      (p.plane S).row (x.1.1 - s, x.1.2 - s) q = (p.plane S).row y q - (p.plane S).row x q := by
    simp only [Plane.row]; match_scalars <;> field_simp <;> ring
  exact key ..

set_option maxHeartbeats 1600000 in
theorem fills (s : p.StepScaleParameters) (thin : ∀ q, (W.covers q).IsThin) {K i : ℕ} {w x ξ Λ η : ℝ} {z r C κ δ : ℝ≥0} {a τ : ℚ} {j} (row : i ∈ Finset.Icc 1 N) (has : s.back i ∈ B.𝓑) (a0 : 0 ≤ a)
    (mem : w + b.T ≤ τ ∧ (τ + a : ℝ) ≤ K - 1) (bears : ∀ q, s.Bears (S.N q) (b.K + 3) ((p.geometry S W.half W.two).degrees q) (W.M q j) r C)
    (lt : κ * (((i : ℝ) ^ (2 * frank n - 2) - (i - 3 * s.θ : ℝ) ^ (2 * frank n - 2)) * C + (i : ℝ) ^ (2 * frank n - 2) * (z + 2 * r + 5 * b.η + δ)) < η) :
    letI := D.hosts.consts; letI A := W.setting B U V; letI window := (W.isRun B U V).window
    A.IsClose window D.unit K w x ξ → Robustness.Fine.IsPlateau levels (A.cover window j) K Λ z w 0 a x → ∀ {F : (A.input freeCoverPerm).Sheet} {M : Formal c.R F.k} {R u}, F.IsBuilt →
      M.Fits (Blur.ModuleRanks.sections _) u → M.IsCore R → F.IsProduct (A.scene.terms.lift ⟨0, M.gen, R⟩) → F.LengthBoundedModThick (A.scene.terms.lift ⟨0, M.gen, R⟩) j a τ κ δ →
      ∀ᶠ q : Level in levels, FillsRow (𝕋 := W.values q) ((Summit.Transport.Frame.rowModuleFunctor _ _).obj ((Join.slower H D.same).res (read F (A.scene.terms.lift M) q)))
        (s.degree (S.N q)) (i • p.plain (S.N q) - s.degree (S.N q)) (i • p.plain (S.N q)) (.ofReal η) := by
  let := D.hosts.consts
  intro close flat F M R u built fits core prod rests
  obtain ⟨⟨x0, -, θ0⟩, one, le⟩ := And.intro s.pos (Finset.mem_Icc.1 row)
  obtain ⟨e, source⟩ := s.exists_source S i
  have K0 := two_pos.trans_le W.two
  let o : (W.setting B U V).scene.window := ⟨⟨(i, i), B.mem i row⟩, (@Finset.mem_image _ _ (_) ..).2 ⟨⟨i, row⟩, Finset.mem_univ _, rfl⟩⟩
  have eq (q) : (W.setting B U V).fixed τ ⟨_, has⟩ q = (W.setting B U V).fixed τ o.1 q - s.step (S.N q) :=
    (W.fixed_sub B U V τ ⟨_, has⟩ ⟨(i, i), B.mem i row⟩ q).trans (congrArg _ (by simp only [Plane.row, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel]))
  have inside : 2 * b.T ≤ τ ∧ τ ≤ b.K := ⟨by linarith only [mem.1, close.low, b.mem.1], by linarith only [mem.2, close.range, (Rat.cast_nonneg (K := ℝ)).2 a0]⟩
  have key := (p.net S).eventually_fills (v := fun q => s.degree (S.N q) + (e : ℝ) • p.ϑ q.1.1) (w := fun q => ((2⁻¹ : ℝ) • s.step (S.N q)).1) (t₀ := i - 3 * s.θ) (t := i)
    (r := z + 2 * b.η.toNNReal + (2 * r + 3 * b.η.toNNReal)) (s := C) (x := η) D.hosts D.hosts.convex
    (by rify at one ⊢; linarith only [one, s.small.2.1]) (by rify; linarith only [θ0])
    (fun l => (s.exists_isConvex_degree_le (S := S) e l.1).imp fun _ => .imp_right fun h m => ⟨Divisors.add_mem (s.ample (S.two _)).nef (D.flat_unit ..), D.half.cone.smul_mem (by simp)
      (add_mem (D.half.cone.smul_mem (mul_nonneg (by positivity) (x0.le.trans s.le.1)) (p.plane S).mem.1)
        (D.half.cone.smul_mem (mul_nonneg (by positivity) (sub_nonneg.2 (one_le_two.trans (S.two _)))) (p.net S).mem)), h _⟩)
    (lt_of_eq_of_lt (by push_cast [Real.coe_toNNReal _ b.η0.le]; ring) lt) (W.setting B U V) (a := ⟨_, has⟩) (b := o) (g := fun q => (i : ℝ) • ((p.net S).h q.1 + (p.net S).ray q))
    (fun _ _ => rfl) (fun y y0 l θ pos => (p.box_le S y0 (θ := θ * (2 * b.K)) (by positivity) l).mono fun _ h => h.trans_eq (congrArg _ (mul_smul ..)))
    (fun y y0 => Setting.isThin (A := W.setting B U V) (b := o) (θ := b.T ⊓ s.θ * s.x) freeCoverPerm thin close.units a0 ((Rat.cast_nonneg (K := ℝ)).1 (by linarith only [inside.1, b.mem.1]))
      (Setting.IsClose.good (A := W.setting B U V) o close mem.1 inside.2)
      ((Setting.IsClose.slack_le (A := W.setting B U V) close flat a0 mem freeCoverPerm o).trans_eq (by simp [ENNReal.ofReal])) <| eventually_levels.2 <| .of_forall fun l =>
        (p.box_le S (y0 l) (θ := 2 * s.θ * s.x) (by positivity) l).mono fun m h => ⟨by
          rw [eq, sub_sub_cancel]
          exact (add_le_add_left h _).trans ((le_add_of_nonneg_right (smul_nonneg (mul_nonneg (mul_pos two_pos θ0).le (sub_nonneg.2 s.le.1)) (p.plane S).mem.2)).trans_eq
            (by push_cast; module)), (W.isRun B U V).isStout s (S.two _) inside (eq _) (bears _)⟩)
    built fits core prod rests (source.mono fun q h => ⟨by simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using! h,
      (((p.net S).exists_regraded_reading q).choose_spec.2.1 i i.cast_nonneg).trans (show _ = ((i : ℚ) : ℝ) • (p.net S).ω q.1 + (p.plane S).row (i, i) q by
        simp only [Plane.row, Rat.cast_natCast]; module)⟩)
  refine key.mono fun q h => Join.fills_slower D.same_ring (by rw [sub_sub_cancel]) ?_
  have tied := Join.fills_tied (a' := i • p.plain (S.N q) - s.degree (S.N q)) (b' := i • p.plain (S.N q)) (sub_sub_cancel ..) (sub_sub_cancel ..) h
  exact tied (areTied_unit (D := D) (i := q.1.1) (e - i * p.κ) (by push_cast; module)) (areTied_unit (D := D) (i := q.1.1) (-(i * p.κ)) (by push_cast; module))

set_option maxHeartbeats 800000 in
theorem killed {l R : ℕ} (wide : l ≤ R ∧ 2 * (R + 1) + d + 1 ≤ N) (cone : ∀ z q, ((p.net S).ray q - W.z z q).1 ∈ D.half.cone) : letI := D.hosts.consts
    ∀ {F : ((W.setting B U V).input freeCoverPerm).Sheet} {M : Formal c.R F.k} {u}, F.IsBuilt → M.Fits (Blur.ModuleRanks.sections _) u → (∀ x ∈ M.gen, x.src = none) →
      IsNearlyKilled (p := p) (S := S) (fun q => Diagonal.flatGroundFieldEmbedding (W.Y q).flat.flat) N l R W.z
        fun q => (Join.slower H D.same).res (read F ((W.setting B U V).scene.terms.lift M) q) := by
  let := D.hosts.consts
  intro F M u built fits src
  exact isNearlyKilled (p := p) (S := S) (𝕋 := fun q => Diagonal.flatGroundFieldEmbedding (W.Y q).flat.flat) (U := U) (V := V) (rows := (p.plane S).rows B.pos B.allows B.mem) wide (W.small · · |>.1)
    (A := (W.setting B U V).input freeCoverPerm) (F := F) (M := (W.setting B U V).scene.terms.lift M) built
    ((W.setting B U V).scene.terms.good_row (A := M.gen) ⟨fits.finite.subset subset_union_left, fun _ m => fits.row (.inl m)⟩)
    (forall_mem_image.2 src) (⟨isOdd_net (W.setting B U V) (fun _ _ => rfl) F.ω ·⟩) fun o j m =>
    Plane.absorbs (p.plane S) (mul_pos two_pos (two_pos.trans_le W.two)) (Finset.Icc_subset_Icc_right wide.1 m) (by omega) (W.setting B U V) freeCoverPerm F.ω o (fun _ _ => rfl) rfl
      (fun _ => rfl) (W.level_sub B U V) (.of_forall (cone _))

end Covering

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
