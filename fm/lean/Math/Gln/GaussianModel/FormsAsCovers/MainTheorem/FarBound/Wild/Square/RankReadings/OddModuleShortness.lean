import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLattice.HypothesesHold
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.Scalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Set Covers
open Grand.Variety (late ev od)
open Diagonal Diagonal.Seeds Summit.Model Summit.Model.Over
open scoped Grand.Volume NNReal

variable {P : Type} [Divisors P] {d n N : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} {D : Data X c} {H : (convex P).Convex} {E F : P → ℝ}

variable (D) in
def Data.IsAxis (E : P → ℝ) (s : X.self.Fn) : Prop := s ∈ X.self.secs E ∧ (∀ x, Commute x s) ∧ ∀ i, (D.hosts.nearlyExactPairing i).pairing.x (ev s) = (D.hosts.nearlyExactPairing i).pairing.y (ev s)

theorem Data.IsAxis.mul {s t} (h : D.IsAxis E s) (k : D.IsAxis F t) : D.IsAxis (E + F) (s * t) :=
  ⟨mul_mem_sections_add h.1 k.1, fun x => (h.2.1 x).mul_right (k.2.1 x), fun i => by simp only [map_mul, h.2.2, k.2.2]⟩

theorem Data.isAxis {s} (m : s ∈ D.shared E) (comm : ∀ x, Commute x s) : D.IsAxis E s := ⟨m.1, comm, fun i => by
  obtain ⟨z, k, rfl⟩ := m.2
  choose a e using fun p => D.covered_le (k p)
  rw [show ev (mk₂ z) = _ from move_mk₂ TestsBoundedBy.even z]
  exact (D.hosts.weaves i).terms fun p => (D.hosts.weaves i).base.ge ⟨QuaternionForms.move TestsBoundedBy.even (a p), (Transport.hom_move ..).trans (congrArg _ (e p))⟩⟩

theorem combinations_trans {R ι κ : Type} [Ring R] [Fintype ι] [Fintype κ] {A B : AddSubmonoid R} {s : ι → R} {t : κ → R} (h : A ≤ combinations B t) :
    combinations A s ≤ combinations B fun i : ι × κ => t i.2 * s i.1 := by
  rintro _ ⟨a, m, rfl⟩
  choose b k e using fun i => h (m i)
  exact ⟨fun i => b i.1 i.2, fun _ => k _ _, by simp only [Fintype.sum_prod_type, ← mul_assoc, ← Finset.sum_mul, e]⟩

variable (D) in
theorem Data.exists_others : ∃ (κ : Type) (_ : Fintype κ) (s : κ → X.self.Fn), (∀ i, D.IsAxis D.rest (s i)) ∧
    ∀ A, IsConvex (A - (D.d₀ + 1 + 1) • D.rest) → (X.self.secs A).toAddSubmonoid ≤ combinations (X.self.secs (A - D.rest)).toAddSubmonoid s := by
  refine And.right (a := IsConvex D.rest) ?_
  rw [D.rest_eq]
  refine Finset.sum_induction _ (fun E : P → ℝ => IsConvex E ∧ ∃ (κ : Type) (_ : Fintype κ) (s : κ → X.self.Fn), (∀ i, D.IsAxis E (s i)) ∧
    ∀ A, IsConvex (A - (D.d₀ + 1 + 1) • E) → (X.self.secs A).toAddSubmonoid ≤ combinations (X.self.secs (A - E)).toAddSubmonoid s) ?_
    ⟨.zero, Unit, inferInstance, 1, fun _ => ⟨⟨1, X.self.all.one le_rfl, map_one X.self.fn⟩, by simp, by simp⟩, fun A _ x m => ⟨fun _ => x, by simpa using m, by simp⟩⟩ fun i m => ?_
  · rintro E F ⟨x, ι, _, s, p, h⟩ ⟨y, κ, _, t, q, k⟩
    refine ⟨x.add y, ι × κ, inferInstance, _, fun i => add_comm F E ▸ (q i.2).mul (p i.1), fun A far => (h A ?_).trans (combinations_trans (sub_sub A E F ▸ k _ ?_))⟩
    exacts [mem_of_eq_of_mem (by module) (Divisors.add_mem far (Divisors.smul_mem (D.d₀ + 1 + 1).cast_nonneg y)),
      mem_of_eq_of_mem (by module) (Divisors.add_mem far (Divisors.smul_mem (D.d₀ + 1).cast_nonneg x))]
  let f := D.toSecond i
  obtain ⟨x, chart, k⟩ := PartialClassEmbedding.exists_ground (f.under X.self) Divisors.majorant_mem
  let e := f.same X.self
  refine ⟨f.isPull.convex Divisors.majorant_mem, _, inferInstance, fun l => X.self.fn (e.ring (x l)), fun l => Data.isAxis ?_ ((UltraPower.mk_surjective late).forall.2 fun y =>
    Commute.map (Subring.mem_center_iff.1 (e.central (x l)) y) X.self.fn), ?_⟩
  · obtain ⟨z, has, eq⟩ := (k l).2
    exact mem_of_eq_of_mem ((congrArg (X.self.fn <| e.ring ·) eq.symm).trans (fn_same f z))
      ⟨f.up_exact ⟨z, has, rfl⟩, (up_mem_termsIn (S := D.covered) f (fun a => True.subset_field _ (D.lower_le (D.const_mem a)))
        (fun k => ((D.other_le i (by simpa using m)).2 k).mono fun _ h Q => (h Q).trans (True.subset_field _)) Divisors.majorant_mem (PartialClassEmbedding.fn_mem has)).imp fun _ =>
          .imp_left fun h p => True.field_le D.isSub subset_rfl (h p)⟩
  rintro A far _ ⟨z, m, rfl⟩
  obtain ⟨b, mem, sum⟩ := e.exists_sum chart far (s := z) (by rwa [sub_add_cancel])
  replace sum := (Finset.sum_congr rfl fun i _ => Subring.mem_center_iff.1 (e.central (x i)) (b i)).trans sum
  exact ⟨(X.self.fn <| b ·), fun i => ⟨_, X.self.sec_le (le_of_eq (by module)) (mem i), rfl⟩,
    (Finset.sum_congr rfl fun _ _ => (map_mul X.self.fn ..).symm).trans ((map_sum X.self.fn ..).symm.trans (congrArg X.self.fn sum))⟩

namespace Data

theorem exists_axes (h : D.footed.Comes E) : ∃ s : Fin (D.footed.e + 1) → X.self.Fn, (∀ i, s i ∈ D.exact E ∧ ∀ x, Commute x (s i)) ∧
    ∀ A, IsConvex (A - (D.footed.e + 1) • E) → ∀ z ∈ D.slow.self.all.sec A, ∃ b : _ → X.self.Fn, (∀ i, b i ∈ X.self.secs (A - E)) ∧ ∑ i, b i * s i = D.slow.self.fn z := by
  obtain ⟨u, cv, rfl⟩ := h
  obtain ⟨x, chart, k⟩ := PartialClassEmbedding.exists_ground (D.footed.map.under D.slow.self) cv
  let e := D.footed.map.same D.slow.self
  refine ⟨fun i => D.slow.self.fn (e.ring (x i)), fun i => ⟨?_, (UltraPower.mk_surjective late).forall.2 fun y =>
    Commute.map (Subring.mem_center_iff.1 (e.central (x i)) y) D.slow.self.fn⟩, fun A far z m => ?_⟩
  · obtain ⟨z, m, eq⟩ := (k i).2
    exact mem_of_eq_of_mem ((congrArg (D.slow.self.fn <| e.ring ·) eq.symm).trans (fn_same D.footed.map z)) (D.up_mem cv ⟨z, m, rfl⟩ le_rfl)
  obtain ⟨b, mem, sum⟩ := e.exists_sum chart far (s := z) (by rwa [sub_add_cancel])
  replace sum := (Finset.sum_congr rfl fun i _ => Subring.mem_center_iff.1 (e.central (x i)) (b i)).trans sum
  exact ⟨(D.slow.self.fn <| b ·), fun i => D.fn_mem (D.slow.self.sec_le (le_of_eq (by module)) (mem i)),
    (Finset.sum_congr rfl fun _ _ => (map_mul D.slow.self.fn ..).symm).trans ((map_sum D.slow.self.fn ..).symm.trans (congrArg D.slow.self.fn sum))⟩

variable (D) in
theorem exists_generating {Z : P → ℝ} (cv : IsConvex Z) : ∃ (k : ℕ) (z : Fin (d + 1) → X.self.Ring), (∀ i, z i ∈ D.slow.self.all.sec Z) ∧
    ∀ A, IsConvex (A - k • Z) → ∀ x ∈ X.self.all.sec A, x ∈ combinations (X.self.all.sec (A - Z)).toAddSubmonoid z := by
  obtain ⟨⟨k, z, mem, spans⟩, y, chart, has⟩ := And.intro (D.same.proper (H := ⟨Z, cv⟩) (H' := ⟨Z, cv⟩) ((convex P).polar ⟨Z, cv⟩).2).spans (PartialClassEmbedding.exists_ground X.self cv)
  refine ⟨k + d, (z · |>.1), mem, fun A far x m => mem_of_steps _ (fun j => X.self.all.sec (A - k • Z + j • Z)) (X.self.all.sec <| · • Z) (y · |>.1) (fun j x m => ?_)
    (fun i _ _ m => X.self.sec_le (succ_nsmul' ..).ge (X.self.all.mul (has i).1 m)) (X.self.all.one (by simp)) k (fun x m t i => ?_) x (X.self.sec_le (sub_add_cancel ..).ge m)⟩
  · exact (exists_sum_of_koszul (N := fun l => X.self.all.sec (A - (k + d) • Z + j • Z + l • Z)) (X.self.sec_le (le_of_eq (by module : A - k • Z + (j + 1) • Z = _)) m)
      fun _ => koszul_of_isChart chart (Divisors.add_mem far (Nat.cast_smul_eq_nsmul ℝ j Z ▸ Divisors.smul_mem j.cast_nonneg cv))).imp fun _ => .imp_left fun h i =>
        X.self.sec_le (le_of_eq (by module : A - (k + d) • Z + j • Z + d • Z = _)) (h i)
  obtain ⟨b, low, rfl⟩ := spans t i
  rw [zero_smul, add_zero] at m
  exact ⟨(x * b ·), fun l => X.self.sec_le (sub_add_sub_cancel A (k • Z) Z).le (X.self.all.mul m (low l)),
    .trans (Finset.sum_congr rfl fun l _ => (mul_assoc ..).trans (congrArg (fun w => x * (b l * w)) (D.same_ring _).symm)) (Finset.mul_sum ..).symm⟩

theorem exists_divisors {Z : P → ℝ} (cv : IsConvex Z) : ∃ k : ℕ, ∀ ⦃E⦄, D.footed.Comes E → ∃ s : Fin (D.footed.e + 1) → X.self.Fn, (∀ i, s i ∈ D.exact E ∧ ∀ x, Commute x (s i)) ∧
    ∀ (m : ℕ) (A), IsConvex (m • Z - (D.footed.e + 1) • E) → IsConvex (A - (m + k) • Z) → ∀ x ∈ X.self.all.sec A, X.self.fn x ∈ combinations (X.self.secs (A - E)).toAddSubmonoid s := by
  obtain ⟨k, z, mem, step⟩ := D.exists_generating cv
  refine ⟨k, fun E h => (exists_axes h).imp fun s => .imp_right fun split m A big far x i => mem_of_steps (.comap X.self.fn (combinations _ s)) (fun j => X.self.all.sec (A - m • Z + j • Z))
    (D.slow.self.all.sec <| · • Z) z (fun j x i => ?_) (fun l _ _ i => D.slow.self.sec_le (succ_nsmul' ..).ge (D.slow.self.all.mul (mem l) i)) (D.slow.self.all.one (by simp)) m
      (fun x i t j => ?_) x (X.self.sec_le (sub_add_cancel ..).ge i)⟩
  · exact (step (A - m • Z + (j + 1) • Z) (mem_of_eq_of_mem (by module) (Divisors.add_mem far (Divisors.smul_mem (j + 1).cast_nonneg cv))) x i).imp fun _ => .imp_left fun h l =>
      X.self.sec_le (le_of_eq (by module : A - m • Z + (j + 1) • Z - Z = _)) (h l)
  obtain ⟨b, has, sum⟩ := split _ big t j
  exact ⟨(X.self.fn x * b ·), fun l => IsCleared.sections_le_of_le (sub_add_sub_cancel A (m • Z) E).le (mul_mem_sections_add ⟨x, by simpa using i, rfl⟩ (has l)),
    by simp only [mul_assoc, ← Finset.mul_sum]; exact (congrArg (X.self.fn x * ·) sum).trans (map_mul X.self.fn x t).symm⟩

end Data

variable {b : Numbers} {T : ℚ} {k l R : ℕ}

set_option maxHeartbeats 800000 in
theorem clears_of [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] {far} {E : Middle.Scene c.toSetup X N far} {m} (U : Middle.Input E T m) (O : E.Over D.slow H)
    (onto : ∀ q a, ∀ x ∈ (E.L q).𝒜 (O.deg q a), ∃ s ∈ X.self.all.sec a, ev (X.self.fn s) = (E.ρ q).val x)
    (same : ∀ i {u s}, D.IsAxis u s → (E.S i).x (ev s) = (E.S i).y (ev s)) {A : Deg H} (rest : A.1 = D.rest) (cA : Cvx A)
    {g : _ → Deg H} (kills : ∀ q, ∀ s ∈ X.self.secs ↑(O.ray q - g q), U.Kills R q s) {Z : Deg H} (cv : Cvx Z) {t : _ → ℝ} (top : Tendsto t E.T.𝒰 atTop)
    (ray : ∀ q, O.ray q = A + t q • Z ∧ Cvx (O.h q - (2⁻¹ : ℝ) • A - (t q - 1) • Z) ∧ Cvx (t q • Z + g q) ∧ (O.h q).1 ≤ (O.ω q + O.ray q).1) (comes : ∀ᶠ q in E.T.𝒰, D.footed.Comes (t q • Z - g q).1)
    (pos : 0 < k) (long : k + 2 * D.footed.e + 3 + 2 * (D.d₀ + 2) ≤ R) (le : R ≤ N) : U.Clears R k fun q => O.deg q (k • O.h q + g q) := by
  classical
  obtain ⟨j, h⟩ := Data.exists_divisors (D := D) cv
  choose! s mem split using h
  obtain ⟨κ, _, o, axis, other⟩ := D.exists_others
  have both {E} (h : D.footed.Comes E) (i : Fin _ × κ) := (axis i.2).mul (Data.isAxis (Data.shared_of_exact (mem h i.1).1) (mem h i.1).2)
  refine ⟨Fin (D.footed.e + 1) × κ, inferInstance, fun i q => if D.footed.Comes (t q • Z - g q).1 then ev (o i.2 * @s (t q • Z - g q).1 i.1) else 0, fun i q => ?_,
    (comes.and (top.eventually_ge_atTop (j + 2 * D.footed.e + 5))).mono fun q ⟨comes, late⟩ x has => ?_⟩
  · dsimp only; split_ifs with h
    exacts [⟨same _ (both h i), kills q _ (move_mem_sections_of_mem _ (IsCleared.sections_le_of_le (by rw [(ray q).1, ← rest, add_sub_assoc]; rfl) (both h i).1))⟩, by simp [Middle.Input.Kills]]
  rw [← O.h_eq, ← map_nsmul, ← map_sub] at has
  obtain ⟨⟨z, has, val⟩, ⟨r, sum⟩, e, high, low, above⟩ := And.intro (onto q _ x has) (And.intro (Nat.exists_eq_add_of_le long) (ray q))
  have one : 0 ≤ t q - 1 := by linarith [show (0 : ℝ) ≤ j + 2 * D.footed.e by positivity]
  have size := Nat.ceil_lt_add_one (show 0 ≤ (2 * D.footed.e + 2) * t q from mul_nonneg (by positivity) (by linarith))
  have first := split comes ⌈(2 * D.footed.e + 2) * t q⌉₊ _
    (mem_of_eq_of_mem (by push_cast; module) ((cv.smul (sub_nonneg.2 (Nat.le_ceil ((2 * D.footed.e + 2) * t q)))).add (low.smul (D.footed.e + 1).cast_nonneg)))
    (show IsConvex (((R + 1) • O.h q - (k • O.h q + g q)).1 - _) from mem_of_eq_of_mem (by rw [sum]; push_cast; module) 
      ((((high.add (cA.smul (x := 2⁻¹) (by simp))).smul (2 * D.footed.e + 4 + (r + 2 * (D.d₀ + 2))).cast_nonneg).add (.of comes.convex)).add
      (cv.smul (show 0 ≤ (r + 2 * (D.d₀ + 2)) * (t q - 1) + ((2 * D.footed.e + 4) * (t q - 1) - t q - ⌈(2 * D.footed.e + 2) * t q⌉₊ - j) from add_nonneg (by positivity) (by linarith))))) z has
  obtain ⟨b, mb, eq⟩ := combinations_trans (other _ (mem_of_eq_of_mem (by rw [sum, ← rest]; push_cast; module)
    (((high.smul (2 * D.footed.e + 4 + (r + 2 * (D.d₀ + 2))).cast_nonneg).add (cA.smul (x := D.footed.e + 2 + r / 2) (by positivity))).add
      (cv.smul (x := (2 * D.footed.e + 2 + r + 2 * (D.d₀ + 2)) * (t q - 1) + (t q - 2))
        (add_nonneg (by positivity) (by linarith [show (0 : ℝ) ≤ j + 2 * D.footed.e by positivity])))))) first
  choose y my vy using fun i => O.val q (a := (R : ℝ) • (O.ω q + O.ray q) + O.ω q - (k : ℝ) • (O.ω q + O.ray q)) (IsCleared.sections_le_of_le
    ((le_add_of_nonneg_right (smul_nonneg (show (0 : ℝ) ≤ R + 1 - k from sub_nonneg.2 (by norm_cast; omega)) (sub_nonneg.2 above))).trans_eq (by rw [e, ← rest]; push_cast; module)) (mb i))
  refine ⟨y, fun i => ?_, ?_⟩
  · have reads (j : ℕ) := (O.reads q j j.cast_nonneg).symm
    simp only [Nat.cast_smul_eq_nsmul ℝ _ (O.h q), map_nsmul, O.h_eq] at reads
    convert my i using 2
    rw [map_sub, map_add, reads, reads, E.eq R (Finset.mem_Icc.2 (by omega)), O.ω_eq]; simp only [Robustness.degree]; push_cast; module
  simp only [comes, ↓reduceIte, vy, ← val, ← eq, map_sum, ← map_mul, ((both comes _).2.1 (b _)).eq]

namespace Covering
variable {p : PolarisationChoice D H} {S : Scales} (W : Covering p S b T l) (B : Heights N D b) (U : Set (X.self.all.Alg H)) (Z : Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H)))

abbrev copier (q : Level) := flatGroundFieldEmbedding (W.Y q).flat.flat

abbrev toOver : letI := D.hosts.consts; (W.setting B U Z).scene.Over D.slow H :=
  (p.net S).toOver D.hosts (U := U) (Z := Z) D.owns ((p.plane S).rows B.pos B.allows B.mem) (W.copier · |>.base.C) (D.slower.slower D.fn_mem)
    fun q => p.cR.add (p.cZ.smul (zero_le_two.trans (S.two q)))

set_option maxHeartbeats 800000 in
def isOdd (q : Level) : letI := D.hosts.consts; IsOdd (W.copier q) (D.hosts.nearlyExactPairing q.1.1) (Join.Short.allRows ((W.setting B U Z).input freeCoverPerm) q) :=
  letI := D.hosts.consts
  letI A := W.setting B U Z
  let j : UltraPower X.F tripleUltrafilter →ₒ (A.Y' q).flat.Fn := ⟨Covers.up _, fun g => (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun f => by
    rw [UltraPower.smul_mk, up_mk, up_mk]; exact (congrArg mk₃ (funext fun x => map_smul (Transport.ground (A.Y' q)) g (f x))).trans (smul_mk₃ ..).symm, Variety.norm_hom _⟩
  { j := j
    ρ := A.all freeCoverPerm q
    eq _ _ := rfl
    same := up_raise _
    closed := A.closed _ q
    injects _ _ _ _ _ _ _ _ _ := (D.hosts.weaves q.1.1).pure.isInjects (j := j) (up_mk _)
    spans i := A.odd freeCoverPerm q freeCoverPerm_smul i.2 i.1 }

set_option maxHeartbeats 800000 in
theorem clears (pos : 0 < k) (long : k + 2 * D.footed.e + 3 + 2 * (D.d₀ + 2) ≤ R) (lt : R < N) (i) (comes : ∀ᶠ q in levels, D.footed.Comes (S.N q • p.Z - W.z i q).1) :
    letI := D.hosts.consts; ((W.setting B U Z).input freeCoverPerm).Clears R k fun q => k • ((p.net S).h q.1 + (p.net S).ray q) + W.z i q := by
  let := D.hosts.consts
  refine clears_of ((W.setting B U Z).input freeCoverPerm) (W.toOver B U Z) (fun _ _ _ m => ⟨_, Tests.Filtration.value_mem m, rfl⟩) (fun i _ _ m => m.2.2 i.1) p.rest p.cR (g := W.z i)
    (fun q s m => (W.setting B U Z).input_kills _ i (IsCleared.sections_le_of_le (le_of_eq (congrArg (fun a : Deg H => (a - W.z i q).1) ?_)) m)) p.cZ (tendsto_levels S.top)
    (fun q : Level => ⟨rfl, ?_, ?_, add_le_add ((p.net S).le q.1).2.2 le_rfl⟩) comes pos long lt.le
  · change p.R + S.N q • p.Z = (min ((max 1 (min (R + 1) N) : ℕ) : ℝ) (max 1 (min (R + 1) N) : ℕ) / (2 * b.K) + 3 * b.T - (min ((max 1 (min R N) : ℕ) : ℝ) (max 1 (min R N) : ℕ) / (2 * b.K) + 3 * b.T)) •
      (2 * b.K) • (p.R + S.N q • p.Z)
    rw [show max 1 (min (R + 1) N) = R + 1 by omega, show max 1 (min R N) = R by omega]
    have := two_pos.trans_le W.two
    simp only [min_self]; match_scalars <;> field_simp <;> ring
  · exact show Cvx ((p.net S).h q.1 + (p.R + S.N q • p.Z) - (2⁻¹ : ℝ) • p.R - (S.N q - 1) • p.Z) from
      ((((p.cQ.add (cvx p.ample)).smul (sub_nonneg.2 p.mem.1.2.le)).add (.of (a := (p.κ : ℝ) • p.ϑ q.1.1) (D.flat_unit ..))).add
        (p.cR.smul (sub_nonneg.2 p.slack.2))).congr
  exact show Cvx (S.N q • p.Z + W.z i q) from ((W.small i q).2.1.add ((p.cZ.smul (zero_le_two.trans (S.two q))).smul (sub_nonneg.2 b.mem.2))).congr

end Covering

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
