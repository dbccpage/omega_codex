import Gln.GaussianModel.AllRanks.Complexes.ClassBound
import Gln.GaussianModel.AllRanks.Complexes.CurveCohomology
import Gln.GaussianModel.AllRanks.Complexes.Devissage
import Gln.GaussianModel.Ramanujan.Descent.Main

noncomputable section
namespace Grand.GradedComplexes
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Real
open RamanujanBound.Descent (cone toCone tri_cone ext_cone)

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {c θ : ℝ} (L : Descent.Line σ c) {E : D}

theorem mass_fib_le (b : σ.Between (θ - π / 12) (θ + π / 12) E) :
    σ.proj θ (σ.lo (θ - π / 2) (L.fib E)) ≤ 0 ∧ σ.mass (L.fib E) ≤ 2 * ‖σ.Z (L.fib E)‖ - 4 * σ.proj θ (σ.lo (θ - π / 2) (L.fib E)) := by
  have lo := (L.above_fib b.above).between_lo (θ - π / 2)
  have neg := σ.proj_nonneg (θ := θ - π) lo.mono
  have p := Descent.mass_le_two_proj (θ := θ + π / 4 - π) lo.mono
  have q := Descent.mass_le_two_proj (θ := θ - π / 4) ((L.below_fib b.below).between_hi (θ - π / 2)).mono
  have e A : σ.proj (θ + π / 4) A + σ.proj (θ - π / 4) A = 2 * cos (π / 4) * σ.proj θ A := by
    simp only [Stability.proj, cos_add, cos_sub, sin_add, sin_sub]; ring
  rw [σ.proj_sub_pi] at neg p
  refine ⟨by linarith, ?_⟩
  linarith [e (σ.lo (θ - π / 2) (L.fib E)), σ.mass_lo_add_hi (θ - π / 2) (L.fib E), σ.proj_le (θ - π / 4) (L.fib E),
    σ.proj_additive (θ - π / 4) (σ.isExt (θ - π / 2) (L.fib E)), mul_le_of_le_one_left neg (cos_le_one (π / 4))]

theorem above_of_iterate {k n : ℕ} (l : k ≤ n) (h : σ.above θ (L.up.obj^[n] E)) : σ.above θ (L.up.obj^[k] E) := by
  induction n, l using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih (σ.above_iff.2 fun A b => (Perp.map_iff L.up).1 (((ext_cone (L.x A)).below₂ b (L.below_fib b)).perp h))

theorem mul_abs_le {N : ℕ} {a m : ℝ} {β : D → ℝ} (pos : 0 < N) (ha : 0 ≤ a) (hm : 0 ≤ m) (low : σ.Lowers σ.toSlicing L.up.obj^[N] (π / 12))
    (mass : ∀ E, σ.mass (L.up.obj^[N] E) ≤ m * σ.mass E) (add : TriAdditive β) (zero : ∀ E, L.x E = 0 → β E = 0) (le : ∀ E, |β E| ≤ a * σ.mass (L.fib E)) (E) :
    N * |β E| ≤ a * (4 + 4 * (m + 1)) * σ.mass E := by
  have ext n {A B C : D} (t : IsExt A B C) : IsExt (L.up.obj^[n] A) (L.up.obj^[n] B) (L.up.obj^[n] C) := by
    induction n generalizing A B C with
    | zero => exact t
    | succ n ih => exact ih (t.map L.up)
  have charge n E : σ.Z (L.up.obj^[n] E) - σ.Z E = n * σ.Z (L.fib E) := by
    induction n generalizing E with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply]; push_cast
      linear_combination ih (L.up.obj E) + σ.additive (ext_cone (L.x E)) + n * σ.additive.iso (L.koszul E).some
  obtain ⟨w, w0, hw⟩ : ∃ w ≥ 0, N * w = m + 1 := ⟨(m + 1) / N, by positivity, by field_simp⟩
  replace charge E : ‖σ.Z (L.fib E)‖ ≤ w * σ.mass E := le_of_mul_le_mul_left (by
    grw [← mul_assoc, hw, ← Complex.norm_natCast, ← norm_mul, ← charge, norm_sub_le, σ.norm_Z_le, σ.norm_Z_le, mass, add_one_mul]) (Nat.cast_pos.2 pos)
  have key θ (n : ℕ) (l : n ≤ N) E (b : σ.below (θ + π / 12) E) (u : σ.above (θ - π / 12) (L.up.obj^[n] E)) : n * |β E| ≤ a * (4 + 4 * (n * w)) * σ.proj θ E := by
    induction n generalizing E with
    | zero => have := σ.proj_nonneg (θ := θ) ⟨u.mono, b.mono⟩; rw [Nat.cast_zero, zero_mul]; positivity
    | succ n ih =>
      have slim : σ.Between _ _ E := ⟨above_of_iterate L (k := 0) (by omega) u, b⟩
      obtain ⟨I, p, i, e, -, ti, q, tp⟩ := σ.exists_image (θ := θ - π / 2) (tri_cone (L.x E)) b.mono (above_of_iterate L (k := 1) (by omega) u).mono
      have up : σ.above _ (L.up.obj^[n] I) := (ext n ti.isExt).above₁ u (above_of_iterate L (by omega) (low (σ.above_hi ..)))
      obtain ⟨k, tk⟩ := tp.inv
      have z := zero _ <| (tk.map L.up).cancel_left (((σ.below_lo (θ - π / 2) (L.fib E)).shift (θ := θ + π / 2) (-1)).perp
        ((L.turns.above (above_of_iterate L (k := 0) (by omega) up)).shift (θ := θ + π / 2) (-1))) (u := L.x _) (v := 0)
        ((L.comm k).symm.trans ((k ≫= e.symm).trans (by simp [tk.zero_assoc])))
      rw [add.shift_neg_one, neg_eq_zero] at z
      replace ih := ih (by omega) I (tp.isExt.below₂ b (σ.below_lo ..).mono) up
      rw [add tp.isExt, z, add_zero, σ.proj_additive θ tp.isExt] at ih
      obtain ⟨neg, h⟩ := mass_fib_le L slim
      have := le E
      grw [h, charge, Descent.mass_le_two_proj (θ := θ) slim.mono] at this
      push_cast; linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a * (n * w) by positivity) neg]
  refine σ.le_mass_of_thin (φ := (N * |β ·|)) (w := π / 12) (by positivity) (fun _ _ _ _ c => by grw [add c.isExt, abs_add_le, mul_add]) (fun θ E b => ?_) E
  grw [key θ N le_rfl E b.below (low b.above), hw, σ.proj_le, σ.norm_Z_le]

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {G' B' S' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜']
  {r : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r} {R : Type} [Ring R] [BigLength R]

theorem exists_homologyLength_eq_add {E F C : 𝔸.Large R} {f : E ⟶ F} {u : F ⟶ C} (t : IsTri f u) (a j) :
    ∃ x y, C.hl a j = x + y ∧ F.hl a j = hrank f a j + x ∧ E.hl a (j + 1) = y + hrank f a (j + 1) := by
  obtain ⟨v, k⟩ := id t
  have k := Pretriangulated.rot_of_distTriang _ k
  have l : IsTri v (-f⟦(1 : ℤ)⟧') := ⟨_, Pretriangulated.rot_of_distTriang _ k⟩
  exact ⟨_, _, cohomologyLength_eq_hrank_add (show IsTri u v from ⟨_, k⟩) a j, cohomologyLength_eq_hrank_add t a j, by
    simpa only [cohomologyLength_shift₂, hrank_neg, hrank_shift] using cohomologyLength_eq_hrank_add l a j⟩

variable (𝔸) in
theorem exists_fibre_le [FineAxes 𝔸] {e x : Form 𝒜} (d : e ∣ x) (ζ : MvPolynomial G ℝ) : ∃ C ≥ 0, ∀ (R : Type) [Ring R] [BigLength R] (E F : 𝔸.Mod R)
    (u : _ ⟶ F.obj), IsTri (E.obj.times x.cen x.g) u → |((ζ * .X e.g) • hilbert E) 0| ≤ C * ‖F‖ := by
  obtain ⟨J, u, l⟩ := exists_unipotent 𝔸
  obtain ⟨c, w⟩ : ∃ c, Ideal.Quotient.mk J (c * Hilbert.diff e.g) = logMap J (ζ * .X e.g) := by
    obtain ⟨z, k⟩ := nilLog_spec (u.nil e.g)
    obtain ⟨a, w⟩ := exists_exp_eq z
    obtain ⟨b, i⟩ := ((Commute.all _ a).isNilpotent_mul_right z).isUnit_one_add.dvd (a := logMap J ζ)
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨c, by rw [map_mul, map_mul, logMap_X, Hilbert.diff, map_sub, map_one, sub_eq_of_eq_add' (k.symm.trans w), i]; ring⟩
  obtain ⟨e', q⟩ := id d
  choose b k using 𝔸.exists_tsum_cohomologyLength_le
  refine (exists_shifts_le c 0 fun a => b (a - e'.g) + b a).imp fun C => .imp_right fun h R _ _ E F _ t => ?_
  have rank {e : Form 𝒜} (d : e ∣ x) a j : hrank (E.obj.times x.cen x.g) a j ≤ E.obj.hl (a + e.g) j := by
    obtain ⟨e', k⟩ := d
    obtain ⟨i, w⟩ := exists_times_mul e e' E.obj
    rw [k, w]; grw [hrank_comp_le_left, hrank_comp_le_left, hrank_le_tgt, cohomologyLength_twist₂]
  rw [PolyFun.smul_eq u (l R _ E.property) w, map_mul, Module.End.mul_apply, Hilbert.shifts_diff]
  refine h _ _ fun a => abs_le_norm ((abs_chi_sub_le (c := fun j => F.obj.hl (a - e'.g) j + F.obj.hl a (j - 1)) E.property (fun j => ?_) fun j => ?_).trans ?_)
  · obtain ⟨_, _, p, w, -⟩ := exists_homologyLength_eq_add t (a - e'.g) j
    rw [cohomologyLength_twist₂, show a - e'.g + x.g = a + e.g by simp [q]] at w
    grw [w, p, rank (Dvd.intro_left e q.symm), sub_add_cancel, add_assoc]; exact add_le_add le_rfl le_self_add
  · obtain ⟨_, _, p, -, w⟩ := exists_homologyLength_eq_add t a (j - 1)
    rw [sub_add_cancel, add_comm] at w
    grw [w, p, rank d]; exact add_le_add le_rfl (le_add_left le_add_self)
  · grw [ENNReal.tsum_add, show ∑' j, F.obj.hl a (j - 1) = _ from (Equiv.subRight 1).tsum_eq _, k, k, Nat.cast_add, add_mul]

variable [NeZero r] {s : Scale r} {σ : Stability (𝔸.Mod R)} {σ' : Stability (𝔸'.Mod R)}

theorem angles_of_U (h : Standard s σ) (h' : Standard s σ') {E : 𝔸.Mod R} {E' : 𝔸'.Mod R} (e : (𝔸.U R).obj E.obj ≅ (𝔸'.U R).obj E'.obj) {θ} :
    (σ.below θ E → σ'.below (θ + s.ε / 8 + s.ε / 8) E') ∧ (σ.above θ E → σ'.above (θ - s.ε / 8 - s.ε / 8) E') :=
  ⟨fun b => h'.below_of_U ((h.turns_U.below b).of_iso (ObjectProperty.isoMk _ e)),
    fun a => Slicing.upper_obj.1 (h'.upper_of_U ((h.turns_U.above a).upper.of_iso e))⟩

theorem turns_of_hom (h : Standard s σ) (h' : Standard s σ') (φ : Hom 𝔸' 𝔸) {g' g} (e : φ.deg g' = g)
    (t : σ'.Turns σ'.toSlicing (FinPart.map (𝔸'.twist R g')).obj s.ε) : σ.Turns σ.toSlicing (FinPart.map (𝔸.twist R g)).obj (π / 12) := by
  have a (E) {θ} := angles_of_U h h' (E := E) (E' := (FinPart.map (φ.push R)).obj E) ((φ.pushCompUnderlyingIso R).app E.obj).symm (θ := θ)
  have b (E) {θ} := angles_of_U h' h (E := (FinPart.map (𝔸'.twist R g')).obj ((FinPart.map (φ.push R)).obj E)) (E' := (FinPart.map (𝔸.twist R g)).obj E)
    ((𝔸'.U R).mapIso ((φ.pushTwist R g' g e).app E.obj).symm ≪≫ (φ.pushCompUnderlyingIso R).app _) (θ := θ)
  have := s.le; have := two_le_pi
  exact ⟨fun _ E k => ((b E).1 (t.below ((a E).1 k))).mono, fun _ E k => ((b E).2 (t.above ((a E).2 k))).mono⟩

theorem mul_abs_le_of_hom [FineAxes 𝔸] [FineAxes 𝔸'] [Algebra ℚ R] (h : Standard s σ) (φ : Hom 𝔸' 𝔸) {x : Form 𝒜'} {L : 𝔸.Line} {N : ℕ} {a c m : ℝ} {ζ}
    (gentle : Descent.Gentle σ c L) (pos : 0 < N) (ha : 0 ≤ a) (hm : 0 ≤ m) (deg : φ.deg x.g = L.deg) (ring : φ.ring x.x = L.x)
    (low : σ.Lowers σ.toSlicing (FinPart.map (𝔸.twist R (N • L.deg))).obj (π / 12))
    (mass : ∀ E, σ.mass ((FinPart.map (𝔸.twist R (N • L.deg))).obj E) ≤ m * σ.mass E) (null : MvPolynomial.rename φ.deg ζ ∈ nullOn 𝔸 {.of L.x L.x_mem})
    (le : ∀ (E F : 𝔸'.Mod R) (u : _ ⟶ F.obj), IsTri (E.obj.times x.cen x.g) u → |(ζ • hilbert E) 0| ≤ a * ‖F‖) :
    ∀ E, N * |(MvPolynomial.rename φ.deg ζ • hilbert E) 0| ≤ a * s.C * (4 + 4 * (m + 1)) * σ.mass E := by
  have i (n : ℕ) E : (FinPart.map (𝔸.twist R (n • L.deg))).obj E ≅ gentle.line.up.obj^[n] E := by
    induction n generalizing E with
    | zero => rw [zero_smul]; exact ObjectProperty.isoMk _ ((𝔸.twistZero R).app E.obj)
    | succ n ih =>
      refine ?_ ≪≫ ih (gentle.line.up.obj E)
      exact ObjectProperty.isoMk _ ((𝔸.twistAdd R L.deg (n • L.deg) _ (succ_nsmul' ..).symm).app E.obj).symm
  have := s.one_le_C
  refine mul_abs_le gentle.line pos (by positivity) hm (fun _ E k => (low k).of_iso (i N E)) (fun E => (σ.mass_iso (i N E)).ge.trans (mass E))
    (fun _ _ _ t => by simp [hilbert_additive t]) (fun E z => ?_) fun E => ?_
  · exact congr($(null _ (isClass_hilbert E fun _ e => e ▸ nil_iff.2 ⟨1, by rw [pow_one]; exact kills_id.2 congr(($z).hom)⟩)) 0)
  have t := ((FinPart.isTri_iff.1 (tri_cone (gentle.line.x E))).map (φ.push R)).of_iso (g' := ((φ.pushTwist R _ _ deg).app E.obj).inv ≫ _) (.refl _)
    ((φ.pushTwist R _ _ deg).app E.obj) (.refl _) ((φ.push_toTwist R deg (show x.cen.1 ∈ _ from x.mem) ring E.obj).trans (Category.id_comp _).symm)
    (Iso.hom_inv_id_assoc ..).symm
  have k := le ((FinPart.map (φ.push R)).obj E) ((FinPart.map (φ.push R)).obj (gentle.line.fib E)) _ t
  rw [show hilbert ((FinPart.map (φ.push R)).obj E) = .comap φ.deg 0 (hilbert E) by ext; simp [chi], PolyFun.smul_comap, PolyFun.comap_apply, map_zero, add_zero] at k
  grw [k, mul_assoc, ← h.norm_le]
  exact congr(a * ($(Hom.esize_push R φ _)).toReal).le

variable (𝔸') in
theorem exists_estimate [FineAxes 𝔸'] {e x : Form 𝒜'} (d : e ∣ x) (ζ) (big : G') : ∃ s : Scale r, s.b₀ = 0 ∧ ∃ C > 0, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G]
    [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} [FineAxes 𝔸] (φ : Hom 𝔸' 𝔸) (L : 𝔸.Line) (N : ℕ), 0 < N →
    (∀ n ≥ 1, 𝔸.Good (selfMod 𝒜) (n • 𝔸.h)) → φ.deg x.g = L.deg → φ.ring x.x = L.x → φ.deg big = N • L.deg →
    MvPolynomial.rename φ.deg (ζ * .X e.g) ∈ nullOn 𝔸 {.of L.x L.x_mem} → ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
      ∃ σ : Stability (𝔸.Mod R), Standard s σ ∧ ∀ E, N * |(MvPolynomial.rename φ.deg (ζ * .X e.g) • hilbert E) 0| ≤ C * σ.mass E := by
  obtain ⟨⟨v, ex'⟩, w, ex⟩ := And.intro (eventually_standard 𝔸' {x.g, -x.g, big}) (exists_standard r 1)
  obtain ⟨s, b, l⟩ : ∃ s : Scale r, s.b₀ = 0 ∧ v + w ≤ s.v := ⟨⟨1 / 10, by simp, le_rfl, 0, _⟩, rfl, le_rfl⟩
  obtain ⟨a, ha, le⟩ := exists_fibre_le 𝔸' d ζ
  choose m size using 𝔸'.exists_esize_twist_le
  have := s.one_le_C
  refine ⟨s, b, a * s.C * (4 + 4 * (s.C * m big * s.C + 1)) + 1, by positivity, fun {G B S} _ _ _ _ _ 𝒜 _ 𝔸 _ φ L N pos good deg ring far null R _ _ _ => ?_⟩
  obtain ⟨⟨σ', h', t⟩, σ, h⟩ := And.intro (ex' s (by omega) R) (ex s (by omega) 𝔸 good R)
  have mass {g' g} (e : φ.deg g' = g) E : σ.mass ((FinPart.map (𝔸.twist R g)).obj E) ≤ s.C * m g' * s.C * σ.mass E := by
    have k := (esize_iso ((φ.pushTwist R g' g e).app E.obj)).trans_le (size g' R _)
    have k : ‖(FinPart.map (𝔸.twist R g)).obj E‖ ≤ m g' * ‖E‖ := by
      simpa [FinPart.norm_def] using ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (KeepsFin.fin E.property).ne) k
    grw [h.mass_le, k, h.norm_le]; simp only [mul_assoc, le_rfl]
  refine ⟨σ, h, fun E => le_trans ?_ (mul_le_mul_of_nonneg_right (lt_add_one _).le (σ.mass_nonneg E))⟩
  exact mul_abs_le_of_hom h φ ⟨(turns_of_hom h h' φ deg (t _ (by simp))).mono (by angles),
    ((turns_of_hom h h' φ (g' := -x.g) (by rw [map_neg, deg]) (t _ (by simp))).mono (by angles)).below, mass deg⟩ pos ha (by positivity) deg ring
    (turns_of_hom h h' φ far (t _ (by simp))).above (mass far) null (le R) E

end Grand.GradedComplexes
