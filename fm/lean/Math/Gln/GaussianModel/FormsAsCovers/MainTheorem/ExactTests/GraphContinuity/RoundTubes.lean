import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.ProjectionEntries
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.ThomPolynomial
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.Tubes

namespace FormsAsCovers.Summit.Exact.Steady
open Filter Topology NumberField FormsAsCovers.Infinity FormsAsCovers.Infinity.True.Tubes
open Grand (HasField Fld frank 𝔸 linearGL Chain)
open Polar (move Labels HasLabel complex)
open Grand.Limit (Divisors units)
open FormsAsCovers.Near.Copy (whole isWhole Tubes HasRays Many toComplex)
open FormsAsCovers.Tests.Global (Frame adelic residue frames)
open FormsAsCovers.Tube (view)
variable {P : Type} [Divisors P] {n k N : ℕ} [HasField n] {pr : P → Graph.Pair n}

def Moves (L : Labels k P) (N : ℕ) (c : P → Chain n) : Prop := ∀ s ∈ 𝓝 1, ∀ᶠ g in 𝓝 1, g ∈ linearGL n → ∃ h ∈ s, ∀ {Y} {ρ σ : Y → P}, (∀ y, c (σ y) = g • c (ρ y)) →
  Turns L ρ σ h ∧ ∀ κ y x, (L.Lies N κ (ρ y) x → L.Lies N κ (σ y) (move h 1 x)) ∧ (L.Lies N κ (σ y) x → L.Lies N κ (ρ y) (move h⁻¹ 1 x))

def Rounds (L : Labels k P) (π : Near.Arch.Patches P) (H : P → ℝ) : Prop := ∀ {F : Norm.Setup (whole P)}, F.z = L.z → F.H - H ∈ (whole P).Convex → ∀ i j, ∀ ε > 0,
  ∀ᶠ h in 𝓝 1, ∀ {Y} {U : Ultrafilter Y} {ρ σ} (B : Twin F U ρ σ), Turns L ρ σ h → F.z ≤ᶠ[U.map ρ] π.e i → F.z ≤ᶠ[U.map σ] π.e j → B.Close (π.Θ i) (π.Θ j) ε

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero (frank n)] {K : Patch.Complexify n (frank n)} (S : Planar K pr)

omit [NeZero N] in
theorem isRound {j d W D ε δ t l u} {T : Tubes j N d pr W D ε δ t l} (real : IsTrue K T u) (rays : HasRays K pr N ε) (pε : 0 < ε)
    (leaf : ∀ {c b}, Patch.IsComplex K c → Patch.InPatch c ε b → ∃ x, Patch.Represents K b.toBallForms x ∧ detAt x ≠ 0) (h) :
    IsRound S.labels (fun p => T.e (h, p)) (MvPolynomial.rename (fun v p => v (h, p)) (polyOf u)) := by
  choose r dr er using fun s => rays s h
  obtain ⟨v, unit, ev⟩ := S.exists_unit h
  have copy : Pulls (P := Many n P j) fun p : P => (h, p) := fun _ c => c.2 h
  refine ⟨copy.div T.data.tube.div.2, fun s p => (u s).1 (h, p), r, v, unit, ?_, fun s => isWhole.div.1 (copy.div (u s).2), dr, fun p z q => ?_⟩
  · exact Thom.Graded.thomPoly (G := fun _ a b => MvPolynomial.rename (R := ℝ) (fun (v : Many n P j → ℝ) p => v (h, p)) a = MvPolynomial.rename (fun s p => (u s).1 (h, p)) b)
      (by constructor <;> simp +contextual) fun a => by unfold Thom.slots; split <;> simp
  have lab := T.data.labelled _ q
  rw [S.z_eq] at z ⊢
  generalize T.data.g (h, p) = g at lab
  cases lab with
  | sharp e => exact (z.ne' ((Chain.smul_z ..).symm.trans (Tube.view_z.symm.trans e))).elim
  | @blurred b patch cells =>
  have wide := patch.mono (half_le_self pε.le); have seen := wide
  erw [Many.view_eq] at seen
  obtain ⟨x, rep, ne⟩ := leaf S.isComplex_look seen
  obtain ⟨ν, -, a⟩ := ev ⟨b, seen.1, rfl, rep⟩ ne 1
  rw [Units.val_one, map_one] at a
  have tame := rep.tame seen.1
  have gen := Generic.move (γ := 1) ⟨tame.p_ne, fun e => tame.alpha_ne _ (Unit.probe_ne_zero (0, 0, true)) (by simp [alphaAt, e]), ne⟩
    (Matrix.isUnit_det_of_left_inverse (S.back_mul_fore_eq_one (h := h))) (by simp)
  refine ⟨ν, _, a, gen.rescale (exp_phase _), fun s => ?_, fun s => (er s p b x ⟨wide, cells, rep⟩).trans (by rw [rays_rescale]; rfl)⟩
  beta_reduce
  rw [real.values s h p b x ⟨wide, cells, rep⟩, ← (gen.rescale (exp_phase _)).level, weight_level s _ _ (exp_phase _) _ gen.1, gen.level,
    Complex.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp, frameComplexMatrix]
  field_simp

omit [NeZero N] in
theorem eventually_rounds : ∀ᶠ N in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ {j d W D δ t l u} {T : Tubes j N d pr W D ε δ t l}, IsTrue K T u → ∀ f,
    ∀ᶠ H in Polar.large P, Rounds S.labels ((T.copies f isWhole 0).patches (polyOf u)) H := by
  obtain ⟨⟨i, hi, rot⟩, ⟨r, pr', leaf⟩, A, -, comp⟩ := And.intro S.rot (And.intro (Patch.exists_leaf K) (Patch.exists_comparable K))
  refine (Near.Copy.eventually_rays K pr hi rot S.units).mono fun N rays => ?_
  filter_upwards [rays, Ioc_mem_nhdsGT pr', nhdsWithin_le_nhds (((continuous_const_mul A).tendsto' 0 0 (mul_zero A)).eventually (Patch.eventually_leafPatch (k := frank n) one_pos))]
    with ε rays le patch j d W D δ t l u T real f
  have round i := isRound S real rays le.1 (fun cx on => (leaf cx (on.mono le.2)).imp fun x rep =>
    ⟨rep, norm_pos_iff.1 ((patch _ ((comp rep).2.1 ε on) (rep.tame on.1)).2.trans_lt' (by norm_num))⟩) (f.h i)
  have ez := funext S.z_eq
  choose X sub fin close using fun i => (round i).exists_close (ez ▸ (Near.Copy.convex_z S.units).isDivisor) (ez ▸ fun _ => Chain.z_nonneg _)
  obtain ⟨H, cH, tame⟩ := True.Wall.eventually_tame isWhole (Set.iUnion_subset sub) (Set.countable_iUnion (fin · |>.countable))
  exact (Polar.eventually_above cH).mono fun G above F ez more i j =>
    close i ez (Set.iUnion_subset_iff.1 (tame F.H ((above.add more).congr (by simp)) _ rfl) i) (round j)

theorem lies_move {f : Frame n} {a} (real : Polar.toReal K a = f.1) (one : (residue N).mapMatrix f.2.1 = 1) {Y} {ρ σ : Y → P}
    (e : ∀ y, view (pr (σ y)).chain 1 = adelic f • view (pr (ρ y)).chain 1) (comm : Commute f.2.1 (Polar.intOver K _ ((⟨0, 1⟩ : GaussianInt) • 1))) :
    Turns S.labels ρ σ a ∧ ∀ κ y x, S.labels.Lies N κ (ρ y) x → S.labels.Lies N κ (σ y) (move a 1 x) := by
  let v p := (view (pr p).chain 1).G ((adelic f)⁻¹ • Chain.origin n)
  have main {y κ x} (l : S.labels.At κ (ρ y) x) : S.labels.At ⟨f.2 * κ.1, comm.mul_left κ.2⟩ (σ y)
      (rescale (v (ρ y) / S.labels.z (ρ y)).exp (-(v (ρ y) / S.labels.z (ρ y))).exp (move a 1 x)) := by
    have := move_label l f real 1
    rw [Units.val_one, map_one, map_one, mul_one, ← e] at this; exact this
  refine ⟨⟨v, (Tests.Global.isUnits_view S.units 1).unit _, fun y κ x l _ => ⟨_, main l⟩⟩, ?_⟩
  rintro κ y _ ⟨x, ⟨ν, l, key⟩, c, d, phase, rfl⟩
  refine Polar.Labels.Lies.same (x := move a 1 x) (NeZero.ne N) ⟨_, ⟨_, main l, ((Polar.Cell.key_eq (NeZero.ne N)).2 (cong_residue.2 ?_)).trans key⟩, _, _, rescale_inv (exp_phase _)⟩
    ⟨1, one_mem _, c, d, phase, by simp [Polar.move_rescale]⟩
  rw [Units.val_mul, map_mul, one, one_mul]

omit [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero (frank n)] in
open FormsAsCovers.Tests FormsAsCovers.Tests.Global NumberField Filter Topology Grand Grand.𝔸 in
theorem eventually_adelic {U : Set (Matrix (Fin n) (Fin n) ℝ)} (m : U ∈ 𝓝 1) :
    ∀ᶠ a : GL (Fin n) 𝔸 in 𝓝 1, ∃ x : Frame n, adelic x = a ∧ x.1.1 ∈ U ∧ (mark N x).2 = 1 := by
  have fin : Continuous (finiteGL (ι := Fin n)) := Units.continuous_iff.2
    ⟨Units.continuous_val.matrix_map continuous_snd, Units.continuous_coe_inv.matrix_map continuous_snd⟩
  have real : Continuous fun a : GL (Fin n) 𝔸 => (realGL a).1 := Units.continuous_val.matrix_map continuous_fst
  have level (i j) : ∀ᶠ a : GL (Fin n) 𝔸 in 𝓝 1, (finiteGL a).1 i j - (1 : Matrix _ _ _) i j ∈ multiples N :=
    ((((Units.continuous_val.comp fin).matrix_elem i j).sub continuous_const).tendsto' 1 0 (by simp)).eventually
      ((isOpen_multiples (by simp [NeZero.ne N])).eventually_mem (zero_mem _))
  filter_upwards [real.tendsto' 1 1 (by simp) m, fin.tendsto' 1 1 (map_one _) (isOpen_integralGL.mem_nhds (one_mem _)),
    eventually_all.2 fun i => eventually_all.2 (level i)] with a u ⟨k, e⟩ l
  refine ⟨(realGL a, k), (congrArg (joinGL _) e).trans (Units.ext rfl), u, Units.ext (Matrix.ext fun i j => ?_)⟩
  have : residue N (k.1 i j - (1 : Matrix _ _ _) i j) = 0 := (Window.residue_eq_zero _).2 (by simpa [← e, Matrix.one_apply, apply_ite Subtype.val] using l i j)
  simpa [mark, sub_eq_zero, Matrix.one_apply] using this

include S in
theorem commute_finite {f : Frame n} (m : f ∈ frames n) : Commute f.2.1 (Polar.intOver K _ ((⟨0, 1⟩ : GaussianInt) • 1)) := by
  obtain ⟨i, hi, rot⟩ := S.rot
  have := (Commute.map (Grand.mem_linearGL.1 m (.mk0 (i : Fld n) (by simp; rintro rfl; simp at hi))) Tube.reframe.symm).units_val
  rw [Tube.isInt_mult (a := i) rfl, show Tube.reframe.symm (Tests.Global.Frame.toGL f) = adelic f from Tube.reframe.symm_apply_apply _] at this
  rw [Polar.intOver, RingHom.comp_apply, ← Polar.rot_eq]
  exact Matrix.ext fun i j => Subtype.ext (by
    simpa [Matrix.mul_apply, Prod.snd_sum, Tests.Global.adelic_apply, rot, Graph.GraphBandOrders.acting] using congr(($this.eq i j).2))

theorem moves : Moves S.labels N fun p => (pr p).chain := fun s mem => by
  obtain ⟨c, eq⟩ : ∃ c : GL (Fin n) 𝔸, ∀ x, Frame.toGL x = MulAut.conj c (adelic x) := ⟨_, fun _ => rfl⟩
  have lim : Tendsto (fun a => Matrix.of (toComplex K a)) (𝓝 1) (𝓝 1) := Continuous.tendsto' (f := fun a => Matrix.of (toComplex K a))
    (toComplex K).continuous_of_finiteDimensional _ _ (by ext; simp [toComplex, Matrix.one_apply, Pi.single_apply])
  refine ((Continuous.tendsto' (f := (MulAut.conj c).symm) (show Continuous fun g => c⁻¹ * g * c by fun_prop) 1 1 (map_one _)).eventually
    (eventually_adelic (N := N) (lim mem))).mono fun g ⟨x, e, near, one⟩ lin => ⟨_, near, fun {Y ρ σ} moved => ?_⟩
  obtain rfl : Frame.toGL x = g := (eq x).trans ((MulEquiv.eq_symm_apply _).1 e)
  have back : x⁻¹ ∈ frames n := inv_mem (x := x) lin
  replace moved y : view (pr (σ y)).chain 1 = adelic x • view (pr (ρ y)).chain 1 := by simp [moved, view, Frame.toGL, mul_smul]
  obtain ⟨turns, lies⟩ := lies_move (N := N) S (S.toReal_eq lin) (congrArg Units.val one) moved (commute_finite S lin)
  rw [Matrix.inv_eq_left_inv (B := .of (toComplex K x⁻¹.1)) (Matrix.ext_iff_mulVec.2 <| K.e.surjective.forall.2 fun v => by
    rw [← Polar.e_toReal, map_mul, S.toReal_eq back, S.toReal_eq lin]; simp)]
  exact ⟨turns, fun κ y v => ⟨lies κ y v, (lies_move (N := N) S (S.toReal_eq back) (congrArg Units.val (show (Tests.Global.mark N x⁻¹).2 = 1 by simp [one]))
    (fun y => by rw [moved, map_inv, inv_smul_smul]) (commute_finite S back)).2 κ y v⟩⟩

end FormsAsCovers.Summit.Exact.Steady
