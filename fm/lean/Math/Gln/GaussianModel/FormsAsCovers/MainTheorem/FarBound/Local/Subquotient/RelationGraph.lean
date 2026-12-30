import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.PreservedInjections

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (irreg)
open RamanujanBound.Descent (cone tri_cone ext_cone)
open Lift (Support numbers Rep pencil homMk arrow)

variable {G B S R ι : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring R] [BigLength R] {M M' : GrMod 𝒜 (Spaces R)} {V : Spaces R} {c : ι → G} {F Q Y W : 𝔸.Mod R} {e : ℝ}

theorem exists_sub (k : ∀ i, V ⟶ M.obj (c i)) (closed : ∀ i j x, ∃ g, g ≫ k j = k i ≫ M.act _ _ x) :
    ∃ (Z : _) (φ : Z ⟶ M), ∀ i, (∃ w, w ≫ φ.app _ = k i) ∧ φ.app _ ≫ cokernel.π (k i) = 0 := by
  choose T m _ lift kill using fun b => Lift.exists_sum fun x : ι × B => k x.1 ≫ M.act _ b x.2
  choose u e using lift
  have step (b c x) : ∃ f, f ≫ m c = m b ≫ M.act b c x := ⟨_, Abelian.monoLift_comp _ _ <| (Category.assoc ..).trans <| kill b _ fun y => by
    rw [← M.act_decompose _ b, Category.assoc, M.act_comp_assoc (Subtype.prop _), ← reassoc_of% e _ (y.1, _)]; simp⟩
  choose f comm using step
  refine ⟨⟨T, fun b c => .mk' (f b c) fun _ _ => ?_, fun x n => ?_, fun _ => ?_, fun c y x n => ?_⟩, GrMod.homMk m fun _ _ _ _ => comm .., fun i =>
    ⟨⟨u _ (i, 1), by simpa using e (c i) (i, 1)⟩, kill _ _ fun x => (closed x.1 i x.2).elim fun _ h => by rw [← h]; simp⟩⟩
  · exact (cancel_mono (m _)).1 (by simp [comm])
  · exact (cancel_mono (m _)).1 (by simp [comm, M.act_of_ne x n])
  · exact (cancel_mono (m _)).1 (by simp [comm])
  exact (cancel_mono (m _)).1 (by simp [comm, reassoc_of% comm, M.act_mul c y x n])

theorem exists_glue (u : ∀ i, V ⟶ M.obj (c i)) (v : ∀ i, V ⟶ M'.obj (c i)) (closed : ∀ i j x, ∃ g, g ≫ u j = u i ≫ M.act _ _ x ∧ g ≫ v j = v i ≫ M'.act _ _ x) :
    ∃ (P : _) (x : M' ⟶ P) (y : M ⟶ P), ∀ i, u i ≫ y.app _ = v i ≫ x.app _ ∧ len (M'.obj (c i)) ≤ rank (x.app (c i)) + beyond (u i) (v i) := by
  obtain ⟨N, p, q, a, b, ap, aq, bp, bq⟩ := BinaryBiproduct.bicone M M'
  obtain ⟨Z, φ, h⟩ := exists_sub (M := N) (fun i => u i ≫ a.app _ - v i ≫ b.app _) fun i j x => (closed i j x).imp fun g k => by
    simp [reassoc_of% k.1, reassoc_of% k.2, GrMod.Hom.comm]
  have exact i := (ShortComplex.exact_cokernel φ).map (GrMod.eval _ _ (c i))
  refine ⟨_, b ≫ cokernel.π φ, a ≫ cokernel.π φ, fun i => ?_⟩
  obtain ⟨⟨w, e⟩, z⟩ := h i
  constructor
  · simpa [sub_eq_zero] using ((reassoc_of% e) ((cokernel.π φ).app _)).symm.trans ((w ≫= congrArg (GrMod.Hom.app · (c i)) (cokernel.condition φ)).trans comp_zero)
  obtain ⟨_, t, _, x, k⟩ := (ShortComplex.exact_cokernel _).exact_up_to_refinements _
    (zero_of_exact (exact i) (k := kernel.ι ((b ≫ cokernel.π φ).app (c i)) ≫ b.app _) ((Category.assoc ..).trans (kernel.condition _)) z)
  have first : x ≫ u i = 0 := by simpa [-GrMod.comp_app, ← GrMod.comp_app, ap, bp] using (k =≫ p.app _).symm
  have second : t ≫ kernel.ι _ = -(x ≫ v i) := by simpa [-GrMod.comp_app, ← GrMod.comp_app, aq, bq] using k =≫ q.app _
  have := rank_le_beyond first (v i)
  rw [← RamanujanBound.rank_neg, ← second, rank_epi_comp, rank_of_mono, len_kernel] at this; linarith

variable [Module ℝ G] [NeZero r] {A : Rich 𝔸}

theorem inj_of {h} {N : ℕ} (am : IsAmple A h) (big : r < N) (i : Y ⟶ Q) (m : Y ⟶ W) (x : coh 0 Q ⟶ M) (y : coh 0 W ⟶ M) (w : V ⟶ _)
    (eq : w ≫ (cohMap i ≫ x).app ((r + 1) • h) = w ≫ (cohMap m ≫ y).app _) (onto : len ((coh 0 Q).obj ((r + 1) • h)) ≤ rank (w ≫ (cohMap i).app _) + e)
    (reg : ∀ n ∈ Icc 1 (N + r + 1), irreg Q (n • h) ≤ e ∧ Tests.Mods.row (cone i) (n • h) ≤ e) (inj : len ((coh 0 Q).obj (N • h)) ≤ rank (x.app (N • h)) + e) :
    ∀ n ∈ Icc 1 N, irreg Y (n • h) + (len ((coh 0 Y).obj (n • h)) - rank ((cohMap m).app (n • h))) ≤ (3 + spread r N * (3 * spread r N + 3)) * e := fun n l => by
  have near n k := isoError_parts ((isoError_le_row (tri_cone i) _).trans (mul_le_mul_of_nonneg_left (reg n k).2 zero_le_two))
  obtain ⟨first, -, pos⟩ := near (r + 1) (by grind)
  have flat (n : ℕ) (k : n ∈ Icc 1 (N + r + 1)) : irreg Y (n • h) ≤ 3 * e := by linarith [(irreg_near (ext_cone i) (n • h)).2, (reg n k).1, (reg n k).2]
  have up := spread_up am flat big (cohMap i ≫ x - cohMap m ≫ y) (by
    have := rank_add_rank_le (f := w) (g := (cohMap i ≫ x - cohMap m ≫ y).app _) ((Preadditive.comp_sub ..).trans (sub_eq_zero.2 eq))
    linarith [rank_comp_le_left w ((cohMap i).app _), rank_le_tgt ((cohMap i).app ((r + 1) • h))])
  have down := spread_down (e := spread r N * (3 * e) + 3 * e) am (fun n k => le_add_of_nonneg_of_le ((RamanujanBound.rank_nonneg _).trans up) (flat n k)) (cohMap m) (by
    have := RamanujanBound.rank_add_le ((cohMap i ≫ x - cohMap m ≫ y).app (N • h)) ((cohMap m).app _ ≫ y.app _)
    rw [show (cohMap i ≫ x - cohMap m ≫ y).app (N • h) + (cohMap m).app _ ≫ y.app _ = (cohMap i).app _ ≫ x.app _ from sub_add_cancel ..] at this
    linarith [rank_comp_le_left ((cohMap m).app (N • h)) (y.app _), rank_sylvester ((cohMap i).app (N • h)) (x.app _), (near N (by grind)).1]) l
  linarith [flat n (by grind)]

variable [Algebra ℚ R] {D : Support A}
local notation "𝐚" => (r + 1) • D.h
local notation "𝐛" => Lift.Numbers.b (numbers r) • D.h

instance (Y : 𝔸.Mod R) : IsIso ((cohMap ((D.σ R).loι (1 / 5) Y)).app 𝐚) := isIso_lo Y (D.window R).order.2.1
instance (Y : 𝔸.Mod R) : IsIso ((cohMap ((D.σ R).loι (1 / 5) Y)).app 𝐛) := isIso_lo Y le_rfl

abbrev toLow (y : D.Has Y) : parallelFamily (D.act Y) ⟶ parallelFamily (D.act ((D.σ R).lo (1 / 5) Y)) :=
  homMk (inv ((cohMap ((D.σ R).loι (1 / 5) Y)).app 𝐚)) (inv ((cohMap ((D.σ R).loι (1 / 5) Y)).app 𝐛)) fun i => by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact (D.rule R).natural ((D.cls R).mem_cut _ y).1.loose y.loose _ i

theorem eq_zero_of_second (y : (D.cls R).Has Y) {Z} (φ : Z ⟶ parallelFamily (D.act Y)) (z : φ.app .one = 0) : φ = 0 := by
  obtain ⟨M, ψ, u, e, le⟩ := Lift.exists_generated (coh 0 Y) (a := 𝐚) (φ.app .zero)
  have : ψ.app 𝐛 = 0 := (RamanujanBound.rank_eq_zero_iff ..).1 <| le_antisymm ((rank_le_src _).trans ((le _).trans ((Lift.reach_le (φ.app .one) fun x =>
    ⟨arrow Z ⟨(x, []), nofun⟩, (Lift.arrow_comm φ _).trans (by simp [arrow, Lift.arrowOp, Lift.fracs])⟩).trans (by simp [z])))) (RamanujanBound.rank_nonneg _)
  replace this := (D.window R).zero_earlier ψ y.1.1.mono (by simp) this (nef_sub D.ample.nef (D.window R).order.2.1)
  rw [sub_sub_cancel] at this
  ext (_ | _) : 2
  exacts [e.symm.trans ((u ≫= this).trans comp_zero), z]

namespace Presents
variable {X N N' : Ops (Lift.Sym A) (Spaces R)} {π : X ⟶ N} {π' : N ⟶ N'} (P : Presents D.h D.charts K e π π' (coh 0 F) (coh 0 Q))

theorem cancel_unit (y : D.Has Y) {q : Lift.Frac A} (m : q.1 ∈ D.charts) {c} {a b : V ⟶ (coh 0 Y).obj c}
    (e : a ≫ (coh 0 Y).act _ (c + q.1.u.g) q.1.u.x = b ≫ (coh 0 Y).act _ _ (q.1.s q.2).x) : a = b ≫ (cohMap (Lift.frac q Y)).app c := by
  obtain ⟨i, k⟩ := exists_twist Y (rfl : c + q.1.u.g = _)
  have := y.inv _ m
  have : IsIso ((cohMap (Shear.sec q.1.u.cen q.1.u.g Y)).app c) := (At 𝔸 R c).map_isIso (Shear.sec q.1.u.cen q.1.u.g Y)
  have : IsIso ((coh 0 Y).act c (c + q.1.u.g) q.1.u.x) := k q.1.u.cen ▸ IsIso.comp_isIso' this inferInstance
  rwa [← y.inv.frac_act m, ← Category.assoc, cancel_mono] at e

@[reassoc] theorem frac_eq (y : D.Has F) {q : Lift.Frac A} (m : q.1 ∈ D.charts) {n} (k : n ∈ Icc 1 K) : X.e (.frac q) ≫ P.f n = P.f n ≫ (cohMap (Lift.frac q F)).app _ :=
  cancel_unit y m ((Category.assoc ..).trans (P.frac m k))

abbrev hom (y : D.Has F) : (pencil D.charts).obj X ⟶ parallelFamily (D.act F) := homMk (P.f _) (cokernel.desc _ (P.f _) (by simp [P.row])) <| by
  rintro ⟨⟨x, l⟩, m⟩
  suffices Lift.wordOp X.e (x, l) ≫ P.f _ = P.f _ ≫ Lift.arrowOp 𝐚 𝐛 F (x, l) by simpa [arrow]
  induction l with
  | nil => simpa [Lift.wordOp, Lift.arrowOp, Lift.fracs] using P.sec x
  | cons q l ih => rw [Lift.arrowOp_cons, ← P.frac_eq_assoc y (m q (.head _)) P.mem.1, ← ih fun q k => m q (.tail _ k)]; exact Category.assoc ..

theorem words (y : D.Has Q) (i : Lift.Arrows D.charts) :
    ∃ (T : _) (t g : T ⟶ P.T), Epi t ∧ g ≫ P.β = t ≫ P.β ≫ Lift.wordOp X.e i.1 ∧ g ≫ P.v _ = t ≫ P.v _ ≫ Lift.arrowOp 𝐚 𝐛 Q i.1 := by
  obtain ⟨⟨x, l⟩, m⟩ := i
  induction l with
  | nil => exact ⟨_, 𝟙 _, (P.secs x).imp fun g k => ⟨inferInstance, by simpa [Lift.wordOp, Lift.arrowOp, Lift.fracs]⟩⟩
  | cons q l ih =>
  obtain ⟨_, t, g, _, a, b⟩ := ih fun q k => m q (.tail _ k)
  obtain ⟨_, t', g', _, a', b'⟩ := P.fracs (m q (.head _))
  obtain ⟨_, s, _, z, k⟩ := surjective_up_to_refinements_of_epi t g'
  replace b' := cancel_unit (a := g' ≫ P.v _) (b := t' ≫ P.v _) y (m q (.head _)) (by simpa using b')
  refine ⟨_, s ≫ t', z ≫ g, inferInstance, ?_, ?_⟩ <;> simp only [Category.assoc]
  · rw [a, ← reassoc_of% k, reassoc_of% a']; rfl
  rw [b, ← reassoc_of% k, reassoc_of% b', Lift.arrowOp_cons]

theorem exists_graph (y : D.Has Q) : ∃ (V : _) (w : P.T ⟶ V) (z : _ → (P.T ⟶ V)) (u : parallelFamily z ⟶ (pencil D.charts).obj X) (v : parallelFamily z ⟶ parallelFamily (D.act Q)),
    Epi w ∧ u.app .zero = P.β ∧ v.app .zero = P.v _ ∧ w ≫ u.app .one = P.β ≫ cokernel.π _ ∧ w ≫ v.app .one = P.v _ ∧
      beyond (v.app .one) ((u ≫ (pencil _).map π).app .one) ≤ e := by
  let k := biprod.lift (P.β ≫ cokernel.π (𝟙 _ - X.e .row)) (P.v (numbers r).b)
  have each i : ∃ z, z ≫ Abelian.image.ι k = biprod.lift (P.β ≫ arrow ((pencil D.charts).obj X) i) (P.v _ ≫ D.act Q i) := by
    obtain ⟨_, t, g, _, a, b⟩ := P.words y i
    refine ⟨_, kernel.lift_ι _ _ (zero_of_epi_comp t (.trans ?_ ((g ≫= cokernel.condition k).trans comp_zero)))⟩
    simp only [← Category.assoc]; congr 1; apply biprod.hom_ext <;> simp [k, arrow, reassoc_of% a, b]
  choose z fac using each
  refine ⟨_, Abelian.factorThruImage k, z, homMk P.β (Abelian.image.ι k ≫ biprod.fst) fun i => ((reassoc_of% fac i) _).trans (biprod.lift_fst ..),
    homMk (P.v _) (Abelian.image.ι k ≫ biprod.snd) fun i => ((reassoc_of% fac i) _).trans (biprod.lift_snd ..), inferInstance, rfl, rfl, by simp [k], by simp [k],
    (beyond_epi (Abelian.factorThruImage k)).trans (le_of_eq_of_le ?_ ((beyond_comp (cokernel.π (𝟙 _ - N.e .row))).trans P.complete))⟩
  have : N.e .row ≫ cokernel.π (𝟙 _ - N.e .row) = cokernel.π _ := by
    have := cokernel.condition (𝟙 _ - N.e .row); rwa [Preadditive.sub_comp, sub_eq_zero, Category.id_comp, eq_comm] at this
  congr 1 <;> simp [k, π.comm_assoc, this]

end Presents
end FormsAsCovers.Summit.Far.Subquotient₃
