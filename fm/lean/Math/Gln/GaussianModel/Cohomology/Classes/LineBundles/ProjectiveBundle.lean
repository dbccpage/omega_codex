import Gln.GaussianModel.Cohomology.Classes.LineBundles.ProjectiveSpace
import Gln.GaussianModel.Cohomology.Classes.LineBundles.QuillenResolution
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.Tor
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ExternalProduct

noncomputable section
namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety Rep Function Finset TensorProduct CategoryTheory

namespace Line
variable {k : Type} [Field k] {X Y : Variety k} {g : X.G} {j : Y.G}

variable (Y) in
def pullBox (M : X.Mod) : IsBox M Y.O ((X.fst Y).pull M) := (M.isBox Y.O).ofIso M.boxStructureSheafIso

theorem bijOn_toPull (M : X.Mod) (one : Module.finrank k (Y.deg 0) = 1) (g : X.G) :
    Set.BijOn ((X.fst Y).toPull M) (M.deg g) (((X.fst Y).pull M).deg (g, 0)) := by
  have := Module.nontrivial_of_finrank_eq_succ one
  have := (Subtype.val_injective (p := (· ∈ Y.deg 0))).nontrivial
  have z : (⟨1, Y.one_mem⟩ : Y.deg 0) ≠ 0 := by simp
  let i : k ≃ₗ[k] Y.deg 0 := .ofBijective (LinearMap.toSpanSingleton k (Y.deg 0) ⟨1, Y.one_mem⟩) <| by
    exact ⟨smul_left_injective k z, (finrank_eq_one_iff_of_nonzero' _ z).1 one⟩
  let e := (TensorProduct.rid k _).symm ≪≫ₗ i.lTensor (M.deg g) ≪≫ₗ (pullBox Y M).part g 0
  have h (m) : (e m).1 = (X.fst Y).toPull M m := ((pullBox Y M).part_tmul m (i 1)).trans <| by
    change HSMul.hSMul (α := (X.prod Y).A) ((X.snd Y).pullStructureSheafIso.hom ((X.snd Y).toPull Y.A ((1 : k) • 1))) ((X.fst Y).toPull M m) = _
    rw [Map.pullStructureSheafIso_toPull, one_smul, map_one]; exact one_smul (X.prod Y).A _
  refine ⟨fun _ => (X.fst Y).toPull_mem, fun a ha b hb q => congr($(e.injective (Subtype.ext ((h ⟨a, ha⟩).trans (q.trans (h ⟨b, hb⟩).symm)))).1), fun x hx => ?_⟩
  obtain ⟨m, q⟩ := e.surjective ⟨x, hx⟩
  exact ⟨m, m.2, (h m).symm.trans congr($q.1)⟩

variable [X.Projective] [Y.Projective] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R]

theorem pull_fst_cl {E : X.Rep R} (s : E.IsSheaf) : (E.pull (X.fst Y)).IsSheaf ∧ pull (X.fst Y) E.cl = (E.pull (X.fst Y)).cl :=
  have a := Map.FlatOn.acyclic (f := X.fst Y) (fun _ _ _ i => .of_injective ((X.fst Y).pullLin_injective
    (RingHom.flat_algebraMap_iff (R := X.A) (S := X.A ⊗[k] Y.A) |>.2 inferInstance) i)) E.toMod
  ⟨s.pull _ a, pull_cl _ s a⟩

theorem push_twist_pull (good : Y.O.Good j) (T : ClassSpace X R →L[ℝ] ClassSpace X R) (h : ∀ E : X.Rep R, (((E.pull (X.fst Y)).twist (0, j)).push (X.fst Y)).cl = T E.cl)
    (x : ClassSpace X R) : push (X.fst Y) (twist (X := X.prod Y) (0, j) (pull (X.fst Y) x)) = T x := by
  refine DFunLike.congr_fun (ext_regular (S := push (X.fst Y) ∘L twist (X := X.prod Y) (0, j) ∘L pull (X.fst Y)) (.inr X.ample_pol) 0 0 fun E s r => ?_) x
  obtain ⟨s, e⟩ := pull_fst_cl (Y := Y) ((like_H E).isSheaf s)
  rw [(like_H E).cl, ← h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e, twist_cl]
  refine (push_good _ (s.twist _) fun n => Mod.good_twist.2 ?_).2
  convert (pullBox Y _).good (r n).good good using 1
  change (0 + n • X.pol + 0, 0 + n • 0 + j) = _
  simp

theorem push_pull_fst (good : Y.O.Good 0) (one : Module.finrank k (Y.deg 0) = 1) (x : ClassSpace X R) : push (X.fst Y) (pull (X.fst Y) x) = x := by
  refine (congrArg _ (twist_zero _).symm).trans (push_twist_pull good (.id ℝ _) (fun E => ?_) x)
  let F := (E.pull (X.fst Y)).twist 0
  have b (g) : Set.BijOn ((X.fst Y).toPull E) (E.deg g) (F.deg ((X.fst Y).deg g)) := by
    convert bijOn_toPull E.toMod one g using 2; exact congrArg ((X.fst Y).pull E.toMod).deg (add_zero _)
  let i := (X.fst Y).isoPushOf F.toMod E.toMod _ b
  have hi := (X.fst Y).fromPush_isoPushOf F.toMod E.toMod _ b
  have c (r : R) : E.op r ≫ i.hom = i.hom ≫ (F.push (X.fst Y)).op r := (X.fst Y).push_ext fun m =>
    (hi _).trans ((F.fromPush_act (X.fst Y) r _).trans (congrArg _ (hi m))).symm
  exact (like_of_bijective (F := F.push (X.fst Y)) ⟨i.hom, fun r m => congr($(c r).hom m)⟩ (Mod.equiv i).bijective).symm.cl

theorem push_twist_pull_zero (good : Y.O.Good j) (z : Module.finrank k (Y.deg j) = 0) (x : ClassSpace X R) :
    push (X.fst Y) (twist (X := X.prod Y) (0, j) (pull (X.fst Y) x)) = 0 := by
  have : Subsingleton (Y.deg j) := Module.finrank_zero_iff.1 z
  refine push_twist_pull good 0 (fun E => cl_of_null (Mod.null_of_ray (g := 0) X.ample_pol fun n => ?_)) x
  generalize 0 + n • X.pol = g
  refine (Map.eq_bot_of_bijOn ((X.fst Y).bijOn_fromPush _ _)).1 ((congrArg ((X.fst Y).pull E.toMod).deg (Prod.fst_add_snd (g, j))).trans ?_)
  exact Submodule.subsingleton_iff_eq_bot.1 ((pullBox Y E.toMod).part g j).symm.toEquiv.subsingleton

omit [Y.Projective] in
theorem regular_push (f : Map Y X) {N : Y.Mod} (r : N.Regular (f.deg X.pol) 0) : (f.push N).Regular X.pol 0 := by
  refine (Mod.regular_iff X.coordinates X.polarises_pol).2 fun n p c hc z => ?_
  let s i := f.form (X.coordinates.form i)
  have hs : Y.NoZero s := f.irr_le.trans <| Ideal.radical_le_radical_iff.2 <| (Ideal.map_mono X.coordinates.irr_le).trans <|
    (Ideal.map_radical_le _).trans_eq (by rw [Ideal.map_span, ← Set.range_comp]; rfl)
  have d (c) : Koszul.d (fun i => (s i).val) (f.fromPush N ∘ c) = f.fromPush N ∘ Koszul.d (fun i => (X.coordinates.form i).val) c := by
    ext; simp [Koszul.d_apply, s]
  have e (g) (T : Finset _) : f.deg (g + ∑ i ∈ T, (X.coordinates.form i).deg) = f.deg g + ∑ i ∈ T, (s i).deg := by simp [s]
  obtain q | ⟨o, b, rfl, hb, q⟩ := (Mod.koszulExact_of_good (M := N) (p := p) (g := f.deg (0 + n • X.pol)) hs fun T _ => by
    simpa [s, add_smul] using r (n + #T)).cases (c := f.fromPush N ∘ c)
      ⟨fun T => N.mem_of_eq (f.fromPush_mem (hc.mem T)) (e ..), fun T h => by simp [hc.zero T h]⟩ (by rw [d, z]; ext; simp)
  · exact ⟨0, (map_zero _).trans (funext fun T => f.push_eq (zero_mem _) (hc.mem T) ((map_zero _).trans (congrFun q.symm T)))⟩
  choose w hw v using fun T => (f.bijOn_fromPush N _).surjOn (N.mem_of_eq (hb.mem T) (e ..).symm)
  obtain rfl : f.fromPush N ∘ w = b := funext v
  have : (f.push N).Cochain X.coordinates.form o (0 + n • X.pol) w := ⟨hw, fun T h => f.push_eq (hw T) (zero_mem _) ((hb.zero T h).trans (map_zero _).symm)⟩
  exact ⟨w, funext fun T => f.push_eq (this.d.mem T) (hc.mem T) (congrFun ((d w).symm.trans q) T)⟩

theorem exists_row (one : Module.finrank k (Y.deg 0) = 1) {E : (X.prod Y).Rep R} (s : E.IsSheaf) (good : ∀ m : ℕ, E.Good (m • X.pol, j)) :
    ∃ (L : (X.prod Y).Rep R) (u : L ⟶ E) (x : ClassSpace X R), L.IsSheaf ∧ L.cl = twist (X := X.prod Y) (0, -j) (pull (X.fst Y) x) ∧
      (∀ g, Set.BijOn u.hom (L.deg (g, j)) (E.deg (g, j))) ∧ ∀ (m : ℕ) i, Y.O.Good (i + -j) → L.Good (m • X.pol, i) := by
  let E' := E.twist (0, j)
  have r : E'.Regular ((X.fst Y).deg X.pol) 0 := fun n => Mod.good_twist.2 <| by
    convert good n using 1
    change (0 + n • X.pol + 0, 0 + n • 0 + j) = _
    simp
  let F := E'.push (X.fst Y)
  obtain ⟨sF, e⟩ := pull_fst_cl (Y := Y) (push_good (X.fst Y) (s.twist _) r).1
  let v := (X.fst Y).counit E'.toMod
  have hv (m) : v ((X.fst Y).toPull F m) = (X.fst Y).fromPush E'.toMod m := Map.descLin_toPull ..
  have c (r : R) : (F.pull (X.fst Y)).op r ≫ v = v ≫ E'.op r := (X.fst Y).pull_ext fun m =>
    (hv (F.act r m)).trans ((E'.fromPush_act _ r m).trans (congrArg (E.act r) (hv m).symm))
  refine ⟨(F.pull (X.fst Y)).twist (0, -j), ⟨⟨v.hom, fun {g : X.G × Y.G} _ h => E.mem_of_eq (v.map_mem h) (show (g.1 + 0 + 0, g.2 + -j + j) = g by simp)⟩,
    fun r m => congr($(c r).hom m)⟩, F.cl, sF.twist _, by rw [e, twist_cl], fun g => ?_, fun m i h => Mod.good_twist.2 ?_⟩
  · have a := bijOn_toPull F.toMod one g
    have b := (((X.fst Y).bijOn_fromPush E'.toMod g).congr (f₂ := v.hom ∘ (X.fst Y).toPull F) fun m _ => (hv m).symm)
    rw [Set.bijOn_comp_iff a.injOn, a.image_eq] at b
    convert b using 2
    exacts [congrArg ((X.fst Y).pull F.toMod).deg (show (g, j) + (0, -j) = (g, 0) by simp), congrArg E.deg (Prod.fst_add_snd (g, j)).symm]
  · exact (pullBox Y F.toMod).good (g := m • X.pol + 0) (by simpa using regular_push _ r m) h

theorem vanish_of_run {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (T : ClassSpace X R →L[ℝ] B) (g : X.G) (n : ℕ) (y : ClassSpace X R)
    (z : ((1 - twist g) ^ n : ClassSpace X R →L[ℝ] _) y = 0) (h : ∀ j < n, T (twist ((j : ℤ) • g) y) = 0) (j : ℤ) : T (twist (j • g) y) = 0 := by
  induction n generalizing y j with
  | zero => obtain rfl : y = 0 := z; simp
  | succ n ih =>
    have e (j : ℤ) : T (twist (j • g) (y - twist g y)) = T (twist (j • g) y) - T (twist ((j + 1) • g) y) := by simp [add_smul]
    replace ih := ih (y - twist g y) (by rwa [pow_succ] at z) fun j l => by rw [e, h j (by omega), ← Nat.cast_succ, h _ (by omega), sub_self]
    simp only [e, sub_eq_zero] at ih
    exact j.induction_on (h 0 n.succ_pos) (fun j h => (ih j).symm.trans h) fun j h => by rwa [ih, sub_add_cancel]

theorem bijective_system {σ : Type} [Fintype σ] (S : Y.System σ) (ample : Y.Ample S.deg) (good : ∀ j : ℤ, -Fintype.card σ < j → Y.O.Good (j • S.deg))
    (dim : ∀ j : ℤ, -Fintype.card σ < j → j ≤ 0 → Module.finrank k (Y.deg (j • S.deg)) = if j = 0 then 1 else 0) :
    Bijective fun a : Fin (Fintype.card σ) → ClassSpace X R => ∑ j : Fin _, twist (X := X.prod Y) (0, (j : ℤ) • S.deg) (pull (X.fst Y) (a j)) := by
  let S' : (X.prod Y).System σ := ⟨(X.snd Y).deg S.deg, (X.snd Y).ring ∘ S.val, fun i => (X.snd Y).map_mem (S.mem i),
    (X.snd Y).irr_le.trans <| Ideal.radical_le_radical_iff.2 <| (Ideal.map_mono S.irr_le).trans <|
      (Ideal.map_radical_le _).trans_eq (by rw [Ideal.map_span, ← Set.range_comp])⟩
  have deg (j : ℤ) : ((0, j • S.deg) : (X.prod Y).G) = j • S'.deg := (X.snd Y).deg.map_zsmul ..
  let ι (j : ℤ) : ClassSpace X R →L[ℝ] ClassSpace (X.prod Y) R := twist (j • S'.deg) ∘L pull (X.fst Y)
  let π (j : ℤ) : ClassSpace (X.prod Y) R →L[ℝ] ClassSpace X R := push (X.fst Y) ∘L twist (-(j • S'.deg))
  have one (p : 0 < Fintype.card σ) : Module.finrank k (Y.deg 0) = 1 := by have := dim 0 (by omega) le_rfl; rwa [zero_smul] at this
  have same (i : ℕ) (l : i < Fintype.card σ) (x) : π i (ι i x) = x := by
    simpa [π, ι] using push_pull_fst (by simpa using good 0 (by omega)) (one (by omega)) x
  have less (i j : ℕ) (l : i < Fintype.card σ) (l' : j < i) (x) : π i (ι j x) = 0 := by
    have := push_twist_pull_zero (good (-i + j) (by omega)) ((dim _ (by omega) (by omega)).trans (ite_eq_right (by omega))) x
    rwa [deg, add_smul, neg_smul, ← twist_twist] at this
  have key (n) (l : n ≤ Fintype.card σ) : (Injective fun a : Fin n → ClassSpace X R => ∑ j : Fin n, ι j (a j)) ∧
      ∃ T : ClassSpace (X.prod Y) R →L[ℝ] ClassSpace (X.prod Y) R, (∀ j < n, ∀ x, T (ι j x) = 0) ∧ ∀ x, ∃ a : Fin n → ClassSpace X R, ∑ j : Fin n, ι j (a j) = x - T x := by
    induction n with
    | zero => exact ⟨injective_of_subsingleton _, .id .., by simp, by simp⟩
    | succ n ih =>
      obtain ⟨i, T, z, s⟩ := ih (by omega)
      refine ⟨fun a b e => ?_, T ∘L (.id .. - ι n ∘L π n), Nat.forall_lt_succ_right.2 ⟨fun j h x => by simp [less n j l h, z j h], by simp [same n l]⟩, fun x => ?_⟩
      · simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last] at e
        have h : a (.last n) = b (.last n) := by simpa [same n l, less n _ l] using congr(π n $e)
        rw [h, add_left_inj] at e
        exact funext (Fin.lastCases h (congrFun (i e)))
      · obtain ⟨a, e⟩ := s (x - ι n (π n x))
        exact ⟨Fin.snoc a (π n x), by simp [Fin.sum_univ_castSucc, e]; abel⟩
  obtain ⟨i, T, z, s⟩ := key _ le_rfl
  simp only [deg]
  suffices T = 0 from ⟨i, fun x => by simpa [this, ι] using s x⟩
  have koszul := one_sub_twist_system (R := R) S'
  obtain h | h := isEmpty_or_nonempty σ
  · rw [Fintype.card_eq_zero, pow_zero] at koszul; exact eq_of_zero_eq_one koszul.symm ..
  let _ : LinearOrder σ := IsWellOrder.linearOrder WellOrderingRel
  let D (m : ℕ) (a : ℤ) : (X.prod Y).G := (m • X.pol, a • S.deg)
  have hD (m a) (T : Finset σ) : D m a + ∑ i ∈ T, (S'.form i).deg = D m (a + #T) :=
    show (m • X.pol, a • S.deg) + ∑ i ∈ T, (0, S.deg) = (_, _) by simp [add_smul]
  have amp := X.ample_pol.prod ample
  refine ext_twist amp 0 fun E (e : E.IsSheaf) => ?_
  obtain ⟨h, g, hh, r⟩ := id e
  filter_upwards [(range (Fintype.card σ)).eventually_all.2 fun (a : ℕ) _ =>
    eventually_regularFrom hh amp (.inl (X.generated_pol.comap (X.fst Y))) g (D 0 (a - Fintype.card σ))] with n H
  replace H a l := regularFrom_twist.2 (H a (mem_range.2 l) R E r)
  replace e := e.twist (n • (show (X.prod Y).G from (X.pol, S.deg)))
  generalize E.twist _ = F at e H ⊢
  have gd (m) (a : ℤ) (l : -Fintype.card σ ≤ a) : (F.H 0).Good (D m a) := Mod.good_H.2 fun i => by
    have e (b : ℕ) : D m (-Fintype.card σ) + b • S'.deg = D m (-Fintype.card σ + b) :=
      show (m • X.pol + b • 0, _ • S.deg + b • S.deg) = (_, _) by simp [add_smul]
    obtain ⟨b, rfl⟩ := Int.le.dest l
    refine e b ▸ Mod.H_eq_bot_of_box S' (fun b l i => ?_) b i
    rw [e, show D m (-Fintype.card σ + b) = 0 + D 0 (b - Fintype.card σ) + m • (X.fst Y).deg X.pol from
      show (_, _) = (0 + 0 • X.pol + m • X.pol, 0 + _ • S.deg + m • 0) by simp [neg_add_eq_sub], zero_add]
    exact (H b l m).higher i
  rw [(like_H F).cl]
  refine Straight.cl_mem hD (t := 0) (r := 0) T.toLinearMap.ker S'.irr_le (fun t N h => Mod.null_of_ray (g := D 0 t) amp fun n => ?_) (fun E t e g => ?_)
    (Fintype.card σ + 1) ((like_H F).isSheaf e) ⟨fun m a l => gd m a (by omega), fun m a p l => ?_, by simp⟩ (by omega)
  · convert h n (t + n) (by omega) using 2
    exact show (0 • X.pol, t • S.deg) + n • (X.pol, S.deg) = (_, _) by simp [add_smul]
  · obtain ⟨L, u, x, l, e, b, g⟩ := exists_row (one Fintype.card_pos) e g
    refine ⟨L, u, l, ?_, fun _ => b _, fun m a l => g m _ (by simpa [add_smul] using good (a + -t) (by omega))⟩
    rw [e, ← neg_smul, deg]
    exact vanish_of_run T _ _ _ congr($koszul _) (fun j l => z j l x) _
  · obtain big | le := lt_or_ge (Fintype.card σ) p
    · exact fun c hc _ => ⟨0, (map_zero _).trans (hc.eq_zero fun T e => by have := T.card_le_univ; omega).symm⟩
    · exact Mod.koszulExact_of_good S'.irr_le fun T _ => hD m a T ▸ gd m _ (by omega)

end Line

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] {σ : Type} [Finite σ] {n : ℕ}

variable (X R) in
theorem bijective_bundle (e : Nat.card σ = n) : Bijective fun a : Fin n → ClassSpace X R =>
    ∑ j : Fin n, twist (X := X.prod (space k σ)) (0, (j : ℤ)) (pull (X.fst _) (a j)) := by
  obtain ⟨_⟩ := nonempty_fintype σ
  rw [Nat.card_eq_fintype_card] at e
  subst e
  have e := Nat.card_eq_fintype_card (α := σ)
  let S : (space k σ).System σ := ⟨(1 : ℤ), MvPolynomial.X (R := k), MvPolynomial.isWeightedHomogeneous_X k _, le_trans (by
    change ∏ _ : Unit, Ideal.span (MvPolynomial.X (R := k) (σ := σ) '' .univ) ≤ Ideal.span (.range (MvPolynomial.X (R := k))); simp) Ideal.le_radical⟩
  have deg (j : ℤ) : j • S.deg = j := mul_one j
  have good (j : ℤ) (l : -Fintype.card σ < j) : (space k σ).O.Good j := by
    obtain h | h := isEmpty_or_nonempty σ
    · refine (Mod.good_of_null (.of_annihilator (S.irr_le.trans (Ideal.radical_mono (by simp [Set.range_eq_empty]))))).2 (eq_bot_iff.2 ?_)
      refine fun (p : MvPolynomial σ k) hp => MvPolynomial.ext p 0 fun d => not_not.1 fun z => ?_
      have : Finsupp.weight (fun _ => (1 : ℤ)) d = j := hp z
      simp [← this, Subsingleton.elim d 0] at l
    · exact space_good k σ (by omega)
  have := Line.bijective_system (X := X) (R := R) S (ordinary_space k σ).polarises.ample (fun j l => (deg j).symm ▸ good j l) fun j l l' => by
    obtain ⟨r, hr⟩ : ∃ r, Nat.card σ = r + 1 := Nat.exists_eq_add_one.2 (by omega)
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j + r by omega)
    have := (good j l).euler.symm.trans (space_euler k hr j)
    rw [hm, Ring.choose_natCast, Nat.cast_inj] at this
    rw [deg]; refine this.trans ?_
    split_ifs
    exacts [by rw [show m = r by omega, Nat.choose_self], Nat.choose_eq_zero_of_lt (by omega)]
  simpa only [deg] using this

theorem bijective_space (e : Nat.card σ = n) : Bijective fun a : Fin n → ℝ => ∑ j : Fin n, a j • twist (X := space k σ) (R := R) (j : ℤ) 1 := by
  have i : Injective (pull (R := R) ((point k).snd (space k σ))) :=
    LeftInverse.injective (g := pull ((space k σ).toPoint.pair (.id _))) fun x => by rw [pull_pull, Map.snd_pair, pull_id]
  have b : Bijective fun a : ℝ => a • (1 : ClassSpace (point k) R) := bijective_iff_has_inverse.2 ⟨chi, fun _ => by simp, chi_smul_one⟩
  refine Bijective.of_comp_left ?_ i
  convert (bijective_bundle (point k) R e).comp (b.comp_left (α := Fin n)) using 1
  ext a
  simp only [comp_apply, map_sum, map_smul, pull_twist, pull_one]; rfl

end GaussianCohomology.ClassSpace
