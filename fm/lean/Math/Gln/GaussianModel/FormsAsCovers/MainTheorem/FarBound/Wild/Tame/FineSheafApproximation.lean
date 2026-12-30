import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.NearlyRegularComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Rounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.ConeRounding

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational Filter Finset Transport Transport.Frame Robustness.Ranks Robustness.Hodge
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw twAdd)
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Rate.Fast (toSpaces)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {h u a : Deg H} {D : Set (P → ℝ)} {c K : ℝ}

structure Under (h : Deg H) (c : ℝ) (F : Y'.Cx H) (E : Y.Cx H) : Prop where
  size : size h F ≤ c * size h E
  thin ⦃θ : ℝ⦄ ⦃v g : Deg H⦄ : θ ∈ Set.Icc 0 1 → IsConvex v.1 → IsAmple (Y.all.rich H) (g - v) → Dom (Y.all.rich H) (θ • h) g →
    thin (injective Y' H) h v F ≤ c * (thin (injective Y H) h g E + θ * Transport.size h E)

theorem small_mono (s : AreSmall Y D (c • h)) (nef : h ∈ (Y.all.rich H).nef) (l : c ≤ K) : AreSmall Y D (K • h) :=
  fun Z m => (s Z m).imp_right (.imp fun _ => .imp_right (·.of_le nef l))

theorem dom_nsmul (nef : h ∈ (Y.all.rich H).nef) (n : ℕ) : Dom (Y.all.rich H) ((n : ℝ) • h) (n • h) := (Dom.refl (nsmul_mem nef n)).congr (by module) rfl

variable (Y) in
abbrev equation (g : Deg H) : Axes.Form (Y.all.deg H) := ⟨g, _, Tests.Filtration.of_mem g 1, (Subring.mem_center_iff.1 (Y.all.cen g 1).2 · |>.symm)⟩

theorem seen_of_kills [NeZero d] {z σ} {E : Y.Cx H} (f : IsSharp (Y.all.rich H) h c z σ) (fin : D.Finite) (s : AreSmall Y D (tiny d c • h))
    (b : σ.Between (-(2 * Real.pi / 3)) (Real.pi / 6) E) (e : ∀ g : Deg H, g.1 ∈ D → Shear.sec (Y.all.cen g 1) g E = 0) :
    Seen (Y.all.rich H) σ (defects Y H ∅) (tiny d c • h) ((2 * tiny d c) • h) E → Seen (Y.all.rich H) σ (defects Y H D) (tiny d c • h) ((2 * tiny d c) • h) E := fun ⟨x, l⟩ => by
  obtain ⟨p, q, -⟩ := tiny_spec (d := d) f.one_le
  choose! y k using fun g m => seen_of_sec (k := tiny d c • h) f p q (s.dom m) b (e g m)
  obtain ⟨w, le⟩ := ((fin.preimage Subtype.val_injective.injOn).image y).bddAbove
  refine ⟨max x w, ?_⟩
  rintro ε p L _ (rfl | ⟨g, m, rfl⟩) a i
  exacts [(l ε p L _ (.inl rfl) a i).trans (by gcongr; simp), (k g m ε p L _ rfl a i).trans (by gcongr; exact le_max_of_le_right (le ⟨g, m, rfl⟩))]

theorem exists_toCoh (E : Y.Sheaf H) (fin u) : ∃ f : (toSpaces.obj ⟨E.M, fin⟩).twist u ⟶ coh 0 ((tw _ _ u).obj E.cx),
    ∀ a, IsConvex (a + u).1 → IsIso (f.app a) ∧ irreg ((tw _ _ u).obj E.cx) a = 0 := by
  let e := HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 E.M
  let L : Rounding (Y.all.axes H) {a | IsConvex a.1} E.M := ⟨(HomologicalComplex.single _ (.up ℤ) 0).obj E.M, E.cx.2, E.regular,
    fun a _ j n => (GrMod.eval _ _ a).map_isZero (HomologicalComplex.isZero_single_obj_homology _ _ _ _ n), e.hom, fun a _ => ((GrMod.eval _ _ a).mapIso e).isIso_hom⟩
  let g := (GrMod.mapCoefficientsFunctor _ (toQuot _)).map e.inv ≫ toCoh L
  obtain ⟨i⟩ := Rate.Fast.rows_tw 0 u E.cx
  let f : toSpaces.obj ⟨E.M, fin⟩ ⟶ coh 0 E.cx := ⟨fun a => ObjectProperty.homMk (g.app a), fun a b s => ObjectProperty.hom_ext _ (g.comm a b s)⟩
  refine ⟨(⟨fun a => f.app (a + u), fun a b s => f.comm (a + u) (b + u) s⟩ : (toSpaces.obj ⟨E.M, fin⟩).twist u ⟶ (coh 0 E.cx).twist u) ≫ i.inv, fun a m => ⟨?_, ?_⟩⟩
  · exact (ObjectProperty.isoMk (X := (toSpaces.obj ⟨E.M, fin⟩).obj (a + u)) (Y := (coh 0 E.cx).obj (a + u)) _
      ((GrMod.eval _ _ (a + u) ⋙ toQuot _).mapIso e.symm ≪≫ @asIso _ _ _ _ _ (Rate.Roof.isIso_toRows (L.saturated _ m) 0)) ≪≫ (GrMod.eval _ _ a).mapIso i.symm).isIso_hom
  exact irreg_tw.trans (sub_eq_zero.2 ((L.row_eq m).trans (L.len_eq m).symm))

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔹 : Axes 𝒜 d} [Ring R]
  [BigLength R] (A : Language.Rich 𝔹) (𝔸 : Axes 𝒜 d) (M : GrMod 𝒜 (Spaces R)) (K N : ℕ)

def Serves (η : ℝ) (a : G) : Prop := a ∈ A.nef ∧ K • 𝔸.h - a ∈ A.nef ∧ ∀ n ≤ N, koszulHomologyLength₃ 𝔸 M (𝔸.h + n • 𝔸.h) ≤ η ∧ koszulHomologyLength₃ 𝔸 M (a + n • 𝔸.h) ≤ η

def Tracks (Q : 𝔹.Mod R) : Prop := ∀ ⦃η a⦄, Serves A 𝔸 M K N η a → |len ((coh 0 Q).obj a) - len (M.obj a)| + irreg Q a ≤ N * η ∧
  ∀ b s, Serves A 𝔸 M K N η b → miss (coh 0 Q) a b s ≤ miss M a b s + 2 * (N * η)

end

variable (d) in
theorem exists_tracks [NeZero d] (C x : ℝ) (K : ℕ) : ∃ o ≥ 2, ∃ N : ℕ, x ≤ N ∧ ∀ (i : Case d) (_ : Rate.Moves i.𝒜 .univ) {U D} {𝔸 : Axes i.𝒜 d} {z σ}, IsSharp i.A 𝔸.h C z σ →
    Kind.Small ⟨U, D, ∅⟩ i.A ((N : ℝ)⁻¹ • 𝔸.h) → ∀ {F : i.𝔸.Mod i.c.R} {Γ M} (j : Γ ⟶ coh 0 F) (p : Γ ⟶ M), Epi p → Kind.Has ⟨U, ∅, ∅⟩ 𝔸.h F →
    (∀ a ∈ i.A.nef, IsIso (j.app a) ∧ irreg F a = 0) → (∀ y ∈ D, ∀ a, M.act a (a + y.g) y.x = 0) → ∃ Q, Kind.Has ⟨U, D, ∅⟩ 𝔸.h Q ∧
      IsPart σ ((tw _ _ (o • 𝔸.h)).obj F) ((tw _ _ (o • 𝔸.h)).obj Q) ∧ Below i.A 𝔸.h N 1 Q F ∧ Tracks i.A 𝔸 M K N Q := by
  obtain ⟨o, two, round⟩ := exists_round d C K
  obtain ⟨N, round, big, N0⟩ := (round.and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop x).and (eventually_gt_atTop 0))).exists
  refine ⟨o, two, N + steps d + N * flawCostConstant d (d + 1), big.trans (by gcongr; omega), fun i moves U D 𝔸 z σ f small F Γ M j p _ has iso kill => ?_⟩
  have am := f.ample
  have same (a) (m : a ∈ i.A.nef) : IsIso ((pushout.inl p j).app a) :=
    @IsPushout.isIso_inl_of_isIso _ _ _ _ _ _ _ _ _ _ ((IsPushout.of_hasPushout p j).map (GrMod.eval _ _ a)) (iso a m).1
  have zero (a) (m : a ∈ i.A.nef) : isoError ((pushout.inl p j).app a) = 0 := by
    have := same a m
    linarith [isoError_eq ((pushout.inl p j).app a), rank_of_mono ((pushout.inl p j).app a), rank_of_epi ((pushout.inl p j).app a)]
  obtain ⟨Q, q, part⟩ := round ⟨i, moves, _, am, U, D, ∅⟩ f (small.mono am.nef (by gcongr; omega)) am.axes rfl (pushout.inr p j) has
    (fun a m => (iso a (by simpa using add_mem m.1 am.nef)).2) fun n _ => ⟨nofun, fun y m => have := same _ (nsmul_mem am.nef n)
      (congrArg _ (zero_of_epi_comp ((pushout.inl p j).app _) (by rw [← GrMod.Hom.comm, kill _ m, zero_comp]))).trans comp_zero⟩
  refine ⟨Q, q.has, part, q.below.mono (by gcongr; omega), fun η => ?_⟩
  obtain ⟨Z, r, v, -, near⟩ := q.near
  have key {a} (s : Serves i.A 𝔸 M K (N + steps d + N * flawCostConstant d (d + 1)) η a) :
      isoError (r.app a) + isoError (v.app a) + irreg Q a ≤ (N + steps d + N * flawCostConstant d (d + 1) : ℕ) * η := by
    have η0 := koszulHomologyLength_nonneg₂.trans (s.2.2 0 (by simp)).1
    have ray {c k} (m : c ∈ i.A.nef) (le : ∀ i ≤ steps d, koszulHomologyLength₃ 𝔸 M (c + (k + i) • 𝔸.h) ≤ η) : koszulHomologyLength₃ am.axes (pushout p j) (c + k • 𝔸.h) ≤ flawCostConstant d (d + 1) * η ∧
        len ((pushout p j).obj (c + k • 𝔸.h)) ≤ rank ((pushout.inr p j).app (c + k • 𝔸.h)) + flawCostConstant d (d + 1) * η := by
      refine ⟨koszulDefect_change_axes (𝔸 := 𝔸) (g := 0) (s := 1) (fun w mem => by rw [one_mul]; exact mem_span (𝔸' := am.axes) (A := i.A) am.nef (by simp) mem) fun x _ y _ => ⟨?_, ?_⟩,
        (rank_of_epi _).ge.trans (le_add_of_nonneg_right (by positivity))⟩
      · rw [IsAmple.axes_h, add_assoc, add_assoc, ← add_nsmul, ← add_nsmul]
        grw [(defect_le_add_of_isoError_le (pushout.inl p j) fun _ _ => (zero _ (add_mem (add_mem m (nsmul_mem am.nef _)) (nsmul_mem am.nef _))).le).2, le _ (by unfold steps; omega)]; simp
      · rw [add_zero]; simpa [GrMod.act_one, isoError_eq, two_mul]
    refine (near a s.1 s.2.1 (iso a s.1).2 _ fun k _ => List.forall_mem_cons.2 ⟨succ_nsmul' 𝔸.h k ▸ ray am.nef fun _ _ => (s.2.2 _ (by omega)).1,
      List.forall_mem_singleton.2 (ray s.1 fun _ _ => (s.2.2 _ (by omega)).2)⟩).trans ?_
    rw [← mul_assoc]; gcongr; norm_cast; omega
  refine fun a s => ⟨le_sub_iff_add_le.1 (abs_le.2 ?_), fun b x t => ?_⟩
  · constructor <;> linarith [key s, zero a s.1, abs_le.1 (len_near r a), abs_le.1 (len_near v a), abs_le.1 (len_near (pushout.inl p j) a)]
  linarith [key s, key t, zero a s.1, zero b t.1, irreg_nonneg Q a, irreg_nonneg Q b,
    abs_le.1 (miss_near r a b x), abs_le.1 (miss_near v a b x), abs_le.1 (miss_near (pushout.inl p j) a b x)]

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_sheaves [NeZero d] (K : ℕ) : ∃ N > 0, ∀ L n : ℕ, ∃ c ≥ 1, ∃ (I : Type) (_ : Fintype I) (w : I → ℝ),
    ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃H : (convex P).Convex⦄ ⦃𝔸 : Axes (Y.all.deg H) d⦄ ⦃u : Deg H⦄ ⦃D : Set _⦄ ⦃M⦄ (E : Y.Sheaf H) (fin)
      (p : (toSpaces.obj ⟨E.M, fin⟩).twist u ⟶ M), Epi p → X.IsBig H → IsAmple (Y.all.rich H) 𝔸.h → IsConvex u.1 → D.Finite → AreSmall Y D (((N : ℕ) : ℝ)⁻¹ • 𝔸.h) →
      (∀ z : Deg H, z.1 ∈ D → ∀ a, M.act a (a + z) (Y.all.of z 1) = 0) → ∃ (Q : Y.Cx H) (F : I → Y.flat.Cx H),
      (∀ i, IsFine D ((L : ℝ) • 𝔸.h) (F i) ∧ Under 𝔸.h c (F i) Q) ∧ (∀ a, ∑ i, w i * (F i).obj.chi (a + n • 𝔸.h) = Q.obj.chi a) ∧
      Below (Y.all.rich H) 𝔸.h N 1 Q ((tw _ _ u).obj E.cx) ∧ Tracks (Y.all.rich H) 𝔸 M K N Q := by
  obtain ⟨C, z, one, sum, all⟩ := exists_sharp d
  obtain ⟨o, two, N, big, round⟩ := exists_tracks d C (tiny d C)⁻¹ K
  refine ⟨N, mod_cast (inv_pos.2 (tiny_spec one).1).trans_le big, fun L n => ?_⟩
  obtain ⟨c, I, _, w, traces⟩ := Long.exists_traces d (L + (n + o : ℕ)) one sum all
  have := cost_twist_constant_pos d (n + o : ℕ); have := cost_twist_constant_pos d o
  refine ⟨max (cost d (n + o : ℕ) * |c| * cost d o) 1, le_max_right .., I, ‹_›, w, fun P _ X Y H 𝔸 u D M E fin p _ large am nef few small kill => ?_⟩
  obtain ⟨σ, f⟩ : ∃ σ : Stability (Y.Cx H), IsSharp (Y.all.rich H) 𝔸.h C z σ := all ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ _ am
  have tiny := small_mono small am.nef (inv_le_of_inv_le₀ (tiny_spec one).1 big)
  obtain ⟨j, iso⟩ := exists_toCoh E fin u
  obtain ⟨Q, has, part, tracks⟩ : ∃ Q : Y.Cx H, Kind.Has ⟨injective Y H, equation Y '' {g | g.1 ∈ D}, ∅⟩ 𝔸.h Q ∧
      IsPart σ ((tw _ _ (o • 𝔸.h)).obj ((tw _ _ u).obj E.cx)) ((tw _ _ (o • 𝔸.h)).obj Q) ∧ _ :=
    round ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ (moves Y H) (U := injective Y H) (D := equation Y '' {g | g.1 ∈ D}) f ⟨Set.forall_mem_image.2 fun _ => small.dom, nofun⟩ j p ‹_›
      ⟨(isThick_iff am).1 (isFine_sheaf (D := ∅) (h := u) E nofun (sub_self u ▸ (Y.all.rich H).nef.zero_mem)).thick, nofun, nofun⟩ (fun a m => iso a (Divisors.add_mem m nef))
      (Set.forall_mem_image.2 kill)
  have seen := seen_of_fine ((isFine_sheaf (D := ∅) (h := 𝔸.h) (v := u + o • 𝔸.h) E nofun (show _ - 𝔸.h ∈ (Y.all.rich H).nef by
    convert (Y.all.rich H).nef.add_mem (x := u) nef (nsmul_mem am.nef (o - 1)) using 1; rw [sub_nsmul _ (by omega)]; module)).of_iso (twAdd rfl _).symm) f nofun
  obtain ⟨κ0, κ1, -⟩ := tiny_spec (d := d) one
  obtain ⟨y, seen⟩ := seen_of_kills f few tiny part.2 (fun g m => ObjectProperty.hom_ext _ <| (Grand.GradedComplexes.kills_id (y := equation Y g)).1 <|
    Tests.Mods.kills_twist_obj.2 (Grand.GradedComplexes.kills_id.2 congr($(has.kill _ ⟨g, m, rfl⟩).hom))) (seen.made f (AreSmall.isDefect nofun (am.smul κ0).nef) κ0.le κ1 part.1)
  obtain ⟨F, fine, chi⟩ := traces (γ := 1) large f tiny (by
    refine ⟨y, fun ε p L δ m => seen ε p L δ (m.imp_left fun e => e.trans (funext fun M => congrArg offField ?_))⟩
    simp only [Long.turn, show MulSemiringAction.toRingHom (Equiv.Perm GaussianFoundations.Site) Y.C 1 = .id _ from RingHom.ext (one_smul _)]; rfl) part.2
    (((isThick_iff am).2 has.1).twist _)
  have dom := dom_nsmul am.nef o; have back := (dom_nsmul (Y := Y.flat) am.nef (n + o)).neg; have := size_nonneg 𝔸.h Q; have := size_nonneg 𝔸.h ((tw _ _ (o • 𝔸.h)).obj Q)
  refine ⟨Q, fun i => (tw _ _ (-((n + o) • 𝔸.h))).obj (F i), fun i => ⟨.twisted (add_smul (L : ℝ) _ 𝔸.h ▸ (fine i).1) back, ?_, fun θ v g m cv ⟨δ, p, l⟩ k => ?_⟩, fun a => ?_,
    tracks⟩
  · grw [size_tw (A := Y.flat.all.rich H) am.nef back, (fine i).2.small, ← le_max_left]; nth_grw 1 [le_abs_self c]; grw [size_tw am.nef dom]; linarith
  · have := thin_nonneg (injective Y H) 𝔸.h g Q; have := thin_nonneg (injective Y H) 𝔸.h g ((tw _ _ (o • 𝔸.h)).obj Q); have := m.1
    grw [thin_tw (A := Y.flat.all.rich H) am.nef back, (fine i).2.thin m p cv (by rwa [← sub_sub]) k, ← le_max_left]
    nth_grw 1 [le_abs_self c]; grw [size_tw am.nef dom, thin_tw am.nef dom]; linarith
  · simpa [chi_shift, show a + n • 𝔸.h + -((n + o) • 𝔸.h) = a - o • 𝔸.h by module] using (congrFun chi (a - o • 𝔸.h)).symm

end FormsAsCovers.Summit.Far.Tame
