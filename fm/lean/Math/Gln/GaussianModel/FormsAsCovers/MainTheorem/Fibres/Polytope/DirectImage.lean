import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Polytope
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Finset FormsAsCovers.Summit.Transport
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Summit.Transport.Frame (rowModuleFunctor rowsOf points pointsIso)
open Grand.Limit (Divisors IsConvex)

section
variable {G B S G' B' S' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r r' : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'}
  {R : Type} [Ring R] [BigLength R]

theorem exists_direct [Module ℝ G'] {A : Rich 𝔸'} {h} (am : IsAmple A h) (f : Grand.AxesMap 𝔸' 𝔸) (E : 𝔸.Mod R) :
    ∃ F : 𝔸'.Mod R, (∀ a, F.obj.hl a = E.obj.hl (f.deg a)) ∧ ∀ j, Nonempty (coh j F ≅ (coh j E).restrict f.deg f.ring f.mem) := by
  obtain ⟨K, u, h, s, s'⟩ := f.exists_local E.obj.cx
  have : IsIso ((𝔸.Q R).map u) := (isIso_Q_iff _).2 fun j => (h j).imp negligible_of_torsion negligible_of_torsion
  have i := E.obj.complexIso ≪≫ asIso ((𝔸.Q R).map u)
  have rows (a) : ((𝔸'.Q R).obj ((f.restrictComplex₂ R).obj K)).hl a = E.obj.hl (f.deg a) := funext fun j => by rw [cohomologyLength_congr₂ i, cohomologyLength_of_saturated₂ (s _), cohomologyLength_of_saturated₂ (s' _)]; rfl
  refine ⟨⟨_, isFin_of_range am fun a _ => rows a ▸ esum_cohomologyLength_lt_top E.2 _⟩, rows, fun j => ?_⟩
  have e₁ := (Transport.rowsIso s' j).symm
  have e₂ := (K.sc j).mapHomologyIso (f.res R)
  have e₃ := Transport.rowsIso s j ≪≫ Functor.mapIso _ i.symm
  refine ⟨Axes.Hom.isoMk' (fun a => ObjectProperty.isoMk _ ((GrMod.eval 𝒜' _ a).mapIso e₁ ≪≫ (GenericFibreTheory.Rational.toQuot R).mapIso ((GrMod.eval 𝒜' _ a).mapIso e₂) ≪≫
    (GrMod.eval 𝒜 _ (f.deg a)).mapIso e₃)) fun a b x m => ObjectProperty.hom_ext _ ?_⟩
  have c := e₂.hom.comm a b x
  erw [GrMod.restrict_act _ _ f.mem _ m] at c ⊢
  replace c := (GenericFibreTheory.Rational.toQuot R).congr_map c
  rw [Functor.map_comp, Functor.map_comp] at c
  first
  | exact (CommSq.vert_comp ⟨e₁.hom.comm a b x⟩ (.vert_comp ⟨c⟩ ⟨e₃.hom.comm ..⟩)).w
  | exact (CommSq.horiz_comp ⟨(e₁.hom.comm a b x).symm⟩ (.horiz_comp ⟨c.symm⟩ ⟨(e₃.hom.comm ..).symm⟩)).w

theorem isoError_iso {M N : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)} (e : M ≅ N) (a b x) : isoError (M.act a b x) = isoError (N.act a b x) := by
  have i (a) : IsIso (e.hom.app a) := ((GrMod.eval 𝒜 _ a).mapIso e).isIso_hom
  have := congrArg rank (e.hom.comm a b x)
  rw [rank_comp_mono, rank_epi_comp] at this
  rw [isoError_eq, isoError_eq, this, len_congr (asIso (e.hom.app a)), len_congr (asIso (e.hom.app b))]

end

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {pull : (P → ℝ) → P' → ℝ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {H : (convex P).Convex}
  {H' : (convex P').Convex} {h : Deg H} {h' : Deg H'} {t : Test H} {κ B ε : ℝ}

set_option maxHeartbeats 800000 in
theorem IsSlim.exists_image {Y : X'.Over} {E : Y.Cx H'} {ω} (slim : IsSlim h' κ ω E) (rate : κ ∈ Set.Ioc 0 1) (fine : IsFine ∅ h' E) (f : X.Hom X' pull)
    (dom : pull H.1 ∈ Deg H') (am : IsAmple (X.self.all.rich H) h) (le : IsConvex (h'.1 - pull h.1)) : ∃ F : (f.under Y).Cx H, F.obj.chi = E.obj.chi ∘ f.isPull.deg dom ∧
      IsFine ∅ h F ∧ Transport.size h F ≤ (d + 1) * cost d' d * Transport.size h' E ∧ IsSlim h κ ((2 + cost d 1) * 2 * ((d + 1) * cost d' d * ((1 + cost d' 1) * ω))) F := by
  have c₁ := cost_twist_constant_pos d' d; have c₂ := cost_twist_constant_pos d 1; have c₃ := cost_twist_constant_pos d' 1
  replace am : IsAmple ((f.under Y).all.rich H) h := am
  let φ := (f.same Y).map dom
  obtain ⟨F, rows, iso⟩ : ∃ F : (f.under Y).Cx H, (∀ a, F.obj.hl a = E.obj.hl (f.isPull.deg dom a)) ∧ _ := exists_direct am ((f.same Y).isProper dom).axes E
  have up {a} (k : Dom ((f.under Y).all.rich H) h a) : Dom (Y.all.rich H') h' (f.isPull.deg dom a) :=
    .mono (h := f.isPull.deg dom h) ⟨by rw [← map_add]; exact f.isPull.convex k.1, by rw [← map_sub]; exact f.isPull.convex k.2⟩ (by exact le)
  have self := up (.refl am.nef); have ω0 := slim.nonneg
  have near {n} (m : n ∈ range (d + 1)) : Dom (Y.all.rich H') ((d : ℝ) • h') (f.isPull.deg dom (n • h)) :=
    ((self.smul n.cast_nonneg).of_le self.nef (Nat.cast_le.2 (mem_range_succ_iff.1 m))).congr rfl (by rw [map_nsmul, Nat.cast_smul_eq_nsmul])
  have small : Transport.size h F ≤ (d + 1) * cost d' d * Transport.size h' E := (size_eq_sum ..).trans_le <| (sum_le_card_nsmul _ _ _ fun n m =>
    (congrArg (fun x => (finiteSupportSum x).toReal) (rows _)).trans_le (row_le self.nef (near m) E)).trans_eq (by simp [mul_assoc])
  have tame := isSlim_of (K := 2) (m := (d + 1) * cost d' d * ((1 + cost d' 1) * ω)) (E := F) am.nef rate one_le_two
    (by grw [small, slim.size]; gcongr; exact le_mul_of_one_le_left ω0 (by linarith)) fun x ⟨p, l⟩ => thin_le_of (by positivity) fun y ⟨g, s, m, unit, e⟩ mem => by
      have bound : loss h' (f.isPull.deg dom ((x / 2) • h)) (φ.alg y) E ≤ (1 + cost d' 1) * (ω * x ^ κ) := by
        grw [loss_le_thin (U := injective Y H') (g := f.isPull.deg dom ((x / 2) • h)) ⟨_, _, φ.mem m, unit.map _, e ▸ (φ.alg_of m).symm⟩ (φ.alg_mem _ _ mem),
          thin_le_at self.nef (x := x / 2) (map_smul (f.isPull.deg dom) (x / 2) h ▸ self.smul (by positivity)) (by linarith), slim.thin ⟨by positivity, by linarith⟩,
          Real.rpow_le_rpow (by positivity) (half_le_self p.le) rate.1.le]
      rw [loss_eq_sum]
      refine (sum_le_card_nsmul _ _ (cost d' d * ((1 + cost d' 1) * (ω * x ^ κ))) fun n k => ?_).trans_eq (by simp [mul_assoc])
      grw [← bound, ← loss_tw self.nef (near k), loss_eq, ← IsSize.le_total (isSize_lossAt ..), lossAt_tw, zero_add, ← map_add, add_comm (_ • h) (n • h)]
      refine ((hasSum_lossAt ..).unique ((hasSum_lossAt ..).congr_fun fun j => ?_)).le
      exact (isoError_iso (iso j).some ..).trans (congrArg isoError (GrMod.restrict_act _ _ _ _ (by simpa using mem)))
  have lies : Transport.IsOver (Y := f.under Y) ∅ {g | Dom ((f.under Y).all.rich H) h g} (coh 0 F) := by
    refine ⟨⟨rowsOf F, ⟨fun _ => (pointsIso _).inv.app _, fun _ _ _ => (pointsIso _).inv.naturality _⟩, fun a k => ⟨((pointsIso _).app _).isIso_inv.epi_of_iso, ?_⟩⟩, nofun⟩
    have e := (rowModuleFunctor _ _).mapIso (iso 0).some
    have : IsIso (e.hom.app a) := ((GrMod.eval _ _ a).mapIso e).isIso_hom
    refine Model.Over.IsOver.sub ?_ e.hom ((Rate.elen_kernel_eq_Rk _).symm.trans (elength_zero (isZero_kernel_of_mono _)))
    refine (fine.lies.rows (up k)).imp fun n ⟨ι, null, act⟩ => ⟨ι, null, fun c v => .trans (congrArg (fun u => ι ((points _).map (InducedCategory.Hom.hom u) v)) ?_) (act c v)⟩
    exact (GrMod.restrict_act φ.deg φ.alg φ.alg_mem (coh 0 E) (Tests.Filtration.of_mem (F := (f.under Y).all) (a - a) _)).trans
      (congrArg _ ((φ.alg_of (Model.Over.const_mem_sub c a)).trans (congrArg₂ Y.all.of (map_sub ..) ((f.same Y).ring_const c))))
  exact ⟨F, funext fun a => by simp only [Function.comp_apply, Large.chi, rows],
    ⟨fun a k j n => (congrFun (rows a) j).trans (fine.regular (up k) j n), tame.thick am rate.1, lies⟩, small, tame⟩

theorem Tamed.push (b : Tamed X t ∅ h κ B ε) (f : X.Hom X' pull) (dom : pull H.1 ∈ Deg H') (am : IsAmple (X.self.all.rich H) h) (le : IsConvex (h'.1 - pull h.1)) :
    Tamed X' (t ∘ₗ .funLeft ℝ ℝ (f.isPull.deg dom)) ∅ h' κ ((d + 1) * cost d' d * B) ((2 + cost d 1) * 2 * ((d + 1) * cost d' d * (1 + cost d' 1)) * ε) := by
  obtain ⟨B0, ε0⟩ := b.nonneg
  have c₁ := cost_twist_constant_pos d' d; have c₂ := cost_twist_constant_pos d 1; have c₃ := cost_twist_constant_pos d' 1
  refine ⟨b.mem, ⟨by positivity, by positivity⟩, fun Y E ω fine slim => ?_⟩
  obtain ⟨F, rows, fine, small, tame⟩ := slim.exists_image b.mem fine f dom am le
  have key := b.le fine tame
  grw [small, value, rows] at key
  exact key.trans_eq (by ring)

end FormsAsCovers.Summit.Fibres.Polytope
