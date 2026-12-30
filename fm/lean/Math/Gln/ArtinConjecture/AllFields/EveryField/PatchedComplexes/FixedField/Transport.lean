import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stage
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open _root_.ArtinAllFields.Cx Function Filter
open ArtinSoluble hiding eps
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p}

namespace FieldType₂
variable (K L : IntermediateField ℚ Qb) [NumberField K] [NumberField L]
theorem under_surjective : Surjective (under K) := C.Zeta.ArtinReciprocity.place_surjective₂ K
def ideleTransport : (Af (FieldType₂ K))ˣ →* (Af (FieldType₂ L))ˣ := if h : L = K then by subst h; exact .id _ else 1
def placeTransport₂ (w : Pl (FieldType₂ K)) : Pl (FieldType₂ L) := under L (surjInv (under_surjective K) w)
@[simp] theorem idl_self_eq_id : ideleTransport K K = .id _ := dif_pos rfl
@[simp] theorem plc_self_eq_id : placeTransport₂ K K = id := funext (surjInv_eq _)
theorem under_wild (P) : under K P ∈ wild p _ ↔ P.char = p := StageFunctoriality.place_mem_wild_iff K P

theorem exists_weil (P) (a : (Af (FieldType₂ K))ˣ) : ∃ g, IsWeil P g (part {under K P} a) :=
  let ⟨w, e⟩ := Z.PadicHeckeCharacter.recip_surj (K := K) (v := P) (Lc.evU (under K P) (part {under K P} a))
  ⟨_, by rw [part_part, Set.inter_self], w, rfl, congrArg Units.val e.symm⟩
end FieldType₂

namespace FixedFieldPlaces
inductive Same {K : Type} [Field K] [NumberField K] : ∀ {L : Type} [Field L] [NumberField L], ((Af K)ˣ →* (Af L)ˣ) → ((Af L)ˣ →* (Af K)ˣ) → (Pl K → Pl L) → Prop
  | refl : Same (.id _) (.id _) id

namespace Same
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {f f'} {g : Pl K → Pl L} (h : Same f f' g)
include h
theorem left (a) : f' (f a) = a := by cases h; rfl
theorem right (a) : f (f' a) = a := by cases h; rfl
theorem bij : Bijective g := by cases h; exact bijective_id
theorem map_part (V a) : f (part V a) = part (g '' V) (f a) := by cases h; simp
theorem isSUnit_image_iff (V a) : IsSUnit (g '' V) (f a) ↔ IsSUnit V a := by cases h; simp
theorem map_unif (w) : f (unif w) = unif (g w) := by cases h; rfl
theorem map_princ (u) : ∃ u', f (princ u) = princ u' := by cases h; exact ⟨u, rfl⟩
theorem map_princ' (u) : ∃ u', f' (princ u) = princ u' := by cases h; exact ⟨u, rfl⟩
theorem map_eps (a) : eps p .univ ℤ_[p] (f a) = eps p .univ ℤ_[p] a := by cases h; rfl
theorem classFn {Y : Type} (V) (χ : _ → Y) : IsClassFn (g '' V) χ ↔ IsClassFn V (χ ∘ f) := by cases h; simp
theorem pow (n : ℕ) (a) : (∃ y, y ^ n = f a) ↔ ∃ y, y ^ n = a := by cases h; rfl
theorem back (C : ∀ (L : Type) [Field L] [NumberField L], Prop) (c : C L) : C K := by cases h; exact c
omit [Fact p.Prime] in
theorem valid {w a b} (v : Gen.Valid p ⟨g w, a, b⟩) : Gen.Valid p ⟨w, f' a, f' b⟩ := by cases h; exact v
omit [Fact p.Prime] in
theorem mem_wild (w) : g w ∈ wild p L ↔ w ∈ wild p K := by cases h; rfl
end Same

section
variable (F : Fld E) (K : IntermediateField ℚ Qb) [NumberField K] (m : ℕ)
def up : (Af (FieldType₂ K))ˣ →* (Af (F.StageField m))ˣ := FieldType₂.ideleTransport K (F.field m)
def down : (Af (F.StageField m))ˣ →* (Af (FieldType₂ K))ˣ := FieldType₂.ideleTransport (F.field m) K
def placeToStage : Pl (FieldType₂ K) → Pl (F.StageField m) := FieldType₂.placeTransport₂ K (F.field m)

theorem mem_side (P) : F.under m P ∈ (F.side m).P ↔ Place.ofQ p P ∈ E.P := by
  obtain ⟨z, hz, h⟩ := StageFunctoriality.mem_P E F.odd
  refine (and_congr (StageFunctoriality.place_mem_wild_iff (F.field m) _) ?_).trans ((h fun _ => P).trans eventually_const).symm
  rw [show z = NumberField.RingOfIntegers.mapRingHom (F.toAlgebraicClosure m) ((F.exists_root m).choose - 1) from
    NumberField.RingOfIntegers.ext (hz.trans (congrArg (· - 1) (F.exists_root m).choose_spec.1.symm))]
  rfl

variable {F K m} (e : F.field m = K)
include e

theorem same : Same (up F K m) (down F K m) (placeToStage F K m) := by
  have (L : IntermediateField ℚ Qb) [NumberField L] (e : L = K) : Same (FieldType₂.ideleTransport K L) (FieldType₂.ideleTransport L K) (FieldType₂.placeTransport₂ K L) := by
    subst e; rw [FieldType₂.idl_self_eq_id, FieldType₂.plc_self_eq_id]; exact .refl
  exact this _ e

theorem placeToStage_under (P) : placeToStage F K m (FieldType₂.under K P) = F.under m P := by
  have (L : IntermediateField ℚ Qb) [NumberField L] (e : L = K) : FieldType₂.placeTransport₂ K L (FieldType₂.under K P) = FieldType₂.under L P := by subst e; rw [FieldType₂.plc_self_eq_id, id]
  exact this _ e

theorem sym_up {P g a} (h : IsWeil P g a) : StageFunctoriality.Sym P (up F K m a) g := by
  have (L : IntermediateField ℚ Qb) [NumberField L] (e : L = K) : IsWeil P g (FieldType₂.ideleTransport K L a) := by subst e; rwa [FieldType₂.idl_self_eq_id]
  obtain ⟨w, a, b⟩ := (this _ e).2
  exact ⟨w, a, Units.ext b.symm⟩

theorem exists_side : ∃ X : Side p (FieldType₂ K), HEq (F.side m) X ∧ ∀ P, FieldType₂.under K P ∈ X.P ↔ Place.ofQ p P ∈ E.P := by
  subst e; exact ⟨F.side m, .rfl, mem_side F m⟩
end

variable {F : Fld E} (D : Num F) (S : F.Lev)

theorem ae : ∀ᶠ m in NatHyperfilter, F.field m = D.fld := F.field_const D.eq
theorem ae_same : ∀ᶠ m in NatHyperfilter, Same (up F D.fld m) (down F D.fld m) (placeToStage F D.fld m) := (ae D).mono fun _ => same

theorem side_heq {m} (e : F.field m = D.fld) : HEq (F.side m) D.X := by
  obtain ⟨X, a, b⟩ := exists_side e
  have (Y : Side p D.K) (e : X.P = Y.P) : X = Y := by cases X; cases Y; congr
  rwa [← this D.X (Set.ext ((FieldType₂.under_surjective _).forall.2 fun P => (b P).trans (D.mem_P P).symm))]

theorem eventually_placeToStage_pl_eq_st (v) : ∀ᶠ m in NatHyperfilter, placeToStage F D.fld m (D.pl v m) = v.st m := by
  filter_upwards [ae D, D.gen_seq v.seq] with m e h
  rw [StageFunctoriality.prime_seq] at h
  rw [Num.pl, h, placeToStage_under e]; rfl

theorem placeToStage_lev : ∀ᶠ m in NatHyperfilter, placeToStage F D.fld m '' D.lev S m = S.st m := by
  filter_upwards [S.bijOn_st, S.primes.eventually_all.2 fun v _ => eventually_placeToStage_pl_eq_st D v] with m a b
  rw [← a.image_eq, Num.lev, Set.image_image]; exact Set.image_congr b

theorem injOn : ∀ᶠ m in NatHyperfilter, Set.InjOn (D.pl · m) S.primes := by
  filter_upwards [S.bijOn_st, S.primes.eventually_all.2 fun v _ => eventually_placeToStage_pl_eq_st D v] with m a b u hu v hv e
  exact a.injOn hu hv ((b u hu).symm.trans ((congrArg _ e).trans (b v hv)))

theorem lim_congr {a b : ℕ → (Af D.K)ˣ} (h : ∀ᶠ m in NatHyperfilter, part (D.lev S m) (a m) = part (D.lev S m) (b m)) : D.lim S a = D.lim S b := by
  rw [← div_eq_one, ← MonoidHom.map_div]
  refine D.lim_one S _ fun v hv => h.mono fun m e => ?_
  rw [Pi.div_apply, MonoidHom.map_div, div_eq_one, ← Set.inter_eq_left.2 (Set.singleton_subset_iff.2 (show (D.gen v m).w ∈ D.lev S m from ⟨v, hv, rfl⟩)),
    ← part_part, ← part_part, e]

theorem lim_eq (a) : D.lim S a = S.localArtinSymbol fun m => up F D.fld m (a m) := by
  rw [StageFunctoriality.localArtinSymbol_eq_prod, lim_congr D S (b := ∏ v ∈ S.primes, fun m => part {D.pl v m} (a m)) ((injOn D S).mono fun m h => by
    rw [Finset.prod_apply, GlobalReciprocity.prod_part (T := D.lev S m) h.bijOn_image, part_part, Set.inter_self]), map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  choose g h using fun m => FieldType₂.exists_weil D.fld (v.seq m) (a m)
  refine (lim_congr D S ((D.gen_seq v.seq).mono fun m e => ?_)).trans ((D.lim_weil S _ _ _ h).trans
    (StageFunctoriality.loc_eq S ((ae D).mono fun m e => (sym_up e (h m)).congr ?_) (.of_forall fun _ => StageFunctoriality.sym_symbol _ _)))
  · rw [← e, StageFunctoriality.prime_seq]
  · rw [(same e).map_part, Set.image_singleton, placeToStage_under e, Lc.evalUnits_part, if_pos (Set.mem_singleton _)]

theorem lim_eq_of {a} {x : F.IdeleSequence} (h : ∀ᶠ m in NatHyperfilter, up F D.fld m (a m) = x m) : D.lim S a = S.localArtinSymbol x := (lim_eq D S a).trans (StageFunctoriality.localArtinSymbol_congr S h)

theorem lim_down (x : F.IdeleSequence) : D.lim S (fun m => down F D.fld m (x m)) = S.localArtinSymbol x := lim_eq_of D S ((ae_same D).mono fun _ s => s.right _)

theorem recCl_congr {x y : F.IdeleSequence} (h : ∀ᶠ m in NatHyperfilter, x m = y m) : S.recCl x = S.recCl y := by
  rw [GlobalReciprocity.recCl_eq]; exact GlobalReciprocity.rc_congr S (h.mono fun m e => ⟨1, 1, one_mem _, by rw [e, MonoidHom.map_one, MonoidHom.map_one, mul_one, mul_one]⟩)

def rc : (ℕ → (Af D.K)ˣ) →* S.LevelClassGroup := S.recCl.comp (MonoidHom.piMap (up F D.fld))

theorem rc_apply (a) : rc D S a = S.recCl fun m => up F D.fld m (a m) := rfl

theorem rc_princ (u : ℕ → D.Kˣ) : rc D S (fun m => princ (u m)) = 1 := by
  obtain ⟨u', h⟩ := skolem.1 ((ae_same D).mono fun m s => s.map_princ (u m))
  exact (recCl_congr S h).trans (S.isRecCl.princ u')

theorem rc_unram (a) (h : ∀ᶠ m in NatHyperfilter, IsSUnit (D.lev S m) (a m)) : rc D S a = S.art (D.lim S a) := by
  rw [lim_eq, rc_apply, S.isRecCl.unram]
  filter_upwards [h, ae_same D, placeToStage_lev D S] with m h s e
  rwa [← e, s.isSUnit_image_iff]

theorem rc_frob (w) (n : w ∉ S) (φ : F.G) (h : w.IsFrob F.G φ) : rc D S (fun m => unif (D.pl (F.prime w) m)) = S.toCl φ := by
  rw [rc_apply, ← S.isRecCl.frob w n φ h]
  exact recCl_congr S (by filter_upwards [ae_same D, eventually_placeToStage_pl_eq_st D (F.prime w)] with m s e; rw [s.map_unif, e])

theorem eq_rc {r : (ℕ → (Af D.K)ˣ) →* S.LevelClassGroup} (pr : ∀ u : ℕ → D.Kˣ, r (fun m => princ (u m)) = 1)
    (un : ∀ a, (∀ᶠ m in NatHyperfilter, IsSUnit (D.lev S m) (a m)) → r a = S.art (D.lim S a))
    (fr : ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → r (fun m => unif (D.pl (F.prime w) m)) = S.toCl φ) (a) : r a = S.recCl fun m => up F D.fld m (a m) := by
  have c {a b : ℕ → (Af D.K)ˣ} (h : ∀ᶠ m in NatHyperfilter, a m = b m) : r a = r b := by
    rw [← div_eq_one, ← r.map_div, un _ (h.mono fun m e => by rw [Pi.div_apply, e, div_self']; exact (GlobalReciprocity.SU _).one_mem), MonoidHom.map_div,
      lim_congr D S (h.mono fun m e => congrArg _ e), div_self', map_one]
  have c {x : F.IdeleSequence} {b : ℕ → (Af D.K)ˣ} (h : ∀ᶠ m in NatHyperfilter, down F D.fld m (x m) = b m) : r.comp (MonoidHom.piMap (down F D.fld)) x = r b := c h
  rw [← GlobalReciprocity.hom_ext S (r := r.comp (MonoidHom.piMap (down F D.fld))) (r' := S.recCl), c ((ae_same D).mono fun m s => s.left (a m))]
  · intro u
    obtain ⟨u', h⟩ := skolem.1 ((ae_same D).mono fun m s => s.map_princ' (u m))
    rw [c h, pr, S.isRecCl.princ]
  · intro x h
    rw [c (.of_forall fun _ => rfl), un, lim_down, S.isRecCl.unram x h]
    filter_upwards [h, ae_same D, placeToStage_lev D S] with m h s e
    rwa [← s.isSUnit_image_iff, s.right, e]
  · intro w n
    obtain ⟨φ, h⟩ := w.exists_isFrob F.K
    rw [S.isRecCl.frob w n ⟨φ, h.1⟩ h, ← fr w n ⟨φ, h.1⟩ h]
    exact c (by filter_upwards [ae_same D, eventually_placeToStage_pl_eq_st D (F.prime w)] with m s e; rw [← e, ← s.map_unif, s.left])

end ArtinAllFields.EF.Sh.FixedFieldPlaces
