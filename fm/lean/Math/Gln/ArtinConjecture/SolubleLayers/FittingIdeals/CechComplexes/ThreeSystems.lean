import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.PresheafSystem
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.InducedComplexes
noncomputable section
namespace ArtinSoluble.R.Glue
open Function ArtinSoluble.Cech Cx
variable {R S P G : Type} [CommRing R] [CommRing S] [Algebra R S] [Group G] {u : R} {f : Fin 5 → R} {F : Frame G}
  {Pr : Probing F.ι} {p : ℕ} {D : Family P G Pr.Stage u f} {v : S}

theorem Datum.cechComplex_degree_zero_eq_zero (a : Datum P G u f) (A : Coeff u f S) (x : (a.cx A).X 0) : x = 0 := by
  have key I n (hn : n ≤ 0) (x y : ((a.cube A).obj I).X n) : x = y := by obtain rfl := Nat.le_zero.1 hn; rfl
  exact cech_ext fun k => key _ _ k.deg_le _ _

variable (v p) in
structure Lifted (short : Prop) {X X' : CubeSys S G Pr.Stage} (φ : X.Hom X') : Prop where
  h3 : ∀ a x, (cech (X.obj a)).d 3 x = 0 → ∃ y, (cech (X.obj a)).d 2 y = x
  nice : ∀ a n, Nice v ((cech (X.obj a)).X n)
  isRed : ∀ a, (φ.two.app a).IsRed v
  matrix : short → ∀ a, ∃ (n1 n2 : ℕ) (d : (Fin n1 → S) →ₗ[S] Fin n2 → S)
    (f : T2.Hom { C := Fin n1 → S, Z := Fin n2 → S, d := d } (X.two.obj a)), f.IsQuasiIso
  raw : (∀ {a b : Pr.Stage} (h : a ≤ b), a.L = b.L → (X.two.res h).IsQuasiIso) → X.two.Raw p

namespace Family.Hyp
variable (h : D.Hyp p)
include h

theorem stage {B} {a : Pr.Stage} (hB : F.Bot B a.L) : ∃ b ≤ a, b.Q = a.Q ∧ b.L = B :=
  ⟨⟨B, a.Q, Pr.anti (h.bot_le hB) a.good⟩, ⟨h.bot_le hB, le_rfl⟩, rfl, rfl⟩

theorem lifted_of [Fact p.Prime] (hS : RingHyp p v) {short : Prop} {X X' : CubeSys S G Pr.Stage} {φ : X.Hom X'}
    (ov : ∀ {b a : Pr.Stage} (k : b ≤ a), b.Q = a.Q → F.Bot b.L a.L → X.Over v k (F.grp b.L) (F.grp a.L))
    (red : ∀ a I n, Red v (((φ.app a).app I).f n))
    (hM : ∀ a : Pr.Stage, F.Bot a.L a.L → HasModel v short (cech (X'.obj a))) : Lifted p v short φ := by
  have := h.normal
  choose B hB using h.exists_bot
  have (a : Pr.Stage) : (F.grp a.L).FiniteIndex := h.N_eq a ▸ (h.split none a (hB _) (.of 0)).finiteIndex
  have pg {B L} (k : F.Bot B L) : IsPGroup p (F.grp B ⧸ (F.grp L).subgroupOf (F.grp B)) :=
    QuotientGroup.forall_mk.2 fun g => (h.pow_mem k g g.2).imp fun n hn => (QuotientGroup.eq_one_iff (g ^ p ^ n)).2 hn
  have key {b a : Pr.Stage} (k : b ≤ a) (e : b.Q = a.Q) (hb : F.Bot b.L a.L) :=
    lift_invariants (pg hb) hS (X.map k 1).cech (φ.app b).cech (fun n => ((X.term n).ρ a).comp (F.grp b.L).subtype)
      (fun n g => (X.map le_rfl g.1).cech.comm n) (ov k e hb).ind_cech (ov k e hb).desc_cech
      (fun n g => cech_tri ((ov k e hb).fix' g)) (red_cech (red b)) (hM b (h.bot_bot hb))
      ((X.cocycles.ρ a).comp (F.grp b.L).subtype) fun _ _ => rfl
  have bot (a : Pr.Stage) : ∃ b ≤ a, b.Q = a.Q ∧ F.Bot b.L a.L := by
    obtain ⟨b, k, e, e'⟩ := h.stage (hB a.L)
    exact ⟨b, k, e, e' ▸ hB _⟩
  choose b k e hb using bot
  have K a := key (k a) (e a) (hb a)
  have I a := (ov (k a) (e a) (hb a)).ind_cech
  have term n : (X.term n).Raw := ⟨fun a => (I a n).nice.isAddTorsionFree,
    fun a g hg => (I a n).fix ⟨g, by rw [← h.N_eq] at hg ⊢; exact D.antiN (k a) hg⟩ hg,
    fun {B L Q} k hQ hb => ((ov (b := ⟨B, Q, Pr.anti k hQ⟩) (a := ⟨L, Q, hQ⟩) ⟨k, le_rfl⟩ rfl hb).desc_cech n).inj,
    fun {B L Q} k hQ hb x hx =>
      ((ov (b := ⟨B, Q, Pr.anti k hQ⟩) (a := ⟨L, Q, hQ⟩) ⟨k, le_rfl⟩ rfl hb).desc_cech n).inv x fun g => hx g g.2⟩
  refine ⟨fun a => (K a).1, fun a n => (I a n).nice, fun a => isRed_trunc (red_cech (red a)) (fun n => (I a n).nice.tf) (K a).1,
    fun s a => ?_, fun q => ⟨term 1, ⟨fun a => ?_, fun a g hg x => Subtype.ext ((term 2).fix a g hg x.1),
      fun k hQ hb x y E => Subtype.ext ((term 2).inj k hQ hb (congrArg Subtype.val E)), fun k hQ hb x hx => ?_⟩,
      q, fun a => ?_, fun a hb => ?_, fun a hb => ?_⟩⟩
  · obtain ⟨P, _, _, _, _, _, sh⟩ := (K a).2.2
    have := sh s
    exact exists_matrix P
  · have := (term 2).tf a
    exact Subtype.val_injective.isAddTorsionFree (LinearMap.ker ((cech (X.obj a)).d 2)).subtype.toAddMonoidHom
  · obtain ⟨y, hy⟩ := (term 2).inv k hQ hb x.1 fun g hg => congrArg Subtype.val (hx g hg)
    exact ⟨⟨y, (term 3).inj k hQ hb (((Cx.Hom.comm _ 2 y).symm.trans ((congrArg _ hy).trans x.2)).trans (map_zero _).symm)⟩,
      Subtype.ext hy⟩
  · obtain ⟨P, _, _, _, -⟩ := (K a).2.2
    exact ⟨P, inferInstance, inferInstance, inferInstance⟩
  · obtain ⟨b, k, e, rfl⟩ := h.stage hb
    have I := (ov k e hb).ind_cech 1
    have := Fintype.ofFinite (F.grp b.L ⧸ (F.grp a.L).subgroupOf (F.grp b.L))
    obtain ⟨θ, hθ⟩ := I.out
    exact ⟨I.fix, θ, fun x => (finsum_eq_sum_of_fintype _).trans (hθ x)⟩
  · obtain ⟨b, k, e, rfl⟩ := h.stage hb
    exact (key k e hb).2.1

theorem shortExact_inc_toCoker (A : Coeff u f S) (t a I) : ShortExactComplexes (((D.inc A t).app a).app I) (((D.inc A t).toCoker.app a).app I) :=
  ⟨fun n => (split_piece (S := S) (A.lives I) (D.datum_le t a) rfl rfl (h.split _ a (h.exists_bot _).choose_spec I) n).elim
    fun _ k => LeftInverse.injective k.1, toCoker_exact _, toCoker_surj _⟩

variable (hS : RingHyp p (algebraMap R S u))
include hS

theorem isOver (w) {b a : Pr.Stage} (k : b ≤ a) (e : b.Q = a.Q) (hb : F.Bot b.L a.L) :
    (D.sys (.hat u f S) w).Over (algebraMap R S u) k (F.grp b.L) (F.grp a.L) := by
  have this a : (D.N a).Normal := h.N_eq a ▸ h.normal _
  have sp := h.split w a hb
  simp only [← h.N_eq] at sp ⊢
  have L := (Coeff.hat u f S).lives
  refine ⟨fun I => ind_piece (a := D.datum w a) (L I) (D.antiN k) (sp I) (hS.nice_hat I),
    fun I => desc_piece (L I) (D.datum_mono w k) rfl (by simp [Datum.faceIndexUnion, h.Q_eq b a e]) (sp I), fun g hg I => ?_⟩
  rintro (_ | _ | _ | n) x
  · rfl
  · exact Subtype.ext ((secMap_act (a := D.datum w b) (L I) g x).trans ((Bundle.IsAdicSection.isFn x.2).act_eq hg))
  · exact Subtype.ext (Bundle.IsFn.act_eq x.2 hg)
  · rfl

theorem qis (w) {a b : Pr.Stage} (k : a ≤ b) (e : a.L = b.L) : ((D.sys (.hat u f S) w).two.res k).IsQuasiIso :=
  have L := (Coeff.hat u f S).lives
  quasiIso_truncMap (φ := ((D.sys (.hat u f S) w).map k 1).cech) (Datum.cechComplex_degree_zero_eq_zero _ _) (Datum.cechComplex_degree_zero_eq_zero _ _) (Map.bijective_cech fun I n =>
    bijAt_bot.1 (quasiIso_pieceMap (L I) (D.datum_mono w k) le_rfl rfl (by simp [h.N_eq, e])
      (onto_piece (L I) (D.datum_mono w k) le_rfl (hS.nice_hat I)) n))

variable [Fact p.Prime] (hM : D.Models S)
include hM

omit h hS hM in
theorem red_change (w a I n) : Red (algebraMap R S u) ((((D.change (Coeff.red u f S) w).app a).app I).f n) :=
  red_piece (a := D.datum w a) (m := 1) ((Coeff.hat u f S).lives I) ((Coeff.bar u f S).lives I) (red_red I) (by simp) n

theorem lifted (w) : Lifted p (algebraMap R S u) (w ≠ none) (D.change (Coeff.red u f S) w) :=
  h.lifted_of hS (h.isOver hS w) (red_change w) (hM.sys w)

theorem liftedY (t) : Lifted p (algebraMap R S u) False (D.changeY (Coeff.red u f S) t) :=
  h.lifted_of hS (fun {_ a} k e hb => (h.isOver hS _ k e hb).quotient (h.isOver hS _ k e hb) (h.shortExact_inc_toCoker _ t)
      fun I => split_piece ((Coeff.hat u f S).lives I) (D.datum_le t a) rfl rfl (h.split _ a hb I))
    (fun a I n => red_coker (φ := ((D.inc _ t).app a).app I) (φ' := ((D.inc _ t).app a).app I) (by simp)
      (red_change (some t) a I n).surj (red_change none a I n)) (hM.Y t)

end Family.Hyp
end ArtinSoluble.R.Glue
