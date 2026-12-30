import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.CoveredQuotients.Restriction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.CoveredQuotients.JoiningModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal.SheafComparison

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Transport Finset Tests.Filtration
open Robustness.Values hiding sp
open Grand.Limit (Divisors)
open Products (GradedSubmodules)
open Products.Rough (ex dm HasLengths ex_of_le ex_mono)
open Transport.Frame (rowModuleFunctor)
open Summit.Near (EvenSiteBaseChange)

variable {P A A' L : Type} [Divisors P] [Ring A] [Ring A'] [OpField L] {d K : ℕ} {X : Model P d} {H : (convex P).Convex} {h : Deg H} {a η : ℝ} {t : Test H} {p : Deg H → ℝ}
  {F : Tests.Filtration (convex P) d A} {F' : Tests.Filtration (convex P) d A'} [F'.IsWhole]

def resIso (f : F'.Map F H H) (W : GrMod (F.deg H) (ModuleCat.{0} Lᵐᵒᵖ)) [fin : HasLengths W] : f.res (sp W) ≅ @sp _ _ _ _ _ _ _ _ _ (f.res W) (fin <| f.deg ·) :=
  Hom.isoMk' (fun _ => .refl _) fun a b x m => by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rw [(sp W).restrict_act _ _ f.alg_mem m]
    exact ObjectProperty.hom_ext _ (congrArg (fun u => (GenericFibreTheory.Rational.toQuot Lᵐᵒᵖ).map u) (W.restrict_act _ _ f.alg_mem m).symm)

def twistIso {C : Type*} [Category C] [Preadditive C] {φ : F'.Alg H →+* F.Alg H} (mem) (M : GrMod (F.deg H) C) (g) :
    (M.twist g).restrict (𝒜' := F'.deg H) (.id _) φ mem ≅ (M.restrict (.id _) φ mem).twist g :=
  Hom.isoMk' (fun _ => .refl _) fun a b _ m => (Category.comp_id _).trans (((M.twist g).restrict_act _ _ mem m).trans
    ((Category.id_comp _).trans (M.restrict_act (a := a + g) (b := b + g) _ _ mem (by simpa))).symm)

theorem Shape.shape_restriction_of_proper {W : GrMod (F.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} {_ : HasLengths W} (s : Shape h K η (sp W) p) (pos : 0 ≤ h.1) {ρ : A' →+* A} {mem}
    (k : PartialClassEmbedding.Proper (F.axes H) (F'.axes H) (Map.alg (F := F') (F' := F) ⟨.id _, ρ, mem⟩)) :
    Shape h K η (@sp _ _ _ _ _ _ _ _ _ (Map.res (F := F') (H := H) ⟨.id _, ρ, mem⟩ W) ‹_›) p := (s.res pos k).iso (resIso _ W)

theorem Thick.of_isThick {Y : X.Over} [NeZero d] {Q : Y.Cx H} (t : IsThick Q) (am : IsAmple (Y.all.rich H) h) (pos : 0 ≤ h.1) : Thick h Q :=
  .of_thin (U := injective Y H) (fun _ z => ⟨_, 1, Y.all.one (smul_nonneg z.le pos), isUnit_one, rfl⟩) (t.tendsto am.nef)

theorem shape_of_isClose {Y : X.Over} {M : Y.Mod H} [HasLengths M] {Q} (t : Thick h Q) (z : 0 ≤ η) : IsClose h K η M Q → Shape h K (η + η) (sp M) Q.obj.chi
  | ⟨_, u, v, l⟩ => ⟨Q, t, rfl, .trans (.hom u z (l · · |>.1)) (.symm (.hom v z (l · · |>.2.1))), fun n m => le_add_of_nonneg_of_le z (l n m).2.2⟩

def HasNorm (X : Model P d) (t : Test H) (h : Deg H) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] (Q : (X.self.all.axes H).Mod R), Thick h Q → |t Q.obj.chi| ≤ a * size h Q

variable [NeZero d]

theorem HasNorm.back (n : HasNorm X t h a) (nef : h ∈ (X.self.all.rich H).nef) (k : ℕ) : HasNorm X (t ∘ₗ .funLeft _ _ (· - k • h)) h (a * cost d k) :=
  ⟨mul_nonneg n.1 (cost_twist_constant_pos ..).le, fun R _ _ _ Q thick => by
    have := n.2 _ (thick.twist nef (-k))
    have z := n.1
    grw [size_tw nef (.of_abs nef (show |-(k : ℝ)| ≤ k by simp)), ← mul_assoc] at this
    exact le_of_eq_of_le (congrArg (|t ·|) (by ext c; simp [Large.chi, show c + -(k : ℝ) • h = c - k • h by module])) this⟩

set_option maxHeartbeats 800000 in
theorem exists_linked (d K : ℕ) [NeZero d] : ∃ (N : ℕ), ∃ C ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Model P d} {H} [Fact (X.IsBig H.1)] {𝕋 : EvenSiteBaseChange X.self} {h : Deg H} {M η p}
    {F : 𝕋.base.flat.Mod H} [HasLengths F] {S : GradedSubmodules F}, IsAmple (X.self.all.rich H) h → 0 ≤ h.1 → LinksFreely h N η ((rowModuleFunctor _ _).obj M) S → Shape h N η M p →
      ∃ q, Shape h K (C * η) ((PartialClassEmbedding.groundMap 𝕋.base.flat H).res (sp (GradedSubmodules.quot S))) q ∧ ∀ {t a}, HasNorm X t h a → |t p - t q| ≤ a * (C * η) := by
  obtain ⟨U, unique⟩ := exists_unique d
  obtain ⟨N, round⟩ := exists_shape d (K + U)
  obtain ⟨c, zc, eq⟩ : ∃ c ≥ (0 : ℝ), ∀ η : ℝ, N * (2 * (2 ^ (d + 1) * (d + 2) * (3 * η + 3 * η + η))) = c * η := ⟨N * 14 * 2 ^ (d + 1) * (d + 2), by positivity, fun _ => by ring⟩
  refine ⟨N + (K + U), (2 * U + 1) * (7 + c), by positivity, fun {P _ X H big 𝕋 h M η p F _ S} am pos link shape => ?_⟩
  obtain ⟨A, Z, R, ⟨map, -⟩, free, tie⟩ := link
  have z := shape.nonneg
  have exact {a v : Deg H} {θ : ℝ} (g : Weak.ample H a) (cv : Grand.Limit.IsConvex v.1) (l : 0 ≤ v.1) (p : 0 < θ) : A.wide.dim a ≤ QuaternionForms.Mx.rk (A.wide.act a (a + θ • v) 1) := by
    obtain ⟨J, φ, -, act⟩ := exists_values (A := A) ⊥ h
    have one := X.self.all.one (smul_nonneg p.le l)
    rw [Weak.Rows.dim, ← X.self.steady.map_one, act (A.R.one a), act (Model.Over.mem_step (u := θ • v) one a), RingHom.map_one, Weak.Action.rk_map, Weak.Action.rk_map]
    exact (free (v := θ • v) g (Divisors.smul_mem p.le cv) 1 one isUnit_one).trans (add_zero _).le
  obtain ⟨W, π, fin, w⟩ := exists_presents (F := X.self.wide) big.out.nonneg (Space.keeps_cl (Z.keeps ⊥)).2 fun _ g _ => exact g H.2 big.out.nonneg
  obtain ⟨J, φ, close⟩ := w.exists_close_constantSectionMap_res map am z (tie _ le_rfl)
  have old := (((shape.res pos (PartialClassEmbedding.proper_of (isProper_move J) rfl)).change (carrier φ) (mlen_carrier_eq_one φ)).close close.symm).iso (resIso (X.self.constantSectionMap H) W).symm
  obtain ⟨q, wide⟩ := round (D := A.wide.dim) (X.self.isProper_constantSectionMap H) (Far.Line.wideMoves X.self H) am (old.mono le_self_add le_rfl) fun x px => by
    have g := ample_of (am.smul px)
    refine ⟨?_, fun θ p => ?_⟩
    · rw [len_eq, ← w.onto g, Products.Rough.dim_map_eq_sub_dim_inf_ker, dim_img_eq_rank]; exact sub_le_self _ (Products.Rough.ex_nonneg ..)
    have := w.grows ((Weak.ample H).add (v := θ • h) g (Divisors.smul_mem p.le am.nef)) (a := x • h) (s := 1)
      (by rw [add_sub_cancel_left]; exact X.self.wide.one (smul_nonneg p.le pos))
    rw [add_sub_cancel_left, ex_of_le le_top] at this
    rw [len_eq, rank_eq]; linarith only [this, exact g am.nef pos p]
  rw [eq] at wide
  refine ⟨q, ((((wide.shape_restriction_of_proper pos (PartialClassEmbedding.proper_term X H)).shape_restriction_of_proper pos (PartialClassEmbedding.proper_of (isProper_move _) rfl)).close
    ((w.close_term map am z (tie _ le_rfl)).mono le_add_self le_rfl)).iso (resIso (PartialClassEmbedding.groundMap 𝕋.base.flat H) (GradedSubmodules.quot S)).symm).mono le_self_add ?_, fun {t a} ⟨za, norm⟩ =>
      (unique am pos za (norm ·) (old.mono (by omega) le_rfl) ((wide.res pos (PartialClassEmbedding.proper_constantSectionMap X H)).mono le_add_self le_rfl)).trans ?_⟩
  · linarith only [z, show 0 ≤ U * (7 + c) * η by positivity]
  · linarith only [show 0 ≤ a * (7 + c) * η by positivity]

theorem linksFreely_mono [Fact (X.IsBig H)] {𝕋 : EvenSiteBaseChange X.self} {M δ} {F : 𝕋.base.flat.Mod H} {S : GradedSubmodules F} (le : η ≤ δ) : LinksFreely h K η M S → LinksFreely h K δ M S
  | ⟨A, Z, R, x, y, t⟩ => ⟨A, Z, R, x, y, fun k l n m => have t := t k l n m
    { t with old := by grw [t.old, le], new := t.new.trans le, onto := t.onto.trans le, sub := fun _ _ v m => by grw [t.sub v m, le] }⟩

set_option maxHeartbeats 800000 in
theorem exists_converted (d : ℕ) [NeZero d] : ∃ (K : ℕ), ∃ C ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Model P d} {H} [Fact (X.IsBig H.1)] {𝕋 : EvenSiteBaseChange X.self} {h : Deg H}
    {Γ : Bed H 𝕋} {D M Q δ η p t a}, IsAmple (X.self.all.rich H) h → 0 ≤ h.1 → Γ.IsFree → IsConverted Γ h D K δ M Q → δ ≤ η →
      Shape h K η (M.twist ((d + 1) • h)) (p <| · + (d + 1) • h) → HasNorm X t h a → |t p - Transport.value t Q| ≤ a * (C * η) := by
  obtain ⟨U, unique⟩ := exists_unique d
  obtain ⟨N, C, zC, linked⟩ := exists_linked d (U + (d + 1))
  have := cost_twist_constant_pos d (d + 2 : ℕ); have := cost_twist_constant_pos d (2 * d + 3 : ℕ)
  refine ⟨N + 1 + U, cost d (d + 2 : ℕ) * C + 2 * cost d (2 * d + 3 : ℕ) * U * (C + 2), by positivity, ?_⟩
  rintro P _ X H _ 𝕋 h Γ D M _ δ η p t a am pos free ⟨E, S, Q, rfl, thick, -, ⟨_, small, -, link⟩, _, le, ⟨T, u, v, close⟩, -⟩ more shape norm
  replace le := le.trans more
  obtain ⟨q, first, near⟩ := linked (M := (M.twist ((d + 1) • h)).twist (1 • h)) am pos ((linksFreely_mono (small.trans more) (link free)).mono (by omega)) (shape.twist am.nef 1 le_self_add)
  have second := (shape_of_isClose (M := (GradedSubmodules.quot S).twist ((d + 1) • h)) (.of_isThick thick am pos) shape.nonneg
    ⟨T, u, v, fun n m => (close n m).imp le.trans' (.imp le.trans' le.trans')⟩).res pos (PartialClassEmbedding.proper_of (PartialClassEmbedding.isProper_ground _ H) rfl)
  have same := unique am pos (norm.back am.nef (2 * d + 3)).1 ((norm.back am.nef (2 * d + 3)).2 ·) (first.twist am.nef (d + 1) le_rfl)
    ((second.iso (twistIso _ (sp (GradedSubmodules.quot S)) _)).mono le_add_self le_rfl)
  replace near := near (norm.back am.nef (d + 2))
  refine (abs_sub_le _ (t (q <| · - (d + 2) • h)) _).trans ((add_le_add (le_of_eq_of_le ?_ near) (le_of_eq_of_le ?_ same)).trans_eq (by ring)) <;>
    refine congrArg₂ (|t · - t ·|) (funext fun c => ?_) (funext fun c => ?_)
  exacts [congrArg p (by module), rfl, congrArg q (by module), by simp [Large.chi, sub_eq_add_neg]]

end FormsAsCovers.Summit.Diagonal.SheafComparison
