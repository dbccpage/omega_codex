import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.LowHeightMembers
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.InducedMorphisms
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.TameInverse

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP Classical PeriodBoundGradedLattices.Gr
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
namespace GB
open Sight Scale
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b Rat} {S : Sight b F} (V : LV W W₀ S)
  {ι κ ν : ExponentialSizeIndexSets b} (ρ : RenamingFamily ν)
theorem tendsto_copy_card_mul {f : ℕ → ℝ} {c} (h : (sc V.fit ι).NormalizedTendsto f c) : (sc V.fit (ι.mul ν)).NormalizedTendsto (fun j => card (ν.ι j) * f j) c :=
  Tendsto.congr (fun j => by
    have := (ν.pos j).ne'
    simp only [card_prod]; push_cast
    rw [← mul_div_mul_left _ _ this]; congr 1; ring) h
theorem admissible_copy {X : Seq A (amb V.fit ι)} (h : Adm X) : Adm (k := amb V.fit (ι.mul ν)) fun j => cpO (ρ j) (X j) := by
  refine ⟨h.ok.mono fun _ => admissibility_holds₂, ?_⟩
  obtain ⟨C, hC⟩ := S.log_le ν
  refine ((tendsto_copy_card_mul V (ν := ν) h.2).mul₀ (1 + |C|)).squeeze (hC.mono fun j k => ?_)
  have e := zero_le_one.trans (S.one_le_placeWeight j)
  rw [abs_of_nonneg (errorTerm_nonneg e _)]
  change er (S.et j) (card ((X j).ι × ν.ι j)) ≤ _ * (_ * er (S.et j) (card (X j).ι))
  have hq : (1 : ℝ) ≤ card (ν.ι j) := Nat.one_le_cast.2 card_pos
  have l := log_nonneg' (card (X j).ι)
  have hn := Nat.cast_nonneg (α := ℝ) (card (X j).ι)
  simp only [er, mu, card_prod]; push_cast
  generalize (card (X j).ι : ℝ) = n, (card (ν.ι j) : ℝ) = q at *
  have : Real.log (2 * (n * q) + 2) ≤ Real.log (2 * n + 2) + |C| * S.et j := by
    refine (Real.log_le_log (by positivity) (show _ ≤ (2 * n + 2) * q by nlinarith)).trans ?_
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C) e]
  have p : 0 ≤ n * q := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this p, mul_nonneg (abs_nonneg C) (mul_nonneg p l)]
theorem exists_copy_valuation_map (ι : ExponentialSizeIndexSets b) : ∃ f : LengthPreservingMonotoneMap (V.Λ ι).W (V.Λ (ι.mul ν)).W, ∀ X, Adm X → f.f ((V.Λ ι).cls X) = (V.Λ _).cls fun j => cpO (ρ j) (X j) := by
  obtain ⟨Ta, ⟨C, H, -⟩, LL⟩ := head.2.2.2 A dg
  have M := morLaws formLaws A
  have hv : ∀ X : Seq A (amb V.fit ι), Adm X → val ((V.Λ (ι.mul ν)).cls fun j => cpO (ρ j) (X j)) = val ((V.Λ ι).cls X) := fun X h =>
    ((V.Λ _).val_cls _ (admissible_copy V ρ h)).unique ((tendsto_copy_card_mul V ((V.Λ ι).val_cls _ h)).of_near ((admissible_copy V ρ h).sm.mu (16 * C))
      (h.ok.mono fun j k => abs_length_copy_sub_le Ta H k _))
  have hm : ∀ X Y : Seq A (amb V.fit ι), Adm X → Adm Y → Scale.Mor X Y → ((V.Λ (ι.mul ν)).cls fun j => cpO (ρ j) (X j)) ≤ (V.Λ _).cls fun j => cpO (ρ j) (Y j) :=
    fun X Y h h' ⟨c, p, m⟩ => (V.Λ _).le_of_mor _ _ (admissible_copy V ρ h) (admissible_copy V ρ h') ⟨c, p, m.mono fun _ => copy_morphism⟩
  have mo : ∀ X Y : Seq A (amb V.fit ι), Adm X → Adm Y → (V.Λ ι).cls X ≤ (V.Λ ι).cls Y →
      ((V.Λ (ι.mul ν)).cls fun j => cpO (ρ j) (X j)) ≤ (V.Λ _).cls fun j => cpO (ρ j) (Y j) := fun X Y h h' l =>
    (hm _ _ h (h.add M h') (.inl M h Y)).trans (ValLat.eq_of_le_of_val_le (hm _ _ h' (h.add M h') (.inr M X h')) (by
      rw [hv _ (h.add M h'), hv _ h', (V.Λ ι).cls_add _ _ h h', sup_eq_right.2 l])).ge
  have ms : ∀ κ, mass (V.Λ κ).W = 1 := fun κ => tendsto_nhds_unique ((LL _).2.mass (V.Λ κ))
    (tendsto_const_nhds.congr fun j => (div_self (Nat.cast_ne_zero.2 card_ne_zero)).symm)
  have hw : ∀ x, val ((V.Λ (ι.mul ν)).cls fun j => cpO (ρ j) ((V.Λ ι).rep x j)) = val x := fun x => by
    rw [hv _ ((V.Λ ι).rep_adm x), (V.Λ ι).cls_rep]
  exact ⟨⟨⟨fun x => (V.Λ _).cls fun j => cpO (ρ j) ((V.Λ ι).rep x j), fun x y l => mo _ _ ((V.Λ ι).rep_adm x) ((V.Λ ι).rep_adm y)
    (by rwa [(V.Λ ι).cls_rep, (V.Λ ι).cls_rep])⟩, hw, RkLat.eq_top_of_val ((ms _).trans ((ms ι).symm.trans (hw ⊤).symm)).le⟩, fun X h =>
    le_antisymm (mo _ _ ((V.Λ ι).rep_adm _) h ((V.Λ ι).cls_rep _).le) (mo _ _ h ((V.Λ ι).rep_adm _) ((V.Λ ι).cls_rep _).ge)⟩
def cpY (ι : ExponentialSizeIndexSets b) := (exists_copy_valuation_map V ρ ι).choose
theorem copy_class_le_of_morphism {X : Seq A (amb V.fit ι)} {Y : Seq A (amb V.fit (ι.mul ν))} (h : Adm X) (h' : Adm Y)
    (m : ∀ j, (X j).IsAdmissibleObject → Obj.Mor (S.r j) 0 (cpO (ρ j) (X j)) (Y j)) : (cpY V ρ ι).f ((V.Λ ι).cls X) ≤ (V.Λ _).cls Y :=
  ((exists_copy_valuation_map V ρ ι).choose_spec X h).trans_le ((V.Λ _).le_of_mor _ _ (admissible_copy V ρ h) h'
    (Mor.const (morLaws formLaws A) (admissible_copy V ρ h) le_rfl (h.ok.mono m)))
theorem copies_apply_eq_pi {F' : Fld} (W : BoundedHeightWordSystem dg b F') {j} (r : ν.ι j → GG Name) (x : W.L.T ι j) :
    W.L.e ((W.L.cpV ι ν j r).f x) = piS fun q => rn (r q) (W.L.e x) := by
  rw [W.L.cp_eq]; exact (W.L.e_pi _).trans (congrArg _ (funext fun _ => W.L.e_rn _ _))
theorem word_copy {F' : Fld} (W : BoundedHeightWordSystem dg b F') {j} (r : ν.ι j → GG Name) {x : W.L.T ι j} (h : A.Word (W.L.e x)) :
    A.Word (W.L.e ((W.L.cpV ι ν j r).f x)) := by
  rw [copies_apply_eq_pi]; exact Word.comap _ (Word.pi fun _ => Arith.word_act _ h)
theorem copy_reduction_comm (x : W.L.X ι) : (cpY V ρ ι).fil (V.red x) = V.red (W.L.cp ρ x) :=
  fil_eq ((cpY V ρ ι).comp (V.rd ι)) ((V.rd _).comp (um _ _ _)) (fun z => by
    obtain ⟨z, rfl, w⟩ := rep_w W z
    obtain ⟨a, e⟩ := V.reduction_class₂ ι z (.of_forall w)
    obtain ⟨a', e'⟩ := V.reduction_class₂ _ _ (.of_forall fun j => word_copy W (ρ j) (w j))
    change (cpY V ρ ι).f ((V.rd ι).f _) ≤ (V.rd _).f ((um _ _ _).f _)
    rw [ultraproductMap_class, e, e']
    exact copy_class_le_of_morphism V ρ a a' fun j k => by beta_reduce; rw [copies_apply_eq_pi]; exact mor_red _ k _) x
theorem copy_family (h₀ : W₀.Laws) {y} (h : (V.φ ι).In y) : (V.φ _).In (fun p => W₀.L.cp ρ (y p)) ∧
    (cpY V ρ ι).fil ((V.φ ι).fam y) = (V.φ _).fam fun p => W₀.L.cp ρ (y p) := by
  obtain ⟨a, e⟩ := in_mv V (fun j => W₀.L.cpV ι ν j (ρ j)) (fun C => (h₀.low_copy₂ _ ι ν C).imp fun _ k => k.mono fun j k _ => k (ρ j)) h
  refine ⟨a, Eq.trans ?_ e.symm⟩
  rw [V.fam_eq]
  refine fil_eq ((cpY V ρ ι).comp (V.fr ι)) ((V.fr _).comp (fm V fun j => W₀.L.cpV ι ν j (ρ j))) (fun z => ?_) (famL (W₀.L.U ι) (V.UF ι) y)
  obtain ⟨z, rfl, w⟩ := rep_f V z
  obtain ⟨a, e⟩ := V.fr_cls ι z (.of_forall w)
  obtain ⟨a', e'⟩ := V.fr_cls _ (fun j p => (W₀.L.cpV ι ν j (ρ j)).f (z j p)) (.of_forall fun j p => word_copy W₀ (ρ j) (w j p))
  refine ((congrArg (cpY V ρ ι).f e).trans_le (copy_class_le_of_morphism V ρ a a' fun j k => ?_)).trans ((congrArg (V.fr _).f (ultraproductMap_class _ _ _ _)).trans e').ge
  exact (congrArg (fun s => Obj.Mor (S.r j) 0 _ (.plain (fam s))) (funext fun p => congrArg un0 (copies_apply_eq_pi W₀ (ρ j) (z j p)))).mpr (mor_fam k _)
theorem copy_tame_action_comm (t : S.Mat κ ι) (h : Sight.Tame t) (y) : (cpY V ρ κ).fil (V.act t y) =
    V.act (ι := ι.mul ν) (κ := κ.mul ν) (fun j p => t j p ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) ℂ)) ((cpY V ρ ι).fil y) := by
  obtain ⟨t', bd, o⟩ := V.ac_ex t h
  rw [LV.act, LV.act, dif_pos h, dif_pos (h.kron Sight.Tame.one)]
  refine fil_eq ((cpY V ρ κ).comp (V.ac t h)) ((V.ac _ _).comp (cpY V ρ ι)) (fun z => ?_) y
  have k := (V.Λ ι).rep_adm z
  obtain ⟨a, e⟩ := V.ac_cls t t' h bd o _ k
  obtain ⟨-, e'⟩ := V.ac_cls _ _ (h.kron Sight.Tame.one) (bd.kron Sight.Bd.one) (o.kron h.1 Sight.Tame.one).1 _ (admissible_copy V ρ k)
  rw [← (V.Λ ι).cls_rep z]
  change (cpY V ρ κ).f ((V.ac t h).f _) ≤ (V.ac _ _).f ((exists_copy_valuation_map V ρ ι).choose.f _)
  rw [e, (exists_copy_valuation_map V ρ ι).choose_spec _ k, e', cpY, (exists_copy_valuation_map V ρ κ).choose_spec _ a]
  exact (congrArg _ (funext fun j => copy_map_eq_map_kronecker_one₂ _ _)).le

end GB
end PeriodBoundConeSystems
