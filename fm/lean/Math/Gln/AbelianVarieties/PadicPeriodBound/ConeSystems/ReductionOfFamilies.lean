import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ReductionOverField

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems.Ga
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (n2 Rel Up Lo mx)
open PeriodBoundConeSystems.Sight Scale PP
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {S : Sight b F} {C : ℝ} {fit : S.Fit} {ι : ExponentialSizeIndexSets b}
variable (T : TauLaws dg) (H : HtLaws dg C) (FL : ∀ (L : Type) [Field L] [NumberField L], FieldLaws dg C L)
  (LL : ∀ s, LimLaws dg s) (Λ : ∀ ι, Lim dg (amb fit ι))
variable (W : BoundedHeightWordSystem dg b Rat)
abbrev eF {j} (x : MeanLengthFamily S.P (W.L.T ι) j) : A.M.Sub (ι.ι j × S.P j × Bool) := fam fun p => un0 (W.L.e (x p))
def eH (ι j) : LatticeHom (MeanLengthFamily S.P (W.L.T ι) j) (A.M.Sub (ι.ι j × S.P j × Bool)) where
  toFun := eF W
  map_sup' x y := by
    refine Eq.trans (congrArg Sub.pi (funext fun p => ?_)) (Sub.pi_sup _ _)
    exact (congrArg un0 (SupHomClass.map_sup W.L.e (x p.1) (y p.1))).trans (Sub.map_sup _ (W.L.e (x p.1)) (W.L.e (y p.1)))
  map_inf' x y := by
    refine Eq.trans (congrArg Sub.pi (funext fun p => ?_)) (Sub.pi_inf _ _)
    exact (congrArg un0 (InfHomClass.map_inf W.L.e (x p.1) (y p.1))).trans (rationalDescent_inf (W.L.e (x p.1)) (W.L.e (y p.1)))
def FamilyReductionDomain (S : Sight b F) (ι j) : Sublattice (MeanLengthFamily S.P (W.L.T ι) j) where
  carrier := {x | ∀ p, A.Word (W.L.e (x p))}
  supClosed' _ a _ c p := (wd W ι j).sup_mem (a p) (c p)
  infClosed' _ a _ c p := (wd W ι j).inf_mem (a p) (c p)
theorem word_familySubobject {j} {x : MeanLengthFamily S.P (W.L.T ι) j} (h : ∀ p, A.Word (W.L.e (x p))) : A.Word (eF W x) :=
  Arith.word_pi fun p => Arith.word_map _ (h p.1)
theorem length_familySubobject_eq_mul_val {j} (x : MeanLengthFamily S.P (W.L.T ι) j) : lg (eF W x) = card (ι.ι j × S.P j × Bool) * val x := by
  have := (cpos ι j).ne'
  have : (card (S.P j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
  rw [eF, fam, length_pi₂, FamT.val_def]
  simp only [length_rationalDescent, W.L.val_e, Fintype.sum_prod_type, weightAux, Finset.sum_const, Finset.card_univ, card_prod, card_unique,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  field_simp
include T H in
theorem height_family_le_of_low {c j} {x : MeanLengthFamily S.P (W.L.T ι) j} (h : ∀ p, x p ∈ (W.g S.et ι).Low c j) : HeightForForm dg (eF W x) (euc _) ≤
    c * (S.et j * card (ι.ι j × S.P j × Bool)) + 5 * C * mu (card (ι.ι j × S.P j × Bool)) := by
  simp only [low_iff] at h
  have h₁ := (H.plain _ (word_familySubobject W fun p => (h p).1)).2
  have h₂ := T.deg_pi (fun p : S.P j × Bool => un0 (W.L.e (x p.1))) fun p => Arith.word_map _ (h p.1).1
  have h₃ := Finset.sum_le_sum (s := Finset.univ) fun (p : S.P j × Bool) _ => (neg_deg_rationalDescent_le_height_add T H (h p.1).1).trans
    (add_le_add (h p.1).2 (mul_le_mul_of_nonneg_left (mu_two_mul _) (zero_le_one.trans H.one_le)))
  rw [Finset.sum_neg_distrib, ← h₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_prod (ι.ι j), card_unique (α := B ℚ), mul_one] at h₃
  have h₄ : card (S.P j × Bool) * mu (card (ι.ι j)) ≤ mu (card (ι.ι j × S.P j × Bool)) := by
    rw [mu, mu, ← mul_assoc, card_prod (ι.ι j), Nat.cast_mul, mul_comm (card (S.P j × Bool) : ℝ)]
    have := cpos ι j
    gcongr
    exact le_mul_of_one_le_right this.le (Nat.one_le_cast.2 card_pos)
  have := mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans H.one_le)
  have e : (card (ι.ι j × S.P j × Bool) : ℝ) = card (ι.ι j) * card (S.P j × Bool) := by rw [card_prod, Nat.cast_mul]
  rw [e]
  change _ ≤ -dg.deg (Sub.pi _) + _ at h₁
  linarith
include T H FL LL
theorem exists_fr (ι) {N : Type} [RkLat N] (U : RkLat.IsUltra b.U (MeanLengthFamily S.P (W.L.T ι)) N) : ∃ fr : LengthPreservingMonotoneMap N (Λ ι).W,
    (∀ x : ∀ j, MeanLengthFamily S.P (W.L.T ι) j, (∀ᶠ j in (b.U : Filter ℕ), ∀ p, A.Word (W.L.e (x j p))) →
      fr.f (U.cls x) = (Λ ι).cls fun j => Obj.plain (eF W (x j))) ∧ IsoOn (St (((W.g S.et ι).fam S.P).K U)) fr.fil := by
  have hμ := (amb fit ι).sm.mu
  obtain ⟨red, hv, hc, hl⟩ := (LL _).red (Λ ι) (fun j => Obj.top A _) _ N U (eH W ι) (FamilyReductionDomain W S ι) _
    (Adm.top (morLaws formLaws A) _) (hμ C) (.of_forall fun j => ⟨FamT.dense (W.dense ι j), fun x hx => ⟨word_familySubobject W hx, by
      rw [mul_assoc, ← length_familySubobject_eq_mul_val]
      exact (FL ℚ).even_plain _ _ _ (r_pos (S := S) j).le (word_familySubobject W hx)⟩⟩)
  refine ⟨⟨red, hv, RkLat.eq_top_of_val (by
    rw [hv, mass_one LL Λ]; exact (mass_ultraproduct_eq_one U fun j => ((diag S.P _ j).hv ⊤).trans (mass_T W ι j)).ge)⟩, hc, isoOn_red _ ?_⟩
  rintro _ ⟨x, c, rfl, hx⟩ _ ⟨y, c', rfl, hy⟩
  have w := (hx.and hy).mono (q := fun j => x j ∈ FamilyReductionDomain W S ι j ∧ y j ∈ FamilyReductionDomain W S ι j) fun j a =>
    ⟨fun p => ((low_iff W).1 (a.1 p)).1, fun p => ((low_iff W).1 (a.2 p)).1⟩
  refine (hl x y w fun ε hε => ?_).2
  filter_upwards [hx, hy, w, (((to_et (fit := fit) ι).mul₀ (c + c')).add₀ (hμ (10 * C))).eventually_le hε] with j a a' w d
  have w₁ := word_familySubobject W ((FamilyReductionDomain W S ι j).supClosed w.1 w.2)
  have w₂ := word_familySubobject W ((FamilyReductionDomain W S ι j).infClosed w.1 w.2)
  refine le_trans ?_ d
  change HeightForForm dg (eF W (x j)) (euc _) + HeightForForm dg (eF W (y j)) (euc _) - HeightForForm dg (eF W (x j ⊔ y j)) (euc _) -
    HeightForForm dg (eF W (x j ⊓ y j)) (euc _) ≤ _
  linarith [(H.plain _ w₁).1, (H.plain _ w₂).1, dg.nonpos _ w₁, dg.nonpos _ w₂, height_family_le_of_low T H W a, height_family_le_of_low T H W a']

end PeriodBoundConeSystems.Ga
