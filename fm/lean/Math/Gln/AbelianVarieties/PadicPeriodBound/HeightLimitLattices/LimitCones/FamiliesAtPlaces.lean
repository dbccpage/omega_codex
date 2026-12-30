import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.FamiliesFiniteLevel

open Filter Topology Matrix Fintype
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem PP Tower Tower.Sight
namespace Wc
variable {A : Arith} {dg : Degree A} {T : Tower} {S : T.Sight} {W : LatW dg T}

def SmallHeightFamilyClasses (X : LimitLatticeCrossStatement) {C : ℝ} (H : HtLaws dg C) {N : Type} [RkLat N] (U : RkLat.IsUltra T.U (S.PlaceFamilyLattice A) N) :
    Sublattice N where
  carrier := {z | ∃ (x : ∀ j, S.PlaceFamilyLattice A j) (c : ℝ), U.cls x = z ∧ ∀ᶠ j in (T.U : Filter ℕ), x j ∈ FiniteLevelFamilySublattice A S j ∧
    HeightForForm dg (eH X dg S j (x j)) (euc _) ≤ c * mu (card (T.G j × (S.P j × Bool)))}
  supClosed' := by
    rintro _ ⟨x, c, rfl, hx⟩ _ ⟨y, c', rfl, hy⟩
    refine ⟨x ⊔ y, c + c' + C, SupHomClass.map_sup _ _ _, (hx.and hy).mono fun j ⟨a, b⟩ => ⟨(FiniteLevelFamilySublattice A S j).supClosed a.1 b.1, ?_⟩⟩
    have wx : A.Word (eH X dg S j (x j)) := word_familySubobject X dg a.1
    have wy : A.Word (eH X dg S j (y j)) := word_familySubobject X dg b.1
    have := H.sup_inf _ _ _ wx wy euclideanForm_posDef
    have := (H.plain _ (Arith.word_inf wx wy)).1
    have := dg.nonpos _ (Arith.word_inf wx wy)
    rw [Pi.sup_apply, SupHomClass.map_sup]
    linarith [a.2, b.2]
  infClosed' := by
    rintro _ ⟨x, c, rfl, hx⟩ _ ⟨y, c', rfl, hy⟩
    refine ⟨x ⊓ y, c + c' + C, InfHomClass.map_inf _ _ _, (hx.and hy).mono fun j ⟨a, b⟩ => ⟨(FiniteLevelFamilySublattice A S j).infClosed a.1 b.1, ?_⟩⟩
    have wx : A.Word (eH X dg S j (x j)) := word_familySubobject X dg a.1
    have wy : A.Word (eH X dg S j (y j)) := word_familySubobject X dg b.1
    have := H.sup_inf _ _ _ wx wy euclideanForm_posDef
    have := (H.plain _ (Arith.word_sup wx wy)).1
    have := dg.nonpos _ (Arith.word_sup wx wy)
    rw [Pi.inf_apply, InfHomClass.map_inf]
    linarith [a.2, b.2]

theorem ht_step (X : LimitLatticeCrossStatement) (Ta : TauLaws dg) {C : ℝ} (H : HtLaws dg C) {j} {x : S.PlaceFamilyLattice A j}
    (h : ∀ p, x p ∈ A.steps) : HeightForForm dg (eF S j x) (euc _) ≤ (1 + C) * mu (card (T.G j × (S.P j × Bool))) := by
  have h₁ := (H.plain _ (word_familySubobject X dg (x := x) fun p => Arith.word_step (h p))).2
  have h₂ : ∑ _q : S.P j × Bool, -(card (T.G j) : ℝ) ≤ dg.deg (eF S j x) := by
    refine le_trans ?_ (Ta.deg_pi (fun p : S.P j × Bool => ioG (T.π j) (x p.1))
      fun p => (X dg _).word _ (Arith.word_step (h p.1))).ge
    exact Finset.sum_le_sum fun q _ => (X dg _).deg _ (h q.1)
  have h₃ := le_mu (card (T.G j × (S.P j × Bool)))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₂
  have h₄ : (card (T.G j × (S.P j × Bool)) : ℝ) = card (T.G j) * card (S.P j × Bool) := by
    rw [card_prod]; push_cast; rfl
  linarith

theorem off_words (h : Head) (X : LimitLatticeCrossStatement) (V : LatV W S) (t : S.Mat) (N : ℕ → Type) [∀ j, Fintype (N j)]
    (k : ∀ j, S.P j → N j → T.G j) (c : ∀ j, S.P j → N j → ℂ) (ht : Tame t)
    (ho : Off t (fun j p => ∑ n, c j p n • rightTranslationMatrix₂ ℂ (k j p n))) (x z : ∀ j, S.PlaceFamilyLattice A j) (hx : ∀ j, x j ∈ FiniteLevelFamilySublattice A S j)
    (hz : ∀ j, z j ∈ FiniteLevelFamilySublattice A S j) (l : ∀ j p n, mvS (T.π j (k j p n)) (x j p) ≤ z j p) :
    V.act t (V.Λ.cls fun j => Obj.plain (eF S j (x j))) ≤ V.Λ.cls fun j => Obj.plain (eF S j (z j)) := by
  obtain ⟨-, -, K, h⟩ := h
  obtain ⟨-, ⟨C₀, -, Fl⟩, h⟩ := h A dg
  have LL := (h S.s).2
  have M := morLaws formLaws A
  have ax := Scale.Adm.plain (k := S.amb) M (S := fun j => eF S j (x j)) (.of_forall fun j => word_familySubobject X dg (hx j))
  have az := Scale.Adm.plain (k := S.amb) M (S := fun j => eF S j (z j)) (.of_forall fun j => word_familySubobject X dg (hz j))
  obtain ⟨tm, e⟩ := V.act_eq t ht
  rw [e, LL.map_cls _ _ _ _ tm ax]
  obtain ⟨C, hC, ho⟩ := ho
  refine ValLat.le_of_rel (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  have : ∀ j, ∃ (m : ℕ) (b : Matrix (Fin m) (T.G j × (S.P j × Bool)) ℝ), (∀ p, ∃ b : Matrix (T.G j) (T.G j) ℂ,
      (b.rank : ℝ) ≤ ε * card (T.G j) ∧ CBdOn (C * S.s.et j - S.s.r j) (t j p - ∑ n, c j p n • rightTranslationMatrix₂ ℂ (k j p n)) b) →
      (m : ℝ) ≤ ε * S.s.w j ∧ Obj.MorOn (S.s.r j) ((C + 2) * S.s.et j)
        ((Obj.plain (eF S j (x j))).map (realMatrixOfComplexFamily (t j))) (Obj.plain (eF S j (z j))) b := fun j => by
    by_cases hb : ∀ p, ∃ b : Matrix (T.G j) (T.G j) ℂ, (b.rank : ℝ) ≤ ε * card (T.G j) ∧
      CBdOn (C * S.s.et j - S.s.r j) (t j p - ∑ n, c j p n • rightTranslationMatrix₂ ℂ (k j p n)) b
    swap
    · exact ⟨0, 0, fun h' => absurd h' hb⟩
    choose b hr hb using hb
    have Xj := X dg (T.π j)
    obtain ⟨f, hf⟩ := Xj.hom
    obtain ⟨m, b', hm, hb'⟩ := Xj.rows b
    have het := S.s.et_ge j
    refine ⟨m, b', fun _ => ⟨?_, morOn_mono (h := C * S.s.et j + 2)
      (M.ok_map _ (M.admissible_plain (word_familySubobject X dg (hx j)))) (by linarith) ?_⟩⟩
    · have h₁ : (m : ℝ) ≤ 2 * ∑ p, ((b p).rank : ℝ) := by exact_mod_cast hm
      have h₂ := Finset.sum_le_sum (s := Finset.univ) fun p _ => hr p
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₂
      rw [S.w_eq, card_prod, card_prod, card_bool]
      push_cast
      linarith
    · refine (Fl ℚ).off_fam (fun p n => rightTranslationMatrix₂ ℚ (k j p n)) (c j) _ _ _ b' _ _ (S.s.r_pos j).le (by positivity)
        (fun p n => ?_) fun v hv => ?_
      · rw [Xj.prm, ← hf, ← hf]
        exact OrderHomClass.mono f (l j p n)
      · simp only [Xj.cast]
        rw [← (K ℚ).real_sub]
        exact hb' _ _ hb v hv
  choose m b hb using this
  have ho' := (Wc.ev (S := S)).2 (ho ε hε)
  refine LL.off V.Λ (fun j => (Obj.plain (eF S j (x j))).map (realMatrixOfComplexFamily (t j))) _ (fun j => Fin (m j)) (fun j => b j) (C + 2) ε (ax.map M _) az (by positivity)
    (ho'.mono fun j a => (hb j a).2) fun c' hc' => ho'.mono fun j a => ?_
  rw [card_fin]
  exact (hb j a).1.trans (mul_le_mul_of_nonneg_right hc'.le (S.s.w_pos j).le)
end Wc

open Wc in
theorem nonempty_familyLattice (h : Head) (X : LimitLatticeCrossStatement) {A : Arith} {dg : Degree A} {T : Tower} {W : LatW dg T} {S : T.Sight}
    (V : LatV W S) : Nonempty (LatF V) := by
  obtain ⟨Ta, ⟨C, H, Fl⟩, h'⟩ := h.2.2.2 A dg
  have LL := (h' S.s).2
  have M := morLaws formLaws A
  obtain ⟨N, _, ⟨U⟩⟩ := RkLat.exists_ultra T.U (S.PlaceFamilyLattice A) 1 fun j => (mass_finiteLevelFamilies_eq_one j).le
  let Us : RkLat.IsUltra S.s.U (S.PlaceFamilyLattice A) N := ⟨U.cls, U.surj, by rw [S.U_eq]; exact U.val_cls, by rw [S.U_eq]; exact U.bdd⟩
  have hμ : ∀ c, S.s.NormalizedTendsto (fun j => c * mu (card (T.G j × (S.P j × Bool)))) 0 := S.amb.sm.mu
  obtain ⟨red, hv, hc, hl⟩ := LL.red V.Λ (fun j => Obj.top A _) (S.PlaceFamilyLattice A) N Us (eH X dg S) (FiniteLevelFamilySublattice A S) _
    (Scale.Adm.top M _) (hμ C) (.of_forall fun j => ⟨DF_dense j, fun x hx => ⟨word_familySubobject X dg hx, by
      rw [mul_assoc, ← length_familySubobject_eq_mul_val X dg]
      exact (Fl ℚ).even_plain _ _ _ (S.s.r_pos j).le (word_familySubobject X dg hx)⟩⟩)
  have hc' : ∀ x : ∀ j, S.PlaceFamilyLattice A j, (∀ᶠ j in (T.U : Filter ℕ), x j ∈ FiniteLevelFamilySublattice A S j) →
      red (U.cls x) = V.Λ.cls fun j => Obj.plain (eF S j (x j)) := fun x hx => hc x ((Wc.ev (S := S)).2 hx)
  have off : ∀ t (N : ℕ → Type) [∀ j, Fintype (N j)] (k : ∀ j, S.P j → N j → T.G j) (c : ∀ j, S.P j → N j → ℂ),
      Tame t → Off t (fun j p => ∑ n, c j p n • rightTranslationMatrix₂ ℂ (k j p n)) → ∀ x z : ∀ j, S.PlaceFamilyLattice A j,
      (∀ j p n, mvS (T.π j (k j p n)) (x j p) ≤ z j p) → V.act t (red (U.cls x)) ≤ red (U.cls z) := by
    intro t N _ k c ht ho x z l
    choose x' z' wx wz l' rx rz using fun j p =>
      exists_words (fun n => T.π j (k j p n)) (l j p) (δ := 1 / ((j : ℝ) + 1)) (by positivity)
    have h₁ : U.cls x ≤ U.cls x' := cls_le U fun j => rel_le (rx j)
    have h₂ : U.cls z' ≤ U.cls z := cls_le U fun j => rel_le (rz j)
    refine ((V.act t).monotone (red.monotone h₁)).trans (le_trans ?_ (red.monotone h₂))
    rw [hc' x' (.of_forall wx), hc' z' (.of_forall wz)]
    exact off_words h X V t N k c ht ho x' z' wx wz l'
  refine ⟨{ N := N, U := U, red := red, red_val := hv, red_top := ?_, K := SmallHeightFamilyClasses X H U, step_mem := fun x hx => ?_,
            red_inf := ?_, const := fun x hx => ?_, off := off, prm := fun k x => ?_ }⟩
  · refine RkLat.eq_top_of_val ?_
    rw [V.mass_one, hv]
    exact (tendsto_nhds_unique U.tendsto_mass (by simpa only [mass_finiteLevelFamilies_eq_one] using tendsto_const_nhds)).ge
  · exact ⟨x, 1 + C, rfl, hx.mono fun j a => ⟨fun p => Arith.word_step (a p), ht_step X Ta H a⟩⟩
  · rintro _ ⟨x, c, rfl, hx⟩ _ ⟨y, c', rfl, hy⟩
    refine (hl x y ((Wc.ev (S := S)).2 ((hx.and hy).mono fun j a => ⟨a.1.1, a.2.1⟩)) fun ε hε => ?_).2
    filter_upwards [(Wc.ev (S := S)).2 hx, (Wc.ev (S := S)).2 hy, (hμ (c + c')).eventually_le hε] with j a b d
    have w₁ := word_familySubobject X dg ((FiniteLevelFamilySublattice A S j).supClosed a.1 b.1)
    have w₂ := word_familySubobject X dg ((FiniteLevelFamilySublattice A S j).infClosed a.1 b.1)
    have := (H.plain _ w₁).1
    have := (H.plain _ w₂).1
    have := dg.nonpos _ w₁
    have := dg.nonpos _ w₂
    have a' : HeightForForm dg (eF S j (x j)) (euc _) ≤ _ := a.2
    have b' : HeightForForm dg (eF S j (y j)) (euc _) ≤ _ := b.2
    change HeightForForm dg (eF S j (x j)) (euc _) + HeightForForm dg (eF S j (y j)) (euc _) - HeightForForm dg (eF S j (x j ⊔ y j)) (euc _) -
      HeightForForm dg (eF S j (x j ⊓ y j)) (euc _) ≤ _
    linarith
  · have hD : ∀ᶠ j in (T.U : Filter ℕ), (show S.PlaceFamilyLattice A j from fun _ => x j) ∈ FiniteLevelFamilySublattice A S j := hx.mono fun j a _ => a
    obtain ⟨ad, e⟩ := V.red_cls (fun j => W.io j (x j)) (hx.mono fun j a => by
      rw [W.embed_inclusion]; exact Arith.word_pi fun _ => (X dg _).word _ a)
    refine (ValLat.eq_of_le_of_val_le ?_ ?_).symm
    · rw [e, hc' _ hD]
      refine V.Λ.le_of_mor _ _ ad (Scale.Adm.plain M ((Wc.ev (S := S)).2 (hD.mono fun j a => word_familySubobject X dg a)))
        (Scale.Mor.const M ad zero_le_one (.of_forall fun j => ?_))
      rw [W.embed_inclusion]
      exact (Fl _).ext_fam _ _ _ _ (S.places j)
    · rw [hv, V.red_val, W.U.val_cls]
      refine (U.val_cls _).le.trans ?_
      exact (congrArg _ (funext fun j => (val_const j (x j)).trans (W.io_val j _).symm)).le
  · classical
    have ht : Tame (S := S) fun j p => rightTranslationMatrix₂ ℂ (k j p) := ⟨0, le_rfl, .of_forall fun j p => by
      rw [zero_mul]
      exact ⟨((X dg (T.π j)).tame _).1, _, ((X dg (T.π j)).tame _).2, ((X dg (T.π j)).tame _).1⟩⟩
    refine ValLat.eq_of_le_of_val_le (off _ (fun _ => Unit) (fun j p _ => k j p) (fun _ _ _ => 1) ht
      ⟨0, le_rfl, fun ε hε => .of_forall fun j p => ⟨0, by simp; positivity, fun v _ => by simp; positivity⟩⟩
      x _ fun _ _ _ => le_rfl) ?_
    rw [V.act_val, hv, hv]
    refine ((U.val_cls _).trans (Eq.trans (congrArg _ (funext fun j => ?_)) (U.val_cls _).symm)).le
    exact congrArg (fun a => (S.wt j).1 * a) (Finset.sum_congr rfl fun p _ => val_mvS _ (x j p))

end HeightLimitLattices
