import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.InducedLattices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open FiniteLengthSystem PP Tower Tower.Sight
namespace Gr
variable {A : Arith} {dg : Degree A} {R : Reg} {S : R.tower.Sight}

theorem rep_word0 (Z : Lat0 dg R) (z : Z.N) : ∃ x, Z.U.cls x = z ∧ ∀ j u, A.Word (x j u) := by
  obtain ⟨y, rfl⟩ := Z.U.surj z
  choose x hx hd using fun j => (closure_words_eq_univ.ge (Set.mem_univ (y j))) (1 / ((j : ℝ) + 1)) (by positivity)
  refine ⟨x, (ValLat.eq_of_d1 (tendsto_nhds_unique (Z.U.tendsto_d1 y x) ?_)).symm, hx⟩
  exact squeeze_zero (fun _ => ValLat.d1_nonneg _ _) (fun j => (hd j).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left R.le)

theorem exists_red (h : Head) (Z : Lat0 dg R) {W : LatW dg R.tower} (V : LatV W S) (hH : ∀ j, R.H₀ j ≤ S.s.et j)
    (io : ∀ j, LengthPreservingMonotoneMap (T0 A R j) (W.Tj j)) (hio : ∀ j x, W.e j ((io j).f x) = ext (R.L j) (ioS (R.π j) (x ())))
    {N : Type} [RkLat N] (U : RkLat.IsUltra R.U (InducedPlaceFamilyLattice A S) N) : ∃ r : LengthPreservingMonotoneMap N V.Λ.W,
    (∀ x ∈ (Z.g.fam S.P).K U, ∀ y ∈ (Z.g.fam S.P).K U, r.f (x ⊓ y) = r.f x ⊓ r.f y) ∧
    (∀ x, V.red ((um Z.U W.U io).f x) = r.f ((um Z.U U (diag S.P (T0 A R))).f x)) ∧
    ∀ θ (N : ℕ → Type) [∀ j, Fintype (N j)] (k : ∀ j, S.P j → N j → R.G j) (t : ∀ j, N j → Matrix (R.σ j) (R.σ j) ℤ)
      (c : ∀ j, S.P j → N j → ℂ), Tame θ → Off θ (fun j p => ∑ n, c j p n • kr ℂ (k j p n) (intCastMatrix₂ ℂ (t j n))) →
      (∀ j n, IsUnit (intCastMatrix₂ ℚ (t j n))) → ∀ x z : ∀ j, InducedPlaceFamilyLattice A S j,
      (∀ j p n, (mvV A.toLeveledPartitionPartyModel (R.π j (k j p n)⁻¹) (intCastMatrix₂ ℚ (t j n))).f (x j p) ≤ z j p) →
      V.act θ (r.f (U.cls x)) ≤ r.f (U.cls z) := by
  obtain ⟨Ta, ⟨C, H, Fl⟩, h'⟩ := h.2.2.2 A dg
  have LL := (h' S.s).2
  have M := morLaws formLaws A
  let Us : RkLat.IsUltra S.s.U (InducedPlaceFamilyLattice A S) N := ⟨U.cls, U.surj, by rw [S.U_eq]; exact U.val_cls, by rw [S.U_eq]; exact U.bdd⟩
  have hμ : ∀ c, S.s.NormalizedTendsto (fun j => c * mu (card ((R.G j × R.σ j) × (S.P j × Bool)))) 0 := S.amb.sm.mu
  obtain ⟨red, hv, hc, hl⟩ := LL.red V.Λ (fun j => Obj.top A _) (InducedPlaceFamilyLattice A S) N Us (eH A S) (DF A S) _
    (Scale.Adm.top M _) (hμ C) (.of_forall fun j => ⟨DF_dense j, fun x hx => ⟨word_familySubobject hx, by
      rw [mul_assoc, ← length_familySubobject_eq_mul_val]
      exact (Fl ℚ).even_plain _ _ _ (S.s.r_pos j).le (word_familySubobject hx)⟩⟩)
  have hc' : ∀ x : ∀ j, InducedPlaceFamilyLattice A S j, (∀ j, x j ∈ DF A S j) →
      red (U.cls x) = V.Λ.cls fun j => Obj.plain (eF j (x j)) := fun x hx => hc x (.of_forall hx)
  have cst : ∀ x, V.red ((um Z.U W.U io).f x) = red ((um Z.U U (diag S.P (T0 A R))).f x) := fun x => by
    refine ValLat.eq_of_le_of_val_le ?_ (by rw [hv, V.red_val, LengthPreservingMonotoneMap.hv, LengthPreservingMonotoneMap.hv])
    obtain ⟨x, rfl, hx⟩ := rep_word0 Z x
    have hD : ∀ j, (diag S.P (T0 A R) j).f (x j) ∈ DF A S j := fun j _ u => hx j u
    obtain ⟨ad, e⟩ := V.red_cls (fun j => (io j).f (x j)) (.of_forall fun j => by
      rw [hio]; exact Arith.word_pi fun _ => word_inducedSub (hx j ()))
    rw [ultraproductMap_class, ultraproductMap_class, e, hc' _ hD]
    refine V.Λ.le_of_mor _ _ ad (Scale.Adm.plain M (.of_forall fun j => word_familySubobject (hD j)))
      (Scale.Mor.const M ad zero_le_one (.of_forall fun j => ?_))
    rw [hio]
    exact (Fl _).ext_fam _ _ _ _ (S.places j)
  refine ⟨⟨red, hv, ?_⟩, ?_, cst, ?_⟩
  · rw [← (um Z.U U (diag S.P (T0 A R))).ht, ← cst, LengthPreservingMonotoneMap.ht, V.red_top]
  · rintro _ ⟨x, c, rfl, hx⟩ _ ⟨y, c', rfl, hy⟩
    have wd : ∀ {c j} {x : InducedPlaceFamilyLattice A S j}, x ∈ (Z.g.fam S.P).Low c j → x ∈ DF A S j ∧
        HeightForForm dg (eF j x) (euc _) ≤ (|c| + C) * er (S.s.et j) (card ((R.G j × R.σ j) × (S.P j × Bool))) := fun {c j x} a => by
      have d : x ∈ DF A S j := fun p _ => ((Z.low _ _ _).1 (a p)).1
      have h0 := R.H₀_ge j
      have h1 := neg_deg_family_le Ta (x := x) (c := |c| * S.s.et j) fun p => ⟨d p (), ((Z.low _ _ _).1 (a p)).2.trans (by
        rw [mul_assoc]
        exact mul_le_mul (le_abs_self c) (mul_le_mul_of_nonneg_right (hH j) (Nat.cast_nonneg _)) (by positivity) (abs_nonneg c))⟩
      have h2 := (H.plain _ (word_familySubobject d)).2
      have h3 : S.s.w j = card ((R.G j × R.σ j) × (S.P j × Bool)) := S.w_eq j
      have h4 := mul_nonneg (abs_nonneg c) (mu_nonneg (card ((R.G j × R.σ j) × (S.P j × Bool))))
      have h5 := mul_nonneg (zero_le_one.trans H.one_le) (mul_pos (S.s.et_pos j) (S.s.w_pos j)).le
      refine ⟨d, ?_⟩
      rw [er, ← h3]
      linarith
    refine (hl x y ((Wc.ev (S := S)).2 ((hx.and hy).mono fun j a => ⟨(wd a.1).1, (wd a.2).1⟩)) fun ε hε => ?_).2
    filter_upwards [(Wc.ev (S := S)).2 hx, (Wc.ev (S := S)).2 hy,
      (Scale.NormalizedTendsto.mul₀ S.amb.sm (|c| + C + (|c'| + C))).eventually_le hε] with j a b d
    have a := wd a
    have b := wd b
    have w₁ := word_familySubobject ((DF A S j).supClosed a.1 b.1)
    have w₂ := word_familySubobject ((DF A S j).infClosed a.1 b.1)
    have := (H.plain _ w₁).1
    have := (H.plain _ w₂).1
    have := dg.nonpos _ w₁
    have := dg.nonpos _ w₂
    change _ * er (S.s.et j) (card ((R.G j × R.σ j) × (S.P j × Bool))) ≤ _ at d
    change HeightForForm dg (eF j (x j)) (euc _) + HeightForForm dg (eF j (y j)) (euc _) - HeightForForm dg (eF j (x j ⊔ y j)) (euc _) -
      HeightForForm dg (eF j (x j ⊓ y j)) (euc _) ≤ _
    linarith [a.2, b.2]
  · intro θ N _ k t c ht ho hu x z l
    choose x' wx z' wz l' rx rz using fun j => exists_dense (DF A S j) (fun _ _ => Arith.word_bot) (DF_dense j)
      (fun n : N j => famV (P := fun _ => S.P j) (T := fun _ => T0 A R j) (T' := fun _ => T0 A R j)
        (fun _ p => mvV A.toLeveledPartitionPartyModel (R.π j (k j p n)⁻¹) (intCastMatrix₂ ℚ (t j n))) 0)
      (fun n x hx p _ => Arith.word_map _ (Arith.word_act _ (hx p ()))) (x := x j) (z := z j)
      (fun n p => l j p n) (δ := 1 / ((j : ℝ) + 1)) (by positivity)
    have h₁ : U.cls x ≤ U.cls x' := Wc.cls_le (T := R.tower) U rx
    have h₂ : U.cls z' ≤ U.cls z := Wc.cls_le (T := R.tower) U rz
    refine ((V.act θ).monotone (red.monotone h₁)).trans (le_trans ?_ (red.monotone h₂))
    rw [hc' x' wx, hc' z' wz]
    refine off_words h V θ N (fun j p n => kr ℚ (k j p n) (intCastMatrix₂ ℚ (t j n))) c ht (by simpa only [translationKronecker_cast] using ho)
      x' z' wx wz fun j p n => (map_translationKronecker_inducedSub_le _ _ _).trans (inducedSub_mono ?_)
    have := l' j n p ()
    rw [← invertibleReplacement_eq_of_isUnit (hu j n)]
    exact this

theorem tame_translationKronecker (hH : ∀ j, R.H₀ j ≤ S.s.et j) (k : ∀ j, S.P j → R.G j) (t : ∀ j, (Matrix (R.σ j) (R.σ j) ℤ)ˣ)
    (h : Reg.IsInvertibleOfBoundedSize (P := fun _ => Bool) (fun j b => if b then (t j).1 else (t j)⁻¹.1)) :
    Tame (S := S) fun j p => kr ℂ (k j p) (intCastMatrix₂ ℂ (t j).1) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨c, hc⟩ := R.small
  refine ⟨|c| + |C|, by positivity, ?_⟩
  filter_upwards [h, hc] with j h b p
  have b : Wa.Bud (R.L j) (R.G j × R.σ j) c (R.H₀ j) := ⟨R.H₀_ge j, b.1, b.2⟩
  have l : ∀ a : ℝ, Real.exp (a * R.H₀ j) ≤ Real.exp (|a| * S.s.et j) := fun a => Real.exp_le_exp.2
    (mul_le_mul (le_abs_self a) (hH j) (zero_le_one.trans (R.H₀_ge j)) (abs_nonneg a))
  rw [add_mul]
  exact ⟨complexBoundedOn_of_entries_le (b.card_le.trans (l c)) (norm_kronecker_entry_le _ fun a b => ((h true).2 a b).trans (l C)),
    kr ℂ (k j p)⁻¹ (intCastMatrix₂ ℂ (t j)⁻¹.1), permKronecker_intCast_inv_mul _ _ (t j).inv_mul,
    complexBoundedOn_of_entries_le (b.card_le.trans (l c)) (norm_kronecker_entry_le _ fun a b => ((h false).2 a b).trans (l C))⟩

end Gr
end HeightLimitLattices
