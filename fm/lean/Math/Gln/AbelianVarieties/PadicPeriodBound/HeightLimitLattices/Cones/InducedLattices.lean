import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.InducedFiniteLevel

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open FiniteLengthSystem PP Tower Tower.Sight
namespace Gr
variable {A : Arith} {dg : Degree A} {R : Reg}

theorem exists_induced_lattice_map (h : Head) (Z : Lat0 dg R) (W : LatW dg R.tower) : ∃ io : ∀ j, LengthPreservingMonotoneMap (T0 A R j) (W.Tj j),
    (∀ j, (io j).Inf) ∧ (∀ j x, W.e j ((io j).f x) = ext (R.L j) (ioS (R.π j) (x ()))) ∧
    ∀ x ∈ Z.g.K Z.U, (um Z.U W.U io).f x ∈ W.K := by
  obtain ⟨Ta, ⟨C, H, F⟩, -⟩ := h.2.2.2 A dg
  have hC : 0 ≤ C := zero_le_one.trans H.one_le
  have hle : ∀ j x y, W.e j x ≤ W.e j y → x ≤ y := fun j x y l => inf_eq_left.1
    (ValLat.eq_of_le_of_val_le inf_le_left (by rw [W.val_e, W.val_e, InfHomClass.map_inf, inf_eq_left.2 l]))
  choose io hio using fun j (S : T0 A R j) =>
    (show ext (R.L j) (ioS (R.π j) (S ())) ∈ Set.range (W.e j) from (W.range_e j).ge ((F (R.L j)).ext_stable _ _))
  have hv : ∀ j x, val (io j x) = val x := fun j x => by
    have a : (card (R.G j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
    have b : (card (R.σ j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
    have c : (card (B (R.L j)) : ℝ) ≠ 0 := (Wb.card_pos R.tower j).2.ne'
    rw [W.val_e, hio, ext, length_pi₂, length_inducedSub, val_eq_inv_card_mul_length, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change ((card ((R.G j × R.σ j) × B (R.L j)) : ℕ) : ℝ)⁻¹ * _ = _
    rw [card_prod, card_prod]
    push_cast
    field_simp
  let e : ∀ j, LengthPreservingMonotoneMap (T0 A R j) (W.Tj j) := fun j =>
    { f := ⟨io j, fun x y l => hle j _ _ (by rw [hio, hio]; exact Sub.pi_mono fun _ => inducedSub_mono (l ()))⟩
      hv := hv j
      ht := top_le_iff.1 (hle j _ _ (by
        change _ ≤ W.e j (io j ⊤)
        rw [hio]
        intro x _
        refine Sub.mem_pi.2 fun _ => mem_inducedSub.2 fun g => ?_
        change _ ∈ ((A.act.hom _).app _ ⊤).1
        rw [Hom.app_top]; trivial)) }
  refine ⟨e, fun j x y => ?_, hio, ?_⟩
  · have : W.e j (io j (x ⊓ y)) = W.e j (io j x ⊓ io j y) := by
      rw [InfHomClass.map_inf, hio, hio, hio]
      exact (congrArg (ext (R.L j)) (inducedSub_inf (x ()) (y ()))).trans (Sub.pi_inf _ _)
    exact le_antisymm (hle j _ _ this.le) (hle j _ _ this.ge)
  · rintro _ ⟨x, a, rfl, hx⟩
    obtain ⟨c, hc⟩ := R.tower.small
    refine (W.mem_K _).2 ⟨_, |a| + C * (2 * c), (ultraproductMap_class Z.U W.U e x).symm, ?_⟩
    filter_upwards [hc, hx] with j b hx
    have b : Wa.Bud (R.L j) (R.G j × R.σ j) c (R.H j) := ⟨R.tower.H_ge j, b.1, b.2⟩
    obtain ⟨w, d⟩ := (Z.low _ _ _).1 hx
    change A.Word (W.e j (io j (x j))) ∧ HeightForForm dg (W.e j (io j (x j))) (EmbeddingNormSqForm (R.L j) (R.G j × R.σ j)) ≤
      _ * (R.H j * card ((R.G j × R.σ j) × B (R.L j)))
    rw [hio]
    refine ⟨Arith.word_pi fun _ => word_inducedSub w, ?_⟩
    have h1 := (F (R.L j)).upper _ (ioS (R.π j) (x j ())) _ b.small (word_inducedSub w)
    have h2 := mul_le_mul_of_nonneg_left b.errorTerm_le_two_mul hC
    have h0 := R.H₀_ge j
    have h3 : -dg.deg (x j ()) ≤ |a| * (R.H j * card (R.σ j)) := d.trans
      (mul_le_mul (le_abs_self a) (mul_le_mul_of_nonneg_right (R.H₀_le j) (Nat.cast_nonneg _)) (by positivity) (abs_nonneg a))
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ card (B (R.L j)) * card (R.G j) by positivity)
    have h5 : (card ((R.G j × R.σ j) × B (R.L j)) : ℝ) = card (R.G j) * card (R.σ j) * card (B (R.L j)) := by
      rw [card_prod, card_prod]; push_cast; rfl
    rw [deg_inducedSub Ta w] at h1
    have h6 : |a| * (R.H j * card ((R.G j × R.σ j) × B (R.L j))) =
      card (B (R.L j)) * card (R.G j) * (|a| * (R.H j * card (R.σ j))) := by rw [h5]; ring
    linarith

variable {S : R.tower.Sight}
instance (j) : Nonempty (S.P j) := card_pos_iff.1 (Nat.cast_pos.1 (S.card_pos j))
abbrev InducedPlaceFamilyLattice (A : Arith) (S : R.tower.Sight) := MeanLengthFamily S.P (T0 A R)
def eF (j : ℕ) (x : InducedPlaceFamilyLattice A S j) : A.M.Sub ((R.G j × R.σ j) × (S.P j × Bool)) := fam fun p => ioS (R.π j) (x p ())
def eH (A : Arith) (S : R.tower.Sight) (j : ℕ) : LatticeHom (InducedPlaceFamilyLattice A S j) (A.M.Sub ((R.G j × R.σ j) × (S.P j × Bool))) where
  toFun := eF j
  map_sup' x y := (congrArg Sub.pi (funext fun p : S.P j × Bool => inducedSub_sup (π := R.π j) (x p.1 ()) (y p.1 ()))).trans
    (Sub.pi_sup _ _)
  map_inf' x y := (congrArg Sub.pi (funext fun p : S.P j × Bool => inducedSub_inf (π := R.π j) (x p.1 ()) (y p.1 ()))).trans
    (Sub.pi_inf _ _)
def DF (A : Arith) (S : R.tower.Sight) (j : ℕ) : Sublattice (InducedPlaceFamilyLattice A S j) where
  carrier := {x | ∀ p u, A.Word (x p u)}
  supClosed' x a y b p u := Arith.word_sup (S := x p u) (S' := y p u) (a p u) (b p u)
  infClosed' x a y b p u := Arith.word_inf (S := x p u) (S' := y p u) (a p u) (b p u)
theorem DF_dense (j) : ValLat.cl (DF A S j : Set (InducedPlaceFamilyLattice A S j)) = Set.univ := FamT.dense closure_words_eq_univ
theorem word_familySubobject {j} {x : InducedPlaceFamilyLattice A S j} (h : x ∈ DF A S j) : A.Word (eF j x) :=
  Arith.word_pi (S := fun p : S.P j × Bool => ioS (R.π j) (x p.1 ())) fun p => word_inducedSub (h p.1 ())
theorem w_eq (j) : S.s.w j = card (R.G j) * card (R.σ j) * (card (S.P j) * 2) := by
  rw [S.w_eq]
  change ((card ((R.G j × R.σ j) × (S.P j × Bool)) : ℕ) : ℝ) = _
  simp only [card_prod, card_bool]
  push_cast; rfl
theorem length_familySubobject_eq_mul_val (j) (x : InducedPlaceFamilyLattice A S j) : lg (eF j x) = S.s.w j * val x := by
  have a := (S.card_pos j).ne'
  have b : (card (R.σ j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
  rw [eF, fam, length_pi₂, FamT.val_def, w_eq]
  simp only [length_inducedSub, Fintype.sum_prod_type, val_eq_inv_card_mul_length, weightAux, Finset.sum_const, Finset.card_univ, card_bool,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  field_simp
theorem neg_deg_family_le (Ta : TauLaws dg) {j} {x : InducedPlaceFamilyLattice A S j} {c : ℝ}
    (h : ∀ p, A.Word (x p ()) ∧ -dg.deg (x p ()) ≤ c * card (R.σ j)) : -dg.deg (eF j x) ≤ c * S.s.w j := by
  rw [eF, fam, Ta.deg_pi (fun p : S.P j × Bool => ioS (R.π j) (x p.1 ())) fun p => word_inducedSub (h p.1).1, ← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum (g := fun _ => card (R.G j) * (c * card (R.σ j))) fun p _ => ?_).trans_eq ?_
  · rw [deg_inducedSub Ta (h p.1).1, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (h p.1).2 (Nat.cast_nonneg _)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w_eq, card_prod, card_bool]
    push_cast; ring

theorem off_words (h : Head) {W : LatW dg R.tower} (V : LatV W S) (t : S.Mat) (N : ℕ → Type) [∀ j, Fintype (N j)]
    (u : ∀ j, S.P j → N j → Matrix (R.G j × R.σ j) (R.G j × R.σ j) ℚ) (c : ∀ j, S.P j → N j → ℂ) (ht : Tame t)
    (ho : Off t (fun j p => ∑ n, c j p n • (u j p n).map fun q => (q : ℂ))) (x z : ∀ j, InducedPlaceFamilyLattice A S j) (hx : ∀ j, x j ∈ DF A S j)
    (hz : ∀ j, z j ∈ DF A S j) (l : ∀ j p n, (ioS (R.π j) (x j p ())).map (u j p n) ≤ ioS (R.π j) (z j p ())) :
    V.act t (V.Λ.cls fun j => Obj.plain (eF j (x j))) ≤ V.Λ.cls fun j => Obj.plain (eF j (z j)) := by
  obtain ⟨-, -, K, h⟩ := h
  obtain ⟨-, ⟨C₀, -, Fl⟩, h⟩ := h A dg
  have LL := (h S.s).2
  have M := morLaws formLaws A
  have ax := Scale.Adm.plain (k := S.amb) M (S := fun j => eF j (x j)) (.of_forall fun j => word_familySubobject (hx j))
  have az := Scale.Adm.plain (k := S.amb) M (S := fun j => eF j (z j)) (.of_forall fun j => word_familySubobject (hz j))
  obtain ⟨tm, e⟩ := V.act_eq t ht
  rw [e, LL.map_cls _ _ _ _ tm ax]
  obtain ⟨C, hC, ho⟩ := ho
  refine ValLat.le_of_rel (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  have : ∀ j, ∃ (m : ℕ) (b : Matrix (Fin m) ((R.G j × R.σ j) × (S.P j × Bool)) ℝ),
      (∀ p, ∃ b : Matrix (R.G j × R.σ j) (R.G j × R.σ j) ℂ, (b.rank : ℝ) ≤ ε * card (R.G j × R.σ j) ∧
        CBdOn (C * S.s.et j - S.s.r j) (t j p - ∑ n, c j p n • (u j p n).map fun q => (q : ℂ)) b) →
      (m : ℝ) ≤ ε * S.s.w j ∧ Obj.MorOn (S.s.r j) ((C + 2) * S.s.et j)
        ((Obj.plain (eF j (x j))).map (realMatrixOfComplexFamily (t j))) (Obj.plain (eF j (z j))) b := fun j => by
    by_cases hb : ∀ p, ∃ b : Matrix (R.G j × R.σ j) (R.G j × R.σ j) ℂ, (b.rank : ℝ) ≤ ε * card (R.G j × R.σ j) ∧
      CBdOn (C * S.s.et j - S.s.r j) (t j p - ∑ n, c j p n • (u j p n).map fun q => (q : ℂ)) b
    swap
    · exact ⟨0, 0, fun h' => absurd h' hb⟩
    choose b hr hb using hb
    obtain ⟨m, b', hm, hb'⟩ := Wc.rows b
    have het := S.s.et_ge j
    refine ⟨m, b', fun _ => ⟨?_, Wc.morOn_mono (h := C * S.s.et j + 2)
      (M.ok_map _ (M.admissible_plain (word_familySubobject (hx j)))) (by linarith) ?_⟩⟩
    · have h₁ : (m : ℝ) ≤ 2 * ∑ p, ((b p).rank : ℝ) := by exact_mod_cast hm
      have h₂ := Finset.sum_le_sum (s := Finset.univ) fun p _ => hr p
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_prod] at h₂
      rw [w_eq]
      push_cast at h₂
      linarith
    · refine (Fl ℚ).off_fam (u j) (c j) _ _ _ b' _ _ (S.s.r_pos j).le (by positivity) (l j) fun v hv => ?_
      rw [← (K ℚ).real_sub]
      exact hb' _ _ hb v hv
  choose m b hb using this
  have ho' := (Wc.ev (S := S)).2 (ho ε hε)
  refine LL.off V.Λ (fun j => (Obj.plain (eF j (x j))).map (realMatrixOfComplexFamily (t j))) _ (fun j => Fin (m j)) (fun j => b j) (C + 2) ε
    (ax.map M _) az (by positivity) (ho'.mono fun j a => (hb j a).2) fun c' hc' => ho'.mono fun j a => ?_
  rw [card_fin]
  exact (hb j a).1.trans (mul_le_mul_of_nonneg_right hc'.le (S.s.w_pos j).le)

end Gr
end HeightLimitLattices
