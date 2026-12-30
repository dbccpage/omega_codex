import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.ProductOfLines.AddingLine
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.ProductOfLines.PairRank
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.Main
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.ConeSectionsCorank
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.ProjectiveSpaceAndLines
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.Twist
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.HallPencils.Main

noncomputable section

namespace FormsAsCovers.Hall.Angles.OnLines

open CategoryTheory Limits RamanujanBound RamanujanBound.Lines RamanujanBound.Axes RamanujanBound.Axes.Large Real Finset FormsAsCovers.Hall.Angles.Free
open scoped UpperHalfPlane

variable {r : ℕ} {I : Finset (Fin r)} {t d : Fin r → ℤ} {θ : ℝ}

section

variable {R : Type} [Ring R] [BigLength R]

theorem vanishes_O (a : Fin r → ℤ) (W : Val R) (i) : Vanishes i (a i - 1) ((O (lines r) R a).obj W).obj := fun b e n => by
  rw [← sub_add_cancel b a, ← cohomologyLength_twist₂]
  refine Box.vanishes (c := -1) (i := i) (.inl rfl) (fun b m e n => ?_) _ (by simp [e]) n
  have : IsEmpty (Mon (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) a (b + a)) := ⟨fun ⟨d, h⟩ => by
    have := h.nonneg (i, 0); have := h.nonneg (i, 1); have := congr_fun h.2 i
    simp [wt, Fintype.sum_prod_type_right, Pi.single_apply] at this; omega⟩
  rw [cohomologyLength_twist₂, cohomologyLength_O_eq_ite W fun i => by have := Lines.mem_box.1 m i; simp; omega, Fintype.card_eq_zero]
  simp

theorem Component.fits (c : Component R I t) {σ z} (h : IsFamily I (fun E : Lines.Part R I => E.obj) σ) (p : Positive σ)
    (m : ∀ i, (if i ∈ I then 0 else -1) ≤ t i ∧ t i ≤ 0) (l : ∑ i ∈ I, (low (z i) + π) < θ + π / 2) (u : θ < π / 2) :
    Fits (((σ z).rankFn θ).comap c.C) := by
  have := sum_le_sum (s := I) fun i _ => (top_lt (z i)).le
  refine ⟨fun Y v => ?_, fun a W n j k => ?_⟩ <;> rw [RankFn.comap_dim, dim_rankFn]
  · exact (σ z).rk_of_below (c.isBelow h (m · |>.1) z (k := -1) fun b l n _ => v b l n (by omega))
  have := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ -1 from mod_cast Int.le_sub_one_of_lt k) pi_pos.le
  refine (σ z).rk_of_above (a := θ + π / 2) (.of_iso ((p (fun i => (1 - a i).toNat) z (c.C.obj _) (fun b o q w => ?_) (θ - π / 2) (by linarith)).shift j)
    ((c.C.commShiftIso j).app _).symm)
  rw [c.cohomologyLength_forward _ b o]
  obtain w | ⟨i, e, w⟩ := w
  · exact cohomologyLength_of_obj_eq_zero _ _ (.inl w)
  · exact vanishes_O a W i _ (by have u := m i; have v := n i; simp [e] at u v ⊢; omega) _

theorem rk_base {E} (b : (base r R).below 0 E) (l : 0 < θ + π / 2) (u : θ < π / 2) : (base r R).rk θ E = cos θ * (E.obj.obj.hl 1 0).toReal := by
  have t := (base r R).cuts (-π) E
  have one : 1 ∈ box r 0 := Lines.mem_box.2 (by simp)
  have neg {a} (m) {n} (l : n < 0) := standard_above.1 t.3 a m n (by nlinarith [pi_pos, show (n : ℝ) ≤ -1 from mod_cast Int.le_sub_one_of_lt l])
  rw [← (base r R).rk_hi (a := -π) E, (base r R).rk_eq_proj ⟨standard_above.2 fun a m n k => neg m (Int.cast_lt_zero.1
    (neg_of_mul_neg_left (k.trans_lt (by linarith)) pi_pos.le)), (b.hi _).mono⟩,
    cohomologyLength_eq_add_of_cuts (E := E.obj) ⟨t.1.map (along R ∅).ι, t.2, t.3⟩ one 0, ObjectProperty.ι_obj, standard_below.1 t.2 1 one 0 (by simpa using pi_pos), zero_add]
  suffices (base r R).Z ((base r R).hi (-π) E) = (((base r R).hi (-π) E).obj.obj.hl 1 0).toReal by simp [Stability.proj, this]
  refine (sum_eq_single_of_mem 1 one fun a m n => ?_).trans ?_
  · simp [chi, fun j => cohomologyLength_eq_zero_of_eq_one_off (E := (base r R).hi (-π) E) (n := j) m fun e => (n (funext fun i => e i (by simp))).elim]
  rw [chi, finsum_eq_single _ 0 fun j n => ?_]
  · simp
  · obtain n | n := n.lt_or_gt
    · simp [neg one n]
    · simp [standard_below.1 (b.hi (-π)) 1 one j (by positivity)]

theorem rk_comap (σ : Stability (Lines.Part R (univ : Finset (Fin r)))) (E) : (σ.comap (toPart r R)).rk θ E = σ.rk θ ((toPart r R).obj E) := by
  have k (a) : (σ.comap (toPart r R)).proj θ ((σ.comap (toPart r R)).lo a E) = σ.proj θ (σ.lo a ((toPart r R).obj E)) :=
    have t := (σ.comap (toPart r R)).cuts a E
    have s : σ.Cuts a _ _ _ := ⟨t.1.map (toPart r R), t.2, t.3⟩
    ((σ.proj_additive θ).iso s.loIso).symm
  rw [Stability.rk_eq_sub, Stability.rk_eq_sub, k, k]

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {T : Type*} [Category T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]
  {σ : Stability D} {τ : Stability T} {i : T ⥤ D} {U : D ⥤ T} {s : D ⥤ D} [i.Full] [i.Faithful] [U.CommShift ℤ] [U.IsTriangulated] [s.CommShift ℤ]
  [s.IsTriangulated] [s.IsEquivalence] {z : ℍ}

theorem gain_adds [Split R] (C : (lines r).Mod R ⥤ D) [C.CommShift ℤ] [C.IsTriangulated] (L : IsLine i U s) (add : σ.Adds τ U s z) {F₀ F₁}
    (g₀ : IsGood d F₀) (g₁ : IsGood d F₁) (e₀ : F₀ = (τ.rankFn (θ - low z - π)).comap (C ⋙ s ⋙ U)) (e₁ : F₁ = (τ.rankFn (θ - top z)).comap (C ⋙ U))
    {A X} {q : _ ⟶ X} (t : IsTri (lin (lines r) d corner A) q) (b : (L.glue τ).below (θ - low z - π / 2) (C.obj X)) {B} (v : A.Hom B) :
    letI x := B.gain (‖(z : ℂ)‖ * corank d corner F₁ ·) v.tgt - B.gain (‖1 - (z : ℂ)‖ * corank d corner F₀ ·) v.tgt
    x ≤ σ.rk θ (C.obj X) ∧ ∀ {Y} (f : X ⟶ Y) (e : _ ≅ _), σ.hiπ (θ - π / 2) _ ≫ e.hom = C.map f →
      (∀ F, IsGood d F → B.gain (corank d corner F) v.tgt = F.r (q ≫ f)) → σ.rk θ (C.obj X) ≤ x := by
  have gain (g) (a : ℝ) : B.gain (a * g ·) v.tgt = a * B.gain g v.tgt := (mul_sub ..).symm
  have k {F} (g : IsGood d F) {Y} (f : X ⟶ Y) := F.onto_comp ((Presents.of_tri t).onto g) f
  rw [gain (corank d corner F₀), gain (corank d corner F₁)]
  refine ⟨?_, fun f i e w => ?_⟩
  · obtain ⟨Y, q', t'⟩ := IsTri.cone (lin (lines r) d corner B)
    obtain ⟨f, e⟩ := t.map_cone t' _ _ (lin_comm v).symm
    rw [(Presents.of_tri t').gain g₀, (Presents.of_tri t').gain g₁, ← e, k g₀, k g₁, e₀, e₁]
    exact rank_pair_le (U₀ := s ⋙ U) add (top_lt _).le b.1 b.2 (L.turns₀ _) (L.turns₁ _) b (norm_nonneg _) (norm_nonneg _)
      ((low_neg z).le.trans (top_nonneg z)) (C.map f)
  · rw [w _ g₀, w _ g₁, k g₀, k g₁, ← rank_pair_cut (U₀ := s ⋙ U) add (top_lt _).le b.1 b.2]
    simp [e₀, e₁, ← e]

end

open scoped ModuleCat.Algebra

variable (F : Type) [GaussianFoundations.Laurent.OpField F] [Algebra ℚ F] [IsHard (GaussianFoundations.Laurent.lin F)] {J : Type 1} (R : J → Type) [∀ j, Ring (R j)] [∀ j, Algebra ℚ (R j)]
  [∀ j, BigLength (R j)] [∀ j, Split (R j)] [∀ j, Acts F (Val (R j))]

set_option maxHeartbeats 400000 in
theorem explicit_family (hd : d + (lines r).h ≤ 0) (I : Finset (Fin r)) : ∃ σ : ∀ j, (Fin r → ℍ) → Stability (Lines.Part (R j) I),
    (∀ j, IsFamily I (·.obj) (σ j)) ∧ (∀ j, Positive (σ j)) ∧ ∀ z θ t (c : ∀ j, Component (R j) I t),
      (∀ i, (if i ∈ I then 0 else -1) ≤ t i ∧ t i ≤ 0) → ∑ i ∈ I, (low (z i) + π) < θ + π / 2 → θ < π / 2 →
      Explicit F fun j => corank d corner (((σ j z).rankFn θ).comap (c j).C) := by
  induction I using Finset.eraseInduction with | H I ih
  obtain rfl | ⟨k, mem⟩ := I.eq_empty_or_nonempty
  · have h (j) : IsFamily ∅ (·.obj) fun _ => base r (R j) :=
      ⟨fun _ _ => rfl, fun z E => by simpa [massBound] using base_mass E, fun _ _ _ b => Slicing.below.mono b (by simp),
        fun _ _ _ b => Slicing.above.mono b (by simp), fun _ _ p => .of_forall fun _ => (Slicing.Turns.refl _).mono, fun _ => rfl⟩
    refine ⟨_, h, fun _ => positive_base, fun z θ t c m l u => ?_⟩
    have l' : 0 < θ + π / 2 := by simpa using l
    obtain ⟨y, e⟩ := exists_rep (lines r) d corner (b := 1 + t) (hd.trans fun i => by have := m i; simp at this ⊢; omega)
    convert (Explicit.ordinary F (V := fun j => Val (R j)) y).const_mul (cos_nonneg_of_mem_Icc ⟨by linarith, u.le⟩) with j A
    obtain ⟨X, p, s⟩ := IsTri.cone (lin (lines r) d corner A)
    rw [(Presents.of_tri s).dim (((c j).fits (h j) positive_base m l u).isGood hd), RankFn.comap_dim, dim_rankFn, rk_base _ l' u, (c j).cohomologyLength_forward _ _ (by simp), e _ A X p s]
    simpa using (c j).isBelow (h j) (m · |>.1) z (k := 0) fun b l => cohomologyLength_cone_eq_zero_of_pos s (hd.trans l)
  obtain ⟨τ, fam, pos, ih⟩ := ih k mem
  choose U _ _ L S using fun j => Part.exists_line (R := R j) mem
  choose σ h add using fun j => exists_adds (fam j) mem (L j) (S j) Part.complete
  have p (j) := (pos j).add mem (fam j) (L j) (S j) (add j)
  refine ⟨σ, h, p, fun z θ t c m l u => ?_⟩
  have sum := add_sum_erase I (fun i => low (z i) + π) mem
  have := top_lt (z k); have := low_neg (z k); have := top_nonneg (z k)
  have m₀ (i) : (if i ∈ I.erase k then 0 else -1) ≤ (t - Pi.single k 1 : Fin r → ℤ) i ∧ (t - Pi.single k 1 : Fin r → ℤ) i ≤ 0 := by
    have := m i; clear * - this mem; simp [Pi.single_apply]; grind
  have m₁ (i) : (if i ∈ I.erase k then 0 else -1) ≤ t i ∧ t i ≤ 0 := by have := m i; clear * - this; grind
  have g₀ (j) := (((c j).zero (L j) (S j)).fits (z := z) (θ := θ - low (z k) - π) (fam j) (pos j) m₀ (by linarith) (by linarith)).isGood hd
  have g₁ (j) := (((c j).one (L j) (S j)).fits (z := z) (θ := θ - top (z k)) (fam j) (pos j) m₁ (by linarith) (by linarith)).isGood hd
  have g (j) := ((c j).fits (h j) (p j) m l u).isGood hd
  have bel (j) {A X} {q : _ ⟶ X} (s : IsTri (lin (lines r) (R := R j) d corner A) q) : ((L j).glue (τ j z)).below (θ - low (z k) - π / 2) ((c j).C.obj X) :=
    have := sum_le_sum (s := I.erase k) fun i _ => (top_lt (z i)).le
    ⟨(((c j).zero (L j) (S j)).isBelow (fam j) (m₀ · |>.1) z fun _ l => cohomologyLength_cone_eq_zero_of_pos s (hd.trans l)).mono,
      (((c j).one (L j) (S j)).isBelow (fam j) (m₁ · |>.1) z fun _ l => cohomologyLength_cone_eq_zero_of_pos s (hd.trans l)).mono⟩
  obtain ⟨C, hom⟩ := exists_hom (lines r) d corner
  obtain ⟨D, _, cut⟩ := exists_lift_cut I t z
  obtain ⟨E, cone⟩ := exists_norm_cone_le (lines r) d corner
  refine ((ih z (θ - low (z k) - π) _ (fun j => (c j).zero (L j) (S j)) m₀ (by linarith) (by linarith)).const_mul (norm_nonneg (1 - (z k : ℂ)))).of_cuts
    ((ih z (θ - top (z k)) _ (fun j => (c j).one (L j) (S j)) m₁ (by linarith) (by linarith)).const_mul (norm_nonneg (z k : ℂ))) (C * (1 + D * E))
    (fun j A B v => ?_) fun j A => ?_ <;> obtain ⟨X, q, s⟩ := IsTri.cone (lin (lines r) d corner A) <;>
    rw [(Presents.of_tri s).dim (g j), RankFn.comap_dim, dim_rankFn]
  · exact (gain_adds (c j).C (L j) (add j z) (g₀ j) (g₁ j) rfl rfl s (bel j s) v).1
  · obtain ⟨Y, f, i, e, size⟩ := cut _ (c j) _ (h j) X (θ - π / 2)
    obtain ⟨B, v, size', w⟩ := hom _ A Y (q ≫ f) (by rw [s.zero_assoc, zero_comp])
    exact ⟨B, v, by grw [size', size, cone _ A X q s]; exact le_of_eq (by ring),
      (gain_adds (c j).C (L j) (add j z) (g₀ j) (g₁ j) rfl rfl s (bel j s) v).2 f i e w⟩

theorem explicit_stab {z : ℍ} (l : r * (low z + π) < θ + π / 2) (u : θ < π / 2) : (∀ j, Fits ((stab r (R j) z).rankFn θ)) ∧
    ∀ d, d + (lines r).h ≤ 0 → ∀ {ι : Type} [Fintype ι] (x : ι → _), (∀ i, x i ∈ linesDeg r 1) →
      Explicit F fun j => corank d x ((stab r (R j) z).rankFn θ) := by
  have key (d) (hd : d + (lines r).h ≤ 0) : (∀ j, Fits ((stab r (R j) z).rankFn θ)) ∧ Explicit F fun j => corank d corner ((stab r (R j) z).rankFn θ) := by
    obtain ⟨σ, h, p, e⟩ := explicit_family F R hd univ
    have l' : ∑ _ : Fin r, (low z + π) < θ + π / 2 := by simpa [mul_add] using l
    have f (j) := (Component.all r (R j)).fits (h j) (p j) (by simp) l' u
    have k (j) : (((σ j fun _ => z).rankFn θ).comap (toPart r (R j))).dim = ((stab r (R j) z).rankFn θ).dim := funext fun E => by
      rw [stab, isFamily.unique ((h j).comap (toPart r (R j))), RankFn.comap_dim, dim_rankFn, dim_rankFn, rk_comap]
    exact ⟨fun j => (f j).congr (k j), funext (fun j => (f j).corank_eq (k j) hd corner) ▸ e _ θ 0 (fun j => .all r (R j)) (by simp) l' u⟩
  refine ⟨(key (-1) (neg_add_cancel 1).le).1, fun d hd ι _ x m => ?_⟩
  obtain ⟨m, e⟩ := exists_subst (lines r) d corner x m
  convert (key d hd).2.subst fun i k => m i k with j A
  simp only [corank, e]
  congr! 6
  exact (Int.cast_smul_eq_zsmul ℚ ..).symm

end FormsAsCovers.Hall.Angles.OnLines
