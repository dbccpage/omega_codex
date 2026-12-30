import Gln.GaussianModel.AllRanks.Weight.LatticeColength

noncomputable section

namespace Grand.Value
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Filter Topology MeasureTheory
open scoped ENNReal

variable {E E' : Type} [VField E] [VField E'] {X Y X' Y' K K' R : (lin E).Sub Unit} {e e' g p : E} {s t c : ℝ}

def gap (s : ℝ) (X Y : (lin E).Sub Unit) : ℝ := 1 - rk X - rksQuot s X (exists_int_idem Y).choose

def excess (t : ℝ) (X Y : (lin E).Sub Unit) : ℝ≥0∞ := ∫⁻ s in Ioi t, .ofReal (gap s X Y)

structure Splitting (X Y : (lin E).Sub Unit) (g : E) : Prop where
  left : ran (1 - g) ≤ X
  right : ran g ≤ Y

theorem Splitting.sup (h : Splitting X Y g) : X ⊔ Y = ⊤ :=
  top_unique (by simpa using ran_add_le (h.left.trans le_sup_left) (h.right.trans le_sup_right))

theorem gap_eq (h : 0 ≤ v e) (i : e * e = e) (s X) : gap s X (ran e) = 1 - rk X - rksQuot s X e := by
  obtain ⟨a, b, c⟩ := (exists_int_idem (ran e)).choose_spec
  rw [gap, (rksQuot_le_of_divides ⟨_, a, ((ran_le_idem i).1 c.le).symm⟩ s X).antisymm (rksQuot_le_of_divides ⟨_, h, ((ran_le_idem b).1 c.ge).symm⟩ s X)]

@[simp] theorem gap_nonneg (s X) (Y : (lin E).Sub Unit) : 0 ≤ gap s X Y := sub_nonneg.2 (rksQuot_le ..)

theorem antitone_gap (X Y : (lin E).Sub Unit) : Antitone (gap · X Y) := fun _ _ l => sub_le_sub_left (rksQuot_mono _ _ l) _

@[fun_prop] theorem measurable_gap (X Y : (lin E).Sub Unit) : Measurable (gap · X Y) := (antitone_gap X Y).measurable

theorem gap_le_one (s X) (Y : (lin E).Sub Unit) : gap s X Y ≤ 1 := by
  unfold gap; linarith [rk_nonneg X, rksQuot_nonneg s X (exists_int_idem Y).choose]

@[simp] theorem gap_map (φ : E →ᵥ E') : gap s (linEmb φ.toOpHom X) (linEmb φ.toOpHom Y) = gap s X Y := by
  obtain ⟨e, h, i, rfl⟩ := exists_int_idem Y
  rw [gap_eq h i, linEmb_ran, ValuedFieldHom.coe_toOpHom, gap_eq (by simpa) (by rw [← map_mul, i]), rksQuot_map]; simp

@[simp] theorem excess_map (φ : E →ᵥ E') : excess t (linEmb φ.toOpHom X) (linEmb φ.toOpHom Y) = excess t X Y := by simp [excess]

theorem gap_le_add (s X) (Y Y' : (lin E).Sub Unit) : gap s X Y ≤ gap s X Y' + exc Y' Y := by
  obtain ⟨e, h, i, rfl⟩ := exists_int_idem Y
  obtain ⟨f, k, j, rfl⟩ := exists_int_idem Y'
  have a := rksQuot_add_le s X (e * f) ((1 - e) * f)
  rw [← add_mul, add_sub_cancel, one_mul] at a
  have b := ((rksQuot_le_rks s X _).trans (rks_le_rank ..)).trans_eq ((projAlong_one_sub h i).rank_mul f)
  rw [gap_eq h i, gap_eq k j]
  linarith [rksQuot_le_of_divides (a := e) ⟨f, k, rfl⟩ s X]

theorem gap_anti (l : Y ≤ Y') (s X) : gap s X Y' ≤ gap s X Y := by simpa [excess_eq_zero₂.2 l] using gap_le_add s X Y' Y

theorem excess_anti (l : Y ≤ Y') (t X) : excess t X Y' ≤ excess t X Y := lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (gap_anti l ..)

theorem antitone_excess (X Y : (lin E).Sub Unit) : Antitone (excess · X Y) := fun _ _ l => lintegral_mono_set (Ioi_subset_Ioi l)

theorem exists_splitting (l : 0 ≤ t) (n : excess t X Y ≠ ∞) : ∃ g, Splitting X Y g ∧ poleAt (-t) g ≤ excess t X Y := by
  obtain ⟨e, h, i, rfl⟩ := exists_int_idem Y
  obtain ⟨p, k⟩ := exists_projAlong X
  obtain ⟨w, o, q⟩ := Weight.exists_square k.idem k.int e
  have w0 : 0 ≤ v w := o.le
  have d : Weight.Pads X e (p * e * w + (1 - p)) := Weight.pads_add k.idem k.int k.rank (v_mul_nonneg (v_mul_nonneg k.int h) w0)
    (by simp [← mul_assoc, k.idem]) q fun s => by rw [Weight.rks_mul_isometry o, k.rksQuot]
  have a := Valued.LengthLaw.len_eq_add l (p * e * w + (1 - p))
  rw [setLIntegral_congr_fun (g := fun s => .ofReal (gap s X (ran e))) measurableSet_Ioi fun s m => by
    simp only [gap_eq h i, d.rks (l.trans m.le)]; ring_nf, ← excess] at a
  obtain ⟨b, u⟩ := (isUnit_of_len (a.trans_ne (by simpa))).exists_right_inv
  rw [len_eq_lenTo_add_poleAt u l, ENNReal.add_right_inj (by simp)] at a
  refine ⟨e * w * b, ⟨k.ran_le.2 ?_, (ran_mul_le ..).trans (ran_mul_le ..)⟩, ?_⟩
  · have := congrArg (p * ·) u
    simp only [← mul_assoc, mul_add, mul_sub, k.idem, mul_one, sub_self, add_zero] at this
    simp [mul_sub, ← mul_assoc, this]
  · simpa [a] using poleAt_mul_le_of_left (r := 0) (v_mul_nonneg h w0) (-t) b

theorem gap_mul_le (o : (X, Y) ⫫ (X', e')) (a : ran (e' - p) ≤ X ⊔ X') (b : ran p ≤ Y ⊔ X') (s c) :
    gap s X Y * rksQuot c X' e' ≤ rks (c - s) p := by
  rw [prod_apart] at o
  obtain ⟨e, ⟨h, i, rfl⟩, oe⟩ := exists_int_idem_apart o.2
  obtain ⟨π, k, oπ⟩ := exists_projAlong_apart o.1
  obtain ⟨d, z, od⟩ := exists_splits_apart s (oπ.mul oe)
  simp only [apart_prod] at oe oπ od
  obtain ⟨π', k', o'⟩ := exists_projAlong_apart (oe.1.prod (oπ.1.prod od.1)).symm
  simp only [apart_prod] at o'
  obtain ⟨o₁, o₂, o₃⟩ := o'
  obtain ⟨-, o₄⟩ := oe; obtain ⟨-, o₅⟩ := oπ; obtain ⟨-, o₆⟩ := od
  have a := (k.mul k' o₂.symm.commute).ran_le.1 a
  have b := ((projAlong_one_sub h i).mul k' (Apart.commute (by apart))).ran_le.1 b
  have q : (1 - π * e * d) * π * (π' * e') = (π * e - π * e * d * (π * e)) * (π' * p) := sub_eq_zero.1 <| by
    convert_to (1 - π * e * d) * (π * π' * (e' - p) + π * ((1 - e) * π' * p)) = 0
    · noncomm_ring
    · simp [a, b]
  have m := mul_le_rks_mul (a := (1 - π * e * d) * π) (b := π' * e') (by apart) 0 c
  have r := rks_mul_le s (c - s) (π * e - π * e * d * (π * e)) (π' * p)
  rw [zero_add, q, ← k'.rksQuot] at m
  rw [z.null, zero_add, add_sub_cancel] at r
  refine le_trans ?_ (m.trans (r.trans (rks_int_mul_le k'.int ..)))
  gcongr
  · simp
  have x := rks_add_le 0 ((1 - π * e * d) * π) (π * e * d * π)
  rw [← add_mul, sub_add_cancel, one_mul, rks_idem k.idem le_rfl, k.rank] at x
  rw [gap_eq h i, k.rksQuot]
  linarith [((rks_le_rank 0 _).trans (rank_mul_le_left _ π)).trans_eq z.rank_left]

theorem mul_excess_le (o : (X, Y) ⫫ (X', e')) (a : ran (e' - p) ≤ X ⊔ X') (b : ran p ≤ Y ⊔ X') (t c) :
    .ofReal (rksQuot c X' e') * excess t X Y ≤ poleAt (c - t) p := by
  rw [excess, ← lintegral_const_mul' _ _ (by simp), poleAt, ← (Measure.measurePreserving_sub_left volume c).setLIntegral_comp_preimage_emb
    (measurableEmbedding_subLeft c), preimage_const_sub_Ioi]
  exact lintegral_mono fun s => by rw [← ENNReal.ofReal_mul (by simp), mul_comm]; exact ENNReal.ofReal_le_ofReal (by simpa using gap_mul_le o a b (c - s) c)

theorem rksQuot_of_ge (i : e * e = e) (l : X ≤ ran e) (z : 0 ≤ s) : rksQuot s X e = exc (ran e) X := by
  obtain ⟨p, k⟩ := exists_projAlong X
  have : p * e * p * e = p * e * e - p * (e * (1 - p)) * e := by noncomm_ring
  rw [k.rksQuot, rks_idem _ z, k.rank_mul]
  rw [← mul_assoc, this, (ran_le_idem i).1 (k.ker.trans_le l)]; simp [mul_sub, k.idem, mul_assoc, i]

theorem Splitting.excess_le (h : Splitting X Y g) (t) : excess t X Y ≤ poleAt (-t) g := by
  simpa [rks_one] using mul_excess_le (X := X) (Y := Y) (X' := ran 0) (e' := 1) (by apart) (le_sup_of_le_left h.left) (le_sup_of_le_left h.right) t 0

theorem excess_comm (l : 0 ≤ t) (X Y : (lin E).Sub Unit) : excess t X Y = excess t Y X := by
  suffices ∀ X Y : (lin E).Sub Unit, excess t Y X ≤ excess t X Y from (this ..).antisymm (this ..)
  intro X Y
  obtain e | n := eq_or_ne (excess t X Y) ∞
  · simp [e]
  obtain ⟨g, h, k⟩ := exists_splitting l n
  refine (Splitting.excess_le (g := 1 - g) ⟨by simpa using h.right, h.left⟩ t).trans ((poleAt_sub_le ..).trans ?_)
  rwa [poleAt_eq_zero.2 (by simpa), zero_add]

theorem gap_le_of_le (l : X ≤ X') (s Y) : gap s X Y ≤ gap s X' Y + (rk X' - rk X) := by
  unfold gap; linarith [rksQuot_anti l s (exists_int_idem Y).choose]

structure Carries (X Y Z : (lin E).Sub Unit) (p : E) : Prop where
  left {z : E} : ran z ≤ Z → ran (z - p * z) ≤ X
  right : ran p ≤ Y

theorem carries_ran (a : ran (e - p * e) ≤ X) (b : ran p ≤ Y) : Carries X Y (ran e) p :=
  ⟨fun l => by obtain ⟨z, rfl⟩ := ran_le_ran.1 l; simpa [sub_mul, mul_assoc] using (ran_mul_le _ z).trans a, b⟩

def Spans (X Y Z : (lin E).Sub Unit) : Prop := ∃ p, Carries X Y Z p ∧ pole p ≠ ∞

theorem Carries.map (h : Carries X Y K p) (φ : E →ᵥ E') : Carries (linEmb φ.toOpHom X) (linEmb φ.toOpHom Y) (linEmb φ.toOpHom K) (φ p) := by
  obtain ⟨e, rfl⟩ := ran_surjective K
  rw [linEmb_ran]
  exact carries_ran (by simpa using (linEmb φ.toOpHom).mono (h.left le_rfl)) (by simpa using (linEmb φ.toOpHom).mono h.right)

theorem Spans.map (h : Spans X Y K) (φ : E →ᵥ E') : Spans (linEmb φ.toOpHom X) (linEmb φ.toOpHom Y) (linEmb φ.toOpHom K) :=
  have ⟨p, h, n⟩ := h; ⟨φ p, h.map φ, by simpa⟩

theorem Spans.mono (h : Spans X Y K) (a : Y ≤ Y') (b : K' ≤ K) : Spans X Y' K' := h.imp fun _ h => ⟨⟨fun l => h.1.left (l.trans b), h.1.right.trans a⟩, h.2⟩

theorem Carries.excess_le (h : Carries X R Y' p) (o : (X, Y) ⫫ (X', Y')) (l : R ≤ Y ⊔ X') (t c) :
    .ofReal (1 - rk X' - gap c X' Y') * excess t X Y ≤ poleAt (c - t) p := by
  rw [apart_prod] at o
  obtain ⟨e, ⟨k, i, rfl⟩, oe⟩ := exists_int_idem_apart o.2.symm
  rw [gap_eq k i, sub_sub_cancel]
  exact (mul_excess_le (apart_prod.2 ⟨o.1, oe.symm⟩) (le_sup_of_le_left (h.left le_rfl)) ((ran_mul_le ..).trans (h.right.trans l)) t c).trans
    (by simpa using poleAt_mul_le_of_right (r := 0) k (c - t) p)

theorem Carries.splitting (h : Carries X R Y' p) (k : Splitting X' Y' g) : Splitting (X ⊔ X') (R ⊔ X') (p * g) :=
  ⟨by simpa using ran_add_le (k.left.trans le_sup_right) ((h.left k.right).trans le_sup_left), le_sup_of_le_left ((ran_mul_le ..).trans h.right)⟩

theorem Splitting.layer (h : Splitting (X ⊔ K') (R ⊔ K') g) (o : (X, Y) ⫫ (K, K')) (l : K' ≤ K) (a : (X ⊔ K) ⊓ R ≤ K ⊓ (Y ⊔ K')) (t) :
    ∃ g', Splitting (X ⊔ K) (R ⊔ K) g' ∧ .ofReal (rk K - rk K') * excess t X Y + poleAt (-t) g' ≤ poleAt (-t) g := by
  rw [apart_prod] at o
  obtain ⟨e, ⟨k, i, rfl⟩, oe⟩ := exists_int_idem_apart o.1.symm
  have b : ran (e - g * e) ≤ X ⊔ K' := by simpa [sub_mul] using (ran_mul_le _ e).trans h.left
  have c : ran (g * e) ≤ ran e ⊓ (Y ⊔ K') := by
    have := le_inf (by simpa using ran_sub_le (a := e) le_sup_right (b.trans (sup_le_sup_left l X)) : ran (g * e) ≤ X ⊔ ran e) ((ran_mul_le g e).trans h.right)
    rw [← inf_sup_assoc_of_le _ (le_sup_of_le_right l)] at this
    exact this.trans (sup_le a (le_inf l le_sup_right))
  refine ⟨(1 - e) * g, ⟨?_, ?_⟩, le_trans ?_ (poleAt_triangular i k (a := g) ?_ _)⟩
  · rw [show 1 - (1 - e) * g = 1 - g + e * g by noncomm_ring]
    exact ran_add_le (h.left.trans (sup_le_sup_left l X)) (le_sup_of_le_right (ran_mul_le ..))
  · rw [one_sub_mul]; exact ran_sub_le (h.right.trans (sup_le_sup_left l R)) (le_sup_of_le_right (ran_mul_le ..))
  · gcongr
    simpa [rksQuot_of_ge i l, exc, sup_of_le_left l] using mul_excess_le (apart_prod.2 ⟨o.2, oe.symm⟩) b (c.trans inf_le_right) t 0
  · rw [mul_assoc, one_sub_mul, (ran_le_idem i).1 (c.trans inf_le_left), sub_self]

end Grand.Value
