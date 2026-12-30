import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.DivisorParts
import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.RegularDivisors
import Gln.GaussianModel.FiniteCovers.Shadows.Degrees.AlgebraicSheaves

namespace FiniteCoverTheory.Shadows.Low
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places MeasureTheory Filter Lin.Sub
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {x : ℝ} {ι κ : Type} [Finite ι] [Finite κ] {Ω : SubField L} {P : Probe L Z}

theorem locLen_sup_ideal {V : L.Div} (p : 0 ≤ V) (F : L.Sheaf ι) : ∀ᵐ v, ∀ a ≥ order V v,
    locLen (F ⊔ (ideal V).pow ι) v = Nat.card ι * a - lenTo (F ⊔ (ideal V).pow ι) v a := (law_ideal p).mono fun v e a l => by
  rw [lenTo_eq _ _ ((order_nonneg V v).trans l), sub_sub_cancel, locLen, show sheafCorank (F ⊔ (ideal V).pow ι) = 0 by simp [sheafCorank, sat_ideal]]
  simp only [sub_zero]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self fun b m =>
    le_antisymm ((tail_anti le_sup_right v b).trans ?_) measureReal_nonneg
  rw [tail_pow]; simp [tail, e, measureReal_def, (ENNReal.ofReal_le_ofReal (show order V v ≤ b by grind)).not_gt]

theorem locLen_split {H : L.Sheaf (ι ⊕ κ)} (full : sat H = ⊤) : ∀ᵐ v, locLen H v = locLen (H.comap .inl) v + locLen (H.map .snd) v := by
  have top {ι : Type} [Finite ι] (v : L.Place) : locLen (⊤ : L.Sheaf ι) v = 0 := by simpa using locLen_sheaf (⊤ : L.Sub ι) v
  have e : (H ⊓ ker .snd).map .fst = H.comap .inl := by
    ext x; refine ⟨?_, fun m => mem_map.2 ⟨_, ⟨m, by simp⟩, by simp⟩⟩
    rintro ⟨y, ⟨m, k⟩, rfl⟩
    exact mem_comap.2 (by convert! m; ext (i | i) <;> simp_all [funext_iff])
  have z (G : L.Sheaf (ι ⊕ κ)) : G ⊓ ker .snd ⊓ ker .fst = ⊥ := eq_bot_iff.2 fun x m => by simp_all [funext_iff]
  have a : (⊤ ⊓ ker .snd : L.Sheaf (ι ⊕ κ)).map .fst = ⊤ := top_unique fun x _ => mem_map.2 ⟨Sum.elim x 0, by simp [funext_iff]⟩
  have b : (⊤ : L.Sheaf (ι ⊕ κ)).map .snd = ⊤ := top_unique fun x _ => mem_map.2 ⟨Sum.elim 0 x, by simp⟩
  filter_upwards [locLen_exact .snd (le_top (a := H)) (by simp [full]), locLen_exact .fst (inf_le_inf_right (ker .snd) (le_top (a := H))) (by simp [full])]
    with v h k
  rw [b, top, top] at h; rw [z, z, e, a, top] at k; linarith

variable (div : ∀ {V}, P.IsDiv V → Regular Ω (order V))
  (base : ∀ {ι : Type} [Finite ι] {G : L.Sheaf ι} {x : ℝ}, images Ω.toClass G → 0 < x → P.Galois (P.len x G))
include div base

theorem galois_locLen {G : L.Sheaf ι} {V : ι → L.Div} (m : images Ω.toClass G) (d : ∀ i, P.IsDiv (V i)) :
    P.Galois fun v => locLen (G ⊔ ideals V) v / order P.J v := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨p, g, C, -, mem, eq⟩ : P.IsDiv (∑ i, V i) :=
    Finset.sum_induction _ _ (fun _ _ => .add) (by simpa using P.isDiv_self.smul le_rfl) fun i _ => d i
  have pos : 0 < C + 1 := by linarith [(mem 1).1, (mem 1).2]
  let K v := (C + 1) * order P.J v
  have i : Integrable K := (integrable_order _).const_mul _
  have deep : ∀ᵐ v, order (∑ i, V i) v ≤ K v := eq.mono fun v e => e.trans_le (mul_le_mul_of_nonneg_right (by linarith [(mem (P.ζ v)).2]) (order_nonneg ..))
  let f (k : ι) : Mat Unit ι := .of fun x i => if i = k then x () else 0
  have main (s : Finset ι) : P.Galois (P.len (C + 1) (G ⊔ s.sup fun k => (ideal (V k)).map (f k))) := by
    induction s using Finset.induction_on generalizing G with
    | empty => simpa using base m pos
    | insert k s _ ih =>
    refine .of_errors (order P.J) fun ε e => ?_
    obtain ⟨η, q, small⟩ := exists_pos_mul_lt e ((∫ v, K v) + 3)
    obtain ⟨I, n, a, b, c⟩ := div (d k) η q
    have j (F : L.Sheaf Unit) := (integrable_lenTo (I ⊔ ideal (V k)) i).sub' (integrable_lenTo F i)
    have l v := lenTo_mono (le_sup_left (a := I) (b := ideal (V k))) v (le_refl (K v))
    have r v := lenTo_mono (le_sup_right (a := I) (b := ideal (V k))) v (le_refl (K v))
    refine ⟨_, ih (Class.sup _ m (Class.map (f := f k) _ n)), _, (j I).add (j (ideal (V k))),
      fun v => add_nonneg (sub_nonneg.2 (l v)) (sub_nonneg.2 (r v)), ?_, P.ae_good.mono fun v g => ?_⟩
    · have x := lenMod_le_add i (integrable_order (V k)) (I ⊔ ideal (V k))
      have y := lenMod_sup_le (integrable_order (V k)) I (ideal (V k))
      rw [lenMod_order (d k).nonneg (ideal _), show (ideal (V k)).pow Unit = ideal (V k) by ext; simp, len_self] at y
      rw [integral_congr_ae (g := fun v => K v - order (V k) v), integral_sub i (integrable_order _)] at x
      · have s := ht_add_le_height i I; have t := ht_add_le_height i (ideal (V k))
        have : 0 ≤ ∫ v, K v := integral_nonneg fun _ => mul_nonneg pos.le (order_nonneg ..)
        have := Degrees.ht_nonneg (isBundle_sat I)
        simp only [sheafCorank, sat_ideal, Degrees.ht_top, rk_top, Nat.card_unique, Nat.cast_one, height_ideal (d k).nonneg, ← integral_order (d k).nonneg] at t a
        rw [integral_add' (j _) (j _), ← lenMod_sub i, ← lenMod_sub i]; nlinarith
      · filter_upwards [deep, GaussianFoundations.Probe.ae_order_sum .univ fun i => (d i).nonneg] with v l e
        exact abs_of_nonneg (sub_nonneg.2 ((Finset.single_le_sum (fun i _ => order_nonneg (V i) v) (Finset.mem_univ k)).trans (e ▸ l)))
    · let H := G ⊔ s.sup fun k => (ideal (V k)).map (f k)
      have near {F} (l : F ≤ I ⊔ ideal (V k)) := And.intro (lenTo_mono (sup_le_sup_right (Lin.Sub.map_mono (f k) l) H) v (le_refl (K v)))
        ((lenTo_sup_sub_le (Lin.Sub.map_mono (f k) l) H v (K v)).trans (lenTo_map_le (f k) l v _))
      rw [Probe.len, Probe.len, ← sub_div, abs_div, abs_of_pos g.pos, div_le_div_iff_of_pos_right g.pos, Finset.sup_insert, sup_assoc, sup_left_comm G,
        sup_left_comm G, Pi.add_apply, abs_le]
      constructor <;> linarith [near le_sup_left, near le_sup_right]
  have box : ideals V = Finset.univ.sup fun k => (ideal (V k)).map (f k) := by
    refine le_antisymm (fun x m => ?_) (Finset.sup_le fun k _ => map_le_iff.2 fun x m => mem_comap.2 (mem_box.2 fun i => ?_))
    · rw [show x = ∑ k, (f k).app fun _ => x k by ext; simp [f]]
      exact sum_mem fun k h => Finset.le_sup (f := fun k => (ideal (V k)).map (f k)) h (mem_map.2 ⟨_, mem_box.1 m k, rfl⟩)
    · by_cases e : i = k <;> simp [f, e, show (fun _ => x ()) ∈ ideal (V k) from m]
  have l : (ideal (∑ i, V i)).pow ι ≤ G ⊔ ideals V :=
    le_sup_of_le_right (box_mono fun k => ideal_anti (Finset.single_le_sum (fun i _ => (d i).nonneg) (Finset.mem_univ k)))
  refine ((Probe.Galois.const (Nat.card ι * (C + 1))).sub (main .univ)).congr ?_
  filter_upwards [P.ae_good, P.ae_of deep, P.ae_of (locLen_sup_ideal p (G ⊔ ideals V))] with v g a e
  rw [sup_eq_left.2 l] at e
  rw [e _ a, ← box, sub_div, ← mul_assoc, mul_div_cancel_right₀ _ g.pos.ne']; rfl

theorem over_of : P.Over Ω := by
  refine ⟨fun d => (div d).divOver d.nonneg, fun {ι _ F x} m p => ?_⟩
  obtain ⟨κ, _, V, X, f, d, o, -, e⟩ := Probe.sheaves_iff.1 m
  have k := P.isDiv_self.smul p.le
  let H := (sheaf X).map (.pair f (1 : Mat κ κ)) ⊔ ideals (Sum.elim (fun _ => x • P.J) V)
  have a : H.map .snd = sheaf X ⊔ ideals V := by
    rw [Lin.Sub.map_sup, ideals_elim]; congr 1 <;> ext y
    · simp
    · exact ⟨fun ⟨z, m, e⟩ => by simp_all, fun m => mem_map.2 ⟨Sum.elim 0 y, by simpa using m⟩⟩
  have b : H.comap .inl = F ⊔ (ideal (x • P.J)).pow ι := by
    ext y
    simp only [H, ← e, ideals_elim, Lin.Sub.mem_comap, Lin.Sub.mem_sup, Lin.Sub.mem_map, exists_exists_and_eq_and, ← eq_sub_iff_add_eq', exists_eq_right]
    refine exists_congr fun z => ?_
    simp [show (fun i => -z i) = -z from rfl, show ideals (fun _ : ι => x • P.J) = (ideal (x • P.J)).pow ι from rfl]; tauto
  refine (((Probe.Galois.const (Nat.card ι * x)).add (galois_locLen @div @base (images_sheaf o) d)).sub
    (galois_locLen (V := Sum.elim (fun _ => x • P.J) V) @div @base (Class.map (f := .pair f 1) _ (images_sheaf o)) (Sum.rec (fun _ => k) d))).congr ?_
  filter_upwards [P.ae_good, P.ae_of (locLen_split (H := H) (by simp [H, sat_ideals])), P.ae_of (locLen_sup_ideal k.nonneg F),
    P.ae_of (order_smul P.nonneg p.le), P.ae_of ((integral_eq_iff_of_ae_le (integrable_lenTo F (integrable_order (x • P.J)))
      (integrable_lenTo (F ⊔ (ideal (x • P.J)).pow ι) (integrable_order (x • P.J))) (.of_forall fun v => lenTo_mono le_sup_left v le_rfl)).1
        (by rw [← lenMod, ← lenMod, lenMod_order k.nonneg, lenMod_order k.nonneg]; simp [len]))] with v g s t u w
  rw [s, a, b, t _ le_rfl, ← w, u, Probe.len]
  field_simp [g.pos.ne']; ring

end FiniteCoverTheory.Shadows.Low
