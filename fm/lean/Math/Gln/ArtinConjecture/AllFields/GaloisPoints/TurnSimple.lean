import Gln.ArtinConjecture.AllFields.GaloisPoints.SingleCollision.FirstOrderExpansion
import Gln.ArtinConjecture.AllFields.GaloisPoints.SingleCollision.TripleProductPoles
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z y : Point (Y n b S)} {v : F.Prime}

namespace Gap
variable {i l : Fin (n + 1)} {β : F.G → z.k} (sp : z.Special {v} i l) (d : Deep v)
include sp d

theorem col : ∀ g ∈ Dec v, z.pt.ratio i l g = 1 := fun g m => by
  have Z := GaloisCoincidences.specialFibreEquations_pt sp.le
  have := ((sp.collides v (by simp)).2 (rootVec i l)).2 ⟨1, by simp⟩ g m (d.2 ⟨m, g.2⟩)
  exact Z.ratio_eq.2 (eq_of_div_eq_one (by simpa [Z.δ, rootVec, zpow_sub₀ (Z.ne _ _), Pi.single_apply] using this))

theorem mem_span (o : Off S (Y n b S) v (z.pt.ratio i l) β) (e : β (tau v) = z.pt.slope b i l v * β (frob v)) {r} (hr : z.corank i l = r)
    {f : Fin (r + 1) → F.G → z.k} (li : LinearIndependent z.k f) (m : ∀ a, ∃ s, (f a, s) ∈ z.arrows i l) : ∃ c : _ → z.k, ∑ a, c a • f a = β := by
  have Z := GaloisCoincidences.specialFibreEquations_map_mk (n := n) (b := b) (S := S)
  have : FiniteDimensional z.k (z.arrows i l) := by
    have := finite_arrowsOf (S := S) (I := I0 n b S) (ℓ := (upt n b S).ratio i l) p_mem_I0
      (Ideal.Quotient.eq.1 (Z.ratio_one (i := i) (l := l))) (fun g h => Ideal.Quotient.eq.1 (Z.ratio_mul i l g h)) (GaloisCoincidences.cont_ratio i l)
      (fun g h => by simp [GaloisCoincidences.ratio_unr h]) ((upt n b S).slope b i l) (decide (l < i)) (fun _ g => (upt n b S).ratio i l g - 1) sp.le
    refine @Submodule.finiteDimensional_of_le _ _ _ _ _ _ _ this (le_of_eq ?_)
    simp only [arrowsOf, Function.comp_def, map_sub, map_one, ← GaloisCoincidences.ratio_map, ← GaloisCoincidences.slope_map]; rfl
  rw [← Submodule.mem_span_range_iff_exists_fun, Submodule.eq_of_le_of_finrank_le (S₁ := .span z.k (.range f)) (S₂ := (z.arrows i l).map (.fst ..))
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun a => let ⟨_, h⟩ := m a; ⟨_, h, rfl⟩))
    ((Submodule.finrank_map_le _ _).trans (by rw [finrank_span_eq_card li, Fintype.card_fin, ← hr]; exact le_tsub_add))]
  choose! t ht using o.split
  refine ⟨(β, fun w => if Wild w ∧ up w = decide (l < i) then t w else 0), ⟨o.mul, o.cont, o.unr, fun w dw => ?_, fun w h => ?_, fun w h => if_neg h⟩, rfl⟩ <;> dsimp only
  · obtain rfl | ne := eq_or_ne w v
    · exact e
    by_cases m : w.place ∈ S
    · have h := ht w (S.mem_primes.2 m) (up_deep dw) ne
      rw [h _ (frob_mem w), h _ (tau_mem dw.not_wild), ← mul_assoc]
      exact congrArg (· * _) ((cobd_mem_arrows sp.le i l).2.2.2.1 w dw)
    · rw [GaloisCoincidences.slope_zero (z.isPt.η_zero w (m ·.2)), zero_mul]
      exact o.unr _ ⟨_, m, (isTau_tau dw.not_wild).1.1.1⟩
  · rw [if_pos h]; exact ht w (h.1.mem S) (h.2.trans (decide_eq_false sp.lt.not_gt)) fun e => d.not_wild (e ▸ h.1)

theorem cobd_ne : (fun g => z.pt.ratio i l g - 1) ≠ 0 := fun e => by
  obtain ⟨w, a, c⟩ := GenericPointOpenness.exists_wild sp.card
  obtain ⟨g, -, ne⟩ := sep_of_apart sp.le (sp.apart w (a.mem S) c) sp.lt.ne
  exact ne (sub_eq_zero.1 (congrFun e g))

theorem core_at (triv : ∀ β, Off S (Y n b S) v (z.pt.ratio i l) β → β (frob v) = 0 → β (tau v) = 0 → ∃ c, ∀ g, β g = (z.pt.ratio i l g - 1) * c)
    {u w} (e : u * (dl S (frob v) - 1) + w * (dl S (tau v) - 1) = S.zeta) (x y : z.k)
    (H : x * val sp.le (Y0.ratio b S i l u) + y * val sp.le (Y0.ratio b S i l w) = 0 ∨ ∀ η ∈ S.homs (ZMod p), val sp.le (Y0.ratio b S i l (S.zetaDifferential η)) = 0) :
    ∃ β, Off S (Y n b S) v (z.pt.ratio i l) β ∧ β (frob v) = x ∧ β (tau v) = y := by
  let _ := ((val sp.le).comp (Y0.ratio b S i l)).toAlgebra
  have : CharP z.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using sp.le p_mem_I0)
  have m := (sp.collides v (by simp)).1
  have k {β} (o : Off S S.Λ v (z.pt.ratio i l) β) : Off S (Y n b S) v (z.pt.ratio i l) β := ⟨o.1, cont_of sp.le o.2, o.3, o.4⟩
  exact (core (val_ratio sp.le (i := i) (l := l)) d m (exists_class d m fun η h H => sp.l1 η h (by simpa only [Finset.mem_sdiff, Finset.mem_singleton, and_imp] using H))
    (col sp d) (fun w m ne => sep_of_apart sp.le (sp.apart w m (by simpa)) sp.lt.ne)
    (fun β o h => triv β (k o) (h _ (frob_mem v)) (h _ (tau_mem d.not_wild))) e x y H).imp fun _ => .imp_left k

theorem far (c : z.corank i l = 0) (y0 : I0 n b S ≤ y.ker) :
    ∃ r, val sp.le r ≠ 0 ∧ val y0 (Y0.ratio b S i l S.zeta) = val y0 r * val y0 (Y0.gap b S v i l) := by
  have triv {β} (o : Off S (Y n b S) v (z.pt.ratio i l) β) (e : β (tau v) = z.pt.slope b i l v * β (frob v)) :
      ∃ c, ∀ g, β g = (z.pt.ratio i l g - 1) * c := by
    obtain ⟨c, e⟩ := mem_span (β := β) sp d o e c (f := ![fun g => z.pt.ratio i l g - 1]) ((linearIndependent_unique_iff (ι := Fin 1)).2 (cobd_ne sp d))
      (Fin.forall_fin_one.2 ⟨_, cobd_mem_arrows sp.le i l⟩)
    exact ⟨c 0, by simp [← e, mul_comm]⟩
  obtain ⟨u, w, e⟩ := zeta_eq d (sp.collides v (by simp)).1
  have sl {y : Point (Y n b S)} (h : I0 n b S ≤ y.ker) : val h (Ideal.Quotient.mk _ ((upt n b S).slope b i l v)) = y.pt.slope b i l v :=
    (GaloisCoincidences.slope_map _ y.f ..).symm
  refine ⟨Y0.ratio b S i l u + Ideal.Quotient.mk _ ((upt n b S).slope b i l v) * Y0.ratio b S i l w, fun h => ?_, ?_⟩
  · rw [map_add, map_mul, sl] at h
    obtain ⟨β, o, a, t⟩ := core_at sp d (fun β o a t => triv o (by rw [a, t, mul_zero])) e 1 _ (.inl (by rw [one_mul]; exact h))
    obtain ⟨c, k⟩ := triv o (by rw [a, t, mul_one])
    simp [k, col sp d _ (frob_mem v)] at a
  · have := (cobd_mem_arrows y0 i l).2.2.2.1 v d
    dsimp only at this
    simp only [← e, Y0.gap, RingHom.map_add, RingHom.map_mul, RingHom.map_sub, RingHom.map_one, val_ratio, sl, this]; ring

omit sp in
theorem near {j : Fin n} (sp : z.Special {v} j.castSucc j.succ) (c : z.corank j.castSucc j.succ = 1) (jordan : z.pt.Jordan v j.castSucc) :
    ∃ η ∈ S.homs (ZMod p), val sp.le (Y0.ratio b S j.castSucc j.succ (S.zetaDifferential η)) ≠ 0 := by
  have Z := GaloisCoincidences.specialFibreEquations_pt sp.le
  have m := (sp.collides v (by simp)).1
  have c1 := col sp d _ (frob_mem v)
  obtain ⟨nb, nc⟩ := jordan_ne jordan (Z.ratio_eq.1 c1)
  replace nb : z.pt.entry j.castSucc j.succ (frob v) ≠ 0 := mul_ne_zero nb (Z.ne _ _)
  obtain ⟨u, w, e⟩ := zeta_eq d m
  obtain ⟨ρ, rep, hρ⟩ := exists_ratioRep sp.le j.castSucc j.succ
  obtain ⟨mul, ct, unr, -, spl, -⟩ := entry_mem_arrows sp.le (i := j.succ) (l := j.castSucc) (.inr rfl)
  by_contra! H
  refine mul_ne_zero nc (Z.ne j.castSucc (frob v)⁻¹) (dual_zero (γ := z.pt.entry j.succ j.castSucc) (ℓ' := z.pt.ratio j.succ j.castSucc)
    ⟨by simpa using sp.le p_mem_I0, rep, hρ, fun g => by simp [hρ, GPt.ratio, mul_comm]⟩ d m (col sp d)
    (fun x y => core_at sp d (fun β o a t => ?_) e x y (.inr H)) mul ct unr
    fun w u => ⟨_, spl w ⟨E.P_subset (@of_decide_eq_true _ (_) u), by simpa⟩⟩)
  obtain ⟨c, rfl⟩ := mem_span sp d o (by rw [a, t, mul_zero]) c (f := ![z.pt.entry j.castSucc j.succ, fun g => z.pt.ratio j.castSucc j.succ g - 1])
    (linearIndependent_fin2.2 ⟨cobd_ne sp d, fun a h => nb (by simpa [c1] using (congrFun h (frob v)).symm)⟩)
    (Fin.forall_fin_two.2 ⟨⟨_, entry_mem_arrows sp.le (.inl rfl)⟩, _, cobd_mem_arrows sp.le _ _⟩)
  exact ⟨c 1, by simp [show c 0 = 0 by simpa [c1, nb] using a, mul_comm]⟩

end Gap

open Gap in
theorem Point.Special.dvd_gap (ok : Ok n b S) {i} {j : Fin n} (sp : z.Special {v} i j.succ) (deep : Deep v) (coranks : z.coranks = n)
    (jordan : z.pt.Jordan v i) (seed : y.IsSeed) (le : y.ker ≤ z.ker) {a} (mem : a ∈ S.U₀) (one : ∀ m, S.proj ⟨v, m⟩ a = 1)
    (ne : z.pt.tripleAt S j a ≠ 0) :
    z.DvdOn y (Y0.cofactor b S j * Y0.ratio b S j.castSucc j.succ (S.zetaDifferential (S.kummerClass a))) (Y0.gap b S v i j.succ) := by
  have y0 := seed.le
  have vm := val_mem y0 sp.le
  have c := GenericPointOpenness.corank_eq ok sp.le coranks.le sp.lt
  have cof (s : Finset _) (h : ∀ c ∈ s, c ≠ i ∧ c < j.castSucc) : val sp.le (∏ c ∈ s, Y0.ratio b S c j.succ S.zeta) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun c m => mt (mem_specialFibrePrime_iff_val sp.le).2 (sp.zeta c j.succ (Nat.succ_lt_succ (h c m).2) (by simp [(h c m).1]))
  obtain lt | rfl := (Fin.le_castSucc_iff.2 sp.lt).lt_or_eq
  · obtain ⟨r, nr, e⟩ := far sp deep (c.trans (if_neg (Nat.succ_lt_succ lt).ne)) y0
    obtain ⟨u, -, k⟩ := tripleAt_eq_dzeta sp.le ok j (BaseChange₃.isSimple_of_isLink (sp.link _ _ rfl (by simp [lt.ne'])))
    have nd : val sp.le (Y0.ratio b S j.castSucc j.succ (S.zetaDifferential (S.kummerClass a))) ≠ 0 := right_ne_zero_of_mul ((k a mem.1).symm.trans_ne ne)
    refine dvdOn_of le y0 (one_mem _) (mul_mem (mul_mem (vm _) (vm _)) (vm _))
      (mul_ne_zero (mul_ne_zero nr nd) (cof ((Finset.Iio j.castSucc).erase i) (by simp +contextual))) ?_
    rw [Y0.cofactor, ← Finset.mul_prod_erase _ _ (Finset.mem_Iio.2 lt), map_mul, map_mul, e]
    simp only [Prod.fst_mul, Prod.fst_one]; ring
  obtain ⟨η, hη, nd⟩ := near deep sp (c.trans (if_pos rfl)) jordan
  obtain ⟨a', mem', rfl⟩ := BaseChange₃.kummerClass_surjective_of_hypU (BaseChange₃.hypU_of_full ok.full) hη
  obtain ⟨i, -, l, un⟩ := seed.seed j.succ j.1.succ_pos
  obtain rfl := un _ sp.lt (seed.chain _ _ rfl)
  obtain ⟨u, -, k⟩ := tripleAt_eq_dzeta y0 ok j (BaseChange₃.isSimple_of_isLink l)
  replace k (a h) : y.pt.tripleAt S j a = u * val y0 (Y0.ratio b S j.castSucc j.succ (S.zetaDifferential (S.kummerClass a))) := k a h
  have only (w : S.primes) (t : ¬ Wild w.1) (e : z.pt.ratio j.castSucc j.succ (frob w.1) - 1 = 0) : w = v := by_contra fun n =>
    gap_ne sp.le (sp.apart w w.2 (by simpa)) ((ok.deep _ (S.mem_primes.1 w.2)).resolve_left t) sp.lt.ne e
  have r := triple_mem le y0 j a le_rfl (one_mem _) fun w t e => by
    obtain rfl := only w t e
    exact .inl (entry_locRep y0 (seed.apart _ w.2) deep (one w.2) j)
  rw [one_mul] at r
  obtain ⟨q, hq, e⟩ := triple_mem le y0 j a' (R := ((reg z y).map (.fst y.k z.k)).comap (.fst y.k z.k)) (fun q h => ⟨q, h, rfl⟩)
    (G := (val y0 (Y0.gap b S v j.castSucc j.succ), 0)) ⟨_, vm _, rfl⟩ fun w t e => by
      obtain rfl := only w t e
      rw [Y0.gap, map_sub, map_sub, map_one, map_one, val_ratio]
      exact .inr ⟨1, (reg z y).one_mem, (mul_inv_cancel₀ (gap_ne y0 (seed.apart _ w.2) deep sp.lt.ne)).symm⟩
  obtain ⟨ic, nc⟩ := inv_reg le (vm (Y0.cofactor b S j)) (cof _ fun c m => ⟨(Finset.mem_Iio.1 m).ne, Finset.mem_Iio.1 m⟩)
  refine dvdOn_of le y0 (mul_mem hq ic) (mul_mem r (vm _)) (mul_ne_zero ne nd) ?_
  dsimp only [Prod.fst_mul, Prod.fst_inv, RingHom.coe_fst] at e nc ⊢
  rw [map_mul, e, k a mem.1, k a' mem']
  field_simp

end ArtinAllFields.Gal
