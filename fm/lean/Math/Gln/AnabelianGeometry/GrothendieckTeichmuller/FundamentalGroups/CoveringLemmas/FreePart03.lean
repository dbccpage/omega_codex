import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Classical

private theorem dn_add (n k a b : ℕ) : dn n k (a + b) = dn n (k + a) b * dn n k a := by
  induction b with
  | zero => simp [dn]
  | succ b ih => rw [← add_assoc, dn, dn, ih, add_assoc, mul_assoc]

private theorem prod_range_add_telescope (n l d : ℕ) : ((List.range (l + d)).map (xl n)).prod =
    ((List.range l).map (xl n)).prod * dn n l (n - l) * up n l d *
      (dn n (l + d) (n - (l + d)))⁻¹ := by
  induction d with
  | zero => simp [up]
  | succ d ih =>
    rw [← add_assoc, List.range_succ, List.map_append, List.prod_append, ih, up]
    simp [xl, mul_assoc]

private theorem filt (k d : ℕ) :
    (List.range (k + d)).filter (fun j => decide (j < k)) = List.range k := by
  induction d with
  | zero => simp
  | succ d ih => rw [← add_assoc, List.range_succ, List.filter_append, ih]; simp

section
variable (hRk : BraidGroupFact1) {I : Type} {n : ℕ} (e : I ≃ Fin n) (e' : Option I ≃ Fin (n + 1)) (a : PlaneConfiguration I)
include hRk

private theorem rk_some (p : PuncturedLine a) (j : Fin n) :
    rk e' (lineToConf a p) (some ((rk e a).symm j)) = (rk e' (lineToConf a p) none).succAbove j := by
  have h1 : StrictMono fun j => rk e' (lineToConf a p) (some ((rk e a).symm j)) := by
    intro i j h
    refine ((hRk _ _ e' (lineToConf a p)).1 _ _).2 (((hRk _ _ e a).1 _ _).1 ?_)
    simpa using h
  refine congrFun ((h1.range_inj (Fin.strictMono_succAbove _)).1 ?_) j
  rw [Fin.range_succAbove]
  ext x
  obtain ⟨o, rfl⟩ := (rk e' (lineToConf a p)).surjective x
  cases o with
  | none => simp
  | some i => simpa using ⟨rk e a i, by simp⟩

private theorem lt_iff (p : PuncturedLine a) (i : I) :
    lx (a.1 i) < lx p.1 ↔ (rk e a i).1 < (rk e' (lineToConf a p) none).1 := by
  have h := rk_some hRk e e' a p (rk e a i)
  rw [Equiv.symm_apply_apply] at h
  refine ((hRk _ _ e' (lineToConf a p)).1 (some i) none).symm.trans ?_
  rw [h, Fin.succAbove_lt_iff_castSucc_lt]
  rfl

include e in
private theorem le_of (p q : PuncturedLine a) (h : lx q.1 ≤ lx p.1) :
    (rk e' (lineToConf a q) none).1 ≤ (rk e' (lineToConf a p) none).1 := by
  by_contra H
  have h0 := (rk e' (lineToConf a q) none).2
  have h1 := lt_iff hRk e e' a p ((rk e a).symm ⟨(rk e' (lineToConf a p) none).1, by omega⟩)
  have h2 := lt_iff hRk e e' a q ((rk e a).symm ⟨(rk e' (lineToConf a p) none).1, by omega⟩)
  rw [Equiv.apply_symm_apply] at h1 h2
  exact lt_irrefl _ (h1.1 ((h2.2 (not_le.1 H)).trans_le h))

include e in
private theorem braidOfConfPair_lineToConf_eq (hPosV : PosV) (p q : PuncturedLine a) (k l : Fin (n + 1))
    (hk : rk e' (lineToConf a p) none = k) (hl : rk e' (lineToConf a q) none = l) (h : l.1 ≤ k.1) :
    braidOfConfPair e' (lineToConf a p) (lineToConf a q) = up n l (k - l) ∧
      braidOfConfPair e' (lineToConf a q) (lineToConf a p) = dn n l (k - l) := by
  have h0 : mo e' (lineToConf a p) (lineToConf a q) k = l := by
    rw [← hk, ← hl]; simp [mo]
  have h1 : ∀ j, mo e' (lineToConf a p) (lineToConf a q) (k.succAbove j) = l.succAbove j := by
    intro j
    rw [← hk, ← hl, ← rk_some hRk e, ← rk_some hRk e]; simp [mo]
  have hv : ∀ (m : Fin (n + 1)) (j : Fin n),
      (m.succAbove j).1 = if j.1 < m.1 then j.1 else j.1 + 1 := by
    intro m j
    unfold Fin.succAbove
    by_cases c : j.1 < m.1
    · rw [if_pos c, if_pos (show j.castSucc < m from c)]; rfl
    · rw [if_neg c, if_neg (show ¬ j.castSucc < m from c)]; rfl
  have hk2 := k.2
  refine (hPosV n l (k - l) (mo e' (lineToConf a p) (lineToConf a q)) (by omega) ?_).2 ?_
  · intro i hi
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := i) (y := k) (by rintro rfl; omega)
    apply Fin.ext
    rw [h1]
    simp only [hv] at hi ⊢
    split_ifs at hi ⊢ <;> omega
  · intro i hi hi'
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := i) (y := k) (by rintro rfl; omega)
    rw [h1]
    simp only [hv] at hi hi' ⊢
    split_ifs at hi hi' ⊢ <;> omega

private theorem lift_prefixWord_eq_prod [Finite I] (p : PuncturedLine a) :
    FreeGroup.lift (fun i => xl n (rk e a i)) (xp a p.1) =
      ((List.range (rk e' (lineToConf a p) none).1).map (xl n)).prod := by
  have hn : n = Nat.card I := by rw [Nat.card_congr e]; simp
  subst hn
  have h0 := (rk e' (lineToConf a p) none).2
  have h1 := lt_iff hRk e e' a p
  generalize (rk e' (lineToConf a p) none).1 = k at h0 h1
  have h2 : (List.ofFn (rk e a).symm).map (fun i => (rk e a i).1) =
      List.range (k + (Nat.card I - k)) := by
    apply List.ext_getElem
    · simp; omega
    · intro i _ _; simp
  unfold xp
  rw [(hRk _ _ e a).2 _ (hRk _ _ (Finite.equivFin I) a).1, map_list_prod,
    ← filt k (Nat.card I - k), ← h2, List.filter_map, List.map_map, List.map_map]
  congr 2
  · funext i; simp
  · congr 1
    funext i
    simp [h1]
end

theorem fibre_free_braid_of (hHolNat : HolNat) (hPosV : PosV) (hFrC : FrC) (braidFirstLemma : BraidGroupFact2) (hHol : Hol) (hRk : BraidGroupFact1) (hPos : Pos) (braidPermutation₂ : BraidPermutationStatement) :
    FrB := by
  intro I _ n e e' a u v g hg k l hk hl
  have H := hHolNat _ _ _ _ (auxCountIdentity a) (braidOfConfPair e') (fw a) (br e') (lineToConf a)
    (FreeGroup.lift (fun i => xl n (rk e a i)))
    (fun p => (dn n (rk e' (lineToConf a p) none) (n - rk e' (lineToConf a p) none))⁻¹)
    (hHol _ _ _ (hFrC I a)) (hHol _ _ _ (braidFirstLemma _ n e').1) ?_ u v g hg
  · rw [H, hk, hl, inv_inv]
  intro p
  refine Filter.Eventually.of_forall fun q => ?_
  unfold auxCountIdentity
  split_ifs with c
  · have h := le_of hRk e e' a p q c.le
    rw [(braidOfConfPair_lineToConf_eq hRk e e' a hPosV p q _ _ rfl rfl h).1, map_mul, map_inv, lift_prefixWord_eq_prod hRk e e',
      lift_prefixWord_eq_prod hRk e e']
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd, prod_range_add_telescope]
    simp [mul_assoc]
  · have h := le_of hRk e e' a q p (not_lt.1 c)
    have h0 := (rk e' (lineToConf a q) none).2
    rw [(braidOfConfPair_lineToConf_eq hRk e e' a hPosV q p _ _ rfl rfl h).2]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd] at h0 ⊢
    generalize (rk e' (lineToConf a p) none).1 = m at h0
    rw [show n - m = d + (n - (m + d)) by omega, dn_add]
    simp

end PadicSections.GrothendieckTeichmullerTheory.T
