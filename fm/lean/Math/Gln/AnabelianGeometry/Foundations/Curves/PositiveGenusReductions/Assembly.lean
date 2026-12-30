import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.Statements
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.JoinIndex

noncomputable section

namespace PadicSections
namespace G

open B

def grdOne2R4Glue_K {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    {l n : ℕ} {S : Fin n → HPlace k₁ L} (O : ValuationSubring k₁)
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) (v : ValuationSubring N) :
    Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)) :=
  grdOneH0 (l := l) N ⊔ ⨆ (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (_ : TowerValuationLiesOver O W ∧ W.comap N.val.toRingHom = v), grdOneD W ⊓ grdOneH N

theorem grdOne2R4Glue_K_eq {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    {l n : ℕ} {S : Fin n → HPlace k₁ L} {O : ValuationSubring k₁}
    {N : IntermediateField L (twT k₁ L A l (Set.range S))}
    (hConj : ∀ W W' : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W →
      TowerValuationLiesOver O W' → W.comap N.val.toRingHom = W'.comap N.val.toRingHom →
      (grdOneD W ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N = (grdOneD W' ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N)
    (W : ValuationSubring (twT k₁ L A l (Set.range S))) (hW : TowerValuationLiesOver O W) :
    grdOne2R4Glue_K (l := l) O N (W.comap N.val.toRingHom) = (grdOneD W ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N := by
  apply le_antisymm
  · refine sup_le le_sup_right (iSup₂_le fun W' hW' => ?_)
    rw [← hConj W' W hW'.1 hW hW'.2]
    exact le_sup_left
  · exact sup_le (le_sup_of_le_right (le_iSup₂_of_le W ⟨hW, rfl⟩ le_rfl)) le_sup_left

theorem grdOne2R4Glue_K_empty {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    {l n : ℕ} {S : Fin n → HPlace k₁ L} {O : ValuationSubring k₁}
    {N : IntermediateField L (twT k₁ L A l (Set.range S))} (v : ValuationSubring N)
    (h : ¬ ∃ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W ∧ W.comap N.val.toRingHom = v) :
    grdOne2R4Glue_K (l := l) O N v = grdOneH0 (l := l) N :=
  le_antisymm (sup_le le_rfl (iSup₂_le fun W hW => absurd ⟨W, hW⟩ h)) le_sup_left

theorem grdOne2R4Glue_of (hFin : FiniteGoodReductionsPosGenus) (hCnt : UnramifiedKernelIndex) (hConjS : DecompositionImageWellDefined)
    (hHeart : LayerTwoFieldBound) (hR1 : DecompositionImageCardLe) : GoodReductionGeneraSumEq := by
  classical
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N hN gN hgen
  have hV := hFin hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN
  have hConj := hConjS hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN
  obtain ⟨hH0le, hcnt⟩ := hCnt hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN gN hgen
  set Vs := hV.toFinset with hVs
  let e : Fin Vs.card ≃ Vs := Vs.equivFin.symm
  have hmem : ∀ i, ∃ gv : ℤ, 1 ≤ gv ∧ grdOneGood (grdOneIota (k₁ := k₁) N) O (e i).1 gv :=
    fun i => hV.mem_toFinset.1 (e i).2
  let w : Fin Vs.card → ValuationSubring N := fun i => (e i).1
  let gs : Fin Vs.card → ℤ := fun i => Classical.choose (hmem i)
  have hgd : ∀ i, 1 ≤ gs i ∧ grdOneGood (grdOneIota (k₁ := k₁) N) O (w i) (gs i) :=
    fun i => Classical.choose_spec (hmem i)
  have hinj : Function.Injective w := fun i j h => e.injective (Subtype.ext h)
  have hall : ∀ (v : ValuationSubring N) (gv : ℤ), 1 ≤ gv → grdOneGood (grdOneIota (k₁ := k₁) N) O v gv →
      ∃ i, w i = v := by
    intro v gv h1 hv
    have hv' : v ∈ Vs := hV.mem_toFinset.2 ⟨gv, h1, hv⟩
    exact ⟨e.symm ⟨v, hv'⟩, by simp [w]⟩
  obtain ⟨be, hsum, hidx⟩ := hHeart hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN gN hgen
    Vs.card w gs hinj hgd hall
  have hl1 : 1 < l := hl.one_lt
  have hl0 : 0 < l := hl.pos
  have hcomm := ringOverBase_comm (l := l) N
  let K : Fin Vs.card → Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)) := fun i => grdOne2R4Glue_K (l := l) O N (w i)
  have hKP : ∀ i, K i ≤ grdOneH N := fun i =>
    sup_le hH0le (iSup₂_le fun W _ => inf_le_right)
  have hH0K : ∀ i, grdOneH0 (l := l) N ≤ K i := fun i => le_sup_left
  have hcnt0 : (grdOneH0 (l := l) N).relIndex (grdOneH N) ≠ 0 := by
    rw [hcnt]; exact (pow_pos hl0 _).ne'
  have hmid : ∀ X : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)), grdOneH0 (l := l) N ≤ X → X ≤ grdOneH N →
      (grdOneH0 (l := l) N).relIndex X ≠ 0 := by
    intro X h1 h2 h0
    apply hcnt0
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ h1 h2, h0, zero_mul]
  have hKfin : ∀ i, (grdOneH0 (l := l) N).relIndex (K i) ≠ 0 := fun i => hmid _ (hH0K i) (hKP i)
  have hKb : ∀ i, (grdOneH0 (l := l) N).relIndex (K i) ≤ l ^ (2 * (gs i).toNat) := by
    intro i
    by_cases hex : ∃ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W ∧ W.comap N.val.toRingHom = w i
    · obtain ⟨W, hW, hc⟩ := hex
      have hK : K i = (grdOneD W ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N := by
        show grdOne2R4Glue_K (l := l) O N (w i) = _
        rw [← hc]; exact grdOne2R4Glue_K_eq hConj W hW
      rw [hK]
      have hg : grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) (gs i) := by
        rw [hc]; exact (hgd i).2
      exact hR1 hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW N hN (gs i) hg
    · have hK : K i = grdOneH0 (l := l) N := grdOne2R4Glue_K_empty (w i) hex
      rw [hK, Subgroup.relIndex_self]
      exact Nat.one_le_pow _ _ hl0
  have hH1eq : (grdOneH0 (l := l) N ⊔ ⨆ (W : ValuationSubring (twT k₁ L A l (Set.range S)))
      (_ : ∃ gW : ℤ, 1 ≤ gW ∧ grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW),
      grdOneD W ⊓ grdOneH N) = grdOneH0 (l := l) N ⊔ ⨆ i ∈ (Finset.univ : Finset (Fin Vs.card)), K i := by
    apply le_antisymm
    · refine sup_le le_sup_left (iSup₂_le fun W hW => ?_)
      obtain ⟨gW, h1, hg⟩ := hW
      obtain ⟨i, hi⟩ := hall _ gW h1 hg
      exact le_sup_of_le_right (le_iSup₂_of_le i (Finset.mem_univ i)
        (le_sup_of_le_right (le_iSup₂_of_le W ⟨valuationLiesOverAlong_of_restriction hg.1, hi.symm⟩ le_rfl)))
    · refine sup_le le_sup_left (iSup₂_le fun i _ => sup_le le_sup_left (iSup₂_le fun W hW => ?_))
      obtain ⟨_, hc⟩ := hW
      have hg : grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) (gs i) := by
        rw [hc]; exact (hgd i).2
      exact le_sup_of_le_right (le_iSup₂_of_le W ⟨gs i, (hgd i).1, hg⟩ le_rfl)
  have hprod := grdOne2R4Grp_fin hH0le hcomm K hKP hKfin Finset.univ
  rw [← hH1eq] at hprod
  have hyp172 : (grdOneH0 (l := l) N ⊔ ⨆ (W : ValuationSubring (twT k₁ L A l (Set.range S)))
      (_ : ∃ gW : ℤ, 1 ≤ gW ∧ grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW),
      grdOneD W ⊓ grdOneH N) ≤ grdOneH N := sup_le hH0le (iSup₂_le fun W _ => inf_le_right)
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _ (le_sup_left : grdOneH0 (l := l) N ≤ _) hyp172
  rw [hcnt] at hmul
  let ns : Fin Vs.card → ℕ := fun i => (gs i).toNat
  have hns : ∀ i, ((ns i : ℕ) : ℤ) = gs i := fun i => Int.toNat_of_nonneg (by linarith [(hgd i).1])
  have hsumns : ((∑ i, ns i : ℕ) : ℤ) = ∑ i, gs i := by push_cast [hns]; rfl
  have hpowprod : ∏ i, l ^ (2 * ns i) = l ^ (2 * ∑ i, ns i) := by
    rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  have hKb' : ∏ i, (grdOneH0 (l := l) N).relIndex (K i) ≤ l ^ (2 * ∑ i, ns i) := by
    rw [← hpowprod]; exact Finset.prod_le_prod' fun i _ => hKb i
  have norms_le_uniformBound : l ^ (2 * gN.toNat) ≤ l ^ (2 * ∑ i, ns i + be) := by
    rw [← hmul, pow_add]
    exact Nat.mul_le_mul (hprod.trans hKb') hidx
  have hexp := (Nat.pow_le_pow_iff_right hl1).1 norms_le_uniformBound
  have hgN0 : 0 ≤ gN := by
    have : (0 : ℤ) ≤ ∑ i, gs i := Finset.sum_nonneg fun i _ => by linarith [(hgd i).1]
    omega
  have hgNc : ((gN.toNat : ℕ) : ℤ) = gN := Int.toNat_of_nonneg hgN0
  have hexpZ : (2 * (gN.toNat : ℤ)) ≤ 2 * ((∑ i, ns i : ℕ) : ℤ) + be := by exact_mod_cast hexp
  rw [hgNc, hsumns] at hexpZ
  have hbe : be = 0 := by omega
  have hS : ∑ i, gs i = gN := by omega
  have hSn : ∑ i, ns i = gN.toNat := by omega
  subst hbe
  have hH1idx : (grdOneH0 (l := l) N ⊔ ⨆ (W : ValuationSubring (twT k₁ L A l (Set.range S)))
      (_ : ∃ gW : ℤ, 1 ≤ gW ∧ grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW),
      grdOneD W ⊓ grdOneH N).relIndex (grdOneH N) = 1 := by
    have h0 : (grdOneH0 (l := l) N ⊔ ⨆ (W : ValuationSubring (twT k₁ L A l (Set.range S)))
      (_ : ∃ gW : ℤ, 1 ≤ gW ∧ grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW),
      grdOneD W ⊓ grdOneH N).relIndex (grdOneH N) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact (pow_pos hl0 _).ne' hmul.symm
    simp only [pow_zero] at hidx
    omega
  have hfull : ∀ i, (grdOneH0 (l := l) N).relIndex (K i) = l ^ (2 * ns i) := by
    by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ := hc
    have hlt : ∏ i, (grdOneH0 (l := l) N).relIndex (K i) < ∏ i, l ^ (2 * ns i) :=
      Finset.prod_lt_prod₀ (fun i _ => Nat.pos_of_ne_zero (hKfin i)) (fun i _ => hKb i)
        ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hKb j) hj⟩
    rw [hH1idx, mul_one] at hmul
    rw [hpowprod, hSn, ← hmul] at hlt
    exact absurd hprod (not_le.2 hlt)
  refine ⟨⟨Vs.card, w, gs, hinj, hgd, hall, hS⟩, ?_, ?_⟩
  · intro W hW gW hg
    have hR := hR1 hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW N hN gW hg
    have hX0 := hmid ((grdOneD W ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N) le_sup_right
      (sup_le inf_le_right hH0le)
    by_cases h1 : 1 ≤ gW
    · obtain ⟨i, hi⟩ := hall _ gW h1 hg
      have hgi : gW = gs i := grdOne2R5_good_unique hg (hi ▸ (hgd i).2)
      have hK : K i = (grdOneD W ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N := by
        show grdOne2R4Glue_K (l := l) O N (w i) = _
        rw [hi]; exact grdOne2R4Glue_K_eq hConj W hW
      rw [← hK, hfull i, hgi]
    · have : gW.toNat = 0 := by omega
      rw [this, mul_zero, pow_zero] at hR ⊢
      omega
  · exact le_antisymm hyp172 (Subgroup.relIndex_eq_one.1 hH1idx)

end G
end PadicSections
