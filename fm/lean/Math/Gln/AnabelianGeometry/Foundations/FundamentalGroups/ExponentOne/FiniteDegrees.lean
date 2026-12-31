import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.FiniteDegreesReduction

noncomputable section

namespace PadicSections
namespace G

theorem frobeniusFiniteDegreesAtConstants_of_finite_points (h1a : InertialPairOfNontrivialImage) (h4 : InertialPairFiberFinite) (hPt : FinitePointsOverConstant)
    (hPi : FinitePointsOverInfinity) (hFr : FrobeniusOfResidueDegree) : FrobeniusFiniteDegreesAtConstants := by
  classical
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin m c hcinj hck
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap
      (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective p
  let WS : Set (ValuationSubring (HE.kz (F := ZMod p) p)) :=
    (⋃ i, {w : ValuationSubring (HE.kz (F := ZMod p) p) | ∃ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w ∧
        W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - c i) < 1}) ∪
    {w : ValuationSubring (HE.kz (F := ZMod p) p) | ∃ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w ∧ 1 < W.valuation (HE.ratFuncVariableInClosure (F := ZMod p))}
  have hWS : WS.Finite :=
    (Set.finite_iUnion (fun i => hPt p (c i) (hck i))).union (hPi p)
  let VS : Set (ValuationSubring (ConstantFieldCompositum₂ p (K' := K'))) := ⋃ w ∈ WS, InertialPairPointsOver p th w
  have hVS : VS.Finite :=
    Set.Finite.biUnion hWS (fun w _ => h4 hN hH p l hl hpl F K' hK th a hin w)
  let vOf : ValuationSubring (ConstantFieldCompositum₂ p (K' := K')) → ValuationSubring K' :=
    fun V => V.comap (algebraMap K' (ConstantFieldCompositum₂ p (K' := K')))
  let nf : ValuationSubring K' → ℕ := fun v => Classical.choose (hFr p F K' hK v)
  have hnf : ∀ v, 1 ≤ nf v ∧ ∀ s : ValuationSubring (HE.Cl K'), s ≠ ⊤ → HE.below s = v →
      ∃ ph : HE.GK K', HE.Fr p ph s (nf v) := fun v => Classical.choose_spec (hFr p F K' hK v)
  choose n hn1 hnc using hck
  let L : ℕ := ∏ i, n i
  have hL : 0 < L := Finset.prod_pos (fun i _ => by have := hn1 i; omega)
  have hcL : ∀ i, c i ^ (p ^ L) = c i := by
    intro i
    obtain ⟨q, hq⟩ : n i ∣ L := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    rw [hq]; exact pow_pow_mul_eq_self₅ p (n i) (c i) (hnc i) q
  have hck' : ∀ i, c i ∈ HE.kSet (K := RatFunc (ZMod p)) p := fun i => ⟨n i, hn1 i, hnc i⟩
  refine ⟨(hVS.image (fun V => nf (vOf V) * L)).toFinset, ?_, p, ?_⟩
  · intro d hd
    rw [Set.Finite.mem_toFinset] at hd
    obtain ⟨V, _, rfl⟩ := hd
    exact Nat.mul_pos (by have := (hnf (vOf V)).1; omega) hL
  intro r hr hrN k u hu s ta hs hta hpro hgeo hmv
  have hrp : r ≠ p := by omega
  have hthgeo : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, th ta x = x := (hin.ker ta).mpr hgeo
  have hth1 : th ta ≠ 1 := by
    intro h; apply hmv; rw [h]; rfl
  obtain ⟨W, hhit, hWin⟩ := h1a p l hl hpl F K' hK th a hin r s ta hr hrp hs hpro hta hth1
  have hWmem : W.comap (HE.kz (F := ZMod p) p).val.toRingHom ∈ WS := by
    by_contra hnot
    apply hmv
    have hnc : ∀ i, ¬ W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - c i) < 1 := by
      intro i h; exact hnot (Or.inl (Set.mem_iUnion.mpr ⟨i, W, rfl, h⟩))
    have hni : ¬ 1 < W.valuation (HE.ratFuncVariableInClosure (F := ZMod p)) := by
      intro h; exact hnot (Or.inr ⟨W, rfl, h⟩)
    have hzW : HE.ratFuncVariableInClosure (F := ZMod p) ∈ W := (W.valuation_le_one_iff _).mp (not_lt.mp hni)
    have hcW : ∀ i, c i ∈ W := by
      intro i
      by_cases h0 : c i = 0
      · rw [h0]; exact W.zero_mem
      · exact (W.valuation_le_one_iff _).mp (valuation_eq_one_of_mem_kSet₂ p W _ (hck' i) h0).le
    have hv1 : ∀ i, W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - c i) = 1 := by
      intro i
      exact le_antisymm ((W.valuation_le_one_iff _).mpr (W.sub_mem hzW (hcW i))) (not_lt.mp (hnc i))
    have hur : W.valuation (u ^ r) = 1 := by
      rw [hu, map_prod]
      exact Finset.prod_eq_one (fun i _ => by rw [map_pow, hv1 i, one_pow])
    have hu1 : W.valuation u = 1 := eq_one_of_pow_eq_one_linearOrdered _ r hr.ne_zero (by rw [← map_pow, hur])
    have hu0 : u ≠ 0 := by
      intro h; rw [h, map_zero] at hu1; exact zero_ne_one hu1
    have huW : u ∈ W := (W.valuation_le_one_iff _).mp hu1.le
    have hfixr : th ta (u ^ r) = u ^ r := by
      rw [hu]; exact map_prod_linear_factors_pow_of_fixed (th ta) c (fun i => hthgeo _ (hck' i)) k
    have hη : (th ta u / u) ^ r = 1 := by
      rw [div_pow, ← map_pow, hfixr, div_self (pow_ne_zero _ hu0)]
    have hlt : W.valuation (th ta u / u - 1) < 1 := by
      have e1 : th ta u / u - 1 = (th ta u - u) / u := by field_simp
      rw [e1, Valuation.map_div, hu1, div_one]
      exact hWin.2 u huW
    have := eq_one_of_pow_prime_eq_one_of_valuation_sub_lt_one p W r hr hrp _ hη hlt
    rwa [div_eq_one_iff_eq hu0] at this
  have hVmem : s.comap (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom ∈ VS :=
    Set.mem_biUnion hWmem ⟨r, s, W, hr, hrp, hhit, rfl, rfl⟩
  have hbelow : HE.below s = vOf (s.comap (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom) := by
    ext x; exact Iff.rfl
  obtain ⟨ph0, hph0⟩ := (hnf _).2 s hs hbelow
  obtain ⟨e, he⟩ := automorphismDegreeExists_holds p (RatFunc (ZMod p)) (th ph0)
  refine ⟨ph0 ^ L, nf (vOf (s.comap (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom)) * L, ?_,
    HE.frobenius_pow_degree_mul p hph0 L hL, ?_⟩
  · rw [Set.Finite.mem_toFinset]; exact ⟨_, hVmem, rfl⟩
  · intro i
    rw [map_pow]
    exact iterate_on_constants_of_actsOnConstantsWithDegree (th ph0) e he L hL (c i) (hck' i) (hcL i)

end G
end PadicSections
