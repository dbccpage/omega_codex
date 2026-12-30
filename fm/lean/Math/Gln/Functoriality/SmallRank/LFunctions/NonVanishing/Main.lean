import Gln.Functoriality.SmallRank.LFunctions.NonVanishing.AsaiProduct
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.HeckeCharacterSums
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ProductRegrouping
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.IrreducibleSupportProducts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct UnitaryConverseTheorem.N UnitaryConverseTheorem.TwistChoiceAlgebra
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ residueCardAbove invAsaiLValueAtOne yV zc RealSubfieldPlacesOutside ZZ ofIsobaricDatum)
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)} {Y : Multiset (CF k × ℝ)}
def aA (L : SortedCharacterDatum Y S n) (ξ : Hecke k) (w : AutomorphicTensorProduct.Pl k) (i : Fin n) : ℂ :=
  if h : w ∉ S then (SymplecticTransfer.qv w : ℂ) ^ (-(L.e ⟨w, h⟩ i).1) * _root_.cond (L.e ⟨w, h⟩ i).2 (un ξ w) 1 else 1
def yA (L : SortedCharacterDatum Y S n) (ξ : Hecke k) (v : V k) (i : Fin (n ^ 2)) : ℂ :=
  aA L ξ (chosenPlaceAbove₂ v).1 (eN n i).1 * aA L ξ (cO (chosenPlaceAbove₂ v)).1 (eN n i).2
theorem inf_good (L : SortedCharacterDatum Y S n) {ξ₀ ξ : Hecke k} {z : V k → ℂ} {B : Finset (V k)} {r : ℕ} (hB : IsUnramifiedWithValuesOutside ξ₀ z B)
    (hu : ∀ b, UH (mu (ξ₀.pow r) ξ b)) (ψ : UnitaryLift.UnramifiedTraceCharacter k)
    (hI : {v : V k | UnitaryLift.Split v ∧ ∀ i : Fin (n ^ 2), z v ^ (2 * r) * yA L ξ v i ≠ 1}.Infinite) :
    UnitaryLift.InfGood ψ (ofIsobaricDatum (dat L (mu (ξ₀.pow r) ξ) hu)) := by
  have fu := Filter.eventually_cofinite.1 (LocalCoefficients.BaseChangeRankOne.unr_ae ξ)
  have hI' := hI.sdiff ((B.finite_toSet.union (S.image UnitaryLift.orb).finite_toSet).union (fu.image UnitaryLift.orb))
  refine Set.Infinite.of_image (fun v : RealSubfieldPlacesOutside S => v.1) (hI'.mono ?_)
  rintro v ⟨⟨hs, hne⟩, hx⟩
  have hb : v ∉ B := fun h => hx (.inl (.inl h))
  have hS : v ∉ S.image UnitaryLift.orb := fun h => hx (.inl (.inr h))
  have hξ : ∀ w : Ov v, ξ.Unr w.1 := fun w => by
    by_contra c
    exact hx (.inr ⟨w.1, c, (mem_iff _ _).1 w.2⟩)
  let u : RealSubfieldPlacesOutside S := ⟨v, fun w hw => good_of hS w hw⟩
  have hφ := characterDatum_condition L (mu (ξ₀.pow r) ξ) hu
  have sat : UnitaryLift.IsSat ((ofIsobaricDatum (dat L (mu (ξ₀.pow r) ξ) hu)).F u) (satakeVectorAt (zero (dat L (mu (ξ₀.pow r) ξ) hu)) (cL L (mu (ξ₀.pow r) ξ)) u) :=
    isSatake_satakeVectorAt hφ u
  have hy : ∀ (w : Ov v) i, yV ((ofIsobaricDatum (dat L (mu (ξ₀.pow r) ξ) hu)).F u) (satakeVectorAt (zero (dat L (mu (ξ₀.pow r) ξ) hu)) (cL L (mu (ξ₀.pow r) ξ)) u)
      ((ofIsobaricDatum (dat L (mu (ξ₀.pow r) ξ) hu)).Z u) w i = aA L ξ w.1 i * un ξ₀ w.1 ^ r := fun w i => by
    have e := y_eq L _ hu sat 0 w i
    simp only [add_zero, neg_zero, Complex.cpow_zero, mul_one] at e
    refine e.trans ?_
    have e1 : aA L ξ w.1 i = (SymplecticTransfer.qv w.1 : ℂ) ^ (-(L.e (u.pf w) i).1) * _root_.cond (L.e (u.pf w) i).2 (un ξ w.1) 1 :=
      dif_pos (u.pf w).2
    have e2 : un (ξ₀.pow r) w.1 = un ξ₀ w.1 ^ r := by
      rw [un, localCharacter_npow, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]; rfl
    rw [e1]
    cases (L.e (u.pf w) i).2 <;> simp only [mu, cond_true, cond_false, unramifiedValue_mul, e2] <;> ring
  refine ⟨u, ⟨hs, unramified_ofIsobaricDatum hφ u fun w a x d => ?_, _, sat, fun w i j => ?_⟩, rfl⟩
  · have e1 := normChar_eq_one_of_norm_eq_one (x := ptV k w.1) (u := x) d ((L.e (u.pf w) a).1.im * Complex.I)
    have e2 := (hB v hb).1 w x d
    have e3 : lch (ξ₀.pow r) w.1 x = 1 := by rw [localCharacter_npow, MonoidHom.pow_apply, e2, one_pow]
    have e4 : lch (mu (ξ₀.pow r) ξ (L.e (u.pf w) a).2) w.1 x = 1 := by
      cases (L.e (u.pf w) a).2
      · exact e3
      · show lch ((ξ₀.pow r).mul ξ) w.1 x = 1
        rw [localCharacter_mul, MonoidHom.mul_apply, e3, one_mul]; exact hξ w x d
    exact (MonoidHom.mul_apply _ _ _).trans ((congrArg₂ (· * ·) e1 e4).trans (one_mul 1))
  · rw [hy, hy]
    have hz : ∏ w : Ov v, un ξ₀ w.1 = z v ^ 2 := (hB v hb).2
    rw [prod_placesAbove_of_split hs] at hz
    have hZ : z v ^ (2 * r) = un ξ₀ (chosenPlaceAbove₂ v).1 ^ r * un ξ₀ (cO (chosenPlaceAbove₂ v)).1 ^ r := by rw [pow_mul, ← hz, mul_pow]
    have h : w.1 ∈ ({(chosenPlaceAbove₂ v).1, cP (chosenPlaceAbove₂ v).1} : Finset _) := UnitaryConverseTheorem.UnitaryConverseAssembly.mem_orb (chosenPlaceAbove₂ v) ▸ w.2
    rcases Finset.mem_insert.1 h with h | h
    · obtain rfl : w = chosenPlaceAbove₂ v := Subtype.ext h
      have := hne ((eN n).symm (i, j))
      simp only [yA, Equiv.apply_symm_apply, hZ] at this
      intro e
      exact this (by rw [← e]; ring)
    · obtain rfl : w = cO (chosenPlaceAbove₂ v) := Subtype.ext (Finset.mem_singleton.1 h)
      have e0 : cO (cO (chosenPlaceAbove₂ v)) = chosenPlaceAbove₂ v := Subtype.ext (AutomorphyLiftingStatement.cPl_cPl _)
      have := hne ((eN n).symm (j, i))
      simp only [yA, Equiv.apply_symm_apply, hZ] at this
      intro e
      rw [e0] at e
      exact this (by rw [← e]; ring)
theorem ex_r {ι : Type} {D l : ℕ} (p : ι → Prop) (y : ι → Fin D → ℂ) {z : ι → ℂ} (hl : l.Prime) (hD : D + 3 ≤ l)
    (hz : ∀ v, z v ^ l = 1) (hi : {v | p v ∧ z v ≠ 1}.Infinite) : ∃ r : ℕ, {v | p v ∧ ∀ i, z v ^ (2 * r) * y v i ≠ 1}.Infinite := by
  by_contra hc
  push Not at hc
  have := RankinSelbergTheory.bad_le (ι := {v // p v}) (y := fun v => y v.1) (z := fun v => z v.1) hl (by omega) (fun v => hz v.1)
    (fun f => hi ((f.image Subtype.val).subset fun v h => ⟨⟨v, h.1⟩, h.2, rfl⟩)) (Finset.range l) fun r hr =>
      ⟨Finset.mem_range.1 hr, ((hc r).preimage Subtype.val_injective.injOn).subset fun v h => ⟨v.2, h⟩⟩
  rw [Finset.card_range] at this
  omega
def tP (χ : Hecke k) (Y : Multiset (CF k × ℝ)) : Multiset (CF k × ℝ) := Y.map fun p => (tF p.1 χ, p.2)
omit [IsCMField k] in
theorem cuspidalSupport_twist_eq_map_characters (I : In) (L : SortedCharacterDatum Y S n) (χ : Hecke k) (v : SymplecticTransfer.Pf k S) :
    ((tP χ Y).bind fun π => (supp (localComponentClass π.1.f v.1)).map (tw (nu _ (π.2 : ℂ)))) =
      (L.Z v).map fun z => BaseChangeAndInduction.ch (lch χ v.1 * nu _ z) := by
  have e := congrArg (Multiset.map (tw (lch χ v.1))) (L.su v)
  rw [Multiset.map_map, Multiset.map_bind] at e
  simp only [Function.comp_def, twist_charClass] at e
  rw [← e, tP, Multiset.bind_map]
  refine Multiset.bind_congr fun π _ => ?_
  obtain ⟨-, -, -, d, -, -, -, t, -⟩ := I.glob k π.1.rk π.1.f v.1 π.1.2
  show (supp (localComponentClass (π.1.f.tw χ) v.1)).map _ = _
  rw [(t χ).1, supp_tw (BaseChangeAndInduction.continuous_heckeChar_localChar χ v.1) (d.symm ▸ π.1.2), Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp, tw_tw]
  exact congrArg (tw · a) (MonoidHom.ext fun u => mul_comm _ _)
end CyclicBaseChange.IrreducibleSupportProducts
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct UnitaryConverseTheorem.N UnitaryConverseTheorem.TwistChoiceAlgebra CyclicBaseChange.IrreducibleSupportProducts
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem nVX (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (h : NonvanishingUnramifiedCM) (c : QuadraticRestrictionCharacterExists) : NonvanishingEvenCM := by
  intro k _ _ hk n T Y hn ev hp hY hr
  obtain ⟨κ0, h0⟩ := h k n T 1 hk hn hp zero_le_one
  obtain ⟨ξ, uξ, hξ⟩ := c k hk
  obtain ⟨m, hm⟩ := ev
  set o : CF k := cf (Hecke.one k).cusp one_pos with ho
  have so : ∀ v, (o.f.loc v).Sph := fun v => by
    refine ((I.glob k 1 (Hecke.one k).cusp v one_pos).2.2.2.2.2.2.2.2.2.2.1 {0} ?_ (by simp)).1
    have l1 : lch (Hecke.one k) v = 1 := MonoidHom.ext fun x => (Hecke.loc_apply (Hecke.one k) v x).trans rfl
    rw [AutomorphicTensorProduct.InducedTypeExistence.localComponentClass_hecke, l1, (cuspidal_charClass continuous_const).supp, Multiset.map_singleton, BaseChangeAndInduction.nu_zero]
  set Ys := Y + Multiset.replicate (m - (Y.map fun p => p.1.rk).sum) (o, (0 : ℝ)) with hYs
  have ok : IsUnitarySphericalShiftedFamily Ys T.S := fun p mp => by
    rcases Multiset.mem_add.1 mp with mp | mp
    · exact hY p mp
    · rw [Multiset.eq_of_mem_replicate mp]; exact ⟨AutomorphicTensorProduct.Ar.unitary_cusp_hecke_one, le_rfl, by norm_num, fun v _ => so v⟩
  have rk : 2 * (Ys.map fun p => p.1.rk).sum = n := by
    have : o.rk = 1 := rfl
    simp only [hYs, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate, this, smul_eq_mul]
    omega
  obtain ⟨L⟩ := nonempty_sortedCharacterDatum I ok hn rk
  obtain ⟨c', hc', hL⟩ := UnitaryConverseTheorem.N.tChr I F UnitaryLift.tUnrE k hk
  obtain ⟨l', ξ₀, z, B, lp, lL, f0, h1, hB, hi, -⟩ := hL (n ^ 2 + 3)
  obtain ⟨r, hI⟩ := ex_r UnitaryLift.Split (yA L ξ) lp lL (fun v => (h1 v).2) hi
  have uχ : UH (ξ₀.pow r) := AutomorphicTensorProduct.Ar.unitary_hecke_of_finite_order (f0 r)
  have hu : ∀ b, UH (mu (ξ₀.pow r) ξ b) := fun b => by
    cases b
    exacts [uχ, fun x => by
      show ‖(((ξ₀.pow r).χ x * ξ.χ x : ℂˣ) : ℂ)‖ = 1
      rw [Units.val_mul, norm_mul, uχ, uξ, one_mul]]
  have cs : ∀ w ∉ T.S, cv w ∉ T.S := fun v h c => h (by
    simp only [Types.S, Finset.mem_union, Finset.mem_image] at c ⊢
    rcases c with c | ⟨w, c, e⟩
    · exact .inr ⟨_, c, conjPlace_conjPlace₂ v⟩
    · have := congrArg cv e
      rw [conjPlace_conjPlace₂, conjPlace_conjPlace₂] at this
      exact .inl (this ▸ c))
  refine ⟨κ0, fun l hl => ?_⟩
  have mX : ∀ π ∈ tP (mu (ξ₀.pow r) ξ false) Ys + tP (mu (ξ₀.pow r) ξ true) Ys, ∃ b, ∃ p ∈ Ys,
      π = (tF p.1 (mu (ξ₀.pow r) ξ b), p.2) := fun π mπ => by
    rcases Multiset.mem_add.1 mπ with a | a <;> obtain ⟨p, mp, rfl⟩ := Multiset.mem_map.1 a
    exacts [⟨_, p, mp, rfl⟩, ⟨_, p, mp, rfl⟩]
  obtain ⟨N, R⟩ := core I AutomorphicTensorProduct.genericClassSegments_holds AutomorphicTensorProduct.irreducibleProductProperties_holds T l (tP (mu (ξ₀.pow r) ξ false) Ys + tP (mu (ξ₀.pow r) ξ true) Ys)
    (fun π mπ => by
      obtain ⟨b, p, mp, rfl⟩ := mX π mπ
      have : p.1.rk ≤ (Ys.map fun p => p.1.rk).sum :=
        Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem (fun p : CF k × ℝ => p.1.rk) mp)
      exact ⟨BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary p.1.f _ (hu b) (ok p mp).1, show p.1.rk ≤ n by omega, (ok p mp).2.1, (ok p mp).2.2.1⟩)
    (characterDatum_condition L _ hu) (cL_cont L _)
    (fun v hv π mπ => by
      obtain ⟨b, p, mp, rfl⟩ := mX π mπ
      obtain ⟨-, -, G, d, -, -, -, t, -⟩ := I.glob k p.1.rk p.1.f v p.1.2
      show HasIrreducibleSupportProduct _ (localComponentClass (p.1.f.tw _) v)
      rw [(t _).1]
      exact hasIrreducibleSupportProduct_twist AutomorphicTensorProduct.irreducibleProductProperties_holds G (d.symm ▸ p.1.2) (BaseChangeAndInduction.continuous_heckeChar_localChar _ v) (hasIrreducibleSupportProduct_of_spherical I AutomorphicTensorProduct.irreducibleProductProperties_holds p.1 (ok p mp).1 ((ok p mp).2.2.2 v hv)))
    (fun v => by
      have e := congrArg (Multiset.map fun a : ℂ × Bool => BaseChangeAndInduction.ch (lch (mu (ξ₀.pow r) ξ a.2) v.1 * nu _ a.1)) (L.he v)
      rw [Multiset.map_map, Multiset.map_add, Multiset.map_map, Multiset.map_map] at e
      rw [Multiset.add_bind, cuspidalSupport_twist_eq_map_characters I L, cuspidalSupport_twist_eq_map_characters I L]
      exact e.symm.trans (Multiset.map_congr rfl fun i _ => congrArg BaseChangeAndInduction.ch (nu_cL L _ hu v i).symm))
  obtain ⟨τ, y, t, ne⟩ := h0 l hl _ N (dat_low L _ hu) (asai_product_of_characterDatum I ok cs L hu hξ) fun ψ => IrreducibleSupportProducts.inf_good L hB hu ψ hI
  exact ⟨ξ₀.pow r, τ, f0 r, ⟨y, t⟩, fun p mp => R τ y t ne (tF p.1 (ξ₀.pow r), p.2)
    (Multiset.mem_add.2 (.inl (Multiset.mem_map.2 ⟨p, Multiset.mem_add.2 (.inl mp), rfl⟩)))⟩
end CyclicBaseChange
