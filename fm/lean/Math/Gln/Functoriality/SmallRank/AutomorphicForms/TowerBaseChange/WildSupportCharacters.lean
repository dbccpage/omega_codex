import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.CyclicStepSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open WeilDeligneTheory BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
section
variable {x : Pt}
theorem FF_map_thc_tw_inv_eq_ip (S : Multiset (Cl x)) (μ : Chr x) : FF ((S.map mirrorClass).map (tw μ⁻¹)) S 0 = ip (S.map (tw μ)) S := by
  rw [rankinSelbergPoleOrder_zero, ← scalarProduct_map_classDual, LocalBaseChange₃.map_classDual_twist_inv_classDual]
  simp [Multiset.map_map, mirrorClass_mirrorClass]
theorem exists_chars_of_principalSeries {R : Multiset (Cl x)} (h : PS R) : ∃ X : Multiset (Chr x), (∀ ξ ∈ X, Continuous ξ) ∧ R = X.map ch := by
  induction R using Multiset.induction_on with
  | empty => exact ⟨0, by simp, rfl⟩
  | cons a R ih =>
    obtain ⟨X, c, rfl⟩ := ih fun b m => h b (Multiset.mem_cons_of_mem m)
    obtain ⟨χ, k, rfl⟩ := exists_charClass_of_dim_eq_one (h a (Multiset.mem_cons_self _ _))
    exact ⟨χ ::ₘ X, fun ξ m => (Multiset.mem_cons.1 m).elim (· ▸ k) (c ξ), by simp⟩
def charQuotientMultiset (X : Multiset (Chr x)) : Multiset (Cl x) := ch 1 ::ₘ X.bind fun ξ => X.map fun ξ' => ch (ξ⁻¹ * ξ')
theorem card_charQuotientMultiset (X : Multiset (Chr x)) : (charQuotientMultiset X).card = X.card ^ 2 + 1 := by
  simp [charQuotientMultiset, Multiset.card_bind, sq]
theorem principalSeries_charQuotientMultiset {X : Multiset (Chr x)} (hX : ∀ ξ ∈ X, Continuous ξ) : PS (charQuotientMultiset X) := fun e m => by
  rcases Multiset.mem_cons.1 m with rfl | m
  · exact dim_charClass continuous_const
  · obtain ⟨ξ, h1, h2⟩ := Multiset.mem_bind.1 m
    obtain ⟨ξ', h3, rfl⟩ := Multiset.mem_map.1 h2
    exact dim_charClass ((hX ξ h1).inv.mul (hX ξ' h3) :)
theorem count_ch_mul_cons_map_ch {X : Multiset (Chr x)} {b : Cl x} (hX : ∀ ξ ∈ X, Continuous ξ) (hb : dm b ≠ 1) (μ : Chr x) (ξ : Chr x)
    (hk : Continuous (μ * ξ)) : (b ::ₘ X.map ch).count (ch (μ * ξ)) = X.count (μ * ξ) := by
  rw [Multiset.count_cons_of_ne (fun e => hb (by rw [← e]; exact dim_charClass hk)), Multiset.count_map_eq_count' _ _ charClass_injective]
theorem ip_map_tw_eq_count_charQuotientMultiset {X : Multiset (Chr x)} {b : Cl x} (hX : ∀ ξ ∈ X, Continuous ξ) (hb : dm b ≠ 1)
    (hst : ∀ η : Chr x, Continuous η → tw η b = b → η = 1) {μ : Chr x} (hμ : Continuous μ) :
    ip ((b ::ₘ X.map ch).map (tw μ)) (b ::ₘ X.map ch) = (charQuotientMultiset X).count (ch μ) := by
  have h1 : (b ::ₘ X.map ch).count (tw μ b) = if ch μ = ch 1 then 1 else 0 := by
    have n : tw μ b ∉ X.map ch := fun m => by
      obtain ⟨ξ, hξ, e⟩ := Multiset.mem_map.1 m
      exact hb (by rw [← rank_class_twist hμ b, ← e]; exact dim_charClass (hX ξ hξ))
    rw [Multiset.count_cons, Multiset.count_eq_zero.2 n, zero_add]
    by_cases e : μ = 1
    · simp [e, tw_one]
    · rw [if_neg fun k => e (hst μ hμ k), if_neg fun k => e (charClass_injective k)]
  rw [Multiset.map_cons, classScalarProduct_cons_left, h1, charQuotientMultiset, Multiset.count_cons, Multiset.count_bind, add_comm]
  refine congrArg₂ _ ?_ rfl
  rw [ip, Multiset.map_map, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun ξ m => ?_)
  have hc := hμ.mul (hX ξ m)
  have hc : Continuous (μ * ξ) := hc
  simp only [Function.comp, twist_charClass]
  rw [count_ch_mul_cons_map_ch hX hb μ ξ hc]
  have inj : Function.Injective fun ξ' : Chr x => ch (ξ⁻¹ * ξ') := fun _ _ e => mul_left_cancel (charClass_injective e)
  rw [show ch μ = (fun ξ' : Chr x => ch (ξ⁻¹ * ξ')) (μ * ξ) by
    show ch μ = ch (ξ⁻¹ * (μ * ξ))
    exact congrArg ch (MonoidHom.ext fun u => by simp [MonoidHom.mul_apply, mul_comm, mul_left_comm]), Multiset.count_map_eq_count' _ _ inj]
theorem filter_dim_one_eq_charQuotientMultiset {X : Multiset (Chr x)} {b : Cl x} {Y : Multiset (Cl x)} (hX : ∀ ξ ∈ X, Continuous ξ) (hb : dm b ≠ 1)
    (hst : ∀ η : Chr x, Continuous η → tw η b = b → η = 1)
    (hY : ∀ χ : Chr x, Continuous χ → Y.count (ch χ⁻¹) = FF (((b ::ₘ X.map ch).map mirrorClass).map (tw χ)) (b ::ₘ X.map ch) 0) :
    Y.filter (fun e => dm e = 1) = charQuotientMultiset X := by
  ext e
  by_cases he : dm e = 1
  · obtain ⟨μ, hμ, rfl⟩ := exists_charClass_of_dim_eq_one he
    have e0 : (μ⁻¹)⁻¹ = μ := by ext u; simp
    have h := (congrArg (fun t => Y.count (ch t)) e0.symm).trans ((hY μ⁻¹ (hμ.inv :)).trans (FF_map_thc_tw_inv_eq_ip _ μ))
    rw [Multiset.count_filter_of_pos (p := fun e => dm e = 1) he]
    exact h.trans (ip_map_tw_eq_count_charQuotientMultiset hX hb hst hμ)
  · rw [Multiset.count_filter_of_neg (p := fun e => dm e = 1) he, Multiset.count_eq_zero.2 fun m => he (principalSeries_charQuotientMultiset hX e m)]
theorem rk_ps {T : Multiset (Cl x)} (h : PS T) : BaseChangeAndInduction.rk T = T.card := by
  rw [BaseChangeAndInduction.rk, Multiset.map_congr rfl h]; simp
theorem exists_dim_ne_one_not_dvd {b : Cl x} {R Y : Multiset (Cl x)} {p : ℕ} (hp : p.Prime) (hpb : p ∣ dm b) (hb : dm b ≠ 1) (hR : PS R)
    (hst : ∀ η : Chr x, Continuous η → tw η b = b → η = 1)
    (hY : ∀ χ : Chr x, Continuous χ → Y.count (ch χ⁻¹) = FF (((b ::ₘ R).map mirrorClass).map (tw χ)) (b ::ₘ R) 0)
    (hr : BaseChangeAndInduction.rk Y = BaseChangeAndInduction.rk (b ::ₘ R) ^ 2) : ∃ e ∈ Y, dm e ≠ 1 ∧ ¬ p ∣ dm e := by
  obtain ⟨X, hX, rfl⟩ := exists_chars_of_principalSeries hR
  have f := filter_dim_one_eq_charQuotientMultiset hX hb hst hY
  by_contra hn
  push_neg at hn
  have h1 : p ∣ BaseChangeAndInduction.rk (Y.filter fun e => ¬ dm e = 1) := Multiset.dvd_sum fun n m => by
    obtain ⟨e, me, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨m1, m2⟩ := Multiset.mem_filter.1 me
    exact hn e m1 m2
  have h2 : BaseChangeAndInduction.rk Y = BaseChangeAndInduction.rk (Y.filter fun e => dm e = 1) + BaseChangeAndInduction.rk (Y.filter fun e => ¬ dm e = 1) := by
    rw [← rk_add, Multiset.filter_add_not]
  have h3 : BaseChangeAndInduction.rk (Y.filter fun e => dm e = 1) = X.card ^ 2 + 1 := by
    rw [f, rk_ps (principalSeries_charQuotientMultiset hX), card_charQuotientMultiset]
  have h4 : BaseChangeAndInduction.rk (b ::ₘ X.map ch) = dm b + X.card := by
    rw [rk_cons, rk_ps (show PS (X.map ch) from hR)]; simp
  obtain ⟨c, hc⟩ := hpb
  obtain ⟨r, hr'⟩ := h1
  rw [hr, h3, h4, hr', hc] at h2
  have : p * (c * (p * c + 2 * X.card)) = p * r + 1 := by nlinarith
  have : p ∣ 1 := (Nat.dvd_add_right (Dvd.intro _ rfl)).1 (this ▸ Dvd.intro _ rfl)
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)
end
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem exists_absNorm_eq_prime_pow (w : Pl k') : ∃ p f : ℕ, p.Prime ∧ Ideal.absNorm w.asIdeal = p ^ f := by
  have := w.isMaximal
  let _ := Ideal.Quotient.field w.asIdeal
  have : Finite (𝓞 k' ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  have := Fintype.ofFinite (𝓞 k' ⧸ w.asIdeal)
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 k' ⧸ w.asIdeal)
  obtain ⟨n, hp', e⟩ := FiniteField.card (𝓞 k' ⧸ w.asIdeal) p
  exact ⟨p, n, hp', by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, e]⟩
theorem rk_support_eq_rank (I : In) (A : Isob k) (v : Pl k) : BaseChangeAndInduction.rk (isobaricSupport A v) = rank A := by
  induction A using Multiset.induction_on with
  | empty => simp [isobaricSupport, rank]
  | cons π A ih =>
    have e : isobaricSupport (π ::ₘ A) v = supp (localComponentClass π.f v) + isobaricSupport A v := by simp [isobaricSupport]
    have g := (I.glob k π.rk π.f v π.2).2.2.2.1
    rw [e, rk_add, ih, BaseChangeAndInduction.rk_supp (by rw [g]; exact π.2), g]
    simp [rank]
theorem rank_dual₂ (A : Isob k) : rank (dualI A) = rank A := by
  simp [rank, dualI, Multiset.map_map]
theorem map_pow_tens (s t : Multiset ℂ) (f : ℕ) : (tens s t).map (· ^ f) = tens (s.map (· ^ f)) (t.map (· ^ f)) := by
  simp only [tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, mul_pow]
theorem isWeakTensorProduct_of_isWeakBaseChange {h : k ≤ k'} {X Z Y : Isob k} {X' Z' Y' : Isob k'} (hW : IsWeakTensorProduct₂ X Z Y) (a : WBC h X X') (b : WBC h Z Z')
    (c : WBC h Y Y') : IsWeakTensorProduct₂ X' Z' Y' := by
  filter_upwards [a, b, c, eventually_placeUnder (h := h) hW] with w ea eb ec ew
  rw [ec, ew, map_pow_tens, ea, eb]
theorem unitary_dual {A : Isob k} (u : Unit A) : Unit (dualI A) := fun π m => by
  obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 m
  exact (u ρ hρ).dual
theorem isobaricSupport_one_eq_trivialChar (v : Pl k) : isobaricSupport (oneI k) v = {ch 1} := by
  simp only [isobaricSupport, oneI, Multiset.singleton_bind]
  rw [localClass_hecke_one_eq_nu_zero, BaseChangeAndInduction.nu_zero]; exact (cuspidal_charClass continuous_const).supp
end
theorem dropW (I : In) (F : Fl) (bt : BaseChangeAlongTowers) (rt : RkT) : WildClassBreaks := by
  intro k _ _ hk Bs k' _ h A A' w t uA uA' e Q Y Q' Y' a z R uQ uY hW hS hR ha hc uQ' uY' eQ eY hQc nQ nY
  have : IsCMField k' := isCMField_of_tower t
  by_contra hlt
  have uQ1 : Unit {Q} := fun π m => by obtain rfl := Multiset.mem_singleton.1 m; exact uQ
  have hQ1 : isobaricSupport {Q} (und h w) = tw (nu _ z) a ::ₘ R := by simpa [isobaricSupport] using hS
  rcases splitPlace_supportLift I F bt t hk h _ w rfl A {Q} A' Q' a z R uA uQ1 uA' uQ' e eQ ha hQ1 with lt | ⟨a', m, d, R', hQ', pR⟩
  · exact hlt lt
  have pR' := pR hR
  have db : dm (tw (nu _ z) a') = dm a := (rank_class_twist (nu_cont z) a').trans d
  obtain ⟨p, f, hp, hq⟩ := exists_absNorm_eq_prime_pow w
  have hpa : p ∣ dm a := by
    by_contra hn
    exact hc (by rw [hq]; exact Nat.Coprime.pow_right f ((Nat.Prime.coprime_iff_not_dvd hp).2 hn).symm)
  have hd1 : dm (tw (nu _ z) a') ≠ 1 := fun e1 => by
    rw [db] at e1; rw [e1] at hpa; exact hp.one_lt.ne' (Nat.dvd_one.1 hpa)
  have wt : IsWeakTensorProduct₂ (dualI Q') Q' Y' := isWeakTensorProduct_of_isWeakBaseChange hW ((I.wops k k' h {Q} {Q} Q' Q').2 eQ).2.2.1 eQ eY
  obtain ⟨c, hc'⟩ := I.weakProductFinitePlacesNonunitary₂ k' (dualI Q') Q' Y' (unitary_dual uQ') uQ' wt
  have G : GoodPsi (ptV k' w) (ψv w) := (I.glob k' 1 (Hecke.one k').cusp w one_pos).2.2.1
  have cY := BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global I.glob Y' w
  have hY : ∀ χ : Chr (ptV k' w), Continuous χ → (isobaricSupport Y' w).count (ch χ⁻¹) = FF ((isobaricSupport (dualI Q') w).map (tw χ)) (isobaricSupport Q' w) 0 :=
    I.chSupp _ (ψv w) _ _ _ (c w) G cY (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global I.glob _ w) (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global I.glob _ w) (hc' w).1 fun χ k => by
      simpa only [isobaricTwistedLocalGamma, isobaricSupport_one_eq_trivialChar] using (hc' w).2 χ k
  have rQ : rank Q' = Q.rk := by
    rw [((I.wops k k' h {Q} {Q} Q' Q').2 eQ).2.1]; simp [rank]
  have rY : BaseChangeAndInduction.rk (isobaricSupport Y' w) = Q.rk ^ 2 := by
    rw [rk_support_eq_rank I, rt k' _ _ _ wt, rank_dual₂, rQ, sq]
  have hr : BaseChangeAndInduction.rk (isobaricSupport Y' w) = BaseChangeAndInduction.rk (isobaricSupport Q' w) ^ 2 := by rw [rY, rk_support_eq_rank I, rQ]
  rw [BaseChangeAndInduction.LocalBaseChange₃.isobaricSupport_isobaricDual_eq_map I.glob] at hY
  rw [hQ'] at hY hr
  obtain ⟨e₀, me, ne, nd⟩ := exists_dim_ne_one_not_dvd hp (db ▸ hpa) hd1 pR' (nQ _ (by rw [hQ']; exact Multiset.mem_cons_self _ _)) hY hr
  have cu := cY e₀ me
  have le : dm e₀ ≤ Q.rk ^ 2 := rY ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ me)
  have co : (dm e₀).Coprime (Ideal.absNorm w.asIdeal) := by
    rw [hq]; exact Nat.Coprime.pow_right f ((Nat.Prime.coprime_iff_not_dvd hp).2 nd).symm
  have dv := hQc _ cu.pos le co
  obtain ⟨η, ck, po, -, fx⟩ := I.tame (ptV k' w) e₀ cu (by have := cu.pos; omega) dv
  rw [nY e₀ me η ck fx, orderOf_one] at po
  exact Nat.not_prime_one po
theorem dropW_of_bct_of_rkT (I : In) (F : Fl) (bt : BaseChangeAlongTowers) (rt : RkT) : WildClassBreaks := dropW I F bt rt
end AutomorphicTensorProduct
end
end
