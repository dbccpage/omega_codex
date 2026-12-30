import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.ResidueDegreeSum
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open BaseChangeAndInduction.CuspFormLocalComponents₂
namespace Ai
namespace SimpleSupercuspidalChoice
theorem grp {H : Type*} [CommGroup H] (g c : H) {j d N : ℕ} (hcop : Nat.Coprime N d) (hj : j < d) (j0 : j ≠ 0)
    (o : orderOf g = d) (e : c = (g ^ j) ^ N * c) : False := by
  have e2 : (g ^ j) ^ N = 1 := by simpa using e.symm
  have e3 : (g ^ j) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, ← o, pow_orderOf_eq_one, one_pow]
  have e4 : g ^ j = 1 := orderOf_eq_one_iff.1
    (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one e2) (orderOf_dvd_of_pow_eq_one e3))
  have e5 := orderOf_dvd_of_pow_eq_one e4
  rw [o] at e5
  exact j0 (Nat.eq_zero_of_dvd_of_lt e5 hj)
section ms
variable {x : Pt}
theorem exists_singleton_of_classScalarProduct_eq_one {S : Multiset (Cl x)} (h : ip S S = 1) : ∃ a, S = {a} := by
  have h1 : Multiset.card S ≤ (S.map fun a => S.count a).sum := by
    have : ∀ T : Multiset (Cl x), (∀ a ∈ T, 1 ≤ S.count a) → Multiset.card T ≤ (T.map fun a => S.count a).sum := by
      intro T
      induction T using Multiset.induction_on with
      | empty => simp
      | cons a T ih =>
        intro hT
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
        have := ih fun b hb => hT b (Multiset.mem_cons_of_mem hb)
        have := hT a (Multiset.mem_cons_self _ _)
        omega
    exact this S fun a ha => Multiset.one_le_count_iff_mem.2 ha
  have h2 : Multiset.card S ≤ 1 := by rw [ip] at h; omega
  have h3 : Multiset.card S ≠ 0 := by
    intro e
    rw [Multiset.card_eq_zero] at e
    rw [e] at h
    simp [ip] at h
  exact Multiset.card_eq_one.1 (by omega)
theorem classScalarProduct_singleton_singleton (a c : Cl x) : ip {a} {c} = if a = c then 1 else 0 := by
  simp [ip, Multiset.count_singleton]
theorem support_twist_of_cuspidal {a : Cl x} (h : Cu a) (δ : ℂ) : supp (tw (nu x δ) a) = {tw (nu x δ) a} := (h.tw (nu_cont δ)).supp
end ms
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem unit_s {K : Fld} [NumberField K] {N : ℕ} (h0 : 0 < N) {π : Cusp K (Fin N)} (u : π.Unitary) : AutomorphicTensorProduct.Unit ({cf π h0} : Isob K) := by
  intro p hp
  rw [Multiset.mem_singleton] at hp
  subst hp
  exact u
theorem ne_twist_pow_of_nonsplit_prime_rank (C : CycExt k k' d s σ η) (hd : d.Prime) {N : ℕ} (hN : N.Prime) (hdN : d < N) {v : AutomorphicTensorProduct.Pl k}
    (hv : ¬ SplitIn C.le v) {a : Cl (ptV k v)} (ha : dm a = N) {j : ℕ} (hj : j < d) (h0 : j ≠ 0) :
    a ≠ tw (lch η v ^ j) a := by
  intro e
  have hcop : Nat.Coprime N d := (Nat.coprime_primes hN hd).2 (by omega)
  have ct : Continuous (lch η v ^ j) := (continuous_heckeChar_localChar η v).pow j
  have e1 := cc_tw (a := a) ct (by omega)
  rw [← e, ha] at e1
  exact grp (H := Chr (ptV k v)) (lch η v) (cc a) hcop hj h0 (orderOf_localCharacter_of_not_split AutomorphicTensorProduct.places C hd hv) e1
theorem sup_all (hLN : WeakLiftNonSplitProperties) (C : CycExt k k' d s σ η) (hd : d.Prime) {N : ℕ} (hN : N.Prime) (hdN : d < N) (h0 : 0 < N)
    {τ : Cusp k (Fin N)} {Tk : Cusp k' (Fin N)} (uτ : τ.Unitary) (L : Lift C h0 τ Tk) {w : AutomorphicTensorProduct.Pl k'}
    (hc : Cu (localComponentClass τ (und C.le w))) :
    (∃ a, isobaricSupport {cf Tk h0} w = {a}) ∧ ∀ (τ' : Cusp k (Fin N)) (Tk' : Cusp k' (Fin N)) (δ : ℂ), τ'.Unitary → Lift C h0 τ' Tk' →
      localComponentClass τ' (und C.le w) = tw (nu _ δ) (localComponentClass τ (und C.le w)) → isobaricSupport {cf Tk' h0} w = (isobaricSupport {cf Tk h0} w).map (tw (nu _ δ)) := by
  set v := und C.le w with hv
  have s1 : isobaricSupport {cf τ h0} v = {localComponentClass τ v} := by rw [isobaricSupport_singleton₅]; exact hc.supp
  have dv : dm (localComponentClass τ v) = N := rank_localComponent τ v
  obtain ⟨uT, hW, hX⟩ := L
  by_cases hs : SplitIn C.le v
  · obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd hv.symm hs
    have tp := (splE_incl he (fd_split AutomorphicTensorProduct.places C hd hv.symm hs)).symm
    refine ⟨⟨pull e.symm.toRingHom (localComponentClass τ v), ?_⟩, fun τ' Tk' δ _ L' e' => ?_⟩
    · rw [hX v w e he, s1]; rfl
    · obtain ⟨-, -, hX'⟩ := L'
      rw [hX' v w e he, hX v w e he, s1, isobaricSupport_singleton₅]
      rw [e', support_twist_of_cuspidal hc, Multiset.map_singleton, Multiset.map_singleton, Multiset.map_singleton, tw_pull, nu_pull tp]
  · obtain ⟨w', hw'⟩ := (not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd v).1 hs
    have ww : w = w' := Finset.mem_singleton.1 (hw' ▸ mem_placesOver₆.2 rfl)
    subst ww
    have A := (hLN k k' d s σ η C hd v w hw').1 {cf τ h0} {cf Tk h0} (unit_s h0 uτ) (unit_s h0 uT) hW
    refine ⟨exists_singleton_of_classScalarProduct_eq_one ?_, fun τ' Tk' δ u' L' e' => ?_⟩
    · have B := (A.2.2 {cf τ h0} {cf Tk h0} 1 (unit_s h0 uτ) (unit_s h0 uT) continuous_one hW).1
      rw [characterCompNorm_one] at B
      have id1 : (isobaricSupport {cf Tk h0} w).map (tw (1 : Chr (ptV k' w))) = isobaricSupport {cf Tk h0} w := by
        simp [tw_one]
      have om : ∀ j : ℕ, (1 : Chr (ptV k v)) * lch η v ^ j = lch η v ^ j := fun j => one_mul (M := Chr (ptV k v)) _
      have p0 : lch η v ^ 0 = (1 : Chr (ptV k v)) := by exact pow_zero _
      rw [id1] at B
      simp only [om] at B
      rw [B, s1]
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hd.pos) fun j hj hj0 => ?_]
      · rw [Multiset.map_singleton, classScalarProduct_singleton_singleton, p0, tw_one, if_pos rfl]
      · rw [Multiset.map_singleton, classScalarProduct_singleton_singleton, if_neg (ne_twist_pow_of_nonsplit_prime_rank C hd hN hdN hs dv (Finset.mem_range.1 hj) hj0)]
    · obtain ⟨u2, hW', -⟩ := L'
      have B := (A.2.2 {cf τ' h0} {cf Tk' h0} (nu _ δ) (unit_s h0 u') (unit_s h0 u2) (nu_cont δ) hW').2.1
      rw [characterCompNorm_nu hv.symm] at B
      refine B ?_
      rw [isobaricSupport_singleton₅, e', s1, support_twist_of_cuspidal hc]
      simp
theorem mono_of (b : CF k') {N : ℕ} (h0 : 0 < N) (Tk : Cusp k' (Fin N)) (hb : b.rk < N) {w : AutomorphicTensorProduct.Pl k'} {a : Cl (ptV k' w)}
    (ha : isobaricSupport {cf Tk h0} w = {a}) : ∃ f, Mono (ptV k' w) (multisetGammaFactor (isobaricSupport {cf Tk h0} w) (isobaricSupport {b} w) (ψv w)) f := by
  refine (divLoc _ _ _ _ (psi_good w) (allCuspidal_isobaricSupport _ w) (allCuspidal_isobaricSupport _ w)).2.2.1 fun s => ?_
  have hda : dm a = N := by
    have := rank_isobaricSupport {cf Tk h0} w
    rw [ha] at this
    simpa [rk, rank] using this
  have hT : ∀ c ∈ isobaricSupport {b} w, dm c ≤ b.rk := fun c hc => by
    have := rank_isobaricSupport {b} w
    have h2 : dm c ≤ rk (isobaricSupport {b} w) := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hc)
    rw [this] at h2
    simpa [rank] using h2
  rw [ha, FF, Multiset.map_singleton, ip]
  simp only [Multiset.map_singleton, Multiset.sum_singleton]
  rw [Multiset.count_eq_zero]
  intro hm
  obtain ⟨c, hc, e⟩ := Multiset.mem_map.1 hm
  have := hT c hc
  have e2 := congrArg dm e
  rw [rank_classDual, rank_class_twist (nu_cont s), hda] at e2
  omega
end SimpleSupercuspidalChoice
open SimpleSupercuspidalChoice
theorem rel_s1 {k : Fld} [NumberField k] [IsCMField k] {m : ℕ} {T : Types k (2 * m + 1)} {l : ArithProgressionWeights k} {τ τ₀ z z₀} (h : TwZ T l τ z) (h₀ : TwZ T l τ₀ z₀)
    {v : AutomorphicTensorProduct.Pl k} (hv : v ∈ T.S1) : localComponentClass τ v = tw (nu _ (z v - z₀ v)) (localComponentClass τ₀ v) := by
  rw [h.2.2.2 v hv, h₀.2.2.2 v hv, tw_tw, ← nu_add, sub_add_cancel]
theorem localComponentClass_eq_twist_absValuePow_sub {k : Fld} [NumberField k] [IsCMField k] (hTw : TwistComponentsAgree) {m : ℕ} {T : Types k (2 * m + 1)} {l : ArithProgressionWeights k} {τ τ₀ z z₀} (h : TwZ T l τ z) (h₀ : TwZ T l τ₀ z₀)
    {v : AutomorphicTensorProduct.Pl k} (hv : cv v ∈ T.S1) : localComponentClass τ v = tw (nu _ (-(z (cv v) - z₀ (cv v)))) (localComponentClass τ₀ v) := by
  have := ((hTw k m T l τ₀ z₀ τ z h₀ h).2 (cv v) hv).2.2
  rw [conjPlace_conjPlace₂] at this
  rw [this, neg_sub]
theorem cuspidal_localComponentClass_of_mem {k : Fld} [NumberField k] [IsCMField k] (hTw : TwistComponentsAgree) {m : ℕ} {T : Types k (2 * m + 1)} {l : ArithProgressionWeights k} {τ z} (h : TwZ T l τ z)
    {v : AutomorphicTensorProduct.Pl k} (hv : v ∈ T.S) : Cu (localComponentClass τ v) := by
  rcases Finset.mem_union.1 hv with hv | hv
  · rw [h.2.2.2 v hv]
    exact (T.cu v hv).1.tw (nu_cont _)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact ((hTw k m T l τ z τ z h h).2 w hw).2.1
theorem monoP (hLN : WeakLiftNonSplitProperties) (hTw : TwistComponentsAgree) (hS : RankinSelbergTheory.Sha) : GammaFactorShiftOverS := by
  intro k k' _ _ d s σ η C hd _ _ _ _ _ _ b m T u₀ t ρ₀ l₀ hu hyp ok l
  obtain ⟨hpr, h1, hdb, -⟩ := ok
  have hN : 0 < 2 * m + 1 := Nat.succ_pos _
  have hdN : d < 2 * m + 1 := by
    have : d ≤ d * b.rk := Nat.le_mul_of_pos_right d b.2
    omega
  have hbN : b.rk < 2 * m + 1 := by
    have : b.rk ≤ d * b.rk := Nat.le_mul_of_pos_left b.rk hd.pos
    omega
  by_cases hex : ∃ τ z Tk, TwZ T l τ z ∧ Lift C hN τ Tk
  swap
  · exact ⟨0, 0, 0, fun τ z hz Tk hL => absurd ⟨τ, z, Tk, hz, hL⟩ hex⟩
  obtain ⟨τ₀, z₀, T₀, h₀, L₀⟩ := hex
  have hm : ∀ w, ∃ f : ℤ, und C.le w ∈ T.S →
      Mono (ptV k' w) (multisetGammaFactor (isobaricSupport {cf T₀ hN} w) (isobaricSupport {b} w) (ψv w)) f := fun w => by
    by_cases hw : und C.le w ∈ T.S
    · obtain ⟨a, ha⟩ := (sup_all hLN C hd hpr hdN hN h₀.1 L₀ (cuspidal_localComponentClass_of_mem hTw h₀ hw)).1
      obtain ⟨f, hf⟩ := mono_of b hN T₀ hbN ha
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose f hf using hm
  refine ⟨f, z₀, fun w => multisetGammaFactor (isobaricSupport {cf T₀ hN} w) (isobaricSupport {b} w) (ψv w), fun τ z hz Tk L PK PdK εK hJF => ?_⟩
  refine ⟨fun w => if und C.le w ∈ T.S1 then z (und C.le w) - z₀ (und C.le w)
    else -(z (cv (und C.le w)) - z₀ (cv (und C.le w))), fun w h => if_pos h, fun w h => if_neg ?_, fun w hw => ?_⟩
  · have := T.sp _ h
    rwa [conjPlace_conjPlace₂] at this
  · obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.1 hw
    have hu' : und C.le w = v := mem_placesOver₆.1 hwv
    subst hu'
    set Δ : ℂ := if und C.le w ∈ T.S1 then z (und C.le w) - z₀ (und C.le w)
      else -(z (cv (und C.le w)) - z₀ (cv (und C.le w))) with hΔ
    have rel : localComponentClass τ (und C.le w) = tw (nu _ Δ) (localComponentClass τ₀ (und C.le w)) := by
      by_cases h : und C.le w ∈ T.S1
      · rw [hΔ, if_pos h]; exact rel_s1 hz h₀ h
      · rw [hΔ, if_neg h]
        refine localComponentClass_eq_twist_absValuePow_sub hTw hz h₀ ?_
        rcases Finset.mem_union.1 hv with h' | h'
        · exact absurd h' h
        · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h'
          rw [← e, conjPlace_conjPlace₂]; exact hy
    have hs := (sup_all hLN C hd hpr hdN hN h₀.1 L₀ (cuspidal_localComponentClass_of_mem hTw h₀ hv)).2 τ Tk Δ hz.1 L rel
    have g := (gamLE (ptV k' w) _ _ (Tk.loc w) (b.f.loc w) (ψv w) hN b.2 (psi_good w) (loc_good Tk w) (loc_good b.f w)
      (loc_gen hS Tk w hN) (loc_gen hS b.f w b.2))
    have e1 : MeromorphicEq (fun t => εK w t * evq w (PK w) t / evq w (PdK w) (1 - t))
        (multisetGammaFactor (isobaricSupport {cf Tk hN} w) (isobaricSupport {b} w) (ψv w)) := by
      refine (MeromorphicEq.of_eq fun t => (g.1 _ _ _ (hJF w) t).symm).trans ?_
      rw [isobaricSupport_singleton₅, isobaricSupport_singleton₅]
      exact g.2.2
    refine e1.trans ?_
    rw [hs]
    exact gam_shift (psi_good w) (allCuspidal_isobaricSupport _ w) (allCuspidal_isobaricSupport _ w) Δ (hf w hv)
end Ai
end BaseChangeAndInduction
