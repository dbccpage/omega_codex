import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GammaFactorsOfLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.LocalIdentities
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Datum
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.LocalIdentities
section
open NumberField Filter
open scoped Classical SimpleTraceFormula.SpectralComparison
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_out ClassSubquotientOfProduct)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂ BaseChangeAndInduction.Ai.SimpleSupercuspidalChoice
namespace SimpleSupercuspidalFactors
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem tw_ne (C : CycExt k k' d s σ η) (hd : d.Prime) {N : ℕ} (hcop : Nat.Coprime N d) (hN : 0 < N) {v : AutomorphicTensorProduct.Pl k}
    (hv : ¬ SplitIn C.le v) {a : Cl (ptV k v)} (ha : dm a = N) {j : ℕ} (hj : j < d) (h0 : j ≠ 0) :
    a ≠ tw (lch η v ^ j) a := by
  intro e
  have ct : Continuous (lch η v ^ j) := (BaseChangeAndInduction.continuous_heckeChar_localChar η v).pow j
  have e1 := cc_tw (a := a) ct (by omega)
  rw [← e, ha] at e1
  exact grp (H := Chr (ptV k v)) (lch η v) (cc a) hcop hj h0 (orderOf_localCharacter_of_not_split AutomorphicTensorProduct.places C hd hv) e1
theorem sup_one (hLN : WeakLiftNonSplitProperties) (C : CycExt k k' d s σ η) (hd : d.Prime) {N : ℕ} (hcop : Nat.Coprime N d) (h0 : 0 < N)
    {τ : Cusp k (Fin N)} {Tk : Cusp k' (Fin N)} (uτ : τ.Unitary) (uT : Tk.Unitary) (hW : WBC C.le {cf τ h0} {cf Tk h0})
    (hX : IsExactAtSplitPlaces C.le {cf τ h0} {cf Tk h0}) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hu : und C.le w = v) (hc : Cu (localComponentClass τ v)) :
    (∃ a, isobaricSupport {cf Tk h0} w = {a}) ∧ ∀ (τ' : Cusp k (Fin N)) (Tk' : Cusp k' (Fin N)) (δ : ℂ), τ'.Unitary → Tk'.Unitary →
      WBC C.le {cf τ' h0} {cf Tk' h0} → IsExactAtSplitPlaces C.le {cf τ' h0} {cf Tk' h0} →
      localComponentClass τ' v = tw (nu _ δ) (localComponentClass τ v) → isobaricSupport {cf Tk' h0} w = (isobaricSupport {cf Tk h0} w).map (tw (nu _ δ)) := by
  have s1 : isobaricSupport {cf τ h0} v = {localComponentClass τ v} := by rw [isobaricSupport_singleton₅]; exact hc.supp
  have dv : dm (localComponentClass τ v) = N := rank_localComponent τ v
  by_cases hs : SplitIn C.le v
  · obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd hu hs
    have tp := (splE_incl he (fd_split AutomorphicTensorProduct.places C hd hu hs)).symm
    refine ⟨⟨pull e.symm.toRingHom (localComponentClass τ v), ?_⟩, fun τ' Tk' δ _ _ _ hX' e' => ?_⟩
    · rw [hX v w e he, s1]; rfl
    · rw [hX' v w e he, hX v w e he, s1, isobaricSupport_singleton₅]
      rw [e', support_twist_of_cuspidal hc, Multiset.map_singleton, Multiset.map_singleton, Multiset.map_singleton, tw_pull, nu_pull tp]
  · obtain ⟨w', hw'⟩ := (not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd v).1 hs
    have ww : w = w' := Finset.mem_singleton.1 (by rw [← hw']; exact BaseChangeAndInduction.mem_placesOver₆.2 hu)
    subst ww
    have A := (hLN k k' d s σ η C hd v w hw').1 {cf τ h0} {cf Tk h0} (unit_s h0 uτ) (unit_s h0 uT) hW
    refine ⟨exists_singleton_of_classScalarProduct_eq_one ?_, fun τ' Tk' δ u' u2 hW' _ e' => ?_⟩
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
      · rw [Multiset.map_singleton, classScalarProduct_singleton_singleton, if_neg (tw_ne C hd hcop h0 hs dv (Finset.mem_range.1 hj) hj0)]
    · have B := (A.2.2 {cf τ' h0} {cf Tk' h0} (nu _ δ) (unit_s h0 u') (unit_s h0 u2) (nu_cont δ) hW').2.1
      rw [characterCompNorm_nu hu] at B
      refine B ?_
      rw [isobaricSupport_singleton₅, e', s1, support_twist_of_cuspidal hc]
      simp
theorem ff0 (b : CF k') {N : ℕ} (h0 : 0 < N) (Tk : Cusp k' (Fin N)) (hb : b.rk < N) {w : AutomorphicTensorProduct.Pl k'} {a : Cl (ptV k' w)}
    (ha : isobaricSupport {cf Tk h0} w = {a}) (s : ℂ) : FF (isobaricSupport {cf Tk h0} w) (isobaricSupport {b} w) s = 0 := by
  have hda : dm a = N := by
    have := CuspFormLocalComponents₂.rank_isobaricSupport {cf Tk h0} w
    rw [ha] at this
    simpa [rk, rank] using this
  have hT : ∀ c ∈ isobaricSupport {b} w, dm c ≤ b.rk := fun c hc => by
    have := CuspFormLocalComponents₂.rank_isobaricSupport {b} w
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
theorem eps_of (b : CF k') {N : ℕ} (h0 : 0 < N) (Tk : Cusp k' (Fin N)) (hb : b.rk < N) {w : AutomorphicTensorProduct.Pl k'} {a : Cl (ptV k' w)}
    (ha : isobaricSupport {cf Tk h0} w = {a}) {P Pd : Polynomial ℂ} {ε : ℂ → ℂ} (L : HasPairLAndEpsilonFactors (Tk.loc w) (b.f.loc w) (ψv w) P Pd ε) :
    P = 1 ∧ Pd = 1 ∧ MeromorphicEq ε (multisetGammaFactor (isobaricSupport {cf Tk h0} w) (isobaricSupport {b} w) (ψv w)) := by
  have hS : RankinSelbergTheory.Sha := RankinSelbergTheory.Main.sha
  have e0 : ∀ s, FF (supp (cl (x := ptV k' w) (Tk.loc w))) (supp (cl (x := ptV k' w) (b.f.loc w))) s = 0 := fun s => by
    have := ff0 b h0 Tk hb ha s
    rwa [isobaricSupport_singleton₅, isobaricSupport_singleton₅] at this
  have D := fun s => lDiv (ptV k' w) _ _ (Tk.loc w) (b.f.loc w) (ψv w) P Pd ε h0 b.2 (psi_good w) (loc_good Tk w)
    (loc_good b.f w) (loc_gen hS Tk w h0) (loc_gen hS b.f w b.2) L s
  have g := gamLE (ptV k' w) _ _ (Tk.loc w) (b.f.loc w) (ψv w) h0 b.2 (psi_good w) (loc_good Tk w) (loc_good b.f w)
    (loc_gen hS Tk w h0) (loc_gen hS b.f w b.2)
  have o := LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one L
  have p1 : P = 1 := one_of o.1 fun s h => (D s).1 h (e0 s)
  have p2 : Pd = 1 := one_of o.2 fun s h => (D (1 - s)).2 (by simpa using h) (e0 _)
  refine ⟨p1, p2, ?_⟩
  have e1 : MeromorphicEq ε (rankinSelbergGammaFactor (Tk.loc w) (b.f.loc w) (ψv w)) := MeromorphicEq.of_eq fun t => by
    rw [g.1 _ _ _ L t, p1, p2]; simp [evq]
  refine e1.trans ?_
  rw [isobaricSupport_singleton₅, isobaricSupport_singleton₅]
  exact g.2.2
theorem unramified_twist_of_same_type (hSS : SimpleTraceFormula.SimpleSupercuspidalProperties) {n : ℕ} (hn : 0 < n) {v : AutomorphicTensorProduct.Pl k} (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (ρ ρ₀ : Cusp k (Fin n)) {l l₀ : ℂ}
    (hin : t.In (ρ.loc v) l) (hin₀ : t.In (ρ₀.loc v) l₀) :
    l ≠ 0 ∧ Cu (localComponentClass ρ v) ∧ ∃ Δ : ℂ, localComponentClass ρ v = tw (nu _ Δ) (localComponentClass ρ₀ v) ∧ l = (SymplecticTransfer.qv v : ℂ) ^ (-Δ) * l₀ := by
  obtain ⟨-, h⟩ := hSS k v n (SimpleTraceFormula.SpectralComparison.mv n v) hn
  have g := loc_good ρ v
  have g₀ := loc_good ρ₀ v
  obtain ⟨l0, sc, -, -, -, iso⟩ := ((h t).2.2 _ g).2 l hin
  obtain ⟨l₀0, -⟩ := ((h t).2.2 _ g₀).2 l₀ hin₀
  refine ⟨l0, ⟨n, _, sc, rfl⟩, ?_⟩
  have q1 : (1 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
  have qL : (Real.log (SymplecticTransfer.qv v) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos q1).ne'
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ v
  set Δ : ℂ := -(Complex.log (l / l₀) / (Real.log (SymplecticTransfer.qv v) : ℂ)) with hΔ
  have eq : (SymplecticTransfer.qv v : ℂ) ^ (-Δ) = l / l₀ := by
    rw [Complex.cpow_def_of_ne_zero q0, ← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ v).le, hΔ, neg_neg, mul_div_cancel₀ _ qL,
      Complex.exp_log (div_ne_zero l0 l₀0)]
  have e1 : l = (SymplecticTransfer.qv v : ℂ) ^ (-Δ) * l₀ := by rw [eq, div_mul_cancel₀ _ l₀0]
  refine ⟨Δ, ?_, e1⟩
  have h1 : (‖t.g.val.det‖ : ℂ) ^ Δ * l₀ = l := by
    have qi : (((SymplecticTransfer.qv v)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero (SymplecticTransfer.residueCard_ne_zero₄ v)
    rw [t.det, e1, Complex.cpow_def_of_ne_zero qi, Complex.cpow_def_of_ne_zero q0,
      ← Complex.ofReal_log (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le), ← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ v).le, Real.log_inv]
    push_cast
    ring_nf
  have tin := BaseChangeAndInduction.Ai.in_tw hin₀ Δ
  rw [h1] at tin
  have i2 := iso _ (AutomorphicRepresentationsGL.Lc.good_tw (x := ptV k v) g₀ Δ) tin
  exact (LocalHarmonicAnalysis.LinkedSegments.cl_eq_of_rIso g i2).trans (tw_nu (x := ptV k v) Δ _).symm
end SimpleSupercuspidalFactors
open SimpleSupercuspidalFactors BaseChangeAndInduction.InductionLocalClassLemmas
theorem local_factors_monomial_simple_supercuspidal (hSS : SimpleTraceFormula.SimpleSupercuspidalProperties) : InductionSupercuspidalFactors := by
  intro k k' _ _ _ s σ η C _ b n hn v t ub hodd hbn
  have gl : Glob := BaseChangeAndInduction.Main.glob
  have LN : WeakLiftNonSplitProperties := BaseChangeAndInduction.Main.locN
  have hd : Nat.Prime 2 := Nat.prime_two
  have hcop : Nat.Coprime n 2 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hd).2 (by rcases hodd with ⟨m, rfl⟩; omega))
  by_cases hex : ∃ ρ T c l, IsExactLiftWithConstants C.le η hn ρ T c ∧ t.In (ρ.loc v) l
  swap
  · exact ⟨1, 0, one_ne_zero, fun ρ T c l G hin => absurd ⟨ρ, T, c, l, G, hin⟩ hex⟩
  obtain ⟨ρ₀, T₀, c₀, l₀, ⟨u₀, uT₀, W₀, X₀, c₀0, -, loc₀, -⟩, hin₀⟩ := hex
  obtain ⟨l₀0, cu₀, -⟩ := unramified_twist_of_same_type hSS hn t ρ₀ ρ₀ hin₀ hin₀
  have S₀ := fun w (hu : und C.le w = v) => sup_one LN C hd hcop hn u₀ uT₀ W₀ X₀ hu cu₀
  have hw : ∀ w, ∃ (f : ℤ) (a : ℂ), w ∈ ov C.le v → a ≠ 0 ∧
      MeromorphicEq (multisetGammaFactor (isobaricSupport {cf T₀ hn} w) (isobaricSupport {b} w) (ψv w)) fun s => a * (SymplecticTransfer.qv w : ℂ) ^ (-(f * s)) := fun w => by
    by_cases m : w ∈ ov C.le v
    · obtain ⟨a, ha⟩ := (S₀ w (BaseChangeAndInduction.mem_placesOver₆.1 m)).1
      obtain ⟨f, c, c0, e⟩ := mono_of b hn T₀ hbn ha
      exact ⟨f, c, fun _ => ⟨c0, e⟩⟩
    · exact ⟨0, 0, fun h => absurd h m⟩
  choose f a hf using hw
  set F : ℤ := ∑ w ∈ ov C.le v, (fd C.le w : ℤ) * f w with hF
  set A : ℂ := ∏ w ∈ ov C.le v, a w with hA
  have A0 : A ≠ 0 := Finset.prod_ne_zero_iff.2 fun w m => (hf w m).1
  refine ⟨A * (l₀ ^ F)⁻¹ * (c₀ v ^ b.rk)⁻¹, F,
    mul_ne_zero (mul_ne_zero A0 (inv_ne_zero (zpow_ne_zero _ l₀0))) (inv_ne_zero (pow_ne_zero _ (c₀0 v))),
    fun ρ T c l G hin PK PdK εK J => ?_⟩
  obtain ⟨uρ, uT, W, X, c0, -, loc, -⟩ := G
  obtain ⟨l0, cu, Δ, eΔ, el⟩ := unramified_twist_of_same_type hSS hn t ρ ρ₀ hin hin₀
  have S := fun w (hu : und C.le w = v) => sup_one LN C hd hcop hn uρ uT W X hu cu
  have E := fun w (m : w ∈ ov C.le v) =>
    let ⟨_, ha⟩ := (S w (BaseChangeAndInduction.mem_placesOver₆.1 m)).1
    eps_of b hn T hbn ha (J w)
  have cc : c v = c₀ v := by
    by_cases hs : SplitIn C.le v
    · rw [c_split gl AutomorphicTensorProduct.places C hd hs ρ T hn X (c v) (loc v 1 continuous_const),
        c_split gl AutomorphicTensorProduct.places C hd hs ρ₀ T₀ hn X₀ (c₀ v) (loc₀ v 1 continuous_const)]
    · obtain ⟨w, hw⟩ := (not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd v).1 hs
      exact (gamma_const_eq_of_nonsplit gl LN C hd hw ρ₀ ρ T₀ T hn u₀ uρ uT₀ uT W₀ W Δ eΔ (c₀ v) (c v) (loc₀ v 1 continuous_const)
        (loc v 1 continuous_const)).symm
  refine ⟨fun w m => ⟨(E w m).1, (E w m).2.1⟩, fun s => ?_⟩
  obtain ⟨-, -, ct⟩ := eps_fin RankinSelbergTheory.Main.sha hn b.2 J
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ v
  have Ew : ∀ w ∈ ov C.le v, εK w s = a w * (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * (s + Δ))) := fun w m => by
    have hu := BaseChangeAndInduction.mem_placesOver₆.1 m
    have sh := (S₀ w hu).2 ρ T Δ uρ uT W X eΔ
    have e1 := (E w m).2.2
    rw [sh] at e1
    have e2 := e1.trans (BaseChangeAndInduction.Ai.gam_shift (f := f w) (psi_good w) (allCuspidal_isobaricSupport _ w) (allCuspidal_isobaricSupport _ w) Δ ⟨a w, (hf w m).1, (hf w m).2⟩)
    have e3 : MeromorphicEq (εK w) fun t => a w * (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * (t + Δ))) :=
      e2.trans (((hf w m).2.mul (MeromorphicEq.rfl (f := fun _ => (SymplecticTransfer.qv w : ℂ) ^ (-((f w : ℂ) * Δ))))).trans (MeromorphicEq.of_eq fun t => by
        show a w * _ * _ = _
        rw [Ai.cpow_neg_mul_add_eq_mul _ (SymplecticTransfer.residueCard_ne_zero₄ w)]; ring))
    have qw : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
    exact congrFun (e3.eq_of_cont (ct w) (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl qw)))) s
  have z : ((SymplecticTransfer.qv v : ℂ) ^ (-Δ) * l₀ * (SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ F = l₀ ^ F * (SymplecticTransfer.qv v : ℂ) ^ (-((F : ℂ) * (s + Δ))) := by
    have z1 : (SymplecticTransfer.qv v : ℂ) ^ (-Δ) * l₀ * (SymplecticTransfer.qv v : ℂ) ^ (-s) = l₀ * (SymplecticTransfer.qv v : ℂ) ^ (-(s + Δ)) := by
      rw [neg_add, Complex.cpow_add _ _ q0]; ring
    rw [z1, mul_zpow, ← Complex.cpow_int_mul, mul_neg]
  rw [Finset.prod_congr rfl Ew, Finset.prod_mul_distrib, Ai.prod_placesAbove_residueCard_cpow C.le f v (s + Δ), cc, el, z, ← hF, ← hA]
  have l1 : l₀ ^ F ≠ 0 := zpow_ne_zero _ l₀0
  have c1 : c₀ v ^ b.rk ≠ 0 := pow_ne_zero _ (c₀0 v)
  field_simp
end TotallyRealFunctoriality
end
end
section
end
