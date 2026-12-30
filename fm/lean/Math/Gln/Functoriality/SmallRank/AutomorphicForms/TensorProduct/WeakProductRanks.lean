import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SeparatingCharacters
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
theorem inv_h {G : Type*} [CommGroup G] {μ α β : G} : μ⁻¹ * α = β⁻¹ ↔ μ = α * β := by
  rw [inv_mul_eq_iff_eq_mul]
  exact ⟨fun e => by rw [e, inv_mul_cancel_right], fun e => by rw [e, mul_inv_cancel_right]⟩
section loc
variable {x : Pt} {a b : Cl x} {S : Multiset (Cl x)} {t : ℝ}
theorem norm_nu (z : ℂ) (u : x.Kˣ) : ‖(nu x z u : ℂ)‖ = ‖(u : x.K)‖ ^ z.re := by
  have hq : (0 : ℝ) < SymplecticTransfer.qv x.v := SymplecticTransfer.residueCard_pos₃ _
  have e : ‖(u : x.K)‖ = SymplecticTransfer.qv x.v ^ (-E.F.od u) := SymplecticTransfer.norm_of_val x.v (E.F.valued_eq_exp_neg_ord₂ u)
  rw [E.coe_normQuasicharacter, TensorLocalData.qq, e, ← Real.rpow_intCast, ← Real.rpow_mul hq.le]
  have := Complex.norm_cpow_eq_rpow_re_of_pos hq (-(E.F.od u : ℂ) * z)
  rw [this]; congr 1; simp
theorem ex_tw_nu (h : 0 < dm a) (e : Ex a t) (r : ℝ) : Ex (tw (nu x r) a) (t + r) := fun u => by
  have hu : 0 < ‖(u : x.K)‖ := norm_pos_iff.2 u.ne_zero
  rw [cc_tw (nu_cont _) h, rank_class_twist (nu_cont _)]
  simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow]
  rw [e u, norm_nu, Complex.ofReal_re, ← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_add hu]
  congr 1; ring
theorem norm_centralChar_of_hasCentralExponent (h : ∀ c ∈ S, Ex c t) (u : x.Kˣ) : ‖(ccM S u : ℂ)‖ = ‖(u : x.K)‖ ^ ((rk S : ℝ) * t) := by
  have hu : 0 < ‖(u : x.K)‖ := norm_pos_iff.2 u.ne_zero
  induction S using Multiset.induction_on with
  | empty => simp [ccM, rk]
  | cons c S ih =>
    have := ih fun c m => h c (Multiset.mem_cons_of_mem m)
    have e := h c (Multiset.mem_cons_self _ _) u
    simp only [ccM, rk, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, MonoidHom.mul_apply, Units.val_mul, norm_mul] at this ⊢
    rw [this, e, ← Real.rpow_add hu]; congr 1; push_cast; ring
theorem ex_of_supp (hp : 0 < dm a) (h : ∀ c ∈ supp a, Ex c t) : Ex a t := fun u => by
  have := norm_centralChar_of_hasCentralExponent h u
  rwa [multisetCentralChar_support hp, rk_supp hp] at this
theorem ex_uniq (h : 0 < dm a) {t' : ℝ} (e : Ex a t) (e' : Ex a t') : t = t' := (e.nx h).symm.trans (e'.nx h)
theorem hasCentralExponent_char_zero_iff {χ : Chr x} (k : Continuous χ) : Ex (ch χ) 0 ↔ ∀ u, ‖(χ u : ℂ)‖ = 1 := by
  simp [Ex, centralChar_charClass k]
end loc
section
variable {k : Fld} [NumberField k] {n : ℕ}
theorem cc_unit {π : Cusp k (Fin n)} (u : π.Unitary) (v : Pl k) : Ex (localComponentClass π v) 0 := fun z => by
  have g := loc_good π v
  obtain ⟨B, -, pd, iv⟩ := LocalHarmonicAnalysis.Ms.un_of_unitary_of_isLoc u (LocalHarmonicAnalysis.locAll.1 k _ π v).1
  obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
  have c := cc_spec (x := ptV k v) g z
  have e := iv (GeneralLinearGroup.scalar (Fin n) z) y y
  have c' : ∀ y, (π.loc v).π (GeneralLinearGroup.scalar (Fin n) z) y = ((cc (localComponentClass π v) z : ℂˣ) : ℂ) • y := fun y => by
    have := LinearMap.congr_fun c y
    exact this
  simp only [c' y, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] at e
  have hB : B y y ≠ 0 := fun h => hy (pd y h)
  have e1 : (starRingEnd ℂ) ((cc (localComponentClass π v) z : ℂˣ) : ℂ) * ((cc (localComponentClass π v) z : ℂˣ) : ℂ) = 1 := by
    exact mul_right_cancel₀ hB (show (starRingEnd ℂ) ((cc (localComponentClass π v) z : ℂˣ) : ℂ) * ((cc (localComponentClass π v) z : ℂˣ) : ℂ) * B y y = 1 * B y y by
      linear_combination e)
  have e2 : ‖((cc (localComponentClass π v) z : ℂˣ) : ℂ)‖ ^ 2 = 1 := by
    have := congrArg (‖·‖) e1
    simpa [sq] using this
  have e3 : ‖((cc (localComponentClass π v) z : ℂˣ) : ℂ)‖ = 1 := by
    have := norm_nonneg ((cc (localComponentClass π v) z : ℂˣ) : ℂ)
    nlinarith
  simpa using e3
theorem unit_of_ex (π : CF k) {v : Pl k} (h : Ex (localComponentClass π.f v) 0) : π.f.Unitary := by
  have : Nonempty (Fin π.rk) := ⟨⟨0, π.2⟩⟩
  obtain ⟨x, hx⟩ := π.f.exists_unitary
  have e := cc_unit hx v
  rw [localComponent_twAbs] at e
  have p : 0 < dm (localComponentClass π.f v) := by rw [rank_localComponent]; exact π.2
  have e' := ex_tw_nu p h x
  have : (0 : ℝ) = 0 + x := ex_uniq (by rwa [rank_class_twist (nu_cont _)]) e e'
  have x0 : x = 0 := by linarith
  subst x0
  simpa [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero] using hx
theorem rk_isobaricSupport (A : Isob k) (v : Pl k) : rk (isobaricSupport A v) = rank A := by
  induction A using Multiset.induction_on with
  | empty => simp [rk, isobaricSupport, rank]
  | cons π A ih =>
    have p : 0 < dm (localComponentClass π.f v) := by rw [rank_localComponent]; exact π.2
    have e := rk_supp p
    rw [rank_localComponent] at e
    simp only [rk, isobaricSupport, rank, Multiset.cons_bind, Multiset.map_add, Multiset.map_cons, Multiset.sum_add, Multiset.sum_cons] at *
    rw [e, ih]
theorem cus_supI_isobaric (A : Isob k) (v : Pl k) : AllCuspidal (isobaricSupport A v) := fun c m => by
  obtain ⟨π, -, h⟩ := Multiset.mem_bind.1 m
  exact allCuspidal_support (by rw [rank_localComponent]; exact π.2) c h
theorem card_isobaricSatake_of_spherical (I : In) {A : Isob k} {v : Pl k} (s : SphI A v) : (satI A v).card = rank A := by
  simp only [satI, rank, Multiset.card_bind]
  refine congrArg _ (Multiset.map_congr rfl fun π m => ?_)
  obtain ⟨⟨α, -, e⟩, -⟩ := (I.glob k _ π.f v π.2).2.2.2.2.2.2.2.2.2.1 (s π m)
  simp [e, ms]
theorem card_tens (s t : Multiset ℂ) : (tens s t).card = s.card * t.card := by
  simp [tens, Multiset.card_bind, Multiset.map_const', Multiset.sum_replicate]
theorem rkT (I : In) : RkT := fun k _ X Z A h => by
  obtain ⟨v, e, a, b, c⟩ := (h.and ((sph_ev I A).and ((sph_ev I X).and (sph_ev I Z)))).exists
  have := congrArg Multiset.card e
  rwa [card_isobaricSatake_of_spherical I a, card_tens, card_isobaricSatake_of_spherical I b, card_isobaricSatake_of_spherical I c] at this
theorem b7_tens_comm (s t : Multiset ℂ) : tens s t = tens t s := by
  rw [tens, tens, Multiset.bind_map_comm]
  simp only [mul_comm]
theorem IsWeakTensorProduct₂.symm {X Z A : Isob k} (h : IsWeakTensorProduct₂ X Z A) : IsWeakTensorProduct₂ Z X A := h.mono fun v e => e.trans (b7_tens_comm _ _)
theorem isobaricSupport_one (v : Pl k) : isobaricSupport (oneI k) v = {ch 1} := by
  simp only [oneI, support_singleton_eq_local_support]
  rw [localClass_hecke_one_eq_nu_zero, nu_zero]
  exact (cuspidal_charClass continuous_const).supp
def prC {x : Pt} (P Q : Multiset (Chr x)) : Multiset (Cl x) := P.bind fun α => Q.map fun β => ch (α * β)
theorem count_charProduct {x : Pt} (P Q : Multiset (Chr x)) (μ : Chr x) :
    (prC P Q).count (ch μ) = (P.map fun α => (Q.filter fun β => μ = α * β).card).sum := by
  simp only [prC, Multiset.count_bind, Multiset.count_map]
  refine congrArg _ (Multiset.map_congr rfl fun α _ => congrArg _ (Multiset.filter_congr fun β _ => ?_))
  exact ⟨fun h => charClass_injective h, fun h => by rw [h]⟩
theorem rk_map_ch_eq_card {x : Pt} {P : Multiset (Chr x)} (hP : ∀ χ ∈ P, Continuous χ) : rk (P.map ch) = P.card := by
  simp only [rk, Multiset.map_map, Function.comp]
  rw [Multiset.map_congr rfl fun χ m => dim_charClass (hP χ m)]
  simp
theorem rk_charProduct {x : Pt} {P Q : Multiset (Chr x)} (hP : ∀ χ ∈ P, Continuous χ) (hQ : ∀ χ ∈ Q, Continuous χ) :
    rk (prC P Q) = P.card * Q.card := by
  induction P using Multiset.induction_on with
  | empty => simp [rk, prC]
  | cons α P ih =>
    have := ih fun χ m => hP χ (Multiset.mem_cons_of_mem m)
    have e : rk (Q.map fun β => ch (α * β)) = Q.card := by
      have := rk_map_ch_eq_card (P := Q.map (α * ·)) fun χ m => by
        obtain ⟨β, b, rfl⟩ := Multiset.mem_map.1 m
        exact (hP α (Multiset.mem_cons_self _ _)).mul (hQ β b)
      simpa [Multiset.map_map, Function.comp_def] using this
    simp only [rk, prC, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, Multiset.card_cons] at *
    rw [this, e]; ring
theorem ch_inv_mul_eq_thc_ch_iff {x : Pt} (α β μ : Chr x) : ch (μ⁻¹ * α) = mirrorClass (ch β) ↔ μ = α * β := by
  rw [classDual_character]
  have i := inv_h (G := Chr x) (μ := μ) (α := α) (β := β)
  constructor
  · intro e
    have e' : μ⁻¹ * α = β⁻¹ := charClass_injective e
    exact i.1 e'
  · intro e
    have e' : μ⁻¹ * α = β⁻¹ := i.2 e
    rw [e']
theorem FF_map_ch_eq_sum_card_filter {x : Pt} (P Q : Multiset (Chr x)) (μ : Chr x) : FF ((P.map ch).map (tw μ⁻¹)) (Q.map ch) 0 =
    (P.map fun α => (Q.filter fun β => μ = α * β).card).sum := by
  rw [rankinSelbergPoleOrder_zero, ip, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun α _ => ?_)
  simp only [Function.comp_apply, twist_charClass]
  rw [Multiset.count_map]
  exact congrArg _ (Multiset.filter_congr fun β _ => ch_inv_mul_eq_thc_ch_iff α β μ)
theorem sup_core (I : In) {X Z A : Isob k} (uX : Unit X) (uZ : Unit Z) (h : IsWeakTensorProduct₂ X Z A) (u : Pl k)
    {P Q : Multiset (Chr (ptV k u))} (hP : ∀ χ ∈ P, Continuous χ) (hQ : ∀ χ ∈ Q, Continuous χ)
    (eP : isobaricSupport X u = P.map ch) (eQ : isobaricSupport Z u = Q.map ch) : isobaricSupport A u = prC P Q := by
  obtain ⟨c, hc⟩ := I.weakProductFinitePlacesNonunitary₂ k X Z A uX uZ h
  have G := psi_good u
  have H : ∀ χ : Chr (ptV k u), Continuous χ → MeromorphicEq (multisetGammaFactor ((isobaricSupport A u).map (tw χ)) {ch 1} (ψv u))
      fun s => c u * multisetGammaFactor ((isobaricSupport X u).map (tw χ)) (isobaricSupport Z u) (ψv u) s := fun χ kχ => by
    have := (hc u).2 χ kχ
    unfold isobaricTwistedLocalGamma at this
    rwa [isobaricSupport_one] at this
  have key := I.chSupp (ptV k u) (ψv u) (isobaricSupport A u) (isobaricSupport X u) (isobaricSupport Z u) (c u) G (cus_supI_isobaric _ _) (cus_supI_isobaric _ _) (cus_supI_isobaric _ _)
    (hc u).1 H
  have cnt : ∀ μ : Chr (ptV k u), Continuous μ → (isobaricSupport A u).count (ch μ) = (prC P Q).count (ch μ) := fun μ kμ => by
    have := key μ⁻¹ (TensorLocalData.cont_inv' kμ)
    have e0 : (μ⁻¹)⁻¹ = μ := inv_inv μ
    rw [e0, eP, eQ, FF_map_ch_eq_sum_card_filter] at this
    rw [this, count_charProduct]
  have mem : ∀ d ∈ prC P Q, ∃ μ : Chr (ptV k u), Continuous μ ∧ d = ch μ := fun d m => by
    obtain ⟨α, a, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨β, b, rfl⟩ := Multiset.mem_map.1 m
    exact ⟨_, (hP α a).mul (hQ β b), rfl⟩
  have le : prC P Q ≤ isobaricSupport A u := Multiset.le_iff_count.2 fun d => by
    by_cases m : d ∈ prC P Q
    · obtain ⟨μ, kμ, rfl⟩ := mem d m
      exact (cnt μ kμ).ge
    · simp [Multiset.count_eq_zero_of_notMem m]
  obtain ⟨R, eR⟩ := Multiset.le_iff_exists_add.1 le
  have r1 := rk_isobaricSupport A u
  have r2 := rk_charProduct hP hQ
  have r3 : rank A = rank X * rank Z := rkT I k X Z A h
  have r4 := rk_isobaricSupport X u
  have r5 := rk_isobaricSupport Z u
  rw [eP, rk_map_ch_eq_card hP] at r4
  rw [eQ, rk_map_ch_eq_card hQ] at r5
  have r6 : rk (isobaricSupport A u) = rk (prC P Q) + rk R := by rw [eR]; simp [rk]
  have r7 : rk R = 0 := by rw [r1, r3, r2, ← r4, ← r5] at r6; omega
  have r8 : R = 0 := Multiset.eq_zero_of_forall_notMem fun c m => by
    have p : 0 < dm c := (cus_supI_isobaric A u c (by rw [eR]; exact Multiset.mem_add.2 (.inr m))).pos
    have := Multiset.sum_eq_zero_iff.1 r7 _ (Multiset.mem_map_of_mem _ m)
    omega
  rw [eR, r8, add_zero]
theorem exists_chars_of_allUnitaryChars {x : Pt} {S : Multiset (Cl x)} (h : AllUnitaryChars S) :
    ∃ P : Multiset (Chr x), (∀ χ ∈ P, Continuous χ ∧ ∀ u, ‖(χ u : ℂ)‖ = 1) ∧ S = P.map ch := by
  choose! f hf hn he using h
  refine ⟨S.map f, fun χ m => ?_, ?_⟩
  · obtain ⟨c, m', rfl⟩ := Multiset.mem_map.1 m
    exact ⟨hf c m', hn c m'⟩
  · rw [Multiset.map_map]
    exact (Multiset.map_id' S).symm.trans (Multiset.map_congr rfl fun c m => he c m)
theorem allUnitaryChars_charProduct {x : Pt} {P Q : Multiset (Chr x)} (hP : ∀ χ ∈ P, Continuous χ ∧ ∀ u, ‖(χ u : ℂ)‖ = 1)
    (hQ : ∀ χ ∈ Q, Continuous χ ∧ ∀ u, ‖(χ u : ℂ)‖ = 1) : AllUnitaryChars (prC P Q) := fun d m => by
  obtain ⟨α, a, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨β, b, rfl⟩ := Multiset.mem_map.1 m
  exact ⟨_, (hP α a).1.mul (hQ β b).1, fun u => by
    simp [(hP α a).2 u, (hQ β b).2 u], rfl⟩
theorem unitary_of_allUnitaryChars_isobaricSupport {A : Isob k} {u : Pl k} (h : AllUnitaryChars (isobaricSupport A u)) : Unit A := fun ρ m =>
  unit_of_ex ρ (v := u) (ex_of_supp (by rw [rank_localComponent]; exact ρ.2) fun c hc => by
    obtain ⟨χ, k, n, rfl⟩ := h c (Multiset.mem_bind.2 ⟨ρ, m, hc⟩)
    exact (hasCentralExponent_char_zero_iff k).2 n)
theorem b70 (I : In) : WeakProductUnitaryCharSupport := fun k _ u X Z A uX uZ pX pZ W => by
  obtain ⟨P, hP, eP⟩ := exists_chars_of_allUnitaryChars pX
  obtain ⟨Q, hQ, eQ⟩ := exists_chars_of_allUnitaryChars pZ
  have e := sup_core I uX uZ W u (fun χ m => (hP χ m).1) (fun χ m => (hQ χ m).1) eP eQ
  have up : AllUnitaryChars (isobaricSupport A u) := e ▸ allUnitaryChars_charProduct hP hQ
  exact ⟨unitary_of_allUnitaryChars_isobaricSupport up, up⟩
end
end AutomorphicTensorProduct
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k]
theorem dm_le_rank_of_mem_supI {Z : Isob k} {w : Pl k} {c : Cl (ptV k w)} (h : c ∈ isobaricSupport Z w) : dm c ≤ rank Z := by
  rw [← rk_isobaricSupport Z w]; exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem dm h)
theorem FF_singleton_eq_zero_of_dm_lt {x : Pt} {U : Multiset (Cl x)} {b : Cl x} (hU : ∀ a ∈ U, dm a < dm b) (s : ℂ) : FF U {b} s = 0 := by
  simp only [FF, ip, Multiset.map_singleton]
  refine Multiset.sum_eq_zero fun n m => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.1 ha
  refine Multiset.count_eq_zero_of_notMem fun h => ?_
  have e := congrArg dm (Multiset.mem_singleton.1 h)
  rw [rank_class_twist (nu_cont s), rank_classDual] at e
  exact (hU a' ha').ne e
theorem gammaEquation_key [Fact CharCusp] {Z : Isob k} {N : ℕ} (hr : rank Z < N) {w : Pl k} {b : Cl (ptV k w)} (hb : Cu b)
    (hdb : dm b = N) {χ : Chr (ptV k w)} (kχ : Continuous χ) :
    ∃ (C : ℂ) (F : ℤ), C ≠ 0 ∧ ∀ (A : Isob k) (τ : CF k) (zz c : ℂ), localComponentClass τ.f w = tw (nu _ zz) b →
      (∀ χ : Chr (ptV k w), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma A (oneI k) w χ) fun s => c * isobaricTwistedLocalGamma Z {τ} w χ s) →
      MeromorphicEq (multisetGammaFactor {ch χ} (isobaricSupport A w) (ψv w)) fun s => c * (C * (SymplecticTransfer.qv w : ℂ) ^ (-(F * (s + zz)))) := by
  have G : GoodPsi (ptV k w) (ψv w) := WeilDeligneTheory.F.psi_good _
  have hZ := cus_supI_isobaric Z w
  have hU := hZ.tw kχ
  have hb' : AllCuspidal ({b} : Multiset (Cl (ptV k w))) := fun a m => by rwa [Multiset.mem_singleton.1 m]
  have hFF : ∀ s, FF ((isobaricSupport Z w).map (tw χ)) {b} s = 0 := FF_singleton_eq_zero_of_dm_lt fun a m => by
    obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.1 m
    rw [rank_class_twist kχ, hdb]; exact (dm_le_rank_of_mem_supI ha').trans_lt hr
  obtain ⟨F, C, C0, hM⟩ := (divLoc _ _ _ _ G hU hb').2.2.1 hFF
  refine ⟨C, F, C0, fun A τ zz c hτ hG => ?_⟩
  have hA := cus_supI_isobaric A w
  have h1 : AllCuspidal ({ch 1} : Multiset (Cl (ptV k w))) := fun a m => by
    rw [Multiset.mem_singleton.1 m]; exact cuspidal_charClass continuous_const
  have hc : AllCuspidal ({ch χ} : Multiset (Cl (ptV k w))) := fun a m => by
    rw [Multiset.mem_singleton.1 m]; exact cuspidal_charClass kχ
  have e1 : multisetGammaFactor {ch χ} (isobaricSupport A w) (ψv w) = isobaricTwistedLocalGamma A (oneI k) w χ := by
    have : ({ch χ} : Multiset (Cl (ptV k w))) = ({ch 1} : Multiset (Cl (ptV k w))).map (tw χ) := by
      rw [Multiset.map_singleton, twist_charClass, mul_one χ]
    rw [multisetGamma_comm G hc hA, this, isobaricTwistedLocalGamma, isobaricSupport_one, multisetGamma_map_twist_comm G kχ hA h1]
  have e2 : isobaricSupport {τ} w = {tw (nu _ zz) b} := by
    simp only [isobaricSupport, Multiset.singleton_bind]
    rw [hτ]; exact (hb.tw (nu_cont zz)).supp
  have e3 : isobaricTwistedLocalGamma Z {τ} w χ = fun s => multisetGammaFactor ((isobaricSupport Z w).map (tw χ)) {b} (ψv w) (s + zz) := by
    rw [isobaricTwistedLocalGamma, e2, ← multisetGamma_twist_absValuePow G zz hU hb', multisetGamma_map_twist_comm G (nu_cont zz) hU hb', Multiset.map_singleton]
  rw [e1]
  refine (hG χ kχ).trans ?_
  rw [e3]
  have := hM.shift zz
  exact (MeromorphicEq.of_eq fun _ => rfl : MeromorphicEq (fun _ : ℂ => c) fun _ => c).mul this
theorem s_mono' [Fact CharCusp] (I : In) {X Z : Isob k} (hX0 : X ≠ 0) {N : ℕ} (hr : rank Z < N) {w : Pl k}
    {μ : Chr (ptV k w)} (kμ : Continuous μ) {b : Cl (ptV k w)} (hb : Cu b) (hdb : dm b = N) :
    ∃ (C : ℂ) (F : ℤ), C ≠ 0 ∧ ∀ (A : Isob k) (τ : CF k) (zz c : ℂ), localComponentClass τ.f w = tw (nu _ zz) b →
      (∀ χ : Chr (ptV k w), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma A (oneI k) w χ) fun s => c * isobaricTwistedLocalGamma Z {τ} w χ s) →
      MeromorphicEq (multisetGammaFactor ((isobaricSupport X w).map (tw μ)) (isobaricSupport A w) (ψv w)) (multisetGammaFactor ((S0 X w).map (tw μ)) (isobaricSupport A w) (ψv w)) →
      MeromorphicEq (multisetGammaFactor ((isobaricSupport X w).map (tw μ)) (isobaricSupport A w) (ψv w))
        fun s => c ^ rank X * (C * (SymplecticTransfer.qv w : ℂ) ^ (-(F * (s + zz)))) := by
  have ka : Continuous (ccM (isobaricSupport X w)) := continuous_multisetCentralChar (cus_supI_isobaric X w)
  obtain ⟨C₀, F₀, h₀, H₀⟩ := gammaEquation_key hr hb hdb (χ := μ * ccM (isobaricSupport X w)) (kμ.mul ka)
  obtain ⟨C₁, F₁, h₁, H₁⟩ := gammaEquation_key hr hb hdb (χ := μ * (1 : Chr (ptV k w))) (kμ.mul continuous_const)
  obtain ⟨m, hm⟩ : ∃ m, rank X = m + 1 := by
    obtain ⟨π, hπ⟩ := Multiset.exists_mem_of_ne_zero hX0
    have : 1 ≤ rank X := le_trans π.2 (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem CF.rk hπ))
    exact ⟨rank X - 1, by omega⟩
  refine ⟨C₀ * C₁ ^ m, F₀ + m * F₁, mul_ne_zero h₀ (pow_ne_zero _ h₁), fun A τ zz c hτ hG hS => hS.trans ?_⟩
  have q0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  have e : multisetGammaFactor ((S0 X w).map (tw μ)) (isobaricSupport A w) (ψv w) = fun s =>
      multisetGammaFactor {BaseChangeAndInduction.ch (μ * ccM (isobaricSupport X w))} (isobaricSupport A w) (ψv w) s * multisetGammaFactor {BaseChangeAndInduction.ch (μ * (1 : Chr (ptV k w)))} (isobaricSupport A w) (ψv w) s ^ m := by
    rw [S0, Multiset.map_cons, Multiset.map_replicate, twist_charClass, twist_charClass, hm, Nat.add_sub_cancel, multisetGamma_cons_left,
      ← Multiset.nsmul_singleton, multisetGamma_nsmul_left]
  rw [e]
  refine ((H₀ A τ zz c hτ hG).mul ((H₁ A τ zz c hτ hG).pow m)).trans (.of_eq fun s => ?_)
  have e' : (SymplecticTransfer.qv w : ℂ) ^ (-(((F₀ + m * F₁ : ℤ) : ℂ) * (s + zz))) =
      (SymplecticTransfer.qv w : ℂ) ^ (-(F₀ * (s + zz))) * ((SymplecticTransfer.qv w : ℂ) ^ (-(F₁ * (s + zz)))) ^ m := by
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ q0]; congr 1; push_cast; ring
  rw [e', hm]; ring
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section glob
variable {k : Fld} [NumberField k]
theorem char_mul_one {x : Pt} (a : Chr x) : a * 1 = a := MonoidHom.ext fun b => mul_one (a b)
theorem char_one_mul {x : Pt} (a : Chr x) : 1 * a = a := MonoidHom.ext fun b => one_mul (a b)
theorem fin0_one : Fin0 (Hecke.one k) := ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, pow_one _⟩, fun _ => rfl⟩
theorem fin0_mul {a b : Hecke k} (ha : Fin0 a) (hb : Fin0 b) : Fin0 (a.mul b) :=
  ⟨ha.1.mul hb.1, fun x => by
    show a.χ _ * b.χ _ = 1
    rw [ha.2, hb.2, one_mul]⟩
theorem localChar_hecke_one (v : Pl k) : lch (Hecke.one k) v = 1 := MonoidHom.ext fun b => by rw [localCharacter_apply]; rfl
theorem glob_S (S : Finset (Pl k)) (ξ : ∀ v : Pl k, Chr (ptV k v)) (hc : ∀ v, Continuous (ξ v))
    (hf : ∀ v, ∃ n, 0 < n ∧ ∀ a, ξ v a ^ n = 1) : ∃ μ : Hecke k, Fin0 μ ∧ ∀ v ∈ S, lch μ v = ξ v := by
  have key : ∀ R : Finset (Pl k), R ⊆ S → ∃ μ : Hecke k, Fin0 μ ∧ (∀ v ∈ R, lch μ v = ξ v) ∧
      ∀ v ∈ S, v ∉ R → lch μ v = 1 := by
    intro R
    induction R using Finset.induction_on with
    | empty => intro _; exact ⟨Hecke.one k, fin0_one, by simp, fun v _ _ => localChar_hecke_one v⟩
    | insert v₀ R h0 ih =>
      intro hR
      obtain ⟨μ, f, a, b⟩ := ih ((Finset.subset_insert _ _).trans hR)
      have hv := hR (Finset.mem_insert_self _ _)
      obtain ⟨n, n0, hn⟩ := hf v₀
      obtain ⟨χ, fχ, e, o⟩ := SupportCharacterSeparation.exists_heckeChar_loc_eq_of_finiteOrder S hv (hc v₀) n0 hn
      refine ⟨μ.mul χ, fin0_mul f fχ, fun v m => ?_, fun v m h => ?_⟩
      · rw [localCharacter_mul]
        rcases Finset.mem_insert.1 m with rfl | m'
        · rw [b _ hv h0]; exact (char_one_mul _).trans e
        · have ne : v ≠ v₀ := by rintro rfl; exact h0 m'
          rw [a v m', show lch χ v = 1 from o v (hR (Finset.mem_insert_of_mem m')) ne]; exact char_mul_one _
      · have h1 : v ≠ v₀ := fun e => h (e ▸ Finset.mem_insert_self _ _)
        have h2 : v ∉ R := fun m => h (Finset.mem_insert_of_mem m)
        rw [localCharacter_mul, b v m h2, show lch χ v = 1 from o v m h1]; exact char_mul_one _
  obtain ⟨μ, f, a, -⟩ := key S subset_rfl
  exact ⟨μ, f, a⟩
end glob
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
theorem rank_pos' {X : Isob k} (h : X ≠ 0) : 1 ≤ rank X := by
  obtain ⟨π, hπ⟩ := Multiset.exists_mem_of_ne_zero h
  have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem CF.rk hπ)
  exact le_trans π.2 this
theorem cus_S0_isobaric (X : Isob k) (w : Pl k) : AllCuspidal (S0 X w) := fun a m => by
  rcases Multiset.mem_cons.1 m with rfl | m
  · exact cuspidal_charClass (continuous_multisetCentralChar (cus_supI_isobaric X w))
  · rw [Multiset.eq_of_mem_replicate m]; exact cuspidal_charClass continuous_const
theorem S0_rk {X : Isob k} (h : X ≠ 0) (w : Pl k) : rk (S0 X w) = rank X := by
  have := rank_pos' h
  have e1 : dm (ch (ccM (isobaricSupport X w))) = 1 := dim_charClass (continuous_multisetCentralChar (cus_supI_isobaric X w))
  have e2 : dm (ch (1 : Chr (ptV k w))) = 1 := dim_charClass continuous_const
  simp only [S0, rk, Multiset.map_cons, Multiset.map_replicate, Multiset.sum_cons, Multiset.sum_replicate, e1, e2]
  simp; omega
theorem S0_cc (X : Isob k) (w : Pl k) : ccM (S0 X w) = ccM (isobaricSupport X w) := by
  have e1 := centralChar_charClass (continuous_multisetCentralChar (cus_supI_isobaric X w))
  have e2 : cc (ch (1 : Chr (ptV k w))) = 1 := centralChar_charClass continuous_const
  simp only [S0, ccM, Multiset.map_cons, Multiset.map_replicate, Multiset.prod_cons, Multiset.prod_replicate]
  rw [e2]
  exact (congrArg₂ (· * ·) e1 (one_pow _)).trans (mul_one _)
theorem ex_b (I : In) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) {w : Pl k} (hw : w ∈ T.S) :
    ∃ b : Cl (ptV k w), ∀ τ, Tw T l τ → Cu b ∧ ∃ z, localComponentClass τ w = tw (nu _ z) b := by
  rcases Finset.mem_union.1 hw with h | h
  · exact ⟨T.τ0 w, fun τ ⟨z, hz⟩ => ⟨(T.cu w h).1, z w, hz.2.2.2 w h⟩⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
    by_cases hx : ∃ τ, Tw T l τ
    · obtain ⟨τ₁, z₁, h₁⟩ := hx
      refine ⟨localComponentClass τ₁ (cv u), fun τ ⟨z, hz⟩ => ?_⟩
      obtain ⟨-, e⟩ := I.twC k n T l τ₁ z₁ τ z h₁ hz
      obtain ⟨-, c, e⟩ := e u hu
      exact ⟨c, _, e⟩
    · exact ⟨T.τ0 _, fun τ h => (hx ⟨τ, h⟩).elim⟩
theorem gam_fam [Fact CharCusp] (I : In) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) {Z : Isob k}
    {A : Cusp k (Fin (2 * n + 1)) → Isob k} (hZ : Unit Z) (hF : IsExactTensorFamily T l Z A) {w : Pl k} {τ} (hτ : Tw T l τ)
    {b : Cl (ptV k w)} {z : ℂ} (hb : Cu b) (e : localComponentClass τ w = tw (nu _ z) b) :
    ∃ c : ℂ, MeromorphicEq (multisetGammaFactor (isobaricSupport (A τ) w) {ch 1} (ψv w)) fun s => c * multisetGammaFactor (isobaricSupport Z w) {b} (ψv w) (s + z) := by
  obtain ⟨-, -, hW, -⟩ := hF τ hτ
  have hu : Unit {cfT τ} := fun π m => by
    obtain ⟨z', h⟩ := hτ
    rw [Multiset.mem_singleton.1 m]; exact h.1
  obtain ⟨c, hc⟩ := I.weakProductFinitePlacesNonunitary₂ k Z {cfT τ} (A τ) hZ hu hW
  have h := (hc w).2 1 continuous_const
  have e1 : ∀ S : Multiset (Cl (ptV k w)), S.map (tw (1 : Chr (ptV k w))) = S := fun S => by
    rw [show (tw (1 : Chr (ptV k w))) = id from funext tw_one, Multiset.map_id]
  have e2 : isobaricSupport {cfT τ} w = {tw (nu _ z) b} := by
    simp only [isobaricSupport, Multiset.singleton_bind]
    show supp (localComponentClass τ w) = _
    rw [e]; exact (hb.tw (nu_cont z)).supp
  have G := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w
  have hS := cus_supI_isobaric Z w
  have hb' : AllCuspidal ({b} : Multiset (Cl (ptV k w))) := fun a m => by rwa [Multiset.mem_singleton.1 m]
  have e3 : multisetGammaFactor (isobaricSupport Z w) {tw (nu _ z) b} (ψv w) = fun s => multisetGammaFactor (isobaricSupport Z w) {b} (ψv w) (s + z) := by
    rw [← multisetGamma_twist_absValuePow G z hS hb', multisetGamma_map_twist_comm G (nu_cont z) hS hb', Multiset.map_singleton]
  simp only [isobaricTwistedLocalGamma, e1, isobaricSupport_one, e2, e3] at h
  exact ⟨c w, h⟩
theorem loc_N [Fact CharCusp] (I : In) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) {X Z : Isob k}
    {A : Cusp k (Fin (2 * n + 1)) → Isob k} (hZ : Unit Z) (hX0 : X ≠ 0) (hF : IsExactTensorFamily T l Z A) {w : Pl k} (hw : w ∈ T.S) :
    ∃ N, ∀ ξ : Chr (ptV k w), Continuous ξ → Even (WeilDeligneTheory.cond (ptV k w) ξ) → N ≤ WeilDeligneTheory.cond (ptV k w) ξ → ∀ τ, Tw T l τ →
      MeromorphicEq (multisetGammaFactor ((isobaricSupport X w).map (tw ξ)) (isobaricSupport (A τ) w) (ψv w)) (multisetGammaFactor ((S0 X w).map (tw ξ)) (isobaricSupport (A τ) w) (ψv w)) ∧
        ∀ s, FF ((isobaricSupport X w).map (tw ξ)) (isobaricSupport (A τ) w) s = 0 := by
  obtain ⟨b, hb⟩ := ex_b I T l hw
  obtain ⟨N, hN⟩ := I.stab (ptV k w) (ψv w) (isobaricSupport X w) (S0 X w) (rank Z * (2 * n + 1))
    (multisetGammaFactor (isobaricSupport Z w) {b} (ψv w)) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w) (cus_supI_isobaric X w) (cus_S0_isobaric X w)
    ((rk_isobaricSupport X w).trans (S0_rk hX0 w).symm) (S0_cc X w).symm
  refine ⟨N, fun ξ c ev le τ hτ => hN ξ c ev le _ (cus_supI_isobaric _ w) ?_ ?_⟩
  · rw [rk_isobaricSupport, (hF τ hτ).2.1]
  · obtain ⟨cb, z, e⟩ := hb τ hτ
    obtain ⟨c', h⟩ := gam_fam I T l hZ hF hτ cb e
    exact ⟨c', z, h⟩
theorem mu_ex' [Fact CharCusp] (I : In) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) {X Z : Isob k}
    {A : Cusp k (Fin (2 * n + 1)) → Isob k} (hX : Unit X) (hZ : Unit Z) (hX0 : X ≠ 0) (hr : rank X * rank Z ≤ n)
    (hF : IsExactTensorFamily T l Z A) : ∃ μ, Fin0 μ ∧ IsStableForAllTwists T l X A μ := by
  have hN : ∀ w : Pl k, ∃ N, w ∈ T.S → ∀ ξ : Chr (ptV k w), Continuous ξ → Even (WeilDeligneTheory.cond (ptV k w) ξ) → N ≤ WeilDeligneTheory.cond (ptV k w) ξ →
      ∀ τ, Tw T l τ →
      MeromorphicEq (multisetGammaFactor ((isobaricSupport X w).map (tw ξ)) (isobaricSupport (A τ) w) (ψv w)) (multisetGammaFactor ((S0 X w).map (tw ξ)) (isobaricSupport (A τ) w) (ψv w)) ∧
        ∀ s, FF ((isobaricSupport X w).map (tw ξ)) (isobaricSupport (A τ) w) s = 0 := fun w => by
    by_cases hw : w ∈ T.S
    · obtain ⟨N, h⟩ := loc_N I T l hZ hX0 hF hw
      exact ⟨N, fun _ => h⟩
    · exact ⟨0, fun a => absurd a hw⟩
  choose N hN using hN
  choose ξ c f e g using fun w : Pl k => ex_even (ptV k w) (N w)
  obtain ⟨μ, hμ, h⟩ := glob_S T.S ξ c f
  refine ⟨μ, hμ, fun w hw τ hτ => ?_⟩
  rw [h w hw]
  exact hN w hw (ξ w) (c w) (e w) (g w) τ hτ
end AutomorphicTensorProduct.TensorLocalData
end
end
