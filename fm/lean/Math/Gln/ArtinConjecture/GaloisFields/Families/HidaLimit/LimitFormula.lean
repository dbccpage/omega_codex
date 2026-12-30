import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.DualBasisFormula
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.ApproximantValues
set_option autoImplicit false
set_option linter.style.haveILetI false
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F11_one
open ArtinGalois.Fam ArtinGalois.Fam.F11_one
open DworkFamily.St (Ql)

theorem SW_isDomain_isIntegrallyClosed_isNoetherianRing {B : Base} {D : Datum B} (c' : Coef B) :
    IsDomain (WeightIwasawaAlgebra D c') ∧ IsIntegrallyClosed (WeightIwasawaAlgebra D c') ∧ IsNoetherianRing (WeightIwasawaAlgebra D c') := by
  obtain ⟨h1, h2⟩ := ArtinGaloisProofs.f6_65.weightAlgebra_isDomain_isIntegrallyClosed (D := D) c'
  obtain ⟨hz, -⟩ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D
  obtain ⟨hn, -, hp⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c'
  exact ⟨h1, h2, ArtinSoluble.Iwasawa.instIsNoetherianRing⟩

theorem lim_sum {B : Base} {N : ℕ} {a : ℕ → ℕ → Ql B.p} {A : ℕ → Ql B.p} {α : ℕ → Ql B.p} {α0 : Ql B.p}
    (ha : ∀ i, Tendsto (fun n => a n i) NatHyperfilter₂ (𝓝 (A i))) (hα : Tendsto α NatHyperfilter₂ (𝓝 α0)) :
    Tendsto (fun n => ∑ i ∈ Finset.range N, a n i * α n ^ i) NatHyperfilter₂ (𝓝 (∑ i ∈ Finset.range N, A i * α0 ^ i)) :=
  tendsto_finsetSum _ fun i _ => (ha i).mul (hα.pow i)

section fam
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {b : FiniteOrderDiamondBase D c} {Z : Over b 𝓕.A} {Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)}

omit [CanP] in
theorem bar_pt {T : Type} [CommRing T] (W : Over b T) (x : WeightIwasawaAlgebra D b.c' →+* Ql B.p) :
    ∃ y : W.bar →+* Ql B.p, y.comp W.bB = x := by
  haveI : Module.Finite (WeightIwasawaAlgebra D b.c') W.Z := W.fin
  haveI : Algebra.IsIntegral (WeightIwasawaAlgebra D b.c') W.Z := Algebra.IsIntegral.of_finite _ _
  obtain ⟨y1, hy1⟩ := exists_lift W.inj x
  have hinj : Function.Injective (algebraMap W.Z W.bar) := by
    intro a a' h
    exact IsFractionRing.injective W.Z (FractionRing W.Z) (congrArg Subtype.val h)
  obtain ⟨y2, hy2⟩ := exists_lift (R := W.bar) hinj y1
  refine ⟨y2, ?_⟩
  rw [Over.bB, ← RingHom.comp_assoc, hy2, hy1]

theorem fam_exists (h2 : C2 𝓕 Z Zn) {χ : Arith D} {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ}
    (hy : 𝓕.ZAppr Z χ y Fs) :
    ∃ yn : ∀ n, (Zn n).bar →+* Ql B.p, ∀ᶠ n in NatHyperfilter₂, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n) := by
  have hne : ∀ n, Nonempty ((Zn n).bar →+* Ql B.p) := fun n => ⟨(bar_pt (Zn n) (y.comp Z.bB)).choose⟩
  refine ⟨fun n => if h : ∃ yn, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn then h.choose else Classical.choice (hne n), ?_⟩
  filter_upwards [h2 χ y Fs hy] with n hn
  have h : ∃ yn, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn := hn.exists
  simp only [dif_pos h]
  exact h.choose_spec

set_option maxHeartbeats 800000 in
theorem core (hS : WeightRingProperties) (hZ : 𝓕.IsGoodComponent Z) (s : bT D c) (P : (WeightIwasawaAlgebra D b.c')[X])
    (hlim : ∀ i, IsIwasawaUltralimit B.p (fun n => (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).coeff i) (P.coeff i))
    (hdeg : ∀ᶠ n in NatHyperfilter₂, (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).natDegree =
      Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z ∧ P.natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z)
    (hcz : CharZero (WeightIwasawaAlgebra D b.c')) (f : ∀ n, (Zn n).bar) :
    ∃ G : (WeightIwasawaAlgebra D b.c')[X], G.natDegree < P.natDegree + 1 ∧
      ∀ χ y Fs (yn : ∀ n, (Zn n).bar →+* Ql B.p), 𝓕.ZAppr Z χ y Fs →
      y ((derivative P).eval₂ Z.bB (Z.bT (𝓕.π s))) ≠ 0 →
      (∀ᶠ n in NatHyperfilter₂, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n)) →
      Tendsto (fun n => yn n (f n)) NatHyperfilter₂
        (𝓝 (y (G.eval₂ Z.bB (Z.bT (𝓕.π s))) / y ((derivative P).eval₂ Z.bB (Z.bT (𝓕.π s))))) := by
  obtain ⟨i1, i2, i3⟩ := SW_isDomain_isIntegrallyClosed_isNoetherianRing (D := D) b.c'
  set r := P.natDegree with hr
  set T := Z.bT (𝓕.π s) with hT
  have hg : ∀ n, ∃ g : (WeightIwasawaAlgebra D b.c')[X], g.natDegree < r + 1 ∧
      ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z ∧
        r = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z →
      algebraMap (Zn n).Z (Zn n).bar (aeval ((Zn n).ρ (prT D c n s))
          (derivative (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))))) * f n =
        algebraMap (Zn n).Z (Zn n).bar (aeval ((Zn n).ρ (prT D c n s)) g)) := by
    intro n
    by_cases hn : (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z ∧
        r = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z
    · haveI : Module.Finite (WeightIwasawaAlgebra D b.c') (Zn n).Z := (Zn n).fin
      haveI : FaithfulSMul (WeightIwasawaAlgebra D b.c') (Zn n).Z := (faithfulSMul_iff_algebraMap_injective _ _).2 (Zn n).inj
      obtain ⟨g, hgd, hge⟩ := dual_formula ((Zn n).ρ (prT D c n s)) hn.1
        ((f n : (Zn n).bar) : FractionRing (Zn n).Z) (f n).2
      refine ⟨g, by omega, fun _ => Subtype.ext ?_⟩
      simpa using hge
    · exact ⟨0, by simp, fun h => absurd h hn⟩
  choose gn hgn using hg
  haveI : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) := (ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D).1
  have hex : ∀ i, ∃ a, IsIwasawaUltralimit B.p (fun n => (gn n).coeff i) a := fun i =>
    ((hS B D b.c').2.2.2.2.2.2 (WeightGroup D) _).exists
  choose Gc hGc using hex
  let G : (WeightIwasawaAlgebra D b.c')[X] := ∑ i ∈ Finset.range (r + 1), monomial i (Gc i)
  have hGd : G.natDegree < r + 1 := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_) (Nat.lt_succ_self r)
    exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  refine ⟨G, hGd, ?_⟩
  intro χ y Fs yn hy hD hyn
  have hα := appr_tendsto hS hy hyn s
  have hGv : y (G.eval₂ Z.bB T) = ∑ i ∈ Finset.range (r + 1), (y.comp Z.bB) (Gc i) * (y T) ^ i := by
    rw [hom_eval₂]
    simp only [G, eval₂_finsetSum, eval₂_monomial]
  have hDv : y ((derivative P).eval₂ Z.bB T) =
      ∑ i ∈ Finset.range (r + 1), (y.comp Z.bB) (P.coeff (i + 1) * ((i : WeightIwasawaAlgebra D b.c') + 1)) * (y T) ^ i := by
    have hb : (derivative P).natDegree < r + 1 := lt_of_le_of_lt (natDegree_derivative_le P) (by omega)
    rw [hom_eval₂, eval₂_eq_sum_range' (n := r + 1) _ hb]
    simp only [coeff_derivative]
  have hnum : Tendsto (fun n => ∑ i ∈ Finset.range (r + 1),
      (y.comp Z.bB) ((gn n).coeff i) * (yn n ((Zn n).bT (prT D c n s))) ^ i) NatHyperfilter₂ (𝓝 (y (G.eval₂ Z.bB T))) := by
    rw [hGv]
    exact lim_sum (fun i => tendsto_approximable_point_of_ultralimit hS hZ hy (hGc i)) hα
  have hden : Tendsto (fun n => ∑ i ∈ Finset.range (r + 1),
      (y.comp Z.bB) ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).coeff (i + 1) * ((i : WeightIwasawaAlgebra D b.c') + 1)) *
        (yn n ((Zn n).bT (prT D c n s))) ^ i) NatHyperfilter₂ (𝓝 (y ((derivative P).eval₂ Z.bB T))) := by
    rw [hDv]
    refine lim_sum (fun i => ?_) hα
    have := (tendsto_approximable_point_of_ultralimit hS hZ hy (hlim (i + 1))).mul_const ((i : Ql B.p) + 1)
    simpa only [map_mul, map_add, map_natCast, map_one, RingHom.comp_apply] using this
  have hconv : ∀ n, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n) → ∀ q : (WeightIwasawaAlgebra D b.c')[X],
      yn n (algebraMap (Zn n).Z (Zn n).bar (aeval ((Zn n).ρ (prT D c n s)) q)) =
        eval₂ (y.comp Z.bB) (yn n ((Zn n).bT (prT D c n s))) q := by
    intro n hn q
    show ((yn n).comp (algebraMap (Zn n).Z (Zn n).bar)) (eval₂ (algebraMap (WeightIwasawaAlgebra D b.c') (Zn n).Z) _ q) = _
    rw [hom_eval₂, ← hn.1]
    rfl
  refine (hnum.div hden hD).congr' ?_
  filter_upwards [hdeg, hyn, hden.eventually_ne hD] with n hn1 hn2 hn3
  have e1 := congrArg (yn n) ((hgn n).2 ⟨hn1.1, hn1.2⟩)
  have hA := hconv n hn2 (derivative (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))))
  have hB := hconv n hn2 (gn n)
  have e2 : eval₂ (y.comp Z.bB) (yn n ((Zn n).bT (prT D c n s)))
        (derivative (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s)))) * yn n (f n) =
      eval₂ (y.comp Z.bB) (yn n ((Zn n).bT (prT D c n s))) (gn n) := by
    rw [← hA, ← hB, ← map_mul]; exact e1
  have hb : (derivative (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s)))).natDegree < r + 1 :=
    lt_of_le_of_lt (natDegree_derivative_le _) (by omega)
  have hA2 := eval₂_eq_sum_range' (n := r + 1) (y.comp Z.bB) hb (yn n ((Zn n).bT (prT D c n s)))
  have hB2 := eval₂_eq_sum_range' (n := r + 1) (y.comp Z.bB) (hgn n).1 (yn n ((Zn n).bT (prT D c n s)))
  simp only [coeff_derivative] at hA2
  have hn3' : (∑ i ∈ Finset.range (r + 1), (y.comp Z.bB) ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).coeff (i + 1) *
      ((i : WeightIwasawaAlgebra D b.c') + 1)) * (yn n ((Zn n).bT (prT D c n s))) ^ i) ≠ 0 := hn3
  rw [Pi.div_apply, div_eq_iff hn3']
  calc _ = eval₂ (y.comp Z.bB) (yn n ((Zn n).bT (prT D c n s))) (gn n) := hB2.symm
    _ = eval₂ (y.comp Z.bB) (yn n ((Zn n).bT (prT D c n s)))
        (derivative (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s)))) * yn n (f n) := e2.symm
    _ = _ := by rw [hA2]; exact mul_comm _ _
end fam
end ArtinGaloisProofs.F11_one
