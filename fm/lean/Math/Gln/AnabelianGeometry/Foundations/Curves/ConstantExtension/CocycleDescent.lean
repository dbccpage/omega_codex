import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.GluingStatements
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.OpenStabilizerStatement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.TwoPlaceValues
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FixedElementPowers
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Hilbert90
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ActionOnDivisors
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.UnitValues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.CommutatorIdentity

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover FrobeniusTraceConstantExtension
set_option linter.unusedSectionVars false

theorem hilbertNinetyTrivialization_of_constantPlacesFixed (hC : ConstantPlacesFixed) (hPl : PlaceStabilizerIsOpen) : HilbertNinetyTrivialization := by
  intro k K _ _ _ _ hK Q s hTF l c hl hc hl0 Om _ _ _ _ _ F _ _ _ act eta xP cP ev P0 P1 g E Tl tl
    hSet hE F' _ _ _ _ hU ζ kp j rs h0 T v hT hv hT0
  obtain ⟨hFF, hinj, hfc, hfex, hex, hec, hdc, -, -, -⟩ := hC k K hK Q s hTF Om F act eta xP cP hSet
  have : IsAlgClosed Om := hSet.1.2.2.1
  have Cx : TwoPlaceCocycleData.Ctx (l ^ c) act eta xP cP ev P0 P1 g E Tl tl T v :=
    ⟨hFF, hinj, hfc, fun σ => (hfex σ).1, fun σ => (hfex σ).2, hex, hec, hdc, hSet.2.2.2.1, hE,
      hT, hv⟩
  have hn0 : 0 < l ^ c := pow_pos hl.pos c
  set L0 : IntermediateField K Om := j.fieldRange with hL0
  have hjL : ∀ x : F', j x ∈ L0 := fun x => ⟨x, rfl⟩
  have : Algebra.IsAlgebraic L0 Om :=
    ⟨fun x => IsAlgebraic.tower_top L0 (Algebra.IsAlgebraic.isAlgebraic (R := K) x)⟩
  have hres : ∀ σ' : Om ≃ₐ[L0] Om, ∀ x : F', σ'.restrictScalars K (j x) = j x := fun σ' x =>
    σ'.commutes ⟨j x, hjL x⟩
  let up : ∀ σ : Om ≃ₐ[K] Om, (∀ x : F', σ (j x) = j x) → (Om ≃ₐ[L0] Om) := fun σ hσ =>
    { σ with
      commutes' := fun y => by
        obtain ⟨x, hx⟩ := y.2
        change σ (y : Om) = (y : Om)
        rw [← hx]
        exact hσ x }
  have hup : ∀ σ hσ, (up σ hσ).restrictScalars K = σ := fun σ hσ => AlgEquiv.ext fun _ => rfl
  have hsupp : ∀ W : E.support, ∃ S : Finset Om, ∀ σ : Om ≃ₐ[K] Om, (∀ x ∈ S, σ x = x) →
      HPlace.push (act σ) W = W := fun W =>
    hPl k K hK Q s hTF Om F act eta xP cP hSet W
  choose SW hSW using hsupp
  classical
  let S : Finset Om := Finset.univ.biUnion SW
  have hfixE : ∀ σ : Om ≃ₐ[K] Om, (∀ x ∈ S, σ x = x) → HDiv.push (act σ) E = E := by
    intro σ hσ
    simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
    conv_rhs => rw [← Finsupp.mapDomain_id (v := E)]
    refine Finsupp.mapDomain_congr fun W hW => ?_
    exact hSW ⟨W, hW⟩ σ fun x hx => hσ x (Finset.mem_biUnion.2 ⟨⟨W, hW⟩, Finset.mem_univ _, hx⟩)

  let f : (Om ≃ₐ[L0] Om) → Om := fun σ' => ev (v (σ'.restrictScalars K))
  have hTH : ∀ σ' : Om ≃ₐ[L0] Om, T (σ'.restrictScalars K) = 0 := fun σ' => hT0 _ (hres σ')
  have hf0 : ∀ σ', f σ' ≠ 0 := fun σ' => Cx.ev_ne (Cx.vunit _)
  have hfc : ∀ σ' τ', f (σ' * τ') = f σ' * σ' (f τ') := fun σ' τ' => by
    show ev (v ((σ' * τ').restrictScalars K)) = _
    rw [show (σ' * τ').restrictScalars K = σ'.restrictScalars K * τ'.restrictScalars K from
      AlgEquiv.ext fun _ => rfl, Cx.ev_v_mul_of_eq_zero _ _ (hTH τ')]
    rfl
  have hfS : ∀ σ', (∀ x ∈ S, σ' x = x) → f σ' = 1 := by
    intro σ' hσ'
    have hd := (hv (σ'.restrictScalars K)).2
    rw [hfixE _ hσ', hTH σ', Cx.lift_map_zero, ZeroMemClass.coe_zero, map_zero, sub_self, sub_zero] at hd
    have h1 : IsDivOf Om F (1 : F) 0 := fun V t _ => by simp
    have e := Cx.ev_eq one_ne_zero (hv _).1 h1 hd ⟨by simp, by simp⟩
    show ev (v _) = 1
    rw [e, ← map_one (algebraMap Om F), Cx.ev_const one_ne_zero]
  have : ExpChar L0 (ringExpChar k) := expChar_of_injective_ringHom
    (f := (algebraMap K L0).comp (algebraMap k K)) (RingHom.injective _) (ringExpChar k)
  obtain ⟨b, hb0, hb⟩ := Hilbert90AlgClosed.h90 (B := L0) (ringExpChar k) S f hf0 hfc hfS
  have hbH : ∀ σ : Om ≃ₐ[K] Om, (∀ x : F', σ (j x) = j x) → ev (v σ) * b = σ b := fun σ hσ => by
    have e := hb (up σ hσ)
    rw [show f (up σ hσ) = ev (v σ) by simp only [f, hup]] at e
    exact e

  have hroot : ∀ y : Pic0Tors k K (l ^ c), ∃ r : Om,
      r ^ (l ^ c) = ev (algebraMap K F (tl y)) ∧ (y = 0 → r = 1) := by
    intro y
    by_cases hy : y = 0
    · exact ⟨1, by rw [one_pow, hy, Cx.ev_algebraMap_tl_zero], fun _ => rfl⟩
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (ev (algebraMap K F (tl y))) hn0
      exact ⟨r, hr, fun h => absurd h hy⟩
  choose sr hsr hsr0 using hroot
  have hsr_ne : ∀ y, sr y ≠ 0 := fun y h =>
    Cx.ev_ne (Cx.unitAt2_torsionFunction y) (by rw [← hsr y, h, zero_pow hn0.ne'])
  have hZ : ∀ σ : Om ≃ₐ[K] Om, ∀ y, σ (sr y) =
      algebraMap K Om (algebraMap k K ζ) ^ (kp σ y).val * sr y := by
    intro σ y
    obtain ⟨c0, hc0, hev⟩ := Cx.ev_K y
    have hTy := hE.2.2.2.2.2.2.2.2.2.1 y
    refine h0.2.1 σ y (Tl y) hTy.1 (algebraMap k K c0 * tl y)
      (mul_ne_zero ((map_ne_zero _).2 hc0) hTy.2.2.1) ?_ (sr y) ?_
    · have hcd : IsDivOf k K (algebraMap k K c0) 0 := fun V t _ => by
        rw [place_valuation_nonzero_const V hc0]; simp
      have := PadicSections.K.HyperellipticPrincipalDivisors.div_mul hcd hTy.2.2.2
      rwa [zero_add] at this
    · rw [hsr, hev, map_mul]
  have hb' : ∀ σ : Om ≃ₐ[K] Om, σ b ≠ 0 := fun σ => (map_ne_zero σ).2 hb0
  have hev' : ∀ σ : Om ≃ₐ[K] Om, ev (v σ) ≠ 0 := fun σ => Cx.ev_ne (Cx.vunit σ)
  have hinvH : ∀ σ τ : Om ≃ₐ[K] Om, rs σ = rs τ → ∀ x : F', (σ⁻¹ * τ) (j x) = j x := by
    intro σ τ hst x
    rw [AlgEquiv.mul_apply, h0.2.2.2.2.2.2.2.1 τ x, ← hst, ← h0.2.2.2.2.2.2.2.1 σ x]
    exact inv_smul_smul σ (j x)
  let h : (Om ≃ₐ[K] Om) → Om := fun σ => sr (T σ) * ev (v σ) * b / σ b
  have hdep : ∀ σ τ, rs σ = rs τ → h σ = h τ := by
    intro σ τ hst
    have hη := hinvH σ τ hst
    have hη0 := hT0 _ hη
    have e : τ = σ * (σ⁻¹ * τ) := by rw [mul_inv_cancel_left]
    have hbη := hbH _ hη
    simp only [h]
    rw [e, hT, hη0, add_zero, Cx.ev_v_mul_of_eq_zero _ _ hη0, AlgEquiv.mul_apply, ← hbη, map_mul]
    have := hb' σ
    have := (map_ne_zero σ).2 (hev' (σ⁻¹ * τ))
    field_simp

  have hrel : ∀ σ, σ (ev g * b ^ (l ^ c)) * h σ ^ (l ^ c) = ev g * b ^ (l ^ c) := by
    intro σ
    have e := Cx.g_rel σ
    simp only [h]
    rw [map_mul, map_pow, div_pow, mul_pow, mul_pow, hsr]
    have := hb' σ
    rw [show σ (ev g) * σ b ^ l ^ c * (ev (algebraMap K F (tl (T σ))) * ev (v σ) ^ l ^ c *
        b ^ l ^ c / σ b ^ l ^ c) = (σ (ev g) * ev (algebraMap K F (tl (T σ))) * ev (v σ) ^ l ^ c) *
        b ^ l ^ c * (σ b ^ l ^ c / σ b ^ l ^ c) by ring, e, div_self (pow_ne_zero _ this), mul_one]
  have hkp1 : kp 1 = 0 := by
    have e := h0.2.2.1 1 1
    rw [mul_one] at e
    exact left_eq_add.1 e
  have hkpinv : ∀ σ, kp σ⁻¹ = -kp σ := fun σ => by
    have e := h0.2.2.1 σ⁻¹ σ
    rw [inv_mul_cancel, hkp1] at e
    exact eq_neg_of_add_eq_zero_left e.symm
  have hcomm0 : ∀ σ τ : Om ≃ₐ[K] Om, ev (v σ) * σ (ev (v τ)) * (τ * σ) b =
      ev (v τ) * τ (ev (v σ)) * (σ * τ) b := by
    intro σ τ
    set ρ := (τ * σ)⁻¹ * (σ * τ) with hρdef
    have hkρ : kp ρ = 0 := by
      rw [hρdef, h0.2.2.1, hkpinv, h0.2.2.1, h0.2.2.1]
      abel
    have hρ := (h0.2.2.2.2.1 ρ).1 hkρ
    have hTρ := hT0 ρ hρ
    have e1 : σ * τ = τ * σ * ρ := by rw [hρdef, mul_inv_cancel_left]
    have hV := Cx.ev_v_mul_of_eq_zero (τ * σ) ρ hTρ
    rw [← e1] at hV
    have hbρ := hbH ρ hρ
    have hc := Cx.v_comm σ τ
    rw [hV] at hc
    have hX : (σ * τ) b = (τ * σ) (ev (v ρ)) * (τ * σ) b := by
      rw [e1, AlgEquiv.mul_apply (τ * σ) ρ, ← hbρ, map_mul]
    rw [hX]
    have h00 := hev' (τ * σ)
    have hA : ev (v σ) * σ (ev (v τ)) = ev (v τ) * τ (ev (v σ)) * (τ * σ) (ev (v ρ)) := by
      have := mul_right_cancel₀ h00 (by rw [hc]; ring :
        ev (v σ) * σ (ev (v τ)) * ev (v (τ * σ)) =
          ev (v τ) * τ (ev (v σ)) * (τ * σ) (ev (v ρ)) * ev (v (τ * σ)))
      exact this
    rw [hA]
    ring

  have : NeZero (l ^ c) := ⟨hn0.ne'⟩
  have hZn : (algebraMap K Om (algebraMap k K ζ)) ^ (l ^ c) = 1 := by
    rw [← map_pow, ← map_pow, h0.1.pow_eq_one, map_one, map_one]
  have hmod : ∀ m : ℕ, (algebraMap K Om (algebraMap k K ζ)) ^ (m % (l ^ c)) =
      (algebraMap K Om (algebraMap k K ζ)) ^ m := fun m => by
    conv_rhs => rw [← Nat.mod_add_div m (l ^ c), pow_add, pow_mul, hZn, one_pow, mul_one]
  have hZmod : ∀ A B' : ZMod (l ^ c), (algebraMap K Om (algebraMap k K ζ)) ^ A.val =
      (algebraMap K Om (algebraMap k K ζ)) ^ (A - B').val *
        (algebraMap K Om (algebraMap k K ζ)) ^ B'.val := fun A B' => by
    rw [← pow_add, ← hmod ((A - B').val + B'.val), ← ZMod.val_add, sub_add_cancel]
  have hcomm : ∀ σ τ, h σ * σ (h τ) =
      algebraMap K Om (algebraMap k K (ζ ^ (kp σ (T τ) - kp τ (T σ)).val)) * (h τ * τ (h σ)) := by
    intro σ τ
    have hne3 : σ (τ b) ≠ 0 := (map_ne_zero σ).2 (hb' τ)
    have hne4 : τ (σ b) ≠ 0 := (map_ne_zero τ).2 (hb' σ)
    have key : ev (v σ) * σ (ev (v τ)) * τ (σ b) = ev (v τ) * τ (ev (v σ)) * σ (τ b) := by
      have e := hcomm0 σ τ
      simp only [AlgEquiv.mul_apply] at e
      exact e
    simp only [h]
    rw [map_pow, map_pow, map_div₀, map_div₀, map_mul, map_mul, map_mul, map_mul, hZ σ, hZ τ,
      hZmod (kp σ (T τ)) (kp τ (T σ))]
    exact CommutatorFieldIdentity.comm_alg _ _ _ _ _ _ _ _ _ _ _ _ _ (hb' σ) (hb' τ) hne3 hne4 key

  have hrs1 : ∀ η, (∀ x : F', η (j x) = j x) → rs η = rs 1 := fun η hη =>
    AlgEquiv.ext fun x => j.injective (by
      show j (rs η x) = j (rs 1 x)
      rw [← h0.2.2.2.2.2.2.2.1, ← h0.2.2.2.2.2.2.2.1, hη, AlgEquiv.one_apply])
  have hh1 : h 1 = 1 := by
    simp only [h]
    rw [Cx.T_one, hsr0 0 rfl, Cx.v_one, AlgEquiv.one_apply, one_mul, one_mul, div_self hb0]
  have hhH : ∀ η, (∀ x : F', η (j x) = j x) → h η = 1 := fun η hη =>
    (hdep η 1 (hrs1 η hη)).trans hh1
  have hu_fix : ∀ η : Om ≃ₐ[K] Om, (∀ x : F', η (j x) = j x) →
      η (ev g * b ^ (l ^ c)) = ev g * b ^ (l ^ c) := fun η hη => by
    have e := hrel η
    rwa [hhH η hη, one_pow, mul_one] at e
  have hh_fix : ∀ σ (η : Om ≃ₐ[K] Om), (∀ x : F', η (j x) = j x) → η (h σ) = h σ := by
    intro σ η hη
    have e := hcomm σ η
    rw [hhH η hη, map_one, mul_one, one_mul, hT0 η hη, map_zero, (h0.2.2.2.2.1 η).2 hη] at e
    simp only [AddMonoidHom.zero_apply, sub_self, ZMod.val_zero, pow_zero, map_one, one_mul] at e
    exact e.symm
  have hfixL : ∀ y : Om, (∀ η : Om ≃ₐ[K] Om, (∀ x : F', η (j x) = j x) → η y = y) →
      ∃ m : ℕ, y ^ (ringExpChar k) ^ m ∈ L0 := fun y hy => by
    obtain ⟨m, z, hz⟩ := FixedElementsPurelyInseparable.fix_pow (B := L0) (ringExpChar k) (y := y) fun σ' =>
      hy _ (hres σ')
    exact ⟨m, hz ▸ z.2⟩
  have : FiniteDimensional K F' := hU.hfin
  choose lf hlf using fun ρ : F' ≃ₐ[K] F' => h0.2.2.2.2.2.2.2.2 ρ
  obtain ⟨mu, hmu⟩ := hfixL _ hu_fix
  choose mh hmh using fun ρ : F' ≃ₐ[K] F' => hfixL (h (lf ρ)) fun η hη => hh_fix (lf ρ) η hη
  have hpowM : ∀ (y : Om) (m M : ℕ), y ^ (ringExpChar k) ^ m ∈ L0 → m ≤ M →
      y ^ (ringExpChar k) ^ M ∈ L0 := by
    intro y m M hy hm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    rw [hd, pow_add, pow_mul]
    exact pow_mem hy _
  have hhM : ∀ σ, h σ ^ (ringExpChar k) ^ (max mu (Finset.univ.sup mh)) ∈ L0 := fun σ => by
    rw [hdep σ (lf (rs σ)) (hlf (rs σ)).symm]
    exact hpowM _ _ _ (hmh _) (le_max_of_le_right (Finset.le_sup (f := mh) (Finset.mem_univ _)))
  have huM : (ev g * b ^ (l ^ c)) ^ (ringExpChar k) ^ (max mu (Finset.univ.sup mh)) ∈ L0 :=
    hpowM _ _ _ hmu (le_max_left _ _)
  have hmemj : ∀ y : Om, y ∈ L0 → y ∈ Set.range j := fun y hy => AlgHom.mem_fieldRange.1 hy
  have hconv : ∃ m : ℕ, (ev g * b ^ (l ^ c)) ^ (ringChar k ^ m) ∈ Set.range j ∧
      ∀ σ, h σ ^ (ringChar k ^ m) ∈ Set.range j := by
    by_cases hp : ringChar k = 0
    · have he : ringExpChar k = 1 := by simp [ringExpChar, hp]
      rw [he, one_pow, pow_one] at huM
      refine ⟨0, ?_, fun σ => ?_⟩
      · rw [pow_zero, pow_one]; exact hmemj _ huM
      · have := hhM σ
        rw [he, one_pow, pow_one] at this
        rw [pow_zero, pow_one]; exact hmemj _ this
    · have he : ringExpChar k = ringChar k := max_eq_left (Nat.one_le_iff_ne_zero.2 hp)
      rw [he] at huM hhM
      exact ⟨_, hmemj _ huM, fun σ => hmemj _ (hhM σ)⟩
  exact ⟨b, h, ⟨hb0, hbH⟩, fun σ => div_ne_zero (mul_ne_zero (mul_ne_zero (hsr_ne _) (hev' σ)) hb0)
    (hb' σ), hdep, hconv, hrel, hcomm⟩

end FrobeniusTraceConstantExtension
end G
end PadicSections
