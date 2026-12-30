import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.ScaledTranslatesStable

noncomputable section

open Classical

namespace PadicSections.G.PointSeparation₂

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.ThetaTransformationLaws PadicSections.G.ScaledTranslatesNonzero PadicSections.G.ScaledTranslatesStable

variable {p h : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω}

theorem nu_two {l m : ℕ} (hl : l.Prime) (hm : 1 ≤ m) : 2 ≤ l ^ (2 * m) :=
  calc 2 ≤ l := hl.two_le
    _ = l ^ 1 := (pow_one l).symm
    _ ≤ l ^ (2 * m) := Nat.pow_le_pow_right hl.pos (by omega)

theorem psi_span (hF3 : F3) (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hS0d : S0d) (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hm : 1 ≤ m)
    {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} (hSy : IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f)
    (hMi : IsStableMaximalIsotropic T (l ^ (2 * m)) W) {e : ℕ} (he : e.Prime) (hep : e ≠ p) (hel : e ≠ l) {N : ℕ}
    {b : Fin N → T.M} (hb : Reps k T (e ^ 2) b) {κ : Fin N → Ω} (hκ : ∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0) :
    ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L →
      Submodule.span L (Set.range (psi T (l ^ (2 * m)) e b κ f)) =
        Submodule.span L (EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f L e) := by
  intro L hL hkL
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hmono := PadicSections.G.EigenspaceMonotone.eigenSections_base_subset hS0b hp hU hT (l := l) (W := W) (f := f) hSy.1 (nu_two hl hm) hk0 hL hkL
    he.one_lt.le
  obtain ⟨j, -⟩ := hb.2 0 (T.TorsionPreimageSubgroup (e ^ 2)).zero_mem
  refine PadicSections.G.BasePointFreeGenerators.span_eq hF3 hp hU hT hl hlp hm hSy hMi (ndvd hp he hep) (ndvd hl he hel) he.two_le hL _
    ?_ (psi_stab hF3 hS0a hS0b hS0c hS0d hp hU hT hl hlp hm hSy hMi he hep hel hb hκ hL hkL)
    ⟨_, ⟨j, rfl⟩, psi_ne hSy.2.2.2.1 (fun i => (hκ i).2) j⟩
  rintro _ ⟨i, rfl⟩
  exact hmono (psi_mem hF3 hS0a hS0b hS0d hp hU hT hl hlp hm hSy hMi he hep hel hb hκ i)

theorem scaled_translates_basePointFree (hF3 : F3) (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hS0d : S0d) (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hm : 1 ≤ m)
    {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} (hSy : IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f)
    (hMi : IsStableMaximalIsotropic T (l ^ (2 * m)) W) {e : ℕ} (he : e.Prime) (hep : e ≠ p) (hel : e ≠ l) {N : ℕ}
    {b : Fin N → T.M} (hb : Reps k T (e ^ 2) b) {κ : Fin N → Ω} (hκ : ∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0) :
    IsBasePointFreeFamily k T (e ^ 2 * l ^ (2 * m)) ((e ^ 2 * l ^ (2 * m)) • β) (psi T (l ^ (2 * m)) e b κ f) := by
  refine ⟨le_trans (nu_two hl hm) (Nat.le_mul_of_pos_left _ (pow_pos he.pos 2)),
    PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hSy.1 _,
    fun j => (psi_mem hF3 hS0a hS0b hS0d hp hU hT hl hlp hm hSy hMi he hep hel hb hκ j).1, fun X => ?_⟩
  obtain ⟨g, ⟨j, rfl⟩, hg⟩ := PadicSections.G.BasePointFreeGenerators.exists_ne_zero_of_span_eq_eigenSections hS0a hS0b hS0c hp hU hT hSy hMi (nu_two hl hm) he.two_le _
    (psi_span hF3 hS0a hS0b hS0c hS0d hp hU hT hl hlp hm hSy hMi he hep hel hb hκ) X
  exact ⟨j, hg⟩

theorem psi_par (hZ1 : Z1) (hF2 : F2) (hF3 : F3) (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hS0d : S0d)
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hm : 1 ≤ m)
    {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} (hSy : IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f)
    (hMi : IsStableMaximalIsotropic T (l ^ (2 * m)) W) {e : ℕ} (he : e.Prime) (hep : e ≠ p) (hel : e ≠ l) {N : ℕ}
    {b : Fin N → T.M} (hb : Reps k T (e ^ 2) b) {κ : Fin N → Ω} (hκ : ∀ j, κ j ∈ k0 K k Ω ∧ κ j ≠ 0)
    (X Y : T.M) :
    (∃ a : Ω, ∀ j, psi T (l ^ (2 * m)) e b κ f j Y = a * psi T (l ^ (2 * m)) e b κ f j X) ↔ Y - X ∈ W := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hν := nu_two hl hm
  have hspan := psi_span hF3 hS0a hS0b hS0c hS0d hp hU hT hl hlp hm hSy hMi he hep hel hb hκ
  have hBf := scaled_translates_basePointFree hF3 hS0a hS0b hS0c hS0d hp hU hT hl hlp hm hSy hMi he hep hel hb hκ
  constructor
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      obtain ⟨j, hj⟩ := hBf.2.2.2 Y
      exact hj (by rw [ha j, zero_mul])
    have hP := PadicSections.G.BasePointFreeGenerators.rel_gen hS0a hS0b hS0c hp hU hT hSy hMi hν he.one_lt.le _ hspan X Y a
      (by rintro _ ⟨j, rfl⟩; exact ha j)
    have h3 : 3 ≤ e ^ 2 := by nlinarith [he.two_le]
    obtain ⟨η, a', hη⟩ := hZ1 p K k Ω hp hU h T hT (k0 K k Ω) hk0 (l ^ (2 * m)) (l ^ (2 * m) • β) f hν
      (PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hSy.1 _) hSy.2.2.1 hSy.2.2.2.1 (e ^ 2) a X Y h3 ha0 hP
    exact ((hF2 p K k Ω hp hU h T hT l m W β f hl hlp hm hSy hMi).1 (Y - X)).1 ⟨a', η, hη⟩
  · intro hw
    obtain ⟨a, ha⟩ := hSy.2.2.2.2.1 (Y - X) hw
    have hwT : l ^ (2 * m) • (Y - X) ∈ T.Λ := ((hMi.1 _).1 hw).1
    have hnw : (e ^ 2 * l ^ (2 * m)) • (Y - X) ∈ T.Λ := by
      rw [mul_smul]; exact T.Λ.nsmul_mem hwT _
    have hFw := PadicSections.G.TranslationOfPowers.tr_pow T (r := e ^ 2) hwT ha
    refine ⟨a ^ (e ^ 2) * T.χx ((e ^ 2 * l ^ (2 * m)) • (Y - X)) X, fun j => ?_⟩
    have hbj : (e ^ 2 * l ^ (2 * m)) • b j ∈ T.Λ := sq_mul_smul_mem_of_mem_Tn (hb.1 j).1
    have hee : T.ee (e ^ 2 * l ^ (2 * m)) (b j) (Y - X) = 1 := by
      rw [PadicSections.G.WeilPairingBilinear.weilPairing_mul_level (e ^ 2) (l ^ (2 * m)) hwT]
      exact (PadicSections.G.WeilPairingBilinear.weilPairing_eq_one_of_mem_lattice hT hwT (hb.1 j).1).2
    have key : T.Tr (e ^ 2 * l ^ (2 * m)) (Y - X) (psi T (l ^ (2 * m)) e b κ f j) =
        a ^ (e ^ 2) • psi T (l ^ (2 * m)) e b κ f j := by
      have ej : psi T (l ^ (2 * m)) e b κ f j =
          κ j • T.Tr (e ^ 2 * l ^ (2 * m)) (b j) (fun Y => f Y ^ (e ^ 2)) := by
        funext Z; simp [psi]
      rw [ej, tr_smul, PadicSections.G.WeilPairingBilinear.tr_comm _ hnw hbj, hee, one_zpow, one_smul, hFw, tr_smul, smul_comm]
    have hX := congrFun key X
    simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul, add_sub_cancel] at hX
    have hc := chi_ne_zero T ((e ^ 2 * l ^ (2 * m)) • (Y - X)) X
    rw [div_eq_iff hc] at hX
    rw [hX]; ring

end PadicSections.G.PointSeparation₂
