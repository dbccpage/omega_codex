import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.TwistInvariantSatake
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.TestPolynomial
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8T_tower
open ArtinGalois.Fam
open DworkFamily.St (Fld Gal AbsGaloisRat Qb Zb IsFrob)

variable {K : Fld} [NumberField K] {n : ℕ}

def Good (B : Base) (e : RamanujanSelberg.Pl K × MvPolynomial ℕ ℤ) (φ : RamanujanSelberg.G K n → ℂ) : Prop :=
  ∃ a, SatAt e.1 φ a ∧ MvPolynomial.aeval (fun i => (hp B a).coeff i) e.2 ≠ 0

theorem satAt_of_sat {φ : RamanujanSelberg.G K n → ℂ} (hc : IsAlmostSphericalCuspForm φ) {w : RamanujanSelberg.Pl K} {a : Multiset ℂ} (h : RamanujanSelberg.Sat w φ a) :
    SatAt w φ a :=
  ⟨φ, Submodule.subset_span ⟨hc.2, hc.1, Eventually.of_forall fun _ _ h => h⟩, hc.1.ne, h⟩

theorem step_test (hI : AutomorphicInputs) (B : Base) [IsTotallyComplex K] (hn : 0 < n) {A C : Fld} [NumberField A] [NumberField C]
    (hA : PrimeDegreeTower K A) {l : ℕ} (hl : l.Prime) (hc : ArtinGalois.Data.CycExt l A C) {φ0 : RamanujanSelberg.G K n → ℂ} {φ1 : RamanujanSelberg.G A n → ℂ}
    {φ0' : RamanujanSelberg.G C n → ℂ} (hb1 : IsCuspidalBaseChange₃ φ0 φ1) (hb2 : IsCuspidalBaseChange₃ φ1 φ0') (Z : Set (RamanujanSelberg.Pl K)) (hZ : Z.Finite) :
    ∃ e : RamanujanSelberg.Pl K × MvPolynomial ℕ ℤ, e.1 ∉ Z ∧ Good B e φ0 ∧ ∀ φ : RamanujanSelberg.G K n → ℂ, Good B e φ →
      ∀ ψ : RamanujanSelberg.G A n → ℂ, IsCuspidalBaseChange₃ φ ψ → ∃ φ' : RamanujanSelberg.G C n → ℂ, IsCuspidalBaseChange₃ φ φ' := by
  obtain ⟨σ, η, h1, h2, h3⟩ := step_data hl hc
  haveI := isTotallyComplex_of_le₉ hA.le
  obtain ⟨hc0, hc1⟩ := cu_and_cu_of_baseChange hb1
  have hbc := fun (ψ : RamanujanSelberg.G A n → ℂ) (hψ : IsAlmostSphericalCuspForm ψ) => (hI.bc A C hc.1 l σ η hl hc h1 h2 h3 n hn).1 ψ hψ
  have hnt : ¬ Tw η φ1 φ1 := (hbc φ1 hc1).1 ⟨φ0', hb2⟩
  obtain ⟨bad, hfin, htest⟩ := tw_test hI h3
  obtain ⟨w, hw, hwb, hev, ⟨b, hb⟩, hwZ⟩ := ((not_eventually.1 hnt).and_eventually
    (hfin.eventually_cofinite_notMem.and ((eventually_satake_pow_of_baseChange hA.le hb1).and
      ((under_ae hA.le hc0.2).and (under_ae hA.le hZ.eventually_cofinite_notMem))))).exists
  simp only [not_forall, exists_prop] at hw
  obtain ⟨P, f, a, hP, hf, ha, hna⟩ := hw
  obtain rfl : a = b.map (· ^ dg hA.le w) := ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hc1.1.ne ha (hev b hb)
  have hne : (b.map (· ^ dg hA.le w)).map (· * (η f⁻¹ : ℂ)) ≠ b.map (· ^ dg hA.le w) := fun e => hna (e.symm ▸ ha)
  obtain ⟨i, hi⟩ : ∃ i, ((b.map (· ^ dg hA.le w)).map (· * (η f⁻¹ : ℂ))).esymm i ≠ (b.map (· ^ dg hA.le w)).esymm i := by
    by_contra hn'
    simp only [not_exists, not_not] at hn'
    exact hne (ArtinGaloisProofs.WeakTransferDataEquality.eq_of_esymm (n := n) (by simpa using hb.1) (by simpa using hb.1) fun i _ => hn' i)
  rw [esymm_smul] at hi
  have he : (b.map (· ^ dg hA.le w)).esymm i ≠ 0 := fun h => hi (by rw [h, zero_mul])
  have hci : (η f⁻¹ : ℂ) ^ i ≠ 1 := fun h => hi (by rw [h, mul_one])
  obtain ⟨Q, hQ⟩ := test_poly B n (dg hA.le w) i
  refine ⟨(pu hA.le w, Q), hwZ, ⟨b, satAt_of_sat hc0 hb, (hQ b hb.1).2 he⟩, fun φ hg ψ hψ => ?_⟩
  obtain ⟨b', hb', hQ'⟩ := hg
  have hcard : b'.card = n := by obtain ⟨_, -, -, h⟩ := hb'; exact h.1
  have he' := (hQ b' hcard).1 hQ'
  have hno : ¬ Tw η ψ ψ := fun ht => by
    have hs := (ex_tower hI hn hA φ ψ hψ).1 w (pu hA.le w) _ b' (liesOverWithResidueDegree_pu hA.le w) hb'
    have e := congrArg (fun m => Multiset.esymm m i) (htest hn ψ (cu_and_cu_of_baseChange hψ).2 ht w hwb P f _ hP hf hs)
    simp only [esymm_smul] at e
    exact hci ((mul_eq_left₀ he').1 e)
  obtain ⟨φ', hφ'⟩ := (hbc ψ (cu_and_cu_of_baseChange hψ).2).2 hno
  exact ⟨φ', baseChange_trans₅ hA.le hc.1 hψ hφ'⟩

theorem test_tower (hI : AutomorphicInputs) (B : Base) [IsTotallyComplex K] (hn : 0 < n) {C : Fld} (ht : PrimeDegreeTower K C)
    (φ0 : RamanujanSelberg.G K n → ℂ) (Z : Set (RamanujanSelberg.Pl K)) (hZ : Z.Finite) :
    ∀ [NumberField C], ∀ φ0' : RamanujanSelberg.G C n → ℂ, IsCuspidalBaseChange₃ φ0 φ0' → ∃ l : List (RamanujanSelberg.Pl K × MvPolynomial ℕ ℤ),
      (∀ e ∈ l, e.1 ∉ Z ∧ Good B e φ0) ∧
      ∀ φ : RamanujanSelberg.G K n → ℂ, IsAlmostSphericalCuspForm φ → (∀ e ∈ l, Good B e φ) → ∃ φ' : RamanujanSelberg.G C n → ℂ, IsCuspidalBaseChange₃ φ φ' := by
  induction ht with
  | refl =>
    intro _ φ0' hb
    refine ⟨[], by simp, fun φ hφ _ => ⟨φ, baseChange_of_eventually_satake_pow le_rfl hφ hφ ?_⟩⟩
    filter_upwards with w a ha
    rw [(placeUnder_refl_and_residueDegree_refl w).1] at ha
    simpa [(placeUnder_refl_and_residueDegree_refl w).2] using ha
  | @tail A C hA hs ih =>
    intro _ φ0' hb
    haveI := numberField_of hA.fd
    obtain ⟨l, hl, hc⟩ := hs
    obtain ⟨φ1, hb1, hb2⟩ := exists_baseChange_factorization hI.iso hI.js hl hA hc hn hb
    obtain ⟨L, hL1, hL2⟩ := ih φ1 hb1
    obtain ⟨e, heZ, heg, hstep⟩ := step_test hI B hn hA hl hc hb1 hb2 Z hZ
    refine ⟨e :: L, fun x hx => ?_, fun φ hφ hall => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨heZ, heg⟩
      · exact hL1 x hx
    · obtain ⟨ψ, hψ⟩ := hL2 φ hφ fun x hx => hall x (List.mem_cons_of_mem _ hx)
      exact hstep φ (hall e List.mem_cons_self) ψ hψ

end ArtinGaloisProofs.F8T_tower
end
