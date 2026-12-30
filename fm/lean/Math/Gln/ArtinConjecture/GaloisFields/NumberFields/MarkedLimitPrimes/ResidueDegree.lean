import Gln.ArtinConjecture.GaloisFields.NumberFields.MarkedLimitPrimes.ResidueCardinalityBound
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.MarkedLimitPrimes
open ArtinSoluble Filter Topology NumberField
open scoped Pointwise

theorem ev_of_mem {p : ℕ} (Fd : DworkFamily.St.Fld) [NumberField Fd] {K : LimitField p}
    (hK : ∀ g, g ∈ K ↔ toAbsoluteGalois p g ∈ DworkFamily.St.Gal Fd) {s : ℕ → GQ} (hs : ofSeq p s ∈ K) :
    ∀ᶠ m in (NatHyperfilter : Filter ℕ), s m ∈ DworkFamily.St.Gal Fd := by
  have := (hK _).1 hs
  rw [toAbsGaloisRat_ofSeq] at this
  exact tendsto_ultralimit s ((IntermediateField.fixingSubgroup_isOpen Fd).mem_nhds this)

theorem mem_of_all {p : ℕ} (Fd : DworkFamily.St.Fld) [NumberField Fd] {K : LimitField p}
    (hK : ∀ g, g ∈ K ↔ toAbsoluteGalois p g ∈ DworkFamily.St.Gal Fd) {s : ℕ → GQ} (hs : ∀ m, s m ∈ DworkFamily.St.Gal Fd) :
    ofSeq p s ∈ K := by
  refine (hK _).2 ?_
  rw [toAbsGaloisRat_ofSeq]
  exact (Subgroup.isClosed_of_isOpen _ (IntermediateField.fixingSubgroup_isOpen Fd)).mem_of_tendsto
    (tendsto_ultralimit s) (.of_forall hs)

theorem norm_eq {p : ℕ} (Fd : DworkFamily.St.Fld) [NumberField Fd] (K : LimitField p)
    (hK : ∀ g, g ∈ K ↔ toAbsoluteGalois p g ∈ DworkFamily.St.Gal Fd) {v : ℕ → QPlace} (hv : (Place.ofSeq p v).IsMoving)
    {fr : ℕ → GQ} (hfr : ∀ m, (v m).IsFrob (fr m)) :
    ∀ᶠ n in (NatHyperfilter : Filter ℕ), Nat.card (𝓞 Fd ⧸ (v n).ideal.under (𝓞 Fd)) = (v n).char ^ (Place.ofSeq p v).resDeg K := by
  set r := (Place.ofSeq p v).resDeg K with hr_def
  have hr : 0 < r := Place.resDeg_pos K _
  have hQ := Place.isFrobQ_ofSeq (p := p) hfr
  obtain ⟨y, hyK, hy⟩ := (Place.Aux.resDeg_dvd_iff hQ K r).1 dvd_rfl
  obtain ⟨s, hs, hsy⟩ := inertia_range hv hy
  have hy' : y = ofSeq p (fr ^ r * s) := by rw [map_mul, map_pow, hsy, mul_inv_cancel_left]
  have hgal := ev_of_mem Fd hK (hy' ▸ hyK)
  have hle : ∀ᶠ n in (NatHyperfilter : Filter ℕ), ∃ f ≤ r, (f ≤ r ∧ 0 < f ∧
      Nat.card (𝓞 Fd ⧸ (v n).ideal.under (𝓞 Fd)) = (v n).char ^ f) := hgal.mono fun n hn => by
    have hn' : fr n ^ r * s n ∈ DworkFamily.St.Gal Fd := hn
    obtain ⟨f, hf0, hf⟩ := resCard Fd (v n)
    have hfle : f ≤ r := by
      have := resCard_le Fd (v n) r hr fun x => by
        have h1 := act_frob_inertia (hfr n) (hs n) r (algebraMap (𝓞 Fd) AlgebraicIntegers₃ x)
        have h2 : (fr n ^ r * s n)⁻¹ • algebraMap (𝓞 Fd) AlgebraicIntegers₃ x = algebraMap (𝓞 Fd) AlgebraicIntegers₃ x :=
          CharactersWithLocalConditions.smul_alg (inv_mem hn') x
        rw [h2] at h1
        have := (v n).ideal.neg_mem h1
        rwa [neg_sub] at this
      rw [hf] at this
      exact (Nat.pow_le_pow_iff_right (v n).char_prime.one_lt).1 this
    exact ⟨f, hfle, hfle, hf0, hf⟩
  obtain ⟨f, hf⟩ := Cheb.ae_bdd (B := r) (P := fun f n => f ≤ r ∧ 0 < f ∧
    Nat.card (𝓞 Fd ⧸ (v n).ideal.under (𝓞 Fd)) = (v n).char ^ f) hle
  have hφ : ∀ n, ∃ φ, CharactersWithLocalConditions.IsFrob Fd (v n).ideal φ := fun n => by
    haveI := (v n).isMaximal
    exact ArtinGaloisProofs.decLayer.frob_ex (F := Fd) (v n).ideal (under_ne_bot Fd (v n))
  choose φ hφ using hφ
  have hYK : ofSeq p (fun n => (φ n)⁻¹) ∈ K := mem_of_all Fd hK fun n => inv_mem (hφ n).1
  have hmem : ((ofSeq p fr) ^ f)⁻¹ * ofSeq p (fun n => (φ n)⁻¹) ∈ (Place.ofSeq p v).I := by
    rw [Place.I_ofSeq, ← map_pow, ← map_inv, ← map_mul]
    refine ofSeq_mem_limSub (hf.mono fun n hn => ?_)
    refine frob_rel (hfr n) f fun x => ?_
    rw [inv_inv, ← hn.2.2]
    exact (hφ n).2 x
  have hdvd : r ∣ f := (Place.Aux.resDeg_dvd_iff hQ K f).2 ⟨_, hYK, hmem⟩
  obtain ⟨n0, hn0⟩ := hf.exists
  have hfr' : f = r := le_antisymm hn0.1 (Nat.le_of_dvd hn0.2.1 hdvd)
  exact hf.mono fun n hn => by rw [← hfr']; exact hn.2.2

end ArtinGaloisProofs.MarkedLimitPrimes
