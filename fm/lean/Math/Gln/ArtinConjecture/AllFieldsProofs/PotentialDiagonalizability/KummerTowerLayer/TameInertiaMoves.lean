import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.KummerClasses
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

theorem tameMove (L : PField p) [FiniteDimensional ℚ_[p] L] (m : ℕ) (hm : Module.finrank ℚ_[p] L < m)
    (c : PadicAlgCl p) (hc : c ^ m = (p : PadicAlgCl p)) :
    ∃ h ∈ L.fixingSubgroup, HasDeg h 0 ∧ h c ≠ c := by
  classical
  by_contra hcon
  push Not at hcon
  have hnorm : ∀ (g : PadicAbsoluteGaloisGroup₂ p) (x : PadicAlgCl p), ‖g x‖ = ‖x‖ := fun g x => ComplementsTheory.InducedEmbeddings.B.norm_gal g x
  have hpne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdeg : ∀ g : PadicAbsoluteGaloisGroup₂ p, HasDeg g 0 ↔ ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖g x - x‖ < 1 := by
    intro g; unfold HasDeg; simp only [pow_zero, pow_one]
  have hinv : ∀ (g : PadicAbsoluteGaloisGroup₂ p) (x : PadicAlgCl p), g (g⁻¹ x) = x := by
    intro g x; rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  let I : Subgroup (PadicAbsoluteGaloisGroup₂ p) :=
    { carrier := {g | HasDeg g 0}
      one_mem' := by
        show HasDeg 1 0
        rw [hdeg]; intro x _; simp
      mul_mem' := by
        intro a b ha hb
        have ha' : HasDeg a 0 := ha
        have hb' : HasDeg b 0 := hb
        show HasDeg (a * b) 0
        rw [hdeg] at ha' hb' ⊢
        intro x hx
        rw [AlgEquiv.mul_apply]
        have h1 := ha' (b x) (by rw [hnorm]; exact hx)
        have h2 := hb' x hx
        calc ‖a (b x) - x‖ = ‖(a (b x) - b x) + (b x - x)‖ := by ring_nf
          _ ≤ max ‖a (b x) - b x‖ ‖b x - x‖ := IsUltrametricDist.norm_add_le_max _ _
          _ < 1 := max_lt h1 h2
      inv_mem' := by
        intro a ha
        have ha' : HasDeg a 0 := ha
        show HasDeg a⁻¹ 0
        rw [hdeg] at ha' ⊢
        intro x hx
        have h1 := ha' (a⁻¹ x) (by rw [← hnorm a, hinv]; exact hx)
        rw [hinv] at h1
        rw [norm_sub_rev]; exact h1 }
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm
  have hsmul : ∀ (h : I) (z : PadicAlgCl p), h • z = (h : PadicAbsoluteGaloisGroup₂ p) z := fun h z => rfl
  have horb : ∀ z ∈ MulAction.orbit I c, ∃ h : I, (h : PadicAbsoluteGaloisGroup₂ p) c = z := by
    rintro z ⟨h, rfl⟩; exact ⟨h, (hsmul h c).symm⟩
  have horb_root : ∀ z ∈ MulAction.orbit I c, z ^ m = (p : PadicAlgCl p) := by
    intro z hz
    obtain ⟨h, rfl⟩ := horb z hz
    rw [← map_pow, hc, map_natCast]
  have hfin : (MulAction.orbit I c).Finite := by
    apply Set.Finite.subset (Polynomial.nthRoots m (p : PadicAlgCl p)).toFinset.finite_toSet
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hm0]
    exact horb_root z hz
  have hstab : (L.fixingSubgroup).subgroupOf I ≤ MulAction.stabilizer I c := by
    intro h hh
    rw [Subgroup.mem_subgroupOf] at hh
    rw [MulAction.mem_stabilizer_iff, hsmul]
    exact hcon h hh h.2
  have hidx : L.fixingSubgroup.index = Module.finrank ℚ_[p] L :=
    (IntermediateField.finrank_eq_fixingSubgroup_index (PadicAlgCl p) L).symm
  have hfr : 0 < Module.finrank ℚ_[p] L := Module.finrank_pos
  have hrel : L.fixingSubgroup.relIndex I ≤ L.fixingSubgroup.index := by
    rw [← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top (by rw [Subgroup.relIndex_top_right, hidx]; exact hfr.ne')
  have hrel0 : ((L.fixingSubgroup).subgroupOf I).index ≠ 0 := by
    have : L.fixingSubgroup.FiniteIndex := ⟨by rw [hidx]; exact hfr.ne'⟩
    exact Subgroup.FiniteIndex.index_ne_zero
  have hcard : (MulAction.orbit I c).ncard ≤ Module.finrank ℚ_[p] L := by
    rw [← MulAction.index_stabilizer]
    calc (MulAction.stabilizer I c).index ≤ ((L.fixingSubgroup).subgroupOf I).index :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hrel0) (Subgroup.index_dvd_of_le hstab)
      _ = L.fixingSubgroup.relIndex I := rfl
      _ ≤ L.fixingSubgroup.index := hrel
      _ = Module.finrank ℚ_[p] L := hidx
  have hpos : 0 < (MulAction.orbit I c).ncard :=
    (Set.ncard_pos hfin).mpr ⟨c, MulAction.mem_orbit_self c⟩
  set O := hfin.toFinset with hO
  have hmemO : ∀ z, z ∈ O ↔ z ∈ MulAction.orbit I c := fun z => Set.Finite.mem_toFinset hfin
  have hOcard : O.card = (MulAction.orbit I c).ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
  set y : PadicAlgCl p := ∏ z ∈ O, z with hy
  have hy0 : y ≠ 0 := by
    rw [hy, Finset.prod_ne_zero_iff]
    intro z hz h0
    have := horb_root z ((hmemO z).mp hz)
    rw [h0, zero_pow hm0.ne'] at this
    exact hpne this.symm
  have hynorm : ‖y‖ = ‖c‖ ^ O.card := by
    rw [hy, norm_prod, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro z hz
    obtain ⟨h, rfl⟩ := horb z ((hmemO z).mp hz)
    exact hnorm _ _
  have hyfix : ∀ g : PadicHodge.Γ p, PadicHodge.Deg g 0 0 → g y = y := by
    intro g hg
    have hgI : g ∈ I := by
      show HasDeg g 0
      rw [hdeg]; intro x hx
      have := hg x hx
      simpa only [pow_zero, pow_one] using this
    let gI : I := ⟨g, hgI⟩
    rw [hy, map_prod]
    apply Finset.prod_nbij' (fun z => g z) (fun z => g⁻¹ z)
    · intro z hz
      rw [hmemO] at hz ⊢
      obtain ⟨h, rfl⟩ := horb z hz
      exact ⟨gI * h, by show (gI * h) • c = _; rw [hsmul]; rfl⟩
    · intro z hz
      rw [hmemO] at hz ⊢
      obtain ⟨h, rfl⟩ := horb z hz
      exact ⟨gI⁻¹ * h, by show (gI⁻¹ * h) • c = _; rw [hsmul]; rfl⟩
    · intro z _
      show g⁻¹ (g z) = z
      rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    · intro z _
      exact hinv g z
    · intro z _; rfl
  obtain ⟨k, hk⟩ := TotallyRealModularity.FontaineLaffaille.w.fix_norm hy0 hyfix
  have hpn0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.mpr hpne
  have hpn1 : ‖(p : PadicAlgCl p)‖ ≠ 1 := (ComplementsTheory.InducedEmbeddings.B.norm_p (p := p)).ne
  have hcm : ‖c‖ ^ m = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hc]
  have heq : ‖(p : PadicAlgCl p)‖ ^ ((O.card : ℕ) : ℤ) = ‖(p : PadicAlgCl p)‖ ^ (k * (m : ℤ)) := by
    rw [zpow_natCast, zpow_mul, ← hk, hynorm, zpow_natCast, ← hcm, ← pow_mul, ← pow_mul, mul_comm]
  have hint : ((O.card : ℕ) : ℤ) = k * (m : ℤ) := zpow_right_injective₀ hpn0 hpn1 heq
  rw [hOcard] at hint
  have h1 : (0 : ℤ) < ((MulAction.orbit I c).ncard : ℤ) := by exact_mod_cast hpos
  have h2 : ((MulAction.orbit I c).ncard : ℤ) < (m : ℤ) := by exact_mod_cast lt_of_le_of_lt hcard hm
  rcases le_or_gt k 0 with hk0 | hk0
  · nlinarith
  · nlinarith

end ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
