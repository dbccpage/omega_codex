import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerTowerLayer.ResidueField
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerTowerLayer.Fields
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerTowerLayer.TiltRoots
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerTowerLayer.PowerRootsFixed
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
open scoped IntermediateField
variable {p : ℕ} [Fact p.Prime]

theorem isOpen_eval (y : PadicAlgCl p) (P : PadicAlgCl p → Prop) : IsOpen {h : PadicAbsoluteGaloisGroup₂ p | P (h y)} := by
  have hfd : FiniteDimensional ℚ_[p] (ℚ_[p]⟮y⟯) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  have hU := IntermediateField.fixingSubgroup_isOpen (ℚ_[p]⟮y⟯)
  rw [isOpen_iff_mem_nhds]
  intro h hh
  have hopen : IsOpen {k : PadicAbsoluteGaloisGroup₂ p | h⁻¹ * k ∈ (ℚ_[p]⟮y⟯).fixingSubgroup} :=
    hU.preimage (continuous_const_mul h⁻¹)
  refine Filter.mem_of_superset (hopen.mem_nhds (by simp)) ?_
  intro k hk
  have hk' : (h⁻¹ * k) y = y :=
    ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hk) y (IntermediateField.mem_adjoin_simple_self _ y)
  have e : k y = h y := by
    have : k = h * (h⁻¹ * k) := (mul_inv_cancel_left h k).symm
    rw [this, AlgEquiv.mul_apply, hk']
  show P (k y)
  rw [e]; exact hh

theorem isClosed_forall (S : Set (PadicAlgCl p)) (P : PadicAlgCl p → PadicAlgCl p → Prop) :
    IsClosed {h : PadicAbsoluteGaloisGroup₂ p | ∀ y ∈ S, P y (h y)} := by
  have e : {h : PadicAbsoluteGaloisGroup₂ p | ∀ y ∈ S, P y (h y)} = ⋂ y ∈ S, {h : PadicAbsoluteGaloisGroup₂ p | P y (h y)} := by ext; simp
  rw [e]
  refine isClosed_biInter fun y _ => ?_
  rw [← isOpen_compl_iff, Set.compl_ofPred]
  exact isOpen_eval y (fun z => ¬ P y z)

theorem hasDeg_pow {g : PadicAbsoluteGaloisGroup₂ p} (hg : HasDeg g 0) (j : ℕ) : HasDeg (g ^ j) 0 := by
  induction j with
  | zero => exact hasDeg_one
  | succ j ih => rw [pow_succ]; exact hasDeg_mul ih hg

theorem pow_fix {g : PadicAbsoluteGaloisGroup₂ p} {y : PadicAlgCl p} (hg : g y = y) (j : ℕ) : (g ^ j) y = y := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hg]

theorem tameFix (L : PField p) (hmu : ∀ s ∈ L.fixingSubgroup, (p : ℤ_[p]) ∣ epsL s - 1) (x : PadicHodge.Fl p)
    (hx : ∃ π ∈ L, ((PreTilt.untilt x : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p]))
    (N : ℕ) (hN : 1 ≤ N) (c : PadicAlgCl p) (hc : c ^ (p ^ N - 1) = (p : PadicAlgCl p))
    (h₀ : PadicAbsoluteGaloisGroup₂ p) (hh₀ : h₀ ∈ L.fixingSubgroup) (hd₀ : HasDeg h₀ 0) (hm₀ : h₀ c ≠ c) :
    ∃ h ∈ InertiaStabilizer L x, h c ≠ c := by
  obtain ⟨π, hπL, hπ⟩ := hx
  obtain ⟨r, hr0, hrs, hcrit⟩ := tiltRoots x π hπ
  have hpp : 1 < p := (Fact.out : p.Prime).one_lt
  have hQ : 1 ≤ p ^ N := Nat.one_le_pow _ _ (by omega)
  set m := p ^ N - 1 with hmdef
  have hm : ¬ p ∣ m := by
    intro hd
    have h1 : p ∣ p ^ N := dvd_pow_self p (by omega)
    have : p ∣ p ^ N - m := Nat.dvd_sub h1 hd
    rw [hmdef, Nat.sub_sub_self hQ] at this
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 this)
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hm0 : m ≠ 0 := by rintro h0; exact hm (h0 ▸ dvd_zero p)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hm0] at hc
    exact hp0 hc.symm
  set ζ := h₀ c / c with hζdef
  have hζc : ζ * c = h₀ c := div_mul_cancel₀ _ hc0
  have hh₀p : h₀ (p : PadicAlgCl p) = p := map_natCast h₀ p
  have hζm : ζ ^ m = 1 := by
    rw [hζdef, div_pow, ← map_pow, hc, hh₀p, div_self hp0]
  have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow hm0 hζm
  have hh₀ζ : h₀ ζ = ζ := by
    refine rootOfUnity_eq_of_red_eq hm ?_ hζm (red_inertia hd₀ hζ1.le)
    rw [← map_pow, hζm, map_one]
  have hpowc : ∀ k : ℕ, (h₀ ^ k) c = ζ ^ k * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hh₀ζ, ← hζc]; ring
  have hζQ : ζ ^ p ^ N = ζ := by
    rw [show p ^ N = m + 1 from (Nat.sub_add_cancel hQ).symm, pow_succ, hζm, one_mul]
  have hζQj : ∀ j : ℕ, ζ ^ (p ^ N) ^ j = ζ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, hζQ]
  let t : ℕ → Set (PadicAbsoluteGaloisGroup₂ p) := fun n =>
    {h | ∀ y ∈ (L : Set (PadicAlgCl p)), h y = y} ∩ {h | ∀ y ∈ {y : PadicAlgCl p | ‖y‖ ≤ 1}, ‖h y - y‖ < 1} ∩
      {h | ∀ y ∈ ({c} : Set (PadicAlgCl p)), h y = h₀ c} ∩ {h | ∀ y ∈ r '' Set.Iic n, h y = y}
  have htc : ∀ n, IsClosed (t n) := fun n =>
    (((isClosed_forall _ fun y z => z = y).inter (isClosed_forall _ fun y z => ‖z - y‖ < 1)).inter
      (isClosed_forall _ fun _ z => z = h₀ c)).inter (isClosed_forall _ fun y z => z = y)
  have htd : ∀ n, t (n + 1) ⊆ t n := by
    intro n h hh
    refine ⟨hh.1, fun y hy => hh.2 y ?_⟩
    obtain ⟨k, hk, rfl⟩ := hy
    exact ⟨k, Set.mem_Iic.2 ((Set.mem_Iic.1 hk).trans (Nat.le_succ n)), rfl⟩
  have htn : ∀ n, (t n).Nonempty := by
    intro n
    refine ⟨h₀ ^ p ^ (N * (2 * n)), ⟨⟨fun y hy => ?_, fun y hy => ?_⟩, fun y hy => ?_⟩, fun y hy => ?_⟩
    · exact pow_fix ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hh₀ y hy) _
    · simpa using hasDeg_pow hd₀ (p ^ (N * (2 * n))) y hy
    · rw [Set.mem_singleton_iff.1 hy, hpowc, pow_mul, hζQj, hζc]
    · obtain ⟨k, hk, rfl⟩ := hy
      have hk' : 2 * k ≤ N * (2 * n) := by
        have := Set.mem_Iic.1 hk
        nlinarith
      have e : p ^ (N * (2 * n)) = p ^ (2 * k) * p ^ (N * (2 * n) - 2 * k) := by
        rw [← pow_add, Nat.add_sub_cancel' hk']
      rw [e, pow_mul]
      exact pow_fix (powFix L hmu r (hr0 ▸ hπL) hrs h₀ hh₀ k) _
  obtain ⟨h, hh⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    (htc 0).isCompact htc
  have hall := Set.mem_iInter.1 hh
  obtain ⟨⟨⟨hL, hD⟩, hC⟩, _⟩ := hall 0
  refine ⟨h, ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 hL, fun y hy => by simpa using hD y hy,
    hcrit h fun n => (hall n).2 (r n) ⟨n, Set.mem_Iic.2 le_rfl, rfl⟩⟩, ?_⟩
  rw [hC c rfl]; exact hm₀

end ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
