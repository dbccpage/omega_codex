import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.SubgroupStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteSubtraction

noncomputable section

namespace PadicSections
namespace G

theorem galoisField_pow_prime_pow_eq_self₂ (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n ≠ 0) (y : GaloisField p n) :
    y ^ (p ^ n) = y := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  have h := FiniteField.pow_card y
  rwa [Fintype.card_eq_nat_card, GaloisField.card p n hn] at h

theorem eq_zero_of_frobenius_fixed_of_lt {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [CharP E p] (d : ℕ) (hd : 0 < d)
    (j : ℕ) (hj : j < d) (h : ∀ c : HE.Cl E, c ^ (p ^ d) = c → c ^ (p ^ j) = c) : j = 0 := by
  haveI : CharP (HE.Cl E) p := charP_of_injective_algebraMap (algebraMap E (HE.Cl E)).injective p
  letI : Algebra (ZMod p) (HE.Cl E) := ZMod.algebra _ p
  have hn0 : d ≠ 0 := hd.ne'
  let φ : GaloisField p d →ₐ[ZMod p] HE.Cl E := IsAlgClosed.lift
  have key : ∀ y : GaloisField p d, y ^ (p ^ j) = y ^ (p ^ 0) := by
    intro y
    apply φ.injective
    rw [map_pow, map_pow, pow_zero, pow_one]
    exact h _ (by rw [← map_pow, galoisField_pow_prime_pow_eq_self₂ p d hn0])
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p d)
  have hF : F ^ j = F ^ 0 := by
    ext y
    rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
    exact key y
  have hr := GaloisField.finrank p hn0
  have hi := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p)
    (GaloisField p d)).1 (a₁ := ⟨j, by rw [hr]; exact hj⟩) (a₂ := ⟨0, by rw [hr]; exact hd⟩) hF
  exact Fin.mk.inj_iff.mp hi

theorem constant_field_degree_on_fixingSubgroup (hL : FrobeniusPowerLifts) (hLim : ProfiniteDegreeOfLevels) (hK : AbsoluteGaloisCompact) {p : ℕ} [Fact p.Prime]
    {E : Type} [Field E] [CharP E p] (M : IntermediateField E (HE.Cl E)) (d0 : ℕ)
    (hd : ∀ c : HE.Cl E, (c ∈ M ∧ c ∈ HE.kSet (K := E) p) ↔ c ^ (p ^ d0) = c) (b : ProfiniteInteger)
    (hb : ∀ n : ℕ+, ∃ x : ℕ, (b.1 n).val = (d0 * x) % n) :
    ∃ g ∈ M.fixingSubgroup, HE.CDegIs p g b := by
  refine hLim hK p E M b fun n => ?_
  obtain ⟨x, hx⟩ := hb n
  refine hL p E M (n : ℕ) (b.1 n).val n.2 fun c hcM hcn => ?_
  have h0 : c ^ (p ^ d0) = c := (hd c).mp ⟨hcM, n, n.2, hcn⟩
  rw [hx, ← pow_pow_eq_pow_pow_mod₃ hcn, pow_pow_mul_eq_self₃ h0]

theorem degreesMultiplesDense_of_parts (hC : ConstantsAreFrobeniusRoots) (hL : FrobeniusPowerLifts) (hLim : ProfiniteDegreeOfLevels) (hN : KrullNhdsContainsCoset)
    (hK : AbsoluteGaloisCompact) (hF : ConstantDegreeExists) : DegreesMultiplesDense := by
  intro p l _ hl hpl ka K _ _ _ _ _ hFF D hR io ch hKo m t ht htk e1 he1
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := hR.2.1
  have hfin : FiniteDimensional K (D.Km m) := (h8 m).1
  obtain ⟨d0, hd0, hd⟩ := hC p ka K hFF (D.Km m) hfin
  obtain ⟨n0, rfl⟩ : ∃ n0 : ℕ+, (n0 : ℕ) = d0 := ⟨⟨d0, hd0⟩, rfl⟩
  have part3 : ∀ g : HE.GK K, g ∈ (D.Km m).fixingSubgroup →
      ∃ a : ProfiniteInteger, HE.CDegIs p g (ProfiniteInteger.mul (ProfiniteInteger.ofNat (n0 : ℕ)) a) := by
    intro g hg
    obtain ⟨dg, hdg, -⟩ := hF p K
    have hb0 : (dg g).1 n0 = 0 := by
      have hj := eq_zero_of_frobenius_fixed_of_lt (E := K) (n0 : ℕ) hd0 ((dg g).1 n0).val (ZMod.val_lt _)
        (fun c hc => by
          have hcM : c ∈ D.Km m := ((hd c).mpr hc).1
          have h1 := hdg g n0 c ⟨n0, n0.2, hc⟩ hc
          rw [← h1]
          exact hg ⟨c, hcM⟩)
      exact (ZMod.val_eq_zero _).mp hj
    obtain ⟨a, ha⟩ := profiniteInteger_exists_mul_of_eq_zero _ n0 hd0 hb0
    exact ⟨a, ha ▸ hdg g⟩
  have part2 : ∀ a : ProfiniteInteger, ∃ g ∈ (D.Km m).fixingSubgroup,
      HE.CDegIs p g (ProfiniteInteger.mul (ProfiniteInteger.ofNat (n0 : ℕ)) a) := fun a =>
    constant_field_degree_on_fixingSubgroup hL hLim hK (D.Km m) (n0 : ℕ) hd _ fun n => ⟨(a.1 n).val, by
      show (((n0 : ℕ) : ZMod n) * a.1 n).val = _
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]⟩
  refine ⟨(n0 : ℕ), hd0, ?_, ?_, ?_, ?_⟩
  · obtain ⟨g, hg, hdeg⟩ := constant_field_degree_on_fixingSubgroup hL hLim hK (D.Km m) (n0 : ℕ) hd (ProfiniteInteger.ofNat (n0 : ℕ)) fun n =>
      ⟨1, by
        show (((n0 : ℕ) : ZMod n)).val = _
        rw [ZMod.val_natCast, mul_one]⟩
    exact ⟨⟨g, hg⟩, hdeg⟩
  · intro a
    obtain ⟨g, hg, hdeg⟩ := part2 a
    exact ⟨⟨g, hg⟩, hdeg⟩
  · intro g
    exact part3 g g.2
  · rw [dense_iff_inter_open]
    rintro U hU ⟨g, hgU⟩
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨L, hLf, hML, hLV⟩ := hN K (D.Km m) hfin (g : HE.GK K) V hV hgU
    obtain ⟨d1, hd1, hdL⟩ := hC p ka K hFF L hLf
    obtain ⟨n1, rfl⟩ : ∃ n1 : ℕ+, (n1 : ℕ) = d1 := ⟨⟨d1, hd1⟩, rfl⟩
    obtain ⟨a, ha⟩ := part3 g g.2
    set b := ProfiniteInteger.mul (ProfiniteInteger.ofNat (n0 : ℕ)) a with hbdef
    set k := (b.1 n1).val + (n1 : ℕ) with hk
    have hδ : (natSubProfinite k b).1 n1 = 0 := by
      show ((k : ℕ) : ZMod (n1 : ℕ)) - b.1 n1 = 0
      rw [hk, Nat.cast_add, ZMod.natCast_zmod_val]
      simp
    obtain ⟨a', ha'⟩ := profiniteInteger_exists_mul_of_eq_zero _ n1 hd1 hδ
    obtain ⟨h, hhL, hhdeg⟩ := constant_field_degree_on_fixingSubgroup hL hLim hK L (n1 : ℕ) hdL (natSubProfinite k b) (by
      rw [ha']
      exact fun n => ⟨(a'.1 n).val, by
        show (((n1 : ℕ) : ZMod n) * a'.1 n).val = _
        rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]⟩)
    have hhM : h ∈ (D.Km m).fixingSubgroup := IntermediateField.fixingSubgroup_le hML hhL
    refine ⟨⟨(g : HE.GK K) * h, mul_mem g.2 hhM⟩, hLV h hhL, k, by omega, ?_⟩
    have := constantDegree_mul ha hhdeg
    rw [add_natSubProfinite] at this
    exact this

end G
end PadicSections

end
