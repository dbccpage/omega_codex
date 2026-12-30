import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.JacobianStatement
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.FiniteGroupAvoidance
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part07
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.Squeeze

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem section_add_lattice_eq_zero_iff (hS0c : S0c) {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) (hcl : IsAlgClosedFiniteTrdeg (k0 k k Ω))
    {n : ℕ} (hn : 2 ≤ n) {f : T.M → Ω} (hf : f ∈ T.Sec (k0 k k Ω) n 0) (X y : T.M) (hy : y ∈ T.Λ) :
    f (X + y) = 0 ↔ f X = 0 := by
  have hfx := PadicSections.G.Squeeze₂.thetaVariety_fx_zero T (k0 k k Ω)
  have e := ((hS0c p k k Ω hp hU h T hT (k0 k k Ω) hcl).1 n 0 0 f hn hfx hfx hf).2.2.2 X y hy
  have hc : T.cx y ≠ 0 := by unfold ThetaVarietyData.cx; rw [dif_pos hy]; exact Units.ne_zero _
  have hχ : T.χx y (n • X + 0) ≠ 0 := by
    unfold ThetaVarietyData.χx; rw [dif_pos hy]; unfold ThetaVarietyData.χv; exact Units.ne_zero _
  rw [e]
  constructor
  · intro h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 (mul_ne_zero (pow_ne_zero _ hc) hχ)
    · exact h1
  · intro h0; rw [h0, mul_zero]


theorem largeOrderPointsAvoidZeros_of (hCzJ : CzJ) (hCn : ThetaFunctionFifthStatement) (hS0c : S0c) (hC0 : C0) : LargeOrderPointsAvoidZeros := by
  intro p l _ k Ω _ _ _ hp hlp hU C hC T Φ d η iJ hJd hT n f hf hn hf0
  have hl : l.Prime := Fact.out
  have hl2 : 2 ≤ l := hl.two_le
  have hcl : IsAlgClosedFiniteTrdeg (k0 k k Ω) := (hC0 p k k Ω hp hU).1
  have hJ : C.IsJacobianOf (k0 k k Ω) T := ⟨Φ, d, η, iJ, hJd⟩
  obtain ⟨c, hc⟩ := hCzJ p k k Ω hp hU C hC T hJ hT n hn
  have hg : 1 ≤ C.g := hC.1.2.2.1
  refine ⟨n + c + 2, fun i hi => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, j = l ^ i := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = j ^ 2 := ⟨_, rfl⟩
  have hml : m = l ^ (2 * i) := by rw [hm, hj, ← pow_mul, mul_comm]
  have hpl : ¬ p ∣ l := fun h => hlp ((Nat.prime_dvd_prime_iff_eq hp hl).mp h).symm
  have hpj : ¬ p ∣ j := fun h => hpl (hp.dvd_of_dvd_pow (hj ▸ h))
  have hpm : ¬ p ∣ m := fun h => hpl (hp.dvd_of_dvd_pow (hml ▸ h))
  have norms_le_uniformBound : 2 * i < m := by
    rw [hml]
    calc 2 * i < 2 ^ (2 * i) := Nat.lt_two_pow_self
      _ ≤ l ^ (2 * i) := Nat.pow_le_pow_left hl2 _
  have hn2 : n + 2 ≤ j ^ 2 := by omega
  have hmc : 2 * c < m := by omega
  set q := l ^ (2 * i - 1) with hq
  have hmq : m = l * q := by rw [hml, hq, ← pow_succ']; congr 1; omega
  have hpq : ¬ p ∣ q := fun h => hpl (hp.dvd_of_dvd_pow h)
  have hcardG : Nat.card (T.TorsionQuotient m) = m ^ (2 * C.g) := hCn p k k Ω hp hU C.g T hT m hpm
  haveI : Finite (T.TorsionQuotient m) := Nat.finite_of_card_ne_zero (by rw [hcardG]; exact pow_ne_zero _ (by omega))
  have hcardQ : Nat.card (T.TorsionQuotient q) = q ^ (2 * C.g) := hCn p k k Ω hp hU C.g T hT q hpq
  haveI : Finite (T.TorsionQuotient q) := Nat.finite_of_card_ne_zero (by rw [hcardQ]; exact pow_ne_zero _ (by rw [hq]; exact pow_ne_zero _ hl.ne_zero))
  have hmk0 : ∀ (N : ℕ) (x : T.TorsionQuotient m), N • x = 0 ↔ N • ((Quotient.out x : T.TorsionPreimageSubgroup m) : T.M) ∈ T.Λ := by
    intro N x
    conv_lhs => rw [← Quotient.out_eq x]
    change N • (QuotientAddGroup.mk (Quotient.out x) : T.TorsionQuotient m) = 0 ↔ _
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      AddSubgroup.coe_nsmul]
  have htor : ∀ x : T.TorsionQuotient m, m • x = 0 := fun x => (hmk0 m x).mpr (Quotient.out x).2
  set Z : Set (T.TorsionQuotient m) := {x | f ((Quotient.out x : T.TorsionPreimageSubgroup m) : T.M) = 0} with hZ
  have hZc : Z.ncard * m ^ 2 ≤ c * m ^ (2 * C.g) := by
    have := hc j 0 f hf (PadicSections.G.Squeeze₂.thetaVariety_fx_zero T _) hf0 hpj hn2
    rw [← hm] at this
    have e1 : j ^ 4 = m ^ 2 := by rw [hm, ← pow_mul]
    have e2 : j ^ (4 * C.g) = m ^ (2 * C.g) := by rw [hm, ← pow_mul]; congr 1; ring
    rw [e1, e2] at this
    exact this
  have hsmall : {x : T.TorsionQuotient m | q • x = 0}.ncard ≤ q ^ (2 * C.g) := by
    let F : T.TorsionQuotient m → T.TorsionQuotient q := fun x =>
      if h : q • ((Quotient.out x : T.TorsionPreimageSubgroup m) : T.M) ∈ T.Λ then
        (QuotientAddGroup.mk (⟨((Quotient.out x : T.TorsionPreimageSubgroup m) : T.M), h⟩ : T.TorsionPreimageSubgroup q) : T.TorsionQuotient q) else 0
    have hinj : Set.InjOn F {x : T.TorsionQuotient m | q • x = 0} := by
      intro x hx y hy hxy
      have hx' := (hmk0 q x).mp hx
      have hy' := (hmk0 q y).mp hy
      simp only [F, dif_pos hx', dif_pos hy'] at hxy
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hxy
      rw [← QuotientAddGroup.out_eq' x, ← QuotientAddGroup.out_eq' y, QuotientAddGroup.eq,
        AddSubgroup.mem_addSubgroupOf]
      simpa using hxy
    calc {x : T.TorsionQuotient m | q • x = 0}.ncard ≤ (Set.univ : Set (T.TorsionQuotient q)).ncard :=
          Set.ncard_le_ncard_of_injOn F (fun _ _ => Set.mem_univ _) hinj (Set.toFinite _)
      _ = Nat.card (T.TorsionQuotient q) := Set.ncard_univ _
      _ = q ^ (2 * C.g) := hcardQ
  obtain ⟨x, hqx, hgood⟩ := exists_nsmul_ne_zero_and_multiples_notMem l q m C.g c (2 * i) hl hg hmq hml hcardG htor Z hZc hsmall hmc
  set τ₀ : T.M := ((Quotient.out x : T.TorsionPreimageSubgroup m) : T.M) with hτ₀
  have hclN : ∀ N : ℕ, N • ZarhinThetaJacobians.cl T τ₀ = 0 ↔ N • τ₀ ∈ T.Λ := fun N => by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  have hτm : m • τ₀ ∈ T.Λ := (Quotient.out x).2
  refine ⟨τ₀, ?_, ?_⟩
  · have hdvd : addOrderOf (ZarhinThetaJacobians.cl T τ₀) ∣ l ^ (2 * i) := by
      rw [← hml]; exact addOrderOf_dvd_of_nsmul_eq_zero ((hclN m).mpr hτm)
    obtain ⟨k', hk', hk'eq⟩ := (Nat.dvd_prime_pow hl).mp hdvd
    rw [hk'eq]
    have : k' = 2 * i := by
      by_contra hne
      have hle : k' ≤ 2 * i - 1 := by omega
      have h1 : addOrderOf (ZarhinThetaJacobians.cl T τ₀) ∣ q := by rw [hk'eq, hq]; exact pow_dvd_pow l hle
      have h2 := (hclN q).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mp h1)
      exact hqx ((hmk0 q x).mpr h2)
    rw [this]
  · intro a ha hfa0
    have hm0 : (0 : ℤ) < m := by exact_mod_cast (show 0 < m by omega)
    have hr0 : 0 ≤ a % m := Int.emod_nonneg a (ne_of_gt hm0)
    have hrm : a % m < m := Int.emod_lt_of_pos a hm0
    obtain ⟨r, hrr⟩ : ∃ r : ℕ, (r : ℤ) = a % m := ⟨(a % m).toNat, Int.toNat_of_nonneg hr0⟩
    have hrlt : r < m := by omega
    have hlr : ¬ l ∣ r := by
      intro h
      apply ha
      have h1 : (l : ℤ) ∣ (r : ℤ) := Int.natCast_dvd_natCast.mpr h
      have h2 : (l : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr ⟨q, hmq⟩
      rw [← Int.mul_ediv_add_emod a m, ← hrr]
      exact dvd_add (dvd_mul_of_dvd_left h2 _) h1
    have hdecomp : a • τ₀ = r • τ₀ + (a / m) • (m • τ₀) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod a m]
      rw [add_smul, ← hrr, natCast_zsmul, mul_comm, mul_smul, natCast_zsmul, add_comm]
    have hyΛ : (a / m) • (m • τ₀) ∈ T.Λ := AddSubgroup.zsmul_mem _ hτm _
    rw [hdecomp, section_add_lattice_eq_zero_iff hS0c hp hU hT hcl hn hf _ _ hyΛ] at hfa0
    apply hgood r hrlt hlr
    show f ((Quotient.out (r • x) : T.TorsionPreimageSubgroup m) : T.M) = 0
    have hdiff : ((Quotient.out (r • x) : T.TorsionPreimageSubgroup m) : T.M) - r • τ₀ ∈ T.Λ := by
      have e : (QuotientAddGroup.mk (r • Quotient.out x) : T.TorsionQuotient m) =
          QuotientAddGroup.mk (Quotient.out (r • x)) := by
        rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq']
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at e
      have e2 : ((-(r • Quotient.out x) + Quotient.out (r • x) : T.TorsionPreimageSubgroup m) : T.M) =
          ((Quotient.out (r • x) : T.TorsionPreimageSubgroup m) : T.M) - r • τ₀ := by
        simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_nsmul, hτ₀]; abel
      rwa [e2] at e
    have hrep : ((Quotient.out (r • x) : T.TorsionPreimageSubgroup m) : T.M) =
        r • τ₀ + (((Quotient.out (r • x) : T.TorsionPreimageSubgroup m) : T.M) - r • τ₀) := by abel
    rw [hrep, section_add_lattice_eq_zero_iff hS0c hp hU hT hcl hn hf _ _ hdiff]
    exact hfa0

end PadicSections.G.Mv
