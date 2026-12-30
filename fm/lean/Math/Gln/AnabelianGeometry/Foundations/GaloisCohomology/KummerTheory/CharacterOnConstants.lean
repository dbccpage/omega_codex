import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.KummerField

noncomputable section

namespace PadicSections
namespace G
namespace KummerConstantField

open HE LFunctionModPrime KummerReductionSourceData

variable {K : Type} [Field K] {p : ℕ} {kk : Type} [Field kk]

theorem mem_kO_iff_mem_kSet (x : Cl K) : x ∈ kO (Cl K) p ↔ x ∈ kSet (K := K) p := Iff.rfl

theorem memO (hp : p.Prime) [CharP (Cl K) p] (x : ClosureConstantField (K := K) p) :
    (x : Cl K) ∈ kO (Cl K) p := by
  have h := (mem_closureConstantField_iff hp (x : Cl K)).1 x.2
  exact h

theorem isConstantsRingBijection_map_zero (hp : p.Prime) {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep) :
    ep 0 = 0 := by
  have h0 : (0 : Cl K) ∈ kO (Cl K) p := ⟨1, le_rfl, by rw [pow_one, zero_pow hp.ne_zero]⟩
  have := (hE.2.2 0 h0 0 h0).1
  rw [add_zero] at this
  exact (left_eq_add.1 this)

def constantFieldRingHom (hp : p.Prime) [CharP (Cl K) p] {ep : Cl K → AlgebraicClosure kk}
    (hE : IsConstantsRingBijection p kk (Cl K) ep) : ClosureConstantField (K := K) p →+* AlgebraicClosure kk where
  toFun x := ep x
  map_one' := hE.2.1
  map_mul' x y := (hE.2.2 x (memO hp x) y (memO hp y)).2
  map_zero' := isConstantsRingBijection_map_zero hp hE
  map_add' x y := (hE.2.2 x (memO hp x) y (memO hp y)).1

theorem constantFieldRingHom_bijective (hp : p.Prime) [CharP (Cl K) p] {ep : Cl K → AlgebraicClosure kk}
    (hE : IsConstantsRingBijection p kk (Cl K) ep) : Function.Bijective (constantFieldRingHom hp hE) := by
  constructor
  · intro x y h
    exact Subtype.ext (hE.1.injOn (memO hp x) (memO hp y) h)
  · intro z
    obtain ⟨x, hx, hxz⟩ := hE.1.surjOn (Set.mem_univ z)
    exact ⟨⟨x, (mem_closureConstantField_iff hp x).2 hx⟩, hxz⟩

def epR (hp : p.Prime) [CharP (Cl K) p] {ep : Cl K → AlgebraicClosure kk}
    (hE : IsConstantsRingBijection p kk (Cl K) ep) : ClosureConstantField (K := K) p ≃+* AlgebraicClosure kk :=
  RingEquiv.ofBijective (constantFieldRingHom hp hE) (constantFieldRingHom_bijective hp hE)

theorem epR_apply (hp : p.Prime) [CharP (Cl K) p] {ep : Cl K → AlgebraicClosure kk}
    (hE : IsConstantsRingBijection p kk (Cl K) ep) (x : ClosureConstantField (K := K) p) : epR hp hE x = ep x := rfl

theorem isConstantsRingBijection_map_mul (hp : p.Prime) [CharP (Cl K) p] {ep : Cl K → AlgebraicClosure kk}
    (hE : IsConstantsRingBijection p kk (Cl K) ep) {x y : Cl K} (hx : x ∈ kSet (K := K) p)
    (hy : y ∈ kSet (K := K) p) : ep (x * y) = ep x * ep y :=
  (hE.2.2 x hx y hy).2

theorem isConstantsRingBijection_map_pow (hp : p.Prime) [CharP (Cl K) p] {ep : Cl K → AlgebraicClosure kk}
    (hE : IsConstantsRingBijection p kk (Cl K) ep) {x : Cl K} (hx : x ∈ kSet (K := K) p) (n : ℕ) :
    ep (x ^ n) = ep x ^ n := by
  have := map_pow (epR hp hE) ⟨x, (mem_closureConstantField_iff hp x).2 hx⟩ n
  simpa [epR_apply] using this

theorem teichmullerMapData_map_one [Fact p.Prime] (om : TeichmullerMapData kk p) : om.om 1 = 1 := by
  have h1 := om.mul 1 1
  rw [mul_one] at h1
  obtain ⟨n, hn, hr⟩ := om.root 1 one_ne_zero
  have h0 : om.om 1 ≠ 0 := by
    intro h; rw [h, zero_pow] at hr
    · exact zero_ne_one hr
    · have : 2 ≤ p ^ n := le_trans (Fact.out : p.Prime).two_le
        (Nat.le_self_pow (by omega) p)
      omega
  have := mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm)
  exact this

theorem ioT_mul [Fact p.Prime] {om : TeichmullerMapData kk p} {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) {x y : PadicAlgCl p}
    (hx : x ∈ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q)) (hy : y ∈ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q)) :
    ioT io (x * y) = ioT io x * ioT io y := by
  unfold ioT
  rw [dif_pos (Subring.mul_mem _ hx hy), dif_pos hx, dif_pos hy, ← map_mul]
  rfl

theorem ioT_one [Fact p.Prime] {om : TeichmullerMapData kk p} {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) : ioT io 1 = 1 := by
  unfold ioT
  rw [dif_pos (Subring.one_mem _), ← map_one io]
  rfl

theorem teichmullerMapData_map_mem [Fact p.Prime] [CharP (Cl K) p] (om : TeichmullerMapData kk p) {Q : ℕ}
    {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep) {c : Cl K}
    (hc : c ∈ kSet (K := K) p) (hcQ : c ^ Q = c) :
    om.om (ep c) ∈ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) := by
  refine Subring.subset_closure ⟨ep c, ?_, rfl⟩
  show ep c ^ Q = ep c
  rw [← isConstantsRingBijection_map_pow Fact.out hE hc, hcQ]


theorem map_mem {p Q : ℕ} (hp : p.Prime) [CharP (Cl K) p] (m : ℕ) (hm : 1 ≤ m) (hQm : Q = p ^ m)
    (hQ : 2 ≤ Q) {b : K} (hb : b ≠ 0) {y : Cl K} (hy : y ^ (Q - 1) = algebraMap K (Cl K) b)
    (g : GK K) : ∀ x ∈ ConstantsAndKummerRootField p y, g x ∈ ConstantsAndKummerRootField p y := by
  have hle : ConstantsAndKummerRootField p y ≤ (ConstantsAndKummerRootField p y).comap (g : Cl K →+* Cl K) := by
    refine Subfield.closure_le.2 ?_
    rintro x ((⟨a, rfl⟩ | hx) | hx)
    · show g (algebraMap K (Cl K) a) ∈ ConstantsAndKummerRootField p y
      rw [AlgEquiv.commutes]; exact K_mem p y a
    · show g x ∈ ConstantsAndKummerRootField p y
      refine closureConstantField_le₂ p y ((mem_closureConstantField_iff hp _).2 ?_)
      exact (kSet_map (g : Cl K ≃+* Cl K) x).2 ((mem_closureConstantField_iff hp x).1 hx)
    · rw [Set.mem_singleton_iff] at hx; subst hx
      show g x ∈ ConstantsAndKummerRootField p x
      have h0 := y_ne hQ hb hy
      have hr := (root_mem m hm hQm hp.one_lt.le (rho_pow hQ hb hy g)).2
      have : g x = (g x / x) * x := by field_simp
      rw [this]
      exact (ConstantsAndKummerRootField p x).mul_mem (closureConstantField_le₂ p x ((mem_closureConstantField_iff hp _).2 hr)) (y_mem p x)
  exact fun x hx => hle hx

theorem keepsL {p Q : ℕ} (hp : p.Prime) [CharP (Cl K) p] (m : ℕ) (hm : 1 ≤ m) (hQm : Q = p ^ m)
    (hQ : 2 ≤ Q) {b : K} (hb : b ≠ 0) {y : Cl K} (hy : y ^ (Q - 1) = algebraMap K (Cl K) b)
    (g : GK K) (x : Cl K) : g x ∈ ConstantsAndKummerRootField p y ↔ x ∈ ConstantsAndKummerRootField p y := by
  constructor
  · intro h
    have := map_mem hp m hm hQm hQ hb hy g⁻¹ _ h
    rwa [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at this
  · exact map_mem hp m hm hQm hQ hb hy g x

theorem geo_iff {p : ℕ} (hp : p.Prime) [CharP (Cl K) p] (y : Cl K) (g : GK K) :
    g ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y) ↔ (g y = y ∧ ∀ x ∈ kSet (K := K) p, g x = x) := by
  constructor
  · intro h
    exact ⟨h y (y_mem p y), fun x hx => h x (closureConstantField_le₂ p y ((mem_closureConstantField_iff hp x).2 hx))⟩
  · rintro ⟨h1, h2⟩
    have hle : ConstantsAndKummerRootField p y ≤ RingHom.eqLocusField (g : Cl K →+* Cl K) (RingHom.id _) := by
      refine Subfield.closure_le.2 ?_
      rintro x ((⟨a, rfl⟩ | hx) | hx)
      · show g (algebraMap K (Cl K) a) = algebraMap K (Cl K) a
        exact AlgEquiv.commutes g a
      · exact h2 x ((mem_closureConstantField_iff hp x).1 hx)
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact h1
    exact fun x hx => hle hx


section Chi
variable [Fact p.Prime] [CharP (Cl K) p]

theorem ratio_mem {Q : ℕ} (m : ℕ) (hm : 1 ≤ m) (hQm : Q = p ^ m) (hQ : 2 ≤ Q) {b : K} (hb : b ≠ 0)
    {y : Cl K} (hy : y ^ (Q - 1) = algebraMap K (Cl K) b) (g : GK K) :
    g y / y ∈ kSet (K := K) p ∧ (g y / y) ^ Q = g y / y :=
  let h := root_mem m hm hQm (Fact.out : p.Prime).one_lt.le (rho_pow hQ hb hy g)
  ⟨h.2, h.1⟩

theorem chi_mul (om : TeichmullerMapData kk p) {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep)
    (m : ℕ) (hm : 1 ≤ m) (hQm : Q = p ^ m) (hQ : 2 ≤ Q) {b : K} (hb : b ≠ 0)
    {y : Cl K} (hy : y ^ (Q - 1) = algebraMap K (Cl K) b) (g1 g2 : GK K)
    (h1 : ∀ x ∈ kSet (K := K) p, g1 x = x) :
    chi om io ep y (g1 * g2) = chi om io ep y g1 * chi om io ep y g2 := by
  unfold chi
  have hy0 := y_ne hQ hb hy
  obtain ⟨hc1, hc1Q⟩ := ratio_mem m hm hQm hQ hb hy g1
  obtain ⟨hc2, hc2Q⟩ := ratio_mem m hm hQm hQ hb hy g2
  have e : (g1 * g2) y / y = (g2 y / y) * (g1 y / y) := by
    set c := g2 y / y with hc
    have hcy : g2 y = c * y := by rw [hc]; field_simp
    rw [AlgEquiv.mul_apply, hcy, map_mul, h1 c hc2, mul_div_assoc]
  rw [e, isConstantsRingBijection_map_mul Fact.out hE hc2 hc1, om.mul, ioT_mul io (teichmullerMapData_map_mem om hE hc2 hc2Q) (teichmullerMapData_map_mem om hE hc1 hc1Q),
    mul_comm]

theorem chi_one (om : TeichmullerMapData kk p) {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep) {y : Cl K} (hy0 : y ≠ 0) :
    chi om io ep y (1 : GK K) = 1 := by
  unfold chi
  rw [AlgEquiv.one_apply, div_self hy0, hE.2.1, teichmullerMapData_map_one, ioT_one]

theorem chi_inv_mul (om : TeichmullerMapData kk p) {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep)
    (m : ℕ) (hm : 1 ≤ m) (hQm : Q = p ^ m) (hQ : 2 ≤ Q) {b : K} (hb : b ≠ 0)
    {y : Cl K} (hy : y ^ (Q - 1) = algebraMap K (Cl K) b) (g : GK K)
    (h1 : ∀ x ∈ kSet (K := K) p, g x = x) :
    chi om io ep y g⁻¹ * chi om io ep y g = 1 := by
  have h1' : ∀ x ∈ kSet (K := K) p, g⁻¹ x = x := fun x hx => by
    conv_lhs => rw [← h1 x hx]
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  rw [← chi_mul om io hE m hm hQm hQ hb hy g⁻¹ g h1', inv_mul_cancel, chi_one om io hE (y_ne hQ hb hy)]

theorem chi_conj (om : TeichmullerMapData kk p) {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    {ep : Cl K → AlgebraicClosure kk}
    (m : ℕ) (hm : 1 ≤ m) (hQm : Q = p ^ m) (hQ : 2 ≤ Q) {b : K} (hb : b ≠ 0)
    {y : Cl K} (hy : y ^ (Q - 1) = algebraMap K (Cl K) b) (ga g : GK K)
    (hga : ∀ x ∈ kSet (K := K) p, ga x = x ^ Q)
    (h1 : ∀ x ∈ kSet (K := K) p, g x = x) :
    chi om io ep y (ga * g * ga⁻¹) = chi om io ep y g := by
  unfold chi
  congr 3
  have hy0 := y_ne hQ hb hy
  obtain ⟨hr, -⟩ := ratio_mem m hm hQm hQ hb hy ga⁻¹
  obtain ⟨hc, hcQ⟩ := ratio_mem m hm hQm hQ hb hy g
  set ρ := ga⁻¹ y / y with hρ
  set c := g y / y with hcd
  have e1 : ga⁻¹ y = ρ * y := by rw [hρ]; field_simp
  have e2 : g y = c * y := by rw [hcd]; field_simp
  have e3 : ga ρ * ga y = y := by
    rw [← map_mul, ← e1, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have e4 : (ga * g * ga⁻¹) y = c * y := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e1, map_mul, h1 ρ hr, e2, map_mul, map_mul,
      hga c hc, hcQ]
    linear_combination c * e3
  rw [e4]; field_simp

end Chi

end KummerConstantField
end G
end PadicSections
