import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantAutomorphismLimits.FrobeniusFixedPoints

noncomputable section

namespace PadicSections
namespace G


namespace ConstantAutomorphismPowers

open HE Polynomial

section Basic
variable {K : Type} [Field K]

theorem kSet_pow {p : ℕ} {x : Cl K} (hx : x ∈ kSet (K := K) p) (n : ℕ) :
    x ^ n ∈ kSet (K := K) p := by
  obtain ⟨a, ha, hxa⟩ := hx
  exact ⟨a, ha, by rw [← pow_mul, mul_comm, pow_mul, hxa]⟩

theorem autK_pow {p : ℕ} {si si' : Cl K → Cl K} (h : IsInverseConstantAutPair (K := K) p si si') {x : Cl K}
    (hx : x ∈ kSet (K := K) p) (n : ℕ) : si (x ^ n) = si x ^ n := by
  induction n with
  | zero => simp [h.2.2.2.1]
  | succ n ih => rw [pow_succ, (h.2.2.2.2 _ (kSet_pow hx n) x hx).2, ih, pow_succ]

theorem unity_kSet {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) {z : Cl K} (c : ℕ)
    (hz : z ^ (l ^ c) = 1) : z ∈ kSet (K := K) p :=
  ⟨_, (ConstantAutomorphismAgreement.unity_pow p l c hp hl hpl z hz).1, (ConstantAutomorphismAgreement.unity_pow p l c hp hl hpl z hz).2⟩

theorem one_kSet (p : ℕ) : (1 : Cl K) ∈ kSet (K := K) p := ⟨1, le_rfl, one_pow _⟩

theorem si'_one {p : ℕ} {si si' : Cl K → Cl K} (h : IsInverseConstantAutPair (K := K) p si si') : si' 1 = 1 := by
  have := (h.2.2.1 1 (one_kSet p)).2
  rwa [h.2.2.2.1] at this

theorem roots_seq {F : Type} [Field F] [IsAlgClosed F] (l : ℕ) (hl : 0 < l) (y : F) :
    ∃ r : ℕ → F, r 0 = y ∧ ∀ c, r (c + 1) ^ l = r c := by
  choose f hf using fun x : F ↦ IsAlgClosed.exists_pow_nat_eq x hl
  exact ⟨fun c ↦ Nat.rec y (fun _ x ↦ f x) c, rfl, fun c ↦ hf _⟩

theorem roots_seq_pow {F : Type} [Monoid F] {l : ℕ} (r : ℕ → F) (hr : ∀ c, r (c + 1) ^ l = r c)
    (c k : ℕ) : r (c + k) ^ (l ^ k) = r c := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, pow_succ', pow_mul, hr, ih]

theorem inv_fix {g : GK K} {x : Cl K} (h : g x = x) : g⁻¹ x = x := by
  calc g⁻¹ x = g⁻¹ (g x) := by rw [h]
    _ = x := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

end Basic

section Dom
variable {p l : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] (D : Datum K)

theorem dom_fix {m : ℕ} {g : GK K} (hD : IsGeometricOfLevel p l D m g) :
    g ∈ barPart (K := K) p (D.Km m).fixingSubgroup := by
  obtain ⟨b, -, hg⟩ := hD.2
  exact ⟨IntermediateField.fixingSubgroup_antitone le_sup_left hg, hD.1.2⟩

theorem mem_GLa_of_isGeometricOfLevel (hl : l.Prime) (hpl : p ≠ l) {m : ℕ} {g : GK K} (hD : IsGeometricOfLevel p l D m g) (b : ℕ)
    (hb : 1 ≤ b) : g ∈ GLa l D m b :=
  mem_levelGroup_of_mem_barPart p l D hp.out hl hpl m b hb g (dom_fix D hD)

theorem dom_of_fix (hl : l.Prime) (hpl : p ≠ l) {m : ℕ} {g : GK K}
    (h : g ∈ barPart (K := K) p (D.Km m).fixingSubgroup) : IsGeometricOfLevel p l D m g :=
  ⟨⟨Subgroup.mem_top g, h.2⟩, 1, le_rfl, mem_levelGroup_of_mem_barPart p l D hp.out hl hpl m 1 le_rfl g h⟩

theorem dom_mono (hmono : Monotone D.Km) {m m' : ℕ} (hmm : m ≤ m') {g : GK K}
    (hD : IsGeometricOfLevel p l D m' g) : IsGeometricOfLevel p l D m g := by
  obtain ⟨b, hb, hg⟩ := hD.2
  exact ⟨hD.1, b, hb, IntermediateField.fixingSubgroup_antitone (sup_le_sup_right (hmono hmm) _) hg⟩

theorem dom_mul (hl : l.Prime) (hpl : p ≠ l) {m : ℕ} {g h : GK K} (hg : IsGeometricOfLevel p l D m g)
    (hh : IsGeometricOfLevel p l D m h) : IsGeometricOfLevel p l D m (g * h) := by
  have hg' := dom_fix D hg
  have hh' := dom_fix D hh
  refine dom_of_fix D hl hpl ⟨Subgroup.mul_mem _ hg'.1 hh'.1, fun x hx ↦ ?_⟩
  rw [AlgEquiv.mul_apply, hh'.2 x hx, hg'.2 x hx]

theorem dom_inv (hl : l.Prime) (hpl : p ≠ l) {m : ℕ} {g : GK K} (hg : IsGeometricOfLevel p l D m g) :
    IsGeometricOfLevel p l D m g⁻¹ := by
  have hg' := dom_fix D hg
  exact dom_of_fix D hl hpl ⟨Subgroup.inv_mem _ hg'.1, fun x hx ↦ inv_fix (hg'.2 x hx)⟩

theorem dom_pow (hl : l.Prime) (hpl : p ≠ l) {m : ℕ} {g : GK K} (hg : IsGeometricOfLevel p l D m g) (n : ℕ) :
    IsGeometricOfLevel p l D m (g ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact dom_of_fix D hl hpl ⟨Subgroup.one_mem _, fun x _ ↦ rfl⟩
  | succ n ih => rw [pow_succ]; exact dom_mul D hl hpl ih hg

end Dom

section Core
variable {K : Type} [Field K]

theorem hom_pow (S : GK K → Prop) (f : GK K → Cl K) (hf1 : f 1 = 1)
    (hf : ∀ g h, S g → S h → f (g * h) = f g * f h) (hSp : ∀ g (n : ℕ), S g → S (g ^ n))
    {v : GK K} (hv : S v) (i : ℕ) : f (v ^ i) = f v ^ i := by
  induction i with
  | zero => simp [hf1]
  | succ i ih => rw [pow_succ, hf _ _ (hSp v i hv) hv, ih, pow_succ]

theorem ker_pow (S : GK K → Prop) (α β : GK K → Cl K) (hα1 : α 1 = 1) (hβ1 : β 1 = 1)
    (hα : ∀ g h, S g → S h → α (g * h) = α g * α h)
    (hβ : ∀ g h, S g → S h → β (g * h) = β g * β h)
    (hSm : ∀ g h, S g → S h → S (g * h)) (hSi : ∀ g, S g → S g⁻¹)
    (hSp : ∀ g (n : ℕ), S g → S (g ^ n)) (hker : ∀ h, S h → α h = 1 → β h = 1)
    {u v : GK K} (hu : S u) (hv : S v) (hv0 : α v ≠ 0) (i : ℕ) (he : α u = α v ^ i) :
    β u = β v ^ i := by
  set h := u * (v ^ i)⁻¹ with hh
  have hS : S h := hSm _ _ hu (hSi _ (hSp v i hv))
  have hu' : u = h * v ^ i := by rw [hh, inv_mul_cancel_right]
  have ha := hα _ _ hS (hSp v i hv)
  rw [← hu', hom_pow S α hα1 hα hSp hv, he] at ha
  have h1 : α h = 1 := by
    have hne : α v ^ i ≠ 0 := pow_ne_zero _ hv0
    have := ha.symm
    rw [mul_eq_right₀ hne] at this
    exact this
  have hb := hβ _ _ hS (hSp v i hv)
  rw [← hu', hom_pow S β hβ1 hβ hSp hv, hker h hS h1, one_mul] at hb
  exact hb

theorem same_on {p : ℕ} {si si' ta ta' : Cl K → Cl K} (hs : IsInverseConstantAutPair (K := K) p si si')
    (ht : IsInverseConstantAutPair (K := K) p ta ta') {x : Cl K} (hxk : x ∈ kSet (K := K) p) {n : ℕ}
    (hn : 0 < n) (hx : IsPrimitiveRoot x n) (he : si x = ta x) {z : Cl K} (hz : z ^ n = 1) :
    si z = ta z := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨k, -, rfl⟩ := hx.eq_pow_of_pow_eq_one hz
  rw [autK_pow hs hxk, autK_pow ht hxk, he]

end Core

section Agree
variable {K : Type} [Field K]

theorem pow_lift {M : Type} [Monoid M] {l c j : ℕ} (hcj : c ≤ j) {z : M} (hz : z ^ (l ^ c) = 1) :
    z ^ (l ^ j) = 1 := by
  obtain ⟨k, hk⟩ := pow_dvd_pow l hcj
  rw [hk, pow_mul, hz, one_pow]

theorem order_big {M : Type} [CommMonoid M] {l : ℕ} (hl : l.Prime) {x : M} {B c0 : ℕ}
    (hx : x ^ (l ^ B) = 1) (hx0 : x ^ (l ^ (B - c0)) ≠ 1) :
    ∃ j, B - c0 < j ∧ IsPrimitiveRoot x (l ^ j) := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hl).mp (orderOf_dvd_of_pow_eq_one hx)
  refine ⟨j, ?_, hj ▸ IsPrimitiveRoot.orderOf x⟩
  by_contra h
  push Not at h
  exact hx0 (orderOf_dvd_iff_pow_eq_one.mp (hj ▸ pow_dvd_pow l h))

theorem agree {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (S : GK K → Prop)
    (α β : GK K → Cl K) (hα1 : α 1 = 1) (hβ1 : β 1 = 1)
    (hα : ∀ g h, S g → S h → α (g * h) = α g * α h)
    (hβ : ∀ g h, S g → S h → β (g * h) = β g * β h)
    (hSm : ∀ g h, S g → S h → S (g * h)) (hSi : ∀ g, S g → S g⁻¹)
    (hSp : ∀ g (n : ℕ), S g → S (g ^ n)) (hker : ∀ h, S h → α h = 1 → β h = 1)
    {u v : GK K} (hu : S u) (hv : S v) {si si' ta ta' : Cl K → Cl K}
    (hs : IsInverseConstantAutPair (K := K) p si si') (ht : IsInverseConstantAutPair (K := K) p ta ta')
    (hsu : si (α u) = β u) (htv : ta (α v) = β v) (B c0 c1 c : ℕ) (hB : c + c0 + c1 < B)
    (hxu : α u ^ (l ^ B) = 1) (hxv : α v ^ (l ^ B) = 1) (hu0 : α u ^ (l ^ (B - c0)) ≠ 1)
    (hv0 : α v ^ (l ^ (B - c1)) ≠ 1) : ∀ z : Cl K, z ^ (l ^ c) = 1 → si z = ta z := by
  intro z hz
  obtain ⟨j, hj, pu⟩ := order_big hl hxu hu0
  obtain ⟨j1, hj1, pv⟩ := order_big hl hxv hv0
  have hlB : 0 < l ^ B := pow_pos hl.pos B
  have hun : α u ≠ 0 := by
    rintro h; rw [h, zero_pow hlB.ne'] at hxu; exact zero_ne_one hxu
  have hvn : α v ≠ 0 := by
    rintro h; rw [h, zero_pow hlB.ne'] at hxv; exact zero_ne_one hxv
  have hku := unity_kSet (K := K) hp hl hpl B hxu
  have hkv := unity_kSet (K := K) hp hl hpl B hxv
  rcases le_or_gt j j1 with hle | hlt
  · have h1 : α u ^ (l ^ j1) = 1 := pow_lift hle pu.pow_eq_one
    haveI : NeZero (l ^ j1) := ⟨(pow_pos hl.pos j1).ne'⟩
    obtain ⟨i, -, hi⟩ := pv.eq_pow_of_pow_eq_one h1
    have hb := ker_pow S α β hα1 hβ1 hα hβ hSm hSi hSp hker hu hv hvn i hi.symm
    have he : si (α u) = ta (α u) := by
      rw [hsu, hb, ← htv, ← autK_pow ht hkv, hi]
    exact same_on hs ht hku (pow_pos hl.pos j) pu he (pow_lift (by omega) hz)
  · have h1 : α v ^ (l ^ j) = 1 := pow_lift hlt.le pv.pow_eq_one
    haveI : NeZero (l ^ j) := ⟨(pow_pos hl.pos j).ne'⟩
    obtain ⟨i, -, hi⟩ := pu.eq_pow_of_pow_eq_one h1
    have hb := ker_pow S α β hα1 hβ1 hα hβ hSm hSi hSp hker hv hu hun i hi.symm
    have he : ta (α v) = si (α v) := by
      rw [htv, hb, ← hsu, ← autK_pow hs hku, hi]
    exact (same_on ht hs hkv (pow_pos hl.pos j1) pv he (pow_lift (by omega) hz)).symm

end Agree

end ConstantAutomorphismPowers
end G
end PadicSections
