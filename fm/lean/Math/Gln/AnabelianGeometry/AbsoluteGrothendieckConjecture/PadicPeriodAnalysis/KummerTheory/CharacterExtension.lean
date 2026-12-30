import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [AddCommGroup A] (T : AddSubgroup A) (b : A)

lemma dvd_of_zsmul_mem (hbT : b ∉ T) (hpb : p • b ∈ T) (k : ℤ) (hk : k • b ∈ T) :
    (p : ℤ) ∣ k := by
  by_contra hdvd
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨u, v, huv⟩ := (hprime.coprime_iff_not_dvd).mpr hdvd
  apply hbT
  have e : b = u • ((p : ℤ) • b) + v • (k • b) := by
    rw [smul_smul, smul_smul, ← add_smul, huv, one_smul]
  rw [e]
  refine T.add_mem (T.zsmul_mem ?_ u) (T.zsmul_mem hk v)
  rw [natCast_zsmul]; exact hpb

lemma exists_add_zsmul_eq_of_mem_sup_zmultiples (x : A) (hx : x ∈ T ⊔ AddSubgroup.zmultiples b) :
    ∃ tk : T × ℤ, (tk.1 : A) + tk.2 • b = x := by
  obtain ⟨t, ht, z, hz, htz⟩ := AddSubgroup.mem_sup.mp hx
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  exact ⟨(⟨t, ht⟩, k), htz⟩

abbrev supZmultiples : AddSubgroup A := T ⊔ AddSubgroup.zmultiples b

def supZmultiplesDecomp (x : supZmultiples T b) : T × ℤ :=
  Classical.choose (exists_add_zsmul_eq_of_mem_sup_zmultiples T b x x.2)

lemma supZmultiplesDecomp_spec (x : supZmultiples T b) :
    ((supZmultiplesDecomp T b x).1 : A) + (supZmultiplesDecomp T b x).2 • b = x :=
  Classical.choose_spec (exists_add_zsmul_eq_of_mem_sup_zmultiples T b x x.2)

variable {G : Type*} [CommGroup G]

def charExtensionFun (f : Multiplicative T →* G) (α : G) (x : supZmultiples T b) : G :=
  f (Multiplicative.ofAdd (supZmultiplesDecomp T b x).1) * α ^ (supZmultiplesDecomp T b x).2

lemma charExtensionFun_wd (hbT : b ∉ T) (hpb : p • b ∈ T) (f : Multiplicative T →* G) (α : G)
    (hα : α ^ p = f (Multiplicative.ofAdd (⟨p • b, hpb⟩ : T)))
    (x : supZmultiples T b) (t : T) (k : ℤ) (htk : (t : A) + k • b = x) :
    charExtensionFun T b f α x = f (Multiplicative.ofAdd t) * α ^ k := by
  have h1 := supZmultiplesDecomp_spec T b x
  set t' := (supZmultiplesDecomp T b x).1
  set k' := (supZmultiplesDecomp T b x).2
  have hmem : (k' - k) • b ∈ T := by
    have e : (k' - k) • b = (t : A) - t' := by
      rw [sub_smul]; rw [← htk] at h1; rw [eq_sub_iff_add_eq]
      calc k' • b - k • b + (t' : A) = (t' + k' • b) - k • b := by abel
        _ = (t : A) + k • b - k • b := by rw [h1]
        _ = t := by abel
    rw [e]; exact T.sub_mem t.2 t'.2
  obtain ⟨m, hm⟩ := dvd_of_zsmul_mem T b hbT hpb _ hmem
  have hk' : k' = k + p * m := by linarith
  have ht : t = t' + m • (⟨p • b, hpb⟩ : T) := by
    apply Subtype.ext
    rw [AddSubgroup.coe_add, AddSubgroup.coe_zsmul]
    have : (t : A) = t' + k' • b - k • b := by rw [h1, ← htk]; abel
    rw [this, hk', add_smul, mul_comm, mul_smul, natCast_zsmul]
    abel
  show f (Multiplicative.ofAdd t') * α ^ k' = _
  rw [ht, ofAdd_add, ofAdd_zsmul, map_mul, map_zpow, ← hα, hk', zpow_add, zpow_mul,
    zpow_natCast]
  ac_rfl

def charExtension (hbT : b ∉ T) (hpb : p • b ∈ T) (f : Multiplicative T →* G) (α : G)
    (hα : α ^ p = f (Multiplicative.ofAdd (⟨p • b, hpb⟩ : T))) :
    Multiplicative (supZmultiples T b) →* G where
  toFun x := charExtensionFun T b f α (Multiplicative.toAdd x)
  map_one' := by
    rw [charExtensionFun_wd T b hbT hpb f α hα _ 0 0 (by simp)]
    simp
  map_mul' x y := by
    have hx := supZmultiplesDecomp_spec T b (Multiplicative.toAdd x)
    have hy := supZmultiplesDecomp_spec T b (Multiplicative.toAdd y)
    rw [charExtensionFun_wd T b hbT hpb f α hα _ ((supZmultiplesDecomp T b (Multiplicative.toAdd x)).1 +
      (supZmultiplesDecomp T b (Multiplicative.toAdd y)).1) ((supZmultiplesDecomp T b (Multiplicative.toAdd x)).2 +
      (supZmultiplesDecomp T b (Multiplicative.toAdd y)).2)]
    · unfold charExtensionFun
      rw [ofAdd_add, map_mul, zpow_add]
      rw [mul_mul_mul_comm]
    · rw [toAdd_mul, AddSubgroup.coe_add, AddSubgroup.coe_add, add_smul, ← hx, ← hy]
      abel

lemma charExtension_T (hbT : b ∉ T) (hpb : p • b ∈ T) (f : Multiplicative T →* G) (α : G)
    (hα : α ^ p = f (Multiplicative.ofAdd (⟨p • b, hpb⟩ : T))) (t : T) :
    charExtension T b hbT hpb f α hα
      (Multiplicative.ofAdd (⟨t, AddSubgroup.mem_sup_left t.2⟩ : supZmultiples T b)) =
      f (Multiplicative.ofAdd t) := by
  show charExtensionFun T b f α _ = _
  rw [charExtensionFun_wd T b hbT hpb f α hα _ t 0 (by simp)]
  simp

lemma charExtension_apply (hbT : b ∉ T) (hpb : p • b ∈ T) (f : Multiplicative T →* G) (α : G)
    (hα : α ^ p = f (Multiplicative.ofAdd (⟨p • b, hpb⟩ : T)))
    (x : supZmultiples T b) (t : T) (k : ℤ) (htk : (t : A) + k • b = x) :
    charExtension T b hbT hpb f α hα (Multiplicative.ofAdd x) = f (Multiplicative.ofAdd t) * α ^ k :=
  charExtensionFun_wd T b hbT hpb f α hα x t k htk

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
