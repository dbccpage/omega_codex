import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.DivisorClasses

universe u

namespace PadicSections
namespace V

theorem mem_nsmulTorsionSubgroup_iff {A : Type u} [AddCommGroup A] {n : ℕ} {x : A} :
    x ∈ NTorsionAddSubgroup A n ↔ n • x = 0 := Iff.rfl

theorem nsmulTorsionSubgroup_le_of_dvd {A : Type u} [AddCommGroup A] {m n : ℕ} (h : m ∣ n) :
    NTorsionAddSubgroup A m ≤ NTorsionAddSubgroup A n := by
  intro x hx
  obtain ⟨k, rfl⟩ := h
  rw [mem_nsmulTorsionSubgroup_iff] at hx ⊢
  rw [mul_comm, mul_smul, hx, smul_zero]

theorem nsmulTorsion_equiv_of_injective_hom_of_card {A : Type u} [AddCommGroup A] {N r : ℕ} [NeZero N]
    (F : (Fin r → ZMod N) →+ A) (hF : Function.Injective F) (hk : ∀ c, N • F c = 0)
    (hfin : Finite (NTorsionAddSubgroup A N)) (hcard : Nat.card (NTorsionAddSubgroup A N) = N ^ r) :
    Nonempty (NTorsionAddSubgroup A N ≃+ (Fin r → ZMod N)) := by
  let G : (Fin r → ZMod N) →+ NTorsionAddSubgroup A N := F.codRestrict (NTorsionAddSubgroup A N) hk
  have hG : Function.Injective G := by
    intro a b h
    apply hF
    exact congrArg Subtype.val h
  have hb : Function.Bijective G := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨hG, ?_⟩
    rw [hcard, Nat.card_fun, Nat.card_zmod]
    simp
  exact ⟨(AddEquiv.ofBijective G hb).symm⟩

theorem chineseRemainder_zmod_mul_eq_zero_of_castHom_eq_zero {a b : ℕ} (hab : Nat.Coprime a b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (z : ZMod (a * b))
    (h1 : ZMod.castHom (Dvd.intro b rfl) (ZMod a) z = 0)
    (h2 : ZMod.castHom (Dvd.intro_left a rfl) (ZMod b) z = 0) : z = 0 := by
  have : NeZero (a * b) := ⟨by positivity⟩
  rw [← ZMod.natCast_zmod_val z] at h1 h2 ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h1 h2
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hab h1 h2

theorem exists_injective_zmod_hom_mul_of_coprime {A : Type u} [AddCommGroup A] {a b : ℕ} (hab : Nat.Coprime a b)
    (ha : 1 ≤ a) (hb : 1 ≤ b) {r : ℕ}
    (Fa : (Fin r → ZMod a) →+ A) (hFa : Function.Injective Fa) (hka : ∀ c, a • Fa c = 0)
    (Fb : (Fin r → ZMod b) →+ A) (hFb : Function.Injective Fb) (hkb : ∀ c, b • Fb c = 0) :
    ∃ F : (Fin r → ZMod (a * b)) →+ A, Function.Injective F ∧ ∀ c, (a * b) • F c = 0 := by
  let ca : (Fin r → ZMod (a * b)) →+ (Fin r → ZMod a) :=
    AddMonoidHom.compLeft (ZMod.castHom (Dvd.intro b rfl) (ZMod a)).toAddMonoidHom (Fin r)
  let cb : (Fin r → ZMod (a * b)) →+ (Fin r → ZMod b) :=
    AddMonoidHom.compLeft (ZMod.castHom (Dvd.intro_left a rfl) (ZMod b)).toAddMonoidHom (Fin r)
  refine ⟨Fa.comp ca + Fb.comp cb, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro c hc
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply] at hc
    have hxy : Fa (ca c) = -Fb (cb c) := eq_neg_of_add_eq_zero_left hc
    have hx0 : Fa (ca c) = 0 := by
      have h1 : a • Fa (ca c) = 0 := hka _
      have h2 : b • Fa (ca c) = 0 := by rw [hxy, smul_neg, hkb, neg_zero]
      have d := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1)
        (addOrderOf_dvd_of_nsmul_eq_zero h2)
      rw [hab, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at d
      exact d
    have hy0 : Fb (cb c) = 0 := by
      rw [hx0, zero_eq_neg] at hxy
      exact hxy
    have hca : ca c = 0 := (injective_iff_map_eq_zero Fa).mp hFa _ hx0
    have hcb : cb c = 0 := (injective_iff_map_eq_zero Fb).mp hFb _ hy0
    funext i
    exact chineseRemainder_zmod_mul_eq_zero_of_castHom_eq_zero hab ha hb (c i) (congrFun hca i) (congrFun hcb i)
  · intro c
    have key : ∀ x : A, a • x = 0 → (a * b) • x = 0 := fun x hx => by
      rw [mul_comm, mul_smul, hx, smul_zero]
    have hX : (a * b) • Fa (ca c) = 0 := key _ (hka _)
    have hY : (a * b) • Fb (cb c) = 0 := by rw [mul_smul, hkb, smul_zero]
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, smul_add, hX, hY, add_zero]

theorem exists_injective_zmod_hom_prime_pow {A : Type u} [AddCommGroup A] {p n r : ℕ} (hp : p.Prime) (hn : 0 < n)
    (H : ∀ M : ℕ, M ∣ p ^ n → Finite (NTorsionAddSubgroup A M) ∧ Nat.card (NTorsionAddSubgroup A M) = M ^ r) :
    ∃ F : (Fin r → ZMod (p ^ n)) →+ A, Function.Injective F ∧ ∀ c, p ^ n • F c = 0 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hNZ : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpn : p * p ^ (n - 1) = p ^ n := by
    rw [← pow_succ']
    congr 1
    omega
  have hpW : ∀ x : NTorsionAddSubgroup A p, p • x = 0 := fun x => Subtype.ext x.2
  have inst : Module (ZMod p) (NTorsionAddSubgroup A p) := AddCommGroup.zmodModule hpW
  obtain ⟨hWfin, hWcard⟩ := H p (dvd_pow_self p hn.ne')
  have hFin : Module.Finite (ZMod p) (NTorsionAddSubgroup A p) :=
    @Module.Finite.of_finite (ZMod p) (NTorsionAddSubgroup A p) _ _ _ hWfin
  have hfr : Module.finrank (ZMod p) (NTorsionAddSubgroup A p) = r := by
    have h : Nat.card (NTorsionAddSubgroup A p) =
        Nat.card (ZMod p) ^ Module.finrank (ZMod p) (NTorsionAddSubgroup A p) :=
      Module.natCard_eq_pow_finrank
    rw [hWcard, Nat.card_zmod] at h
    exact (Nat.pow_right_injective hp.two_le h).symm
  let bW : Module.Basis (Fin r) (ZMod p) (NTorsionAddSubgroup A p) := Module.finBasisOfFinrankEq (ZMod p) (NTorsionAddSubgroup A p) hfr
  let φ : NTorsionAddSubgroup A (p ^ n) →+ A := (p ^ (n - 1)) • (NTorsionAddSubgroup A (p ^ n)).subtype
  have hφ : ∀ x : NTorsionAddSubgroup A (p ^ n), φ x = p ^ (n - 1) • (x : A) := fun x => rfl
  have hle : φ.range ≤ NTorsionAddSubgroup A p := by
    rintro _ ⟨x, rfl⟩
    rw [mem_nsmulTorsionSubgroup_iff, hφ, smul_smul, hpn]
    exact x.2
  obtain ⟨hyp452, hyp451⟩ := H (p ^ (n - 1)) (pow_dvd_pow p (Nat.sub_le n 1))
  obtain ⟨hBfin, hBcard⟩ := H (p ^ n) dvd_rfl
  have hker : Nat.card φ.ker = p ^ ((n - 1) * r) := by
    have e : φ.ker ≃ NTorsionAddSubgroup A (p ^ (n - 1)) :=
      { toFun := fun x => ⟨x.1.1, by
          have h := x.2
          rw [AddMonoidHom.mem_ker, hφ] at h
          exact h⟩
        invFun := fun y => ⟨⟨y.1, nsmulTorsionSubgroup_le_of_dvd (pow_dvd_pow p (Nat.sub_le n 1)) y.2⟩, by
          rw [AddMonoidHom.mem_ker, hφ]
          exact y.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
    rw [Nat.card_congr e, hyp451, ← pow_mul]
  have hrange : Nat.card φ.range = p ^ r := by
    have h1 := AddSubgroup.card_mul_index φ.ker
    rw [AddSubgroup.index_ker, hker, hBcard, ← pow_mul] at h1
    have h2 : n * r = (n - 1) * r + r := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    rw [h2, pow_add] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h1
  have hrW : φ.range = NTorsionAddSubgroup A p :=
    AddSubgroup.eq_of_le_of_card_ge hle (by rw [hWcard, hrange])
  have hlift : ∀ i, ∃ x : NTorsionAddSubgroup A (p ^ n), φ x = (bW i : A) := fun i => by
    have : (bW i : A) ∈ φ.range := by rw [hrW]; exact (bW i).2
    exact AddMonoidHom.mem_range.mp this
  choose xs hxs using hlift
  let xA : Fin r → A := fun i => (xs i : A)
  have hxA : ∀ i, p ^ n • xA i = 0 := fun i => (xs i).2
  have hxA' : ∀ i, p ^ (n - 1) • xA i = (bW i : A) := fun i => hxs i
  let L : Fin r → ZMod (p ^ n) →+ A := fun i =>
    ZMod.lift (p ^ n) ⟨zmultiplesHom A (xA i), by
      rw [zmultiplesHom_apply, natCast_zsmul]; exact hxA i⟩
  have hL : ∀ i (m : ℕ), L i (m : ZMod (p ^ n)) = m • xA i := by
    intro i m
    rw [← Int.cast_natCast]
    simp only [L, ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul]
  let F : (Fin r → ZMod (p ^ n)) →+ A :=
    ∑ i, (L i).comp (Pi.evalAddMonoidHom (fun _ : Fin r => ZMod (p ^ n)) i)
  have hFc : ∀ c, F c = ∑ i, (c i).val • xA i := by
    intro c
    simp only [F, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
      Pi.evalAddMonoidHom_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← ZMod.natCast_zmod_val (c i)]
    exact hL i _
  have key : ∀ c : Fin r → ZMod (p ^ n), p • c = 0 → F c = 0 → c = 0 := by
    intro c hc hFc0
    have hdiv : ∀ i, p ^ (n - 1) ∣ (c i).val := by
      intro i
      have h := congrFun hc i
      rw [Pi.smul_apply, Pi.zero_apply, ← ZMod.natCast_zmod_val (c i), nsmul_eq_mul,
        ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos (by rw [hpn]; exact h)
    obtain ⟨d, hd⟩ : ∃ d : Fin r → ℕ, ∀ i, (c i).val = p ^ (n - 1) * d i :=
      ⟨fun i => (c i).val / p ^ (n - 1), fun i => (Nat.mul_div_cancel' (hdiv i)).symm⟩
    have hsum : ∑ i, (d i : ZMod p) • bW i = 0 := by
      apply Subtype.ext
      have h := hFc0
      rw [hFc] at h
      simp only [hd, mul_comm (p ^ (n - 1)), mul_smul, hxA'] at h
      simp only [Nat.cast_smul_eq_nsmul, AddSubmonoidClass.coe_finsetSum,
        AddSubmonoidClass.coe_nsmul, ZeroMemClass.coe_zero]
      exact h
    have hd0 : ∀ i, (d i : ZMod p) = 0 :=
      fun i => Fintype.linearIndependent_iff.mp bW.linearIndependent _ hsum i
    funext i
    have h1 := hd0 i
    rw [ZMod.natCast_eq_zero_iff] at h1
    rw [Pi.zero_apply, ← ZMod.natCast_zmod_val (c i), ZMod.natCast_eq_zero_iff, hd i, ← hpn,
      mul_comm p]
    exact Nat.mul_dvd_mul_left _ h1
  refine ⟨F, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    classical
    have hex : ∃ m, p ^ m • c = 0 := ⟨n, by
      funext i
      rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]⟩
    set m := Nat.find hex with hmdef
    have hm : p ^ m • c = 0 := Nat.find_spec hex
    have hm0 : m ≠ 0 := by
      intro h0
      apply hne
      have h := hm
      rw [h0, pow_zero, one_smul] at h
      exact h
    have hm1 : ¬ (p ^ (m - 1) • c = 0) := Nat.find_min hex (show m - 1 < Nat.find hex by omega)
    apply hm1
    apply key
    · rw [smul_smul, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)]
      exact hm
    · rw [map_nsmul, hc, smul_zero]
  · intro c
    rw [hFc, Finset.smul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_comm, hxA, smul_zero]

theorem torsionStructureOfCard_holds : TorsionStructureOfCard.{u} := by
  intro A _ N r hN H
  have hQ : ∀ N : ℕ, 1 ≤ N → ∀ r : ℕ,
      (∀ M : ℕ, M ∣ N → Finite (NTorsionAddSubgroup A M) ∧ Nat.card (NTorsionAddSubgroup A M) = M ^ r) →
      ∃ F : (Fin r → ZMod N) →+ A, Function.Injective F ∧ ∀ c, N • F c = 0 := by
    intro N
    induction N using Nat.recOnPosPrimePosCoprime with
    | prime_pow p n hp hn =>
      intro _ r H
      exact exists_injective_zmod_hom_prime_pow hp hn H
    | zero =>
      intro h
      omega
    | one =>
      intro _ r _
      refine ⟨0, fun x y _ => funext fun i => Subsingleton.elim (x i) (y i), fun _ => ?_⟩
      simp
    | coprime a b ha hb hab iha ihb =>
      intro _ r H
      obtain ⟨Fa, h1, h2⟩ := iha ha.le r (fun M hM => H M (dvd_mul_of_dvd_left hM b))
      obtain ⟨Fb, h3, h4⟩ := ihb hb.le r (fun M hM => H M (dvd_mul_of_dvd_right hM a))
      exact exists_injective_zmod_hom_mul_of_coprime hab ha.le hb.le Fa h1 h2 Fb h3 h4
  obtain ⟨F, hF, hk⟩ := hQ N hN r H
  have : NeZero N := ⟨by omega⟩
  exact nsmulTorsion_equiv_of_injective_hom_of_card F hF hk (H N dvd_rfl).1 (H N dvd_rfl).2

theorem torsionStructureOfCard_universe_zero : TorsionStructureOfCard.{0} := torsionStructureOfCard_holds.{0}

end V
end PadicSections
