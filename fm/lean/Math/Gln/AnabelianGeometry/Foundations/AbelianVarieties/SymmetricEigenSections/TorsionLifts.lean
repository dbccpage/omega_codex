import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.TranslationComposition

noncomputable section

namespace PadicSections.G.TorsionLifts

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Lemmas₅ PadicSections.G.Uniqueness₄ PadicSections.G.TranslationLinearMap

theorem dim_sq (hC0 : C0) (hDv : Dv) (hS3 : S3) (hCn : ThetaFunctionFifthStatement) {p : ℕ} {K k Ω : Type} [Field K]
    [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {l m : ℕ}
    (hl : l.Prime) (hlp : l ≠ p) (hm : 1 ≤ m) {A : T.M} (hA : T.IsFixedOverSubfield (k0 K k Ω) A) :
    Module.finrank (k0 K k Ω)
        (Submodule.span (k0 K k Ω) (T.Sec (k0 K k Ω) (l ^ (2 * m)) (l ^ (2 * m) • A))) ^ 2 =
      Nat.card (T.TorsionQuotient (l ^ (2 * m))) := by
  have ha2 : 2 ≤ l ^ m := le_trans hl.two_le (Nat.le_self_pow (by omega) l)
  have hpa : ¬ p ∣ l ^ m := not_dvd_pow hp hl hlp m
  have hpa2 : ¬ p ∣ (l ^ m) ^ 2 := by
    rw [← pow_mul]; exact not_dvd_pow hp hl hlp _
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (hC0 p K k Ω hp hU).1
  have hex := fun x => lift_ex hC0 hDv hp hU hT hpa x
  choose b hb using hex
  obtain ⟨hli, hsp⟩ := hS3 p K k Ω hp hU h T hT (k0 K k Ω) hL (l ^ m) ((l ^ m) • A) ha2 hpa
    (galoisFixed_nsmul₂ _ hA _) b (fun x => by obtain ⟨hB, h1, -⟩ := hb x; exact ⟨hB, h1⟩)
    (fun x => by obtain ⟨-, -, h2⟩ := hb x; exact h2)
  haveI : Finite (T.TorsionQuotient (l ^ m)) := (hDv p K k Ω hp hU h T hT _ hpa).2.1
  haveI : Fintype (T.TorsionQuotient (l ^ m)) := Fintype.ofFinite _
  have hfin := finrank_span_eq_card hli
  rw [hsp] at hfin
  have e1 : l ^ (2 * m) = (l ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
  have e2 : l ^ (2 * m) • A = (l ^ m) • ((l ^ m) • A) := by rw [smul_smul, ← pow_add, ← two_mul]
  rw [e2, e1, hfin, hCn p K k Ω hp hU h T hT _ hpa2, Fintype.card_eq_nat_card,
    hCn p K k Ω hp hU h T hT _ hpa]
  simp only [← pow_mul]
  ring_nf

theorem card_ne {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (L : IntermediateField K Ω) {N : ℕ}
    (hN : ¬ p ∣ N) : (N : L) ≠ 0 := by
  intro h0
  haveI : CharP K p := hU.1
  have h1 : algebraMap K Ω (N : K) = 0 := by
    have := congrArg (algebraMap L Ω) h0
    rw [map_natCast, map_zero] at this
    rw [map_natCast]; exact this
  have h2 : (N : K) = 0 := (algebraMap K Ω).injective (by rw [h1, map_zero])
  exact hN ((CharP.cast_eq_zero_iff K p N).1 h2)

theorem weilPairing_add_mem_Lambda_right (hS2 : S2) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {n : ℕ} (hn : ¬ p ∣ n) {A B y : T.M} (hA : A ∈ T.TorsionPreimageSubgroup n)
    (hB : B ∈ T.TorsionPreimageSubgroup n) (hy : y ∈ T.Λ) : T.ee n A (B + y) = T.ee n A B := by
  obtain ⟨hbil, hlam, -⟩ := hS2 p K k Ω hp hU h T hT n hn
  have hyn : y ∈ T.TorsionPreimageSubgroup n := T.Λ.nsmul_mem hy n
  rw [(hbil B y A hB hyn hA).2, (hlam A y hA hy).1, mul_one]

theorem mk_eq_sub {n : ℕ} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {A B : T.M}
    (hA : A ∈ T.TorsionPreimageSubgroup n) (hB : B ∈ T.TorsionPreimageSubgroup n)
    (h : (QuotientAddGroup.mk (⟨A, hA⟩ : T.TorsionPreimageSubgroup n) : T.TorsionQuotient n) = QuotientAddGroup.mk ⟨B, hB⟩) :
    B - A ∈ T.Λ := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
  have e : B - A = -A + B := by abel
  rw [e]; exact h

end PadicSections.G.TorsionLifts

end
