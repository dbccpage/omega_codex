import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.SaturationTransfer
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem pow_factorization_smul_mem_of_smul_mem {G : Type} [AddCommGroup G] (H : AddSubgroup G) {p n : ℕ} (hp : p.Prime) (m : ℤ) (hm : m ≠ 0)
    (x : G) (hx : m • x ∈ H) (hn : p ^ n • x = 0) : p ^ (m.natAbs.factorization p) • x ∈ H := by
  set v := m.natAbs.factorization p
  set u := m.natAbs / p ^ v
  have hm0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have hmul : p ^ v * u = m.natAbs := Nat.ordProj_mul_ordCompl_eq_self m.natAbs p
  have hcop : Nat.Coprime u (p ^ n) := (Nat.Coprime.pow_right n (Nat.coprime_ordCompl hp hm0).symm)
  have hic : IsCoprime (u : ℤ) ((p ^ n : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  obtain ⟨a, b, hab⟩ := hic
  have hx' : ((m.natAbs : ℤ)) • x ∈ H := by
    rcases Int.natAbs_eq m with h | h
    · rw [← h]; exact hx
    · have : (m.natAbs : ℤ) = -m := by omega
      rw [this, neg_smul]; exact H.neg_mem hx
  have hn' : ((p ^ n : ℕ) : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hn
  have e : ((p ^ v : ℕ) : ℤ) = a * (m.natAbs : ℤ) + b * ((p ^ v : ℕ) : ℤ) * ((p ^ n : ℕ) : ℤ) := by
    rw [← hmul]; push_cast at hab ⊢; linear_combination (-(p : ℤ) ^ v) * hab
  rw [← natCast_zsmul, e, add_smul, mul_smul, mul_smul, hn', smul_zero, add_zero]
  exact H.zsmul_mem hx' a


theorem norm_pow_sub_pow_lt_one₃ {l : ℕ} [Fact l.Prime] (a b : ℂ_[l]) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ < 1) :
    ∀ m : ℕ, ‖a ^ m - b ^ m‖ < 1 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have e : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + (a - b) * b ^ m := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · calc ‖a * (a ^ m - b ^ m)‖ ≤ ‖a‖ * ‖a ^ m - b ^ m‖ := norm_mul_le _ _
        _ ≤ 1 * ‖a ^ m - b ^ m‖ := by gcongr
        _ < 1 := by simpa using ih
    · calc ‖(a - b) * b ^ m‖ ≤ ‖a - b‖ * ‖b ^ m‖ := norm_mul_le _ _
        _ ≤ ‖a - b‖ * 1 := by gcongr; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb
        _ < 1 := by simpa using hab

theorem norm_pow_apply_sub_frobenius_pow_lt_one {l : ℕ} [Fact l.Prime] (σ : Au l) (f : ℕ) (hn : ∀ z, ‖σ z‖ = ‖z‖)
    (hσ : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ f‖ < 1) :
    ∀ n : ℕ, ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖(σ ^ n) c - c ^ l ^ (f * n)‖ < 1 := by
  intro n
  induction n with
  | zero => intro c _; simp
  | succ n ih =>
    intro c hc
    have h1 : ‖(σ ^ n) c‖ ≤ 1 := by
      have : ∀ m : ℕ, ∀ z, ‖(σ ^ m) z‖ = ‖z‖ := by
        intro m; induction m with
        | zero => intro z; rfl
        | succ m ihm => intro z; rw [pow_succ', RingAut.mul_apply, hn, ihm]
      rw [this]; exact hc
    have hcq : ‖c ^ l ^ (f * n)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc
    have e : (σ ^ (n + 1)) c - c ^ l ^ (f * (n + 1)) =
        (σ ((σ ^ n) c) - ((σ ^ n) c) ^ l ^ f) + (((σ ^ n) c) ^ l ^ f - (c ^ l ^ (f * n)) ^ l ^ f) := by
      rw [pow_succ', RingAut.mul_apply, ← pow_mul, ← pow_add, mul_add, mul_one]; ring_nf
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (hσ _ h1) (norm_pow_sub_pow_lt_one₃ _ _ h1 hcq (ih c hc) _))



theorem aeval_sub_eval_smul_mem {G : Type} [AddCommGroup G] (H : AddSubgroup G) (S : G →+ G) (q : ℕ) (P : G → Prop)
    (hP : ∀ x, P x → P (S x)) (hS : ∀ x, P x → S x - q • x ∈ H) (c : Polynomial ℤ) (x : G) (hx : P x) :
    Polynomial.aeval (S.toIntLinearMap : Module.End ℤ G) c x - (c.eval (q : ℤ)) • x ∈ H := by
  have hpow : ∀ n : ℕ, ∀ x, P x → ((S.toIntLinearMap : Module.End ℤ G) ^ n) x - ((q : ℤ) ^ n) • x ∈ H := by
    intro n
    induction n with
    | zero => intro x _; simp
    | succ n ih =>
      intro x hx
      have hPn : P (((S.toIntLinearMap : Module.End ℤ G) ^ n) x) := by
        clear ih; induction n with
        | zero => simpa using hx
        | succ n ihn => rw [pow_succ', Module.End.mul_apply]; exact hP _ ihn
      have e : ((S.toIntLinearMap : Module.End ℤ G) ^ (n + 1)) x - ((q : ℤ) ^ (n + 1)) • x =
          (S (((S.toIntLinearMap : Module.End ℤ G) ^ n) x) - q • (((S.toIntLinearMap : Module.End ℤ G) ^ n) x)) +
          (q : ℤ) • (((S.toIntLinearMap : Module.End ℤ G) ^ n) x - ((q : ℤ) ^ n) • x) := by
        rw [pow_succ', Module.End.mul_apply, smul_sub, smul_smul, ← pow_succ', natCast_zsmul]
        simp
      rw [e]
      exact H.add_mem (hS _ hPn) (H.zsmul_mem (ih x hx) _)
  induction c using Polynomial.induction_on' with
  | add p r hp hr =>
    have e : Polynomial.aeval (S.toIntLinearMap : Module.End ℤ G) (p + r) x - ((p + r).eval (q : ℤ)) • x =
        (Polynomial.aeval (S.toIntLinearMap : Module.End ℤ G) p x - (p.eval (q : ℤ)) • x) +
        (Polynomial.aeval (S.toIntLinearMap : Module.End ℤ G) r x - (r.eval (q : ℤ)) • x) := by
      rw [map_add, Polynomial.eval_add, add_smul, LinearMap.add_apply]; abel
    rw [e]; exact H.add_mem hp hr
  | monomial n a =>
    have e : Polynomial.aeval (S.toIntLinearMap : Module.End ℤ G) (Polynomial.monomial n a) x -
        ((Polynomial.monomial n a).eval (q : ℤ)) • x = a • (((S.toIntLinearMap : Module.End ℤ G) ^ n) x - ((q : ℤ) ^ n) • x) := by
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, smul_sub, smul_smul]
      simp
    rw [e]; exact H.zsmul_mem (hpow n x hx) a

section Deg
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

def HasDegreeZeroRepresentative (x : Pic Ω F) : Prop := ∃ D : HDiv Ω F, D.deg = 0 ∧ (QuotientAddGroup.mk D : Pic Ω F) = x

theorem hasDegreeZeroRepresentative_placeDifference [IsAlgClosed Ω] (hF : IsFunField Ω F) (Q Q' : HPlace Ω F) : HasDegreeZeroRepresentative (df Q Q') := by
  have hd := (PadicSections.V.CBaseT_base Ω F hF).2.2.2.2.2.1
  refine ⟨Finsupp.single Q 1 - Finsupp.single Q' 1, ?_, rfl⟩
  rw [divisor_deg_sub₄, divisor_deg_single₃, divisor_deg_single₃, hd Q, hd Q']; simp

theorem hasDegreeZeroRepresentative_of_mem_closure (S : Set (Pic Ω F)) (hS : ∀ x ∈ S, HasDegreeZeroRepresentative x) :
    ∀ x ∈ AddSubgroup.closure S, HasDegreeZeroRepresentative x := by
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact hS x hx
  | zero => exact ⟨0, by simp [HDiv.deg], rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨D, hD, rfl⟩ := hx; obtain ⟨E, hE, rfl⟩ := hy
    exact ⟨D + E, by rw [divisor_deg_add₄, hD, hE]; rfl, rfl⟩
  | neg x _ hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    exact ⟨-D, by rw [divisor_deg_neg₄, hD]; rfl, rfl⟩

theorem deg_hDiv_push (s : ConstantPreservingAut₃ Ω F) (D : HDiv Ω F) : (HDiv.push s D).deg = D.deg := by
  unfold HDiv.deg HDiv.push
  rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.sum_mapDomain_index]
  · apply Finsupp.sum_congr; intro V _; rw [placeDegreeAutInvariant_holds Ω F s V]
  · intro V; simp
  · intro V m n; ring

theorem hasDegreeZeroRepresentative_push (s : ConstantPreservingAut₃ Ω F) (x : Pic Ω F) (hx : HasDegreeZeroRepresentative x) : HasDegreeZeroRepresentative (Pic.push s x) := by
  obtain ⟨D, hD, rfl⟩ := hx
  exact ⟨HDiv.push s D, by rw [deg_hDiv_push, hD], rfl⟩
end Deg

theorem push_sub_pow_smul_mem_nz {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (j : Ω →+* ℂ_[l])
    (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (hA : Ac j k τ) (J : Finset F) (σ : Au l) (hσ : IsIsometryFixingField k σ) (f : ℕ) (hf : 0 < f)
    (hfr : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (4 * f)‖ < 1) (hJ : ArtinSchreierPicard.Fx J (τ σ)) (x : Pic Ω F)
    (hx : HasDegreeZeroRepresentative x) : Pic.push (τ σ) x - l ^ (2 * f) • x ∈ ArtinSchreierPicard.FrobeniusEigenRelationSubgroup j J := by
  obtain ⟨D, hD, rfl⟩ := hx
  obtain ⟨g, hg, hgj⟩ := exists_ringEquiv_onK_galois j k τ hA σ hσ
  refine AddSubgroup.subset_closure ⟨τ σ, g, f, D, hf, hJ, hg, fun c => ⟨?_, fun hc => ?_⟩, hD, rfl⟩
  · rw [hgj, hσ.1]
  · rw [map_sub, map_pow, hgj]; exact hfr _ hc
end PadicSections.G.LocalCurveModels
