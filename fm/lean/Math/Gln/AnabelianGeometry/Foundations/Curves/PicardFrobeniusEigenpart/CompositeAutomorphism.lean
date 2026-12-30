import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnPicard.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section K
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

def CompositeAutomorphism (s t : ConstantPreservingAut₃ Ω F) : ConstantPreservingAut₃ Ω F where
  σ := t.σ.trans s.σ
  keep := fun c => by
    obtain ⟨c1, h1⟩ := t.keep c
    obtain ⟨c2, h2⟩ := s.keep c1
    exact ⟨c2, by rw [RingEquiv.trans_apply, h1, h2]⟩
  keep_symm := fun c => by
    obtain ⟨c1, h1⟩ := s.keep_symm c
    obtain ⟨c2, h2⟩ := t.keep_symm c1
    exact ⟨c2, by rw [RingEquiv.symm_trans_apply, h1, h2]⟩

theorem compositeAutomorphism_apply (s t : ConstantPreservingAut₃ Ω F) (a : F) : (CompositeAutomorphism s t).σ a = s.σ (t.σ a) := rfl

theorem place_push_comp₂ (s t : ConstantPreservingAut₃ Ω F) (V : HPlace Ω F) :
    HPlace.push (CompositeAutomorphism s t) V = HPlace.push s (HPlace.push t V) := by
  apply Subtype.ext; ext x; exact Iff.rfl

theorem pic_push_comp (s t : ConstantPreservingAut₃ Ω F) (x : Pic Ω F) :
    Pic.push (CompositeAutomorphism s t) x = Pic.push s (Pic.push t x) := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    change (QuotientAddGroup.mk (HDiv.push (CompositeAutomorphism s t) D) : Pic Ω F) =
      QuotientAddGroup.mk (HDiv.push s (HDiv.push t D))
    congr 1
    unfold HDiv.push
    simp only [Finsupp.mapDomain.addMonoidHom_apply]
    rw [← Finsupp.mapDomain_comp]
    rfl

theorem pic_push_push_inv (s : ConstantPreservingAut₃ Ω F) (x : Pic Ω F) : Pic.push s (Pic.push s.inv x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    change (QuotientAddGroup.mk (HDiv.push s (HDiv.push s.inv D)) : Pic Ω F) = QuotientAddGroup.mk D
    congr 1
    unfold HDiv.push
    simp only [Finsupp.mapDomain.addMonoidHom_apply]
    rw [← Finsupp.mapDomain_comp]
    have : (HPlace.push s ∘ HPlace.push s.inv) = id := funext fun V => HPlace.push_inv s V
    rw [this, Finsupp.mapDomain_id]

theorem OnK_comp (s t : ConstantPreservingAut₃ Ω F) (g1 g2 : Ω ≃+* Ω) (h1 : OnK s g1) (h2 : OnK t g2) :
    OnK (CompositeAutomorphism s t) (g2.trans g1) := fun c => by
  change s.σ (t.σ _) = _; rw [h2 c, h1 (g2 c)]; rfl

theorem OnK_inv (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (h : OnK s g) : OnK s.inv g.symm := fun c => by
  change s.σ.symm _ = _
  rw [RingEquiv.symm_apply_eq, h (g.symm c), RingEquiv.apply_symm_apply]

def AutomorphismPower (s : ConstantPreservingAut₃ Ω F) : ℕ → ConstantPreservingAut₃ Ω F
  | 0 => ⟨RingEquiv.refl F, fun c => ⟨c, rfl⟩, fun c => ⟨c, rfl⟩⟩
  | n + 1 => CompositeAutomorphism s (AutomorphismPower s n)

theorem push_automorphismPower (s : ConstantPreservingAut₃ Ω F) : ∀ (n : ℕ) (x : Pic Ω F),
    Pic.push (AutomorphismPower s n) x = (((Pic.push s).toIntLinearMap : Module.End ℤ (Pic Ω F)) ^ n) x := by
  intro n
  induction n with
  | zero =>
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H D =>
      change (QuotientAddGroup.mk (HDiv.push _ D) : Pic Ω F) = QuotientAddGroup.mk D
      congr 1
      unfold HDiv.push
      simp only [Finsupp.mapDomain.addMonoidHom_apply]
      have : HPlace.push (AutomorphismPower s 0) = id := funext fun V => Subtype.ext (by ext; exact Iff.rfl)
      rw [this, Finsupp.mapDomain_id]
  | succ n ih =>
    intro x
    change Pic.push (CompositeAutomorphism s (AutomorphismPower s n)) x = _
    rw [pic_push_comp, ih, pow_succ', Module.End.mul_apply]; rfl

theorem OnK_pow (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (h : OnK s g) : ∀ n, OnK (AutomorphismPower s n) (g ^ n) := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    change s.σ ((AutomorphismPower s n).σ _) = _
    rw [ih c, h, pow_succ']; rfl
end K

theorem push_sub_self_mem {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
    (M : GaussModel b F) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (hSr : M.ActsWithinComponentClasses k τ) (σ : Au l) (hσ : IsIsometryFixingField k σ) (x : Pic Ω F) :
    Pic.push (τ σ) x - x ∈ M.SameComponentClasses := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add D E hD hE =>
      have e : Pic.push (τ σ) (QuotientAddGroup.mk (D + E)) - QuotientAddGroup.mk (D + E) =
          (Pic.push (τ σ) (QuotientAddGroup.mk D) - QuotientAddGroup.mk D) +
          (Pic.push (τ σ) (QuotientAddGroup.mk E) - QuotientAddGroup.mk E) := by
        rw [QuotientAddGroup.mk_add, map_add]; abel
      rw [e]; exact add_mem hD hE
    | single Q m =>
      have e : Pic.push (τ σ) (QuotientAddGroup.mk (Finsupp.single Q m)) - QuotientAddGroup.mk (Finsupp.single Q m) =
          m • df (HPlace.push (τ σ) Q) Q := by
        change (QuotientAddGroup.mk (HDiv.push (τ σ) (Finsupp.single Q m)) : Pic Ω F) - _ = _
        unfold HDiv.push df
        rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, ← QuotientAddGroup.mk_sub,
          ← QuotientAddGroup.mk_zsmul, smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e]; exact zsmul_mem (hSr σ hσ Q) m

theorem deg_nsmul₂ {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (D : HDiv Ω F) :
    ∀ n : ℕ, (n • D).deg = n * D.deg := by
  intro n; induction n with
  | zero => simp [HDiv.deg]
  | succ n ih => rw [succ_nsmul, divisor_deg_add₄, ih]; push_cast; ring

theorem torsion_Z0_of_nsmul_eq_zero {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] (hF : IsFunField Ω F)
    (x : Pic Ω F) (N : ℕ) (hN : 0 < N) (hx : N • x = 0) : HasDegreeZeroRepresentative x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    refine ⟨D, ?_, rfl⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hx
    have := PadicSections.K.deg_principal_eq_zero Ω F hF _ hx
    rw [deg_nsmul₂] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast hN.ne')
    · exact h

theorem norm_conj_sub_pow_lt_one {l : ℕ} [Fact l.Prime] (γ σ : Au l) (q : ℕ) (hγ : ∀ z, ‖γ z‖ = ‖z‖)
    (hγ1 : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖γ c - c‖ < 1) (hσn : ∀ z, ‖σ z‖ = ‖z‖)
    (hσ : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖σ c - c ^ q‖ < 1) :
    ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖γ (σ (γ.symm c)) - c ^ q‖ < 1 := by
  intro c hc
  set w := γ.symm c
  have hw : ‖w‖ = ‖c‖ := by rw [← hγ w]; simp [w]
  have hw1 : ‖w‖ ≤ 1 := hw ▸ hc
  have hwc : ‖w - c‖ < 1 := by
    have := hγ1 w hw1
    have e : γ w = c := by simp [w]
    rw [e] at this; rw [← norm_neg, neg_sub]; exact this
  have hsw : ‖σ w‖ ≤ 1 := by rw [hσn]; exact hw1
  have e : γ (σ w) - c ^ q = (γ (σ w) - σ w) + (σ w - w ^ q) + (w ^ q - c ^ q) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hγ1 _ hsw) (hσ w hw1))
  · exact norm_pow_sub_pow_lt_one₃ w c hw1 hc hwc q

theorem aeval_sub_one_sq_sub_smul_mem {G : Type} [AddCommGroup G] (H : AddSubgroup G) (Z T S : Module.End ℤ G) (q : ℕ)
    (e : Polynomial ℤ) (x : G)
    (h : ∀ n ∈ Finset.range (e.natDegree + 1), ∀ j < 3, (Z ^ n * T ^ j) (S x) - q • ((Z ^ n * T ^ j) x) ∈ H) :
    Polynomial.aeval Z e (((T - 1) ^ 2 : Module.End ℤ G) (S x)) - q • Polynomial.aeval Z e (((T - 1) ^ 2 : Module.End ℤ G) x) ∈ H := by
  have hT : ∀ y, ((T - 1) ^ 2 : Module.End ℤ G) y = (T ^ 2) y - 2 • (T ^ 1) y + (T ^ 0) y := by
    intro y
    simp only [sq, pow_one, pow_zero, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub]
    abel
  have e1 : Polynomial.aeval Z e (((T - 1) ^ 2 : Module.End ℤ G) (S x)) - q • Polynomial.aeval Z e (((T - 1) ^ 2 : Module.End ℤ G) x) =
      ∑ n ∈ Finset.range (e.natDegree + 1), e.coeff n •
        (((Z ^ n * T ^ 2) (S x) - q • ((Z ^ n * T ^ 2) x)) - 2 • ((Z ^ n * T ^ 1) (S x) - q • ((Z ^ n * T ^ 1) x)) +
          ((Z ^ n * T ^ 0) (S x) - q • ((Z ^ n * T ^ 0) x))) := by
    rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hT, hT]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_add, map_sub, map_nsmul, smul_add, smul_sub]
    module
  rw [e1]
  refine sum_mem fun n hn => zsmul_mem ?_ _
  exact add_mem (sub_mem (h n hn 2 (by norm_num)) (nsmul_mem (h n hn 1 (by norm_num)) _)) (h n hn 0 (by norm_num))

theorem pic_push_inv_push {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (s : ConstantPreservingAut₃ Ω F) (x : Pic Ω F) :
    Pic.push s.inv (Pic.push s x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    change (QuotientAddGroup.mk (HDiv.push s.inv (HDiv.push s D)) : Pic Ω F) = QuotientAddGroup.mk D
    congr 1
    unfold HDiv.push
    simp only [Finsupp.mapDomain.addMonoidHom_apply]
    rw [← Finsupp.mapDomain_comp]
    have : (HPlace.push s.inv ∘ HPlace.push s) = id := funext fun V => HPlace.inv_push s V
    rw [this, Finsupp.mapDomain_id]

theorem push_push_sub_pow_smul_mem {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (j : Ω →+* ℂ_[l])
    (J : Finset F) (A si : ConstantPreservingAut₃ Ω F) (gA g : Ω ≃+* Ω) (γ' σ : Au l) (hA : OnK A gA) (hAj : ∀ c, j (gA c) = γ' (j c))
    (hsi : OnK si g) (hsj : ∀ c, j (g c) = σ (j c)) (hγn : ∀ z, ‖γ' z‖ = ‖z‖)
    (hγ1 : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖γ' c - c‖ < 1) (hσn : ∀ z, ‖σ z‖ = ‖z‖) (f : ℕ) (hf : 0 < f)
    (hσ : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (4 * f)‖ < 1)
    (hfix : ∀ z ∈ J, si.σ (A.σ.symm z) = A.σ.symm z) (v : Pic Ω F) (hv : HasDegreeZeroRepresentative v) :
    Pic.push A (Pic.push si v) - l ^ (2 * f) • Pic.push A v ∈ ArtinSchreierPicard.FrobeniusEigenRelationSubgroup j J := by
  set c := CompositeAutomorphism (CompositeAutomorphism A si) A.inv
  have hc : OnK c (gA.symm.trans (g.trans gA)) :=
    OnK_comp _ _ _ _ (OnK_comp A si gA g hA hsi) (OnK_inv A gA hA)
  have hAj' : ∀ c, j (gA.symm c) = γ'.symm (j c) := fun c => by
    have := hAj (gA.symm c); rw [RingEquiv.apply_symm_apply] at this; rw [this]; simp
  have hcj : ∀ c, j ((gA.symm.trans (g.trans gA)) c) = γ' (σ (γ'.symm (j c))) := fun c => by
    simp only [RingEquiv.trans_apply]; rw [hAj, hsj, hAj']
  have hpush : Pic.push c (Pic.push A v) = Pic.push A (Pic.push si v) := by
    rw [pic_push_comp, pic_push_inv_push, pic_push_comp]
  rw [← hpush]
  obtain ⟨D, hD, hDv⟩ := hasDegreeZeroRepresentative_push A v hv
  rw [← hDv]
  refine AddSubgroup.subset_closure ⟨c, gA.symm.trans (g.trans gA), f, D, hf, fun z hz => ?_, hc,
    fun c' => ⟨?_, fun hc' => ?_⟩, hD, rfl⟩
  · change A.σ (si.σ (A.σ.symm z)) = z
    rw [hfix z hz, RingEquiv.apply_symm_apply]
  · rw [hcj, hγn, hσn, ← hγn (γ'.symm (j c')), RingEquiv.apply_symm_apply]
  · rw [map_sub, map_pow, hcj]
    exact norm_conj_sub_pow_lt_one γ' σ _ hγn hγ1 hσn hσ _ hc'
end PadicSections.G.LocalCurveModels
