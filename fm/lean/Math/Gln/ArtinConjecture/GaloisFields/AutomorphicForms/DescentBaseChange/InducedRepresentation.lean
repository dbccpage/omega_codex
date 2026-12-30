import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.PrimeDegreeSteps
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.Unramified
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescendedBaseChange
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine IsFrob IsRep Ql)
open ArtinGalois.Data (Cosets IndRep CycExt)
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} (A : F0 D)

theorem F_le_kF : D.F ≤ D.kF := le_sup_right

theorem cc_one : A.cc 1 = 0 := by
  have h := A.cocyc 1 (one_mem _) 1 (one_mem _)
  have w : A.ω 1 = 1 := by
    have h2 := A.ωmul 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at h2
    rcases A.ωpm 1 with h3 | h3 <;> rw [h3] at h2 ⊢
    norm_num at h2
  rw [w, one_mul, Int.cast_one, one_mul] at h
  exact add_eq_left.mp h.symm

theorem cosets_kF_sup_M : Cosets D.kF (D.kF ⊔ A.M) A.t := by
  have hK : D.kF ≤ D.K := sup_le D.hEK D.hFK
  have tK : ∀ a, A.t a ∈ Gal D.K := A.cos.1
  have tF : ∀ a, A.t a ∈ Gal D.F := fun a => gal_anti (F_le_kF.trans hK) (tK a)
  have key : ∀ a g, g ∈ Gal D.F → A.cc ((A.t a)⁻¹ * g) = (A.ω (A.t a)⁻¹ : ZMod B.p) * (A.cc g - A.cc (A.t a)) := fun a g hg => by
    have h1 := A.cocyc _ (inv_mem (tF a)) _ hg
    have h2 := A.cocyc _ (inv_mem (tF a)) _ (tF a)
    rw [inv_mul_cancel, cc_one A] at h2
    rw [h1]
    linear_combination -h2
  have inj : ∀ a b, (A.t a)⁻¹ * A.t b ∈ Gal (D.kF ⊔ A.M) → a = b := fun a b h =>
    A.cos.2.1 a b (gal_sup.2 ⟨mul_mem (inv_mem (tK a)) (tK b), (gal_sup.1 h).2⟩)
  refine ⟨fun a => gal_anti hK (tK a), inj, fun g hg => ?_⟩
  have ci : Function.Injective fun a => A.cc (A.t a) := fun a b h => inj a b (gal_sup.2
    ⟨gal_anti hK (mul_mem (inv_mem (tK a)) (tK b)), (A.hM _).2 ⟨mul_mem (inv_mem (tF a)) (tF b), by
      rw [key a _ (tF b), show A.cc (A.t a) = A.cc (A.t b) from h, sub_self, mul_zero]⟩⟩)
  have cs : Function.Surjective fun a => A.cc (A.t a) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨ci, by simp⟩ |>.2
  obtain ⟨a, ha⟩ := cs (A.cc g)
  refine ⟨a, gal_sup.2 ⟨mul_mem (inv_mem (gal_anti hK (tK a))) hg, (A.hM _).2
    ⟨mul_mem (inv_mem (tF a)) (gal_anti F_le_kF hg), ?_⟩⟩⟩
  rw [key a g (gal_anti F_le_kF hg), show A.cc (A.t a) = A.cc g from ha, sub_self, mul_zero]

theorem xi_mul {x y : AbsGaloisRat} (hx : x ∈ Gal (D.kF ⊔ A.M)) (hy : y ∈ Gal (D.kF ⊔ A.M)) : A.xi (x * y) = A.xi x * A.xi y := by
  unfold F0.xi
  rw [A.isW.hom x hx y hy, ofAdd_add]

theorem rep_psiEta {η : A.Wax →* (Ql B.p)ˣ} (hη : A.Ari η) : IsRep (D.kF ⊔ A.M) (A.psiEta η) := by
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · unfold F0.psiEta
    rw [A.rep.1 x hx y hy, xi_mul A hx hy, map_mul, map_mul]
    apply Units.ext
    simp only [Units.val_mul, Units.coe_map]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Matrix.scalar_apply]
    ring
  · have c : ContinuousOn (fun g => (η (A.xi g) : Ql B.p)) (Gal (D.kF ⊔ A.M)) :=
      hη.1.comp_continuousOn (continuous_ofAdd.comp_continuousOn A.isW.cont)
    show ContinuousOn (fun g => (A.ψ g).val * Matrix.scalar (Fin 1) (η (A.xi g) : Ql B.p)) _
    refine A.rep.2.mul ?_
    exact (continuous_id.matrix_diagonal.comp (continuous_pi fun _ => continuous_id)).comp_continuousOn c

theorem fd_M : FiniteDimensional ℚ A.M := by
  haveI := A.finiteDimensional_Mt
  haveI := nf_of_fd A.Mt
  exact fd_le (X := A.M) (K := A.Mt) (by
    have h : Gal A.Mt ≤ Gal A.M := fun g hg => (A.hM g).2 ⟨((A.hMt g).1 hg).1, ((A.hMt g).1 hg).2.1⟩
    have := IntermediateField.fixedField_antitone h
    rwa [show IntermediateField.fixedField (Gal A.M) = A.M from InfiniteGalois.fixedField_fixingSubgroup _,
      show IntermediateField.fixedField (Gal A.Mt) = A.Mt from InfiniteGalois.fixedField_fixingSubgroup _] at this)

theorem finiteDimensional_kF_sup_M : FiniteDimensional ℚ ↥(D.kF ⊔ A.M) := by
  haveI := fd_M A
  haveI : NumberField D.K := D.nK
  haveI : FiniteDimensional ℚ D.kF := fd_le (K := D.K) (sup_le D.hEK D.hFK)
  exact IntermediateField.finiteDimensional_sup _ _

def ir (η : A.Wax →* (Ql B.p)ˣ) : AbsGaloisRat → GL (Fin B.p) (Ql B.p) := IndRep A.t (D.kF ⊔ A.M) (A.psiEta η)

variable {η : A.Wax →* (Ql B.p)ˣ}

theorem inducedRep_mul (hη : A.Ari η) {x y : AbsGaloisRat} (hx : x ∈ Gal D.kF) (hy : y ∈ Gal D.kF) :
    ir A η (x * y) = ir A η x * ir A η y :=
  (ArtinGaloisProofs.InducedHodgeTateWeightStep.isRep_indRep (finiteDimensional_kF_sup_M A) (rep_psiEta A hη) (cosets_kF_sup_M A)).1 x hx y hy

theorem inducedRep_one (hη : A.Ari η) : ir A η 1 = 1 := by
  have h := inducedRep_mul A hη (one_mem (Gal D.kF)) (one_mem (Gal D.kF))
  rwa [one_mul, left_eq_mul] at h

theorem inducedRep_pow (hη : A.Ari η) {x : AbsGaloisRat} (hx : x ∈ Gal D.kF) : ∀ k : ℕ, ir A η (x ^ k) = ir A η x ^ k
  | 0 => by rw [pow_zero, pow_zero, inducedRep_one A hη]
  | k + 1 => by rw [pow_succ, pow_succ, inducedRep_mul A hη (pow_mem hx k) hx, inducedRep_pow hη hx k]

theorem omega_eq_one_and_cc_eq_zero_of_mem_inertia {P : Ideal Zb} [P.IsMaximal] {g : AbsGaloisRat} (hg : g ∈ Ine P ⊓ Gal D.F) : A.ω g = 1 ∧ A.cc g = 0 :=
  have h := (A.hMt g).1 (gal_sup.1 (A.unr P inferInstance hg)).2
  ⟨h.2.2, h.2.1⟩

theorem ir_eq_one_of_mem_inertia (hη : A.Ari η) {P : Ideal Zb} [P.IsMaximal] (hp : (B.p : Zb) ∉ P) {g : AbsGaloisRat}
    (hg : g ∈ Ine P ⊓ Gal D.kF) : ir A η g = 1 := by
  have hgF : g ∈ Gal D.F := gal_anti F_le_kF hg.2
  obtain ⟨hw, hc⟩ := omega_eq_one_and_cc_eq_zero_of_mem_inertia A (P := P) (g := g) ⟨hg.1, hgF⟩
  have c := cosets_kF_sup_M A
  have tF : ∀ a, A.t a ∈ Gal D.F := fun a => gal_anti F_le_kF (c.1 a)
  have hM : ∀ a, (A.t a)⁻¹ * g * A.t a ∈ Gal (D.kF ⊔ A.M) := fun a => by
    refine gal_sup.2 ⟨mul_mem (mul_mem (inv_mem (c.1 a)) hg.2) (c.1 a), (A.hM _).2
      ⟨mul_mem (mul_mem (inv_mem (tF a)) hgF) (tF a), ?_⟩⟩
    have e := A.cocyc _ (inv_mem (tF a)) _ (tF a)
    rw [inv_mul_cancel, cc_one A] at e
    rw [mul_assoc, A.cocyc _ (inv_mem (tF a)) _ (mul_mem hgF (tF a)), A.cocyc _ hgF _ (tF a), hc, hw, Int.cast_one,
      one_mul, zero_add]
    exact e.symm
  refine ArtinGaloisProofs.InducedUnramifiedAwayFromP.ind_eq_one A.t D.kF (D.kF ⊔ A.M) (A.psiEta η) g c hM fun a => ?_
  let Q := P.comap (MulSemiringAction.toRingHom AbsGaloisRat Zb (A.t a))
  have hQm : Q.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective (K := P) _ (MulSemiringAction.toRingEquiv AbsGaloisRat Zb (A.t a)).surjective
  have hQp : (B.p : Zb) ∉ Q := by rw [Ideal.mem_comap, map_natCast]; exact hp
  have hQi : (A.t a)⁻¹ * g * A.t a ∈ Ine Q := fun x => by
    show A.t a • (((A.t a)⁻¹ * g * A.t a) • x - x) ∈ P
    rw [smul_sub, smul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_smul]
    exact hg.1 (A.t a • x)
  have hx : A.a ((A.t a)⁻¹ * g * A.t a) = 0 := by
    have hv : (B.p : Zb) ∈ A.Pv := by
      have : (B.p : 𝓞 D.kk) ∈ A.Pv.under (𝓞 D.kk) := A.hPv.2.symm ▸ D.hvv
      simpa using this
    refine A.isW.ram Q hQm ?_ ?_ _ ⟨hQi, hM a⟩
    · intro hs
      exact hQp (off_of_same hQp hs hv)
    · intro hs
      refine hQp (off_of_same hQp hs ?_)
      have : A.c0 • (B.p : Zb) ∈ A.c0 • A.Pv := Ideal.smul_mem_pointwise_smul_iff.2 hv
      rwa [show A.c0 • (B.p : Zb) = (B.p : Zb) from map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb A.c0) B.p] at this
  unfold F0.psiEta F0.xi
  rw [A.unrψ Q hQm hQp _ ⟨hQi, hM a⟩, hx, ofAdd_zero, map_one, map_one, one_mul]
where
  off_of_same {Q R : Ideal Zb} (hQp : (B.p : Zb) ∉ Q) (hs : ArtinGalois.Data.LieOverSamePlace A.Gv Q R) (hv : (B.p : Zb) ∈ R) :
      (B.p : Zb) ∈ Q := by
    have : (B.p : 𝓞 A.Gv) ∈ R.under (𝓞 A.Gv) := by simpa using hv
    rw [← show Q.under (𝓞 A.Gv) = R.under (𝓞 A.Gv) from hs] at this
    simpa using this

theorem mid_le {K : Fld} (hK : A.Mid K) : D.kF ≤ K := hK.1.1

theorem mid_between {K X K' : Fld} (hK : A.Mid K) (hK' : A.Mid K') (h1 : K ≤ X) (h2 : X ≤ K') : A.Mid X :=
  ⟨⟨(mid_le A hK).trans h1, hK'.1.2.choose, gal_anti h2 hK'.1.2.choose_spec.1, hK'.1.2.choose_spec.2⟩, h2.trans hK'.2⟩

theorem cc_pow {x : AbsGaloisRat} (hx : x ∈ Gal D.F) (hw : A.ω x = 1) : ∀ k : ℕ, A.cc (x ^ k) = k * A.cc x ∧ A.ω (x ^ k) = 1
  | 0 => by
    refine ⟨by rw [pow_zero, cc_one A, Nat.cast_zero, zero_mul], ?_⟩
    have h := A.ωmul x hx 1 (one_mem _)
    rw [mul_one, hw, one_mul] at h
    rw [pow_zero, ← h]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := cc_pow hx hw k
    refine ⟨?_, by rw [pow_succ, A.ωmul _ (pow_mem hx k) _ hx, h2, hw, one_mul]⟩
    rw [pow_succ, A.cocyc _ (pow_mem hx k) _ hx, h1, h2, Int.cast_one, one_mul, Nat.cast_succ, add_mul, one_mul]

theorem step_ne {K K' : Fld} (hK : A.Mid K) (hK' : A.Mid K') {l : ℕ}
    (hpow : ∀ g ∈ Gal K, g ^ l ∈ Gal K') {g0 : AbsGaloisRat} (hg0 : g0 ∈ Gal K) (hg0' : g0 ∉ Gal K') : l ≠ B.p := by
  rintro rfl
  refine hg0' ?_
  obtain ⟨σ, hσ, hσc, hσw⟩ := hK'.1.2
  have toF : ∀ {X : Fld}, A.Mid X → Gal X ≤ Gal D.F := fun h => gal_anti (F_le_kF.trans (mid_le A h))
  let N := (Gal D.K).subgroupOf (Gal D.F)
  have hN : N.Normal := ⟨fun h hh g => mem_gal.2 fun x hx => by
    show g.1 (h.1 (g.1⁻¹ x)) = x
    rw [mem_gal.1 (show h.1 ∈ Gal D.K from hh) _ (A.gal _ (inv_mem g.2) x hx), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]⟩
  set r := (Gal D.K).relIndex (Gal D.F)
  have rK : ∀ x ∈ Gal D.F, x ^ r ∈ Gal D.K := fun x hx =>
    (N.pow_index_mem (⟨x, hx⟩ : Gal D.F) : _)
  have hp : B.p.Prime := B.fp.out
  have hp2 : Nat.Coprime (r * 2) B.p :=
    Nat.Coprime.mul_left A.cop ((Nat.coprime_primes Nat.prime_two hp).2 (by have := B.h7; omega))
  set n := r * 2
  have hs : ∀ x ∈ Gal D.F, A.ω (x ^ n) = 1 ∧ x ^ n ∈ Gal D.K := fun x hx => by
    rw [pow_mul]
    refine ⟨?_, pow_mem (rK x hx) 2⟩
    rw [sq, A.ωmul _ (pow_mem hx r) _ (pow_mem hx r)]
    rcases A.ωpm (x ^ r) with h | h <;> rw [h] <;> norm_num
  have hgF : g0 ∈ Gal D.F := toF hK hg0
  have hσF : σ ∈ Gal D.F := toF hK' hσ
  obtain ⟨hw, hhK⟩ := hs g0 hgF
  have hu : ((n : ℕ) : ZMod B.p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact (hp.coprime_iff_not_dvd.1 hp2.symm)
  let a : ℕ := (-(A.cc (g0 ^ n)) / (n : ZMod B.p)).val
  obtain ⟨c1, w1⟩ := cc_pow A hσF hσw (n * a)
  have hin : g0 ^ n * σ ^ (n * a) ∈ Gal A.TildeCompositumField := by
    refine gal_sup.2 ⟨mul_mem hhK (pow_mul σ n a ▸ pow_mem (hs σ hσF).2 a), (A.hMt _).2
      ⟨mul_mem (pow_mem hgF n) (pow_mem hσF _), ?_, ?_⟩⟩
    · rw [A.cocyc _ (pow_mem hgF n) _ (pow_mem hσF _), hw, c1, hσc, mul_one, Int.cast_one, one_mul, Nat.cast_mul,
        ZMod.natCast_zmod_val, mul_div_cancel₀ _ hu, add_neg_cancel]
    · rw [A.ωmul _ (pow_mem hgF n) _ (pow_mem hσF _), hw, w1, one_mul]
  have hn : g0 ^ n ∈ Gal K' := by
    have := mul_mem (gal_anti hK'.2 hin) (inv_mem (pow_mem hσ (n * a)))
    rwa [mul_inv_cancel_right] at this
  have hg := zpow_mem hn (Nat.gcdA n B.p)
  have hg' := zpow_mem (hpow g0 hg0) (Nat.gcdB n B.p)
  have := mul_mem hg hg'
  rwa [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← Nat.gcd_eq_gcd_ab, hp2, Nat.cast_one,
    zpow_one] at this

end ArtinGaloisProofs.DescendedBaseChange
