import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.FrobeniusPowers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FrobeniusPowerAction
open ArtinGalois.Fam ArtinGalois.Fam.FrobeniusPowerValuation
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob qN)
open ArtinGalois.Data (LieOverSamePlace Over)

def img (k : Fld) (P : Ideal Zb) : Set (Zb ⧸ P) :=
  Set.range fun y : 𝓞 k => Ideal.Quotient.mk P (algebraMap (𝓞 k) Zb y)

theorem card_img (k : Fld) (P : Ideal Zb) : Nat.card (img k P) = qN k P := by
  have e : img k P = Set.range (Ideal.quotientMap P (algebraMap (𝓞 k) Zb) le_rfl) := by
    ext q; constructor
    · rintro ⟨y, rfl⟩; exact ⟨Ideal.Quotient.mk _ y, Ideal.quotientMap_mk⟩
    · rintro ⟨q', rfl⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q'
      exact ⟨y, Ideal.quotientMap_mk.symm⟩
  rw [e, Nat.card_range_of_injective Ideal.quotientMap_injective]
  rfl

theorem img_mono {k k' : Fld} (h : k ≤ k') (P : Ideal Zb) : img k P ⊆ img k' P := by
  rintro _ ⟨y, rfl⟩
  exact ⟨⟨IntermediateField.inclusion h (y : k),
    (y.2).map ((IntermediateField.inclusion h : k →ₐ[ℚ] k').toRingHom.toIntAlgHom)⟩, rfl⟩

theorem img_eq {k k' : Fld} (h : k ≤ k') (P : Ideal Zb) (hq : qN k P = qN k' P) (h0 : qN k' P ≠ 0) :
    img k P = img k' P := by
  have fin : (img k' P).Finite := by
    have : Finite (img k' P) := Nat.finite_of_card_ne_zero (by rw [card_img]; exact h0)
    exact Set.toFinite _
  refine Set.eq_of_subset_of_ncard_le (img_mono h P) ?_ fin
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, card_img, card_img, hq]

theorem exists_moved {B : Base} {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) :
    ∃ β : 𝓞 B.E, c • algebraMap (𝓞 B.E) Zb β ≠ algebraMap (𝓞 B.E) Zb β := by
  by_contra hne
  push Not at hne
  apply (ArtinGaloisProofs.F8E_8b.cc_E (B := B) hc).1
  refine CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (𝓞 B.E) (⟨x, hx⟩ : B.E)
  have ha : c (((a : B.E)) : Qb) = ((a : B.E) : Qb) := congrArg (fun z : Zb => (z : Qb)) (hne a)
  have hb' : c (((b : B.E)) : Qb) = ((b : B.E) : Qb) := congrArg (fun z : Zb => (z : Qb)) (hne b)
  have ex : x = ((a : B.E) : Qb) / ((b : B.E) : Qb) := by
    have := congrArg (fun z : B.E => (z : Qb)) e
    simpa using this.symm
  rw [ex, map_div₀, ha, hb']

theorem exists_nat_mem {γ : Zb} (h : γ ≠ 0) : ∃ N : ℕ, N ≠ 0 ∧ (N : Zb) ∈ Ideal.span {γ} := by
  have hne := Ideal.comap_ne_bot_of_integral_mem (R := ℤ) h (Ideal.mem_span_singleton_self γ)
    (RingOfIntegers.isIntegral γ)
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨n.natAbs, by omega, ?_⟩
  rw [Ideal.mem_comap] at hn
  rcases Int.natAbs_eq n with e | e
  · rw [e] at hn; simpa using hn
  · rw [e] at hn; simpa [Ideal.neg_mem_iff] using hn


section noX
variable {B : Base} {D : Datum B} (A : F0 D)

theorem omega_mul_self_zmod (g : AbsGaloisRat) : (A.ω g : ZMod B.p) * (A.ω g : ZMod B.p) = 1 := by
  exact_mod_cast congrArg (fun z : ℤ => (z : ZMod B.p)) (omega_mul_self₂ A (g := g))

theorem noX (fdF : FiniteDimensional ℚ D.F) (fdkF : FiniteDimensional ℚ D.kF) (fdK : FiniteDimensional ℚ D.K)
    {P : Ideal Zb} (hP : P.IsMaximal) (hF : (Ine P ≤ Gal D.F ∧ ∀ f, IsFrob ⊥ P f → IsFrob D.F P (f ^ RegularReciprocity.resDeg D.F P) ∧
      ∀ N : ℕ, f ^ N ∈ Gal D.F ↔ RegularReciprocity.resDeg D.F P ∣ N)) (hkF : (Ine P ≤ Gal D.kF ∧ ∀ f, IsFrob ⊥ P f → IsFrob D.kF P (f ^ RegularReciprocity.resDeg D.kF P) ∧
      ∀ N : ℕ, f ^ N ∈ Gal D.kF ↔ RegularReciprocity.resDeg D.kF P ∣ N)) (hK : (Ine P ≤ Gal D.K ∧ ∀ f, IsFrob ⊥ P f → IsFrob D.K P (f ^ RegularReciprocity.resDeg D.K P) ∧
      ∀ N : ℕ, f ^ N ∈ Gal D.K ↔ RegularReciprocity.resDeg D.K P ∣ N))
    (b : 𝓞 B.E) (hγ : A.c0 • algebraMap (𝓞 B.E) Zb b - algebraMap (𝓞 B.E) Zb b ∉ P)
    {f : AbsGaloisRat} (hf : IsFrob D.K P f) (hω : A.ω f = -1) {h : AbsGaloisRat} (hhF : h ∈ Gal D.F) (hhE : h ∉ Gal B.E)
    (hhP : h • P = P) : False := by
  have fdb : FiniteDimensional ℚ (⊥ : Fld) := inferInstance
  obtain ⟨φ0, hφ0⟩ : ∃ f, IsFrob ⊥ P f := ((RegularReciprocity.fFrob ⊥ fdb).1 P hP).2.2.2.1
  have q1 : 1 < qN ⊥ P := ((RegularReciprocity.fFrob ⊥ fdb).1 P hP).1
  have FF := (RegularReciprocity.fFrob D.F fdF).1 P hP
  have eF : qN D.F P = qN ⊥ P ^ RegularReciprocity.resDeg D.F P := FF.2.1
  have ekF : qN D.kF P = qN ⊥ P ^ RegularReciprocity.resDeg D.kF P := ((RegularReciprocity.fFrob D.kF fdkF).1 P hP).2.1
  have eK : qN D.K P = qN ⊥ P ^ RegularReciprocity.resDeg D.K P := ((RegularReciprocity.fFrob D.K fdK).1 P hP).2.1
  have hFkF : D.F ≤ D.kF := le_sup_right
  have φFF : φ0 ^ RegularReciprocity.resDeg D.F P ∈ Gal D.F := ((hF.2 φ0 hφ0).2 _).2 dvd_rfl
  have notkF : φ0 ^ RegularReciprocity.resDeg D.F P ∉ Gal D.kF := by
    intro hin
    have d1 : RegularReciprocity.resDeg D.kF P ∣ RegularReciprocity.resDeg D.F P := ((hkF.2 φ0 hφ0).2 _).1 hin
    have d2 : RegularReciprocity.resDeg D.F P ∣ RegularReciprocity.resDeg D.kF P := (FF.2.2.2.2.1 D.kF fdkF hFkF).1
    have qeq : qN D.F P = qN D.kF P := by rw [eF, ekF, Nat.dvd_antisymm d2 d1]
    have h0 : qN D.kF P ≠ 0 := by rw [ekF]; exact pow_ne_zero _ (by omega)
    have ie := img_eq hFkF P qeq h0
    have hb : Ideal.Quotient.mk P (algebraMap (𝓞 B.E) Zb b) ∈ img D.kF P :=
      img_mono (le_sup_left : B.E ≤ D.kF) P ⟨b, rfl⟩
    rw [← ie] at hb
    obtain ⟨z, hz⟩ := hb
    have hzfix : h • algebraMap (𝓞 D.F) Zb z = algebraMap (𝓞 D.F) Zb z :=
      RingOfIntegers.ext (CharactersWithLocalConditions.mem_Gal.1 hhF _ (z : D.F).2)
    have hd : algebraMap (𝓞 B.E) Zb b - algebraMap (𝓞 D.F) Zb z ∈ P := Ideal.Quotient.eq.1 hz.symm
    have hhd : h • (algebraMap (𝓞 B.E) Zb b - algebraMap (𝓞 D.F) Zb z) ∈ P := by
      rw [← hhP]; exact Ideal.smul_mem_pointwise_smul _ _ _ hd
    have h1 : h • algebraMap (𝓞 B.E) Zb b - algebraMap (𝓞 B.E) Zb b ∈ P := by
      have := P.sub_mem hhd hd
      rw [smul_sub, hzfix] at this
      convert this using 1; ring
    have hc : A.c0⁻¹ * h ∈ Gal B.E := ((ArtinGaloisProofs.F8E_8b.cc_E A.hc0).2 h).resolve_left hhE
    have hβc : h • algebraMap (𝓞 B.E) Zb b = A.c0 • algebraMap (𝓞 B.E) Zb b := by
      apply RingOfIntegers.ext
      have e1 := CharactersWithLocalConditions.mem_Gal.1 hc _ (b : B.E).2
      have e2 : A.c0 ((A.c0⁻¹ * h) ((b : B.E) : Qb)) = h ((b : B.E) : Qb) := by simp [AlgEquiv.mul_apply]
      show h ((b : B.E) : Qb) = A.c0 ((b : B.E) : Qb)
      rw [← e2, e1]
    rw [hβc] at h1; exact hγ h1
  have notE : φ0 ^ RegularReciprocity.resDeg D.F P ∉ Gal B.E := fun hE => notkF (ArtinGaloisProofs.F8E_8b.gal_sup.2 ⟨hE, φFF⟩)
  obtain ⟨m, hm⟩ := (FF.2.2.2.2.1 D.K fdK D.hFK).1
  have sqE : φ0 ^ RegularReciprocity.resDeg D.F P * φ0 ^ RegularReciprocity.resDeg D.F P ∈ Gal B.E := by
    have c1 := ((ArtinGaloisProofs.F8E_8b.cc_E A.hc0).2 (φ0 ^ RegularReciprocity.resDeg D.F P)).resolve_left notE
    have c2 := ((ArtinGaloisProofs.F8E_8b.cc_E A.hc0).2 (φ0 ^ RegularReciprocity.resDeg D.F P)⁻¹).resolve_left
      (fun h => notE (by simpa using inv_mem h))
    have := mul_mem (inv_mem c2) c1
    simpa [mul_assoc] using this
  have φKK : φ0 ^ RegularReciprocity.resDeg D.K P ∈ Gal D.K := ((hK.2 φ0 hφ0).2 _).2 dvd_rfl
  rcases Nat.even_or_odd m with ⟨m', hm'⟩ | ⟨m', hm'⟩
  · have aG : Act P f (qN ⊥ P ^ RegularReciprocity.resDeg D.K P) := eK ▸ hf.2
    have aP : Act P (φ0 ^ RegularReciprocity.resDeg D.K P) (qN ⊥ P ^ RegularReciprocity.resDeg D.K P) := act_pow hφ0.2 _
    have hι := inv_mul_mem_inertia_of_act aG aP
    have pF := gal_F_of_K φKK
    have ιF : (φ0 ^ RegularReciprocity.resDeg D.K P)⁻¹ * f ∈ Gal D.F := mul_mem (inv_mem pF) (gal_F_of_K hf.1)
    have ωι := (omega_eq_one_and_cc_eq_zero_of_mem_inertia₂ A hP hι ιF).1
    have ge : f = φ0 ^ RegularReciprocity.resDeg D.K P * ((φ0 ^ RegularReciprocity.resDeg D.K P)⁻¹ * f) := by group
    have : A.ω f = 1 := by
      rw [ge, A.ωmul _ pF _ ιF, ωι, mul_one, hm, hm', pow_mul, omega_pow₂ A φFF, pow_add, ← mul_pow, omega_mul_self₂,
        one_pow]
    rw [hω] at this; norm_num at this
  · apply notE
    have hKE : φ0 ^ RegularReciprocity.resDeg D.K P ∈ Gal B.E := CharactersWithLocalConditions.Gal_anti D.hEK φKK
    have h2 : (φ0 ^ RegularReciprocity.resDeg D.F P) ^ (2 * m') ∈ Gal B.E := by
      rw [pow_mul, sq]; exact pow_mem sqE m'
    have h3 : (φ0 ^ RegularReciprocity.resDeg D.F P) ^ (2 * m') * φ0 ^ RegularReciprocity.resDeg D.F P ∈ Gal B.E := by
      rw [← pow_succ, ← hm', ← pow_mul, ← hm]; exact hKE
    exact (Subgroup.mul_mem_cancel_left _ h2).1 h3

theorem two_ne : (2 : ZMod B.p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod B.p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have := B.h7; omega

theorem part1 {P : Ideal Zb} (hP : P.IsMaximal) {f : AbsGaloisRat} (hf : IsFrob D.K P f) (hω : A.ω f = -1)
    (bl : InertHeckePolyShape.Blk A f⁻¹) (hinj : Function.Injective bl.x ∧ Function.Injective bl.y ∧
      ∀ k k', bl.x k ≠ bl.y k' ∧ bl.x k ≠ bl.z ∧ bl.y k ≠ bl.z)
    {k k' : Fin B.b} (hkk : k ≠ k') {s : AbsGaloisRat} (hs : s ∈ Gal (D.kF ⊔ A.M))
    (hsP : (A.t (bl.x k'))⁻¹ • P = s • (A.t (bl.x k))⁻¹ • P) : False := by
  have tF : ∀ j, A.t j ∈ Gal D.F := fun j => gal_F_of_K (t_K A j)
  have fF : f ∈ Gal D.F := gal_F_of_K hf.1
  have sF : s ∈ Gal D.F := gal_F_of_L A hs
  have hF : A.t (bl.x k') * s * (A.t (bl.x k))⁻¹ ∈ Gal D.F := mul_mem (mul_mem (tF _) sF) (inv_mem (tF _))
  have hhP : (A.t (bl.x k') * s * (A.t (bl.x k))⁻¹) • P = P := by rw [mul_smul, mul_smul, ← hsP, smul_inv_smul]
  have hu := inv_mul_mem_inertia_of_act (act_conj hf.2 hhP) hf.2
  have hfhF := mul_mem (mul_mem hF fF) (inv_mem hF)
  have ccu := (omega_eq_one_and_cc_eq_zero_of_mem_inertia₂ A hP hu (mul_mem (inv_mem fF) hfhF)).2
  rw [cc_inv_mul A fF hfhF, hω] at ccu
  rw [A.cocyc _ (mul_mem hF fF) _ (inv_mem hF), A.cocyc _ hF _ fF, cc_inv A hF, A.ωmul _ hF _ fF, hω] at ccu
  have ccs : A.cc s = 0 := ((ArtinGaloisProofs.F8E_8b.mem_galoisGroup_dihedralCompositum_iff A).1 hs).2
  have hs' : s = (A.t (bl.x k'))⁻¹ * ((A.t (bl.x k') * s * (A.t (bl.x k))⁻¹) * A.t (bl.x k)) := by group
  rw [hs', cc_inv_mul A (tF _) (mul_mem hF (tF _)), A.cocyc _ hF _ (tF _)] at ccs
  have hb := ((ArtinGaloisProofs.F8E_8b.mem_galoisGroup_dihedralCompositum_iff A).1 (bl.hxy k)).2
  rw [mul_assoc, cc_inv_mul A (tF _) (mul_mem (inv_mem fF) (tF _)), A.cocyc _ (inv_mem fF) _ (tF _), cc_inv A fF,
    omega_inv₂ A fF, hω] at hb
  have w1 := omega_mul_self_zmod A (A.t (bl.x k'))
  have w2 := omega_mul_self_zmod A (A.t (bl.x k))
  have w3 := omega_mul_self_zmod A (A.t (bl.x k') * s * (A.t (bl.x k))⁻¹)
  set e : ZMod B.p := (A.ω (A.t (bl.x k') * s * (A.t (bl.x k))⁻¹) : ZMod B.p) with he
  set η := A.cc (A.t (bl.x k') * s * (A.t (bl.x k))⁻¹)
  set ρ := A.cc f
  set τ := A.cc (A.t (bl.x k))
  set τ' := A.cc (A.t (bl.x k'))
  set τy := A.cc (A.t (bl.y k))
  push_cast at ccu hb
  have E1 : η + e * ρ + e * -1 * -(e * η) - ρ = 0 := by linear_combination -ccu
  have E2 : η + e * τ - τ' = 0 := by linear_combination (A.ω (A.t (bl.x k')) : ZMod B.p) * ccs - (η + e * τ - τ') * w1
  have E3 : ρ - τy - τ = 0 := by linear_combination (A.ω (A.t (bl.x k)) : ZMod B.p) * hb - (ρ - τy - τ) * w2
  have two := two_ne (B := B)
  rcases A.ωpm (A.t (bl.x k') * s * (A.t (bl.x k))⁻¹) with e1 | e1
  · have ee : e = 1 := by rw [he, e1]; norm_num
    rw [ee] at E1 E2
    have hη : η = 0 := by
      have : (2 : ZMod B.p) * η = 0 := by linear_combination E1
      exact (mul_eq_zero.1 this).resolve_left two
    have hin : (A.t (bl.x k))⁻¹ * A.t (bl.x k') ∈ Gal (D.kF ⊔ A.M) := by
      refine (ArtinGaloisProofs.F8E_8b.mem_galoisGroup_dihedralCompositum_iff A).2 ⟨mul_mem (inv_mem (ArtinGaloisProofs.F8E_8b.K_kF (t_K A _))) (ArtinGaloisProofs.F8E_8b.K_kF (t_K A _)), ?_⟩
      rw [cc_inv_mul A (tF _) (tF _)]
      have : τ' - τ = 0 := by linear_combination -E2 + hη
      rw [this, mul_zero]
    exact hkk (hinj.1 (t_inj A hin))
  · have ee : e = -1 := by rw [he, e1]; norm_num
    rw [ee] at E1 E2
    have hη : η = ρ := by
      have : (2 : ZMod B.p) * (η - ρ) = 0 := by linear_combination E1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left two)
    have hin : (A.t (bl.y k))⁻¹ * A.t (bl.x k') ∈ Gal (D.kF ⊔ A.M) := by
      refine (ArtinGaloisProofs.F8E_8b.mem_galoisGroup_dihedralCompositum_iff A).2 ⟨mul_mem (inv_mem (ArtinGaloisProofs.F8E_8b.K_kF (t_K A _))) (ArtinGaloisProofs.F8E_8b.K_kF (t_K A _)), ?_⟩
      rw [cc_inv_mul A (tF _) (tF _)]
      have : τ' - τy = 0 := by linear_combination -E2 + hη + E3
      rw [this, mul_zero]
    exact (hinj.2.2 k' k).1 (t_inj A hin).symm

end noX
end ArtinGaloisProofs.FrobeniusPowerAction
