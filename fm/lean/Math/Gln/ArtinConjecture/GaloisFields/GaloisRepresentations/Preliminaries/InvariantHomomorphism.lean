import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.b1_b23
open ArtinGalois.Data DworkFamily.St
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

theorem gal_mem {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff k g

theorem gal_anti {k k' : Fld} (h : k ≤ k') {g : AbsGaloisRat} (hg : g ∈ Gal k') : g ∈ Gal k :=
  gal_mem.mpr fun x hx => gal_mem.mp hg x (h hx)

theorem gal_sup {k k' : Fld} {g : AbsGaloisRat} : g ∈ Gal (k ⊔ k') ↔ g ∈ Gal k ∧ g ∈ Gal k' := by
  simp [Gal, IntermediateField.fixingSubgroup_sup]

theorem conj_of_stab {A : Fld} {g : AbsGaloisRat} (hg : ∀ x ∈ A, g⁻¹ x ∈ A) {h : AbsGaloisRat} (hh : h ∈ Gal A) :
    g * h * g⁻¹ ∈ Gal A := gal_mem.mpr fun x hx => by
  show g (h (g⁻¹ x)) = x
  rw [gal_mem.mp hh _ (hg x hx)]
  exact g.apply_symm_apply x

theorem adjoin_stab {S : Set Qb} {g : AbsGaloisRat} (hg : ∀ x ∈ S, g x ∈ IntermediateField.adjoin ℚ S) :
    ∀ x ∈ IntermediateField.adjoin ℚ S, g x ∈ IntermediateField.adjoin ℚ S := by
  intro x hx
  have h : IntermediateField.adjoin ℚ S ≤ (IntermediateField.adjoin ℚ S).comap (g : Qb →ₐ[ℚ] Qb) :=
    IntermediateField.adjoin_le_iff.mpr fun y hy => hg y hy
  exact h hx

theorem sq_spec (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

theorem sqrtField_stable (a : ℚ) (g : AbsGaloisRat) : ∀ x ∈ sqrtF a, g x ∈ sqrtF a := by
  refine adjoin_stab ?_
  rintro x rfl
  have h : g (ArtinGalois.Data.sq a) ^ 2 = ArtinGalois.Data.sq a ^ 2 := by rw [← map_pow, sq_spec, AlgEquiv.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;> rw [h]
  · exact IntermediateField.subset_adjoin _ _ rfl
  · exact neg_mem (IntermediateField.subset_adjoin _ _ rfl)

theorem cyc_stab (e : ℕ) (g : AbsGaloisRat) : ∀ x ∈ cyc e, g x ∈ cyc e :=
  adjoin_stab fun x hx => IntermediateField.subset_adjoin _ _
    (show g x ^ e = 1 by rw [← map_pow, show x ^ e = 1 from hx, map_one])

theorem quad_one_iff (a : ℚ) (g : AbsGaloisRat) : quad a g = 1 ↔ g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a := by
  unfold quad
  split_ifs with h <;> simp [h]

section data
variable {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem k_conj {g h : AbsGaloisRat} (hh : h ∈ Gal d2.k) : g * h * g⁻¹ ∈ Gal d2.k := by
  simp only [I2.k, I2.E, gal_sup] at hh ⊢
  exact ⟨⟨conj_of_stab (fun x hx => sqrtField_stable _ _ x hx) hh.1.1,
    conj_of_stab (fun x hx => sqrtField_stable _ _ x hx) hh.1.2⟩,
    conj_of_stab (fun x hx => sqrtField_stable _ _ x hx) hh.2⟩

theorem base_le (d9 : I9 d8) : d7.frakKPlus ⊔ d1.Q' ≤ d9.F := by
  have h : ∀ i, i ≤ d9.m → d7.frakKPlus ⊔ d1.Q' ≤ d9.t i := by
    intro i
    induction i with
    | zero => exact fun _ => d9.tower.1.ge
    | succ n ih => exact fun hn => (ih (Nat.le_of_succ_le hn)).trans (d9.tower.2 n hn).1.1
  exact h d9.m le_rfl

theorem conj_mem_Gal_Mt (d6 : I6 d5) {g h : AbsGaloisRat} (hg : g ∈ Gal d2.kp) (hh : h ∈ Gal d6.Mt) :
    g * h * g⁻¹ ∈ Gal d6.Mt := by
  obtain ⟨hk, hc, hw⟩ := (d6.hMt h).mp hh
  have w1 : d2.ω (1 : AbsGaloisRat) = 1 := (quad_one_iff _ _).mpr rfl
  have c1 : d6.c 1 = 0 := by
    have h := d6.cocyc 1 (one_mem _) 1 (one_mem _)
    rw [w1, one_mul, Int.cast_one, one_mul] at h
    exact add_eq_left.mp h.symm
  refine (d6.hMt _).mpr ⟨mul_mem (mul_mem hg hk) (inv_mem hg), ?_, ?_⟩
  · have e := d6.cocyc _ hg _ (inv_mem hg)
    rw [mul_inv_cancel, c1] at e
    rw [mul_assoc, d6.cocyc _ hg _ (mul_mem hk (inv_mem hg)), d6.cocyc _ hk _ (inv_mem hg), hc, hw,
      Int.cast_one, one_mul, zero_add]
    exact e.symm
  · refine (quad_one_iff _ _).mpr ?_
    have hs : h ∈ Gal (sqrtF (d2.l1 : ℚ)) := gal_mem.mpr fun x hx => by
      have h0 := (quad_one_iff _ _).mp hw
      have : sqrtF (d2.l1 : ℚ) ≤ IntermediateField.fixedField (Subgroup.zpowers h) := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro y rfl ⟨z, hz⟩
        have : Subgroup.zpowers h ≤ MulAction.stabilizer AbsGaloisRat (ArtinGalois.Data.sq (d2.l1 : ℚ)) :=
          Subgroup.zpowers_le.mpr h0
        exact this hz
      exact this hx ⟨h, Subgroup.mem_zpowers h⟩
    exact gal_mem.mp (conj_of_stab (fun x hx => sqrtField_stable _ _ x hx) hs) _
      (IntermediateField.subset_adjoin _ _ rfl)

theorem conj_mem_gal_sup_dihedralField (d9 : I9 d8) {g h : AbsGaloisRat} (hg : g ∈ Gal d9.F) (hh : h ∈ Gal (d9.K ⊔ d6.Mt)) :
    g * h * g⁻¹ ∈ Gal (d9.K ⊔ d6.Mt) := by
  have hb := gal_sup.mp (gal_anti (base_le d9) hg)
  have hkp : g ∈ Gal d2.kp := gal_anti (d7.st2.1.1.trans (le_sup_left : d7.s2 ≤ d7.s2 ⊔ d7.s3)) hb.1
  simp only [I9.K, Kf, gal_sup] at hh ⊢
  obtain ⟨⟨⟨⟨hL, hk⟩, hF⟩, hcy⟩, hM⟩ := hh
  exact ⟨⟨⟨⟨conj_of_stab (fun x hx => d1.gal _ (inv_mem hb.2) x hx) hL, k_conj hk⟩,
    mul_mem (mul_mem hg hF) (inv_mem hg)⟩, conj_of_stab (fun x hx => cyc_stab _ _ x hx) hcy⟩,
    conj_mem_Gal_Mt d6 hkp hM⟩

theorem F_le (d9 : I9 d8) : d9.F ≤ d9.K ⊔ d6.Mt :=
  ((le_sup_right : d9.F ≤ d1.L ⊔ d2.k ⊔ d9.F).trans le_sup_left).trans le_sup_left

end data

theorem gal_eq_mul {F A B : Fld} (hA : F ≤ A) (hB : F ≤ B) (hinf : B ⊓ A = F)
    (hn : ∀ g ∈ Gal F, ∀ x ∈ B, g x ∈ B) {g : AbsGaloisRat} (hg : g ∈ Gal F) :
    ∃ a ∈ Gal A, ∃ b ∈ Gal B, g = a * b := by
  have hle : Gal A ≤ Subgroup.normalizer (Gal B : Set AbsGaloisRat) := by
    intro a ha
    have haF := gal_anti hA ha
    refine Subgroup.mem_normalizer_iff.mpr fun h => ⟨fun hh => ?_, fun hh => ?_⟩
    · exact conj_of_stab (fun x hx => hn _ (inv_mem haF) x hx) hh
    · have h1 := conj_of_stab (fun x hx => hn _ (inv_mem (inv_mem haF)) x hx) hh
      simpa [mul_assoc] using h1
  have hset : ((Gal A ⊔ Gal B : Subgroup AbsGaloisRat) : Set AbsGaloisRat) = (Gal A : Set AbsGaloisRat) * (Gal B : Set AbsGaloisRat) :=
    Subgroup.coe_mul_of_left_le_normalizer_right _ _ hle
  have hc : IsClosed ((Gal A ⊔ Gal B : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := by
    rw [hset]
    exact ((InfiniteGalois.fixingSubgroup_isClosed A).isCompact.mul
      (InfiniteGalois.fixingSubgroup_isClosed B).isCompact).isClosed
  let H : ClosedSubgroup AbsGaloisRat := ⟨Gal A ⊔ Gal B, hc⟩
  have hfix : IntermediateField.fixedField (Gal A ⊔ Gal B) = F := by
    apply le_antisymm
    · rw [← hinf]
      exact le_inf
        ((IntermediateField.fixedField_antitone (le_sup_right : Gal B ≤ Gal A ⊔ Gal B)).trans_eq
          (InfiniteGalois.fixedField_fixingSubgroup B))
        ((IntermediateField.fixedField_antitone (le_sup_left : Gal A ≤ Gal A ⊔ Gal B)).trans_eq
          (InfiniteGalois.fixedField_fixingSubgroup A))
    · rw [IntermediateField.le_iff_le]
      exact sup_le (fun x hx => gal_anti hA hx) (fun x hx => gal_anti hB hx)
  have hF : Gal F = Gal A ⊔ Gal B := by
    have := InfiniteGalois.fixingSubgroup_fixedField H
    rw [show Gal F = (IntermediateField.fixedField (Gal A ⊔ Gal B)).fixingSubgroup by rw [hfix]; rfl]
    exact this
  have : g ∈ ((Gal A ⊔ Gal B : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := hF ▸ hg
  rw [hset] at this
  obtain ⟨a, ha, b, hb, rfl⟩ := this
  exact ⟨a, ha, b, hb, rfl⟩

theorem inv_of_vanish {F A Ω : Fld} (hA : F ≤ A) (hΩ : F ≤ Ω) (hinf : Ω ⊓ A = F)
    (hn : ∀ g ∈ Gal F, ∀ x ∈ Ω, g x ∈ Ω)
    (hAn : ∀ g ∈ Gal F, ∀ h ∈ Gal A, g * h * g⁻¹ ∈ Gal A)
    {lam : AbsGaloisRat → Ql p} (hl : ∀ a ∈ Gal A, ∀ b ∈ Gal A, lam (a * b) = lam a + lam b)
    (U : Subgroup AbsGaloisRat) (hU : IsOpen (U : Set AbsGaloisRat)) (h0 : ∀ h ∈ U ⊓ Gal (A ⊔ Ω), lam h = 0) :
    IsConjugationInvariant F A lam := by
  have := Subgroup.quotient_finite_of_isOpen U hU
  have := Subgroup.finiteIndex_of_finite_quotient (H := U)
  have hvan : ∀ h ∈ Gal (A ⊔ Ω), lam h = 0 := by
    intro h hh
    obtain ⟨n, hn0, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (H := U) Subgroup.FiniteIndex.index_ne_zero h
    have hA' := (gal_sup.mp hh).1
    have one : lam 1 = 0 := by
      have := hl 1 (one_mem _) 1 (one_mem _)
      rw [one_mul] at this
      exact add_eq_left.mp this.symm
    have e : ∀ m : ℕ, lam (h ^ m) = (m : Ql p) * lam h := by
      intro m
      induction m with
      | zero => simp [one]
      | succ m ih => rw [pow_succ, hl _ (pow_mem hA' m) _ hA', ih]; push_cast; ring
    have hz := h0 _ ⟨hmem, pow_mem hh n⟩
    rw [e] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn0.ne')
  have key : ∀ g ∈ Gal Ω, ∀ h ∈ Gal A, lam (g * h * g⁻¹) = lam h := by
    intro g hg h hh
    have hgF := gal_anti hΩ hg
    have h1 : g * h * g⁻¹ * h⁻¹ ∈ Gal (A ⊔ Ω) := by
      refine gal_sup.mpr ⟨mul_mem (hAn g hgF h hh) (inv_mem hh), ?_⟩
      have h2 : h * g⁻¹ * h⁻¹ ∈ Gal Ω :=
        conj_of_stab (fun x hx => hn _ (inv_mem (gal_anti hA hh)) x hx) (inv_mem hg)
      simpa [mul_assoc] using mul_mem hg h2
    have := hl _ (gal_sup.mp h1).1 h hh
    rw [hvan _ h1, zero_add, inv_mul_cancel_right] at this
    exact this
  intro g hg h hh
  obtain ⟨b, hb, a, ha, rfl⟩ := gal_eq_mul hA hΩ hinf hn hg
  have hbF := gal_anti hA hb
  have h3 : a * h * a⁻¹ ∈ Gal A := hAn a (gal_anti hΩ ha) h hh
  have hx : b * a * h * (b * a)⁻¹ = b * (a * h * a⁻¹) * b⁻¹ := by group
  have e1 := hl _ (mul_mem hb h3) _ (inv_mem hb)
  have e2 := hl _ hb _ h3
  have e3 := hl _ hb _ (inv_mem hb)
  rw [mul_inv_cancel] at e3
  have one : lam 1 = 0 := hvan 1 (one_mem _)
  rw [hx, e1, e2, key a ha h hh]
  linear_combination one - e3

theorem lemma23' {F A Ω : Fld} (hA : F ≤ A) (hΩ : F ≤ Ω) (hinf : Ω ⊓ A = F)
    (hn : ∀ g ∈ Gal F, ∀ x ∈ Ω, g x ∈ Ω)
    (hAn : ∀ g ∈ Gal F, ∀ h ∈ Gal A, g * h * g⁻¹ ∈ Gal A) :
    LemmaB2_3' (p := p) F A Ω := by
  intro lam hlam
  refine ⟨fun hni U hU => ?_, fun g hg hg2 hni y O hO hne => ?_⟩
  · by_contra hc
    push Not at hc
    exact hni (inv_of_vanish hA hΩ hinf hn hAn hlam.1 U hU hc)
  by_contra hc
  push Not at hc
  set μ : AbsGaloisRat → Ql p := fun h => lam h + lam (g * h * g⁻¹) with hμ
  have hl : ∀ a ∈ Gal A, ∀ b ∈ Gal A, μ (a * b) = μ a + μ b := by
    intro a ha b hb
    simp only [hμ]
    rw [hlam.1 a ha b hb, show g * (a * b) * g⁻¹ = g * a * g⁻¹ * (g * b * g⁻¹) by group,
      hlam.1 _ (hAn g hg a ha) _ (hAn g hg b hb)]
    ring
  have hval : ∀ h ∈ O ∩ (Gal (A ⊔ Ω) : Set AbsGaloisRat), μ h + lam (g ^ 2) = y := by
    intro h hh
    have hhA := (gal_sup.mp hh.2).1
    have e : (h * g) ^ 2 = h * (g * h * g⁻¹) * g ^ 2 := by
      rw [pow_two, pow_two]; group
    rw [← hc h hh, e, hlam.1 _ (mul_mem hhA (hAn g hg h hhA)) _ hg2,
      hlam.1 _ hhA _ (hAn g hg h hhA)]
  obtain ⟨x, hxO, hx⟩ := hne
  have hnb : (fun u => x * u) ⁻¹' O ∈ nhds (1 : AbsGaloisRat) :=
    (hO.preimage (continuous_const_mul x)).mem_nhds (by simpa using hxO)
  obtain ⟨E, hEfd, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).mp hnb
  have := hEfd
  refine hni (inv_of_vanish hA hΩ hinf hn hAn hl E.fixingSubgroup
    E.fixingSubgroup_isOpen ?_)
  intro u hu
  have h1 := hval (x * u) ⟨hE hu.1, mul_mem hx hu.2⟩
  rw [← hval x ⟨hxO, hx⟩, hl x (gal_sup.mp hx).1 u (gal_sup.mp hu.2).1] at h1
  linear_combination h1

end ArtinGaloisProofs.b1_b23

namespace ArtinGalois.BNodes2
open ArtinGalois.Data ArtinGaloisProofs.b1_b23

theorem globalDataAuxiliaryProperty_holds : GlobalDataAuxiliaryProperty := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10
  exact lemma23' (F_le d9) d10.hΩ.1 d10.hΩ.2.2.2.2.1 d10.hΩ.2.1
    (fun g hg h hh => conj_mem_gal_sup_dihedralField d9 hg hh)

end ArtinGalois.BNodes2
