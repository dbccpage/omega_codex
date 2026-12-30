import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePointWeights.CMUnramified

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Classical Pointwise NumberField
open NumberField DworkFamily.St
open ArtinGalois.Data (Cosets sqrtF I1 I2 I3 I4 I5 I6 I7 I8)
open ArtinGaloisProofs.InducedHodgeTateWeightStep ArtinGaloisProofs.InducedRepresentationBreaks
noncomputable section
namespace ArtinGaloisProofs.VertexLabelsAndWeights

theorem pow_degree_mem_gal_of_step {F F' : Fld} [FiniteDimensional ℚ F] (hs : ArtinGalois.Data.CycStep F F') {d : ℕ}
    (hd : Module.finrank ℚ F' = d * Module.finrank ℚ F) {x : AbsGaloisRat} (hx : x ∈ Gal F) : x ^ d ∈ Gal F' := by
  have hle : Gal F' ≤ Gal F := gal_le hs.1
  haveI : FiniteDimensional ℚ F' := hs.2.1
  have hstab := hs.2.2.2.2.2.1
  haveI hN : ((Gal F').subgroupOf (Gal F)).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    refine gal_iff.2 fun y hy => ?_
    have h1 : (g : AbsGaloisRat)⁻¹ y ∈ F' := hstab _ (inv_mem g.2) y hy
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, gal_iff.1 hn _ h1, ← AlgEquiv.mul_apply, mul_inv_cancel,
      AlgEquiv.one_apply]⟩
  have hidx : ((Gal F').subgroupOf (Gal F)).index = d := by
    have e1 := Subgroup.relIndex_mul_index hle
    have f1 := IntermediateField.finrank_eq_fixingSubgroup_index (L := F)
    have f2 := IntermediateField.finrank_eq_fixingSubgroup_index (L := F')
    rw [show (Gal F).index = Module.finrank ℚ F from f1.symm, show (Gal F').index = Module.finrank ℚ F' from f2.symm,
      hd] at e1
    exact Nat.eq_of_mul_eq_mul_right (Module.finrank_pos : 0 < Module.finrank ℚ F) e1
  have := Subgroup.pow_index_mem ((Gal F').subgroupOf (Gal F)) ⟨x, hx⟩
  rw [hidx, Subgroup.mem_subgroupOf] at this
  simpa using this

theorem sq_gal (a : ℚ) (x : AbsGaloisRat) : x ^ 2 ∈ Gal (sqrtF a) := mem_gal_sqrtField_iff₃.2 (by
  rw [pow_two, AlgEquiv.mul_apply]
  rcases apply_sqrt_eq_or_eq_neg₂ a x with e | e <;> simp [e])

theorem cos_holds : CosAll := by
  intro p _ d1 d2 d3 d4 d5 d6 d7
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have om1 : ∀ x ∈ Gal (sqrtF (d2.l1 : ℚ)), d2.ω x = 1 := fun x hx => by
    unfold I2.ω ArtinGalois.Data.quad; rw [if_pos (mem_gal_sqrtField_iff₃.1 hx)]
  have c1 : d6.c 1 = 0 := by
    have h := d6.cocyc 1 (one_mem _) 1 (one_mem _)
    rw [mul_one, I2.ω, ArtinGalois.Data.quad, if_pos (AlgEquiv.one_apply _), Int.cast_one, one_mul] at h
    exact left_eq_add.1 h
  have cmul : ∀ a ∈ Gal d2.kp, a ∈ Gal (sqrtF (d2.l1 : ℚ)) → ∀ b ∈ Gal d2.kp,
      d6.c (a * b) = d6.c a + d6.c b := fun a ha hl b hb => by
    rw [d6.cocyc a ha b hb, om1 a hl, Int.cast_one, one_mul]
  have cinv : ∀ a ∈ Gal d2.kp, a ∈ Gal (sqrtF (d2.l1 : ℚ)) → d6.c a⁻¹ = - d6.c a := fun a ha hl => by
    have := cmul a⁻¹ (inv_mem ha) (inv_mem hl) a ha
    rw [inv_mul_cancel, c1] at this
    linear_combination -this
  have cpow : ∀ a ∈ Gal d2.kp, a ∈ Gal (sqrtF (d2.l1 : ℚ)) → ∀ n : ℕ, d6.c (a ^ n) = n * d6.c a :=
    fun a ha hl n => by
      induction n with
      | zero => simp [c1]
      | succ n ih =>
        rw [pow_succ, cmul _ (pow_mem ha n) (pow_mem hl n) a ha, ih]
        push_cast; ring
  obtain ⟨g1, hg1, cg1, wg1⟩ := d6.onto 1 1 (Or.inl rfl)
  have hl1 : g1 ∈ Gal (sqrtF (d2.l1 : ℚ)) := mem_gal_sqrtField_iff₃.2 (by
    by_contra h
    have : d2.ω g1 = -1 := by unfold I2.ω ArtinGalois.Data.quad; rw [if_neg h]
    rw [this] at wg1
    norm_num at wg1)
  have hk : ∀ x : AbsGaloisRat, x ^ 2 ∈ Gal d2.k := fun x => by
    show x ^ 2 ∈ Gal (sqrtF _ ⊔ sqrtF _ ⊔ sqrtF _)
    exact gal_sup.2 ⟨gal_sup.2 ⟨sq_gal _ x, sq_gal _ x⟩, sq_gal _ x⟩
  have h3 : g1 ^ d7.n0 ∈ Gal d7.s3 := pow_degree_mem_gal_of_step d7.st3.1 d7.deg3 hg1
  have h2 : (g1 ^ d7.n0) ^ 2 ∈ Gal d7.s2 := pow_degree_mem_gal_of_step d7.st2.1 d7.deg2 (pow_mem hg1 _)
  have e0 : g1 ^ (4 * d7.n0) = ((g1 ^ d7.n0) ^ 2) ^ 2 := by rw [← pow_mul, ← pow_mul]; ring_nf
  set g0 := g1 ^ (4 * d7.n0) with hg0
  have hkp0 : g0 ∈ Gal d2.kp := pow_mem hg1 _
  have hl0 : g0 ∈ Gal (sqrtF (d2.l1 : ℚ)) := pow_mem hl1 _
  have hkk0 : g0 ∈ Gal d7.kk := by
    rw [e0]
    exact gal_sup.2 ⟨hk _, gal_sup.2 ⟨pow_mem h2 2, pow_mem (pow_mem h3 2) 2⟩⟩
  have cg0 : d6.c g0 = ((4 * d7.n0 : ℕ) : ZMod p) := by rw [hg0, cpow g1 hg1 hl1, cg1, mul_one]
  have ht : ((4 * d7.n0 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff _ _).1 h
    have hp : p.Prime := Fact.out
    rcases (Nat.Prime.dvd_mul hp).1 hd with h4 | hn
    · have := Nat.le_of_dvd (by norm_num) h4
      have := d3.ge7
      omega
    · rcases d7.n0p.eq_one_or_self_of_dvd p hn with e | e
      · exact hp.one_lt.ne' e
      · have := d7.p_lt_n0
        omega
  let s : Fin p → AbsGaloisRat := fun a => g0 ^ (((a.val : ZMod p) * ((4 * d7.n0 : ℕ) : ZMod p)⁻¹).val)
  have hs_kk : ∀ a, s a ∈ Gal d7.kk := fun a => pow_mem hkk0 _
  have hs_kp : ∀ a, s a ∈ Gal d2.kp := fun a => pow_mem hkp0 _
  have hs_l1 : ∀ a, s a ∈ Gal (sqrtF (d2.l1 : ℚ)) := fun a => pow_mem hl0 _
  have cs : ∀ a, d6.c (s a) = (a.val : ZMod p) := fun a => by
    show d6.c (g0 ^ _) = _
    rw [cpow g0 hkp0 hl0, cg0, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ht, mul_one]
  refine ⟨s, ⟨hs_kk, fun a b h => ?_, fun g hg => ?_⟩⟩
  · have hM := (gal_sup.1 h).2
    have c0 := ((d6.hM _).1 hM).2
    rw [cmul _ (inv_mem (hs_kp a)) (inv_mem (hs_l1 a)) _ (hs_kp b), cinv _ (hs_kp a) (hs_l1 a), cs, cs] at c0
    have e : ((a.val : ℕ) : ZMod p) = (b.val : ℕ) := by linear_combination -c0
    apply Fin.ext
    have := congrArg ZMod.val e
    rwa [ZMod.val_cast_of_lt a.isLt, ZMod.val_cast_of_lt b.isLt] at this
  · have hgp : g ∈ Gal d2.kp := gal_le (plusField_le_extensionField d7) hg
    refine ⟨⟨(d6.c g).val, ZMod.val_lt _⟩, gal_sup.2 ⟨mul_mem (inv_mem (hs_kk _)) hg,
      (d6.hM _).2 ⟨mul_mem (inv_mem (hs_kp _)) hgp, ?_⟩⟩⟩
    rw [d6.cocyc _ (inv_mem (hs_kp _)) _ hgp, om1 _ (inv_mem (hs_l1 _)), Int.cast_one, one_mul,
      cinv _ (hs_kp _) (hs_l1 _), cs]
    simp

end ArtinGaloisProofs.VertexLabelsAndWeights
