import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.QuaternionEndomorphisms.NoncommutingPair
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.FrobeniusFixedField
noncomputable section
open Classical
namespace PadicSections.G.LtL_T2_G
open PadicSections.B PadicSections.G.LocalCurveModels

section Tor
variable {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F]

theorem tor_facts (hE2 : E2) (hE3 : E3) (hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) (hF : IsFunField κ F) {a : κ} (ha : IsLegendreParameter a)
    {u0 : PtL a F} (hNc : IsNonconstantPoint a u0) (hv : Function.Bijective (vp a u0))
    (hPb : ∀ Q, IsPointPullback a u0 (vp a u0 Q) (Finsupp.single Q 1)) :
    (∀ P, pu a u0 (pl a u0 P) = P) ∧
    ∀ x : Pic κ F, (∃ k : ℕ, k ≠ 0 ∧ k • x = 0) → pl a u0 (pu a u0 x) = x := by
  have hPu := (hE2 κ F a hF ha u0).1
  obtain ⟨-, hPl, -, -⟩ := hE3 κ F a hF ha u0 hNc
  let eV := Equiv.ofBijective _ hv
  have hvQ : ∀ P, vp a u0 (eV.symm P) = P := fun P => eV.apply_symm_apply P
  have hQv : ∀ Q, eV.symm (vp a u0 Q) = Q := fun Q => eV.symm_apply_apply Q
  set Q0 := eV.symm 0 with hQ0
  have hPb' : ∀ P, IsPointPullback a u0 P (Finsupp.single (eV.symm P) 1) := fun P => by
    have h := hPb (eV.symm P); rwa [hvQ] at h
  have hpl : ∀ P, pl a u0 P = QuotientAddGroup.mk (Finsupp.single (eV.symm P) 1 - Finsupp.single Q0 1) :=
    fun P => hPl P _ _ (hPb' P) (hPb' 0)
  have hpupl : ∀ P, pu a u0 (pl a u0 P) = P := by
    intro P
    rw [hpl, QuotientAddGroup.mk_sub, map_sub, hPu, hPu, hvQ, hvQ, sub_zero]
  refine ⟨hpupl, ?_⟩
  have hdeg1 : ∀ V : HPlace κ F, V.deg = 1 := (PadicSections.V.CBaseT_base κ F hF).2.2.2.2.2.1
  have hdegs : ∀ (Q : HPlace κ F) (n : ℤ), degHom κ F (Finsupp.single Q n) = n := by
    intro Q n
    change HDiv.deg (Finsupp.single Q n) = n
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), hdeg1]; simp
  have hdec : ∀ D : HDiv κ F, (QuotientAddGroup.mk D : Pic κ F) =
      pl a u0 (D.sum fun Q n => n • vp a u0 Q) + degHom κ F D • (QuotientAddGroup.mk (Finsupp.single Q0 1) : Pic κ F) := by
    intro D
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add D E hD hE =>
      rw [QuotientAddGroup.mk_add, hD, hE, Finsupp.sum_add_index' (h := fun Q (n : ℤ) => n • vp a u0 Q)
        (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _), map_add, map_add, add_smul]
      abel
    | single Q n =>
      rw [Finsupp.sum_single_index (h := fun Q (n : ℤ) => n • vp a u0 Q) (zero_smul _ _), map_zsmul, hpl, hQv,
        hdegs, QuotientAddGroup.mk_sub, smul_sub, sub_add_cancel, ← QuotientAddGroup.mk_zsmul,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  intro x ⟨k, hk, hkx⟩
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    have hd0 : degHom κ F D = 0 := by
      have hkD : (k : ℤ) • D ∈ Prin κ F := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_zsmul, natCast_zsmul]; exact hkx
      have := hDeg κ F hF _ hkD
      change degHom κ F ((k : ℤ) • D) = 0 at this
      rw [map_zsmul, smul_eq_mul] at this
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (by exact_mod_cast h) hk
      · exact h
    have hD := hdec D
    rw [hd0, zero_smul, add_zero] at hD
    rw [hD, hpupl]

end Tor
section Frob
variable {l : ℕ} {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem constant_extension_self (hl : l.Prime) (hch : CharP κ l) (hκ : IsAlgClosed κ) (hfb : PadicSections.V.IsAlgebraicOverFiniteField κ)
    (hF : IsFunField κ F) : IsConstantFieldExtension₄ l κ F κ F := by
  refine ⟨hl, hch, hκ, hfb, hκ, hF, hF, ⟨?_, ?_⟩, fun c => rfl⟩
  · rw [eq_top_iff]; intro z _
    exact IntermediateField.subset_adjoin _ _ ⟨z, rfl⟩
  · intro s hs; simpa using hs

theorem fix_pow (t : F ≃+* F) {z : F} (h : t z = z) : ∀ M : ℕ, (t ^ M) z = z := by
  intro M
  induction M with
  | zero => rfl
  | succ M ih => rw [pow_succ]; show (t ^ M) (t z) = z; rw [h, ih]

theorem frob_aut (hl : l.Prime) [CharP κ l] [IsAlgClosed κ] (hfb : PadicSections.V.IsAlgebraicOverFiniteField κ) {x y : F}
    (hadj : IntermediateField.adjoin κ {x, y} = ⊤) (e : F →ₐ[κ] F) (hex : e x = x ^ l ^ 2) (hey : e y = y ^ l ^ 2) :
    ∃ s : ConstantPreservingAut₃ κ F, IsFrobeniusWithFiniteOrbits (F := F) (l ^ (2 * 1)) s ∧ s.σ x = x ∧ s.σ y = y := by
  have : CharP F l := charP_of_injective_algebraMap (algebraMap κ F).injective l
  have : ExpChar F l := ExpChar.prime hl
  have hq0 : 0 < l ^ 2 := pow_pos hl.pos 2
  let fq : F →+* F := iterateFrobenius F l 2
  have hfq : ∀ z, fq z = z ^ l ^ 2 := fun z => rfl
  have hsub : ∀ z, fq z ∈ e.fieldRange := by
    let T : IntermediateField κ F := (e.fieldRange.toSubfield.comap fq).toIntermediateField (by
      intro c
      show fq (algebraMap κ F c) ∈ e.fieldRange
      rw [hfq, ← map_pow]; exact ⟨algebraMap κ F (c ^ l ^ 2), e.commutes _⟩)
    have hT : IntermediateField.adjoin κ {x, y} ≤ T := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases hz with rfl | rfl
      · show fq z ∈ e.fieldRange; rw [hfq, ← hex]; exact ⟨z, rfl⟩
      · show fq z ∈ e.fieldRange; rw [hfq, ← hey]; exact ⟨z, rfl⟩
    rw [hadj] at hT
    intro z; exact hT (IntermediateField.mem_top (x := z))
  have hsup : ∀ w, e w ∈ fq.fieldRange := by
    let T : IntermediateField κ F := (fq.fieldRange.comap e.toRingHom).toIntermediateField (by
      intro c
      show e (algebraMap κ F c) ∈ fq.fieldRange
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hq0
      rw [e.commutes, ← hd, map_pow]; exact ⟨algebraMap κ F d, rfl⟩)
    have hT : IntermediateField.adjoin κ {x, y} ≤ T := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases hz with rfl | rfl
      · show e z ∈ fq.fieldRange; rw [hex]; exact ⟨z, rfl⟩
      · show e z ∈ fq.fieldRange; rw [hey]; exact ⟨z, rfl⟩
    rw [hadj] at hT
    intro w; exact hT (IntermediateField.mem_top (x := w))
  let eE := AlgEquiv.ofInjectiveField e
  let sH : F →+* F := eE.symm.toRingHom.comp (fq.codRestrict e.fieldRange hsub)
  have hes : ∀ z, e (sH z) = z ^ l ^ 2 := by
    intro z
    have h1 : eE (sH z) = fq.codRestrict e.fieldRange hsub z := by
      show eE (eE.symm _) = _; exact eE.apply_symm_apply _
    have h2 := congrArg Subtype.val h1
    have h3 : e (sH z) = fq z := by simpa [eE, AlgEquiv.ofInjectiveField] using h2
    rw [h3, hfq]
  have hsurj : Function.Surjective sH := by
    intro w
    obtain ⟨z, hz⟩ := hsup w
    refine ⟨z, e.toRingHom.injective ?_⟩
    show e (sH z) = e w
    rw [hes, ← hfq, hz]
  let σ := RingEquiv.ofBijective sH ⟨sH.injective, hsurj⟩
  have hσ : ∀ z, e (σ z) = z ^ l ^ 2 := hes
  have hσc : ∀ c : κ, σ (algebraMap κ F c) = algebraMap κ F (c ^ l ^ 2) := by
    intro c; apply e.toRingHom.injective
    show e (σ _) = e _
    rw [hσ, e.commutes, map_pow]
  have hσx : σ x = x := e.toRingHom.injective (by show e (σ x) = e x; rw [hσ, hex])
  have hσy : σ y = y := e.toRingHom.injective (by show e (σ y) = e y; rw [hσ, hey])
  have keep : KeepsK (K := κ) σ := fun c => ⟨c ^ l ^ 2, hσc c⟩
  have keep_symm : KeepsK (K := κ) σ.symm := by
    intro c
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hq0
    refine ⟨d, ?_⟩
    rw [RingEquiv.symm_apply_eq, hσc, hd]
  let s : ConstantPreservingAut₃ κ F := ⟨σ, keep, keep_symm⟩
  refine ⟨s, ⟨fun c => by simpa using hσc c, fun z => ⟨⟨σ z, rfl⟩, ?_⟩⟩, hσx, hσy⟩
  let O : IntermediateField κ F :=
    { carrier := {z | ∃ N > 0, (σ ^ N) z = z}
      mul_mem' := by
        rintro z z' ⟨N, hN, h⟩ ⟨M, hM, h'⟩
        refine ⟨N * M, Nat.mul_pos hN hM, ?_⟩
        rw [map_mul, pow_mul, fix_pow _ h, ← pow_mul, mul_comm N M, pow_mul, fix_pow _ h']
      add_mem' := by
        rintro z z' ⟨N, hN, h⟩ ⟨M, hM, h'⟩
        refine ⟨N * M, Nat.mul_pos hN hM, ?_⟩
        rw [map_add, pow_mul, fix_pow _ h, ← pow_mul, mul_comm N M, pow_mul, fix_pow _ h']
      algebraMap_mem' := by
        intro c
        obtain ⟨m, hm, hcm⟩ := PadicSections.G.JacobianFrobeniusFixedField.orbit_fin hl c (hfb c)
        refine ⟨m, hm, ?_⟩
        have hit : ∀ k : ℕ, ∀ c : κ, (σ ^ k) (algebraMap κ F c) = algebraMap κ F (c ^ (l ^ 2) ^ k) := by
          intro k
          induction k with
          | zero => intro c; simp
          | succ k ih =>
            intro c
            rw [pow_succ]; show (σ ^ k) (σ (algebraMap κ F c)) = _
            rw [hσc, ih, ← pow_mul, pow_succ' (l ^ 2) k]
        rw [hit]
        have : c ^ (l ^ 2) ^ m = c := by
          rw [← pow_mul, mul_comm 2 m, pow_mul]
          exact PadicSections.G.JacobianFrobeniusFixedField.pow_iter hcm 2
        rw [this]
      inv_mem' := by
        rintro z ⟨N, hN, h⟩
        exact ⟨N, hN, by rw [map_inv₀, h]⟩ }
  have hO : IntermediateField.adjoin κ {x, y} ≤ O := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨1, one_pos, by simpa using hσx⟩
    · exact ⟨1, one_pos, by simpa using hσy⟩
  rw [hadj] at hO
  obtain ⟨N, hN, h⟩ := hO (IntermediateField.mem_top (x := z))
  exact ⟨N, hN, h⟩

end Frob
section Tb
open PadicSections.G.ArtinSchreierPicard

theorem two_adic (t t' : ℚ_[2]) (h2 : ‖(2 : ℚ_[2]) * t‖ ≤ 1) (h2' : ‖(2 : ℚ_[2]) * t'‖ ≤ 1) (h1 : 1 < ‖t‖)
    (h1' : 1 < ‖t'‖) : ‖t - t'‖ ≤ 1 := by
  set A : ℤ_[2] := ⟨2 * t, h2⟩
  set B : ℤ_[2] := ⟨2 * t', h2'⟩
  have hnd : ∀ (u : ℚ_[2]) (hu : ‖(2 : ℚ_[2]) * u‖ ≤ 1), 1 < ‖u‖ → ¬ ((2 : ℤ_[2]) ∣ (⟨2 * u, hu⟩ : ℤ_[2])) := by
    rintro u hu hu1 ⟨C, hC⟩
    have : (2 : ℚ_[2]) * u = 2 * (C : ℚ_[2]) := by
      have h := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hC
      simp only [PadicInt.coe_mul] at h
      exact_mod_cast h
    have hu' : u = C := mul_left_cancel₀ two_ne_zero this
    rw [hu'] at hu1
    exact absurd (PadicInt.norm_le_one C) (not_le.mpr hu1)
  have hz : ∀ z : ℤ_[2], ¬ (2 : ℤ_[2]) ∣ z → PadicInt.toZMod z = 1 := by
    intro z hz
    have hne : PadicInt.toZMod z ≠ 0 := by
      intro h0
      apply hz
      have : z ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
        rw [← PadicInt.ker_toZMod]; exact h0
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff] at this
      have hlt : ‖z‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one z) this
      exact_mod_cast (PadicInt.norm_lt_one_iff_dvd z).mp hlt
    generalize PadicInt.toZMod z = r at hne
    fin_cases r
    · exact absurd rfl hne
    · rfl
  have hAB : PadicInt.toZMod (A - B) = 0 := by rw [map_sub, hz A (hnd t h2 h1), hz B (hnd t' h2' h1'), sub_self]
  have hmem : A - B ∈ IsLocalRing.maximalIdeal ℤ_[2] := by rw [← PadicInt.ker_toZMod]; exact hAB
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff] at hmem
  have hlt : ‖A - B‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hmem
  obtain ⟨C, hC⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp hlt
  have hC' : (2 : ℚ_[2]) * t - 2 * t' = 2 * (C : ℚ_[2]) := by
    have h := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hC
    simp only [PadicInt.coe_mul, A, B] at h
    exact_mod_cast h
  have : t - t' = C := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℚ_[2]) ≠ 0)
    rw [mul_sub, hC']
  rw [this]; exact PadicInt.norm_le_one C

variable {κ F : Type} [Field κ] [Field F] [Algebra κ F] (T : PicardTorsionBasis 2 κ F)

def TwoAdicMatrixUnit (i j : Fin T.w) : (Fin T.w → ℚ_[2]) →+ (Fin T.w → ℚ_[2]) :=
  (AddMonoidHom.single (fun _ => ℚ_[2]) i).comp (Pi.evalAddMonoidHom (fun _ => ℚ_[2]) j)

theorem matrixUnit_apply_eq_single (i j : Fin T.w) (v : Fin T.w → ℚ_[2]) : TwoAdicMatrixUnit T i j v = Pi.single i (v j) := rfl

theorem norm_matrixUnit_apply_le_one (i j : Fin T.w) (v : Fin T.w → ℚ_[2]) (hv : ∀ k, ‖v k‖ ≤ 1) : ∀ k, ‖TwoAdicMatrixUnit T i j v k‖ ≤ 1 := by
  intro k
  rw [matrixUnit_apply_eq_single]
  by_cases hk : k = i
  · subst hk; simp [hv j]
  · simp [hk]

theorem b_matrixUnit_congr (i j : Fin T.w) {v v' : Fin T.w → ℚ_[2]} (h : T.b v = T.b v') : T.b (TwoAdicMatrixUnit T i j v) = T.b (TwoAdicMatrixUnit T i j v') := by
  have h0 : T.b (v - v') = 0 := by rw [map_sub, h, sub_self]
  have h1 := (T.ker _).mp h0
  have h2 : T.b (TwoAdicMatrixUnit T i j (v - v')) = 0 := (T.ker _).mpr (norm_matrixUnit_apply_le_one T i j _ h1)
  rw [map_sub, map_sub] at h2
  exact sub_eq_zero.mp h2

theorem exists_vector_eq_of_two_primaryComponent (x : AddCommGroup.primaryComponent (Pic κ F) 2) : ∃ v, T.b v = x.1 := by
  obtain ⟨k, hk⟩ := (AddCommGroup.mem_primaryComponent).mp x.2
  exact T.rng x.1 k hk

variable {a : κ}

def twoPrimaryMatrixUnitHom (i j : Fin T.w) (g : Pic κ F →+ Pt a) : AddCommGroup.primaryComponent (Pic κ F) 2 →+ Pt a :=
  AddMonoidHom.mk' (fun x => g (T.b (TwoAdicMatrixUnit T i j (exists_vector_eq_of_two_primaryComponent T x).choose))) (by
    intro x y
    have hx := (exists_vector_eq_of_two_primaryComponent T x).choose_spec
    have hy := (exists_vector_eq_of_two_primaryComponent T y).choose_spec
    have hxy := (exists_vector_eq_of_two_primaryComponent T (x + y)).choose_spec
    have : T.b (exists_vector_eq_of_two_primaryComponent T (x + y)).choose = T.b ((exists_vector_eq_of_two_primaryComponent T x).choose + (exists_vector_eq_of_two_primaryComponent T y).choose) := by
      rw [hxy, map_add, hx, hy]; rfl
    show g (T.b (TwoAdicMatrixUnit T i j (exists_vector_eq_of_two_primaryComponent T (x + y)).choose)) = g (T.b (TwoAdicMatrixUnit T i j (exists_vector_eq_of_two_primaryComponent T x).choose)) + g (T.b (TwoAdicMatrixUnit T i j (exists_vector_eq_of_two_primaryComponent T y).choose))
    rw [b_matrixUnit_congr T i j this, map_add, map_add, map_add])

theorem twoPrimaryMatrixUnitHom_apply (i j : Fin T.w) (g : Pic κ F →+ Pt a) (v : Fin T.w → ℚ_[2])
    (hv : T.b v ∈ AddCommGroup.primaryComponent (Pic κ F) 2) :
    twoPrimaryMatrixUnitHom T i j g ⟨T.b v, hv⟩ = g (T.b (TwoAdicMatrixUnit T i j v)) := by
  show g (T.b (TwoAdicMatrixUnit T i j (exists_vector_eq_of_two_primaryComponent T ⟨T.b v, hv⟩).choose)) = _
  rw [b_matrixUnit_congr T i j ((exists_vector_eq_of_two_primaryComponent T ⟨T.b v, hv⟩).choose_spec)]

theorem w_two (g : Pic κ F →+ Pt a) (p' : Pt a →+ Pic κ F) (hgp : ∀ P, g (p' P) = P) (P1 P2 : Pt a)
    (hP1 : 2 • P1 = 0) (hP2 : 2 • P2 = 0) (h1 : P1 ≠ 0) (h2 : P2 ≠ 0) (h12 : P1 ≠ P2) : 2 ≤ T.w := by
  by_contra hw
  have hss : ∀ i j : Fin T.w, i = j := fun i j => by
    apply Fin.ext; have := i.2; have := j.2; omega
  obtain ⟨v1, hv1⟩ := T.rng (p' P1) 1 (by rw [pow_one, ← map_nsmul, hP1, map_zero])
  obtain ⟨v2, hv2⟩ := T.rng (p' P2) 1 (by rw [pow_one, ← map_nsmul, hP2, map_zero])
  have hb : ∀ (v : Fin T.w → ℚ_[2]) (P : Pt a), T.b v = p' P → 2 • P = 0 → P ≠ 0 →
      (∀ k, ‖(2 : ℚ_[2]) * v k‖ ≤ 1) ∧ ∃ i, 1 < ‖v i‖ := by
    intro v P hv hP hP0
    refine ⟨fun k => ?_, ?_⟩
    · have : T.b (2 • v) = 0 := by rw [map_nsmul, hv, ← map_nsmul, hP, map_zero]
      have := (T.ker _).mp this k
      simpa [nsmul_eq_mul] using this
    · by_contra hc
      push Not at hc
      have : T.b v = 0 := (T.ker v).mpr hc
      apply hP0
      rw [← hgp P, ← hv, this, map_zero]
  obtain ⟨b1, i, hi⟩ := hb v1 P1 hv1 hP1 h1
  obtain ⟨b2, j, hj⟩ := hb v2 P2 hv2 hP2 h2
  have hd : T.b (v1 - v2) = 0 := by
    apply (T.ker _).mpr
    intro k
    have hi' : 1 < ‖v1 k‖ := (hss k i) ▸ hi
    have hj' : 1 < ‖v2 k‖ := (hss k j) ▸ hj
    have := two_adic (v1 k) (v2 k) (b1 k) (b2 k) hi' hj'
    simpa using this
  apply h12
  rw [← hgp P1, ← hgp P2, ← hv1, ← hv2]
  rw [map_sub] at hd
  rw [sub_eq_zero.mp hd]

end Tb
end PadicSections.G.LtL_T2_G
