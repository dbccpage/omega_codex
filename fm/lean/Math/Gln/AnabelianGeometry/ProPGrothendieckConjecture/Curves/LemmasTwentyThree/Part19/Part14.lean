import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part57
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part40

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.K Topology Subgroup
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q} {B : OpenSubgroup Y.Q} {J J' : Finset Y.Q} {a : ℕ}
theorem filledKernel_le_of_subset (h : J' ⊆ J) : Kf S B J a ≤ Kf S B J' 0 := topologicalClosure_mono (closure_mono (by
  rintro _ ⟨b, i, q, x, n, rfl⟩
  exact ⟨b, i, q, x ^ _, fun ⟨u, z, m, w⟩ => n ⟨u, z, h m, w⟩, by rw [pow_zero p, ite_self, pow_one, map_pow, conj_pow]⟩))
theorem filledKernel_le_ker_retraction {t} (re : RetractsOnUnramifiedPart S t) : Kf S B J a ≤ t.ker := topologicalClosure_minimal _ ((closure_le _).2 (by
  rintro _ ⟨-, i, q, x, -, rfl⟩
  refine pow_mem (PadicInt.denseRange_natCast.induction_on (p := fun x => t (q * S.c i (ofAdd x) * q⁻¹) = 1) x.toAdd (isClosed_eq (re.2.1.1.comp ((continuous_const.mul ((S.c i).continuous.comp continuous_ofAdd)).mul continuous_const)) continuous_const) fun k => ?_) _
  rw [← nsmul_one, ofAdd_nsmul, map_pow, ← conj_pow, map_pow]; exact (congrArg (· ^ k) (re.2.2.1 i q)).trans (one_pow k))) (isClosed_singleton.preimage re.2.1.1)
theorem filledKernel_le_and_normal (h : 2 ≤ γ) : Kf S B J a ≤ B ∧ ((Kf S B J a).subgroupOf B).Normal := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact gr_nm S B J a
theorem cusp_number_le_index : nb S B.toSubgroup ≤ B.toSubgroup.index := by
  have := B.toSubgroup.quotient_finite_of_isOpen B.isOpen
  refine Nat.card_le_card_of_surjective (fun q => Quotient.mk'' q.out⁻¹) fun y => ?_
  obtain ⟨y, rfl⟩ := Quotient.exists_rep y
  obtain ⟨b, e⟩ := QuotientGroup.mk_out_eq_mul B.toSubgroup y⁻¹
  exact ⟨(y⁻¹ :), ((CompatibilityTheory.DoubleCoset.eq B.toSubgroup (S.c 0).toMonoidHom.range ((y⁻¹ : Y.Q) : Y.Q ⧸ B.toSubgroup).out⁻¹ y).2 ⟨b, b.2, 1, one_mem _, by simp [e]⟩ :)⟩
theorem kf_ex (o) : ∃ φ : ℕ, ∀ x, o * S.c 0 (ofAdd x) * o⁻¹ ∈ B ↔ (p : ℤ_[p]) ^ φ ∣ x := by
  have c : Continuous fun x : ℤ_[p] => o * S.c 0 (ofAdd x) * o⁻¹ := (continuous_const.mul ((S.c 0).continuous.comp continuous_ofAdd)).mul continuous_const
  let I : Ideal ℤ_[p] := ⟨⟨⟨{x | o * S.c 0 (ofAdd x) * o⁻¹ ∈ B}, fun a b => by simpa [mul_assoc] using B.toSubgroup.mul_mem a b⟩, by simp⟩, fun y x m => PadicInt.denseRange_natCast.induction_on y
    (B.isClosed.preimage (c.comp (continuous_id.mul continuous_const))) fun k => show _ ∈ B by rw [smul_eq_mul, ← nsmul_eq_mul, ofAdd_nsmul, map_pow, ← conj_pow]; exact pow_mem m k⟩
  have := B.toSubgroup.quotient_finite_of_isOpen B.isOpen
  obtain ⟨n, n0, -, m⟩ := B.toSubgroup.exists_pow_mem_of_index_ne_zero index_ne_zero_of_finite (cu S 0 o)
  obtain ⟨φ, e⟩ := PadicInt.ideal_eq_span_pow_p (s := I) (I.ne_bot_iff.2 ⟨n, show _ ∈ B by rwa [← nsmul_one, ofAdd_nsmul, map_pow, ← conj_pow], Nat.cast_ne_zero.2 n0.ne'⟩)
  exact ⟨φ, fun x => (SetLike.ext_iff.1 e x).trans Ideal.mem_span_singleton⟩
end ProPGrothendieck.CurveTowers.W
