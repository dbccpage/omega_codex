import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.EffectiveRepresentative

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace GenusZeroPrimaryTrivial

open B CastelnuovoDegreeLemmas

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem eff_zero [IsAlgClosed k] (hF : IsFunField k F) {X : HDiv k F} (h0 : 0 ≤ X)
    (hd : X.deg = 0) : X = 0 := by
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := V.CBaseT_base k F hF
  ext V
  by_contra hne
  have hpos : 0 < X V := lt_of_le_of_ne (h0 V) (Ne.symm hne)
  have hV : V ∈ X.support := Finsupp.mem_support_iff.2 hne
  have : X V * (V.deg : ℤ) ≤ X.deg := by
    unfold HDiv.deg Finsupp.sum
    exact Finset.single_le_sum (f := fun W => X W * (W.deg : ℤ))
      (fun W _ => mul_nonneg (h0 W) (Nat.cast_nonneg _)) hV
  rw [hdeg V] at this
  simp at this
  omega

theorem prim_zero [IsAlgClosed k] (l : ℕ) [hl : Fact l.Prime] (hF : IsFunField k F)
    (hg : IsGenus k F 0) (x : Pic k F) (hx : x ∈ AddCommGroup.primaryComponent (Pic k F) l) :
    x = 0 := by
  obtain ⟨n, hn⟩ := hx
  induction x using QuotientAddGroup.induction_on with
  | H D =>
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hn
  have hdp := V.principal_degree_zero_of_riemannRoch V.CBaseT_base K.riemannRoch_by_repartitions k F hF _ hn
  have hdD : D.deg = 0 := by
    change degHom k F (l ^ n • D) = 0 at hdp
    rw [map_nsmul, nsmul_eq_mul] at hdp
    change degHom k F D = 0
    exact (mul_eq_zero.1 hdp).resolve_left (by exact_mod_cast pow_ne_zero n hl.out.ne_zero)
  obtain ⟨hfd, hle⟩ := hg.1 D
  have h1 : 1 ≤ Module.finrank k (LSp D) := by
    have : (1 : ℤ) ≤ Module.finrank k (LSp D) := by rw [hdD] at hle; simpa using hle
    exact_mod_cast this
  have hne : LSp D ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at h1; omega
  obtain ⟨f, hfm, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨-, hu, hdiv, -, -, -, -⟩ := V.CBaseT_base k F hF
  obtain ⟨E, hE⟩ := hdiv f hf0
  have hin := (K.mem_riemannRochSpace_iff_inL₇ D f).1 hfm
  have h0 : 0 ≤ D + E := by
    intro V
    have := (ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu hE D).1 hin V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply]
    omega
  have hpE : HDiv.deg E = 0 := V.principal_degree_zero_of_riemannRoch V.CBaseT_base K.riemannRoch_by_repartitions k F hF E ⟨f, hf0, hE⟩
  have hdDE : (D + E).deg = 0 := by
    change degHom k F (D + E) = 0
    rw [map_add]
    change HDiv.deg D + HDiv.deg E = 0
    rw [hdD, hpE, add_zero]
  have hz := eff_zero hF h0 hdDE
  have hD : D = -E := eq_neg_of_add_eq_zero_left hz
  rw [QuotientAddGroup.eq_zero_iff, hD]
  exact (Prin k F).neg_mem ⟨f, hf0, hE⟩

end GenusZeroPrimaryTrivial

end PadicSections.G.Mv
