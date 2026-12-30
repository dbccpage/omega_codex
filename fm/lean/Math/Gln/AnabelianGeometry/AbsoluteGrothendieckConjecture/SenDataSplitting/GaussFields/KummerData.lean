import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.FixedExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.Existence

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)

def finsetFixingSubgroup₂ (T : Finset G.CC) : Subgroup G.De where
  carrier := {σ | ∀ s ∈ T, σ.1 s = s}
  mul_mem' := fun {σ τ} hσ hτ s hs => by
    change σ.1 (τ.1 s) = s; rw [hτ s hs, hσ s hs]
  one_mem' := fun s _ => rfl
  inv_mem' := fun {σ} hσ s hs => by
    change σ.1.symm s = s
    conv_lhs => rw [← hσ s hs]
    exact σ.1.symm_apply_apply s

theorem exists_genOver_fixes_iff_fixes_finset (hE : GaussFieldAbelConverse.ExtensionStatement) (hD : GaussFieldAbelConverse.IntegralGeneratorDifferentBound) (T : Finset G.CC) (hT : finsetAlgebraicOver G.FF T) :
    ∃ (L : Subfield G.CC) (x : G.CC) (F : Polynomial G.CC) (_ : GaussFieldAbelConverse.GenOver G.FF L x F),
      ∀ σ : G.De, (∀ a ∈ L, σ.1 a = a) ↔ ∀ s ∈ T, σ.1 s = s := by
  obtain ⟨-, L, x, F, hL, -, hfix⟩ := exists_genOver_fixer_eq_natDegree_eq_index G hE hD (finsetFixingSubgroup₂ G T) ⟨T, hT, fun σ h => h⟩
  exact ⟨L, x, F, hL, fun σ => hfix σ⟩

theorem FF_le_of_genOver {L : Subfield G.CC} {x : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x F) :
    G.FF ≤ L := fun a ha => by rw [hL.2.2.2.2]; exact Subfield.subset_closure (Or.inl ha)

def isometricAutFixingInclusion {L : Subfield G.CC} (hFL : G.FF ≤ L) (σ : isometricAutFixing L) : G.De :=
  ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hFL ha)⟩

theorem isKummerData_ext_of_genOver {L : Subfield G.CC} {x : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x F) :
    isKummerData (G.ext hL) (fun n => G.io (eps p n)) G.rt (fun k σ => G.κ k (isometricAutFixingInclusion G (FF_le_of_genOver G hL) σ)) :=
  ⟨GaussFieldAbelConverse.HiggsFieldBound.et_eps_map G.io (isCompatibleRootsOfUnity_eps p), fun i => ⟨(G.kum i).1, fun σ n => (G.kum i).2 (isometricAutFixingInclusion G (FF_le_of_genOver G hL) σ) n⟩⟩

theorem mem_of_fixed_by_isometricAutFixing {L : Subfield G.CC} {x : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x F)
    (c : G.CC) (hc : ∀ σ : isometricAutFixing L, σ.1 c = c) : c ∈ L := by
  have hcl : IsClosed (L : Set G.CC) := isClosed_FF (G.ext hL)
  obtain ⟨y, hy, hxy⟩ := ax_lemma_of_dense_algebraic L hcl G.norm_p (dense_isAlgebraic_of_gaussField_le (G.ext hL) L le_rfl) c 0
    (fun σ hσn hσL => by rw [hc ⟨σ, hσn, hσL⟩, sub_self, norm_zero])
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at hxy
  rw [hxy]; exact hy

theorem eq_zero_of_forall_norm_le_rpow_sub {b : G.CC} (c : ℝ) (h : ∀ k : ℕ, ‖b‖ ≤ (p : ℝ) ^ (c - k)) : b = 0 := by
  by_contra hb
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((p : ℝ) ^ c / ‖b‖) hp1
  have h1 := h k
  rw [Real.rpow_sub (by linarith), Real.rpow_natCast, le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ hb0] at hk
  linarith

theorem toZModPow_eq_zero_iff_pow_dvd (k : ℕ) (a : ℤ_[p]) : PadicInt.toZModPow k a = 0 ↔ (p : ℤ_[p]) ^ k ∣ a := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem gaussField_theta_ne_zero₃ (k : Fin g) : G.θ k ≠ 0 := by
  classical
  intro h0
  have h := G.gauss (MvPolynomial.X k)
  rw [MvPolynomial.eval₂_X, h0, norm_zero] at h
  unfold mvPolynomialGaussNorm at h
  rw [MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X] at h
  simp at h

end AbsoluteGrothendieck.W71.GaussFieldEmbeddings
