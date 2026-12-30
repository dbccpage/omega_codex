import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisActionOnSections.RationalTorsionLifts
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.G.ThetaVarieties PadicSections.G.SecondDifference PadicSections.G.QuadraticScaling PadicSections.G.GaloisMultiplierEven PadicSections.G.CharacterRelation PadicSections.G.ThetaRatioMembership PadicSections.G.RationalTorsionLifts

theorem s4_of (hC0 : C0) (hS0c : S0c) (hS0d : S0d) (hS3 : S3) (hDv : Dv) : S4 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT σ
  classical
  obtain ⟨-, -, Q, hQ, hϑ⟩ := hT.o4 σ
  refine ⟨Q, hQ, hϑ, ?_⟩
  rintro n A f - hA ⟨a, A', ha, hpa, rfl, hA', rfl⟩ hf
  have hcl := (hC0 p K k Ω hp hU).1
  have hk := hU.2.1
  have hE := q_even hp hT σ hQ hϑ
  have h2 : 2 ≤ a ^ 2 := le_trans ha (Nat.le_self_pow (by norm_num) a)
  obtain ⟨-, hfin, -⟩ := hDv p K k Ω hp hU h T hT a hpa
  haveI : Fintype (T.TorsionQuotient a) := @Fintype.ofFinite _ hfin
  choose b hbT hbx hbF using basis_ex hC0 hDv hp hU hT hpa
  have hS := hS3 p K k Ω hp hU h T hT (k0 K k Ω) hcl a A' ha hpa hA' b (fun x => ⟨hbT x, hbx x⟩) hbF
  have hmem : f ∈ Submodule.span (k0 K k Ω)
      (Set.range fun x X => T.ϑ (a • X + A' + b x) / T.χx (a • b x) X) := by
    rw [hS.2]; exact Submodule.subset_span hf
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (k0 K k Ω)).1 hmem
  choose r hr hrQ using fun x => q_ratio hC0 hp hU hT σ hQ hϑ hA' (galoisFixed_add₅ T hA' (hbF x))
  have hab : ∀ x, a • b x ∈ T.Λ := hbT
  have hy : ∀ x, -(a • (σ • b x)) ∈ T.Λ := fun x =>
    T.Λ.neg_mem (by rw [← smul_comm]; exact (hT.o4 σ).1 _ (hab x))
  have fx0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun τ _ => smul_zero τ
  have hg'S : ∀ x, (fun Z => T.χx (-(a • (σ • b x))) Z * T.ϑ (a • Z + (σ • A' + σ • b x))) ∈
      T.Sec (k0 K k Ω) (a ^ 2) (σ • (a • A')) := by
    intro x
    have hF : T.IsFixedOverSubfield (k0 K k Ω) (σ • A' + σ • b x) :=
      galoisFixed_add₅ T (galoisFixed_smul_algEquiv hk T σ hA') (galoisFixed_smul_algEquiv hk T σ (hbF x))
    have s1 := (hS0c p K k Ω hp hU h T hT (k0 K k Ω) hcl).2 a (σ • A' + σ • b x) ha hpa hF
    have hFy : T.IsFixedOverSubfield (k0 K k Ω) (-(a • (σ • b x))) := galoisFixed_neg₂ T (galoisFixed_nsmul₅ T (galoisFixed_smul_algEquiv hk T σ (hbF x)) a)
    have s2 := ((hS0c p K k Ω hp hU h T hT (k0 K k Ω) hcl).1 (a ^ 2) (a • (σ • A' + σ • b x)) 0 _ h2
      (galoisFixed_nsmul₅ T hF a) fx0 s1).2.1 _ (hy x) hFy
    have e : a • (σ • A' + σ • b x) + -(a • (σ • b x)) = σ • (a • A') := by
      rw [smul_add, smul_comm σ a A']; abel
    rw [← e]; exact s2
  have hd := hS0d p K k Ω hp hU h T hT (k0 K k Ω) hcl (a ^ 2) (σ • (a • A')) h2 (galoisFixed_smul_algEquiv hk T σ hA)
  refine ⟨∑ x, (σ (c x : Ω) * r x) • fun Z => T.χx (-(a • (σ • b x))) Z * T.ϑ (a • Z + (σ • A' + σ • b x)),
    Finset.sum_induction _ (· ∈ T.Sec (k0 K k Ω) (a ^ 2) (σ • (a • A')))
      (fun f1 f2 h1 h2 => hd.2.1 f1 f2 h1 h2) hd.1
      (fun x _ => hd.2.2 _ (mul_mem (PadicSections.G.ConstantFieldNormal.k0_map hk σ (c x).2) (hr x)) _ (hg'S x)),
    Q A' * (Q 0)⁻¹ ^ (a ^ 2), a • secondDifferenceLeftHom hQ A', ?_⟩
  intro X
  rw [← hc]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, IntermediateField.smul_def, map_sum, map_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hw : a • σ • b x ∈ T.Λ := by rw [← smul_comm]; exact (hT.o4 σ).1 _ (hab x)
  have hσY : a • σ • X + (σ • A' + σ • b x) = σ • (a • X + A' + b x) := by
    rw [smul_add, smul_add, smul_comm σ a X, add_assoc]
  rw [hσY, hϑ, PadicSections.G.RationalTorsionLifts.chi_neg T hw, ← smul_comm σ a (b x), chi_rel hp hT σ hQ hϑ (hab x) X,
    secondDifference_nsmul_right hQ, map_div₀, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  have hη : ((Additive.toMul ((a • secondDifferenceLeftHom hQ A') X) : Ωˣ) : Ω) = (bt Q X A' : Ω) ^ a := by
    simp [secondDifferenceLeftHom]
  rw [hη]
  have H1 := secondDifference_mul_eq Q (a • X) (A' + b x)
  rw [← add_assoc, secondDifference_nsmul_left hQ, secondDifference_add_right hQ] at H1
  push_cast at H1
  have H4 : (((Q 0)⁻¹ : Ωˣ) : Ω) ^ (a ^ 2) * (Q 0 : Ω) ^ (a ^ 2) = 1 := by
    rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  have H1' : (Q (a • X + A' + b x) : Ω) * (Q 0 : Ω) =
      ((bt Q X A' : Ω) * (bt Q X (b x) : Ω)) ^ a * (Q (a • X) : Ω) * (Q (A' + b x) : Ω) := by
    linear_combination -H1
  have key := key_id (Q 0).ne_zero H1' (pow_sq hQ hE X a) (hrQ x).symm H4
  have hB : ((bt Q X (b x) : Ω) ^ a)⁻¹ * (bt Q X (b x) : Ω) ^ a = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ (bt Q X (b x)).ne_zero)
  rw [mul_inv, div_eq_mul_inv]
  linear_combination (σ (c x : Ω) * ((bt Q X (b x) : Ω) ^ a)⁻¹ * (σ (T.χx (a • b x) X))⁻¹ *
      σ (T.ϑ (a • X + A' + b x))) * key
    + (σ (c x : Ω) * (σ (T.χx (a • b x) X))⁻¹ * σ (T.ϑ (a • X + A' + b x)) * (Q A' : Ω) *
      (((Q 0)⁻¹ : Ωˣ) : Ω) ^ (a ^ 2) * (bt Q X A' : Ω) ^ a * (Q X : Ω) ^ (a ^ 2)) * hB

end PadicSections.G.ZarhinThetaJacobians
