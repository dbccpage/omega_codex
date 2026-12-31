import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MackeyFormulaFamilies
open ArtinGalois.Par ArtinGalois.BaseChangeIntermediate ArtinGalois.Aut
open NumberField.InfinitePlace (mk)
open NumberField.ComplexEmbedding (conjugate)

def conjugateComplexParameter (P : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := P.map fun a => (-a.1, a.2)

theorem conjugateComplexParameter_involutive (P : Multiset (ℤ × ℂ)) : conjugateComplexParameter (conjugateComplexParameter P) = P := by
  simp [conjugateComplexParameter, Multiset.map_map]

theorem conjugateComplexParameter_resRealComplex (P : Multiset (SymmetricPowerDeduction.RI × ℝ)) : conjugateComplexParameter (AutomorphicRepresentationsGL.restrictRealParameterToComplex P) = AutomorphicRepresentationsGL.restrictRealParameterToComplex P := by
  unfold conjugateComplexParameter AutomorphicRepresentationsGL.restrictRealParameterToComplex
  rw [Multiset.map_bind]
  congr 1
  funext a
  rcases a with ⟨c | c, r⟩
  · simp
  · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, neg_neg]
    exact Multiset.cons_swap _ _ _

theorem weilInductionComplexReal_conjugateComplexParameter (P : Multiset (ℤ × ℂ)) : AutomorphicRepresentationsGL.weilInductionComplexReal (conjugateComplexParameter P) = AutomorphicRepresentationsGL.weilInductionComplexReal P := by
  unfold conjugateComplexParameter AutomorphicRepresentationsGL.weilInductionComplexReal
  rw [Multiset.bind_map]
  congr 1
  funext a
  simp [Int.natAbs_neg]

theorem resRC_weilInductionComplexReal_one (a : ℤ × ℂ) :
    AutomorphicRepresentationsGL.restrictRealParameterToComplex ((SymmetricPowerDeduction.RI.D a.1.natAbs a.2.im).map fun c => (c, a.2.re)) = {a} + {(-a.1, a.2)} := by
  obtain ⟨k, z⟩ := a
  have hz : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z := Complex.re_add_im z
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have h0 : 0 < k.natAbs := Int.natAbs_pos.2 hk.ne
    have hab : ((k.natAbs : ℕ) : ℤ) = -k := by omega
    simp only [SymmetricPowerDeduction.RI.D, dif_pos h0, AutomorphicRepresentationsGL.restrictRealParameterToComplex, Multiset.map_singleton, Multiset.singleton_bind, hz]
    simp only [PNat.mk_coe, hab, neg_neg]
    exact Multiset.cons_swap _ _ _
  · simp only [SymmetricPowerDeduction.RI.D, Int.natAbs_zero, lt_irrefl, AutomorphicRepresentationsGL.restrictRealParameterToComplex]
    simp [hz]
  · have h0 : 0 < k.natAbs := Int.natAbs_pos.2 hk.ne'
    have hab : ((k.natAbs : ℕ) : ℤ) = k := by omega
    simp only [SymmetricPowerDeduction.RI.D, dif_pos h0, AutomorphicRepresentationsGL.restrictRealParameterToComplex, Multiset.map_singleton, Multiset.singleton_bind, hz]
    simp only [PNat.mk_coe, hab]
    rw [Multiset.singleton_add]
    rfl

theorem resRC_weilInductionComplexReal (P : Multiset (ℤ × ℂ)) : AutomorphicRepresentationsGL.restrictRealParameterToComplex (AutomorphicRepresentationsGL.weilInductionComplexReal P) = P + conjugateComplexParameter P := by
  have h1 : AutomorphicRepresentationsGL.restrictRealParameterToComplex (AutomorphicRepresentationsGL.weilInductionComplexReal P) = P.bind fun a => {a} + {(-a.1, a.2)} := by
    rw [← funext resRC_weilInductionComplexReal_one]
    unfold AutomorphicRepresentationsGL.weilInductionComplexReal AutomorphicRepresentationsGL.restrictRealParameterToComplex
    rw [Multiset.bind_assoc]
  rw [h1, Multiset.bind_add, Multiset.bind_singleton, Multiset.bind_singleton, Multiset.map_id']
  rfl

section one
variable {K : Type} [Field K] [NumberField K]

def ComplexParameterAtEmbedding (φ : Fam K) (σ : K →+* ℂ) : Multiset (ℤ × ℂ) :=
  if h : (mk σ).IsReal then AutomorphicRepresentationsGL.restrictRealParameterToComplex (φ.re _ h)
  else if σ = (mk σ).embedding then φ.co _ (InfinitePlace.not_isReal_iff_isComplex.1 h)
  else conjugateComplexParameter (φ.co _ (InfinitePlace.not_isReal_iff_isComplex.1 h))

def R2 (φ : Fam K) (σ : K →+* ℂ) : Multiset (SymmetricPowerDeduction.RI × ℝ) :=
  if h : (mk σ).IsReal then 2 • φ.re _ h else AutomorphicRepresentationsGL.weilInductionComplexReal (φ.co _ (InfinitePlace.not_isReal_iff_isComplex.1 h))

theorem re_congr (φ : Fam K) {u u' : InfinitePlace K} (e : u = u') (h : u.IsReal) (h' : u'.IsReal) :
    φ.re u h = φ.re u' h' := by subst e; rfl

theorem co_congr (φ : Fam K) {u u' : InfinitePlace K} (e : u = u') (h : u.IsComplex) (h' : u'.IsComplex) :
    φ.co u h = φ.co u' h' := by subst e; rfl

theorem Cp_eq_resRC_of_isReal (φ : Fam K) (σ : K →+* ℂ) (h : (mk σ).IsReal) : ComplexParameterAtEmbedding φ σ = AutomorphicRepresentationsGL.restrictRealParameterToComplex (φ.re _ h) := by
  rw [ComplexParameterAtEmbedding, dif_pos h]

theorem Cp_embedding_of_isComplex (φ : Fam K) (u : InfinitePlace K) (hu : u.IsComplex) : ComplexParameterAtEmbedding φ u.embedding = φ.co u hu := by
  have hm := InfinitePlace.mk_embedding u
  have hnr : ¬ (mk u.embedding).IsReal := by rw [hm]; exact InfinitePlace.not_isReal_iff_isComplex.2 hu
  rw [ComplexParameterAtEmbedding, dif_neg hnr, if_pos (by rw [hm])]
  exact co_congr φ hm _ _

omit [NumberField K] in
theorem conj_ne (σ : K →+* ℂ) (h : ¬ (mk σ).IsReal) : conjugate σ ≠ σ := fun e =>
  h (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 e))

theorem Cp_conjugate_eq_flipC (φ : Fam K) (σ : K →+* ℂ) : ComplexParameterAtEmbedding φ (conjugate σ) = conjugateComplexParameter (ComplexParameterAtEmbedding φ σ) := by
  have hm := InfinitePlace.mk_conjugate_eq σ
  by_cases h : (mk σ).IsReal
  · have h' : (mk (conjugate σ)).IsReal := by rw [hm]; exact h
    rw [Cp_eq_resRC_of_isReal _ _ h, Cp_eq_resRC_of_isReal _ _ h', conjugateComplexParameter_resRealComplex, re_congr φ hm]
  · have h' : ¬ (mk (conjugate σ)).IsReal := by rw [hm]; exact h
    have hne := conj_ne σ h
    rw [ComplexParameterAtEmbedding, ComplexParameterAtEmbedding, dif_neg h, dif_neg h']
    rcases InfinitePlace.embedding_mk_eq σ with e | e
    · have e' : conjugate σ ≠ (mk (conjugate σ)).embedding := by rw [hm, e]; exact hne
      rw [if_neg e', if_pos e.symm]
      exact congrArg conjugateComplexParameter (co_congr φ hm _ _)
    · have e' : conjugate σ = (mk (conjugate σ)).embedding := by rw [hm, e]
      have e'' : σ ≠ (mk σ).embedding := by rw [e]; exact hne.symm
      rw [if_pos e', if_neg e'', conjugateComplexParameter_involutive]
      exact co_congr φ hm _ _

theorem R2_conj (φ : Fam K) (σ : K →+* ℂ) : R2 φ (conjugate σ) = R2 φ σ := by
  have hm := InfinitePlace.mk_conjugate_eq σ
  by_cases h : (mk σ).IsReal
  · have h' : (mk (conjugate σ)).IsReal := by rw [hm]; exact h
    rw [R2, R2, dif_pos h, dif_pos h', re_congr φ hm]
  · have h' : ¬ (mk (conjugate σ)).IsReal := by rw [hm]; exact h
    rw [R2, R2, dif_neg h, dif_neg h', co_congr φ hm]

end one
end ArtinGaloisProofs.MackeyFormulaFamilies
