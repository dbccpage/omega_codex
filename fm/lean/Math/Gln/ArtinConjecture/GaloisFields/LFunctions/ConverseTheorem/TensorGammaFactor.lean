import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseTheorem.RealGammaFactor
set_option autoImplicit false
open NumberField Filter Complex
noncomputable section
namespace ArtinGaloisProofs.ConverseTheoremSupercuspidal
open BaseChangeAndInduction SymmetricPowerDeduction TotallyRealFunctoriality.Rx

theorem pr2 (e₁ e₂ k : ℕ) (h : (e₁ + e₂ + k + 1) % 2 = 0) (V : ℂ) :
    MeromorphicEq (fun s => gR e₁ (V + (k : ℂ) / 2) s * gR e₂ (V - (k : ℂ) / 2) s) (fun s => I ^ (k + 1) * ComplexGammaRatio ((k : ℂ) / 2) V s) := by
  have e : ∀ s, gR e₁ (V + (k : ℂ) / 2) s = gR (k + 1 + e₂) (V + (k : ℂ) / 2) s := fun s => by
    rw [realGammaTerm_mod_two, realGammaTerm_mod_two (k + 1 + e₂)]
    congr 1; omega
  exact (MeromorphicEq.of_eq fun s => by rw [e s]).trans (gamma_pair_discrete_series_eq k e₂ V)

theorem realGammaTerm_congr_of_mod_two_eq {e e' : ℕ} (h : e % 2 = e' % 2) (u u' s : ℂ) (hu : u = u') : gR e u s = gR e' u' s := by
  rw [realGammaTerm_mod_two, h, ← realGammaTerm_mod_two, hu]

def tensorRealParam (P Q : ArchimedeanWeilGroup.RealParameter₃) : ArchimedeanWeilGroup.RealParameter₃ := P.bind fun b => Q.bind fun a => (SymmetricPowerDeduction.RI.realWeilTensorDecomposition b.1 a.1).map fun c => (c, b.2 + a.2)

theorem tensorParameter_eq₂ (P Q : ArchimedeanWeilGroup.RealParameter₃) : (SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) P Q : ArchimedeanWeilGroup.RealParameter₃) = tensorRealParam P Q := rfl

theorem tensorRealParam_single (b a : SymmetricPowerDeduction.RI × ℝ) : tensorRealParam {b} {a} = (SymmetricPowerDeduction.RI.realWeilTensorDecomposition b.1 a.1).map fun c => (c, b.2 + a.2) := by
  simp [tensorRealParam]

theorem FactorEquality.symm' {f g : ℂ → ℂ} (h : MeromorphicEq f g) : MeromorphicEq g f := Filter.EventuallyEq.symm h

theorem pairId (b a : SymmetricPowerDeduction.RI × ℝ) (chb cha : List (ℕ × ℂ)) (hb : Valid b chb) (ha : Valid a cha) :
    MeromorphicEq (fun s => realGammaFactor (tensorRealParam {b} {a}) s)
      (fun s => (chb.map fun p => (cha.map fun q => gR (q.1 + p.1) (q.2 + p.2) s).prod).prod) := by
  obtain ⟨rb, xb⟩ := b
  obtain ⟨ra, xa⟩ := a
  rcases hb with ⟨β, tb, e', hb1, hb2, rfl⟩ | ⟨k', tb, e'₁, e'₂, hb1, hb2, rfl⟩ <;>
    rcases ha with ⟨α, ta, e, ha1, ha2, rfl⟩ | ⟨k, ta, e₁, e₂, ha1, ha2, rfl⟩ <;>
    simp only [Prod.mk.injEq, and_true] at hb1 ha1 <;> subst hb1 ha1
  ·
    refine MeromorphicEq.of_eq fun s => ?_
    rw [tensorRealParam_single]
    simp only [SymmetricPowerDeduction.RI.realWeilTensorDecomposition, Multiset.map_singleton, realGammaFactor_singleton, g1_inl, List.map, List.prod_cons, List.prod_nil, mul_one]
    refine realGammaTerm_congr_of_mod_two_eq ?_ _ _ s (by push_cast; ring)
    cases β <;> cases α <;> simp at hb2 ha2 ⊢ <;> omega
  ·
    have L : ∀ s, realGammaFactor (tensorRealParam {(Sum.inl (β, tb), xb)} {(Sum.inr (k, ta), xa)}) s =
        I ^ ((k : ℕ) + 1) * ComplexGammaRatio (((k : ℕ) : ℂ) / 2) (((xb + xa : ℝ) : ℂ) + ((tb + ta : ℝ) : ℂ) * I) s := fun s => by
      rw [tensorRealParam_single]
      simp only [SymmetricPowerDeduction.RI.realWeilTensorDecomposition, Multiset.map_singleton, realGammaFactor_singleton, g1_inr]
    refine (MeromorphicEq.of_eq L).trans ((FactorEquality.symm' (pr2 (e₁ + e') (e₂ + e') k (by omega) _)).trans (MeromorphicEq.of_eq fun s => ?_))
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  ·
    have L : ∀ s, realGammaFactor (tensorRealParam {(Sum.inr (k', tb), xb)} {(Sum.inl (α, ta), xa)}) s =
        I ^ ((k' : ℕ) + 1) * ComplexGammaRatio (((k' : ℕ) : ℂ) / 2) (((xb + xa : ℝ) : ℂ) + ((tb + ta : ℝ) : ℂ) * I) s := fun s => by
      rw [tensorRealParam_single]
      simp only [SymmetricPowerDeduction.RI.realWeilTensorDecomposition, Multiset.map_singleton, realGammaFactor_singleton, g1_inr]
    refine (MeromorphicEq.of_eq L).trans ((FactorEquality.symm' (pr2 (e + e'₁) (e + e'₂) k' (by omega) _)).trans (MeromorphicEq.of_eq fun s => ?_))
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  ·
    set A : ℂ := (xa : ℂ) + ta * I with hA
    set B : ℂ := (xb : ℂ) + tb * I with hB
    have hV : ((xb + xa : ℝ) : ℂ) + ((tb + ta : ℝ) : ℂ) * I = A + B := by rw [hA, hB]; push_cast; ring
    have e0 : ∀ s, realGammaFactor (tensorRealParam {(Sum.inr (k', tb), xb)} {(Sum.inr (k, ta), xa)}) s =
        realGammaFactor ((SymmetricPowerDeduction.RI.D ((k' : ℕ) + k) (tb + ta)).map fun c => (c, xb + xa)) s *
        realGammaFactor ((SymmetricPowerDeduction.RI.D (((k' : ℕ) : ℤ) - (k : ℕ)).natAbs (tb + ta)).map fun c => (c, xb + xa)) s := fun s => by
      rw [tensorRealParam_single]; simp only [SymmetricPowerDeduction.RI.realWeilTensorDecomposition, Multiset.map_add, realGammaFactor_add]
    refine (MeromorphicEq.of_eq e0).trans ((MeromorphicEq.mul (realGammaFactor_discreteSeries _ _ _) (realGammaFactor_discreteSeries _ _ _)).trans ?_)
    simp only [hV]
    have km := k.pos
    have km' := k'.pos
    set m := (k : ℕ) with hm
    set m' := (k' : ℕ) with hm'
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    have q1 : ∀ (c : ℂ) (u v : ℂ), (A + u) + (B + v) = c ↔ A + B + u + v = c := fun c u v => by
      constructor <;> intro h <;> rw [← h] <;> ring
    rcases le_or_gt m m' with hle | hlt
    · have hn : ((m' : ℤ) - m).natAbs = m' - m := by omega
      have X1 := pr2 (e₁ + e'₁) (e₁ + e'₂) m' (by omega) (A + B + (m : ℂ) / 2)
      have X2 := pr2 (e₂ + e'₁) (e₂ + e'₂) m' (by omega) (A + B - (m : ℂ) / 2)
      filter_upwards [X1, X2] with s h1 h2
      have r : ∀ (e : ℕ) (u v : ℂ), gR e ((A + u) + (B + v)) s = gR e (A + B + u + v) s := fun e u v => by
        congr 1; ring
      rw [show A + (m : ℂ) / 2 + (B + (m' : ℂ) / 2) = A + B + (m : ℂ) / 2 + (m' : ℂ) / 2 by ring,
        show A - (m : ℂ) / 2 + (B + (m' : ℂ) / 2) = A + B - (m : ℂ) / 2 + (m' : ℂ) / 2 by ring,
        show A + (m : ℂ) / 2 + (B - (m' : ℂ) / 2) = A + B + (m : ℂ) / 2 - (m' : ℂ) / 2 by ring,
        show A - (m : ℂ) / 2 + (B - (m' : ℂ) / 2) = A + B - (m : ℂ) / 2 - (m' : ℂ) / 2 by ring]
      have R : gR (e₁ + e'₁) (A + B + (m : ℂ) / 2 + (m' : ℂ) / 2) s * gR (e₂ + e'₁) (A + B - (m : ℂ) / 2 + (m' : ℂ) / 2) s *
          (gR (e₁ + e'₂) (A + B + (m : ℂ) / 2 - (m' : ℂ) / 2) s * gR (e₂ + e'₂) (A + B - (m : ℂ) / 2 - (m' : ℂ) / 2) s) =
          (gR (e₁ + e'₁) (A + B + (m : ℂ) / 2 + (m' : ℂ) / 2) s * gR (e₁ + e'₂) (A + B + (m : ℂ) / 2 - (m' : ℂ) / 2) s) *
          (gR (e₂ + e'₁) (A + B - (m : ℂ) / 2 + (m' : ℂ) / 2) s * gR (e₂ + e'₂) (A + B - (m : ℂ) / 2 - (m' : ℂ) / 2) s) := by ring
      rw [R, h1, h2]
      have K := Kc_add_mul_Kc_sub_swap ((m' : ℂ) / 2) ((m : ℂ) / 2) (A + B) s
      rw [hn]
      have c1 : (((m' + m : ℕ) : ℂ) / 2) = (m' : ℂ) / 2 + (m : ℂ) / 2 := by push_cast; ring
      have c2 : (((m' - m : ℕ) : ℂ) / 2) = (m' : ℂ) / 2 - (m : ℂ) / 2 := by rw [Nat.cast_sub hle]; ring
      have c3 : I ^ (m' + m + 1) * I ^ (m' - m + 1) = I ^ (m' + 1) * I ^ (m' + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [c1, c2]
      linear_combination (ComplexGammaRatio ((m' : ℂ) / 2 + (m : ℂ) / 2) (A + B) s *
        ComplexGammaRatio ((m' : ℂ) / 2 - (m : ℂ) / 2) (A + B) s) * c3 - (I ^ (m' + 1) * I ^ (m' + 1)) * K
    · have hn : ((m' : ℤ) - m).natAbs = m - m' := by omega
      have X1 := pr2 (e₁ + e'₁) (e₂ + e'₁) m (by omega) (A + B + (m' : ℂ) / 2)
      have X2 := pr2 (e₁ + e'₂) (e₂ + e'₂) m (by omega) (A + B - (m' : ℂ) / 2)
      filter_upwards [X1, X2] with s h1 h2
      rw [show A + (m : ℂ) / 2 + (B + (m' : ℂ) / 2) = A + B + (m' : ℂ) / 2 + (m : ℂ) / 2 by ring,
        show A - (m : ℂ) / 2 + (B + (m' : ℂ) / 2) = A + B + (m' : ℂ) / 2 - (m : ℂ) / 2 by ring,
        show A + (m : ℂ) / 2 + (B - (m' : ℂ) / 2) = A + B - (m' : ℂ) / 2 + (m : ℂ) / 2 by ring,
        show A - (m : ℂ) / 2 + (B - (m' : ℂ) / 2) = A + B - (m' : ℂ) / 2 - (m : ℂ) / 2 by ring]
      rw [h1, h2]
      have K := Kc_add_mul_Kc_sub_swap ((m : ℂ) / 2) ((m' : ℂ) / 2) (A + B) s
      rw [hn]
      have c1 : (((m' + m : ℕ) : ℂ) / 2) = (m : ℂ) / 2 + (m' : ℂ) / 2 := by push_cast; ring
      have c2 : (((m - m' : ℕ) : ℂ) / 2) = (m : ℂ) / 2 - (m' : ℂ) / 2 := by rw [Nat.cast_sub hlt.le]; ring
      have c3 : I ^ (m' + m + 1) * I ^ (m - m' + 1) = I ^ (m + 1) * I ^ (m + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [c1, c2]
      linear_combination (ComplexGammaRatio ((m : ℂ) / 2 + (m' : ℂ) / 2) (A + B) s *
        ComplexGammaRatio ((m : ℂ) / 2 - (m' : ℂ) / 2) (A + B) s) * c3 - (I ^ (m + 1) * I ^ (m + 1)) * K

end ArtinGaloisProofs.ConverseTheoremSupercuspidal
