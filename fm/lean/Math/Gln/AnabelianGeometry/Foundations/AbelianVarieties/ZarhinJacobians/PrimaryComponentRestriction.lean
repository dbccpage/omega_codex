import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.PrimaryComponentMap

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

def primaryComponentCodRestrict {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] (l : ℕ)
    [Fact l.Prime] (φ : AddCommGroup.primaryComponent (Pic k F) l →+ Pic k F') :
    AddCommGroup.primaryComponent (Pic k F) l →+ AddCommGroup.primaryComponent (Pic k F') l :=
  φ.codRestrict (AddCommGroup.primaryComponent (Pic k F') l) fun x => by
    obtain ⟨m, hm⟩ := torsion_exists_pow_smul_eq_zero_of_mem_primaryComponent l (x : Pic k F) x.2
    refine mem_primaryComponent_of_pow_smul_eq_zero l (φ x) m ?_
    have h1 : l ^ m • x = 0 := Subtype.ext (by simpa using hm)
    rw [← map_nsmul, h1, map_zero]

theorem primaryComponentCodRestrict_apply {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    (l : ℕ) [Fact l.Prime] (φ : AddCommGroup.primaryComponent (Pic k F) l →+ Pic k F') (x) :
    ((primaryComponentCodRestrict l φ x : AddCommGroup.primaryComponent (Pic k F') l) : Pic k F') = φ x := rfl

theorem pic_push_mem_primaryComponent {k F : Type} [Field k] [Field F] [Algebra k F] (l : ℕ) [Fact l.Prime]
    (s : ConstantPreservingAut₃ k F) (x : AddCommGroup.primaryComponent (Pic k F) l) :
    Pic.push s x.1 ∈ AddCommGroup.primaryComponent (Pic k F) l := by
  obtain ⟨m, hm⟩ := torsion_exists_pow_smul_eq_zero_of_mem_primaryComponent l (x : Pic k F) x.2
  exact mem_primaryComponent_of_pow_smul_eq_zero l _ m (by rw [← map_nsmul, hm, map_zero])

theorem jacobian_map_galois_equivariant {K K₂ k Ω F F' : Type} [Field K] [Field K₂] [Field k] [Field Ω] [Field F]
    [Field F'] [Algebra K k] [Algebra k F] [Algebra k F'] [Algebra K₂ Ω] (l : ℕ) [Fact l.Prime]
    (T T' : ThetaVarietyData K₂ Ω) (F₀ : Subfield F) (F₀' : Subfield F')
    (φ : AddCommGroup.primaryComponent (Pic k F) l →+ Pic k F') (hφ : IsGaloisEquivariantPicHom (K := K) l F₀ F₀' φ)
    (τ : AddCommGroup.primaryComponent (Pic k F) l ≃+ AddCommGroup.primaryComponent (ThetaQuotientGroup T) l)
    (τ' : AddCommGroup.primaryComponent (Pic k F') l ≃+ AddCommGroup.primaryComponent (ThetaQuotientGroup T') l)
    (σ : Ω ≃ₐ[K₂] Ω) (dK : k ≃ₐ[K] k) (s : ConstantPreservingAut₃ k F) (s' : ConstantPreservingAut₃ k F') (hs : FixesSubfieldActsOnConstants F₀ dK s)
    (hs' : FixesSubfieldActsOnConstants F₀' dK s')
    (h3 : ∀ (x y : AddCommGroup.primaryComponent (Pic k F) l) (X : T.M),
          y.1 = Pic.push s x.1 → ((τ x : ThetaQuotientGroup T)) = cl T X → ((τ y : ThetaQuotientGroup T)) = cl T (σ • X))
    (h3' : ∀ (x y : AddCommGroup.primaryComponent (Pic k F') l) (X : T'.M),
          y.1 = Pic.push s' x.1 → ((τ' x : ThetaQuotientGroup T')) = cl T' X → ((τ' y : ThetaQuotientGroup T')) = cl T' (σ • X))
    (y z : AddCommGroup.primaryComponent (ThetaQuotientGroup T) l) (X : T.M) (X' : T'.M)
    (hy : (y : ThetaQuotientGroup T) = cl T X) (hz : (z : ThetaQuotientGroup T) = cl T (σ • X))
    (hψy : ((τ' (primaryComponentCodRestrict l φ (τ.symm y)) : ThetaQuotientGroup T')) = cl T' X') :
    ((τ' (primaryComponentCodRestrict l φ (τ.symm z)) : ThetaQuotientGroup T')) = cl T' (σ • X') := by
  set x := τ.symm y with hxdef
  have hx : ((τ x : ThetaQuotientGroup T)) = cl T X := by rw [hxdef, τ.apply_symm_apply]; exact hy
  let y0 : AddCommGroup.primaryComponent (Pic k F) l := ⟨Pic.push s x.1, pic_push_mem_primaryComponent l s x⟩
  have h0 := h3 x y0 X rfl hx
  have hz' : τ.symm z = y0 := by
    apply τ.injective
    rw [τ.apply_symm_apply]
    exact Subtype.ext (hz.trans h0.symm)
  rw [hz']
  refine h3' (primaryComponentCodRestrict l φ x) (primaryComponentCodRestrict l φ y0) X' ?_ hψy
  rw [primaryComponentCodRestrict_apply, primaryComponentCodRestrict_apply]
  exact hφ dK s s' hs hs' x y0 rfl

theorem zKOfD_fin {K₂ k Ω F F' : Type} [Field K₂] [Field k] [IsAlgClosed k] [Field Ω] [Field F]
    [Field F'] [Algebra k F] [Algebra k F'] [Algebra K₂ Ω] (p l : ℕ) [Fact l.Prime] (hp : p.Prime)
    (hlp : l ≠ p) (hCg : CorrespondenceKeepsDegreeZero) (hF : IsFunField k F) (hF' : IsFunField k F')
    (T T' : ThetaVarietyData K₂ Ω) (C C' : Cv K₂ Ω) (e : HPlace k F → C.CurvePlace₂) (e' : HPlace k F' → C'.CurvePlace₂)
    (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (iJ' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F))
    (hdeg : ∀ D : HDiv k F, HDiv.deg (Finsupp.mapDomain e D : C.Dv) = HDiv.deg D)
    (hdeg' : ∀ D : HDiv k F', HDiv.deg (Finsupp.mapDomain e' D : C'.Dv) = HDiv.deg D)
    (φ : AddCommGroup.primaryComponent (Pic k F) l →+ Pic k F')
    (τ : AddCommGroup.primaryComponent (Pic k F) l ≃+ AddCommGroup.primaryComponent (ThetaQuotientGroup T) l)
    (τ' : AddCommGroup.primaryComponent (Pic k F') l ≃+ AddCommGroup.primaryComponent (ThetaQuotientGroup T') l)
    (hτ1 : ∀ (x : AddCommGroup.primaryComponent (Pic k F) l) (D : HDiv k F), x.1 = QuotientAddGroup.mk D →
        ∃ X : T.M, (iJ X : C.Dv) = Finsupp.mapDomain e D ∧ ((τ x : ThetaQuotientGroup T)) = cl T X)
    (hτ2' : ∀ (x : AddCommGroup.primaryComponent (Pic k F') l) (D : HDiv k F') (X : T'.M),
        (iJ' X : C'.Dv) = Finsupp.mapDomain e' D → ((τ' x : ThetaQuotientGroup T')) = cl T' X → x.1 = QuotientAddGroup.mk D)
    (n r : ℕ) (u : Fin r → (ThetaQuotientGroup T →+ ThetaQuotientGroup T')) (cu : Fin r → ℤ)
    (hψu : ∀ y : AddCommGroup.primaryComponent (ThetaQuotientGroup T) l, l ^ n • y = 0 →
          ((τ' (primaryComponentCodRestrict l φ (τ.symm y)) : ThetaQuotientGroup T')) = ∑ i, cu i • u i (y : ThetaQuotientGroup T))
    (nn R : Fin r → ℕ) (E : ∀ i, Fin (R i) → Type) (iF : ∀ i t, Field (E i t))
    (iA : ∀ i t, Algebra k (E i t)) (hE : ∀ i t, IsFunField k (E i t))
    (a : ∀ i t, F →ₐ[k] E i t) (b : ∀ i t, F' →ₐ[k] E i t) (cc : ∀ i, Fin (R i) → ℤ)
    (hCoE : ∀ i (D : HDiv k F) (D' : ∀ t, HDiv k (E i t)) (D'' : Fin (R i) → HDiv k F') (X : T.M) (X' : T'.M),
          (iJ X : C.Dv) = Finsupp.mapDomain e D → (∀ t, IsDivisorPullback₂ (a i t) D (D' t) ∧ IsDivisorPushforward (b i t) (D' t) (D'' t)) →
          (iJ' X' : C'.Dv) = Finsupp.mapDomain e' (∑ t, cc i t • D'' t) →
            p ^ nn i • u i (cl T X) = cl T' X') :
    PicHomFromCorrespondencesAt l φ n (Σ i : Fin r, Fin (R i)) := by
  have hl : l.Prime := Fact.out
  obtain ⟨q, hq⟩ := exists_mul_pow_smul_eq_self_of_prime_ne p l hp hl hlp (∑ i, nn i) n
  set N := ∑ i, nn i with hN
  have hnN : ∀ i, nn i ≤ N := fun i => Finset.single_le_sum (fun j _ => Nat.zero_le (nn j)) (Finset.mem_univ i)
  let w : Fin r → ℤ := fun i => q * cu i * (p : ℤ) ^ (N - nn i)
  refine ⟨fun it => E it.1 it.2, fun it => iF it.1 it.2, fun it => iA it.1 it.2, fun it => hE it.1 it.2,
    fun it => a it.1 it.2, fun it => b it.1 it.2, fun it => w it.1 * cc it.1 it.2, ?_⟩
  intro x D D' D'' hx hxD hP
  obtain ⟨X, hXD, hτX⟩ := hτ1 x D hxD
  have hD0 : HDiv.deg D = 0 := by
    have h1 : B.degHom Ω C.F (iJ X : C.Dv) = 0 := AddMonoidHom.mem_ker.1 (iJ X).2
    rw [← hdeg D, ← hXD]
    exact h1
  let S : Fin r → HDiv k F' := fun i => ∑ t, cc i t • D'' ⟨i, t⟩
  have hS0 : ∀ i, (Finsupp.mapDomain e' (S i) : C'.Dv) ∈ B.DegreeZeroDivisors Ω C'.F := by
    intro i
    refine AddMonoidHom.mem_ker.2 ?_
    change HDiv.deg _ = 0
    rw [hdeg']
    change B.degHom k F' (S i) = 0
    simp only [S, map_sum, map_zsmul]
    refine Finset.sum_eq_zero fun t _ => ?_
    have := hCg k F (E i t) F' hF (hE i t) hF' (a i t) (b i t) D (D' ⟨i, t⟩) (D'' ⟨i, t⟩)
      (hP ⟨i, t⟩).1 (hP ⟨i, t⟩).2 hD0
    change _ • HDiv.deg _ = 0
    rw [this, smul_zero]
  let X' : Fin r → T'.M := fun i => iJ'.symm ⟨_, hS0 i⟩
  have hX' : ∀ i, (iJ' (X' i) : C'.Dv) = Finsupp.mapDomain e' (S i) := fun i => by simp [X']
  have hco : ∀ i, p ^ nn i • u i (cl T X) = cl T' (X' i) := fun i =>
    hCoE i D (fun t => D' ⟨i, t⟩) (fun t => D'' ⟨i, t⟩) X (X' i) hXD (fun t => hP ⟨i, t⟩) (hX' i)
  let Y : T'.M := ∑ i, w i • X' i
  have hY : (iJ' Y : C'.Dv) = Finsupp.mapDomain e' (∑ it : (Σ i : Fin r, Fin (R i)), (w it.1 * cc it.1 it.2) • D'' it) := by
    have e1 : (iJ' Y : C'.Dv) = ∑ i, w i • (iJ' (X' i) : C'.Dv) := by
      simp only [Y, map_sum, map_zsmul, AddSubgroup.val_finsetSum, AddSubgroup.coe_zsmul]
    rw [e1]
    simp_rw [hX']
    have e2 : ∀ Z : HDiv k F', (Finsupp.mapDomain e' Z : C'.Dv) = Finsupp.mapDomain.addMonoidHom e' Z := fun Z => rfl
    simp_rw [e2, ← map_zsmul, ← map_sum]
    congr 1
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [S, Finset.smul_sum, mul_smul]
  have hx' : l ^ n • τ x = 0 := by rw [← map_nsmul, hx, map_zero]
  have h1 := hψu (τ x) hx'
  rw [τ.symm_apply_apply, hτX] at h1
  have hq1 := hq (ThetaQuotientGroup T') ((τ' (primaryComponentCodRestrict l φ x) : ThetaQuotientGroup T')) (by
    rw [← AddSubgroup.coe_nsmul, ← map_nsmul, ← map_nsmul, hx, map_zero, map_zero]; rfl)
  have hψx : ((τ' (primaryComponentCodRestrict l φ x) : ThetaQuotientGroup T')) = cl T' Y := by
    have e3 : cl T' Y = ∑ i, w i • cl T' (X' i) := by
      change (QuotientAddGroup.mk' T'.Λ) Y = ∑ i, w i • (QuotientAddGroup.mk' T'.Λ) (X' i)
      simp only [Y, map_sum, map_zsmul]
    rw [e3]
    simp_rw [← hco]
    have e4 : ∀ i, w i • p ^ nn i • u i (cl T X) = (q * (p : ℤ) ^ N) • (cu i • u i (cl T X)) := by
      intro i
      rw [← natCast_zsmul, smul_smul, smul_smul, Nat.cast_pow]
      congr 1
      simp only [w]
      rw [mul_assoc, mul_assoc, mul_assoc, pow_sub_mul_pow _ (hnN i)]
      ring
    simp_rw [e4, ← Finset.smul_sum, ← h1]
    exact hq1.symm
  exact hτ2' (primaryComponentCodRestrict l φ x) _ Y hY hψx
