import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NoPoleAtZeros
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.EF.BlockStep₂
variable {p n h : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O k : Type} [CommRing O] [CA.IsCNL O] [PComplete p O] [Field k]
  [IsDomain O] [IsDiscreteValuationRing O] [Algebra O k] [IsFractionRing O k] {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ} {g : F.G}
  {Z : ZetaOperators h F O} {c : k} {μ : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T)} {e : List (Name S) →₀ k}

section compressInt
variable {B G : Type} [CommRing B] [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

def compressInt (φ : LocallyConstant G ℤ) : Iwasawa B G →+ B :=
  AddMonoidHom.mk' (fun x => integral x φ) fun x y => by
    obtain ⟨U, hU⟩ := Integral.exists_inv φ
    simp only [integral_eq hU, map_add]

theorem compressInt_apply (φ : LocallyConstant G ℤ) (x : Iwasawa B G) : compressInt φ x = integral x φ := rfl

theorem compressInt_algebraMap_mul (φ : LocallyConstant G ℤ) (a : B) (x : Iwasawa B G) :
    compressInt φ (algebraMap B _ a * x) = a * compressInt φ x :=
  integral_map (AddMonoidHom.mulLeft a) (fun U g => coeff_proj_algebraMap_mul a x U g) φ

theorem compressInt_eq_zero {x : Iwasawa B G} (h : ∀ φ : LocallyConstant G ℤ, compressInt φ x = 0) : x = 0 :=
  integral_bijective.1 (by ext φ; simpa [compressInt_apply] using h φ)

end compressInt

theorem compress (H : Hyp S ρ χ g Z c μ e) : ∃ (m : ℕ) (a : Matrix (Fin h) (Fin m) k) (b : Matrix (Fin m) (Fin h) k) (ζ : Fin m → k),
    a * b = evalWords id (lets Z c) e ∧ b * a = 1 ∧ ζ ^ (p - 1) = 1 ∧
    ∀ T, IsGood S T ρ χ → ∀ (A : Type) [CommRing A] (j : k →+* A) (x : Iwasawa O (ClassGroupModTorsion T) →+* A), (∀ a, x (algebraMap O _ a) = j (algebraMap O k a)) →
      ∀ i, ∀ i' ≤ i, (b.map j * (Z T).map x * a.map j) i i' = if i' = i then j (c⁻¹ * ζ i) * x (μ T) else 0 := by
  classical
  obtain ⟨m, a, b, ζ, hab, hba, hζ, htri⟩ := H.idem.tri
  refine ⟨m, a, b, ζ, hab, hba, hζ, ?_⟩
  intro T hT A _ j x hx i i' hii'
  obtain ⟨w, hw⟩ : ∃ w : k, w = if i' = i then c⁻¹ * ζ i else 0 := ⟨_, rfl⟩
  have key : ∀ l : LocallyConstant (ClassGroupModTorsion T) ℤ,
      ∑ s, ∑ r, b i r * (c * algebraMap O k (integral (Z T r s) l)) * a s i' = c * w * algebraMap O k (integral (μ T) l) := by
    intro l
    have h1 := htri [⟨T, hT.toIsDeepModulus, l⟩] (fun ν hν => by rw [List.mem_singleton] at hν; subst hν; exact hT) i i' hii'
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.length_singleton, pow_one,
      Matrix.mul_apply, lets, ZetaOperators.at_, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.sum_mul] at h1
    rw [h1, hw]
    split_ifs
    · rw [← mul_assoc c, mul_inv_cancel₀ H.hc, one_mul]
    · simp
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
    ((Finset.univ.image fun r => b i r) ∪ (Finset.univ.image fun s => a s i') ∪ {w})
  have hb : ∀ r, ∃ y : O, algebraMap O k y = (d : O) • b i r := fun r => RingHom.mem_rangeS.1 (hd _ (by simp))
  have ha : ∀ s, ∃ y : O, algebraMap O k y = (d : O) • a s i' := fun s => RingHom.mem_rangeS.1 (hd _ (by simp))
  obtain ⟨z, hz⟩ : ∃ y : O, algebraMap O k y = (d : O) • w := RingHom.mem_rangeS.1 (hd _ (by simp))
  choose b' hb' using hb
  choose a' ha' using ha
  have hD : algebraMap O k (d : O) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  have keyO : ∀ l : LocallyConstant (ClassGroupModTorsion T) ℤ,
      ∑ s, ∑ r, (b' r * a' s) * integral (Z T r s) l = ((d : O) * z) * integral (μ T) l := by
    intro l
    apply IsFractionRing.injective O k
    apply mul_left_cancel₀ H.hc
    have e1 : ∀ s r, c * (algebraMap O k (d : O) * b i r * (algebraMap O k (d : O) * a s i') * algebraMap O k (integral (Z T r s) l)) =
        algebraMap O k (d : O) * algebraMap O k (d : O) * (b i r * (c * algebraMap O k (integral (Z T r s) l)) * a s i') := by
      intro s r; ring
    simp only [map_sum, map_mul, hb', ha', hz, Algebra.smul_def, Finset.mul_sum, e1]
    have e3 : ∑ s, ∑ r, algebraMap O k (d : O) * algebraMap O k (d : O) * (b i r * (c * algebraMap O k (integral (Z T r s) l)) * a s i') =
        algebraMap O k (d : O) * algebraMap O k (d : O) * (c * w * algebraMap O k (integral (μ T) l)) := by
      rw [← key l]; simp only [Finset.mul_sum]
    rw [e3]
    ring
  have hN : ∑ s, ∑ r, algebraMap O (Iwasawa O (ClassGroupModTorsion T)) (b' r * a' s) * Z T r s
      - algebraMap O (Iwasawa O (ClassGroupModTorsion T)) ((d : O) * z) * μ T = 0 := by
    apply compressInt_eq_zero
    intro φ
    simp only [map_sub, map_sum, compressInt_algebraMap_mul]
    simp only [compressInt_apply]
    rw [keyO φ, sub_self]
  have hx' := congrArg x hN
  simp only [map_sub, map_sum, map_mul, hx, map_zero, sub_eq_zero, hb', ha', hz, Algebra.smul_def] at hx'
  have hrhs : (if i' = i then j (c⁻¹ * ζ i) * x (μ T) else 0) = j w * x (μ T) := by
    rw [hw]; split_ifs <;> simp
  rw [hrhs]
  simp only [Matrix.mul_apply, Matrix.map_apply]
  have hu : IsUnit (j (algebraMap O k (d : O))) := (IsUnit.mk0 _ hD).map j
  apply (hu.mul hu).mul_left_cancel
  have e2 : ∀ s r, j (algebraMap O k (d : O)) * j (algebraMap O k (d : O)) * (j (b i r) * x (Z T r s) * j (a s i')) =
      j (algebraMap O k (d : O)) * j (b i r) * (j (algebraMap O k (d : O)) * j (a s i')) * x (Z T r s) := by
    intro s r; ring
  simp only [Finset.mul_sum, Finset.sum_mul, e2]
  rw [hx']
  ring

end ArtinAllFieldsProofs.NoPoleAtZeros
