import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.SubfieldCount
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.ConstantsAlgebraicallyClosed

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def ConstantExtensionIsFunctionField₂ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Finset (HE.Cl (RatFunc (ZMod p)))),
    (↑S ⊆ HE.kSet (K := RatFunc (ZMod p)) p) →
    ∃ ka : Subfield (IntermediateField.adjoin (RatFunc (ZMod p)) (S : Set (HE.Cl (RatFunc (ZMod p))))),
      Finite ka ∧ B.IsFunField ka (IntermediateField.adjoin (RatFunc (ZMod p))
        (S : Set (HE.Cl (RatFunc (ZMod p)))))

def NonconstantNotPrimePowerPower : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime →
  ∀ (L' : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))),
    HE.kz p ≤ L' → 0 < (HE.kz p).relfinrank L' →
    ∀ z ∈ L', z ∉ HE.kSet (K := RatFunc (ZMod p)) p → ∃ m : ℕ, ∀ v ∈ L', v ^ (l ^ m) ≠ z

def KummerGaloisElementExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (E L' : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))), E ≤ L' →
  ∀ h : HE.Cl (RatFunc (ZMod p)), h ≠ 0 → IsSeparable E h →
  ∀ (c₀ : HE.Cl (RatFunc (ZMod p))) (hc : c₀ ∈ E), c₀ ≠ 0 →
  ∀ (b m : ℕ) (ω : E), IsPrimitiveRoot ω (l ^ b) → m ≤ b → (minpoly E h).natDegree < l ^ (b - m) →
    (∀ r : HE.Cl (RatFunc (ZMod p)), aeval r (minpoly E h) = 0 →
      r ∈ L' ∧ ∀ v ∈ L', v ^ (l ^ m) ≠ r / c₀) →
    ∃ K₁ : IntermediateField E (HE.Cl (RatFunc (ZMod p))), FiniteDimensional E K₁ ∧ IsGalois E K₁ ∧
      ∃ g₀ : K₁, (g₀ : HE.Cl (RatFunc (ZMod p))) = h ∧ ∃ σ : K₁ ≃ₐ[E] K₁,
        ∀ τ : K₁ ≃ₐ[E] K₁, σ (τ g₀) = τ g₀ ∧
          ∃ y : K₁, y ^ (l ^ b) * algebraMap E K₁ ⟨c₀, hc⟩ = τ g₀ ∧ σ y ≠ y

private theorem ratFunc_mul_mem_kSet (p : ℕ) [Fact p.Prime] {x y : HE.Cl (RatFunc (ZMod p))}
    (hx : x ∈ HE.kSet (K := RatFunc (ZMod p)) p) (hy : y ∈ HE.kSet (K := RatFunc (ZMod p)) p) :
    x * y ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨c, hc, hyc⟩ := hy
  have it : ∀ {z : HE.Cl (RatFunc (ZMod p))} {e : ℕ}, z ^ (p ^ e) = z → ∀ k, z ^ (p ^ (e * k)) = z := by
    intro z e hz k
    induction k with
    | zero => simp
    | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hz]
  refine ⟨a * c, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  rw [mul_pow, it hxa c, mul_comm a c, it hyc a]

private theorem conjugate_not_mem_constants (p : ℕ) [Fact p.Prime] {h r : HE.Cl (RatFunc (ZMod p))}
    (hint : IsIntegral (RatFunc (ZMod p)) h) (hhk : h ∉ HE.kSet (K := RatFunc (ZMod p)) p)
    (hr : aeval r (minpoly (RatFunc (ZMod p)) h) = 0) : r ∉ HE.kSet (K := RatFunc (ZMod p)) p := by
  rintro ⟨n, hn, hrn⟩
  have heq : minpoly (RatFunc (ZMod p)) h = minpoly (RatFunc (ZMod p)) r :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hr (minpoly.monic hint)
  have hdvd : minpoly (RatFunc (ZMod p)) r ∣ (X ^ (p ^ n) - X : (RatFunc (ZMod p))[X]) :=
    minpoly.dvd _ _ (by simp [hrn])
  rw [← heq] at hdvd
  have := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval _ h)
  simp only [map_sub, map_pow, aeval_X, sub_eq_zero] at this
  exact hhk ⟨n, hn, this⟩

theorem kummer_extension_model_of (hA : ConstantExtensionIsFunctionField₂) (hB1 : NonconstantNotPrimePowerPower) (hB2 : KummerGaloisElementExists) :
    KummerExtensionModel := by
  classical
  intro p l _ hl hpl L₁ h1 h2 h3 h hh0 hhk c₀ hc₀ hc₀0
  have hsep : IsSeparable (RatFunc (ZMod p)) (h : HE.Cl (RatFunc (ZMod p))) := h3 h h.2
  have hint : IsIntegral (RatFunc (ZMod p)) (h : HE.Cl (RatFunc (ZMod p))) := hsep.isIntegral
  obtain ⟨R, hR⟩ : ∃ R : Set (HE.Cl (RatFunc (ZMod p))), R = (minpoly (RatFunc (ZMod p)) (h : HE.Cl (RatFunc (ZMod p)))).rootSet
    (HE.Cl (RatFunc (ZMod p))) := ⟨_, rfl⟩
  have hRfin : R.Finite := hR ▸ rootSet_finite _ _
  have hRmem : ∀ r, r ∈ R ↔ aeval r (minpoly (RatFunc (ZMod p)) (h : HE.Cl (RatFunc (ZMod p)))) = 0 :=
    fun r => hR ▸ mem_rootSet.trans (and_iff_right (minpoly.ne_zero hint))
  let M : IntermediateField (HE.kz (F := ZMod p) p) (HE.Cl (RatFunc (ZMod p))) :=
    IntermediateField.adjoin (HE.kz (F := ZMod p) p) R
  obtain ⟨L', hL'⟩ : ∃ L' : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))), L' = M.restrictScalars (RatFunc (ZMod p)) := ⟨_, rfl⟩
  have hkzL' : HE.kz p ≤ L' := fun x hx => hL' ▸ (M.algebraMap_mem ⟨x, hx⟩ : _)
  have hRL' : ∀ r ∈ R, r ∈ L' := by
    intro r hr
    rw [hL', IntermediateField.mem_restrictScalars]
    exact IntermediateField.subset_adjoin (HE.kz (F := ZMod p) p) R hr
  have hfinL' : 0 < (HE.kz p).relfinrank L' := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hkzL']
    subst hL'
    have he : IntermediateField.extendScalars hkzL' = M :=
      IntermediateField.restrictScalars_injective (RatFunc (ZMod p))
        (IntermediateField.extendScalars_restrictScalars hkzL')
    rw [he]
    have : Finite R := hRfin.to_subtype
    have : FiniteDimensional (HE.kz (F := ZMod p) p) M :=
      IntermediateField.finiteDimensional_adjoin fun x _ =>
        (Algebra.IsIntegral.isIntegral (R := RatFunc (ZMod p)) x).tower_top
    exact Module.finrank_pos
  have hkL' : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, x ∈ L' := fun x hx =>
    hkzL' (IntermediateField.subset_adjoin _ _ hx)
  have hdiv : ∀ r ∈ R, ∃ m : ℕ, ∀ v ∈ L', v ^ (l ^ m) ≠ r / c₀ := by
    intro r hr
    refine hB1 p l hl L' hkzL' hfinL' (r / c₀) (L'.div_mem (hRL' r hr) (hkL' c₀ hc₀)) ?_
    intro hk
    have hc₀inv : c₀⁻¹ ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
      obtain ⟨n, hn, hcn⟩ := hc₀
      exact ⟨n, hn, by rw [inv_pow, hcn]⟩
    have : r / c₀ * c₀ ∈ HE.kSet (K := RatFunc (ZMod p)) p := ratFunc_mul_mem_kSet p hk hc₀
    rw [div_mul_cancel₀ _ hc₀0] at this
    exact conjugate_not_mem_constants p hint hhk ((hRmem r).mp hr) this
  choose! mf hmf using hdiv
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = hRfin.toFinset.sup mf := ⟨_, rfl⟩
  have hmR : ∀ r ∈ R, ∀ v ∈ L', v ^ (l ^ m) ≠ r / c₀ := by
    intro r hr v hv he
    have hle : mf r ≤ m := hm ▸ Finset.le_sup (f := mf) (hRfin.mem_toFinset.mpr hr)
    apply hmf r hr (v ^ (l ^ (m - mf r))) (pow_mem hv _)
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hle, he]
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (minpoly (RatFunc (ZMod p)) (h : HE.Cl (RatFunc (ZMod p)))).natDegree < l ^ D :=
    ⟨_, Nat.lt_pow_self hl.one_lt⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = m + D := ⟨_, rfl⟩
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  have : NeZero ((l ^ b : ℕ) : HE.Cl (RatFunc (ZMod p))) := by
    refine ⟨fun h0 => ?_⟩
    rw [CharP.cast_eq_zero_iff _ p] at h0
    exact hpl ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp ((Nat.Prime.dvd_of_dvd_pow Fact.out h0)))
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl (RatFunc (ZMod p))) (l ^ b)
  have hωk : ω ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
    refine (mem_kSet_iff_isAlgebraic (Fact.out : p.Prime) ω).2 ⟨X ^ (l ^ b) - 1, ?_, ?_⟩
    · exact X_pow_sub_C_ne_zero (pow_pos hl.pos b) 1
    · simp [hω.pow_eq_one]
  obtain ⟨S, hS⟩ : ∃ S : Finset (HE.Cl (RatFunc (ZMod p))), S = {c₀, ω} := ⟨_, rfl⟩
  have hSk : (↑S : Set (HE.Cl (RatFunc (ZMod p)))) ⊆ HE.kSet (K := RatFunc (ZMod p)) p := by
    intro x hx
    simp only [hS, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hc₀
    · exact hωk
  obtain ⟨ka, hka, hfun⟩ := hA p S hSk
  have hEkz : IntermediateField.adjoin (RatFunc (ZMod p)) (S : Set (HE.Cl (RatFunc (ZMod p)))) ≤ HE.kz p := IntermediateField.adjoin_le_iff.mpr fun x hx =>
    IntermediateField.subset_adjoin _ _ (hSk hx)
  have hcE : c₀ ∈ IntermediateField.adjoin (RatFunc (ZMod p)) (S : Set (HE.Cl (RatFunc (ZMod p)))) := IntermediateField.subset_adjoin _ _ (by simp [hS])
  have hωE : ω ∈ IntermediateField.adjoin (RatFunc (ZMod p)) (S : Set (HE.Cl (RatFunc (ZMod p)))) := IntermediateField.subset_adjoin _ _ (by simp [hS])
  have hωE' : IsPrimitiveRoot (⟨ω, hωE⟩ : IntermediateField.adjoin (RatFunc (ZMod p)) (S : Set (HE.Cl (RatFunc (ZMod p))))) (l ^ b) :=
    IsPrimitiveRoot.of_map_of_injective (f := (IntermediateField.adjoin (RatFunc (ZMod p)) (S : Set (HE.Cl (RatFunc (ZMod p))))).val) hω Subtype.val_injective
  have hsepE : IsSeparable (IntermediateField.adjoin (RatFunc (ZMod p)) (S : Set (HE.Cl (RatFunc (ZMod p))))) (h : HE.Cl (RatFunc (ZMod p))) := hsep.tower_top _
  have hdvdE := minpoly.dvd_map_of_isScalarTower (RatFunc (ZMod p)) (IntermediateField.adjoin (RatFunc (ZMod p)) (S : Set (HE.Cl (RatFunc (ZMod p))))) (h : HE.Cl (RatFunc (ZMod p)))
  have hdeg : (minpoly (IntermediateField.adjoin (RatFunc (ZMod p)) (S : Set (HE.Cl (RatFunc (ZMod p))))) (h : HE.Cl (RatFunc (ZMod p)))).natDegree < l ^ (b - m) := by
    have h1 := natDegree_le_of_dvd hdvdE
      ((Polynomial.map_ne_zero_iff (algebraMap (RatFunc (ZMod p)) (IntermediateField.adjoin (RatFunc (ZMod p)) (S : Set (HE.Cl (RatFunc (ZMod p)))))).injective).mpr (minpoly.ne_zero hint))
    rw [natDegree_map] at h1
    rw [hb, Nat.add_sub_cancel_left]
    exact lt_of_le_of_lt h1 hD
  have hroots : ∀ r : HE.Cl (RatFunc (ZMod p)), aeval r (minpoly (IntermediateField.adjoin (RatFunc (ZMod p)) (S : Set (HE.Cl (RatFunc (ZMod p))))) (h : HE.Cl (RatFunc (ZMod p)))) = 0 →
      r ∈ L' ∧ ∀ v ∈ L', v ^ (l ^ m) ≠ r / c₀ := by
    intro r hr
    have hrK : aeval r (minpoly (RatFunc (ZMod p)) (h : HE.Cl (RatFunc (ZMod p)))) = 0 := by
      have := aeval_eq_zero_of_dvd_aeval_eq_zero hdvdE hr
      rwa [aeval_map_algebraMap] at this
    have hrR : r ∈ R := (hRmem r).mpr hrK
    exact ⟨hRL' r hrR, hmR r hrR⟩
  have hh0' : (h : HE.Cl (RatFunc (ZMod p))) ≠ 0 := by exact_mod_cast hh0
  obtain ⟨K₁, hfd, hgal, g₀, hg₀, σ, hσ⟩ := hB2 p l hl hpl _ L' (hEkz.trans hkzL') h hh0' hsepE c₀ hcE
    hc₀0 b m ⟨ω, hωE⟩ hωE' (by omega) hdeg hroots
  exact ⟨_, ka, K₁, b, hEkz, hka, hfun, hfd, hgal, ⟨⟨ω, hωE⟩, hωE'⟩, hcE, g₀, hg₀, σ, hσ⟩

end G
end PadicSections
