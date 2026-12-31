import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Correspondences.Restriction
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteFields.CloseRoot
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.KummerRatio

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [CharP K p]

theorem charP_algebraicClosure_base : CharP (HE.Cl K) p :=
  charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p

theorem const_mem_of_mem_constants {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) (w : ValuationSubring (HE.Cl K)) : c ∈ w := by
  haveI := charP_algebraicClosure_base (K := K) p
  obtain ⟨n, hn, h⟩ := hc
  exact (w.valuation_le_one_iff c).1 (CloseRootValuation.val_le p w hn h)

theorem frobenius_apply_of_mem_kSet {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {n : ℕ} (hF : HE.Fr p g w n)
    {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) : g c = c ^ p ^ n := by
  haveI := charP_algebraicClosure_base (K := K) p
  obtain ⟨m, hm, h⟩ := hc
  have hcw : c ∈ w := const_mem_of_mem_constants p ⟨m, hm, h⟩ w
  have h1 : (g c) ^ p ^ m = g c := by rw [← map_pow, h]
  have h2 : (c ^ p ^ n) ^ p ^ m = c ^ p ^ n := by rw [← pow_mul, mul_comm, pow_mul, h]
  exact CloseRootValuation.eq_of_close p w hm hm h1 h2 (hF.2.2 c hcw)

theorem dvd_frobenius_degree_of_fixes_constants {A : ℕ} (hA : 1 ≤ A) {g : HE.GK K} (hg : ∀ c : HE.Cl K, c ^ p ^ A = c → g c = c)
    {w : ValuationSubring (HE.Cl K)} {n : ℕ} (hF : HE.Fr p g w n) : A ∣ n :=
  dvd_of_fixed_frobenius_pow_imp (K := K) p hA fun c hc => by
    rw [← frobenius_apply_of_mem_kSet p hF ⟨A, hA, hc⟩]; exact hg c hc

theorem constantExtension_mono {T T' : Set (HE.Cl K)} (hT : T ⊆ T') {a A : ℕ} (hd : a ∣ A) :
    SubfieldWithFiniteConstants p T a ≤ SubfieldWithFiniteConstants p T' A := by
  refine Subfield.closure_le.2 ?_
  rintro y (hy | hy)
  · exact Subfield.subset_closure (Or.inl (hT hy))
  · obtain ⟨k, rfl⟩ := hd
    exact Subfield.subset_closure (Or.inr (CloseRootValuation.pow_mul_fix p hy k))

theorem exists_mem_constantExtension (F : Set (HE.Cl K)) {x : HE.Cl K}
    (hx : x ∈ Subfield.closure (F ∪ HE.kSet (K := K) p)) : ∃ a, 1 ≤ a ∧ x ∈ SubfieldWithFiniteConstants p F a := by
  induction hx using Subfield.closure_induction with
  | mem y hy =>
    rcases hy with hy | ⟨n, hn, h⟩
    · exact ⟨1, le_rfl, Subfield.subset_closure (Or.inl hy)⟩
    · exact ⟨n, hn, Subfield.subset_closure (Or.inr h)⟩
  | one => exact ⟨1, le_rfl, (SubfieldWithFiniteConstants p F 1).one_mem⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, hya⟩ := hy
    obtain ⟨b, hb, hzb⟩ := hz
    exact ⟨a * b, Nat.mul_pos ha hb, (SubfieldWithFiniteConstants p F (a * b)).add_mem
      (constantExtension_mono p subset_rfl (dvd_mul_right a b) hya) (constantExtension_mono p subset_rfl (dvd_mul_left b a) hzb)⟩
  | neg y _ hy =>
    obtain ⟨a, ha, h⟩ := hy
    exact ⟨a, ha, (SubfieldWithFiniteConstants p F a).neg_mem h⟩
  | inv y _ hy =>
    obtain ⟨a, ha, h⟩ := hy
    exact ⟨a, ha, (SubfieldWithFiniteConstants p F a).inv_mem h⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, ha, hya⟩ := hy
    obtain ⟨b, hb, hzb⟩ := hz
    exact ⟨a * b, Nat.mul_pos ha hb, (SubfieldWithFiniteConstants p F (a * b)).mul_mem
      (constantExtension_mono p subset_rfl (dvd_mul_right a b) hya) (constantExtension_mono p subset_rfl (dvd_mul_left b a) hzb)⟩

theorem exists_character_of_kummer_element (H : Subgroup (HE.GK K)) {t : HE.Cl K} (ht : t ≠ 0) {e A : ℕ} (hA : 1 ≤ A)
    (hdiv : l ^ e ∣ p ^ A - 1) (hfix : ∀ g ∈ H, g (t ^ l ^ e) = t ^ l ^ e)
    (hμ : ∀ g ∈ H, ∀ z : HE.Cl K, z ^ p ^ A = z → g z = z) :
    ∃ τ : H →* (kF (K := K) p)ˣ, (∀ g : H, ((τ g : kF (K := K) p) : HE.Cl K) = g.1 t / t) ∧
      (∀ g, τ g ^ l ^ e = 1) ∧ IsOpen (τ.ker : Set H) := by
  have hp : 1 ≤ p ^ A := Nat.one_le_pow _ _ (Nat.Prime.pos Fact.out)
  have hz : ∀ g : H, (g.1 t / t) ^ l ^ e = 1 ∧ (g.1 t / t) ^ p ^ A = g.1 t / t ∧ g.1 t = (g.1 t / t) * t :=
    fun g => KummerRatioAtPlace.kummer_ratio_pow_eq_one p l e A hp hdiv (g.1 : HE.Cl K →+* HE.Cl K) t ht (hfix g.1 g.2)
  let f : H → kF (K := K) p := fun g => ⟨g.1 t / t, Subfield.subset_closure ⟨A, hA, (hz g).2.1⟩⟩
  have hmul : ∀ g h : H, f (g * h) = f g * f h := by
    intro g h
    apply Subtype.ext
    obtain ⟨-, hzp, hzt⟩ := hz h
    show g.1 (h.1 t) / t = g.1 t / t * (h.1 t / t)
    set z := h.1 t / t
    rw [hzt, map_mul, hμ g.1 g.2 z hzp]
    ring
  let φ0 : H →* kF (K := K) p :=
    { toFun := f
      map_one' := by
        apply Subtype.ext
        show (1 : HE.GK K) t / t = 1
        rw [AlgEquiv.one_apply, div_self ht]
      map_mul' := hmul }
  refine ⟨φ0.toHomUnits, fun g => rfl, fun g => ?_, ?_⟩
  · apply Units.ext
    apply Subtype.ext
    show (g.1 t / t) ^ l ^ e = 1
    exact (hz g).1
  · have hfd : FiniteDimensional K (IntermediateField.adjoin K {t}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral t)
    have hUo : IsOpen (((IntermediateField.adjoin K {t}).fixingSubgroup.comap H.subtype : Subgroup H) : Set H) :=
      ((IntermediateField.adjoin K {t}).fixingSubgroup_isOpen).preimage continuous_subtype_val
    refine Subgroup.isOpen_mono ?_ hUo
    intro g hg
    rw [MonoidHom.mem_ker]
    have h1 : g.1 t = t := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg t
      (IntermediateField.mem_adjoin_simple_self K t)
    apply Units.ext
    apply Subtype.ext
    show g.1 t / t = 1
    rw [h1, div_self ht]

theorem exists_character_pullback_correspondence {M : Type} [CommGroup M] {Z Y' : Cv K} {C' : Subgroup (HE.GK K × HE.GK K)}
    (hC : Cor p l Z Y' C') (τ : Y'.G →* M) (hτ : ∀ g : Y'.G, g.1 ∈ GeometricProLKernelSet p l Y' → τ g = 1) :
    ∃ τX : Z.G →* M, ∀ (g : Z.G) (g' : Y'.G), (g.1, g'.1) ∈ C' → τX g = τ g' := by
  classical
  have hex : ∀ g : Z.G, ∃ g' : Y'.G, (g.1, g'.1) ∈ C' := fun g => by
    obtain ⟨g', h⟩ := (hC.2.1 g.1).1 g.2
    exact ⟨⟨g', (hC.2.2.1 _ h).1⟩, h⟩
  choose pt hpt using hex
  have wd : ∀ (g : HE.GK K) (a b : Y'.G), (g, a.1) ∈ C' → (g, b.1) ∈ C' → τ a = τ b := by
    intro g a b ha hb
    have h1 : ((1 : HE.GK K), (a⁻¹ * b).1) ∈ C' := by
      have := C'.mul_mem (C'.inv_mem ha) hb
      simpa using this
    have h2 := hτ (a⁻¹ * b) ((hC.2.2.2.2.1 _).1 h1)
    calc τ a = τ a * τ (a⁻¹ * b) := by rw [h2, mul_one]
      _ = τ b := by rw [← map_mul, mul_inv_cancel_left]
  refine ⟨{ toFun := fun g => τ (pt g), map_one' := ?_, map_mul' := ?_ }, fun g g' h => wd g.1 _ _ (hpt g) h⟩
  · show τ (pt 1) = 1
    rw [wd 1 (pt 1) 1 (hpt 1) (by exact C'.one_mem)]
    exact map_one τ
  · intro g h
    show τ (pt (g * h)) = τ (pt g) * τ (pt h)
    rw [← map_mul]
    exact wd (g * h).1 _ _ (hpt (g * h)) (by simpa using C'.mul_mem (hpt g) (hpt h))

end AffineCurveCorrespondences
end G
end PadicSections

end
