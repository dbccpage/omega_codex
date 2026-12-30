import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FunctionFieldReciprocity.CharactersOfPrimeOrder
import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.Characters
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartDescent.KernelField
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameConductor.NoRationalPlaceReduction
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.WildInertiaStep
open HE HR FieldOfCover IntegralDerivations FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂ PuncturedLineFrobeniusOrbits
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {pi : B.HPlace ka K → Kˣ}
theorem cong (K1 : IntermediateField K (Cl K)) [FiniteDimensional K K1] [Algebra.IsSeparable K K1] (ka1 : Type) [Field ka1] [Finite ka1]
    [Algebra ka1 K1] (b : K1) (v : B.HPlace ka K) (t : K) (ht : t ∈ v.1)
    (hb : ∀ w : B.HPlace ka1 K1, PlaceLiesOver₄ w v → w.1.valuation (b - 1) ≤ w.1.valuation (algebraMap K K1 t)) :
    v.1.valuation (Algebra.norm K b - 1) ≤ v.1.valuation t := by
  obtain ⟨u, hu⟩ := exists_valuationSubring_comap_eq₇ (algebraMap K (Cl K)) v.1
  have key : ∀ σ : K1 →ₐ[K] Cl K, u.valuation (σ b - 1) ≤ u.valuation (algebraMap K _ t) := fun σ => by
    have hWK : (u.comap σ.toRingHom).comap (algebraMap K K1) = v.1 := by
      rw [← hu, ValuationSubring.comap_comap]
      congr 1
      ext c
      simp
    have hw := (vle σ.toRingHom u _ _).1 (hb ⟨u.comap σ.toRingHom, fun c => constantsMemValuationRing_holds ka1 K1 _ c, fun h => v.2.2 (by
      rw [← hWK, h]; ext z; simp)⟩ hWK)
    simpa using hw
  rw [← hu] at ht ⊢
  rw [vle, map_sub, map_one, Algebra.norm_eq_prod_embeddings K (Cl K) b]
  simpa using (valuation_prod_one_add_sub_le₂ u.valuation Finset.univ _ _ ((u.valuation_le_one_iff _).2 ht) key).1
theorem step (hD : DD) (hI : FieldOfCoverExists) (hA : A0) {l p : ℕ} [Fact l.Prime] (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hpi : ∀ V, B.IsUnif V (pi V : K))
    {M : Finset (B.HPlace ka K)} {f : B.HDiv ka K} {ch : Ide ka K →* (ProductFormulaTraceTheory.PadicAlgClosure₃ l)ˣ} {xi : GK K →* (ProductFormulaTraceTheory.PadicAlgClosure₃ l)ˣ} (hc : IsHeckeCharacterModDivisor f ch) (hG : GalOf pi M ch xi)
    (hf : f.support ⊆ M) (x : B.HPlace ka K) (hx : f x = 0) (w : ClosureValuationSubring K) (hw : below w = x.1) (i : GK K) (hi : InertAt i w)
    (hip : xi i ^ p = 1) : xi i = 1 := by
  have ⟨hp, hlp, _, _, hK⟩ := hB
  have : Fact p.Prime := ⟨hp⟩
  have : IsAlgClosure K (Cl K) := ⟨inferInstance, inferInstance⟩
  have : Normal K (Cl K) := IsAlgClosure.normal K (Cl K)
  obtain ⟨E0, hE0f, hE0n, hE0s⟩ := (krullTopology_mem_nhds_one_iff_of_normal K (Cl K) _).1 (hG.1.mem_nhds xi.ker.one_mem)
  have hE0 : E0.fixingSubgroup ≤ (xi ^ p).ker := fun g hg => by
    rw [MonoidHom.mem_ker, MonoidHom.pow_apply, show xi g = 1 from hE0s hg, one_pow]
  have hfd := separableFixedField_fd E0 hE0
  have hsep := (separableFixedField_galois (MonoidHom.normal_ker (xi ^ p))).to_isSeparable
  have hfix := fixing_le E0 hE0
  have hiK1 : i ∈ (separableFixedField (xi ^ p).ker).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => (mem_sepFix.1 hx).1 i hip
  generalize separableFixedField (xi ^ p).ker = K1 at hfd hsep hfix hiK1
  obtain ⟨ka1, _, _, _, _, hK1⟩ := finiteExtensionIsFunctionField_holds p ka K hK K1 hfd
  obtain ⟨pi1, hpi1⟩ := cFDUnifL_holds p hp ka1 K1 hK1
  obtain ⟨M1, hM1⟩ := cFDOverFinL_holds p hp ka K hK K1 hfd ka1 hK1 M
  obtain ⟨bel, r, hbel, hr, hnm⟩ := divisorOfNormFormula_holds ka K hK K1 hfd hsep ka1 hK1
  obtain ⟨φ, hφ, Φ, hΦ, -, hcomp⟩ := galois_group_transport K K1 K1 (RingEquiv.refl K1)
  let xi1 : GK K1 →* (ProductFormulaTraceTheory.PadicAlgClosure₃ l)ˣ := (xi.comp K1.fixingSubgroup.subtype).comp Φ.toMonoidHom
  have hxi : ∀ g, xi1 g = xi (Φ g : GK K) := fun g => rfl
  have hΦg : (Φ (Φ.symm ⟨i, hiK1⟩) : GK K) = i := by rw [MulEquiv.apply_symm_apply]
  have hin := inertAt_comap_symm_of_compatible φ.symm i (Φ.symm ⟨i, hiK1⟩) (fun a => φ.injective (by
    rw [RingEquiv.apply_symm_apply, hcomp, hΦg, RingEquiv.apply_symm_apply])) w hi
  let x1 : B.HPlace ka1 K1 := placeBelowValuationRing _ (comap_symm_ne_top φ.symm w (ne_top_of_below_ne_top₂ hw x.2.2))
  have hox : PlaceLiesOver₄ x1 x := by
    show (below (w.comap φ.symm.symm.toRingHom)).comap (algebraMap K K1) = x.1
    rw [← hw]
    exact comap_below_comap_eq_below φ hφ w
  choose Dv hDv using fun v => (base_holds ka1 K1 hK1).2.2.2.2.1 (algebraMap K K1 ((pi v : K) ^ f v))
    ((map_ne_zero _).2 (zpow_ne_zero _ (pi v).ne_zero))
  rw [← hΦg, ← hxi]
  refine CharactersOfPrimeOrder.wild hD hI hA ⟨hp, hlp, inferInstance, inferInstance, hK1⟩ hpi1 xi1
    (hG.1.preimage (continuous_subtype_val.comp hΦ)) (fun g => hfix (Φ g).2) M1 x1 (fun D => ch (piE pi (divisorNormHom bel r D)))
    (fun D E => by simp only [map_add, uniformizerIdele_add, map_mul]) (fun z hz g hg => ?_) (fun z => Dv (bel z) z) (fun a D a0 hD q => ?_) _ rfl _ hin
  · have hv : bel z ∉ M := fun hv => hz ((hM1 z).2 ⟨_, hv, hbel z⟩)
    obtain ⟨F, W, h1, h2, h3, j, hj, e⟩ := frobeniusOfFiniteExtension_holds p hp ka K hK K1 hfd ka1 hK1 φ hφ Φ hcomp z _ (hbel z) g hg _ (hr z)
    rw [hxi, e, map_mul, map_pow, hG.2.2 _ hv F ⟨W, h2, h3⟩, hG.2.1 W h1 (fun y hy hb => hv (by
      have : bel z = y := Subtype.ext (h2.symm.trans hb)
      exact this ▸ hy)) j hj, mul_one]
    simp only [divisorNormHom_single, uniformizerIdele_single_natCast, map_pow]
  · have hN := hnm a a0 D hD
    rw [← divisorNormHom_apply] at hN
    refine Characters₂.hk hpi hc (Algebra.norm_ne_zero_iff.2 a0) hN fun v hv => ?_
    have f0 : (0 : ℤ) ≤ f v := hc.1 v
    have f1 := Finsupp.mem_support_iff.1 hv
    have o : Og v (Algebra.norm K a - 1) (f v) := by
      rw [og_iff_valuation_le_unif_zpow v (hpi v), ← map_zpow₀]
      refine cong K1 ka1 a v _ (BoundedPoleProjection.mem ⟨_, hpi v⟩ (BoundedPoleProjection.mono (BoundedPoleProjection.pw (hpi v) _) f0)) fun z hz => ?_
      obtain rfl : bel z = v := Subtype.ext ((hbel z).symm.trans hz)
      rw [hDv _ z _ (hpi1 z)]
      refine q z ((hM1 z).2 ⟨_, hf hv, hz⟩) (fun e => f1 ?_) _ (hpi1 z)
      rwa [show bel z = x from Subtype.ext (hz.symm.trans (e ▸ hox))]
    exact ⟨divisor_apply_eq_zero_of_valuation_eq_one₂ pi hpi hN (valuation_eq_one_of_sub_one_lt (BoundedPoleProjection.lt ⟨_, hpi v⟩ (BoundedPoleProjection.mono o (by omega)))), o⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.WildInertiaStep
