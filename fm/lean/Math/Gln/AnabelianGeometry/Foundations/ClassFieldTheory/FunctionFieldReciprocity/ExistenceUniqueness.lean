import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.UnramifiedCharacters
import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.Main
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FunctionFieldCharacters.LeastConductor
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.Frobenius
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.ConductorRepartitions
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂ BoundedPoleProjection RankOneTwistsPart01
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {pi : B.HPlace ka K → Kˣ}
theorem eq_of_hkD_of_eq_on_coprime_divisors (hB : FunctionFieldBasicProperties ka K) (hpi : ∀ V, B.IsUnif V (pi V : K)) {f f' : B.HDiv ka K} {c c' : Ide ka K →* (PadicAlgClosure₃ l)ˣ} (h : IsHeckeCharacterModDivisor f c) (h' : IsHeckeCharacterModDivisor f' c')
    (e : ∀ D : B.HDiv ka K, (∀ v ∈ f.support, D v = 0) → (∀ v ∈ f'.support, D v = 0) → c (piE pi D) = c' (piE pi D)) : c = c' := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨a, a0, ha⟩ := exists_ne_zero_isOneModModulus hB pi hpi (f + f') (add_nonneg h.1 h'.1) x
  obtain ⟨D, hD⟩ := exists_isDivisorOfMulIdele hB x a a0
  have k : ∀ (g : B.HDiv ka K) (d : Ide ka K →* (PadicAlgClosure₃ l)ˣ), IsHeckeCharacterModDivisor g d → g ≤ f + f' → (∀ v ∈ g.support, D v = 0) ∧ d x = d (piE pi D) := fun g d hg le => by
    have o : ∀ v ∈ g.support, Og v (a * ideleComponentFamily x v - 1) (g v) := fun v hv =>
      mono (ha v (Finsupp.mem_support_iff.2 (by have := sup hg.1 hv; have := le v; omega))) (le v)
    have z : ∀ v ∈ g.support, D v = 0 := fun v hv =>
      d0 (hpi v) ((v1 (hB.1 v) (sup hg.1 hv) (map_one _) (o v hv)).symm.trans (hD v _ (hpi v)))
    have h1 := hg.2.2.1 (principalIdeleOfUnit hB (Units.mk0 a a0)) ⟨_, fun _ => rfl⟩
    have e : ∀ w, ideleComponentFamily (principalIdeleOfUnit hB (Units.mk0 a a0) * x * (piE pi D)⁻¹) w = a * ideleComponentFamily x w * ((pi w : K) ^ D w)⁻¹ := fun w => by
      simp [ideleComponentFamily, piE_apply₂, principalIdeleOfUnit]
    have u : ∀ w : B.HPlace ka K, w.1.valuation (a * ideleComponentFamily x w * ((pi w : K) ^ D w)⁻¹) = 1 := fun w => by
      rw [map_mul, map_inv₀, map_zpow₀, ideleComponentFamily, hD w _ (hpi w), mul_inv_cancel₀ (zpow_ne_zero _ (B.Voc_unif_ne_zero w (hpi w)))]
    have := hg.2.2.2 _ (Subgroup.subset_closure ⟨fun w => (congrArg _ (e w)).trans (u w), fun w => ?_⟩)
    · exact ⟨z, by simpa [h1, mul_inv_eq_one] using this⟩
    rw [e]
    by_cases hw : w ∈ g.support
    · simpa [z w hw] using o w hw
    · rw [Finsupp.notMem_support_iff.1 hw]
      exact of_mem (sub_mem ((w.1.valuation_le_one_iff _).1 (u w).le) (one_mem _))
  have k1 := k f c h (le_add_of_nonneg_right h'.1)
  have k2 := k f' c' h' (le_add_of_nonneg_left h.1)
  rw [k1.2, k2.2, e D k1.1 k2.1]
theorem exists_character_eq_prod_frobenius (h1 : GaloisCharacterReciprocity) (h2 : RayClassCharLiftsToIdeles) (h3 : PrimePowerCharacterReciprocity) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hpi : ∀ V, B.IsUnif V (pi V : K)) (M T : Finset (B.HPlace ka K))
    (et : GK K →* (PadicAlgClosure₃ l)ˣ) (ho : IsOpen (et.ker : Set (GK K))) (hM : ∀ s : ClosureValuationSubring K, s ≠ ⊤ → (∀ x ∈ M, below s ≠ x.1) → ∀ i, InertAt i s → et i = 1)
    (hT : ∀ x ∈ T, ∀ s : ClosureValuationSubring K, below s = x.1 → ∀ i, InertAt i s → et i = 1) : ∃ f c, IsHeckeCharacterModDivisor f c ∧ M \ T ⊆ f.support ∧ (∀ x ∈ T, f x = 0) ∧
      ∀ D : B.HDiv ka K, (∀ v ∈ f.support, D v = 0) → c (piE pi D) = D.prod fun x n => et (frX x) ^ n := by
  have ⟨hp, hl, _, _, hK⟩ := hB
  have fi := LocalFrobenius.fi ho
  have hn : ∀ g, et g ^ et.ker.index = 1 := fun g => by rw [← map_pow]; exact et.ker.pow_index_mem g
  have n0 := fi.index_ne_zero
  generalize et.ker.index = n at hn n0
  obtain ⟨j, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p hp.ne_one
  have o1 : ∀ (n : ℕ) g, et g = 1 → (et ^ n) g = 1 := fun n g h => by rw [MonoidHom.pow_apply, h, one_pow]
  have o2 : ∀ n : ℕ, IsOpen ((et ^ n).ker : Set (GK K)) := fun n => Subgroup.isOpen_mono (H₁ := et.ker) (o1 n) ho
  have pw : ∀ (n : ℕ) (D : B.HDiv ka K), (D.prod fun x n => et (frX x) ^ n) ^ n = ∏ x ∈ D.support, (et ^ n) (frX x) ^ D x := fun n D => by
    rw [Finsupp.prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun x _ => by rw [MonoidHom.pow_apply, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  obtain ⟨M', N, a1, -, a2⟩ := (h3 l p ka K hB T).1 (et ^ m) j (o2 m) (fun g => by rw [MonoidHom.pow_apply, ← pow_mul, mul_comm, hn])
    fun x hx s hs i hi => o1 _ _ (hT x hx s hs i hi)
  have a3 := h1 l p hp hl ka K hK (M \ T) (et ^ p ^ j) (o2 _) (fun s hs h i hi => o1 _ _ (by
      by_cases q : ∃ x ∈ T, below s = x.1
      · obtain ⟨x, hx, q⟩ := q; exact hT x hx s q i hi
      · exact hM s hs (fun x hx e => h x (Finset.mem_sdiff.2 ⟨hx, fun t => q ⟨x, t, e⟩⟩) e) i hi))
    ⟨m, Nat.pos_of_ne_zero (right_ne_zero_of_mul n0), .inl hm, fun g => by rw [MonoidHom.pow_apply, ← pow_mul, hn]⟩
  have fv : ∀ v, ((N + 1) • FunctionFieldLFunctionRoots.fD (M' ∪ M \ T)) v = if v ∈ M' ∪ M \ T then (N + 1 : ℤ) else 0 := fun v => by
    rw [Finsupp.smul_apply, indicatorDivisor_apply]; split_ifs <;> simp
  generalize (N + 1) • FunctionFieldLFunctionRoots.fD (M' ∪ M \ T) = f at fv
  have f0 : 0 ≤ f := fun v => by rw [fv]; split_ifs <;> simp; omega
  have fm : ∀ v ∈ M' ∪ M \ T, v ∈ f.support := fun v hv => by rw [Finsupp.mem_support_iff, fv, if_pos hv]; omega
  obtain ⟨c, c1, c2, c3, c4⟩ := h2 ka K hK l pi hpi f f0 (fun D => D.prod fun x n => et (frX x) ^ n) _ (Nat.pos_of_ne_zero n0)
    (fun D D' => Finsupp.prod_add_index' (fun _ => zpow_zero _) fun _ => zpow_add _)
    (fun D => by rw [pw]; exact Finset.prod_eq_one fun x _ => by rw [MonoidHom.pow_apply, hn, one_zpow]) fun a D a0 hD o => by
      have o' : ∀ v ∈ M' ∪ M \ T, Og v (a - 1) (N + 1) := fun v hv => by have := o v (fm v hv); rwa [fv, if_pos hv] at this
      refine (pow_eq_one_iff_of_coprime (((Nat.Prime.coprime_iff_not_dvd hp).2 hm).pow_left j)).1 ⟨?_, ?_⟩ <;> rw [pw]
      · exact a3 a D a0 hD fun v hv => lt ⟨_, hpi v⟩ (mono (o' v (Finset.mem_union_right _ hv)) (by omega))
      · exact a2 a D a0 hD fun v hv => o' v (Finset.mem_union_left _ hv)
  refine ⟨f, c, ⟨f0, ⟨_, Nat.pos_of_ne_zero n0, c1⟩, c2, c3⟩, fun v hv => fm v (Finset.mem_union_right _ hv), fun x hx => ?_, c4⟩
  rw [fv, if_neg]
  simp [hx, Finset.disjoint_left.1 a1 hx]
theorem reciprocity_implication_holds : RecOf2 := by
  intro h1 h2 h3 h4 l p _ ka K _ _ _ hB pi M et hpi ho hM
  have ⟨hp, hl, _, _, hK⟩ := hB
  obtain ⟨f, c, a1, -, -, a3⟩ := exists_character_eq_prod_frobenius h1 h2 h3 hB hpi M ∅ et ho hM (by simp)
  obtain ⟨f₀, h0⟩ := existsLeastConductor_holds ka K _ f c a1
  have k : ∀ x : B.HPlace ka K, (∀ s : ClosureValuationSubring K, below s = x.1 → ∀ i, InertAt i s → et i = 1) →
      f₀ x = 0 ∧ ∀ g, IsFrobeniusOverPlace x g → et g = c (piE pi (Finsupp.single x 1)) := fun x hx => by
    obtain ⟨f', c', b1, -, b2, b3⟩ := exists_character_eq_prod_frobenius h1 h2 h3 hB hpi M {x} et ho hM (by simpa using hx)
    obtain rfl := eq_of_hkD_of_eq_on_coprime_divisors (base_holds ka K hK) hpi a1 b1 fun D u v => (a3 D u).trans (b3 D v).symm
    have z := b2 x (by simp)
    refine ⟨le_antisymm (z ▸ h0.2 f' b1 x) (h0.1.1 x), fun g hg => ?_⟩
    rw [b3 _ fun v hv => Finsupp.single_eq_of_ne fun e => Finsupp.mem_support_iff.1 hv (e ▸ z), Finsupp.prod_single_index (zpow_zero _), zpow_one]
    exact asFr_holds ka K hK _ et x hx _ _ hg (epsilon_spec ⟨g, hg⟩)
  have k' := fun x (hx : x ∉ M) => k x fun s e => hM s (RankOneTwistsMain.nt (e ▸ x.2.2)) fun y hy q => hx (Subtype.ext (q.symm.trans e) ▸ hy)
  have r := h4 l p ka K hB pi M f₀ c et hpi h0.1 ⟨ho, hM, fun x hx => (k' x hx).2⟩
  refine ⟨f₀, c, h0, fun x hx => by_contra fun e => Finsupp.mem_support_iff.1 hx (k' x e).1, ho, fun s hs h => ?_,
    fun x hx => (k x (r x (Finsupp.notMem_support_iff.1 hx))).2⟩
  obtain ⟨v, hv⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) hs
  exact r v (Finsupp.notMem_support_iff.1 fun e => h v e hv.symm) s hv.symm
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
