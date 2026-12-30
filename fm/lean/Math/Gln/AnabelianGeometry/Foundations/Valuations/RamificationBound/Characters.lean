import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.IntegralDerivations
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProduct.Coefficients
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.Characters₂
open HE HR LocalFrobenius ComapCoprimePartFixed FieldOfCover IntegralDerivations FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂
theorem hk {ka K R : Type} [Field ka] [Field K] [Algebra ka K] [CommMonoid R] {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    {f D : B.HDiv ka K} {ch : Ide ka K →* Rˣ} (h : IsHeckeCharacterModDivisor f ch) {a : K} (a0 : a ≠ 0) (hD : B.IsDivOf ka K a D)
    (h1 : ∀ v ∈ f.support, D v = 0 ∧ Og v (a - 1) (f v)) : ch (piE pi D) = 1 := by
  let x : Ide ka K := ⟨fun _ => Units.mk0 a a0, D.finite_support.subset fun v hv e => hv (by simp [hD v _ (hpi v), e])⟩
  have hu : IsUnitAtAllPlaces (x * (piE pi D)⁻¹) := fun v => by
    have := B.Voc_unif_ne_zero v (hpi v)
    simp [x, piE, hD v _ (hpi v), zpow_ne_zero _ this]
  have := h.2.2.2 (x * (piE pi D)⁻¹) (Subgroup.subset_closure ⟨hu, fun v => by
    by_cases e : f v = 0
    · rw [e]; exact BoundedPoleProjection.of_mem (sub_mem ((v.1.valuation_le_one_iff _).1 (hu v).le) (one_mem _))
    · have := h1 v (Finsupp.mem_support_iff.2 e)
      simpa [ideleComponentFamily, x, piE, this.1] using this.2⟩)
  rwa [map_mul, h.2.2.1 x ⟨_, fun _ => rfl⟩, one_mul, map_inv, inv_eq_one] at this
theorem o1i {G R : Type} [CommRing R] (μ : G → R) (g : G) : o1 μ g = 1 ↔ μ g = 1 :=
  ⟨fun h => by simpa [o1] using congrFun (congrFun h 0) 0, fun h => by ext i j; fin_cases i; fin_cases j; simp [o1, h]⟩
def mh {G R : Type} [Group G] [CommRing R] {H : Subgroup G} {μ : G → R} (h : IsMultiplicativeOn₄ H (o1 μ)) : H →* R where
  toFun g := μ g
  map_one' := (o1i μ 1).1 h.1
  map_mul' a b := by simpa [o1] using congrFun (congrFun (h.2 a a.2 b b.2) 0) 0
def ReciprocityOnCoversWithConductor (l p : ℕ) [Fact l.Prime] (K : Type) [Field K] : Prop := ∀ (H : Subgroup (GK K)) (μ : GK K → PadicAlgClosureIntegers₅ l) (Z : ValuationSubringSet K), IsOpenGaloisSubgroup₂ H → Z.Finite → IsOpenKernelRepresentation H (InertiaOff₂ Z) (o1 μ) →
  ∃ N : ℕ, ∀ y (c : ClosureValuationSubring K → ℤ), ProductFormulaTraceTheory.IsSeparableFixedBy H y → y ≠ 0 → c ⊤ = 0 → (∀ s t, s ≠ ⊤ → IsUniformizerFixedBy H s t → s.valuation y = s.valuation t ^ c s ∧
    (below s ∈ Z → s.valuation (y - 1) ≤ s.valuation t ^ (N + 1 : ℤ))) → dv p H (o1 μ) c = 1
theorem rk (hD : FieldOfCoverExists) (hR : Rec) {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (hB : IsFunctionFieldCharPrimeToEll l p ka K) (E : LocalFrobeniusFacts p K) :
    ReciprocityOnCoversWithConductor l p K := by
  intro H μ Z hH hZ hμ
  obtain ⟨ka', K', _, _, _, j, i, r, b, hB', -, h1, h2, h3⟩ := hD l p ka K hB H hH
  let φ : K' →+* Cl K := j.toRingHom.comp (algebraMap K' _)
  have hφ : ∀ x, ProductFormulaTraceTheory.IsSeparableFixedBy H (φ x) := fun x => (h2 _).2 ⟨x, rfl⟩
  have hcm : ∀ x, (b x).1.out.comap φ = x.1 := fun x => (h3 x).1
  have := hB'.2.2.1
  have hb := base_holds ka' K' hB'.2.2.2.2
  choose t ht using hb.1
  let pi : B.HPlace ka' K' → K'ˣ := fun v => Units.mk0 (t v) (BoundedPoleProjection.ne0 (ht v))
  have bi : Function.Injective fun x => (b x).1 := Subtype.val_injective.comp b.injective
  have hM := (fin_r E hH hZ).preimage bi.injOn
  let m : H →* (ProductFormulaTraceTheory.PadicAlgClosure₃ l)ˣ := ((algebraMap (PadicAlgClosureIntegers₅ l) (ProductFormulaTraceTheory.PadicAlgClosure₃ l)).toMonoidHom.comp (mh hμ.1)).toHomUnits
  have hm : ∀ g : H, (m g : ProductFormulaTraceTheory.PadicAlgClosure₃ l) = (μ g : PadicAlgClosureIntegers₅ l) := fun _ => rfl
  have hm1 : ∀ g : H, m g = 1 ↔ o1 μ g = 1 := fun g => by
    rw [o1i, ← Units.val_eq_one, hm, OneMemClass.coe_eq_one]
  obtain ⟨f, ch, hf, hfM, -, -, hG⟩ := hR l p ka' K' hB' pi hM.toFinset (m.comp i.toMulEquiv.toMonoidHom) ht
    (by
      convert hμ.2.1.preimage (continuous_subtype_val.comp i.continuous) using 1
      ext g
      exact (hm1 (i g)).trans (and_iff_right (i g).2).symm)
    (fun s hs hx g hg => by
      have hs' : s.comap j.symm.toRingHom ≠ ⊤ := fun e => hs (eq_top_iff.2 fun x _ => by
        have : j x ∈ s.comap j.symm.toRingHom := e ▸ trivial
        simpa using this)
      refine (hm1 (i g)).2 (hμ.2.2 _ (i g).2 ⟨s.comap j.symm.toRingHom, ⟨hs', fun hz => ?_⟩, fun a => ?_, fun a ha => ?_⟩)
      · refine hx (b.symm ⟨mk H _, out_ne hs'⟩) (hM.mem_toFinset.2 ?_) ?_
        · obtain ⟨g, -, e⟩ := (mk_eq (mk H (s.comap j.symm.toRingHom))).1 rfl
          simp only [Set.mem_preimage, b.apply_symm_apply]
          exact ⟨out_ne hs', by rw [← e, below_act]; exact hz⟩
        · rw [← hcm, b.apply_symm_apply, out_cm φ hφ]
          ext x; simp [below, φ]
      · obtain ⟨a, rfl⟩ := j.surjective a
        rw [← h1]; simpa using hg.1 a
      · obtain ⟨a, rfl⟩ := j.surjective a
        rw [← h1, vlt]; simpa using hg.2 a (by simpa using ha))
  refine ⟨f.support.sup fun v => (f v).toNat, fun y c hy y0 c0 hc => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, y = φ a := (h2 y).1 hy
  have a0 : a ≠ 0 := by simpa using y0
  obtain ⟨D, hD⟩ := hb.2.2.2.2.1 a a0
  have hc' := fun x u (hu : B.IsUnif x u) => hc (b x).1.out (φ u) (b x).2 ((uf_map_iff_isUnif φ h2 x (hcm x) u).2 hu)
  have inj := fun x => zpow_right_injective₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero x (ht x))) (ht x).1.ne
  have e1 : ∀ x, c (b x).1.out = D x := fun x => by
    have := (comap_valuation_eq_zpow_iff _ _ _ _ _).2 (hc' x _ (ht x)).1
    rw [hcm] at this
    exact inj x (this.symm.trans (hD x _ (ht x)))
  have e2 : ∀ v ∈ f.support, D v = 0 ∧ Og v (a - 1) (f v) := fun v hv => by
    have o : Og v (a - 1) ((f.support.sup fun v => (f v).toNat : ℕ) + 1) := fun u hu => by
      have := (hc' v u hu).2 (hM.mem_toFinset.1 (hfM hv)).2
      rwa [← map_one φ, ← map_sub, ← comap_valuation_le_zpow_iff, hcm] at this
    have := Finset.le_sup (f := fun v => (f v).toNat) hv
    refine ⟨inj v ?_, BoundedPoleProjection.mono o (by omega)⟩
    show _ ^ _ = _ ^ _
    rw [← hD v _ (ht v), zpow_zero]
    exact v1 _ (BoundedPoleProjection.lt ⟨_, ht v⟩ (BoundedPoleProjection.mono o (by omega)))
  have e3 := hk (pi := pi) ht hf.1 a0 hD e2
  rw [EulerProductIdeleCharacter.piE_prod, Finsupp.prod, ← inv_eq_one, ← Finset.prod_inv_distrib, ← Units.val_eq_one, Units.coe_prod] at e3
  unfold dv
  rw [finprod_eq_prod_of_mulSupport_subset (s := D.support.image fun x => (b x).1), Finset.prod_image bi.injOn]
  · rw [← OneMemClass.coe_eq_one, ← e3, SubmonoidClass.coe_finset_prod]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hx' : x ∉ f.support := fun e => Finsupp.mem_support_iff.1 hx (e2 x e).1
    let F : H := ⟨_, (E H hH _ (b x).2).1⟩
    have := hG x hx' (i.symm F) ((h3 x).2.2 _ (by rw [i.apply_symm_apply]))
    have e : m F = _ := (congrArg m (i.apply_symm_apply F)).symm.trans this
    rw [← e, ← zpow_neg, ← map_zpow, hm, e1]
    simp [o1, F]
  · intro o ho
    have c1 : c o.out ≠ 0 := fun e => ho (by simp [e, hμ.1.1])
    have o1' : o.out ≠ ⊤ := fun e => c1 (e ▸ c0)
    obtain ⟨x, hx⟩ := b.surjective ⟨o, o1'⟩
    obtain rfl : (b x).1 = o := by rw [hx]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 (e1 x ▸ c1)))
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.Characters₂
