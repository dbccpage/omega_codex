import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldBaseChange.ClosureIdentification
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldBaseChange.Induction
import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.Different
import Gln.AnabelianGeometry.Foundations.LFunctions.InducedEulerProduct.LocalFactor
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.SeparableFixedElement
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.ConjugateElement
open HE HR FunctionFieldLanglands CommonElement ClosureIdentification Induction₄ ProductFormulaTraceTheory.LocalFrobenius
variable {K K' : Type} [Field K] [Field K']
theorem setup [Algebra K K'] [FiniteDimensional K K'] [Algebra.IsSeparable K K'] : ∃ (H : Subgroup (GK K)) (T : Tr K' H), ProductFormulaTraceTheory.IsOpenGaloisSubgroup₂ H ∧ Continuous T.i.symm ∧
    (∀ x, T.j (algebraMap K' _ (algebraMap K K' x)) = algebraMap K _ x) ∧ ∀ y, ProductFormulaTraceTheory.IsSeparableFixedBy H y ↔ ∃ x, y = T.j (algebraMap K' _ x) := by
  let φ : K' →ₐ[K] Cl K := IsAlgClosed.lift
  let e : K' ≃ₐ[K] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional K φ.fieldRange := e.toLinearEquiv.finiteDimensional
  obtain ⟨j, a, i, c, c', b⟩ := galois_group_transport K K' φ.fieldRange e.toRingEquiv
  have a' : ∀ x, j (algebraMap K' _ x) = φ x := a
  refine ⟨_, ⟨j, i, c, b⟩, φ.fieldRange.fixingSubgroup_isOpen, c', fun x => (a' _).trans (φ.commutes x), fun y => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := FunctionFieldLFunctionRoots.mem_of_isSeparable_of_fixingSubgroup_fixed φ.fieldRange y (IsSeparable.tower_top _ h.1) h.2
    exact ⟨x, hx.symm.trans (a' x).symm⟩
  · rintro ⟨x, rfl⟩
    exact (a' x).symm ▸ ⟨(Algebra.IsSeparable.isSeparable K x).map φ φ.injective, fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ ⟨x, rfl⟩⟩
theorem fixed_top_iff_exists_algebraMap (y : Cl K) : ProductFormulaTraceTheory.IsSeparableFixedBy ⊤ y ↔ ∃ x, y = (tid K).j (algebraMap K _ x) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 (FunctionFieldLFunctionRoots.mem_of_isSeparable_of_fixingSubgroup_fixed ⊥ y (IsSeparable.tower_top _ h.1) fun g _ => h.2 g trivial)
    exact ⟨x, hx.symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨isSeparable_algebraMap x, fun g _ => g.commutes x⟩
variable {H : Subgroup (GK K)} (T : Tr K' H)
theorem uf {ka : Type} [Field ka] [Algebra ka K'] (h : ∀ y, ProductFormulaTraceTheory.IsSeparableFixedBy H y ↔ ∃ x, y = T.j (algebraMap K' _ x)) (W : P ka K') {s} (e : below (T.cm s) = W.1) {t} (u : B.IsUnif W t) :
    ProductFormulaTraceTheory.IsUniformizerFixedBy H s (T.j (algebraMap K' _ t)) := by
  have v : ∀ x, W.1.valuation x < 1 ↔ s.valuation (T.j (algebraMap K' _ x)) < 1 := fun x => by
    rw [← e, ← T.val]; exact comap_valuation_lt_one_iff_map _ _ x
  refine ⟨(h _).2 ⟨t, rfl⟩, (v t).1 u.1, fun y hy l => ?_⟩
  obtain ⟨x, rfl⟩ := (h y).1 hy
  obtain ⟨⟨c, hc⟩, rfl⟩ := (W.1.valuation_le_iff _ _).1 (u.2 x ((v x).2 l))
  rw [← e] at hc
  exact (s.valuation_le_iff _ _).2 ⟨⟨T.j (algebraMap K' _ c), hc⟩, by simp⟩
variable {l p r : ℕ} [Fact l.Prime] {ka : Type} [Field ka] [Algebra ka K]
theorem unr (hB : ProductFormulaTraceTheory.IsFunctionFieldCharPrimeToEll l p ka K) (hH : ProductFormulaTraceTheory.IsOpenGaloisSubgroup₂ H) {s} (hs : s ≠ ⊤) {t} (t0 : t ≠ 0) (a : ProductFormulaTraceTheory.IsUniformizerFixedBy ⊤ s t) (b : ProductFormulaTraceTheory.IsUniformizerFixedBy H s t) {g} (hg : InertAt g s) : g ∈ H := by
  obtain ⟨k, -, -, e⟩ := (ProductFormulaTraceTheory.derivation_different_holds l p ka K hB ⊤ s isOpen_univ hs).2 H le_top (ProductFormulaTraceTheory.ee H s) hH (by simp [ProductFormulaTraceTheory.ee])
  have := e t t a b
  have h1 : ProductFormulaTraceTheory.ee H s = 1 := (pow_right_strictAnti₀ (zero_lt_iff.2 (by simpa using t0)) a.2.1).injective (by simpa using this.symm)
  exact Subgroup.relIndex_eq_one.1 h1 (Subgroup.subset_closure hg)
theorem inv_mul_mul_mem_inertia₂ {Z : ValuationSubringSet K} {g : GK K} (h : g ∈ ProductFormulaTraceTheory.InertiaOff₂ Z) (x : GK K) : x⁻¹ * g * x ∈ ProductFormulaTraceTheory.InertiaOff₂ Z := by
  obtain ⟨s, a, b⟩ := h
  have := ComapCoprimePartFixed.fr_conj 1 (n := 1) x⁻¹ (g := g) ⟨le_rfl, b.1, by simpa using b.2⟩
  exact ⟨_, of_act x⁻¹ a, by simpa using this.2.1, by simpa using this.2.2⟩
theorem exists_conj_hasFiniteOrderEigenvalues (e1 : ProductFormulaTraceTheory.E1) (di : ProductFormulaTraceTheory.FieldOfCoverExists) (k0 : K0) (z1 : Z1) (hB : ProductFormulaTraceTheory.IsFunctionFieldCharPrimeToEll l p ka K) (hH : ProductFormulaTraceTheory.IsOpenGaloisSubgroup₂ H) {Z : ValuationSubringSet K} (hZ : Z.Finite) (σ : Gal K' l r) (c : Continuous T.i.symm)
    (u : ∀ g : H, g.1 ∈ ProductFormulaTraceTheory.InertiaOff₂ Z → σ.ρ (T.i.symm g) = 1) {z} (hz : Pos z) (o : σ.ρ z = 1) : ∃ w, Pos w ∧ ∀ x, ∃ h, HasFiniteOrderEigenvalues (σ.ρ (T.i.symm ⟨x⁻¹ * w * x, h⟩)) := by
  have E : LocalFrobeniusFacts p K := fun H h => (e1 l p ka K hB H h).2
  have hN : ProductFormulaTraceTheory.IsOpenGaloisSubgroup₂ H.normalCore := ProductFormulaTraceTheory.SeparableExtension.core hH
  obtain ⟨k2, L, _, _, _, j, i, -, -, ⟨hp, hl, _, _, hL⟩, -, q, -⟩ := di l p ka K hB _ hN
  let R : Tr L H.normalCore := ⟨j, i.toMulEquiv, i.continuous, q⟩
  have := fi hN
  have nm : ∀ (x : GK K) (g : H.normalCore), x⁻¹ * g * x ∈ H := fun x g => by simpa using g.2 x⁻¹
  let cj : GK K → H.normalCore →* H := fun x => ⟨⟨fun g => ⟨x⁻¹ * g * x, nm x g⟩, by simp⟩, fun a b => Subtype.ext (by simp [mul_assoc])⟩
  let τ : GK K → Gal L l r := fun x => res σ (T.i.symm.toMonoidHom.comp ((cj x).comp R.i.toMonoidHom))
    (c.comp (((continuous_const.mul (continuous_subtype_val.comp R.c)).mul continuous_const).subtype_mk _))
  have l0 : (l : k2) ≠ 0 := fun e => hl ((Nat.prime_dvd_prime_iff_eq hp Fact.out).1 ((CharP.cast_eq_zero_iff k2 p l).1 e)).symm
  obtain ⟨w, pw', fo⟩ := common k0 z1 hL l0 (fun x : GK K ⧸ H.normalCore => τ x.out) (fun x => (R.fin E hN hZ).subset (by
    rintro _ ⟨V, rfl, n⟩
    by_contra m
    refine n fun s hs g hg => ?_
    obtain ⟨s, rfl⟩ := R.surj s
    exact u _ (inv_mul_mul_mem_inertia₂ ⟨s, ⟨fun t => V.2.2 (by rw [← hs, t]; rfl), fun t => m ⟨s, t, hs⟩⟩, (R.inert g s).1 hg⟩ _))) fun x => by
    obtain ⟨m, m1, hm⟩ := pw _ hN (x.out * T.i z * x.out⁻¹)
    obtain ⟨g, hg⟩ := R.ex hm
    refine ⟨g, (R.pos g).2 (hg ▸ pos_pow (pos_conj ((T.pos z).1 hz) _) m1), ?_⟩
    have : cj x.out (R.i g) = T.i (z ^ m) := Subtype.ext (by
      change x.out⁻¹ * (R.i g).1 * x.out = _
      rw [hg, conj_pow]; simp [mul_assoc])
    change HasFiniteOrderEigenvalues (σ.ρ (T.i.symm (cj x.out (R.i g))))
    rw [this, T.i.symm_apply_apply, map_pow, o, one_pow]; exact hasFiniteOrderEigenvalues_one
  refine ⟨_, (R.pos w).1 pw', fun x => ⟨nm x _, ?_⟩⟩
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul H.normalCore x
  have a : HasFiniteOrderEigenvalues (σ.ρ (T.i.symm (cj (x : GK K ⧸ H.normalCore).out (R.i w)))) := fo x
  have : (⟨_, nm x (R.i w)⟩ : H) = ⟨n, H.normalCore_le n.2⟩ * cj (x * n) (R.i w) * ⟨n, H.normalCore_le n.2⟩⁻¹ := Subtype.ext (by simp [cj, mul_assoc])
  rw [hn] at a
  rw [this, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, HasFiniteOrderEigenvalues, charpoly_generalLinearGroup_conj]
  exact a
end PadicSections.G.PurityGeneralLinear.ConjugateElement
