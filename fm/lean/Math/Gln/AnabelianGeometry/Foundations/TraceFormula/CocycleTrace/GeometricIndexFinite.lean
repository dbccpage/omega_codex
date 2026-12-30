import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Invariants
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.LocalFrobenius
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.InertiaCriterion
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.ConstantFieldCardinality
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.GeometricIndexFinite
open HE HR LocalFrobenius ComapCoprimePartFixed 
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
theorem mem_ge : g ∈ GeometricGaloisSubgroup₇ p H ↔ g ∈ barPart p H := by
  unfold GeometricGaloisSubgroup₇; rw [Subgroup.mem_inf, mem_fixingSubgroup_iff]; rfl
theorem ks (g : GK K) {x : Cl K} (h : x ∈ kSet (K := K) p) : g x ∈ kSet (K := K) p := by
  obtain ⟨n, hn, hx⟩ := h
  exact ⟨n, hn, by rw [← map_pow, hx]⟩
theorem ge_le : GeometricGaloisSubgroup₇ p H ≤ H := inf_le_left
theorem ge_mono (h : H₁ ≤ H) : GeometricGaloisSubgroup₇ p H₁ ≤ GeometricGaloisSubgroup₇ p H := inf_le_inf_right _ h
theorem ge_of (hg : g ∈ GeometricGaloisSubgroup₇ p H) (h : g ∈ H₁) : g ∈ GeometricGaloisSubgroup₇ p H₁ := ⟨h, hg.2⟩
theorem conj_mem_geometricSubgroup (hg : g ∈ GeometricGaloisSubgroup₇ p H) (h : a * g * a⁻¹ ∈ H₁) : a * g * a⁻¹ ∈ GeometricGaloisSubgroup₇ p H₁ :=
  mem_ge.2 ⟨h, fun x hx => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_ge.1 hg).2 _ (ks _ hx), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]⟩
def ActsOnConstantsAsFrobeniusPow (p : ℕ) (g : GK K) (n : ℕ) : Prop := ∀ x ∈ kSet (K := K) p, g x = x ^ p ^ n
theorem actsAsFrobeniusPow_mul₂ {m : ℕ} (h : ActsOnConstantsAsFrobeniusPow p g n) (h' : ActsOnConstantsAsFrobeniusPow p a m) : ActsOnConstantsAsFrobeniusPow p (g * a) (n + m) := fun x hx => by
  rw [AlgEquiv.mul_apply, h' x hx, map_pow, h x hx, ← pow_mul, ← pow_add]
theorem actsAsFrobeniusPow_zero_of_geometric (h : g ∈ GeometricGaloisSubgroup₇ p H) : ActsOnConstantsAsFrobeniusPow p g 0 := fun x hx => by simpa using (mem_ge.1 h).2 x hx
theorem actsAsFrobeniusPow_geometric_mul (h : g ∈ GeometricGaloisSubgroup₇ p H) (h' : ActsOnConstantsAsFrobeniusPow p a n) : ActsOnConstantsAsFrobeniusPow p (g * a) n := by simpa using actsAsFrobeniusPow_mul₂ (actsAsFrobeniusPow_zero_of_geometric h) h'
theorem ge_div (h : ActsOnConstantsAsFrobeniusPow p g n) (h' : ActsOnConstantsAsFrobeniusPow p a n) (hm : g * a⁻¹ ∈ H) : g * a⁻¹ ∈ GeometricGaloisSubgroup₇ p H := mem_ge.2 ⟨hm, fun x hx => by
  rw [AlgEquiv.mul_apply, h _ (ks _ hx), ← h' _ (ks _ hx), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]⟩
theorem act_iff : act g s = s ↔ ∀ x, g x ∈ s ↔ x ∈ s := by
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · conv_lhs => rw [← h]
    rw [mem_act, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · ext x; rw [mem_act, ← h, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
theorem act_i (h : act g s = s) : act g⁻¹ s = s := by conv_lhs => rw [← h, act_inv]
theorem chp (hB : IsFunctionFieldCharPrimeToEll l p ka K) : CharP (Cl K) p := by
  obtain ⟨hp, -, _, _, hK⟩ := hB
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  infer_instance
theorem near (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) {x : Cl K} (hx : x ∈ s) : ∃ c ∈ kSet (K := K) p, s.valuation (x - c) < 1 := by
  have := chp hB
  obtain ⟨hp, -, _, _, hK⟩ := hB
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have := finite_residueField_below hK s hs
  have := Fintype.ofFinite (IsLocalRing.ResidueField (below s))
  have : CharP (IsLocalRing.ResidueField (below s)) p := by
    rw [CharP.charP_iff_prime_eq_zero hp, ← map_natCast (IsLocalRing.residue (below s)),
      show (p : below s) = 0 from Subtype.ext (by simp), map_zero]
  obtain ⟨m, -, hm⟩ := FiniteField.card (IsLocalRing.ResidueField (below s)) p
  exact FamCut.exists_const_congr_of_finite_residueField s (d := m) (by unfold DegIs; rw [Nat.card_eq_fintype_card, hm]) hx
theorem frob (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) (h : act g s = s) (hp : ActsOnConstantsAsFrobeniusPow p g n) (x : Cl K) (hx : x ∈ s) : s.valuation (g x - x ^ p ^ n) < 1 := by
  have := chp hB
  have : Fact p.Prime := ⟨hB.1⟩
  obtain ⟨c, hc, e⟩ := near hB hs hx
  have : g x - x ^ p ^ n = g (x - c) - (x - c) ^ p ^ n := by rw [map_sub, hp c hc, sub_pow_char_pow]; ring
  rw [this]
  refine Valuation.map_sub_lt _ (val_keep g s (act_iff.1 h) _ e) ?_
  rw [map_pow]; exact pow_lt_one₀ zero_le e (pow_ne_zero _ hB.1.ne_zero)
theorem kin (hB : IsFunctionFieldCharPrimeToEll l p ka K) {c : Cl K} (hc : c ∈ kSet (K := K) p) : c ∈ s := by
  by_cases h : c = 0
  · simp [h]
  rw [← s.valuation_le_one_iff, FamCut.valuation_eq_one_of_mem_constants₂ hB.1 s hc h]
theorem actsAsFrobeniusPow_of_valuation_lt_one (hB : IsFunctionFieldCharPrimeToEll l p ka K) (h : ∀ x ∈ s, s.valuation (g x - x ^ p ^ n) < 1) : ActsOnConstantsAsFrobeniusPow p g n := fun c hc => by
  have := chp hB
  have : Fact p.Prime := ⟨hB.1⟩
  by_contra e
  have k : g c - c ^ p ^ n ∈ ConstantSubfieldAlgClosed.kSub (F := K) p := sub_mem (ks g hc) (pow_mem hc _)
  exact (h c (kin hB hc)).ne (FamCut.valuation_eq_one_of_mem_constants₂ hB.1 s k (sub_ne_zero.2 e))
theorem fr_iff (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) (hn : 1 ≤ n) : Fr p g s n ↔ act g s = s ∧ ActsOnConstantsAsFrobeniusPow p g n :=
  ⟨fun h => ⟨act_iff.2 h.2.1, actsAsFrobeniusPow_of_valuation_lt_one hB h.2.2⟩, fun h => ⟨hn, act_iff.1 h.1, frob hB hs h.1 h.2⟩⟩
theorem in_iff (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) : InertAt g s ↔ act g s = s ∧ ActsOnConstantsAsFrobeniusPow p g 0 :=
  ⟨fun h => ⟨act_iff.2 h.1, actsAsFrobeniusPow_of_valuation_lt_one hB (by simpa using h.2)⟩, fun h => ⟨act_iff.1 h.1, by simpa using frob hB hs h.1 h.2⟩⟩
theorem ge_in (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) (h : InertAt g s) (hg : g ∈ H) : g ∈ GeometricGaloisSubgroup₇ p H :=
  mem_ge.2 ⟨hg, by simpa [ActsOnConstantsAsFrobeniusPow] using ((in_iff hB hs).1 h).2⟩
theorem mem_inertiaOff_of_act_eq (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : IsPlaceOff Z s) (hg : g ∈ GeometricGaloisSubgroup₇ p H) (h : act g s = s) : g ∈ InertiaOff₂ Z :=
  ⟨s, hs, (in_iff hB hs.1).2 ⟨h, actsAsFrobeniusPow_zero_of_geometric hg⟩⟩
theorem mem_geometricCocycles_iff {z : GK K → Fin d → PadicAlgClosure₃ l} : z ∈ GeometricCocycles₂ p H Z f ↔ ContinuousOn z (GeometricGaloisSubgroup₇ p H) ∧ (∀ g ∉ GeometricGaloisSubgroup₇ p H, z g = 0) ∧ (∀ g ∈ InertiaOff₂ Z, z g = 0) ∧
    ∀ g ∈ GeometricGaloisSubgroup₇ p H, ∀ h ∈ GeometricGaloisSubgroup₇ p H, z (g * h) = z g + (du f g).mulVec (z h) := by
  have e : barPart p H = (GeometricGaloisSubgroup₇ p H : Set (GK K)) := Set.ext fun _ => mem_ge.symm
  unfold GeometricCocycles₂; rw [e]
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x h => exact h
  | zero => exact ⟨continuousOn_const, fun _ _ => rfl, fun _ _ => rfl, by simp⟩
  | add x y _ _ h k => exact ⟨h.1.add k.1, fun g e => by simp [h.2.1 g e, k.2.1 g e], fun g e => by simp [h.2.2.1 g e, k.2.2.1 g e],
      fun g e a e' => by simp only [Pi.add_apply, h.2.2.2 g e a e', k.2.2.2 g e a e', mulVec_add]; abel⟩
  | smul c x _ h => exact ⟨h.1.const_smul c, fun g e => by simp [h.2.1 g e], fun g e => by simp [h.2.2.1 g e],
      fun g e a e' => by simp only [Pi.smul_apply, h.2.2.2 g e a e', mulVec_smul, smul_add]⟩
theorem dualRep_one (h : IsMultiplicativeOn₄ H f) : du f 1 = 1 := by simp [du, h.1]
theorem dualRep_mul (h : IsMultiplicativeOn₄ H f) (hg : g ∈ H) (ha : a ∈ H) : du f (g * a) = du f g * du f a := by
  unfold du; rw [_root_.mul_inv_rev, h.2 _ (H.inv_mem ha) _ (H.inv_mem hg), transpose_mul]
theorem dualRep_mulVec_mulVec (h : IsMultiplicativeOn₄ H f) (hg : g ∈ H) (ha : a ∈ H) (v) : du f g *ᵥ du f a *ᵥ v = du f (g * a) *ᵥ v := by
  rw [mulVec_mulVec, dualRep_mul h hg ha]
theorem inv_mem_inertiaOff (h : g ∈ InertiaOff₂ Z) : g⁻¹ ∈ InertiaOff₂ Z := by
  obtain ⟨s, hs, h⟩ := h
  have k := act_iff.1 (act_i (act_iff.2 h.1))
  refine ⟨s, hs, k, fun x hx => ?_⟩
  have := h.2 _ ((k x).2 hx)
  rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, Valuation.map_sub_swap] at this
theorem dualRep_eq_one_of_mem_inertiaOff (h : IsEllAdicRepUnramifiedOff H Z f) (hg : g ∈ H) (hi : g ∈ InertiaOff₂ Z) : du f g = 1 := by
  unfold du; rw [h.2.2.2 _ (H.inv_mem hg) (inv_mem_inertiaOff hi), transpose_one]
theorem continuousOn_dualRep (h : IsEllAdicRepUnramifiedOff H Z f) : ContinuousOn (du f) H :=
  (continuous_id.matrix_transpose).comp_continuousOn (h.2.1.comp continuous_inv.continuousOn fun _ hg => H.inv_mem hg)
theorem ex_tt (hT : IsUnramifiedNormalTower p H H₁ Z f F n) : ∃ T, TT p H₁ Z f F T := by
  obtain ⟨-, h2, h3, -, -, hR, hF, -⟩ := hT
  have c1 : ∀ g ∈ GeometricGaloisSubgroup₇ p H₁, F⁻¹ * g * F ∈ GeometricGaloisSubgroup₇ p H₁ := fun g hg => by
    simpa using conj_mem_geometricSubgroup (a := F⁻¹) hg (h3 _ (H.inv_mem hF) _ hg.1)
  let t : (GK K → Fin d → PadicAlgClosure₃ l) →ₗ[PadicAlgClosure₃ l] (GK K → Fin d → PadicAlgClosure₃ l) :=
    LinearMap.pi fun g => (du f F).mulVecLin ∘ₗ LinearMap.proj (F⁻¹ * g * F)
  refine ⟨t.restrict fun z hz => ?_, fun _ _ => rfl⟩
  obtain ⟨z1, z2, z3, z4⟩ := mem_geometricCocycles_iff.1 hz
  refine mem_geometricCocycles_iff.2 ⟨?_, fun g hg => ?_, fun g hg => ?_, fun g hg h hh => ?_⟩
  · exact (continuous_const.matrix_mulVec continuous_id).comp_continuousOn (z1.comp (by fun_prop) c1)
  · show du f F *ᵥ z _ = 0
    rw [z2, mulVec_zero]
    exact fun e => hg (by simpa [mul_assoc] using conj_mem_geometricSubgroup (a := F) e (h3 _ hF _ e.1))
  · show du f F *ᵥ z _ = 0
    rw [z3, mulVec_zero]
    simpa using ConstantFieldCardinality.inertiaOff_conj_mem Z g hg F⁻¹
  · show du f F *ᵥ z _ = du f F *ᵥ z _ + du f g *ᵥ du f F *ᵥ z _
    rw [show F⁻¹ * (g * h) * F = F⁻¹ * g * F * (F⁻¹ * h * F) by group, z4 _ (c1 g hg) _ (c1 h hh), mulVec_add,
      dualRep_mulVec_mulVec hR.1 hF (h2 (c1 g hg).1), dualRep_mulVec_mulVec hR.1 (h2 hg.1) hF]
    congr 3; group
theorem isUnramifiedNormalTower_geometric_mul (hT : IsUnramifiedNormalTower p H H₁ Z f F n) (hg : g ∈ GeometricGaloisSubgroup₇ p H) : IsUnramifiedNormalTower p H H₁ Z f (g * F) n := by
  obtain ⟨h1, h2, h3, h4, h5, hR, hF, h6, h7⟩ := hT
  exact ⟨h1, h2, h3, h4, h5, hR, H.mul_mem hg.1 hF, h6, actsAsFrobeniusPow_geometric_mul hg h7⟩
theorem isUnramifiedNormalTower_self (hT : IsUnramifiedNormalTower p H H₁ Z f F n) : IsUnramifiedNormalTower p H H Z f F n := by
  obtain ⟨h1, h2, h3, h4, h⟩ := hT
  exact ⟨Subgroup.isOpen_mono h2 h1, le_rfl, fun g hg h hh => H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg), fun _ h => h.1, h⟩
theorem normal_geometricSubgroup_subgroupOf (hT : IsUnramifiedNormalTower p H H₁ Z f F n) : ((GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H)).Normal :=
  ⟨fun a ha g => conj_mem_geometricSubgroup a.2 (hT.2.2.1 _ g.2.1 _ ha.1)⟩
theorem finite_geometricSubgroup_quotient (hT : IsUnramifiedNormalTower p H H₁ Z f F n) : Finite (GeometricGaloisSubgroup₇ p H ⧸ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H)) := by
  have := fi hT.1
  have e : (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H) = H₁.subgroupOf (GeometricGaloisSubgroup₇ p H) := by
    ext x; exact ⟨fun h => h.1, fun h => ge_of x.2 h⟩
  rw [e]; infer_instance
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.GeometricIndexFinite
