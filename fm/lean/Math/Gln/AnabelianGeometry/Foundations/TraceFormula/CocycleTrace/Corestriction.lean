import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Invariants
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.LocalFrobenius
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.InertiaCriterion
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.ConstantField
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusElements.ConstantCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.Corestriction₂
open HE HR LocalFrobenius ComapCoprimePartFixed 
section
variable {K : Type} [Field K]
theorem below_act_eq_below₂ (g : GK K) (s : ClosureValuationSubring K) : below (act g s) = below s := by
  ext a; simp [below, act]
theorem conj_mem_inertiaOff₃ (Z : ValuationSubringSet K) (g : GK K) (hg : g ∈ InertiaOff₂ Z) (h : GK K) : h * g * h⁻¹ ∈ InertiaOff₂ Z := by
  obtain ⟨s, ⟨s1, s2⟩, s3⟩ := hg
  refine ⟨act h s, ⟨fun e => s1 (eq_top_iff.2 fun a _ => ?_), by rwa [below_act_eq_below₂]⟩, inert_conj h s3⟩
  have : h a ∈ act h s := e ▸ trivial
  simpa [act] using this
theorem finite_places_above₅ (H : Subgroup (GK K)) (hH : IsOpenGaloisSubgroup₂ H) (V : ValuationSubring K) : {o : PlaceOrbitQuotient H | below o.out = V}.Finite := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have := H.quotient_finite_of_isOpen hH
  rcases Set.eq_empty_or_nonempty {o : PlaceOrbitQuotient H | below o.out = V} with h | ⟨o₀, h₀⟩
  · rw [h]; exact Set.finite_empty
  refine (Set.finite_range fun c : GK K ⧸ H => (Quot.mk _ (act c.out⁻¹ o₀.out) : PlaceOrbitQuotient H)).subset fun o ho => ?_
  obtain ⟨g, hg⟩ := InfinitelyManyPlacesLemmas.conj o₀.out o.out (h₀.trans ho.symm)
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
  refine ⟨(g⁻¹ : GK K), Eq.trans (Quot.sound ⟨h, h.2, ?_⟩) o.out_eq⟩
  have : ∀ (a b : GK K) u, act a (act b u) = act (a * b) u := fun a b u => by ext; rfl
  rw [e, this, ← hg]; simp
theorem cst {l p : ℕ} {ka : Type} [Field ka] [Algebra ka K] (hB : IsFunctionFieldCharPrimeToEll l p ka K) (H : Subgroup (GK K)) (hH : IsOpenGaloisSubgroup₂ H) : ∃ r, 1 ≤ r ∧
    Nat.card {x // x ∈ kSet (K := K) p ∧ ∀ g ∈ H, g x = x} = p ^ r ∧ (∀ g ∈ H, ∀ j, (∀ x ∈ kSet (K := K) p, g x = x ^ p ^ j) → r ∣ j) ∧
    ∃ F ∈ H, ∀ n, ∀ x ∈ kSet (K := K) p, (F ^ n) x = x ^ p ^ (r * n) := by
  obtain ⟨hp, -, _, _, hK⟩ := hB
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨r, hr, h1, F, hF, h2⟩ := LabelledCurveModuli.openSubgroupActsOnConstants_holds p ka K hp hK H hH
  have cd : ∀ a, 1 ≤ a → Nat.card {x : Cl K // x ^ p ^ a = x} = p ^ a := fun a ha => AffineCurveCorrespondences.card_fixed_pow_prime_pow p a ha
  refine ⟨r, hr, ?_, fun g hg j hj => ?_, F, hF, fun n x hx => ?_⟩
  · rw [← cd r hr]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨fun h => by rw [← h2 x h.1, h.2 F hF], fun h => ⟨⟨r, hr, h⟩, fun g hg => h1 g hg x ⟨r, hr, h⟩ h⟩⟩)
  · obtain ⟨g', hg', e⟩ := LabelledCurveModuli.frobenius_on_constants_mod H r j ⟨F, hF, h2⟩ ⟨g, hg, hj⟩
    by_contra h
    have c := cd _ (Nat.pos_of_ne_zero fun e => h (Nat.dvd_of_mod_eq_zero e))
    have := Nat.finite_of_card_ne_zero (c ▸ pow_ne_zero _ hp.ne_zero)
    have := Nat.card_le_card_of_injective (Subtype.map (p := fun x : Cl K => x ^ p ^ r = x) (q := fun x => x ^ p ^ (j % r) = x) id fun x hx => by
      rw [id, ← e x ⟨r, hr, hx⟩, h1 g' hg' x ⟨r, hr, hx⟩ hx]) (Subtype.map_injective _ Function.injective_id)
    rw [c, cd r hr, Nat.pow_le_pow_iff_right hp.one_lt] at this
    exact absurd (Nat.mod_lt j hr) this.not_gt
  · induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, h2 x hx, ← pow_mul, ← pow_add, mul_add, mul_one, add_comm]
end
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
theorem conj_mem_geometricSubgroup_of_mem (hg : g ∈ GeometricGaloisSubgroup₇ p H) (h : a * g * a⁻¹ ∈ H₁) : a * g * a⁻¹ ∈ GeometricGaloisSubgroup₇ p H₁ :=
  mem_ge.2 ⟨h, fun x hx => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_ge.1 hg).2 _ (ks _ hx), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]⟩
def IsFrobeniusPowerOnConstants (p : ℕ) (g : GK K) (n : ℕ) : Prop := ∀ x ∈ kSet (K := K) p, g x = x ^ p ^ n
theorem actsAsFrobeniusPow_mul_add {m : ℕ} (h : IsFrobeniusPowerOnConstants p g n) (h' : IsFrobeniusPowerOnConstants p a m) : IsFrobeniusPowerOnConstants p (g * a) (n + m) := fun x hx => by
  rw [AlgEquiv.mul_apply, h' x hx, map_pow, h x hx, ← pow_mul, ← pow_add]
theorem actsAsFrobeniusPow_zero_of_mem_geometric (h : g ∈ GeometricGaloisSubgroup₇ p H) : IsFrobeniusPowerOnConstants p g 0 := fun x hx => by simpa using (mem_ge.1 h).2 x hx
theorem actsAsFrobeniusPow_mul_of_mem_geometric (h : g ∈ GeometricGaloisSubgroup₇ p H) (h' : IsFrobeniusPowerOnConstants p a n) : IsFrobeniusPowerOnConstants p (g * a) n := by simpa using actsAsFrobeniusPow_mul_add (actsAsFrobeniusPow_zero_of_mem_geometric h) h'
theorem ge_div (h : IsFrobeniusPowerOnConstants p g n) (h' : IsFrobeniusPowerOnConstants p a n) (hm : g * a⁻¹ ∈ H) : g * a⁻¹ ∈ GeometricGaloisSubgroup₇ p H := mem_ge.2 ⟨hm, fun x hx => by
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
theorem frob (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) (h : act g s = s) (hp : IsFrobeniusPowerOnConstants p g n) (x : Cl K) (hx : x ∈ s) : s.valuation (g x - x ^ p ^ n) < 1 := by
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
theorem actsAsFrobeniusPow_of_valuation_sub_lt_one (hB : IsFunctionFieldCharPrimeToEll l p ka K) (h : ∀ x ∈ s, s.valuation (g x - x ^ p ^ n) < 1) : IsFrobeniusPowerOnConstants p g n := fun c hc => by
  have := chp hB
  have : Fact p.Prime := ⟨hB.1⟩
  by_contra e
  have k : g c - c ^ p ^ n ∈ ConstantSubfieldAlgClosed.kSub (F := K) p := sub_mem (ks g hc) (pow_mem hc _)
  exact (h c (kin hB hc)).ne (FamCut.valuation_eq_one_of_mem_constants₂ hB.1 s k (sub_ne_zero.2 e))
theorem fr_iff (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) (hn : 1 ≤ n) : Fr p g s n ↔ act g s = s ∧ IsFrobeniusPowerOnConstants p g n :=
  ⟨fun h => ⟨act_iff.2 h.2.1, actsAsFrobeniusPow_of_valuation_sub_lt_one hB h.2.2⟩, fun h => ⟨hn, act_iff.1 h.1, frob hB hs h.1 h.2⟩⟩
theorem in_iff (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) : InertAt g s ↔ act g s = s ∧ IsFrobeniusPowerOnConstants p g 0 :=
  ⟨fun h => ⟨act_iff.2 h.1, actsAsFrobeniusPow_of_valuation_sub_lt_one hB (by simpa using h.2)⟩, fun h => ⟨act_iff.1 h.1, by simpa using frob hB hs h.1 h.2⟩⟩
theorem ge_in (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) (h : InertAt g s) (hg : g ∈ H) : g ∈ GeometricGaloisSubgroup₇ p H :=
  mem_ge.2 ⟨hg, by simpa [IsFrobeniusPowerOnConstants] using ((in_iff hB hs).1 h).2⟩
theorem mem_inertiaOff_of_geometric_of_act_eq (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : IsPlaceOff Z s) (hg : g ∈ GeometricGaloisSubgroup₇ p H) (h : act g s = s) : g ∈ InertiaOff₂ Z :=
  ⟨s, hs, (in_iff hB hs.1).2 ⟨h, actsAsFrobeniusPow_zero_of_mem_geometric hg⟩⟩
theorem mem_geometricCocycles {z : GK K → Fin d → PadicAlgClosure₃ l} : z ∈ GeometricCocycles₂ p H Z f ↔ ContinuousOn z (GeometricGaloisSubgroup₇ p H) ∧ (∀ g ∉ GeometricGaloisSubgroup₇ p H, z g = 0) ∧ (∀ g ∈ InertiaOff₂ Z, z g = 0) ∧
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
theorem dualRep_map_one (h : IsMultiplicativeOn₄ H f) : du f 1 = 1 := by simp [du, h.1]
theorem dualRep_map_mul₂ (h : IsMultiplicativeOn₄ H f) (hg : g ∈ H) (ha : a ∈ H) : du f (g * a) = du f g * du f a := by
  unfold du; rw [_root_.mul_inv_rev, h.2 _ (H.inv_mem ha) _ (H.inv_mem hg), transpose_mul]
theorem dualRep_mulVec_dualRep_mulVec (h : IsMultiplicativeOn₄ H f) (hg : g ∈ H) (ha : a ∈ H) (v) : du f g *ᵥ du f a *ᵥ v = du f (g * a) *ᵥ v := by
  rw [mulVec_mulVec, dualRep_map_mul₂ h hg ha]
theorem inertiaOff_inv_mem (h : g ∈ InertiaOff₂ Z) : g⁻¹ ∈ InertiaOff₂ Z := by
  obtain ⟨s, hs, h⟩ := h
  have k := act_iff.1 (act_i (act_iff.2 h.1))
  refine ⟨s, hs, k, fun x hx => ?_⟩
  have := h.2 _ ((k x).2 hx)
  rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, Valuation.map_sub_swap] at this
theorem dualRep_eq_one_of_inertiaOff (h : IsEllAdicRepUnramifiedOff H Z f) (hg : g ∈ H) (hi : g ∈ InertiaOff₂ Z) : du f g = 1 := by
  unfold du; rw [h.2.2.2 _ (H.inv_mem hg) (inertiaOff_inv_mem hi), transpose_one]
theorem dualRep_continuousOn (h : IsEllAdicRepUnramifiedOff H Z f) : ContinuousOn (du f) H :=
  (continuous_id.matrix_transpose).comp_continuousOn (h.2.1.comp continuous_inv.continuousOn fun _ hg => H.inv_mem hg)
theorem ex_tt (hT : IsUnramifiedNormalTower p H H₁ Z f F n) : ∃ T, TT p H₁ Z f F T := by
  obtain ⟨-, h2, h3, -, -, hR, hF, -⟩ := hT
  have c1 : ∀ g ∈ GeometricGaloisSubgroup₇ p H₁, F⁻¹ * g * F ∈ GeometricGaloisSubgroup₇ p H₁ := fun g hg => by
    simpa using conj_mem_geometricSubgroup_of_mem (a := F⁻¹) hg (h3 _ (H.inv_mem hF) _ hg.1)
  let t : (GK K → Fin d → PadicAlgClosure₃ l) →ₗ[PadicAlgClosure₃ l] (GK K → Fin d → PadicAlgClosure₃ l) :=
    LinearMap.pi fun g => (du f F).mulVecLin ∘ₗ LinearMap.proj (F⁻¹ * g * F)
  refine ⟨t.restrict fun z hz => ?_, fun _ _ => rfl⟩
  obtain ⟨z1, z2, z3, z4⟩ := mem_geometricCocycles.1 hz
  refine mem_geometricCocycles.2 ⟨?_, fun g hg => ?_, fun g hg => ?_, fun g hg h hh => ?_⟩
  · exact (continuous_const.matrix_mulVec continuous_id).comp_continuousOn (z1.comp (by fun_prop) c1)
  · show du f F *ᵥ z _ = 0
    rw [z2, mulVec_zero]
    exact fun e => hg (by simpa [mul_assoc] using conj_mem_geometricSubgroup_of_mem (a := F) e (h3 _ hF _ e.1))
  · show du f F *ᵥ z _ = 0
    rw [z3, mulVec_zero]
    simpa using conj_mem_inertiaOff₃ Z g hg F⁻¹
  · show du f F *ᵥ z _ = du f F *ᵥ z _ + du f g *ᵥ du f F *ᵥ z _
    rw [show F⁻¹ * (g * h) * F = F⁻¹ * g * F * (F⁻¹ * h * F) by group, z4 _ (c1 g hg) _ (c1 h hh), mulVec_add,
      dualRep_mulVec_dualRep_mulVec hR.1 hF (h2 (c1 g hg).1), dualRep_mulVec_dualRep_mulVec hR.1 (h2 hg.1) hF]
    congr 3; group
theorem isUnramifiedNormalTower_mul_of_geometric (hT : IsUnramifiedNormalTower p H H₁ Z f F n) (hg : g ∈ GeometricGaloisSubgroup₇ p H) : IsUnramifiedNormalTower p H H₁ Z f (g * F) n := by
  obtain ⟨h1, h2, h3, h4, h5, hR, hF, h6, h7⟩ := hT
  exact ⟨h1, h2, h3, h4, h5, hR, H.mul_mem hg.1 hF, h6, actsAsFrobeniusPow_mul_of_mem_geometric hg h7⟩
theorem isUnramifiedNormalTower_refl (hT : IsUnramifiedNormalTower p H H₁ Z f F n) : IsUnramifiedNormalTower p H H Z f F n := by
  obtain ⟨h1, h2, h3, h4, h⟩ := hT
  exact ⟨Subgroup.isOpen_mono h2 h1, le_rfl, fun g hg h hh => H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg), fun _ h => h.1, h⟩
theorem geometricSubgroup_subgroupOf_normal (hT : IsUnramifiedNormalTower p H H₁ Z f F n) : ((GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H)).Normal :=
  ⟨fun a ha g => conj_mem_geometricSubgroup_of_mem a.2 (hT.2.2.1 _ g.2.1 _ ha.1)⟩
theorem geometricSubgroup_quotient_finite (hT : IsUnramifiedNormalTower p H H₁ Z f F n) : Finite (GeometricGaloisSubgroup₇ p H ⧸ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H)) := by
  have := fi hT.1
  have e : (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H) = H₁.subgroupOf (GeometricGaloisSubgroup₇ p H) := by
    ext x; exact ⟨fun h => h.1, fun h => ge_of x.2 h⟩
  rw [e]; infer_instance
theorem ev (x : Cl K) : IsLocallyConstant fun g : GK K => g x :=
  (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨(fun y => g⁻¹ * y) ⁻¹' (MulAction.stabilizer (GK K) x),
    (stabilizer_isOpen_of_isIntegral x).preimage (by fun_prop), by simp, fun y hy => by
      have : g⁻¹ (y x) = x := hy
      conv_rhs => rw [← this, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]⟩
theorem isClosed_setOf_galois_apply₂ (x : Cl K) (P : Cl K → Prop) : IsClosed {g : GK K | P (g x)} :=
  ⟨ev x {y | ¬ P y}⟩
theorem pow_pow_mul_eq_self_of_fixed₄ {x : Cl K} {m : ℕ} (h : x ^ p ^ m = x) (k : ℕ) : x ^ p ^ (m * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]
theorem gal (hB : IsFunctionFieldCharPrimeToEll l p ka K) {r M : ℕ} (hr : 1 ≤ r) (hM : 1 ≤ M) (hg : ∀ x : Cl K, x ^ p ^ r = x → g x = x) :
    ∃ j, ∀ x : Cl K, x ^ p ^ M = x → g x = x ^ p ^ (r * j) := by
  have := chp hB
  have : CharP K p := (algebraMap K (Cl K)).charP (algebraMap K (Cl K)).injective p
  have : Fact p.Prime := ⟨hB.1⟩
  have cd : ∀ a, 1 ≤ a → Nat.card {x : Cl K // x ^ p ^ a = x} = p ^ a := fun a ha => AffineCurveCorrespondences.card_fixed_pow_prime_pow p a ha
  let E : ℕ → Subfield (Cl K) := fun m => (iterateFrobenius (Cl K) p m).eqLocusField (RingHom.id _)
  have hE : ∀ m x, x ∈ E m ↔ x ^ p ^ m = x := fun _ _ => Iff.rfl
  have hle : E r ≤ E (r * M) := fun x hx => pow_pow_mul_eq_self_of_fixed₄ hx M
  let _ : Algebra (E r) (E (r * M)) := (Subfield.inclusion hle).toAlgebra
  have : Finite (E (r * M)) := Nat.finite_of_card_ne_zero ((cd _ (Nat.mul_pos hr hM)).trans_ne (pow_ne_zero _ hB.1.ne_zero))
  have : Finite (E r) := Nat.finite_of_card_ne_zero ((cd _ hr).trans_ne (pow_ne_zero _ hB.1.ne_zero))
  let φ : E (r * M) →ₐ[E r] E (r * M) := ⟨((g : Cl K →+* Cl K).comp (E (r * M)).subtype).codRestrict (E (r * M)) fun x => (hE _ _).2 (by
    show g x ^ _ = g x
    rw [← map_pow, (hE _ _).1 x.2]), fun c => Subtype.ext (hg c c.2)⟩
  obtain ⟨j, hj⟩ := FiniteField.exists_forall_apply_eq_pow (E r) p (E (r * M)) (AlgEquiv.ofBijective φ (Finite.injective_iff_bijective.1 φ.toRingHom.injective))
  refine ⟨j, fun x hx => ?_⟩
  have := congrArg Subtype.val (hj ⟨x, (hE _ _).2 (mul_comm M r ▸ pow_pow_mul_eq_self_of_fixed₄ hx r)⟩)
  rw [show Nat.card (E r) = p ^ r from cd r hr, ← pow_mul] at this
  exact this
def IsConstantsFrobeniusLift (p : ℕ) (H : Subgroup (GK K)) (r : ℕ) (F : GK K) : Prop := 1 ≤ r ∧ Nat.card {x // x ∈ kSet (K := K) p ∧ ∀ g ∈ H, g x = x} = p ^ r ∧
  (∀ g ∈ H, ∀ j, IsFrobeniusPowerOnConstants p g j → r ∣ j) ∧ F ∈ H ∧ (∀ n, IsFrobeniusPowerOnConstants p (F ^ n) (r * n)) ∧ ∀ g ∈ H, ∀ x : Cl K, x ^ p ^ r = x → g x = x
theorem cs (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) : ∃ r F, IsConstantsFrobeniusLift p H r F := by
  obtain ⟨r, h1, h2, h3, F, h4, h5⟩ := cst hB H hH
  refine ⟨r, F, h1, h2, h3, h4, h5, fun g hg x hx => ?_⟩
  have := chp hB
  have : CharP K p := (algebraMap K (Cl K)).charP (algebraMap K (Cl K)).injective p
  have : Fact p.Prime := ⟨hB.1⟩
  have cd : Nat.card {x : Cl K // x ^ p ^ r = x} = p ^ r := AffineCurveCorrespondences.card_fixed_pow_prime_pow p r h1
  have := Nat.finite_of_card_ne_zero (cd.trans_ne (pow_ne_zero _ hB.1.ne_zero))
  obtain ⟨y, hy⟩ := (Function.Injective.bijective_of_nat_card_le (f := Subtype.map (p := fun x => x ∈ kSet (K := K) p ∧ ∀ g ∈ H, g x = x)
    (q := fun x : Cl K => x ^ p ^ r = x) id fun x hx => by
      have := h5 1 x hx.1
      rw [pow_one, mul_one, hx.2 F h4] at this; exact this.symm) (Subtype.map_injective _ Function.injective_id) (by rw [cd, h2])).2 ⟨x, hx⟩
  obtain rfl : y.1 = x := congrArg Subtype.val hy
  exact y.2.2 g hg
theorem actsAsFrobeniusPow_pow_mul (h : IsFrobeniusPowerOnConstants p g n) (k : ℕ) : IsFrobeniusPowerOnConstants p (g ^ k) (n * k) := by
  induction k with
  | zero => intro x _; simp
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact actsAsFrobeniusPow_mul_add ih h
theorem act_pow (h : act g s = s) (k : ℕ) : act (g ^ k) s = s := by
  induction k with
  | zero => rw [pow_zero, act_one]
  | succ k ih => rw [pow_succ, act_mul, h, ih]
theorem orb (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) {r e : ℕ} (hC : IsConstantsFrobeniusLift p H r F) (he : 0 < e) (ha : a ∈ H) (as : act a s = s) (ap : IsFrobeniusPowerOnConstants p a (r * e))
    (hg : g ∈ H) : ∃ i < e, ∃ b ∈ GeometricGaloisSubgroup₇ p H, act b (act (F ^ i) s) = act g s := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  obtain ⟨c1, -, -, c4, c5, c6⟩ := hC
  let C : ℕ → Set (GK K) := fun N => (H ∩ ⋃ i ∈ Finset.range e, ⋂ x, {δ | δ x ∈ act (F ^ i) s ↔ x ∈ s}) ∩ ⋂ x, {δ | x ^ p ^ N.factorial = x → δ x = g x}
  have hc : ∀ N, IsClosed (C N) := fun N => ((H.isClosed_of_isOpen hH).inter (isClosed_biUnion_finset fun i _ =>
    isClosed_iInter fun x => isClosed_setOf_galois_apply₂ x fun y => y ∈ act (F ^ i) s ↔ x ∈ s)).inter (isClosed_iInter fun x => isClosed_setOf_galois_apply₂ x fun y => x ^ p ^ N.factorial = x → y = g x)
  have hne : ∀ N, (C N).Nonempty := fun N => by
    obtain ⟨j, hj⟩ := gal hB c1 N.factorial_pos (c6 g hg)
    refine ⟨F ^ (j % e) * a ^ (j / e), ⟨H.mul_mem (H.pow_mem c4 _) (H.pow_mem ha _), ?_⟩, Set.mem_iInter.2 fun x hx => ?_⟩
    · refine Set.mem_iUnion₂.2 ⟨j % e, Finset.mem_range.2 (Nat.mod_lt _ he), Set.mem_iInter.2 fun x => ?_⟩
      show _ ↔ _
      rw [mem_act, ← AlgEquiv.mul_apply, inv_mul_cancel_left, act_iff.1 (act_pow as _)]
    · rw [hj x hx, actsAsFrobeniusPow_mul_add (c5 _) (actsAsFrobeniusPow_pow_mul ap _) x ⟨_, N.factorial_pos, hx⟩, mul_assoc, ← mul_add, Nat.mod_add_div]
  obtain ⟨δ, hδ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C (fun N δ h => ⟨h.1, Set.mem_iInter.2 fun x hx =>
    Set.mem_iInter.1 h.2 x (by rw [Nat.factorial_succ, mul_comm]; exact pow_pow_mul_eq_self_of_fixed₄ hx _)⟩) hne (hc 0).isCompact hc
  · rw [Set.mem_iInter] at hδ
    obtain ⟨⟨h1, h2⟩, -⟩ := hδ 0
    simp only [Set.mem_iUnion, Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq] at h2
    obtain ⟨i, hi, h2⟩ := h2
    have e1 : act δ s = act (F ^ i) s := by
      ext x; rw [mem_act, ← h2, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    refine ⟨i, hi, g * δ⁻¹, mem_ge.2 ⟨H.mul_mem hg (H.inv_mem h1), fun x hx => ?_⟩, by rw [← e1, act_mul, act_inv]⟩
    obtain ⟨N, hN, hx⟩ := ks δ⁻¹ hx
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hN le_rfl
    rw [AlgEquiv.mul_apply, ← Set.mem_iInter.1 (hδ N).2 _ (hk ▸ pow_pow_mul_eq_self_of_fixed₄ hx k), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
abbrev GeometricCosets (p : ℕ) (H H₁ : Subgroup (GK K)) := GeometricGaloisSubgroup₇ p H ⧸ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H)
theorem extend_zero_mem_geometricCocycles (c : GeometricGaloisSubgroup₇ p H → Fin d → PadicAlgClosure₃ l) (h1 : Continuous c) (h2 : ∀ g : GeometricGaloisSubgroup₇ p H, g.1 ∈ InertiaOff₂ Z → c g = 0)
    (h3 : ∀ g h, c (g * h) = c g + du f g *ᵥ c h) : (fun g => if h : g ∈ GeometricGaloisSubgroup₇ p H then c ⟨g, h⟩ else 0) ∈ GeometricCocycles₂ p H Z f := by
  refine mem_geometricCocycles.2 ⟨?_, fun g hg => dif_neg hg, fun g hg => ?_, fun g hg h hh => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine h1.congr fun g => Eq.symm ?_
    exact dif_pos g.2
  · split_ifs with h
    exacts [h2 _ hg, rfl]
  · simp only [dif_pos hg, dif_pos hh, dif_pos (mul_mem hg hh)]
    exact h3 ⟨g, hg⟩ ⟨h, hh⟩
theorem ext1 {M : Type} [AddCommGroup M] [Module (PadicAlgClosure₃ l) M] (c : M →ₗ[PadicAlgClosure₃ l] GeometricGaloisSubgroup₇ p H → Fin d → PadicAlgClosure₃ l) (h1 : ∀ m, Continuous (c m))
    (h2 : ∀ m (g : GeometricGaloisSubgroup₇ p H), g.1 ∈ InertiaOff₂ Z → c m g = 0) (h3 : ∀ m g h, c m (g * h) = c m g + du f g *ᵥ c m h) :
    ∃ C : M →ₗ[PadicAlgClosure₃ l] GeometricCocycles₂ p H Z f, ∀ m (g : GeometricGaloisSubgroup₇ p H), (C m).1 g = c m g :=
  ⟨⟨⟨fun m => ⟨_, extend_zero_mem_geometricCocycles (c m) (h1 m) (h2 m) (h3 m)⟩, fun a b => Subtype.ext (funext fun g => by
      by_cases h : g ∈ GeometricGaloisSubgroup₇ p H <;> simp [h])⟩, fun a b => Subtype.ext (funext fun g => by by_cases h : g ∈ GeometricGaloisSubgroup₇ p H <;> simp [h])⟩,
    fun m g => dif_pos g.2⟩
theorem geometricCocycle_ext {z z' : GeometricCocycles₂ p H Z f} (h : ∀ g : GeometricGaloisSubgroup₇ p H, z.1 g = z'.1 g) : z = z' := Subtype.ext (funext fun g => by
  by_cases e : g ∈ GeometricGaloisSubgroup₇ p H
  exacts [h ⟨g, e⟩, by rw [(mem_geometricCocycles.1 z.2).2.1 g e, (mem_geometricCocycles.1 z'.2).2.1 g e]])
theorem res (h : H₁ ≤ H) : ∃ R : GeometricCocycles₂ p H Z f →ₗ[PadicAlgClosure₃ l] GeometricCocycles₂ p H₁ Z f, ∀ z (g : GeometricGaloisSubgroup₇ p H₁), (R z).1 g = z.1 g :=
  ext1 (LinearMap.funLeft _ _ (fun g : GeometricGaloisSubgroup₇ p H₁ => g.1) ∘ₗ (GeometricCocycles₂ p H Z f).subtype)
    (fun z => (mem_geometricCocycles.1 z.2).1.comp_continuous continuous_subtype_val fun g => ge_mono h g.2)
    (fun z g hg => (mem_geometricCocycles.1 z.2).2.2.1 _ hg) fun z g k => (mem_geometricCocycles.1 z.2).2.2.2 _ (ge_mono h g.2) _ (ge_mono h k.2)
theorem cob (hR : IsEllAdicRepUnramifiedOff H Z f) : ∃ D : (Fin d → PadicAlgClosure₃ l) →ₗ[PadicAlgClosure₃ l] GeometricCocycles₂ p H Z f, ∀ v (g : GeometricGaloisSubgroup₇ p H), (D v).1 g = du f g *ᵥ v - v :=
  ext1 (LinearMap.pi fun g : GeometricGaloisSubgroup₇ p H => (du f g).mulVecLin - LinearMap.id)
    (fun v => (((dualRep_continuousOn hR).comp_continuous continuous_subtype_val fun g : GeometricGaloisSubgroup₇ p H => g.2.1).matrix_mulVec continuous_const).sub continuous_const)
    (fun v g hg => by simp [dualRep_eq_one_of_inertiaOff hR g.2.1 hg]) fun v g k => by
      simp [dualRep_map_mul₂ hR.1 g.2.1 k.2.1, mulVec_sub]
theorem out_inv_mul_mul_out_mem₃ (g : GeometricGaloisSubgroup₇ p H) (q : GeometricCosets p H H₁) : ((g • q).out⁻¹ * g * q.out).1 ∈ GeometricGaloisSubgroup₇ p H₁ := by
  have : (g • q).out⁻¹ * (g * q.out) ∈ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H) := QuotientGroup.eq.1 (by
    rw [QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.coe_smul_out])
  rwa [← mul_assoc] at this
theorem sm1 (hT : IsUnramifiedNormalTower p H H₁ Z f F n) (g : GeometricGaloisSubgroup₇ p H) (hg : g.1 ∈ H₁) (q : GeometricCosets p H H₁) : g • q = q := by
  have := geometricSubgroup_subgroupOf_normal hT
  induction q using QuotientGroup.induction_on with | H q =>
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff g).2 (ge_of g.2 hg), one_mul]
theorem cor (hT : IsUnramifiedNormalTower p H H₁ Z f F n) [Fintype (GeometricCosets p H H₁)] : ∃ C : GeometricCocycles₂ p H₁ Z f →ₗ[PadicAlgClosure₃ l] GeometricCocycles₂ p H Z f, ∀ z (g : GeometricGaloisSubgroup₇ p H),
    (C z).1 g = ∑ q : GeometricCosets p H H₁, du f (g • q).out *ᵥ z.1 ((g • q).out⁻¹ * g * q.out).1 := by
  have hR := hT.2.2.2.2.2.1
  have hl : ∀ q : GeometricCosets p H H₁, IsLocallyConstant fun g : GeometricGaloisSubgroup₇ p H => (g • q).out := fun q => by
    refine IsLocallyConstant.comp (f := fun g : GeometricGaloisSubgroup₇ p H => g • q) ((IsLocallyConstant.iff_exists_open _).2 fun x =>
      ⟨(fun y : GeometricGaloisSubgroup₇ p H => (x⁻¹ * y).1) ⁻¹' H₁, hT.1.preimage (by fun_prop), by simp, fun y hy => ?_⟩) _
    conv_rhs => rw [← sm1 hT _ hy q, ← mul_smul, mul_inv_cancel_left]
  refine Exists.imp (fun C hC z g => (hC z g).trans (LinearMap.sum_apply _ _ _)) <| ext1 (Z := Z) (f := f) ((LinearMap.pi fun g : GeometricGaloisSubgroup₇ p H => ∑ q : GeometricCosets p H H₁,
    (du f (g • q).out).mulVecLin ∘ₗ LinearMap.proj ((g • q).out⁻¹ * g * q.out).1) ∘ₗ (GeometricCocycles₂ p H₁ Z f).subtype) (fun z => ?_) (fun z g hg => ?_) (fun z g k => ?_)
  · refine Continuous.congr (continuous_finsetSum _ fun q _ => ?_) fun g => (LinearMap.sum_apply _ _ _).symm
    refine ((hl q).comp fun a => du f a).continuous.matrix_mulVec ((mem_geometricCocycles.1 z.2).1.comp_continuous ?_ fun g => out_inv_mul_mul_out_mem₃ g q)
    exact continuous_subtype_val.comp (((hl q).continuous.inv.mul continuous_id).mul continuous_const)
  · refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_eq_zero fun q _ => ?_)
    show _ *ᵥ z.1 _ = 0
    rw [sm1 hT g (hT.2.2.2.1 ⟨g.2.1, hg⟩), (mem_geometricCocycles.1 z.2).2.2.1, mulVec_zero]
    simpa using conj_mem_inertiaOff₃ Z _ hg q.out.1⁻¹
  · simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply, mulVecLin_apply, LinearMap.proj_apply, Submodule.subtype_apply, mulVec_sum]
    rw [← Fintype.sum_equiv (MulAction.toPerm k) (fun q : GeometricCosets p H H₁ => du f (g • k • q).out *ᵥ z.1 ((g • k • q).out⁻¹ * g * (k • q).out).1) (fun q : GeometricCosets p H H₁ => du f (g • q).out *ᵥ z.1 ((g • q).out⁻¹ * g * q.out).1) fun _ => rfl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := (mem_geometricCocycles.1 z.2).2.2.2 _ (out_inv_mul_mul_out_mem₃ g (k • q)) _ (out_inv_mul_mul_out_mem₃ k q)
    rw [← Subgroup.coe_mul, show (g • k • q).out⁻¹ * g * (k • q).out * ((k • q).out⁻¹ * k * q.out) = (g • k • q).out⁻¹ * (g * k) * q.out by group] at this
    rw [mul_smul, this, mulVec_add, dualRep_mulVec_dualRep_mulVec hR.1 (ge_le (p := p) (Subtype.prop _)) (ge_le (p := p) (Subtype.prop _)), dualRep_mulVec_dualRep_mulVec hR.1 (ge_le (p := p) (Subtype.prop _)) (ge_le (p := p) (Subtype.prop _))]
    congr 3
    simp [mul_assoc]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.Corestriction₂
