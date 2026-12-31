import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.BilinearForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.ChangeOfBasis

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SenTheoryCharts Matrix
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {g n : ℕ}
def characterValueUnit (ψ : CharacterSpace₂ p O) (v : O) : ℂ_[p]ˣ := ⟨ψ.1 v, ψ.1 v.1⁻¹, character_mul_character_inv_of_cocycle ψ.2.1 v.2, (mul_comm _ _).trans (character_mul_character_inv_of_cocycle ψ.2.1 v.2)⟩
theorem surfaceRelationWord_triangular_eq_one (ψ : CharacterSpace₂ p O) {c c' e} (H : HeisenbergCochainCondition O ψ.1 c c' e) {l : surfaceGeneratorIndex g n → O} (hl : surfaceRelationWord₂ l = 1) :
    surfaceRelationWord₂ (fun i => (⟨characterValueUnit ψ (l i), c' (l i) * ψ.1 (l i), c (l i), e (l i)⟩ : njH ℂ_[p])) = 1 := by
  let T : O →* njH ℂ_[p] := .mk' (fun v => ⟨characterValueUnit ψ v, c' v * ψ.1 v, c v, e v⟩) fun u v => by
    have k := H.1.2.2.2 u u.2 v v.2
    have k' := (H.2.1.2.2.2 u u.2 v v.2).2
    have n := left_ne_zero_of_mul_eq_one (character_mul_character_inv_of_cocycle H.1 u.2)
    ext <;> simp [pairingGroup_mul_def, characterValueUnit, k.1, k.2, k', H.2.2.2 u u.2 v v.2]
    field_simp
  exact (map_surfaceRelationWord₂ T l).symm.trans (by rw [hl, map_one])
def generatorIndexMap : Fin (g + g + n) → surfaceGeneratorIndex g n := Fin.append (Fin.append .inl (.inr ∘ .inl)) (.inr ∘ .inr ∘ .succ)
theorem exists_generatorIndexMap_eq (i : surfaceGeneratorIndex g n) (h : i ≠ .inr (.inr 0)) : ∃ s, generatorIndexMap s = i := by
  rcases i with i | i | i
  · exact ⟨.castAdd n (.castAdd g i), by simp [generatorIndexMap]⟩
  · exact ⟨.castAdd n (.natAdd g i), by rw [generatorIndexMap, Fin.append_left, Fin.append_right]; rfl⟩
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (show i ≠ 0 by simpa using h)
    exact ⟨.natAdd _ i, by simp [generatorIndexMap]⟩
theorem append_eq_elim_comp_generatorIndexMap {α : Type} (a b : Fin g → α) (y : Fin (n + 1) → α) : Fin.append (Fin.append a b) (y ∘ .succ) = Sum.elim a (Sum.elim b y) ∘ generatorIndexMap := by
  funext s
  refine Fin.addCases (fun s => Fin.addCases (fun s => ?_) (fun s => ?_) s) (fun s => ?_) s <;>
    simp only [generatorIndexMap, Function.comp_apply, Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr]
theorem exists_surfaceRelationWord_lift {a b : Fin g → Q} {y : Fin (n + 1) → Q} (h : IsSurfaceMarking p O a b y) : ∃ l : surfaceGeneratorIndex g n → O, surfaceRelationWord₂ l = 1 ∧ Sum.elim a (Sum.elim b y) = fun i => (l i).1 := by
  obtain ⟨⟨-, -, z, e, -⟩, k⟩ := h
  have m : ∀ i, i ≠ .inr (.inr 0) → Sum.elim a (Sum.elim b y) i ∈ O := fun i hi => by
    obtain ⟨s, rfl⟩ := exists_generatorIndexMap_eq i hi
    exact Set.mem_of_eq_of_mem ((congrFun (append_eq_elim_comp_generatorIndexMap a b y) s).symm.trans (e s)) (z s).2
  have m' : ∀ i, Sum.elim a (Sum.elim b y) i ∈ O := fun i => by
    by_cases hi : i = .inr (.inr 0)
    · subst hi
      have h1 : rel a b ∈ O := O.list_prod_mem fun u hu => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hu
        have := m (.inl k) (by simp)
        have := m (.inr (.inl k)) (by simp)
        exact mul_mem (mul_mem (mul_mem ‹_› ‹_›) (inv_mem ‹_›)) (inv_mem ‹_›)
      have h2 : (List.ofFn fun k : Fin n => y k.succ).prod ∈ O := O.list_prod_mem fun u hu => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hu
        exact m (.inr (.inr k.succ)) (by simp)
      rw [List.ofFn_succ, List.prod_cons] at k
      exact (O.mul_mem_cancel_right h2).1 ((O.mul_mem_cancel_left h1).1 (k ▸ O.one_mem))
    · exact m i hi
  exact ⟨fun i => ⟨_, m' i⟩, O.subtype_injective ((map_surfaceRelationWord₂ O.subtype _).trans k), rfl⟩
theorem det_pairing_matrix_ne_zero {N : Matrix (surfaceGeneratorIndex g n) (surfaceGeneratorIndex g n) ℂ_[p]} (h : ∀ w μ, (surfaceRelationWord₂ (pairingLetter 1 w μ)).e = w ⬝ᵥ N *ᵥ μ) : N.det ≠ 0 := fun e => by
  obtain ⟨μ, m0, m1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 e
  have k := fun w => (corner_pairingLetter_one w μ).symm.trans (h w μ)
  refine m0 (funext fun i => ?_)
  rcases i with i | i | i
  · simpa [m1, Pi.single_apply] using k (Pi.single (.inr (.inl i)) 1)
  · simpa [m1, Pi.single_apply] using k (Pi.single (.inl i) 1)
  · simpa [m1, Pi.single_apply] using k (Pi.single (.inr (.inr i)) 1)
theorem dotProduct_mulVec_adjugate_submatrix {C I J : Type} [CommRing C] [Fintype I] [Fintype J] [DecidableEq I] (N : Matrix I I C) (ι : J → I) (t : C) (w : I → C) (v : J → C) :
    w ⬝ᵥ N *ᵥ (t • N.adjugate.submatrix id ι *ᵥ v) = t * N.det * (v ⬝ᵥ w ∘ ι) := by
  have : N * N.adjugate.submatrix id ι = (N * N.adjugate).submatrix id ι := rfl
  rw [mulVec_smul, mulVec_mulVec, this, mul_adjugate, dotProduct_smul, dotProduct_mulVec, dotProduct_comm,
    show w ᵥ* (N.det • (1 : Matrix I I C)).submatrix id ι = N.det • (w ∘ ι) from funext fun j => by simp [vecMul, dotProduct, one_apply, mul_comm]]
  simp [mul_assoc]
end
theorem pairingInverse_of (hP : ProPGrothendieck.HyperbolicCurves.CharactersCocyclesFromValues ∧ ProPGrothendieck.HyperbolicCurves.RingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.FX ∧ ProPGrothendieck.HyperbolicCurves.SmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.FreeLineConnected ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.InfiniteZerosVanishing ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.F1 ∧ ProPGrothendieck.HyperbolicCurves.F3 ∧ ProPGrothendieck.HyperbolicCurves.FZ ∧ ProPGrothendieck.HyperbolicCurves.ExistsUnramifiedContinuousMap ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers)
    (_ri : ProPGrothendieck.HyperbolicCurves.RowsStatement) : ProPGrothendieck.HyperbolicCurves.PairingInverse := by
  intro p _ Q _ _ _ _ _ _ O r x hp hr hx g n a b y mk
  obtain ⟨P, P', hP'⟩ := cocycle_change_of_basis hP.1 hP.2.1 hP.2.2.1 hp hr hx mk.1
  obtain ⟨E0, -, -, E, -⟩ := hP.1 p Q O r x hp hr hx
  have wa := (hP.2.1 p Q O r x hp hr hx).1
  obtain ⟨l, hl, el⟩ := exists_surfaceRelationWord_lift mk
  rw [append_eq_elim_comp_generatorIndexMap, el] at hP'
  obtain rfl : a = fun i => (l (.inl i)).1 := funext fun i => congrFun el (.inl i)
  obtain rfl : b = fun i => (l (.inr (.inl i))).1 := funext fun i => congrFun el (.inr (.inl i))
  obtain rfl : y = fun i => (l (.inr (.inr i))).1 := funext fun i => congrFun el (.inr (.inr i))
  let ev : CharacterSpace₂ p O → AnalyticFunctionAlgebra₂ p O →+* ℂ_[p] := fun ψ => (Pi.evalRingHom _ ψ).comp (AnalyticFunctionAlgebra₂ p O).val.toRingHom
  let s : surfaceGeneratorIndex g n → AnalyticFunctionAlgebra₂ p O := fun i => ⟨_, wa (l i)⟩
  obtain ⟨N, hN⟩ := corner_pairingLetter_bilinear ev (fun ψ i => characterValueUnit ψ (l i)) s (fun i => ⟨_, wa (l i).1⁻¹⟩) fun ψ i => ⟨rfl, rfl⟩
  have u1 : ∀ ψ : CharacterSpace₂ p O, (∀ u ∈ O, ψ.1 u = 1) → (fun i => characterValueUnit ψ (l i)) = 1 := fun ψ h => funext fun i => Units.ext (h _ (l i).2)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ_[p], ∀ ψ : CharacterSpace₂ p O, (∀ u ∈ O, ψ.1 u = 1) → κ * (N.map (ev ψ)).det = 1 := by
    by_cases h : ∃ ψ : CharacterSpace₂ p O, ∀ u ∈ O, ψ.1 u = 1
    · obtain ⟨φ, h⟩ := h
      refine ⟨(N.map (ev φ)).det⁻¹, fun ψ k => ?_⟩
      obtain rfl : ψ = φ := Subtype.ext (funext fun u => by
        by_cases hu : u ∈ O
        exacts [(k u hu).trans (h u hu).symm, (ψ.2.2 u hu).trans (φ.2.2 u hu).symm])
      exact inv_mul_cancel₀ (det_pairing_matrix_ne_zero (u1 ψ k ▸ hN ψ))
    · exact ⟨0, fun ψ k => (h ⟨ψ, k⟩).elim⟩
  refine ⟨P * (of fun i j => punctureFactor s (generatorIndexMap i) * (algebraMap _ _ (-κ) * N.adjugate (generatorIndexMap i) (generatorIndexMap j))) * P'ᵀ, algebraMap _ _ κ * N.det, fun ψ => ?_⟩
  have hδ : (algebraMap _ (AnalyticFunctionAlgebra₂ p O) κ * N.det).1 ψ = κ * (N.map (ev ψ)).det := congrArg (κ * ·) ((ev ψ).map_det N)
  rw [hδ]
  refine ⟨hκ ψ, fun v c hc hv => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hP' ψ
  obtain ⟨μ, eμ⟩ : ∃ μ, μ = (-κ) • (N.map (ev ψ)).adjugate.submatrix id generatorIndexMap *ᵥ (P'.map (ev ψ))ᵀ *ᵥ v := ⟨_, rfl⟩
  have hμ : ∀ c', NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1⁻¹ c' → (surfaceRelationWord₂ (pairingLetter (fun i => characterValueUnit ψ (l i)) (fun i => c' (l i)) μ)).e = -(κ * (N.map (ev ψ)).det * v ⬝ᵥ (c' ∘ x)) := fun c' h => by
    rw [hN, eμ, dotProduct_mulVec_adjugate_submatrix, b3 c' h, mulVec_transpose, ← dotProduct_mulVec, neg_mul, neg_mul]; rfl
  obtain ⟨c0, z0, e0⟩ := b1 fun t => punctureFactor (fun j => ψ.1 (l j)) (generatorIndexMap t) * μ (generatorIndexMap t)
  have zc : NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c := hc ▸ (E _ _ ψ.2.1).1
  have cc : Set.EqOn c0 c O := hc ▸ ((E _ _ ψ.2.1).2.2.2 _ _ z0 rfl (by
    rw [b2 c0 z0, e0]
    change _ = Matrix.map _ (ev ψ) *ᵥ v
    rw [Matrix.map_mul, Matrix.map_mul, ← mulVec_mulVec, ← mulVec_mulVec, eμ, show (N.map (ev ψ)).adjugate = N.adjugate.map (ev ψ) from ((ev ψ).map_adjugate N).symm]
    refine congrArg _ (funext fun t => ?_)
    have : ev ψ (punctureFactor s (generatorIndexMap t)) = punctureFactor (fun j => ψ.1 (l j)) (generatorIndexMap t) := by
      rcases generatorIndexMap t with i | i | i <;> simp [punctureFactor, punctureIndicator]
      rfl
    have k : ev ψ (algebraMap _ _ (-κ)) = -κ := rfl
    rw [transpose_map]
    generalize (P'.map (ev ψ))ᵀ *ᵥ v = q
    simp only [mulVec, dotProduct, map_apply, of_apply, map_mul, this, k, Pi.smul_apply, smul_eq_mul, submatrix_apply, id, Finset.mul_sum, mul_assoc])).2
  have lt : ∀ (c' e : Q → ℂ_[p]) i, c (l i) = punctureFactor (fun j => ψ.1 (l j)) i * μ i → (⟨characterValueUnit ψ (l i), c' (l i) * ψ.1 (l i), c (l i), e (l i)⟩ : njH ℂ_[p]) =
      pairingLetter (fun i => characterValueUnit ψ (l i)) (fun i => c' (l i)) μ i * pairingCentralElement (e (l i) - punctureIndicator i * (c' (l i) * ψ.1 (l i) * μ i)) := fun c' e i h => by
    rw [mul_pairingCentralElement, h]
    exact njH.ext rfl rfl rfl (add_sub_cancel _ _).symm
  have c1 : ∀ i, i ≠ .inr (.inr 0) → c (l i) = punctureFactor (fun j => ψ.1 (l j)) i * μ i := fun i hi => by
    obtain ⟨t, rfl⟩ := exists_generatorIndexMap_eq i hi
    exact (cc (l _).2).symm.trans (congrFun e0 t)
  have c2 : ∀ i, c (l i) = punctureFactor (fun j => ψ.1 (l j)) i * μ i := fun i => by
    by_cases hi : i = .inr (.inr 0)
    swap
    · exact c1 i hi
    obtain ⟨φ, f1, f2⟩ := exists_dc_inv ψ
    have z1 : NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1⁻¹ (ψ.1⁻¹ - 1) := f1 ▸ twistedCocycle_character_sub_one φ.2.1
    have h1 := surfaceRelationWord_triangular_eq_one ψ (e := -c) ⟨zc, z1, zc.2.1.neg, fun u hu v hv => by
      have n := left_ne_zero_of_mul_eq_one (character_mul_character_inv_of_cocycle zc hu)
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.inv_apply, Pi.one_apply, (zc.2.2.2 u hu v hv).2]
      field_simp; ring⟩ hl
    have h2 := last_letter_value_eq (fun i hi => lt (ψ.1⁻¹ - 1) (-c) i (c1 i hi)) (by rw [mul_pairingCentralElement]; rfl) (by
      have h3 := corner_pairingLetter_coboundary (fun i => characterValueUnit ψ (l i)) μ
      rw [show (fun i => (((characterValueUnit ψ (l i))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) - 1) = fun i => (ψ.1⁻¹ - 1 : Q → _) (l i) from funext fun i => by
        rw [Units.val_inv_eq_inv_val]; rfl, hμ _ z1, show v ⬝ᵥ ((ψ.1⁻¹ - 1) ∘ x) = 0 from hv] at h3
      rw [h1, surfaceRelationWord_mul_pairingCentralElement, mul_pairingCentralElement]
      simpa [pairingGroup_one_def] using h3.symm)
    rw [mul_pairingCentralElement] at h2
    exact hi ▸ h2
  refine fun c' z' => ⟨exists_he_of_zc_of_zc_inv hx ((E0 _).2 ⟨ψ, rfl⟩) zc z', fun hy e he => ?_, fun h1 => ⟨funext fun k => ?_, fun h2 => ?_⟩⟩
  · have h1 := surfaceRelationWord_triangular_eq_one ψ he hl
    rw [funext fun i => lt c' e i (c2 i), surfaceRelationWord_mul_pairingCentralElement, mul_pairingCentralElement, hμ c' z'] at h1
    rw [neg_add_eq_zero.1 (congrArg njH.e h1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := sub_ne_zero.2 (hy k)
    simp only [c2, punctureFactor, punctureIndicator, Sum.elim_inr, Pi.one_apply] at this ⊢
    field_simp; ring
  · simp [c2, punctureFactor, punctureIndicator, h1 _ (l _).2]
  · have h3 := hμ c' z'
    rw [hκ ψ h1, u1 ψ h1, corner_pairingLetter_one, one_mul] at h3
    simp only [show ∀ k, c' (l (.inr (.inr k))) = 0 from congrFun h2, zero_mul, Finset.sum_const_zero, add_zero] at h3
    rw [← neg_inj, ← h3, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c2, punctureFactor, punctureIndicator, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply]
    ring
end ProPGrothendieck.HyperbolicCurves
