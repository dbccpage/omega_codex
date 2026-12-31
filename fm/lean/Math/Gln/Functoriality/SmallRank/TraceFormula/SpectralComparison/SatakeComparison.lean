import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.LocalLemmas
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison.BaseChangeLocalConclusion
theorem fin_ {A B : Type} {m n : ℕ} {l : ℂ} (hl : l ≠ 0) {gF : Finset A} {gL : Finset B} {aF : A → ℝ} {lF : A → ℂ}
    {aL : B → ℂ} {lL : B → Fin (m + 1) → ℂ} {C : ℂ} (C0 : C ≠ 0) {τ : A} (hτ : τ ∈ gF) (hp : 0 < aF τ)
    (hnn : ∀ x ∈ gF, 0 ≤ aF x) (hlF : ∀ x ∈ gF, lF x = l) (hU : ∀ P ∈ gL, ∀ P' ∈ gL, P = P')
    (Id : ∀ κ : Fin (m + 1) → ℤ, IsCoprime (∑ k, κ k) (n : ℤ) →
      ∑ P ∈ gL, aL P * ∏ k, lL P k ^ κ k = C * ∑ x ∈ gF, (aF x : ℂ) * lF x ^ ∑ k, κ k) :
    ∃ P, gL = {P} ∧ (Odd n → ∀ k, lL P k = l) := by
  have S0 : 0 < ∑ x ∈ gF, aF x := hp.trans_le (Finset.single_le_sum hnn hτ)
  have A0 : ((∑ x ∈ gF, aF x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast S0.ne'
  set A : ℂ := ((∑ x ∈ gF, aF x : ℝ) : ℂ) with hA
  have red : ∀ κ : Fin (m + 1) → ℤ, IsCoprime (∑ k, κ k) (n : ℤ) →
      ∑ P ∈ gL, aL P * ∏ k, lL P k ^ κ k = C * A * l ^ ∑ k, κ k := fun κ h => by
    rw [Id κ h, mul_assoc, hA, Complex.ofReal_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun x hx => by rw [hlF x hx]
  have sum1 : ∀ (k : Fin (m + 1)) (e : ℤ), ∑ j, (Pi.single k e : Fin (m + 1) → ℤ) j = e := fun k e => by simp
  have prod1 : ∀ (P : B) (k : Fin (m + 1)) (e : ℤ), ∏ j, lL P j ^ (Pi.single k e : Fin (m + 1) → ℤ) j = lL P k ^ e := fun P k e => by
    rw [Finset.prod_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
  have r1 := fun k => red (Pi.single k 1) (by rw [sum1]; exact isCoprime_one_left)
  have ne : gL.Nonempty := by
    by_contra h
    have := r1 0
    rw [Finset.not_nonempty_iff_eq_empty.1 h, sum1] at this
    simp at this
    exact this.elim (fun x => x.elim C0 A0) hl
  obtain ⟨P, hP⟩ := ne
  have e : gL = {P} := Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨P, hP⟩, fun x hx => hU x hx P hP⟩
  refine ⟨P, e, fun ho k => ?_⟩
  obtain ⟨r, hr⟩ := ho
  have a1 := r1 k
  have a2 := red (Pi.single k 2) (by
    rw [sum1]
    exact ⟨-r, 1, by rw [hr]; push_cast; ring⟩)
  rw [e, Finset.sum_singleton, prod1, sum1] at a1 a2
  simp only [zpow_one] at a1
  have n0 : C * A * l ≠ 0 := mul_ne_zero (mul_ne_zero C0 A0) hl
  have x : lL P k ^ (2 : ℤ) = lL P k * lL P k := by rw [zpow_ofNat, sq]
  have y : l ^ (2 : ℤ) = l * l := by rw [zpow_ofNat, sq]
  rw [x, y] at a2
  have : (C * A * l) * lL P k = (C * A * l) * l := by
    rw [← a1]
    calc _ = aL P * (lL P k * lL P k) := by ring
      _ = C * A * (l * l) := a2
      _ = _ := by rw [a1]; ring
  exact mul_left_cancel₀ n0 this
open AutomorphicTensorProduct CharactersWithLocalConditions WeilDeligneTheory
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m : ℕ}
theorem wit (h : k ≤ k') {Q : Pl k' → Prop} (hQ : ¬ ∀ᶠ w in cofinite, Q w) (S : Finset (Pl k)) : ∃ w, ¬ Q w ∧ und h w ∉ S := by
  by_contra c
  push Not at c
  apply hQ
  rw [Filter.eventually_cofinite]
  refine (S.finite_toSet.biUnion fun u _ => finite_places_above₂ h u).subset fun w hw => ?_
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨_, c w hw, rfl⟩
structure ExtensionPlaceProperties (h : k ≤ k') (m : ℕ) [Algebra k k'] : Prop where
  ext : ∀ (u : Pl k) (w : Pl k'), (∃ ι : Fv k u →+* Fv k' w, IsExt ι) ↔ und h w = u
  q : ∀ w, SymplecticTransfer.qv w = SymplecticTransfer.qv (und h w) ^ fd h w
  lf5 : ∀ (x : Pl k') (u : Pl k) (ι : Fv k u →+* Fv k' x), IsExt ι → Unram k' u →
    SymplecticTransfer.qv x = if Splits k' u then SymplecticTransfer.qv u else SymplecticTransfer.qv u ^ (m + 1)
section
variable [Algebra k k'] {h : k ≤ k'}
theorem fd_N (E : ExtensionPlaceProperties h m) {u : Pl k} {w : Pl k'} (hw : und h w = u) (hU : Unram k' u) (hs : ¬ Splits k' u) : fd h w = m + 1 := by
  obtain ⟨ι, hι⟩ := (E.ext u w).2 hw
  have a := E.lf5 w u ι hι hU
  rw [if_neg hs] at a
  have c := E.q w
  rw [hw, a] at c
  exact (pow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ u) (SymplecticTransfer.one_lt_residueCard₇ u).ne' c).symm
theorem fd_T (E : ExtensionPlaceProperties h m) {u : Pl k} {w : Pl k'} (hw : und h w = u) (hq : SymplecticTransfer.qv w = SymplecticTransfer.qv u) : fd h w = 1 := by
  have c := E.q w
  rw [hw, hq] at c
  exact (pow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ u) (SymplecticTransfer.one_lt_residueCard₇ u).ne' (by simpa using c)).symm
theorem eqF (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) (τ τ' : Cusp k (Fin n)) (uτ : τ.Unitary) (uτ' : τ'.Unitary)
    {w : Pl k'} {α : Fin n → ℂ} (hα : HeckeM (τ.loc (und h w)) α)
    (hb : ∀ i j, ‖α i‖ < SymplecticTransfer.qv (und h w) * ‖α j‖)
    (c : IsIsomorphicRep (τ.loc (und h w)) (τ'.loc (und h w)) ∨ (fd h w = m + 1 ∧ ∃ β, HeckeM (τ'.loc (und h w)) β ∧ ∀ i, β i ^ (m + 1) = α i ^ (m + 1))) :
    (sat (τ.loc (und h w))).map (· ^ fd h w) = (sat (τ'.loc (und h w))).map (· ^ fd h w) := by
  rcases c with c | ⟨f, β, hβ, e⟩
  · rw [LocalDegreesAndTwists.sat_iso c]
  · have nb : ∀ i, ‖β i‖ = ‖α i‖ := fun i => (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (Nat.succ_ne_zero m)).1 (by
      rw [← norm_pow, ← norm_pow, e])
    have q0 := SymplecticTransfer.residueCard_pos₃ (und h w)
    rw [sat_eq hG hE hn τ uτ _ hα (isUnlinkedParameter_of_norm_lt q0 hb), sat_eq hG hE hn τ' uτ' _ hβ (isUnlinkedParameter_of_norm_lt q0 fun i j => by
      rw [nb, nb]; exact hb i j), f, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => (e i).symm
theorem eqL_N (E : ExtensionPlaceProperties h m) (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) (τ : Cusp k (Fin n)) (P : Cusp k' (Fin n)) (uτ : τ.Unitary)
    (uP : P.Unitary) {w : Pl k'} {α : Fin n → ℂ} (hα : HeckeM (τ.loc (und h w)) α)
    (hb : ∀ i j, ‖α i‖ < SymplecticTransfer.qv (und h w) * ‖α j‖) (f : fd h w = m + 1) (hP : HeckeM (P.loc w) fun i => α i ^ (m + 1)) :
    sat (P.loc w) = (sat (τ.loc (und h w))).map (· ^ fd h w) := by
  have q0 := SymplecticTransfer.residueCard_pos₃ (und h w)
  rw [sat_eq hG hE hn τ uτ _ hα (isUnlinkedParameter_of_norm_lt q0 hb), sat_eq hG hE hn P uP _ hP (isUnlinkedParameter_of_norm_lt (SymplecticTransfer.residueCard_pos₃ w) fun i j => by
    rw [norm_pow, norm_pow, E.q w, f, ← mul_pow]
    exact pow_lt_pow_left₀ (hb i j) (norm_nonneg _) (Nat.succ_ne_zero m)), f, Multiset.map_map]
  rfl
theorem eqL_T (E : ExtensionPlaceProperties h m) (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) (τ : Cusp k (Fin n)) (P : Cusp k' (Fin n)) (uτ : τ.Unitary)
    {w : Pl k'} (c : (ptV k (und h w)).K ≃+* (ptV k' w).K) (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) (hs : (τ.loc (und h w)).Sph)
    (hr : IsIsomorphicRep (τ.loc (und h w)) ⟨(P.loc w).Y, (P.loc w).π.comp (GeneralLinearGroup.map c.toRingHom)⟩) :
    sat (P.loc w) = (sat (τ.loc (und h w))).map (· ^ fd h w) := by
  have f : fd h w = 1 := fd_T E rfl (tp.q.symm : SymplecticTransfer.qv w = SymplecticTransfer.qv (und h w))
  rw [satake_eq_of_split_place hG hE hn τ P uτ c tp hs hr, f]
  simp
theorem eqL_T' (E : ExtensionPlaceProperties h m) (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) (τ : Cusp k (Fin n)) (P : Cusp k' (Fin n)) (uτ : τ.Unitary)
    {u : Pl k} {w : Pl k'} (hw : und h w = u) (c : (ptV k u).K ≃+* (ptV k' w).K) (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) (hs : (τ.loc u).Sph)
    (hr : IsIsomorphicRep (τ.loc u) ⟨(P.loc w).Y, (P.loc w).π.comp (GeneralLinearGroup.map c.toRingHom)⟩) :
    sat (P.loc w) = (sat (τ.loc (und h w))).map (· ^ fd h w) := by
  subst hw; exact eqL_T E hG hE hn τ P uτ c tp hs hr
end
end SimpleTraceFormula.SpectralComparison.BaseChangeLocalConclusion
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison.BaseChangeLocalConclusion
open AutomorphicTensorProduct CharactersWithLocalConditions WeilDeligneTheory
def Out {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (σ : L ≃ₐ[F] L) {m n : ℕ}
    (τ : Cusp F (Fin n)) (v : Pl F) (t : SimpleSupercuspidalType v n) (S₀ : Finset (Pl F)) (α : Pl F → Fin n → ℂ)
    (CF : Set (Cusp F (Fin n))) (CL : Set (Cusp L (Fin n))) : Prop :=
  ∀ (T N : Finset (Pl F)) (hv : v ∈ T) (b : BaseChangeDecomposition σ m n T N), S₀ ⊆ T ∪ N → (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) →
  ∃ (gF : Finset (Cusp F (Fin n))) (gL : Finset (Cusp L (Fin n))) (aF : Cusp F (Fin n) → ℝ) (lF : Cusp F (Fin n) → ℂ)
    (aL : Cusp L (Fin n) → ℂ) (lL : Cusp L (Fin n) → Fin (m + 1) → ℂ) (C : ℂ), C ≠ 0 ∧ τ ∈ gF ∧ 0 < aF τ ∧
    (∀ τ' ∈ gF, τ' ∈ CF ∧ 0 ≤ aF τ' ∧ t.In (τ'.loc v) (lF τ') ∧ (∀ u ∈ T, u ≠ v → IsIsomorphicRep (τ.loc u) (τ'.loc u)) ∧
      ∀ u ∈ N, u ∉ S₀ → ∃ β, HeckeM (τ'.loc u) β ∧ ∀ i, β i ^ (m + 1) = α u i ^ (m + 1)) ∧
    (∀ P ∈ gL, P ∈ CL ∧ (∀ k, t.In (pb (P.loc (b.wT ⟨v, hv⟩ k)) (b.ιT ⟨v, hv⟩ k)) (lL P k)) ∧
      (∀ (u : T) k, u.1 ≠ v → IsIsomorphicRep (τ.loc u.1) (pb (P.loc (b.wT u k)) (b.ιT u k))) ∧
      ∀ u : N, u.1 ∉ S₀ → HeckeM (P.loc (b.w u)) fun i => α u.1 i ^ (m + 1)) ∧
    ∀ κ : Fin (m + 1) → ℤ, IsCoprime (∑ k, κ k) n →
      ∑ P ∈ gL, aL P * ∏ k, lL P k ^ κ k = C * ∑ τ' ∈ gF, aF τ' * lF τ' ^ ∑ k, κ k
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m : ℕ}
abbrev SatakePowersAgree (h : k ≤ k') (τ τ' : Cusp k (Fin n)) (w : Pl k') : Prop :=
  (sat (τ.loc (und h w))).map (· ^ fd h w) = (sat (τ'.loc (und h w))).map (· ^ fd h w)
abbrev IsSatakeBaseChangeAt (h : k ≤ k') (τ : Cusp k (Fin n)) (P : Cusp k' (Fin n)) (w : Pl k') : Prop :=
  sat (P.loc w) = (sat (τ.loc (und h w))).map (· ^ fd h w)
variable [Algebra k k'] {h : k ≤ k'}
theorem core (E : ExtensionPlaceProperties h m) (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) {σ : k' ≃ₐ[k] k'} {c : ℝ} (hc : 0 < c)
    {τ : Cusp k (Fin n)} (uτ : τ.Unitary) {v : Pl k} {t : SimpleSupercuspidalType v n} {l : ℂ} (hi : t.In (τ.loc v) l) {S₀ : Finset (Pl k)}
    {α : Pl k → Fin n → ℂ} (hvS : v ∈ S₀) (hsv : Splits k' v)
    (hS : ∀ u ∉ S₀, Unram k' u ∧ HeckeM (τ.loc u) (α u) ∧ ∀ i j, ‖α u i‖ < SymplecticTransfer.qv u * ‖α u j‖)
    (bex : ∀ T N : Finset (Pl k), (∀ u ∈ T, Splits k' u) → (∀ u ∈ N, ¬ Splits k' u) → Nonempty (BaseChangeDecomposition σ m n T N))
    (lw : ∀ (T N : Finset (Pl k)) (b : BaseChangeDecomposition σ m n T N) (u : T) (k₁ : Fin (m + 1)), AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (b.ιT u k₁))
    (hFib : ∀ τ' : Cusp k (Fin n), τ'.Unitary → (∀ᶠ w in cofinite, SatakePowersAgree h τ τ' w) → IsIsomorphicRep (τ.loc v) (τ'.loc v))
    (hUq : ∀ P P' : Cusp k' (Fin n), P.Unitary → P'.Unitary → (∀ᶠ w in cofinite, IsSatakeBaseChangeAt h τ P w) →
      (∀ᶠ w in cofinite, IsSatakeBaseChangeAt h τ P' w) → P = P')
    {CF : Set (Cusp k (Fin n))} {CL : Set (Cusp k' (Fin n))} (fF : CF.Finite) (fL : CL.Finite)
    (tF : ∀ τ' ∈ CF, Triv ((m + 1) * c) τ') (tL : ∀ P ∈ CL, Triv c P) (H : Out σ (m := m) τ v t S₀ α CF CL) (X : Finset (Pl k)) :
    ∃ (P : Cusp k' (Fin n)) (T N : Finset (Pl k)) (hv : v ∈ T) (b : BaseChangeDecomposition σ m n T N), Triv c P ∧
      (∀ᶠ w in cofinite, IsSatakeBaseChangeAt h τ P w) ∧ X ⊆ T ∪ N ∧ (∀ u ∈ N, ¬ Splits k' u) ∧
      ∀ (u : Pl k) (hu : u ∈ T) (k₁ : Fin (m + 1)), (u ≠ v ∨ Odd n) →
        IsIsomorphicRep (τ.loc u) (pb (P.loc (b.wT ⟨u, hu⟩ k₁)) (b.ιT ⟨u, hu⟩ k₁)) := by
  have wF : ∀ τ' : Cusp k (Fin n), ∃ u : Pl k, ¬ (∀ᶠ w in cofinite, SatakePowersAgree h τ τ' w) →
      u ∉ S₀ ∧ ∃ w, und h w = u ∧ ¬ SatakePowersAgree h τ τ' w := fun τ' => by
    by_cases g : ∀ᶠ w in cofinite, SatakePowersAgree h τ τ' w
    · exact ⟨v, fun x => (x g).elim⟩
    · obtain ⟨w, a, b⟩ := wit h g S₀
      exact ⟨und h w, fun _ => ⟨b, w, rfl, a⟩⟩
  have wL : ∀ P : Cusp k' (Fin n), ∃ u : Pl k, ¬ (∀ᶠ w in cofinite, IsSatakeBaseChangeAt h τ P w) →
      u ∉ S₀ ∧ ∃ w, und h w = u ∧ ¬ IsSatakeBaseChangeAt h τ P w := fun P => by
    by_cases g : ∀ᶠ w in cofinite, IsSatakeBaseChangeAt h τ P w
    · exact ⟨v, fun x => (x g).elim⟩
    · obtain ⟨w, a, b⟩ := wit h g S₀
      exact ⟨und h w, fun _ => ⟨b, w, rfl, a⟩⟩
  choose xF hxF using wF
  choose xL hxL using wL
  obtain ⟨X', hX'⟩ : ∃ X', X' = S₀ ∪ X ∪ fF.toFinset.image xF ∪ fL.toFinset.image xL := ⟨_, rfl⟩
  have h1 : S₀ ⊆ X' := by rw [hX']; intro x hx; simp [hx]
  have h2 : X ⊆ X' := by rw [hX']; intro x hx; simp [hx]
  have h3 : ∀ x ∈ CF, xF x ∈ X' := fun x hx => by
    rw [hX']; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (fF.mem_toFinset.2 hx)))
  have h4 : ∀ x ∈ CL, xL x ∈ X' := fun x hx => by
    rw [hX']; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (fL.mem_toFinset.2 hx))
  obtain ⟨T, hT⟩ : ∃ T, T = X'.filter (Splits k') := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = X'.filter fun u => ¬ Splits k' u := ⟨_, rfl⟩
  have mT : ∀ {u}, u ∈ T ↔ u ∈ X' ∧ Splits k' u := by intro u; rw [hT, Finset.mem_filter]
  have mN : ∀ {u}, u ∈ N ↔ u ∈ X' ∧ ¬ Splits k' u := by intro u; rw [hN, Finset.mem_filter]
  have hTN : T ∪ N = X' := by rw [hT, hN]; exact Finset.filter_union_filter_not_eq _ _
  have hv : v ∈ T := mT.2 ⟨h1 hvS, hsv⟩
  have sT : ∀ u ∈ T, Splits k' u := fun u hu => (mT.1 hu).2
  have sN : ∀ u ∈ N, ¬ Splits k' u := fun u hu => (mN.1 hu).2
  obtain ⟨b⟩ := bex T N sT sN
  obtain ⟨gF, gL, aF, lF, aL, lL, C, C0, hτ, hp, hgF, hgL, Id⟩ := H T N hv b (hTN ▸ h1) sT sN
  have c1 : ((m : ℝ) + 1) * c ≠ 0 := by positivity
  have uF : ∀ x ∈ gF, x.Unitary := fun x hx => unit_of_triv c1 (tF _ (hgF x hx).1)
  have uL : ∀ x ∈ gL, x.Unitary := fun x hx => unit_of_triv hc.ne' (tL _ (hgL x hx).1)
  have stF : ∀ x ∈ gF, ∀ u ∈ X', u ∉ S₀ → ∀ w, und h w = u → SatakePowersAgree h τ x w := fun x hx u hu a w hw => by
    obtain ⟨-, -, -, rT, rN⟩ := hgF x hx
    subst hw
    obtain ⟨hU, hα, hb⟩ := hS _ a
    refine eqF (m := m) hG hE hn τ x uτ (uF x hx) hα hb ?_
    by_cases sp : Splits k' (und h w)
    · exact .inl (rT _ (mT.2 ⟨hu, sp⟩) fun e => a (e ▸ hvS))
    · exact .inr ⟨fd_N E rfl hU sp, rN _ (mN.2 ⟨hu, sp⟩) a⟩
  have stL : ∀ x ∈ gL, ∀ u ∈ X', u ∉ S₀ → ∀ w, und h w = u → IsSatakeBaseChangeAt h τ x w := fun x hx u hu a w hw => by
    obtain ⟨-, -, rT, rN⟩ := hgL x hx
    obtain ⟨hU, hα, hb⟩ := hS _ a
    by_cases sp : Splits k' u
    · have hm := mT.2 ⟨hu, sp⟩
      obtain ⟨ι, hι⟩ := (E.ext u w).2 hw
      obtain ⟨k₁, hk, -⟩ := b.wT_all ⟨u, hm⟩ w ι hι
      subst hk
      obtain ⟨s1, -⟩ := hα
      exact eqL_T' E hG hE hn τ x uτ hw (b.ιT ⟨u, hm⟩ k₁) (lw T N b _ _) s1 (rT ⟨u, hm⟩ k₁ fun e => a (by have e' : u = v := e; rw [e']; exact hvS))
    · have hm := mN.2 ⟨hu, sp⟩
      obtain ⟨ι, hι⟩ := (E.ext u w).2 hw
      have e := b.w_uniq ⟨u, hm⟩ w ι hι
      have r := rN ⟨u, hm⟩ a
      rw [← e] at r
      subst hw
      exact eqL_N E hG hE hn τ x uτ (uL x hx) hα hb (fd_N E rfl hU sp) r
  have gF' : ∀ x ∈ gF, ∀ᶠ w in cofinite, SatakePowersAgree h τ x w := fun x hx => by
    by_contra g
    obtain ⟨a, w, hw, nq⟩ := hxF x g
    exact nq (stF x hx _ (h3 x (hgF x hx).1) a w hw)
  have gL' : ∀ x ∈ gL, ∀ᶠ w in cofinite, IsSatakeBaseChangeAt h τ x w := fun x hx => by
    by_contra g
    obtain ⟨a, w, hw, nq⟩ := hxL x g
    exact nq (stL x hx _ (h4 x (hgL x hx).1) a w hw)
  have gv := (hG k n τ v hn).1
  obtain ⟨l0, -, riso⟩ := simpleSupercuspidalType_param_unique hn t gv hi
  have hlF : ∀ x ∈ gF, lF x = l := fun x hx =>
    (simpleSupercuspidalType_param_unique hn t (hG k n x v hn).1 (in_iso (hFib x (uF x hx) (gF' x hx)) hi)).2.1 _ (hgF x hx).2.2.1
  obtain ⟨P, eP, oP⟩ := fin_ (n := n) l0 C0 hτ hp (fun x hx => (hgF x hx).2.1) hlF
    (fun P hP P' hP' => hUq P P' (uL P hP) (uL P' hP') (gL' P hP) (gL' P' hP')) Id
  have hP : P ∈ gL := by rw [eP]; exact Finset.mem_singleton_self _
  refine ⟨P, T, N, hv, b, tL _ (hgL P hP).1, gL' P hP, fun x hx => hTN ▸ h2 hx, sN, fun u hu k₁ o => ?_⟩
  by_cases e : u = v
  · subst e
    refine riso _ ((lw T N b ⟨u, hu⟩ k₁).good (hG k' n P _ hn).1) ?_
    rw [← oP (o.resolve_left (by simp)) k₁]
    exact (hgL P hP).2.1 k₁
  · exact (hgL P hP).2.2.1 ⟨u, hu⟩ k₁ e
end SimpleTraceFormula.SpectralComparison.BaseChangeLocalConclusion
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.SpectralComparison
open AutomorphicTensorProduct CharactersWithLocalConditions WeilDeligneTheory BaseChangeLocalConclusion
theorem spectralComparisonConclusion_holds : SpectralComparisonConclusion := fun hSM hG hE hB hLF hFIB hETA hyp288 k k' _ _ d s σ η C hd tc n hn τ v t l uτ sp hi => by
  letI := (AutomorphicRepresentationsGL.incl C.le).toAlgebra
  haveI : IsTotallyComplex k := tc
  obtain ⟨g1, fr, ⟨σ', hσ, oσ⟩, hext, hsp, hq, -, -, hη, -, -⟩ := hETA k k' d s σ η C hd tc
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by have := hd.pos; omega⟩
  haveI := g1
  obtain ⟨-, -, lf3, lf4, lf5, lf6⟩ := hLF k k' σ' m n hd fr oσ hn
  have E : ExtensionPlaceProperties C.le m := ⟨hext, hq, lf5⟩
  obtain ⟨c, c0, tc'⟩ := exists_triv uτ (d := (m : ℝ) + 1) (by positivity)
  have f1 : {u | ¬ (τ.loc u).Sph}.Finite := Filter.eventually_cofinite.1 (hG k n τ v hn).2.2.2.2.2.2.2.2.2.2.2.2
  have f2 : {u | ¬ Unram k' u}.Finite := Filter.eventually_cofinite.1 lf4
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Finset (Pl k), S₀ = insert v (f1.toFinset ∪ f2.toFinset) := ⟨_, rfl⟩
  have hvS : v ∈ S₀ := by rw [hS₀]; exact Finset.mem_insert_self _ _
  have m1 : ∀ u ∉ S₀, (τ.loc u).Sph ∧ Unram k' u := fun u hu => by
    rw [hS₀] at hu
    simp only [Finset.mem_insert, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hu
    exact hu.2
  have ha : ∀ u, ∃ a : Fin n → ℂ, u ∉ S₀ → HeckeM (τ.loc u) a ∧ ∀ i j, ‖a i‖ < SymplecticTransfer.qv u * ‖a j‖ := fun u => by
    by_cases x : u ∈ S₀
    · exact ⟨0, fun y => (y x).elim⟩
    · obtain ⟨a, a1, -, a2⟩ := glob_ex hG hE hn τ uτ u (m1 u x).1
      exact ⟨a, fun _ => ⟨a1, a2⟩⟩
  choose α hα using ha
  have hS : ∀ u ∉ S₀, Unram k' u ∧ HeckeM (τ.loc u) (α u) ∧ ∀ i j, ‖α u i‖ < SymplecticTransfer.qv u * ‖α u j‖ :=
    fun u hu => ⟨(m1 u hu).2, hα u hu⟩
  have hsv : Splits k' v := (hsp v).1 sp
  obtain ⟨CF, CL, fF, fL, tF, tL, H⟩ := hyp288 k k' σ' m n hd fr oσ hn c τ v t l S₀ α c0 tc' hi hvS hS
  have hFib : ∀ τ' : Cusp k (Fin n), τ'.Unitary → (∀ᶠ w in cofinite, SatakePowersAgree C.le τ τ' w) → IsIsomorphicRep (τ.loc v) (τ'.loc v) := fun τ' u' e => by
    obtain ⟨j, hj⟩ := hFIB k k' (m + 1) s σ η C hd n τ τ' hn uτ u' e
    exact loc_twist η j (fun x => hη v x hsv) hj
  have hUq : ∀ P P' : Cusp k' (Fin n), P.Unitary → P'.Unitary → (∀ᶠ w in cofinite, IsSatakeBaseChangeAt C.le τ P w) →
      (∀ᶠ w in cofinite, IsSatakeBaseChangeAt C.le τ P' w) → P = P' := fun P P' u u' e e' =>
    LocalDegreesAndTwists.cuspForm_isobaric_injective (h := hn) (h' := hn) (Multiset.singleton_inj.1 (hSM k' {cf P hn} {cf P' hn} (by simpa [AutomorphicTensorProduct.Unit] using u)
      (by simpa [AutomorphicTensorProduct.Unit] using u') ((e.and e').mono fun w x => by
        simp only [satI, Multiset.singleton_bind]; exact x.1.trans x.2.symm)))
  have key := core E hG hE hn (σ := σ') c0 uτ hi hvS hsv hS (fun T N a b => lf6 T N a b)
    (fun T N b u k₁ => ⟨(b.ιT_ext u k₁).2.1, (b.ιT_ext u k₁).2.2.symm⟩) hFib hUq fF fL tF tL H
  obtain ⟨P, -, -, -, -, t0, q0, -, -, -⟩ := key ∅
  have uP : P.Unitary := unit_of_triv c0.ne' t0
  refine ⟨P, uP, q0.mono fun w x => by simpa [satI] using x, fun u w e hs o => ?_⟩
  obtain ⟨P₁, T, N, hv, b, t1, q1, hX, sN, R⟩ := key {u}
  obtain rfl : P₁ = P := hUq _ _ (unit_of_triv c0.ne' t1) uP q1 q0
  have ie : IsExt e.toRingHom := hs
  have su : Splits k' u := ⟨w, e.toRingHom, ie, e.surjective⟩
  have hu : u ∈ T := (Finset.mem_union.1 (hX (Finset.mem_singleton_self u))).resolve_right fun x => sN u x su
  obtain ⟨k₁, hk, -⟩ := b.wT_all ⟨u, hu⟩ w e.toRingHom ie
  subst hk
  have ee : e.toRingHom = (b.ιT ⟨u, hu⟩ k₁).toRingHom := lf3 _ u _ _ ie (b.ιT_ext _ _).1
  have e2 : e = b.ιT ⟨u, hu⟩ k₁ := RingEquiv.ext fun x => DFunLike.congr_fun ee x
  rw [e2]
  exact R u hu k₁ o
end SimpleTraceFormula.SpectralComparison
end
end
