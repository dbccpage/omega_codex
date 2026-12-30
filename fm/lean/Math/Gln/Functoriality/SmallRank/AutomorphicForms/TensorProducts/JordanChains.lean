import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.EnlargingTypes
import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.EulerFactorPowerSums
section

open Module

set_option linter.unusedSectionVars false

noncomputable section
namespace CMBaseChange.ck
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

def chain (x : End K V) {ι : Type} (w : ι → V) (l : ι → ℕ) : Set V :=
  {u | ∃ i, ∃ k < l i, u = (x ^ k) (w i)}

theorem finrank_sup_bound {ι : Type} (s : Finset ι) (S : ι → Submodule K V) [FiniteDimensional K V] :
    finrank K ↥(s.sup S) ≤ ∑ i ∈ s, finrank K (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega)

variable [FiniteDimensional K V]

theorem chain_indep (x : End K V) {ι : Type} [Fintype ι] (w : ι → V) (l : ι → ℕ)
    (W : Submodule K V) (hs : Submodule.span K (chain x w l) = W) (hc : ∑ i, l i ≤ finrank K W) :
    LinearIndependent K (fun p : (Σ i, Fin (l i)) => (x ^ (p.2 : ℕ)) (w p.1)) := by
  rw [linearIndependent_iff_card_le_finrank_span]
  have : Set.range (fun p : (Σ i, Fin (l i)) => (x ^ (p.2 : ℕ)) (w p.1)) = chain x w l := by
    ext u
    constructor
    · rintro ⟨⟨i, k⟩, rfl⟩
      exact ⟨i, k, k.2, rfl⟩
    · rintro ⟨i, k, hk, rfl⟩
      exact ⟨⟨i, ⟨k, hk⟩⟩, rfl⟩
  rw [this, Set.finrank, hs]
  simpa using hc

theorem jordan_sub (x : End K V) (hx : IsNilpotent x) (N : ℕ) :
    ∀ W : Submodule K V, finrank K W ≤ N → W.map x ≤ W →
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → V) (l : ι → ℕ), (∀ i, 0 < l i) ∧ (∀ i, w i ∈ W) ∧
      (∀ i, (x ^ l i) (w i) = 0) ∧ Submodule.span K (chain x w l) = W ∧ ∑ i, l i ≤ finrank K W := by
  induction N with
  | zero =>
    intro W hW _
    have hW0 : W = ⊥ := by
      rw [← Submodule.finrank_eq_zero (R := K)]
      omega
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, ?_, by simp⟩
    rw [hW0, Submodule.span_eq_bot]
    rintro u ⟨i, _⟩
    exact i.elim
  | succ N ih =>
    intro W hW hinv
    classical
    by_cases hbot : W = ⊥
    · refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, ?_, by simp⟩
      rw [hbot, Submodule.span_eq_bot]
      rintro u ⟨i, _⟩
      exact i.elim
    have hlt : W.map x < W := by
      refine lt_of_le_of_ne hinv fun heq => hbot ?_
      obtain ⟨M, hM⟩ := hx
      have : ∀ j : ℕ, W.map (x ^ j) = W := by
        intro j
        induction j with
        | zero => simp [Module.End.one_eq_id]
        | succ j ihj =>
          rw [pow_succ, Module.End.mul_eq_comp, Submodule.map_comp, heq, ihj]
      rw [← this M, hM]
      simp
    have hfl : finrank K (W.map x) < finrank K W := Submodule.finrank_lt_finrank_of_lt hlt
    have hinv' : (W.map x).map x ≤ W.map x := Submodule.map_mono hinv
    obtain ⟨ι, _, w, l, hl, hwW, hz, hs, hc⟩ := ih (W.map x) (by omega) hinv'
    have hv : ∀ i, ∃ v ∈ W, x v = w i := fun i => by simpa using hwW i
    choose v hvW hvw using hv
    let Q : Submodule K V := W ⊓ LinearMap.ker x
    have hdim : finrank K (W.map x) + finrank K Q = finrank K W := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (x.domRestrict W)
      have h2 : LinearMap.range (x.domRestrict W) = W.map x := by
        rw [LinearMap.range_domRestrict]
      have h3 : finrank K (LinearMap.ker (x.domRestrict W)) = finrank K Q := by
        rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
      rw [h2, h3] at h1
      exact h1
    have hind := chain_indep x w l _ hs hc
    have hWp : ∀ (k : ℕ) (u : V), u ∈ W → (x ^ k) u ∈ W := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        intro u hu
        rw [pow_succ', Module.End.mul_apply]
        exact hinv (Submodule.mem_map_of_mem (ihk u hu))
    let τ : ι → V := fun i => (x ^ (l i - 1)) (w i)
    have hτ : LinearIndependent K τ := by
      refine hind.comp (fun i => (⟨i, ⟨l i - 1, by have := hl i; omega⟩⟩ : Σ i, Fin (l i))) ?_
      intro i j h
      exact congrArg Sigma.fst h
    have hxτ : ∀ i, τ i = (x ^ l i) (v i) := by
      intro i
      have : l i = (l i - 1) + 1 := by have := hl i; omega
      simp only [τ]
      conv_rhs => rw [this, pow_succ, Module.End.mul_apply, hvw]
    have hτQ : Set.range τ ⊆ (Q : Set V) := by
      rintro _ ⟨i, rfl⟩
      refine ⟨hWp _ _ (hinv (hwW i)), ?_⟩
      have : l i = (l i - 1) + 1 := by have := hl i; omega
      have h2 := hz i
      rw [this, pow_succ', Module.End.mul_apply] at h2
      simpa [τ] using h2
    obtain ⟨b, hbQ, hτb, hQb, hb⟩ := exists_linearIndepOn_id_extension hτ.linearIndepOn_id hτQ
    have hfin : b.Finite := hb.finite
    have : Fintype b := hfin.fintype
    let u : Set V := b \ Set.range τ
    have : Fintype u := (hfin.subset Set.sdiff_subset).fintype
    have hcard : Fintype.card ι + Fintype.card u ≤ finrank K Q := by
      have h1 : finrank K (Submodule.span K b) = Fintype.card b := by
        rw [finrank_span_set_eq_card hb, Set.toFinset_card]
      have h2 : Submodule.span K b = Q :=
        le_antisymm (Submodule.span_le.2 hbQ) hQb
      rw [← h2, h1, ← Fintype.card_sum]
      refine Fintype.card_le_of_injective
        (Sum.elim (fun i => (⟨τ i, hτb ⟨i, rfl⟩⟩ : b)) (fun y => (⟨y.1, y.2.1⟩ : b))) ?_
      rintro (i | i) (j | j) h
      · simp only [Sum.elim_inl, Subtype.mk.injEq] at h
        rw [hτ.injective h]
      · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
        exact absurd ⟨i, h⟩ j.2.2
      · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
        exact absurd ⟨j, h.symm⟩ i.2.2
      · simp only [Sum.elim_inr, Subtype.mk.injEq] at h
        rw [Subtype.ext h]
    let w' : ι ⊕ u → V := Sum.elim v Subtype.val
    let l' : ι ⊕ u → ℕ := Sum.elim (fun i => l i + 1) (fun _ => 1)
    have hw' : ∀ i, w' i ∈ W := by
      rintro (i | i)
      · exact hvW i
      · exact (hbQ i.2.1).1
    refine ⟨ι ⊕ u, inferInstance, w', l', ?_, hw', ?_, ?_, ?_⟩
    · rintro (i | i) <;> simp [l']
    · rintro (i | i)
      · simp only [w', l', Sum.elim_inl]
        rw [pow_succ, Module.End.mul_apply, hvw, hz]
      · simp only [w', l', Sum.elim_inr, pow_one]
        exact (hbQ i.2.1).2
    · refine le_antisymm (Submodule.span_le.2 ?_) ?_
      · rintro _ ⟨i, k, _, rfl⟩
        exact hWp _ _ (hw' i)
      · intro y hy
        set S := Submodule.span K (chain x w' l') with hS
        have hlift : ∀ z ∈ Submodule.span K (chain x w l), ∃ a ∈ S, x a = z := by
          intro z hz'
          induction hz' using Submodule.span_induction with
          | mem z h =>
            obtain ⟨i, k, hk, rfl⟩ := h
            refine ⟨(x ^ k) (v i), Submodule.subset_span ⟨Sum.inl i, k, ?_, rfl⟩, ?_⟩
            · simp only [l', Sum.elim_inl]; omega
            · rw [← hvw, ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', pow_succ]
          | zero => exact ⟨0, S.zero_mem, map_zero _⟩
          | add z z' _ _ h1 h2 =>
            obtain ⟨a, ha, rfl⟩ := h1
            obtain ⟨a', ha', rfl⟩ := h2
            exact ⟨a + a', S.add_mem ha ha', map_add _ _ _⟩
          | smul c z _ h1 =>
            obtain ⟨a, ha, rfl⟩ := h1
            exact ⟨c • a, S.smul_mem c ha, map_smul _ _ _⟩
        obtain ⟨a, ha, hxa⟩ := hlift (x y) (by rw [hs]; exact Submodule.mem_map_of_mem hy)
        have haW : a ∈ W := by
          have : S ≤ W := by
            refine Submodule.span_le.2 ?_
            rintro _ ⟨i, k, _, rfl⟩
            exact hWp _ _ (hw' i)
          exact this ha
        have hyQ : y - a ∈ Q := ⟨W.sub_mem hy haW, by simp [hxa]⟩
        have hbS : Submodule.span K b ≤ S := by
          refine Submodule.span_le.2 ?_
          intro c hcb
          by_cases hc' : c ∈ Set.range τ
          · obtain ⟨i, rfl⟩ := hc'
            rw [hxτ]
            refine Submodule.subset_span ⟨Sum.inl i, l i, ?_, rfl⟩
            simp [l']
          · refine Submodule.subset_span ⟨Sum.inr ⟨c, hcb, hc'⟩, 0, ?_, ?_⟩
            · simp [l']
            · simp [w']
        have := S.add_mem ha (hbS (hQb hyQ))
        simpa using this
    · simp only [l', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      omega

theorem exists_jordan_chains (x : End K V) (hx : IsNilpotent x) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → V) (l : ι → ℕ),
      (∀ i, (x ^ l i) (w i) = 0) ∧ Submodule.span K (chain x w l) = ⊤ ∧ ∑ i, l i ≤ finrank K V := by
  obtain ⟨ι, i1, w, l, _, _, h3, h4, h5⟩ := jordan_sub x hx _ ⊤ le_rfl le_top
  exact ⟨ι, i1, w, l, h3, h4, by simpa using h5⟩

theorem finrank_le_sum_min_add_finrank_range_pow (x : End K V) {ι : Type} [Fintype ι] (w : ι → V) (l : ι → ℕ)
    (hs : Submodule.span K (chain x w l) = ⊤) (j : ℕ) :
    finrank K V ≤ ∑ i, min (l i) j + finrank K (LinearMap.range (x ^ j)) := by
  classical
  let s : Finset V := (Finset.univ.sigma fun i => Finset.range (min (l i) j)).image
    (fun p : (Σ _ : ι, ℕ) => (x ^ p.2) (w p.1))
  have h1 : s.card ≤ ∑ i, min (l i) j := by
    refine Finset.card_image_le.trans ?_
    simp [Finset.card_sigma]
  have h2 : Submodule.span K (s : Set V) ⊔ LinearMap.range (x ^ j) = ⊤ := by
    rw [eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨i, k, hk, rfl⟩
    by_cases hkj : k < j
    · refine Submodule.mem_sup_left (Submodule.subset_span ?_)
      simp only [s, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨⟨i, k⟩, by simp [hk, hkj], rfl⟩
    · refine Submodule.mem_sup_right ⟨(x ^ (k - j)) (w i), ?_⟩
      rw [← Module.End.mul_apply, ← pow_add]
      congr 2
      omega
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span K (s : Set V)) (LinearMap.range (x ^ j))
  rw [h2, finrank_top] at h3
  have h4 : finrank K (Submodule.span K (s : Set V)) ≤ s.card := finrank_span_finset_le_card s
  omega

end CMBaseChange.ck
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace TensorProductLocalParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
def ForallBaseFields (P : ∀ (k : Fld) [NumberField k] [IsCMField k], Prop) : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], Base k → P k
def NoU {x : Pt} (a : Cl x) : Prop := Cu a ∧ ∀ z, tw (nu x z) a = a → nu x z = 1
def LocalTypesOfEveryDimension : Prop := ∀ (k : Fld) [NumberField k] (u : AutomorphicTensorProduct.Pl k) (N : ℕ), 1 < N → ∃ a : Cl (ptV k u), NoU a ∧ dm a = N
def PrimeRankTensorProduct : Prop := ForallBaseFields fun k _ _ => ∀ (X : Isob k) (Q : CF k) u a z, Unit X → X ≠ 0 → Q.f.Unitary → Q.rk.Prime → Q.rk ≠ 2 →
  Split u → AIt u Q.rk a → localComponentClass Q.f u = tw (nu _ z) a → (∀ v, Split v ∨ SphI (Q ::ₘ X) v) → ∃ B, IsWeakTensorProduct₂ X {Q} B
def PrimeRankCuspidality : Prop := ForallBaseFields fun k _ _ => ∀ (x Q : CF k) (A : Isob k) u u' a z, x.f.Unitary → Q.f.Unitary → Q.rk.Prime → Q.rk ≠ 2 →
  Split u → AIt u Q.rk a → localComponentClass Q.f u = tw (nu _ z) a → NoU (localComponentClass Q.f u') → SphI {x} u' → IsWeakTensorProduct₂ {x} {Q} A →
  ∃ σ : CF k, σ.f.Unitary ∧ A = {σ}
def IsSatakeTensor {k : Fld} [NumberField k] (G : AutomorphicTensorProduct.Pl k → Prop) (X Z B : Isob k) : Prop := rank B = rank X * rank Z ∧
  (∀ v, G v → SphI X v → SphI Z v → SphI B v ∧ satI B v = tens (satI X v) (satI Z v)) ∧
  ∀ v, PS (isobaricSupport X v) → PS (isobaricSupport Z v) → isobaricSupport B v = (isobaricSupport X v).bind fun c => (isobaricSupport Z v).map (tw (cc c))
def T1 : Prop := ForallBaseFields fun k _ _ => ∀ X Z : Isob k, Unit X → Unit Z → ∃ B, IsSatakeTensor (fun v => SphI (X + Z) (cv v)) X Z B
def CMSatakeTensorExists : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (X Z : Isob k), Unit X → Unit Z → ∃ B, IsSatakeTensor (fun _ => True) X Z B
def T2 : Prop := ∀ (F : Fld) [NumberField F] [IsTotallyReal F] (X Z : Isob F), Unit X → Unit Z → ∃ B, IsSatakeTensor (fun _ => True) X Z B
def TpS {k : Fld} [NumberField k] (π : CF k) (v : AutomorphicTensorProduct.Pl k) : Prop := SphI {π} v ∧ ∀ α ∈ satI {π} v, ‖α‖ = 1
def TpF {k : Fld} [NumberField k] (π : CF k) (v : AutomorphicTensorProduct.Pl k) : Prop := ∃ M, IsUnlinkedSegmentProduct (localComponentClass π.f v) M ∧ ∀ p ∈ M, Ex p.1 0
def TpI {k : Fld} [NumberField k] (π : CF k) : Prop := ∀ φ, ∀ a ∈ π.f.parameterAtEmbedding φ, a.2.re = 0
def Del (r : ℕ) : Prop := ForallBaseFields fun k _ _ => ∀ π : CF k, π.f.Unitary →
  (π.rk ≤ r ∨ ∃ v, ∀ c ∈ supp (localComponentClass π.f v), Ex c 0) → ∀ᶠ v in cofinite, TpS π v
def T4f : Prop := ForallBaseFields fun k _ _ => ∀ π : CF k, π.f.Unitary → (∀ᶠ v in cofinite, TpS π v) → ∀ v, TpF π v
def T4i : Prop := ForallBaseFields fun k _ _ => ∀ π : CF k, π.f.Unitary → (∀ᶠ v in cofinite, TpS π v) → TpI π
def StrongMultiplicityOnePair : Prop := ∀ (k : Fld) [NumberField k] (n m : ℕ) (ρ : Cusp k (Fin n)) (π : Cusp k (Fin m)) e u l z e' u' l' z' a b,
  0 < n → 0 < m → ρ.Unitary → π.Unitary → RankinSelbergTheory.Ind ρ e u l z → RankinSelbergTheory.Ind π e' u' l' z' → RankinSelbergTheory.Gam ρ π a b → ∃ c : ℂ, c ≠ 0 ∧
  MeromorphicEq (a / b) fun s => c * (∏ w, ∏ i, ∏ j, gR (e w i + e' w j) (u w i + u' w j) s) * ∏ w, ∏ i, ∏ j, gC (l w i + l' w j) (z w i + z' w j) s
def hsym (a b : ℂ) (j : ℕ) : Multiset ℂ := (Finset.range (j + 1)).val.map fun i => a ^ (j - i) * b ^ i
def C4k : Prop := ForallBaseFields fun k _ _ => ∀ (π : Cusp k (Fin 2)) (j : ℕ), π.Unitary → ∃ S : Isob k, Unit S ∧ rank S = j + 1 ∧
  ∀ v a b, (π.loc v).Sph → (π.loc (cv v)).Sph → sat (π.loc v) = {a, b} → SphI S v ∧ satI S v = hsym a b j
def BaseChangeForTwists : Prop := ForallBaseFields fun k _ _ => ∀ (K : Fld) [NumberField K] [IsCMField K] (h : k ≤ K) (n : ℕ) (bad : Finset (AutomorphicTensorProduct.Pl k)),
  Ok h → 1 ≤ n → (2 * n + 1).Prime → ∀ κ, ∃ (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k), Disjoint T.S bad ∧ (∀ v ∈ T.S, SplitIn h v) ∧
  (∀ φ, l.c φ = 0 ∧ κ ≤ l.st φ) ∧ ∀ τ, Tw T l τ → ∃ τK : Cusp K (Fin (2 * n + 1)), IsCuspidalWeakBaseChange h (cfT τ) τK
def CMInductionBaseChangeExist : Prop := ForallBaseFields fun k _ _ => ∀ (K : Fld) [NumberField K] [IsCMField K] (h : k ≤ K), IsUnramifiedCMField K →
  (∀ B : Isob K, Unit B → HasAutomorphicInduction h B) ∧ ∀ A : Isob k, Unit A → HasBaseChange h A
def E1 : Prop := Core → SimpleTraceFormula.SimpleSupercuspidalProperties → T1 ∧ Del 3 ∧ C4k
def E2 : Prop := SupercuspidalCorrespondenceExists ∧ T4f ∧ T4i ∧ Del 5
def E3 : Prop := CMSatakeTensorExists ∧ T2 ∧ TotallyRealAndCMFunctoriality.C2 ∧ TotallyRealAndCMFunctoriality.RamanujanRankLeFive ∧ TotallyRealAndCMFunctoriality.TemperedOfUnitarySupportAtOnePlace ∧ TotallyRealAndCMFunctoriality.SymmetricPowerFunctorialityGL2
end TensorProductLocalParameters
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section
variable {k : Fld} [NumberField k]
def Tp (X : Isob k) (v : AutomorphicTensorProduct.Pl k) : Prop := SphI X v ∧ ∀ α ∈ satI X v, ‖α‖ = 1
def IsTemperedAlmostEverywhere₃ (X : Isob k) : Prop := ∀ᶠ v in cofinite, Tp X v
def Top (X : Isob k) (v : AutomorphicTensorProduct.Pl k) (δ : ℝ) : Prop := (∀ α ∈ satI X v, ‖α‖ ≤ SymplecticTransfer.qv v ^ δ) ∧ ∃ α ∈ satI X v, ‖α‖ = SymplecticTransfer.qv v ^ δ
variable [IsCMField k]
def Gd (X : Isob k) (v : AutomorphicTensorProduct.Pl k) : Prop := SphI X v ∧ SphI X (cv v)
def IsTensorAtGoodPlaces (X Z B : Isob k) : Prop := rank B = rank X * rank Z ∧
  ∀ v, Gd X v → Gd Z v → Gd B v ∧ satI B v = tens (satI X v) (satI Z v)
end
def T1N : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ X Z : Isob k, ∃ B, IsTensorAtGoodPlaces X Z B
def DelC : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ X : Isob k, Unit X → X ≠ 0 → ∃ δ : ℝ, 0 ≤ δ ∧ ∀ v, Gd X v → Top X v δ
def TemperedAtGoodPlaces : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ X : Isob k, Unit X → {v | Tp X v}.Infinite → ∀ v, Gd X v → Tp X v
def TemperedAlmostEverywhereRankThree : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ π : CF k, π.f.Unitary → π.rk ≤ 3 → IsTemperedAlmostEverywhere₃ {π}
def PrincipalSeriesOverTower : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (A : Isob k) (R : Finset (AutomorphicTensorProduct.Pl k)), Unit A →
  ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (h : k ≤ k') (A' : Isob k'), Base k' ∧
    Tower (ovr (↑R : Set (AutomorphicTensorProduct.Pl k))) k k' ∧ Unit A' ∧ WBC h A A' ∧ ∀ w, und h w ∈ R → Split w ∧ UnrS (isobaricSupport A' w)
def UpU : Prop := ForallTowerBaseChange fun _ _ _ _ h A A' w => 
  (∀ c ∈ isobaricSupport A (und h w), Ex c 0) → ∀ c ∈ isobaricSupport A' w, Ex c 0
def TemperedOfUnitarySupport : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ π : CF k, π.f.Unitary → (∃ v, ∀ c ∈ supp (localComponentClass π.f v), Ex c 0) → IsTemperedAlmostEverywhere₃ {π}
def Uni : Prop := ∀ (k : Fld) [NumberField k] (X Z B : Isob k), Unit X → Unit Z → IsTemperedAlmostEverywhere₃ X → IsWeakTensorProduct₂ X Z B → Unit B
def TemperedAlmostEverywhereRankFive : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ π : CF k, π.f.Unitary → π.rk ≤ 5 → IsTemperedAlmostEverywhere₃ {π}
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
def asP (t : Multiset ℂ) : ℂ[X] := eulerPolynomial₂ t * expand ℂ 2 (eulerPolynomial₂ ((t.powersetCard 2).map Multiset.prod))
variable {k k' : Fld} [NumberField k] [NumberField k']
def asE (h : k ≤ k') (A : Isob k') (v : AutomorphicTensorProduct.Pl k) : ℂ[X] :=
  if e : ∃ p : AutomorphicTensorProduct.Pl k' × AutomorphicTensorProduct.Pl k', p.1 ≠ p.2 ∧ ov h v = {p.1, p.2} then eulerPolynomial₂ (tens (satI A e.choose.1) (satI A e.choose.2))
  else ∏ w ∈ ov h v, asP (satI A w)
def AsH : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] [IsTotallyComplex k] s σ η (C : CycExt k k' 2 s σ η) (ρ : CF k'),
  ρ.f.Unitary → ∃ S : Finset (AutomorphicTensorProduct.Pl k), ∀ S' ⊇ S, ∃ (f : ℂ → ℂ) (x₀ : ℝ), DifferentiableOn ℂ f {s | 1 < s.re} ∧
    ∀ z : ℂ, x₀ < z.re → HasProd (fun v : {v // v ∉ S'} => (evq v.1 (asE C.le {ρ} v.1) z)⁻¹) (f z)
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Kronecker
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
def cgf (t a b : ℕ) : ℕ := ∑ i ∈ Finset.range (min a b), min t (a + b - 1 - 2 * i)
def transposedPartition (n : ℕ) (b : ℕ → ℕ) (r : ℕ) : ℕ := ((Finset.range n).filter fun i => r < b i).card
def cgF (n m t : ℕ) (b b' : ℕ → ℕ) : ℕ :=
  ∑ r ∈ Finset.range n, ∑ r' ∈ Finset.range m, cgf t (transposedPartition n b r) (transposedPartition m b' r')
def CgKer : Prop := ∀ (K : Type) [Field K] (n m : ℕ) (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin m) K)
  (b b' : ℕ → ℕ), IsNilpotent (A - 1) → IsNilpotent (B - 1) → Antitone b → Antitone b' →
  ∑ i ∈ Finset.range n, b i = n → ∑ i ∈ Finset.range m, b' i = m →
  (∀ j ≤ n, ((A - 1) ^ j).rank + ∑ i ∈ Finset.range j, b i ≤ n) → (∀ j ≤ m, ((B - 1) ^ j).rank + ∑ i ∈ Finset.range j, b' i ≤ m) →
  ∀ t, cgF n m t b b' + ((A ⊗ₖ B - 1) ^ t).rank ≤ n * m
section loc
variable {x : Pt}
def sg (a : Cl x) : Multiset (Cl x × ℕ) := Classical.epsilon (IsUnlinkedSegmentProduct a)
def cg1 (p q : Cl x × ℕ) : Multiset (Cl x × ℕ) :=
  (Finset.range (min p.2 q.2 + 1)).val.map fun i => (tw (cc p.1) q.1, p.2 + q.2 - 2 * i)
def cgM (M N : Multiset (Cl x × ℕ)) : Multiset (Cl x × ℕ) := M.bind fun p => N.bind fun q => cg1 p q
def SmT (M N : Multiset (Cl x × ℕ)) : Prop := ∀ p ∈ M, ∀ q ∈ N, ∀ χ : Chr x, Continuous χ → tw χ⁻¹ p.1 = mirrorClass q.1 →
  ∃ t, Ex (ch χ) t ∧ |t| < 1 / 2
def clebschGordanMultiplicity (M N : Multiset (Cl x × ℕ)) (χ : Chr x) (j : ℕ) : ℕ := (M.map fun p => (N.map fun q =>
  if tw χ⁻¹ p.1 = mirrorClass q.1 ∧ ∃ i ≤ min p.2 q.2, j + 2 * i = p.2 + q.2 then 1 else 0).sum).sum
def truncatedLengthSum (M : Multiset (Cl x × ℕ)) (t : ℕ) : ℕ := (M.map fun p => min t (p.2 + 1)).sum
end loc
section
variable {k : Fld} [NumberField k] {n m r : ℕ}
def isobaricSegments (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : Multiset (Cl (ptV k v) × ℕ) := (isobaricLocalClasses A v).bind sg
def IsSmallPairAt (X Z : Isob k) (v : AutomorphicTensorProduct.Pl k) : Prop := SmT (isobaricSegments X v) (isobaricSegments Z v)
def Exact2 (A X Z : Isob k) (v : AutomorphicTensorProduct.Pl k) : Prop := ∀ χ : Chr (ptV k v), Continuous χ → ∀ j,
  (isobaricSegments A v).count (ch χ, j) = clebschGordanMultiplicity (isobaricSegments X v) (isobaricSegments Z v) χ j
def ParCl2 (w : AutomorphicTensorProduct.Pl k) (ρ : Rp (GLv (Fin n) w)) (ρ' : Rp (GLv (Fin m) w)) (σ : Rp (GLv (Fin r) w)) : Prop :=
  Fixes ρ (Iw w n) ∧ Fixes ρ' (Iw w m) ∧ Fixes σ (Iw w r) ∧ ∀ β β', Antitone (sz β) → Antitone (sz β') →
    Fixes ρ (AutomorphicTensorProduct.Par w β) → Fixes ρ' (AutomorphicTensorProduct.Par w β') → ∃ β'', Fixes σ (AutomorphicTensorProduct.Par w β'') ∧
      ∀ t, cgF n m t (sz β) (sz β') ≤ ∑ i ∈ Finset.range t, sz β'' i
def CuspidalTensorOverTower (S : Finset (AutomorphicTensorProduct.Pl k)) (τ τ' σ : CF k) : Prop := σ.f.Unitary ∧ IsWeakTensorProduct₂ {τ} {τ'} {σ} ∧
  ∃ (k' : Fld) (_ : NumberField k') (h : k ≤ k') (τ₁ τ₁' σ₁ : _), Tower (ovr {v | ¬ SphI {τ, τ'} v}) k k' ∧
    IsCuspidalWeakBaseChange h τ τ₁ ∧ IsCuspidalWeakBaseChange h τ' τ₁' ∧ IsCuspidalWeakBaseChange h σ σ₁ ∧
    ∀ w, und h w ∉ S → ParCl2 w (τ₁.loc w) (τ₁'.loc w) (σ₁.loc w)
def IsClebschGordanTensor (S : Finset (AutomorphicTensorProduct.Pl k)) (X Z B : Isob k) : Prop := rank B = rank X * rank Z ∧ IsWeakTensorProduct₂ X Z B ∧
  ∀ v ∉ S, isobaricSupport B v = (cgM (isobaricSegments X v) (isobaricSegments Z v)).bind str ∧ (Unit B → isobaricSegments B v = cgM (isobaricSegments X v) (isobaricSegments Z v) ∧ IsSmallPairAt X Z v)
variable [IsCMField k]
def IsTypeTensorFamily (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) (Z : Isob k) (A : Cusp k (Fin (2 * n + 1)) → Isob k) : Prop :=
  ∀ τ, Tw T l τ → Unit (A τ) ∧ rank (A τ) = rank Z * (2 * n + 1) ∧ IsWeakTensorProduct₂ Z {cfT τ} (A τ) ∧ ∀ v ∉ T.S, IsSmallPairAt Z {cfT τ} v
end
def ParahoricTensorTransfer : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n n' : ℕ) (bad : Finset (AutomorphicTensorProduct.Pl k)), Base k → 1 ≤ n → n < n' →
  (2 * n + 1).Prime → (2 * n' + 1).Prime → ∃ (T : Types k (2 * n + 1)) (T' : Types k (2 * n' + 1)), T.S1 = T'.S1 ∧
  Disjoint T.S bad ∧ ∀ K : ℕ, ∃ l l' : ArithProgressionWeights k, (∀ φ, l.c φ = 0 ∧ l'.c φ = 0 ∧ K ≤ l.st φ ∧ (2 * n + 1) * l.st φ ≤ l'.st φ) ∧
  ∀ τ τ', Tw T l τ → Tw T' l' τ' → HilbertNinetyTowerProperty T.S {cf τ (Nat.succ_pos _), cf τ' (Nat.succ_pos _)} →
    ∃ σ : CF k, CuspidalTensorOverTower T.S (cf τ (Nat.succ_pos _)) (cf τ' (Nat.succ_pos _)) σ
def Comb : Prop := ∀ (x : Pt) (M N : Multiset (Cl x × ℕ)), (∀ p ∈ M, Cu p.1) → (∀ p ∈ N, Cu p.1) →
  ((∀ p ∈ M, dm p.1 = 1) → (cgM M N).bind str = (M.bind str).bind fun c => (N.bind str).map (tw (cc c))) ∧
  (Sm M → M.bind str = N.bind str → (∀ t, truncatedLengthSum N t ≤ truncatedLengthSum M t) → N = M)
def TensorAtTowerTop : Prop := ∀ (K : Fld) [NumberField K] (τ τ' σ : CF K) (w : AutomorphicTensorProduct.Pl K), τ.f.Unitary → τ'.f.Unitary → σ.f.Unitary →
  IsWeakTensorProduct₂ {τ} {τ'} {σ} → ParCl2 w (τ.f.loc w) (τ'.f.loc w) (σ.f.loc w) → IsSmallPairAt {τ} {τ'} w
def SmallnessDescent : Prop := ForallUnramifiedCM fun k _ _ => ∀ B (k' : Fld) [NumberField k'] (h : k ≤ k') (X Z : Isob k) (X' Z' : Isob k') (w : AutomorphicTensorProduct.Pl k'),
  Tower B k k' → Unit X → Unit Z → Unit X' → Unit Z' → WBC h X X' → WBC h Z Z' →
  (IsSmallPairAt X' Z' w → IsSmallPairAt X Z (und h w)) ∧ ((∀ p ∈ isobaricSegments X' w, Ex p.1 0) → ∀ p ∈ isobaricSegments X (und h w), Ex p.1 0)
def G2S : Prop := ForallUnramifiedCM fun k _ _ => ∀ (S : Finset (AutomorphicTensorProduct.Pl k)) (τ τ' σ : CF k), τ.f.Unitary →
  τ'.f.Unitary → CuspidalTensorOverTower S τ τ' σ → ∀ v ∉ S, IsSmallPairAt {τ} {τ'} v
def SmallTensorExactness : Prop := ∀ (k : Fld) [NumberField k] (A X Z : Isob k) (v : AutomorphicTensorProduct.Pl k), Unit A → Unit X → Unit Z → IsWeakTensorProduct₂ X Z A →
  IsSmallPairAt X Z v → Exact2 A X Z v
def LocLp : Prop := ∀ (k : Fld) [NumberField k] (A X Z : Isob k) (τ : CF k) (v : AutomorphicTensorProduct.Pl k), PS (isobaricSupport X v) → Exact2 A Z {τ} v →
  ∀ F : Cl (ptV k v) × ℕ → Cl (ptV k v), (∀ p, Cu p.1 → IsUnlinkedSegmentProduct (F p) {p}) →
  LpM (ψv v) {localComponentClass τ.f v} ((cgM (isobaricSegments X v) (isobaricSegments Z v)).map F) = LpM (ψv v) (isobaricLocalClasses X v) (isobaricLocalClasses A v)
def TensorCharacterSupport : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ) (T : Types k (2 * n + 1)), IsUnramifiedCMField k →
  (2 * n + 1).Prime → ∃ κ0 : ℕ, ∀ l : ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) → ∀ (X Z : Isob k) A, Unit X → Unit Z → X ≠ 0 → Z ≠ 0 →
  rank X * rank Z ≤ n → (∀ v ∉ T.S, PS (isobaricSupport X v)) → IsTypeTensorFamily T l Z A → ArchimedeanGammaIndependent T l X Z A → ∃ B, IsClebschGordanTensor T.S X Z B
def W2I : Prop := ∀ n₀ R : ℕ, ∃ n, n₀ ≤ n ∧ 1 ≤ n ∧ (2 * n + 1).Prime ∧ ∀ (k : Fld) [NumberField k] [IsCMField k]
  (U bad : Finset (AutomorphicTensorProduct.Pl k)) (u : AutomorphicTensorProduct.Pl k), Base k → (∀ v ∈ U, Split v) → CSt U → u ∈ U → Disjoint U bad → CSt bad →
  ∃ T : Types k (2 * n + 1), U ⊆ T.S ∧ u ∈ T.S1 ∧ AIt u (2 * n + 1) (T.τ0 u) ∧ Disjoint T.S bad ∧
  ∀ K, ∃ l : ArithProgressionWeights k, (∀ φ, l.c φ = 0 ∧ K ≤ l.st φ) ∧ ∀ Y : Isob k, Unit Y → Y ≠ 0 → rank Y ≤ R → (∀ v ∉ T.S, PS (isobaricSupport Y v)) →
    ∀ τ, Tw T l τ → ∃ A, IsClebschGordanTensor T.S Y {cfT τ} A
def SmP : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (π₁ π₂ : CF k) (B : Isob k) (v : AutomorphicTensorProduct.Pl k), π₁.f.Unitary → π₂.f.Unitary → Unit B →
  IsWeakTensorProduct₂ {π₁} {π₂} B → (∀ u, Split u ∨ SphI {π₁, π₂} u) → PS (isobaricSupport {π₁, π₂} v) → PS (isobaricSupport {π₁, π₂} (cv v)) →
  isobaricSegments B v = cgM (isobaricSegments {π₁} v) (isobaricSegments {π₂} v)
end CMBaseChange
end
end
section

noncomputable section
namespace CMBaseChange.ck

theorem cgf_succ_succ (t a b : ℕ) : cgf t (a + 1) (b + 1) = min t (a + b + 1) + cgf t a b := by
  unfold cgf
  rw [Nat.add_min_add_right, Finset.sum_range_succ', add_comm]
  congr 1
  · congr 1
    omega
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    omega

theorem cgf_comm (t a b : ℕ) : cgf t a b = cgf t b a := by
  unfold cgf
  rw [min_comm, add_comm]

def dd (t c p : ℕ) : ℕ := min t (min c ((t + c - p) / 2))

theorem dd_antitone (t c : ℕ) : Antitone (dd t c) := by
  intro p q h
  unfold dd
  omega

theorem cgf_step (t c : ℕ) : ∀ a, cgf t (a + 1) c = cgf t a c + dd t c a := by
  induction c with
  | zero => intro a; simp [cgf, dd]
  | succ c ih =>
    intro a
    cases a with
    | zero =>
      rw [cgf_succ_succ]
      simp only [cgf, dd]
      simp
      omega
    | succ a =>
      rw [cgf_succ_succ, cgf_succ_succ, ih a]
      unfold dd
      omega

theorem clebschGordanBlock_eq_sum (t c a : ℕ) : cgf t a c = ∑ p ∈ Finset.range a, dd t c p := by
  induction a with
  | zero => simp [cgf]
  | succ a ih => rw [cgf_step, ih, Finset.sum_range_succ]

def hh (a b d : ℕ) : ℕ := min a (d + 1) - (d + 1 - b)

theorem hh_succ_succ_succ (a b d : ℕ) :
    hh (a + 1) (b + 1) (d + 1) = hh a b d + if d + 1 ≤ a + b then 1 else 0 := by
  unfold hh
  split_ifs <;> omega

theorem hh_eq_zero_of_lt (a b d : ℕ) (h : a + b < d + 1) : hh a b d = 0 := by
  unfold hh
  omega

theorem sum_ite_add_le_eq_min (t S D : ℕ) : ∑ d ∈ Finset.range D, (if d + t + 1 ≤ S then 1 else 0) = min D (S - t) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

theorem cgf_add_sum_min_hh_le_mul (t : ℕ) : ∀ a b, cgf t a b +
    ∑ d ∈ Finset.range (a + b), min (hh a b d) (hh a b (d + t)) ≤ a * b := by
  intro a
  induction a with
  | zero =>
    intro b
    simp [cgf, hh]
  | succ a ih =>
    intro b
    cases b with
    | zero => simp [cgf, hh]
    | succ b =>
      have h1 := ih b
      have e : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
      rw [cgf_succ_succ, e, Finset.sum_range_succ']
      have h2 : ∀ d ∈ Finset.range (a + b + 1),
          min (hh (a + 1) (b + 1) (d + 1)) (hh (a + 1) (b + 1) (d + 1 + t)) =
          min (hh a b d) (hh a b (d + t)) + if d + t + 1 ≤ a + b then 1 else 0 := by
        intro d _
        have e2 : d + 1 + t = d + t + 1 := by omega
        rw [e2, hh_succ_succ_succ, hh_succ_succ_succ]
        by_cases h3 : d + t + 1 ≤ a + b
        · have : d + 1 ≤ a + b := by omega
          simp only [h3, this, if_true]
          omega
        · have := hh_eq_zero_of_lt a b (d + t) (by omega)
          simp only [h3, if_false, this]
          simp
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, sum_ite_add_le_eq_min, Finset.sum_range_succ]
      have h4 : min (hh a b (a + b)) (hh a b (a + b + t)) = 0 := by
        rw [hh_eq_zero_of_lt a b (a + b) (by omega)]
        simp
      have h5 : min (hh (a + 1) (b + 1) 0) (hh (a + 1) (b + 1) (0 + t)) ≤ if t ≤ a + b then 1 else 0 := by
        unfold hh
        split_ifs <;> omega
      have h6 : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
      rw [h4, h6]
      split_ifs at h5 <;> omega

theorem abel_summation_le (f g h : ℕ → ℕ) (hf : Antitone f) (T : ℕ)
    (hgh : ∀ t ≤ T, ∑ i ∈ Finset.range t, g i ≤ ∑ i ∈ Finset.range t, h i) :
    ∑ i ∈ Finset.range T, f i * g i ≤ ∑ i ∈ Finset.range T, f i * h i := by
  have key : ∀ s ≤ T, (f s : ℤ) * ((∑ i ∈ Finset.range s, (h i : ℤ)) - ∑ i ∈ Finset.range s, (g i : ℤ)) ≤
      (∑ i ∈ Finset.range s, (f i : ℤ) * h i) - ∑ i ∈ Finset.range s, (f i : ℤ) * g i := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      intro hs
      have ih' := ih (by omega)
      simp only [Finset.sum_range_succ] at ih' ⊢
      have h1 : ((∑ i ∈ Finset.range (s + 1), g i : ℕ) : ℤ) ≤ ((∑ i ∈ Finset.range (s + 1), h i : ℕ) : ℤ) := by
        exact_mod_cast hgh (s + 1) hs
      simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_sum] at h1
      have h2 : (f (s + 1) : ℤ) ≤ f s := by exact_mod_cast hf (Nat.le_succ s)
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1)]
  have h1 : ((∑ i ∈ Finset.range T, g i : ℕ) : ℤ) ≤ ((∑ i ∈ Finset.range T, h i : ℕ) : ℤ) := by
    exact_mod_cast hgh T le_rfl
  simp only [Nat.cast_sum] at h1
  have h3 := key T le_rfl
  have h4 : (0 : ℤ) ≤ (f T : ℤ) * ((∑ i ∈ Finset.range T, (h i : ℤ)) - ∑ i ∈ Finset.range T, (g i : ℤ)) :=
    mul_nonneg (by positivity) (sub_nonneg.2 h1)
  have h5 : ((∑ i ∈ Finset.range T, f i * g i : ℕ) : ℤ) ≤ ((∑ i ∈ Finset.range T, f i * h i : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast h5

theorem trp_le_left (n : ℕ) (b : ℕ → ℕ) (r : ℕ) : transposedPartition n b r ≤ n := by
  unfold transposedPartition
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem lt_of_lt_trp {n : ℕ} {b : ℕ → ℕ} (hb : Antitone b) {p r : ℕ} (h : p < transposedPartition n b r) : r < b p := by
  by_contra hr
  have : transposedPartition n b r ≤ p := by
    unfold transposedPartition
    refine (Finset.card_le_card (t := Finset.range p) ?_).trans (by simp)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    by_contra hip
    have := hb (not_lt.1 hip)
    omega
  omega

theorem card_filter_range_lt (L j : ℕ) : ((Finset.range j).filter fun p => p < L).card = min L j := by
  have : ((Finset.range j).filter fun p => p < L) = Finset.range (min L j) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem sum_trp_le_sum_jordan_type {ι : Type} [Fintype ι] (l : ι → ℕ) (n : ℕ) (b : ℕ → ℕ) (hb : Antitone b)
    (g : ℕ → ℕ) (hg : Antitone g)
    (h : ∀ j ≤ n, ∑ i ∈ Finset.range j, b i ≤ ∑ i, min (l i) j) :
    ∑ r ∈ Finset.range n, ∑ p ∈ Finset.range (transposedPartition n b r), g p ≤ ∑ i, ∑ p ∈ Finset.range (l i), g p := by
  let c : ℕ → ℕ := fun p => ∑ i, if p < l i then 1 else 0
  have hc : ∀ j, ∑ p ∈ Finset.range j, c p = ∑ i, min (l i) j := by
    intro j
    simp only [c]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter, card_filter_range_lt]
  have hA : ∑ p ∈ Finset.range n, g p * c p ≤ ∑ i, ∑ p ∈ Finset.range (l i), g p := by
    simp only [c, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset ?_
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact hp.2
  have hB : ∑ r ∈ Finset.range n, ∑ p ∈ Finset.range (transposedPartition n b r), g p ≤ ∑ p ∈ Finset.range n, g p * b p := by
    have e : ∀ r ∈ Finset.range n, ∑ p ∈ Finset.range (transposedPartition n b r), g p =
        ∑ p ∈ Finset.range n, if p < transposedPartition n b r then g p else 0 := by
      intro r _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p
      have := trp_le_left n b r
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_left _ ?_
    refine (Finset.card_le_card (t := Finset.range (b p)) ?_).trans (by simp)
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact lt_of_lt_trp hb hr.2
  refine hB.trans (le_trans ?_ hA)
  refine abel_summation_le g b c hg n fun t ht => ?_
  rw [hc]
  exact h t ht

theorem clebschGordanCount_le_sum_sum {ι κ : Type} [Fintype ι] [Fintype κ] (l : ι → ℕ) (l' : κ → ℕ) (n m t : ℕ) (b b' : ℕ → ℕ)
    (hb : Antitone b) (hb' : Antitone b')
    (h : ∀ j ≤ n, ∑ i ∈ Finset.range j, b i ≤ ∑ i, min (l i) j)
    (h' : ∀ j ≤ m, ∑ i ∈ Finset.range j, b' i ≤ ∑ i, min (l' i) j) :
    cgF n m t b b' ≤ ∑ i, ∑ j, cgf t (l i) (l' j) := by
  unfold cgF
  calc ∑ r ∈ Finset.range n, ∑ r' ∈ Finset.range m, cgf t (transposedPartition n b r) (transposedPartition m b' r')
      ≤ ∑ r ∈ Finset.range n, ∑ j, cgf t (transposedPartition n b r) (l' j) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have := sum_trp_le_sum_jordan_type l' m b' hb' (dd t (transposedPartition n b r)) (dd_antitone _ _) h'
        simpa only [cgf_comm t (transposedPartition n b r), ← clebschGordanBlock_eq_sum] using this
    _ = ∑ j, ∑ r ∈ Finset.range n, cgf t (transposedPartition n b r) (l' j) := Finset.sum_comm
    _ ≤ ∑ j, ∑ i, cgf t (l i) (l' j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have := sum_trp_le_sum_jordan_type l n b hb (dd t (l' j)) (dd_antitone _ _) h
        simpa only [← clebschGordanBlock_eq_sum] using this
    _ = ∑ i, ∑ j, cgf t (l i) (l' j) := Finset.sum_comm

end CMBaseChange.ck
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
def BaseChangeForTwistsUniform : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (L : Fld) [NumberField L] [IsCMField L] (h : k ≤ L) (n : ℕ) (bad : Finset (AutomorphicTensorProduct.Pl k)),
  Ok h → 1 ≤ n → (2 * n + 1).Prime → ∃ T : Types k (2 * n + 1), Disjoint T.S bad ∧ (∀ v ∈ T.S, SplitIn h v) ∧
  ∀ κ, ∃ l : ArithProgressionWeights k, (∀ φ, l.c φ = 0 ∧ κ ≤ l.st φ) ∧ ∀ τ, Tw T l τ → ∀ (K : Fld) [NumberField K] [IsCMField K] (h₁ : k ≤ K), K ≤ L →
    ∃ τK : Cusp K (Fin (2 * n + 1)), IsCuspidalWeakBaseChange h₁ (cfT τ) τK ∧ ∀ φ, τK.inf φ = τ.inf (φ.comp (incl h₁))
end CMBaseChange
end
end
section

open Module Matrix
open scoped Kronecker

set_option linter.unusedSectionVars false

noncomputable section
namespace CMBaseChange.ck
variable {K : Type} [Field K] {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def tv (u : α → K) (w : β → K) : α × β → K := fun p => u p.1 * w p.2

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem tensorVec_add_left (u u' : α → K) (w : β → K) : tv (u + u') w = tv u w + tv u' w := by
  ext p; simp [tv, add_mul]
omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem tensorVec_add_right (u : α → K) (w w' : β → K) : tv u (w + w') = tv u w + tv u w' := by
  ext p; simp [tv, mul_add]
omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem tensorVec_smul_left (c : K) (u : α → K) (w : β → K) : tv (c • u) w = c • tv u w := by
  ext p; simp [tv, mul_assoc]
omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem tensorVec_smul_right (c : K) (u : α → K) (w : β → K) : tv u (c • w) = c • tv u w := by
  ext p; simp [tv, mul_left_comm]
omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem tensorVec_zero_left (w : β → K) : tv (0 : α → K) w = 0 := by
  ext p; simp [tv]
omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem tensorVec_zero_right (u : α → K) : tv u (0 : β → K) = 0 := by
  ext p; simp [tv]

theorem eq_top_of_tensorVec_mem (Z : Submodule K (α × β → K)) (S₁ : Set (α → K)) (S₂ : Set (β → K))
    (h₁ : Submodule.span K S₁ = ⊤) (h₂ : Submodule.span K S₂ = ⊤)
    (h : ∀ u ∈ S₁, ∀ w ∈ S₂, tv u w ∈ Z) : Z = ⊤ := by
  have hA : ∀ u ∈ S₁, ∀ w, tv u w ∈ Z := by
    intro u hu w
    have hw : w ∈ Submodule.span K S₂ := h₂ ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem w h' => exact h u hu w h'
    | zero => rw [tensorVec_zero_right]; exact Z.zero_mem
    | add w w' _ _ i1 i2 => rw [tensorVec_add_right]; exact Z.add_mem i1 i2
    | smul c w _ i1 => rw [tensorVec_smul_right]; exact Z.smul_mem c i1
  have hB : ∀ u w, tv u w ∈ Z := by
    intro u w
    have hu : u ∈ Submodule.span K S₁ := h₁ ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u h' => exact hA u h' w
    | zero => rw [tensorVec_zero_left]; exact Z.zero_mem
    | add u u' _ _ i1 i2 => rw [tensorVec_add_left]; exact Z.add_mem i1 i2
    | smul c u _ i1 => rw [tensorVec_smul_left]; exact Z.smul_mem c i1
  rw [eq_top_iff]
  intro f _
  have hf : f = ∑ p : α × β, f p • tv (Pi.single p.1 (1 : K)) (Pi.single p.2 (1 : K)) := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tv]
    rw [Finset.sum_eq_single q]
    · simp
    · rintro ⟨a, b⟩ _ hb
      by_cases h1 : q.1 = a
      · have h2 : q.2 ≠ b := fun h2 => hb (Prod.ext h1.symm h2.symm)
        simp [Pi.single_apply, h2]
      · simp [Pi.single_apply, h1]
    · simp
  rw [hf]
  exact Z.sum_mem fun p _ => Z.smul_mem _ (hB _ _)

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem pow_big {V : Type} [AddCommGroup V] [Module K V] (x : End K V) {u : V} {L k : ℕ}
    (h : (x ^ L) u = 0) (hk : L ≤ k) : (x ^ k) u = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, pow_add, Module.End.mul_apply, h, map_zero]

def pp (a b d : ℕ) : Finset ℕ := (Finset.range a).filter fun k => k ≤ d ∧ d - k < b

theorem card_pp_eq_hh (a b d : ℕ) : (pp a b d).card = hh a b d := by
  have : pp a b d = Finset.Ico (d + 1 - b) (min a (d + 1)) := by
    ext k
    simp only [pp, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico, hh]

section grade
variable (x : End K (α → K)) (y : End K (β → K))

def ee (v : α → K) (w : β → K) (k q : ℕ) : α × β → K := tv ((x ^ k) v) ((y ^ q) w)

def ss (v : α → K) (w : β → K) (a b d : ℕ) : Submodule K (α × β → K) :=
  Submodule.span K ((fun k => ee x y v w k (d - k)) '' (pp a b d : Set ℕ))

end grade

section grade2
variable {x : End K (α → K)} {y : End K (β → K)} {v : α → K} {w : β → K} {a b : ℕ}

theorem ee_mem_ss (hv : (x ^ a) v = 0) (hw : (y ^ b) w = 0) (k q : ℕ) :
    ee x y v w k q ∈ ss x y v w a b (k + q) := by
  by_cases h1 : k < a
  · by_cases h2 : q < b
    · refine Submodule.subset_span ⟨k, ?_, by simp⟩
      simp only [pp, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      omega
    · have : ee x y v w k q = 0 := by
        rw [ee, pow_big y hw (by omega), tensorVec_zero_right]
      rw [this]
      exact Submodule.zero_mem _
  · have : ee x y v w k q = 0 := by
      rw [ee, pow_big x hv (by omega), tensorVec_zero_left]
    rw [this]
    exact Submodule.zero_mem _

theorem map_tensorChainSpan_le_succ {T : End K (α × β → K)} (hT : ∀ u w, T (tv u w) = tv (x u) w - tv u (y w))
    (hv : (x ^ a) v = 0) (hw : (y ^ b) w = 0) (d : ℕ) :
    (ss x y v w a b d).map T ≤ ss x y v w a b (d + 1) := by
  rw [ss, Submodule.map_span_le]
  rintro _ ⟨k, hk, rfl⟩
  simp only [pp, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk
  have e1 : tv (x ((x ^ k) v)) ((y ^ (d - k)) w) = ee x y v w (k + 1) (d - k) := by
    rw [ee, pow_succ', Module.End.mul_apply]
  have e2 : tv ((x ^ k) v) (y ((y ^ (d - k)) w)) = ee x y v w k (d - k + 1) := by
    rw [ee, pow_succ', Module.End.mul_apply]
  change T (ee x y v w k (d - k)) ∈ ss x y v w a b (d + 1)
  rw [ee, hT, e1, e2]
  refine Submodule.sub_mem _ ?_ ?_
  · have := ee_mem_ss hv hw (k + 1) (d - k)
    rwa [show k + 1 + (d - k) = d + 1 by omega] at this
  · have := ee_mem_ss hv hw k (d - k + 1)
    rwa [show k + (d - k + 1) = d + 1 by omega] at this

theorem map_pow_tensorChainSpan_le {T : End K (α × β → K)} (hT : ∀ u w, T (tv u w) = tv (x u) w - tv u (y w))
    (hv : (x ^ a) v = 0) (hw : (y ^ b) w = 0) (t d : ℕ) :
    (ss x y v w a b d).map (T ^ t) ≤ ss x y v w a b (d + t) := by
  induction t with
  | zero => simp [Module.End.one_eq_id]
  | succ t ih =>
    rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
    exact (Submodule.map_mono ih).trans (map_tensorChainSpan_le_succ hT hv hw _)

theorem finrank_ss_le_hh (d : ℕ) : finrank K (ss x y v w a b d) ≤ hh a b d := by
  classical
  rw [← card_pp_eq_hh, ss, ← Finset.coe_image]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

end grade2

theorem finrank_range_pow_add_clebschGordan_le (x : End K (α → K)) (y : End K (β → K)) (T : End K (α × β → K))
    (hT : ∀ u w, T (tv u w) = tv (x u) w - tv u (y w))
    {ι κ : Type} [Fintype ι] [Fintype κ] (v : ι → α → K) (l : ι → ℕ) (w : κ → β → K) (l' : κ → ℕ)
    (h1 : ∀ i, (x ^ l i) (v i) = 0) (h2 : Submodule.span K (chain x v l) = ⊤)
    (h1' : ∀ i, (y ^ l' i) (w i) = 0) (h2' : Submodule.span K (chain y w l') = ⊤) (t : ℕ) :
    finrank K (LinearMap.range (T ^ t)) + ∑ i, ∑ j, cgf t (l i) (l' j) ≤ ∑ i, ∑ j, l i * l' j := by
  classical
  let s : Finset (Σ _ : ι × κ, ℕ) := Finset.univ.sigma fun p => Finset.range (l p.1 + l' p.2)
  let S : (Σ _ : ι × κ, ℕ) → Submodule K (α × β → K) := fun p => ss x y (v p.1.1) (w p.1.2) (l p.1.1) (l' p.1.2) p.2
  have hZ : s.sup S = ⊤ := by
    refine eq_top_of_tensorVec_mem _ _ _ h2 h2' ?_
    rintro _ ⟨i, k, hk, rfl⟩ _ ⟨j, q, hq, rfl⟩
    refine (Finset.le_sup (f := S) (b := ⟨(i, j), k + q⟩) ?_) (ee_mem_ss (h1 i) (h1' j) k q)
    simp only [s, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_range]
    omega
  have hR : LinearMap.range (T ^ t) ≤ s.sup fun p => (S p).map (T ^ t) := by
    rw [LinearMap.range_eq_map, ← hZ]
    refine Submodule.map_le_iff_le_comap.2 (Finset.sup_le fun p hp => ?_)
    exact Submodule.map_le_iff_le_comap.1 (Finset.le_sup (f := fun p => (S p).map (T ^ t)) hp)
  have hb : finrank K (LinearMap.range (T ^ t)) ≤ ∑ p ∈ s, finrank K ((S p).map (T ^ t)) :=
    (Submodule.finrank_mono hR).trans (finrank_sup_bound s _)
  have hm : ∀ p, finrank K ((S p).map (T ^ t)) ≤
      min (hh (l p.1.1) (l' p.1.2) p.2) (hh (l p.1.1) (l' p.1.2) (p.2 + t)) := by
    intro p
    refine le_min ?_ ?_
    · exact (Submodule.finrank_map_le _ _).trans (finrank_ss_le_hh _)
    · exact (Submodule.finrank_mono (map_pow_tensorChainSpan_le hT (h1 _) (h1' _) t p.2)).trans (finrank_ss_le_hh _)
  have hc : finrank K (LinearMap.range (T ^ t)) ≤ ∑ i, ∑ j, ∑ d ∈ Finset.range (l i + l' j),
      min (hh (l i) (l' j) d) (hh (l i) (l' j) (d + t)) := by
    refine hb.trans ((Finset.sum_le_sum fun p _ => hm p).trans (le_of_eq ?_))
    rw [Finset.sum_sigma, Fintype.sum_prod_type]
  refine (Nat.add_le_add_right hc _).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have := cgf_add_sum_min_hh_le_mul t (l i) (l' j)
  omega

theorem kronecker_mulVec_tensorVec (P : Matrix α α K) (Q : Matrix β β K) (u : α → K) (w : β → K) :
    (P ⊗ₖ Q) *ᵥ tv u w = tv (P *ᵥ u) (Q *ᵥ w) := by
  ext ⟨i, j⟩
  simp only [tv, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end CMBaseChange.ck

namespace CMBaseChange
open CMBaseChange.ck

theorem clebschGordan_kernel : CgKer := by
  intro K _ n m A B b b' hA hB hb hb' _ _ hrA hrB t
  obtain ⟨N, hN⟩ := hB
  obtain ⟨M, hM⟩ := hA
  obtain ⟨C, hBC, hCB⟩ : ∃ C, B * C = 1 ∧ C * B = 1 := by
    have h : IsUnit B := by simpa using IsNilpotent.isUnit_one_add (⟨N, hN⟩ : IsNilpotent (B - 1))
    obtain ⟨u, rfl⟩ := h
    exact ⟨↑u⁻¹, u.mul_inv, u.inv_mul⟩
  have hCz : C - 1 = (-C) * (B - 1) := by
    rw [neg_mul, mul_sub, hCB, mul_one]
    abel
  have hcomm : Commute (-C) (B - 1) := by
    show (-C) * (B - 1) = (B - 1) * (-C)
    simp only [mul_sub, sub_mul, mul_neg, neg_mul, hCB, hBC, one_mul, mul_one]
    abel
  have hpow : ∀ j, (C - 1) ^ j = (-C) ^ j * (B - 1) ^ j := fun j => by rw [hCz, hcomm.mul_pow]
  let x : End K (Fin n → K) := Matrix.toLin' (A - 1)
  let y : End K (Fin m → K) := Matrix.toLin' (C - 1)
  let Tm : Matrix (Fin n × Fin m) (Fin n × Fin m) K := A ⊗ₖ (1 : Matrix (Fin m) (Fin m) K) - (1 : Matrix (Fin n) (Fin n) K) ⊗ₖ C
  let T : End K (Fin n × Fin m → K) := Matrix.toLin' Tm
  have hxN : IsNilpotent x := ⟨M, by simp only [x]; rw [← Matrix.toLin'_pow, hM]; simp⟩
  have hyN : IsNilpotent y := ⟨N, by simp only [y]; rw [← Matrix.toLin'_pow, hpow, hN]; simp⟩
  obtain ⟨ι, _, v, l, h1, h2, h3⟩ := exists_jordan_chains x hxN
  obtain ⟨κ, _, w, l', h1', h2', h3'⟩ := exists_jordan_chains y hyN
  have hT : ∀ u w, T (tv u w) = tv (x u) w - tv u (y w) := by
    intro u w
    simp only [T, Tm, x, y, Matrix.toLin'_apply, Matrix.sub_mulVec, kronecker_mulVec_tensorVec, Matrix.one_mulVec]
    ext p
    simp only [tv, Pi.sub_apply]
    ring
  have hrk := finrank_range_pow_add_clebschGordan_le x y T hT v l w l' h1 h2 h1' h2' t
  have hxr : ∀ j, finrank K (LinearMap.range (x ^ j)) = ((A - 1) ^ j).rank := by
    intro j
    simp only [x]
    rw [← Matrix.toLin'_pow]
    rfl
  have hyr : ∀ j, finrank K (LinearMap.range (y ^ j)) ≤ ((B - 1) ^ j).rank := by
    intro j
    simp only [y]
    rw [← Matrix.toLin'_pow, hpow]
    exact Matrix.rank_mul_le_right _ _
  have hTr : finrank K (LinearMap.range (T ^ t)) = (Tm ^ t).rank := by
    simp only [T]
    rw [← Matrix.toLin'_pow]
    rfl
  have hF := clebschGordanCount_le_sum_sum l l' n m t b b' hb hb'
    (fun j hj => by
      have e1 := finrank_le_sum_min_add_finrank_range_pow x v l h2 j
      have e2 := hrA j hj
      rw [hxr] at e1
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at e1
      omega)
    (fun j hj => by
      have e1 := finrank_le_sum_min_add_finrank_range_pow y w l' h2' j
      have e2 := hrB j hj
      have e3 := hyr j
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at e1
      omega)
  let E : Matrix (Fin n × Fin m) (Fin n × Fin m) K := (1 : Matrix (Fin n) (Fin n) K) ⊗ₖ B
  have hfac : A ⊗ₖ B - 1 = E * Tm := by
    simp only [E, Tm, mul_sub, ← Matrix.mul_kronecker_mul, one_mul, mul_one, hBC, Matrix.one_kronecker_one]
  have hcm : Commute E Tm := by
    show E * Tm = Tm * E
    simp only [E, Tm, mul_sub, sub_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, hBC, hCB]
  have hle : ((A ⊗ₖ B - 1) ^ t).rank ≤ (Tm ^ t).rank := by
    rw [hfac, hcm.mul_pow]
    exact Matrix.rank_mul_le_right _ _
  have hs : ∑ i, ∑ j, l i * l' j ≤ n * m := by
    rw [← Finset.sum_mul_sum]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h3 h3'
    exact Nat.mul_le_mul h3 h3'
  omega

end CMBaseChange
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicTensorProduct
def e2 (t : Multiset ℂ) : Multiset ℂ := (t.powersetCard 2).map Multiset.prod
theorem asaiPolynomial_def (t : Multiset ℂ) : asP t = eulerPolynomial₂ t * expand ℂ 2 (eulerPolynomial₂ (e2 t)) := rfl
theorem e2_zero : e2 0 = 0 := by
  rw [e2, Multiset.powersetCard_zero_right]; rfl
theorem e2_cons (a : ℂ) (t : Multiset ℂ) : e2 (a ::ₘ t) = e2 t + t.map (a * ·) := by
  have h : Multiset.powersetCard 2 (a ::ₘ t) = Multiset.powersetCard 2 t + (Multiset.powersetCard 1 t).map (Multiset.cons a) :=
    Multiset.powersetCard_cons 1 a t
  rw [e2, h, Multiset.map_add, Multiset.powersetCard_one, Multiset.map_map, Multiset.map_map]
  simp [e2, Function.comp_def]
theorem tens_cons (a : ℂ) (s t : Multiset ℂ) : tens (a ::ₘ s) t = t.map (a * ·) + tens s t := by simp [tens]
theorem tens_zero (t : Multiset ℂ) : tens 0 t = 0 := by simp [tens]
theorem tens_add (s s' t : Multiset ℂ) : tens (s + s') t = tens s t + tens s' t := by simp [tens]
theorem tens_add_r (s t t' : Multiset ℂ) : tens s (t + t') = tens s t + tens s t' := by
  induction s using Multiset.induction_on with
  | empty => simp [tens]
  | cons a s ih =>
    rw [tens_cons, tens_cons, tens_cons, ih, Multiset.map_add]
    abel
theorem e2_add (s t : Multiset ℂ) : e2 (s + t) = e2 s + e2 t + tens s t := by
  induction s using Multiset.induction_on with
  | empty => simp [e2_zero, tens_zero]
  | cons a s ih =>
    rw [Multiset.cons_add, e2_cons, ih, e2_cons, tens_cons, Multiset.map_add]
    abel
theorem eulerPolynomial_add_eq_mul (s t : Multiset ℂ) : eulerPolynomial₂ (s + t) = eulerPolynomial₂ s * eulerPolynomial₂ t := by
  simp [eulerPolynomial₂, Multiset.map_add, Multiset.prod_add]
theorem asaiPolynomial_add (s t : Multiset ℂ) : asP (s + t) = asP s * asP t * expand ℂ 2 (eulerPolynomial₂ (tens s t)) := by
  simp only [asaiPolynomial_def, e2_add, eulerPolynomial_add_eq_mul, map_mul]
  ring
theorem eval_eulerPolynomial_map_mul (c x : ℂ) (t : Multiset ℂ) : (eulerPolynomial₂ (t.map (c * ·))).eval x = (eulerPolynomial₂ t).eval (c * x) := by
  rw [eval_eulerPolynomial_eq_prod, eval_eulerPolynomial_eq_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp]
  ring_nf
theorem e2_map (c : ℂ) (t : Multiset ℂ) : e2 (t.map (c * ·)) = (e2 t).map (c ^ 2 * ·) := by
  induction t using Multiset.induction_on with
  | empty => simp [e2_zero]
  | cons a t ih =>
    rw [Multiset.map_cons, e2_cons, ih, e2_cons, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun b _ => ?_
    simp only [Function.comp]
    ring
theorem eval_asaiPolynomial_map_mul (c x : ℂ) (t : Multiset ℂ) : (asP (t.map (c * ·))).eval x = (asP t).eval (c * x) := by
  simp only [asaiPolynomial_def, eval_mul, expand_eval, e2_map, eval_eulerPolynomial_map_mul]
  rw [mul_pow]
theorem powerSum_sq_eq_exteriorSquare (t : Multiset ℂ) (m : ℕ) : pw t m ^ 2 = pw t (2 * m) + 2 * pw (e2 t) m := by
  induction t using Multiset.induction_on with
  | empty => simp [pw, e2_zero]; 
  | cons a t ih =>
    rw [e2_cons, powerSum_add₃, powerSum_cons₂, powerSum_cons₂, powerSum_map_mul, add_sq, ih]
    ring
theorem eulerPolynomial_log (T : Multiset ℂ) (x : ℂ) (h : ∀ a ∈ T, ‖a * x‖ < 1) :
    ∃ ρ : ℂ, HasSum (fun m : ℕ => pw T (m + 1) * x ^ (m + 1) / ((m : ℂ) + 1)) ρ ∧ ((eulerPolynomial₂ T).eval x)⁻¹ = Complex.exp ρ := by
  have hm : ∀ w ∈ T.map (x * ·), ‖w‖ < 1 := fun w hw => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hw
    rw [mul_comm]; exact h a ha
  obtain ⟨h1, h2⟩ := hasSum_log _ hm
  refine ⟨(Multiset.map (fun w => -Complex.log (1 - w)) (Multiset.map (fun y => x * y) T)).sum, ?_, ?_⟩
  · convert h1 using 2 with m
    rw [powerSum_map_mul]; ring
  · rw [← h2, eval_eulerPolynomial_eq_prod, Multiset.map_map, ← Multiset.prod_map_inv]
    congr 2
    funext a
    simp [mul_comm]
def cA (U : Multiset ℂ) (n : ℕ) : ℂ := if Even n then pw U (n / 2) ^ 2 else pw U n
theorem asaiPolynomial_log (U : Multiset ℂ) (x : ℂ) (h : ∀ a ∈ U, ‖a * x‖ < 1) :
    ∃ ρ : ℂ, HasSum (fun m : ℕ => cA U (m + 1) * x ^ (m + 1) / ((m : ℂ) + 1)) ρ ∧ ((asP U).eval x)⁻¹ = Complex.exp ρ := by
  have h2 : ∀ a ∈ e2 U, ‖a * x ^ 2‖ < 1 := fun a ha => by
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨hle, hc⟩ := Multiset.mem_powersetCard.1 hs
    obtain ⟨b, c, rfl⟩ := Multiset.card_eq_two.1 hc
    have hb : b ∈ U := Multiset.mem_of_le hle (by simp)
    have hc' : c ∈ U := Multiset.mem_of_le hle (by simp)
    have e : ‖({b, c} : Multiset ℂ).prod * x ^ 2‖ = ‖b * x‖ * ‖c * x‖ := by
      simp [norm_pow]; ring
    rw [e]
    have p1 := h b hb
    have p2 := h c hc'
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) p1 p2.le
  obtain ⟨ρ₁, s1, e1⟩ := eulerPolynomial_log U x h
  obtain ⟨ρ₂, s2, e2'⟩ := eulerPolynomial_log (e2 U) (x ^ 2) h2
  refine ⟨ρ₁ + ρ₂, ?_, ?_⟩
  · let f : ℕ → ℂ := fun n => if Even n then 0 else 2 * pw (e2 U) ((n + 1) / 2) * x ^ (n + 1) / ((n : ℂ) + 1)
    have g : Function.Injective fun j : ℕ => 2 * j + 1 := fun a b e => by simpa using e
    have s3 : HasSum f ρ₂ := by
      refine (g.hasSum_iff ?_).1 ?_
      · intro n hn
        have : Even n := by
          by_contra c
          obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.1 c
          exact hn ⟨j, rfl⟩
        simp [f, this]
      · convert s2 using 2 with j
        have a1 : ¬ Even (2 * j + 1) := by simp [parity_simps]
        have a2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
        have a3 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
        have a4 : (((2 * j + 1 : ℕ) : ℂ) + 1) = 2 * ((j : ℂ) + 1) := by push_cast; ring
        have a5 : x ^ (2 * j + 1 + 1) = (x ^ 2) ^ (j + 1) := by rw [← pow_mul]; congr 1
        simp only [f, Function.comp, a1, if_false, a2]
        rw [a4, a5]
        field_simp
    convert s1.add s3 using 2 with n
    rcases Nat.even_or_odd n with e | o
    · have a1 : ¬ Even (n + 1) := by simpa [parity_simps] using e
      simp [cA, f, e, a1]
    · obtain ⟨j, rfl⟩ := o
      have a1 : Even (2 * j + 1 + 1) := ⟨j + 1, by ring⟩
      have a2 : ¬ Even (2 * j + 1) := by simp [parity_simps]
      have a3 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have a4 : (2 * j + 1 + 1) = 2 * (j + 1) := by ring
      simp only [cA, f, a1, a2, if_true, if_false, a3]
      rw [powerSum_sq_eq_exteriorSquare, a4]
      ring
  · rw [asaiPolynomial_def, eval_mul, expand_eval, mul_inv, e1, e2', Complex.exp_add]
end CMBaseChange
end
end
