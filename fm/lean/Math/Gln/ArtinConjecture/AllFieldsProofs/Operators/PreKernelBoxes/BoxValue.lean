import Gln.ArtinConjecture.AllFields.EveryField.Operators.SemilocalMeasure
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cocycle
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelBoxes.LimitUniqueness
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelBoxes.IntegralAdditivity
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelLift.PlacesAboveP
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelBoxes.Atoms
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelBoxes.Boxes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFieldsProofs.TestSetAtoms
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)}
  [Fact (7 ≤ p)] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  [CommRing A] [Algebra Λ A] {𝔰 : Stage Q K F} (τ : 𝔰.Twist Λ A)

theorem isCc_ind {G : Type} [TopologicalSpace G] [T2Space G] {U : Set G} (hU : ArtinAllFields.Kron.IsTest .univ U) :
    ArtinSoluble.L.Loc.IsCc (U.indicator fun _ => (1 : A)) := by
  have hcl : IsClopen U := ⟨hU.compact.isClosed, hU.isOpen⟩
  refine ⟨?_, HasCompactSupport.intro hU.compact fun x hx => Set.indicator_of_notMem hx _⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  by_cases hx : x ∈ U
  · exact ⟨U, hU.isOpen, hx, fun y hy => by simp [hx, hy]⟩
  · exact ⟨Uᶜ, hcl.isClosed.isOpen_compl, hx, fun y hy => by simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]⟩

abbrev chi (v : P) : (𝒦 v)ˣ →* Aˣ := τ.ψ.comp (𝔰.X.inc v).toMonoidHom

theorem chi_unit (v : P) (u : (𝒦 v)ˣ) (hu : ‖(u : 𝒦 v)‖ = 1) : chi τ v u = (τ.𝔟 v).char u := τ.unit v u hu

variable (N : ℕ) [NeZero N]

def fam (t : List (MatrixSiteVertex k K N)) (Y : Set (Mat K N N)) (U : ∀ v, Set (GL (Fin N) (𝒦 v))) : Pole p (Idx F N) → A :=
  fun α => algebraMap _ Λ (𝔰.J N t Y α) • ∏ v, (τ.𝔟 v).mu (F v) τ.s (τ.ψ ∘ 𝔰.X.inc v) ((U v).indicator fun _ => (1 : A)) (poleAt v α)

def bv (t : List (MatrixSiteVertex k K N)) (Y : Set (Mat K N N)) (U : ∀ v, Set (GL (Fin N) (𝒦 v))) : A :=
  Classical.epsilon (FSum Λ (fam τ N t Y U))

theorem formalSum_fam_boxValue (t : List (MatrixSiteVertex k K N)) (Y : Set (Mat K N N)) {U : ∀ v, Set (GL (Fin N) (𝒦 v))}
    (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v)) : FSum Λ (fam τ N t Y U) (bv τ N t Y U) :=
  Classical.epsilon_spec (existsUnique_familySum_semilocal τ.𝔟 τ.s (χ := chi τ) (chi_unit τ) (𝔰.J N t Y) (fun v => isCc_ind (hU v))).exists

theorem boxValue_eq_of_formalSum {t : List (MatrixSiteVertex k K N)} {Y : Set (Mat K N N)} {U : ∀ v, Set (GL (Fin N) (𝒦 v))}
    (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v)) {y : A} (h : FSum Λ (fam τ N t Y U) y) : bv τ N t Y U = y :=
  formalSum_unique (formalSum_fam_boxValue τ N t Y hU) h

theorem boxValue_union (t : List (MatrixSiteVertex k K N)) {Y Y' : Set (Mat K N N)} (hY : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) Y)
    (hY' : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) Y') (d : Disjoint Y Y') {U : ∀ v, Set (GL (Fin N) (𝒦 v))}
    (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v)) : bv τ N t (Y ∪ Y') U = bv τ N t Y U + bv τ N t Y' U := by
  refine boxValue_eq_of_formalSum τ N hU ?_
  have e : fam τ N t (Y ∪ Y') U = fam τ N t Y U + fam τ N t Y' U := by
    ext α
    simp only [fam, Pi.add_apply, (𝔰.isJ N).dist t Y Y' hY hY' d, map_add, add_smul]
  rw [e]
  exact formalSum_add (formalSum_fam_boxValue τ N t Y hU) (formalSum_fam_boxValue τ N t Y' hU)

theorem boxValue_update_union (t : List (MatrixSiteVertex k K N)) (Y : Set (Mat K N N)) {U : ∀ v, Set (GL (Fin N) (𝒦 v))} (w : P)
    {V V' : Set (GL (Fin N) (𝒦 w))} (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v)) (hV : ArtinAllFields.Kron.IsTest .univ V)
    (hV' : ArtinAllFields.Kron.IsTest .univ V') (d : Disjoint V V') :
    bv τ N t Y (Function.update U w (V ∪ V')) = bv τ N t Y (Function.update U w V) + bv τ N t Y (Function.update U w V') := by
  have hUV : ∀ W : Set (GL (Fin N) (𝒦 w)), ArtinAllFields.Kron.IsTest .univ W → ∀ v, ArtinAllFields.Kron.IsTest .univ (Function.update U w W v) :=
    fun W hW v => by
      by_cases hv : v = w
      · subst hv; simpa using hW
      · simpa [Function.update_of_ne hv] using hU v
  have hVV' : ArtinAllFields.Kron.IsTest .univ (V ∪ V') := ⟨hV.compact.union hV'.compact, hV.isOpen.union hV'.isOpen, Set.subset_univ _⟩
  refine boxValue_eq_of_formalSum τ N (hUV _ hVV') ?_
  have e : fam τ N t Y (Function.update U w (V ∪ V')) = fam τ N t Y (Function.update U w V) + fam τ N t Y (Function.update U w V') := by
    ext α
    simp only [fam, Pi.add_apply, ← smul_add]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w), ← Finset.mul_prod_erase _ _ (Finset.mem_univ w),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    have hrest : ∀ W : Set (GL (Fin N) (𝒦 w)), ∏ v ∈ Finset.univ.erase w,
        (τ.𝔟 v).mu (F v) τ.s (τ.ψ ∘ 𝔰.X.inc v) ((Function.update U w W v).indicator fun _ => (1 : A)) (poleAt v α) =
        ∏ v ∈ Finset.univ.erase w, (τ.𝔟 v).mu (F v) τ.s (τ.ψ ∘ 𝔰.X.inc v) ((U v).indicator fun _ => (1 : A)) (poleAt v α) :=
      fun W => Finset.prod_congr rfl fun v hv => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
    rw [hrest, hrest, hrest, ← add_mul]
    congr 1
    simp only [Function.update_self]
    exact mu_indicator_union (τ.𝔟 w) (F w) τ.s (chi τ w) (chi_unit τ w) hV hV' d _
  rw [e]
  exact formalSum_add (formalSum_fam_boxValue τ N t Y (hUV _ hV)) (formalSum_fam_boxValue τ N t Y (hUV _ hV'))

theorem boxValue_eq_zero_of_no_point_one_above_p (t : List (MatrixSiteVertex k K N)) {Y : Set (Mat K N N)} (hY : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) Y)
    (h : ∀ y ∈ Y, idem (wild p K) • (y - 1) ≠ 0) {U : ∀ v, Set (GL (Fin N) (𝒦 v))}
    (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v)) : bv τ N t Y U = 0 := by
  have hJ : 𝔰.J N t Y = 0 := (𝔰.isJ N).supp t Y hY fun y hy => h y hy.1
  refine boxValue_eq_of_formalSum τ N hU ?_
  convert (formalSum_zero (Λ := Λ) (M := A) (ι := Pole p (Idx F N))) using 1
  ext α
  simp [fam, hJ]

theorem boxValue_biUnion (t : List (MatrixSiteVertex k K N)) {ι : Type} (s : Finset ι) (Y : ι → Set (Mat K N N))
    (hY : ∀ i ∈ s, ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) (Y i)) (hd : (s : Set ι).PairwiseDisjoint Y)
    {U : ∀ v, Set (GL (Fin N) (𝒦 v))} (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v)) :
    bv τ N t (⋃ i ∈ s, Y i) U = ∑ i ∈ s, bv τ N t (Y i) U := by
  have hm : ArtinAllFields.Kron.IsDist (dom p 𝔰.j K N) fun Z => bv τ N t Z U := fun Z Z' hZ hZ' d => boxValue_union τ N t hZ hZ' d hU
  exact isDist_biUnion hm s Y hY hd

theorem boxValue_update_biUnion (t : List (MatrixSiteVertex k K N)) (Y : Set (Mat K N N)) {U : ∀ v, Set (GL (Fin N) (𝒦 v))}
    (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v)) (w : P) {ι : Type} (s : Finset ι) (V : ι → Set (GL (Fin N) (𝒦 w)))
    (hV : ∀ i ∈ s, ArtinAllFields.Kron.IsTest .univ (V i)) (hd : (s : Set ι).PairwiseDisjoint V) :
    bv τ N t Y (Function.update U w (⋃ i ∈ s, V i)) = ∑ i ∈ s, bv τ N t Y (Function.update U w (V i)) := by
  have hm : ArtinAllFields.Kron.IsDist (Set.univ : Set (GL (Fin N) (𝒦 w))) fun Z => bv τ N t Y (Function.update U w Z) :=
    fun Z Z' hZ hZ' d => boxValue_update_union τ N t Y w hU hZ hZ' d
  exact isDist_biUnion hm s V hV hd

theorem boxValue_eq_zero_of_factor_empty (t : List (MatrixSiteVertex k K N)) (Y : Set (Mat K N N)) {U : ∀ v, Set (GL (Fin N) (𝒦 v))} (w : P) (hw : U w = ∅)
    (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v)) : bv τ N t Y U = 0 := by
  refine boxValue_eq_of_formalSum τ N hU ?_
  convert (formalSum_zero (Λ := Λ) (M := A) (ι := Pole p (Idx F N))) using 1
  ext α
  simp only [fam]
  rw [Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hw]; exact mu_empty (τ.𝔟 w) (F w) τ.s _ _), smul_zero]

theorem boxValue_eq_sum_piFinset (t : List (MatrixSiteVertex k K N)) (Y : Set (Mat K N N)) {J : Type} (s : P → Finset J)
    (B : ∀ v, J → Set (GL (Fin N) (𝒦 v))) (hB : ∀ v, ∀ j ∈ s v, ArtinAllFields.Kron.IsTest .univ (B v j))
    (hd : ∀ v, (s v : Set J).PairwiseDisjoint (B v)) :
    bv τ N t Y (fun v => ⋃ j ∈ s v, B v j) = ∑ ρ ∈ Fintype.piFinset s, bv τ N t Y (fun v => B v (ρ v)) := by
  have hUt : ∀ v, ArtinAllFields.Kron.IsTest .univ (⋃ j ∈ s v, B v j) := fun v =>
    ⟨(s v).isCompact_biUnion fun j hj => (hB v j hj).compact, isOpen_biUnion fun j hj => (hB v j hj).isOpen,
      Set.subset_univ _⟩
  have hρ : ∀ ρ ∈ Fintype.piFinset s, ∀ v, ArtinAllFields.Kron.IsTest .univ (B v (ρ v)) := fun ρ hρ v =>
    hB v (ρ v) (Fintype.mem_piFinset.1 hρ v)
  refine boxValue_eq_of_formalSum τ N hUt ?_
  have hmu : ∀ v (α : Pole p (Idx F N)), (τ.𝔟 v).mu (F v) τ.s (τ.ψ ∘ 𝔰.X.inc v) ((⋃ j ∈ s v, B v j).indicator fun _ => (1 : A)) (poleAt v α) =
      ∑ j ∈ s v, (τ.𝔟 v).mu (F v) τ.s (τ.ψ ∘ 𝔰.X.inc v) ((B v j).indicator fun _ => (1 : A)) (poleAt v α) := fun v α => by
    have hm : ArtinAllFields.Kron.IsDist (Set.univ : Set (GL (Fin N) (𝒦 v)))
        fun W => (τ.𝔟 v).mu (F v) τ.s (chi τ v) (W.indicator fun _ => (1 : A)) (poleAt v α) :=
      fun W W' hW hW' d => mu_indicator_union (τ.𝔟 v) (F v) τ.s (chi τ v) (chi_unit τ v) hW hW' d _
    exact isDist_biUnion hm (s v) (B v) (hB v) (hd v)
  have e : fam τ N t Y (fun v => ⋃ j ∈ s v, B v j) = fun α => ∑ ρ ∈ Fintype.piFinset s, fam τ N t Y (fun v => B v (ρ v)) α := by
    ext α
    simp only [fam]
    rw [← Finset.smul_sum]
    congr 1
    simp only [hmu]
    exact Finset.prod_univ_sum s fun v j => (τ.𝔟 v).mu (F v) τ.s (τ.ψ ∘ 𝔰.X.inc v) ((B v j).indicator fun _ => (1 : A)) (poleAt v α)
  rw [e]
  exact formalSum_finset_sum _ fun ρ hρ' => formalSum_fam_boxValue τ N t Y (hρ ρ hρ')

theorem proj_eq_self {y : Mat K N N} (h : idem (wild p K) • (y - 1) = 0) : idem (wild p K)ᶜ • (y - 1) + 1 = y := by
  have e : y - 1 = idem (wild p K) • (y - 1) + idem (wild p K)ᶜ • (y - 1) := by
    rw [← add_smul, idem_add_compl, one_smul]
  rw [h, zero_add] at e
  rw [← e, sub_add_cancel]

theorem boxValue_eq_inter_left_of_box_subset (t : List (MatrixSiteVertex k K N)) {Y Y' : Set (Mat K N N)} {U U' : ∀ v, Set (GL (Fin N) (𝒦 v))}
    (hY : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) Y) (hY' : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) Y') (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v))
    (hsub : 𝔰.box Y U ⊆ 𝔰.box Y' U') : bv τ N t Y U = bv τ N t (Y ∩ Y') U := by
  have hd : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) (Y \ Y') :=
    ⟨hY.compact.diff hY'.isOpen, hY.isOpen.inter hY'.compact.isClosed.isOpen_compl, Set.sdiff_subset.trans hY.sub⟩
  have hi : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) (Y ∩ Y') :=
    ⟨hY.compact.inter_right hY'.compact.isClosed, hY.isOpen.inter hY'.isOpen, Set.inter_subset_left.trans hY.sub⟩
  have e : Y = (Y ∩ Y') ∪ (Y \ Y') := (Set.inter_union_sdiff Y Y').symm
  conv_lhs => rw [e]
  rw [boxValue_union τ N t hi hd (Set.disjoint_left.2 fun z h h' => h'.2 h.2) hU]
  by_cases hne : ∃ w, U w = ∅
  · obtain ⟨w, hw⟩ := hne
    rw [boxValue_eq_zero_of_factor_empty τ N t _ w hw hU, boxValue_eq_zero_of_factor_empty τ N t _ w hw hU, add_zero]
  simp only [not_exists, ← Ne.eq_def, ← Set.nonempty_iff_ne_empty] at hne
  have hz : ∀ z ∈ Y \ Y', idem (wild p K) • (z - 1) ≠ 0 := by
    intro z hz h0
    choose g hg using hne
    obtain ⟨y, hyW, hyv⟩ := ArtinAllFieldsProofs.BoxDecompositionLift.exists_realize 𝔰.X z (fun v => (g v).val)
    have hproj : idem (wild p K)ᶜ • (y - 1) + 1 = z := by
      rw [smul_sub, hyW, ← smul_sub]; exact proj_eq_self N h0
    have hyB : y ∈ 𝔰.box Y U := ⟨by rw [hproj]; exact hz.1, fun v => ⟨g v, hg v, hyv v⟩⟩
    have := (hsub hyB).1
    rw [hproj] at this
    exact hz.2 this
  rw [boxValue_eq_zero_of_no_point_one_above_p τ N t hd hz hU, add_zero]

theorem boxValue_eq_zero_of_box_empty (t : List (MatrixSiteVertex k K N)) {Y : Set (Mat K N N)} {U : ∀ v, Set (GL (Fin N) (𝒦 v))}
    (hY : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) Y) (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v)) (h : 𝔰.box Y U = ∅) :
    bv τ N t Y U = 0 := by
  by_cases hne : ∃ w, U w = ∅
  · obtain ⟨w, hw⟩ := hne
    exact boxValue_eq_zero_of_factor_empty τ N t _ w hw hU
  simp only [not_exists, ← Ne.eq_def, ← Set.nonempty_iff_ne_empty] at hne
  refine boxValue_eq_zero_of_no_point_one_above_p τ N t hY (fun z hz h0 => ?_) hU
  choose g hg using hne
  obtain ⟨y, hyW, hyv⟩ := ArtinAllFieldsProofs.BoxDecompositionLift.exists_realize 𝔰.X z (fun v => (g v).val)
  have hproj : idem (wild p K)ᶜ • (y - 1) + 1 = z := by
    rw [smul_sub, hyW, ← smul_sub]; exact proj_eq_self N h0
  have hyB : y ∈ 𝔰.box Y U := ⟨by rw [hproj]; exact hz, fun v => ⟨g v, hg v, hyv v⟩⟩
  rw [h] at hyB
  exact hyB

theorem boxValue_eq_update_inter (t : List (MatrixSiteVertex k K N)) {Y Y' : Set (Mat K N N)} {U U' : ∀ v, Set (GL (Fin N) (𝒦 v))}
    (hY : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) Y) (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v)) (hU' : ∀ v, ArtinAllFields.Kron.IsTest .univ (U' v))
    (hsub : 𝔰.box Y U ⊆ 𝔰.box Y' U') (w : P) : bv τ N t Y U = bv τ N t Y (Function.update U w (U w ∩ U' w)) := by
  have ti : ArtinAllFields.Kron.IsTest .univ (U w ∩ U' w) :=
    ⟨(hU w).compact.inter_right (hU' w).compact.isClosed, (hU w).isOpen.inter (hU' w).isOpen, Set.subset_univ _⟩
  have td : ArtinAllFields.Kron.IsTest .univ (U w \ U' w) :=
    ⟨(hU w).compact.diff (hU' w).isOpen, (hU w).isOpen.inter (hU' w).compact.isClosed.isOpen_compl, Set.subset_univ _⟩
  have hUV : ∀ W : Set (GL (Fin N) (𝒦 w)), ArtinAllFields.Kron.IsTest .univ W → ∀ v, ArtinAllFields.Kron.IsTest .univ (Function.update U w W v) :=
    fun W hW v => by
      by_cases hv : v = w
      · subst hv; simpa using hW
      · simpa [Function.update_of_ne hv] using hU v
  have e : U = Function.update U w ((U w ∩ U' w) ∪ (U w \ U' w)) := by
    rw [Set.inter_union_sdiff, Function.update_eq_self]
  conv_lhs => rw [e]
  rw [boxValue_update_union τ N t Y w hU ti td (Set.disjoint_left.2 fun g h h' => h'.2 h.2)]
  rw [boxValue_eq_zero_of_box_empty τ N t hY (hUV _ td) ?_, add_zero]
  refine Set.eq_empty_of_forall_notMem fun y hy => ?_
  have hyU : y ∈ 𝔰.box Y U := ⟨hy.1, fun v => by
    obtain ⟨g, hg, e'⟩ := hy.2 v
    by_cases hv : v = w
    · subst hv; simp only [Function.update_self] at hg; exact ⟨g, hg.1, e'⟩
    · exact ⟨g, by simpa [Function.update_of_ne hv] using hg, e'⟩⟩
  obtain ⟨g', hg', e''⟩ := (hsub hyU).2 w
  obtain ⟨g, hg, e'⟩ := hy.2 w
  simp only [Function.update_self] at hg
  have : g = g' := Units.ext (e'.symm.trans e'')
  exact hg.2 (this ▸ hg')

theorem isTest_inter_univ {G : Type} [TopologicalSpace G] [T2Space G] {V V' : Set G} (h : ArtinAllFields.Kron.IsTest .univ V)
    (h' : ArtinAllFields.Kron.IsTest .univ V') : ArtinAllFields.Kron.IsTest .univ (V ∩ V') :=
  ⟨h.compact.inter_right h'.compact.isClosed, h.isOpen.inter h'.isOpen, Set.subset_univ _⟩

theorem boxValue_eq_inter_forall_of_box_subset (t : List (MatrixSiteVertex k K N)) {Y Y' : Set (Mat K N N)} {U U' : ∀ v, Set (GL (Fin N) (𝒦 v))}
    (hY : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) Y) (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v)) (hU' : ∀ v, ArtinAllFields.Kron.IsTest .univ (U' v))
    (hsub : 𝔰.box Y U ⊆ 𝔰.box Y' U') : bv τ N t Y U = bv τ N t Y (fun v => U v ∩ U' v) := by
  have key : ∀ E : Finset P, bv τ N t Y U = bv τ N t Y (fun v => if v ∈ E then U v ∩ U' v else U v) := by
    intro E
    induction E using Finset.induction_on with
    | empty => simp
    | insert w E hw ih =>
      rw [ih]
      have hU₁ : ∀ v, ArtinAllFields.Kron.IsTest .univ (if v ∈ E then U v ∩ U' v else U v) := fun v => by
        split_ifs
        · exact isTest_inter_univ (hU v) (hU' v)
        · exact hU v
      have hsub₁ : 𝔰.box Y (fun v => if v ∈ E then U v ∩ U' v else U v) ⊆ 𝔰.box Y' U' :=
        (box_mono 𝔰 le_rfl fun v => by split_ifs <;> simp).trans hsub
      rw [boxValue_eq_update_inter τ N t hY hU₁ hU' hsub₁ w]
      congr 1
      funext v
      by_cases hv : v = w
      · subst hv; simp [hw]
      · simp [hv]
  simpa using key Finset.univ

theorem boxValue_eq_sum_of_disjoint_boxes (t : List (MatrixSiteVertex k K N)) {ι : Type} [Fintype ι] {Y : Set (Mat K N N)} {U : ∀ v, Set (GL (Fin N) (𝒦 v))}
    (Yi : ι → Set (Mat K N N)) (Ui : ι → ∀ v, Set (GL (Fin N) (𝒦 v)))
    (hY : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) Y) (hU : ∀ v, ArtinAllFields.Kron.IsTest .univ (U v))
    (hYi : ∀ i, ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) (Yi i)) (hUi : ∀ i v, ArtinAllFields.Kron.IsTest .univ (Ui i v))
    (hd : Pairwise fun i i' => Disjoint (𝔰.box (Yi i) (Ui i)) (𝔰.box (Yi i') (Ui i')))
    (hcov : (⋃ i, 𝔰.box (Yi i) (Ui i)) = 𝔰.box Y U) :
    bv τ N t Y U = ∑ i, bv τ N t (Yi i) (Ui i) := by
  let At : Finset ι → Set (Mat K N N) := atom Y Yi
  let Bt : ∀ v, Finset ι → Set (GL (Fin N) (𝒦 v)) := fun v => atom (U v) (fun i => Ui i v)
  have hA : ∀ σ, ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) (At σ) := fun σ =>
    isTest_atom hY (fun i => ⟨(hYi i).compact, (hYi i).isOpen⟩) σ
  have hB : ∀ v ρ, ArtinAllFields.Kron.IsTest .univ (Bt v ρ) := fun v ρ =>
    isTest_atom (hU v) (fun i => ⟨(hUi i v).compact, (hUi i v).isOpen⟩) ρ
  let Tv : Finset ι → (P → Finset ι) → A := fun σ ρ => bv τ N t (At σ) (fun v => Bt v (ρ v))
  have hwhole : bv τ N t Y U = ∑ σ ∈ (Finset.univ : Finset (Finset ι)),
      ∑ ρ ∈ Fintype.piFinset (fun _ : P => (Finset.univ : Finset (Finset ι))), Tv σ ρ := by
    have e1 : bv τ N t Y U = ∑ σ ∈ (Finset.univ : Finset (Finset ι)), bv τ N t (At σ) U := by
      conv_lhs => rw [← iUnion_atom Y Yi]
      exact boxValue_biUnion τ N t _ At (fun σ _ => hA σ) (pairwiseDisjoint_atom Y Yi _) hU
    rw [e1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have eU : U = fun v => ⋃ ρ ∈ (Finset.univ : Finset (Finset ι)), Bt v ρ :=
      funext fun v => (iUnion_atom _ _).symm
    conv_lhs => rw [eU]
    exact boxValue_eq_sum_piFinset τ N t (At σ) (fun _ => Finset.univ) Bt (fun v ρ _ => hB v ρ) (fun v => pairwiseDisjoint_atom _ _ _)
  have hsub : ∀ i, 𝔰.box (Yi i) (Ui i) ⊆ 𝔰.box Y U := fun i =>
    hcov ▸ Set.subset_iUnion (fun i => 𝔰.box (Yi i) (Ui i)) i
  have exists_opens_agree_mem : ∀ i, bv τ N t (Yi i) (Ui i) = ∑ σ ∈ Finset.univ.filter (fun σ : Finset ι => i ∈ σ),
      ∑ ρ ∈ Fintype.piFinset (fun _ : P => Finset.univ.filter fun ρ : Finset ι => i ∈ ρ), Tv σ ρ := by
    intro i
    rw [boxValue_eq_inter_left_of_box_subset τ N t (hYi i) hY (hUi i) (hsub i)]
    have hsub' : 𝔰.box (Yi i ∩ Y) (Ui i) ⊆ 𝔰.box Y U :=
      (box_mono 𝔰 Set.inter_subset_left fun v => le_rfl).trans (hsub i)
    have hYY : ArtinAllFields.Kron.IsTest (dom p 𝔰.j K N) (Yi i ∩ Y) :=
      ⟨(hYi i).compact.inter_right hY.compact.isClosed, (hYi i).isOpen.inter hY.isOpen, Set.inter_subset_left.trans (hYi i).sub⟩
    rw [boxValue_eq_inter_forall_of_box_subset τ N t hYY (hUi i) hU hsub']
    have e1 : Yi i ∩ Y = ⋃ σ ∈ Finset.univ.filter (fun σ : Finset ι => i ∈ σ), At σ := by
      rw [Set.inter_comm]; exact (iUnion_atom_filter Y Yi i).symm
    have e2 : (fun v => Ui i v ∩ U v) = fun v => ⋃ ρ ∈ Finset.univ.filter (fun ρ : Finset ι => i ∈ ρ), Bt v ρ :=
      funext fun v => by rw [Set.inter_comm]; exact (iUnion_atom_filter (U v) (fun i => Ui i v) i).symm
    rw [e2, e1, boxValue_biUnion τ N t _ At (fun σ _ => hA σ) (pairwiseDisjoint_atom Y Yi _)
      (fun v => ⟨Finset.isCompact_biUnion _ fun ρ _ => (hB v ρ).compact, isOpen_biUnion fun ρ _ => (hB v ρ).isOpen,
        Set.subset_univ _⟩)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact boxValue_eq_sum_piFinset τ N t (At σ) (fun _ => Finset.univ.filter fun ρ : Finset ι => i ∈ ρ) Bt (fun v ρ _ => hB v ρ)
      (fun v => pairwiseDisjoint_atom _ _ _)
  have hfil : ∀ i, (∑ σ ∈ Finset.univ.filter (fun σ : Finset ι => i ∈ σ),
      ∑ ρ ∈ Fintype.piFinset (fun _ : P => Finset.univ.filter fun ρ : Finset ι => i ∈ ρ), Tv σ ρ) =
      ∑ σ ∈ (Finset.univ : Finset (Finset ι)), ∑ ρ ∈ Fintype.piFinset (fun _ : P => (Finset.univ : Finset (Finset ι))),
        if i ∈ σ ∧ ∀ v, i ∈ ρ v then Tv σ ρ else 0 := by
    intro i
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : i ∈ σ
    · simp only [hσ, if_true, true_and]
      rw [← Finset.sum_filter]
      congr 1
      ext ρ
      simp [Fintype.mem_piFinset]
    · simp [hσ]
  have mem_i : ∀ (σ : Finset ι) (ρ : P → Finset ι) (y : Mat K N N), y ∈ 𝔰.box (At σ) (fun v => Bt v (ρ v)) → ∀ i,
      (y ∈ 𝔰.box (Yi i) (Ui i) ↔ (i ∈ σ ∧ ∀ v, i ∈ ρ v)) := by
    intro σ ρ y hy i
    constructor
    · intro h
      refine ⟨((mem_atom.1 hy.1).2 i).1 h.1, fun v => ?_⟩
      obtain ⟨g', hg', e'⟩ := h.2 v
      obtain ⟨g, hg, e⟩ := hy.2 v
      have : g = g' := Units.ext (e.symm.trans e')
      exact ((mem_atom.1 hg).2 i).1 (this ▸ hg')
    · intro h
      refine ⟨((mem_atom.1 hy.1).2 i).2 h.1, fun v => ?_⟩
      obtain ⟨g, hg, e⟩ := hy.2 v
      exact ⟨g, ((mem_atom.1 hg).2 i).2 (h.2 v), e⟩
  have key : ∀ (σ : Finset ι) (ρ : P → Finset ι), (∑ i, if i ∈ σ ∧ ∀ v, i ∈ ρ v then Tv σ ρ else 0) = Tv σ ρ := by
    intro σ ρ
    by_cases hE : 𝔰.box (At σ) (fun v => Bt v (ρ v)) = ∅
    · have h0 : Tv σ ρ = 0 := boxValue_eq_zero_of_box_empty τ N t (hA σ) (fun v => hB v (ρ v)) hE
      simp [h0]
    · obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hE
      have hyY : y ∈ 𝔰.box Y U := box_mono 𝔰 (atom_subset σ) (fun v => atom_subset (ρ v)) hy
      rw [← hcov] at hyY
      obtain ⟨i0, hi0⟩ := Set.mem_iUnion.1 hyY
      rw [Finset.sum_eq_single i0]
      · rw [if_pos ((mem_i σ ρ y hy i0).1 hi0)]
      · intro i _ hne
        rw [if_neg]
        intro h
        exact Set.disjoint_left.1 (hd hne) ((mem_i σ ρ y hy i).2 h) hi0
      · simp
  rw [hwhole]
  calc (∑ σ ∈ (Finset.univ : Finset (Finset ι)), ∑ ρ ∈ Fintype.piFinset (fun _ : P => (Finset.univ : Finset (Finset ι))), Tv σ ρ)
      = ∑ σ ∈ (Finset.univ : Finset (Finset ι)), ∑ ρ ∈ Fintype.piFinset (fun _ : P => (Finset.univ : Finset (Finset ι))),
          ∑ i, (if i ∈ σ ∧ ∀ v, i ∈ ρ v then Tv σ ρ else 0) :=
        Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => (key σ ρ).symm
    _ = ∑ σ ∈ (Finset.univ : Finset (Finset ι)), ∑ i, ∑ ρ ∈ Fintype.piFinset (fun _ : P => (Finset.univ : Finset (Finset ι))),
          (if i ∈ σ ∧ ∀ v, i ∈ ρ v then Tv σ ρ else 0) :=
        Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    _ = ∑ i, ∑ σ ∈ (Finset.univ : Finset (Finset ι)), ∑ ρ ∈ Fintype.piFinset (fun _ : P => (Finset.univ : Finset (Finset ι))),
          (if i ∈ σ ∧ ∀ v, i ∈ ρ v then Tv σ ρ else 0) := Finset.sum_comm
    _ = ∑ i, bv τ N t (Yi i) (Ui i) := Finset.sum_congr rfl fun i _ => (hfil i).symm.trans (exists_opens_agree_mem i).symm

end ArtinAllFieldsProofs.TestSetAtoms
