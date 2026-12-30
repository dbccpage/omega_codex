import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Defs
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.StarShapedAcyclicity
open ArithmeticGroupCohomology.Top
variable {D : Type} [TopologicalSpace D]

def Good (V C : Set D) : Prop := IsCompact C ∧ C ⊆ V ∧ ∃ (r : ℕ) (φ : D → Fin r → ℝ), Continuous φ ∧
  Set.InjOn φ C ∧ ∃ p ∈ C, ∀ y ∈ C, segment ℝ (φ p) (φ y) ⊆ φ '' C

theorem good_step [LocallyCompactSpace D] {V : Set D} (hV : IsOpen V)
    (hH : ∀ K, IsCompact K → K ⊆ V → StarHull V K) {A : Set D} (hA : IsCompact A) (hAV : A ⊆ V) :
    ∃ C, Good V C ∧ A ⊆ interior C := by
  obtain ⟨K, hK, hAK, hKV⟩ := exists_compact_between hA hV hAV
  obtain ⟨C, hC, hKC, hCV, r, φ, hφ, p, hp, hst⟩ := hH K hK hKV
  exact ⟨C, ⟨hC, hCV, r, φ, hφ.continuous, hφ.injective.injOn, p, hp, hst⟩, hAK.trans (interior_mono hKC)⟩

theorem chain [LocallyCompactSpace D] [SecondCountableTopology D] {V : Set D} (hV : IsOpen V)
    (hH : ∀ K, IsCompact K → K ⊆ V → StarHull V K) :
    ∃ Cs : ℕ → Set D, (∀ n, Good V (Cs n)) ∧ (∀ n, Cs n ⊆ interior (Cs (n + 1))) ∧ ∀ y ∈ V, ∃ n, y ∈ Cs n := by
  have := hV.locallyCompactSpace
  obtain ⟨L, hLc, hLU⟩ := (isSigmaCompact_univ (X := V)).image continuous_subtype_val
  rw [Set.image_univ, Subtype.range_coe] at hLU
  have hLV : ∀ n, L n ⊆ V := fun n => hLU ▸ Set.subset_iUnion L n
  have step := fun A hA hAV => good_step hV hH (A := A) hA hAV
  choose! nx hnx using step
  let Cs : ℕ → Set D := fun n => Nat.rec (nx (L 0)) (fun n C => nx (C ∪ L (n + 1))) n
  have hg : ∀ n, Good V (Cs n) ∧ L n ⊆ interior (Cs n) ∧
      (∀ m, n = m + 1 → Cs m ⊆ interior (Cs n)) := by
    intro n
    induction n with
    | zero => exact ⟨(hnx _ (hLc 0) (hLV 0)).1, (hnx _ (hLc 0) (hLV 0)).2, fun m h => absurd h (by omega)⟩
    | succ n ih =>
      have := hnx (Cs n ∪ L (n + 1)) (ih.1.1.union (hLc _)) (Set.union_subset ih.1.2.1 (hLV _))
      refine ⟨this.1, Set.subset_union_right.trans this.2, fun m hm => ?_⟩
      obtain rfl : m = n := by omega
      exact Set.subset_union_left.trans this.2
  refine ⟨Cs, fun n => (hg n).1, fun n => (hg (n + 1)).2.2 n rfl, fun y hy => ?_⟩
  rw [← hLU] at hy
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
  exact ⟨n, interior_subset ((hg n).2.1 hn)⟩

end ArithmeticGroupCohomology.Top.StarShapedAcyclicity
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.StarShapedAcyclicity
open ArithmeticGroupCohomology.Top
variable {S D Λ : Type} [CommRing Λ]

def cone (a : D) {q : ℕ} (f : AlexanderSpanierCochain₂ S D Λ (q + 1)) : AlexanderSpanierCochain₂ S D Λ q := fun σ x => f σ (Fin.cons a x)

theorem cons_comp_succAbove_succ {n : ℕ} (a : D) (x : Fin (n + 1) → D) (j : Fin (n + 1)) :
    (fun l => (Fin.cons a x : Fin (n + 2) → D) (j.succ.succAbove l)) = Fin.cons a (fun l => x (j.succAbove l)) := by
  funext l
  refine Fin.cases ?_ (fun l => ?_) l
  · simp [Fin.succ_succAbove_zero]
  · simp [Fin.succ_succAbove_succ]

theorem dif_cone (a : D) {q : ℕ} (f : AlexanderSpanierCochain₂ S D Λ (q + 1)) :
    dif q (cone a f) + cone a (dif (q + 1) f) = f := by
  funext σ x
  simp only [Pi.add_apply, dif, LinearMap.coe_mk, AddHom.coe_mk, cone]
  rw [Fin.sum_univ_succ (f := fun i : Fin (q + 3) => (-1 : Λ) ^ (i : ℕ) * f σ fun j => (Fin.cons a x : Fin (q + 3) → D) (i.succAbove j))]
  simp only [cons_comp_succAbove_succ, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, one_mul]
  have h0 : (fun j : Fin (q + 2) => (Fin.cons a x : Fin (q + 3) → D) ((0 : Fin (q + 3)).succAbove j)) = x := by
    funext j; simp
  rw [h0]
  simp only [mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib]
  abel

end ArithmeticGroupCohomology.Top.StarShapedAcyclicity
end
end
section
open Topology Filter Metric
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.SmallZeroCochains
open ArithmeticGroupCohomology.Top

variable {X Y Λ : Type} [CommRing Λ] [MetricSpace X] [MetricSpace Y]

variable (Λ) in
structure UniformCompactCohomology (n : ℕ) (B : Set (Set X)) (ω : AlexanderSpanierCochain₂ Unit X Λ n) : Prop where
  cyc0 : ω ∈ ZuV Λ Set.univ n
  free : ∀ r : Λ, r • ω ∈ BuV Λ Set.univ n → r = 0
  box : ∀ V ∈ B, (∀ q, q ≠ n → ZuV Λ V q ≤ BuV Λ V q) ∧ ∃ ωV ∈ ZuV Λ V n, ωV - ω ∈ BuV Λ Set.univ n ∧
    ∀ c ∈ ZuV Λ V n, ∃ r : Λ, c - r • ωV ∈ BuV Λ V n

theorem UniformCompactCohomology.mono {n : ℕ} {B B' : Set (Set X)} {ω : AlexanderSpanierCochain₂ Unit X Λ n} (h : UniformCompactCohomology Λ n B ω) (hB : B' ⊆ B) :
    UniformCompactCohomology Λ n B' ω := ⟨h.cyc0, h.free, fun V hV => h.box V (hB hV)⟩

def prodOpenIntervals (B : Set (Set X)) : Set (Set (X × ℝ)) :=
  {W | ∃ V ∈ B, ∃ J : Set ℝ, IsOpen J ∧ J.OrdConnected ∧ J.Nonempty ∧ W = V ×ˢ J}

theorem UniformCompactCohomology.step [ProperSpace X] (hA : Alg) {n : ℕ} {B : Set (Set X)} (hB : ∀ V ∈ B, IsOpen V)
    {ω : AlexanderSpanierCochain₂ Unit X Λ n} (h : UniformCompactCohomology Λ n B ω) : UniformCompactCohomology Λ (n + 1) (prodOpenIntervals B) (SuspensionCochain 0 n ω) := by
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · have := suspensionCochain_mem_ZuV (a := 0) hA isOpen_univ isOpen_univ (Set.mem_univ (0 : ℝ)) h.cyc0
    rwa [Set.univ_prod_univ] at this
  · have e : r • SuspensionCochain 0 n ω = SuspensionCochain 0 n (r • ω) := ((SuspensionCochainLinear Λ 0 n).map_smul r ω).symm
    rw [e, ← Set.univ_prod_univ] at hr
    exact h.free r (shift_inj hA (Submodule.smul_mem _ _ h.cyc0) hr)
  · rintro W ⟨V, hV, J, hJ, hJc, ⟨a, ha⟩, rfl⟩
    obtain ⟨hq, ωV, hωV, hd, hgen⟩ := h.box V hV
    have hVo := hB V hV
    have hBS : ∀ {q : ℕ} {c : AlexanderSpanierCochain₂ Unit X Λ q}, c ∈ BuV Λ V q → SuspensionCochain a q c ∈ BuV Λ (V ×ˢ J) (q + 1) :=
      fun hc => suspensionCochain_mem_BuV hA hVo hJ ha hc
    refine ⟨?_, SuspensionCochain a n ωV, suspensionCochain_mem_ZuV hA hVo hJ ha hωV, ?_, ?_⟩
    · intro q hqn z hz
      cases q with
      | zero => exact smallVanishingCochains_le_BuV _ _ (shift_zero hz)
      | succ q =>
        obtain ⟨c, hc, hzc⟩ := exists_uniform_cocycle_sub_Sc_mem_coboundary hA hJ hJc ha hz
        have := add_mem hzc (hBS (hq q (by omega) hc))
        rwa [sub_add_cancel] at this
    · have e1 : SuspensionCochain a n (ωV - ω) = SuspensionCochain a n ωV - SuspensionCochain a n ω := (SuspensionCochainLinear Λ a n).map_sub ωV ω
      have e : SuspensionCochain a n ωV - SuspensionCochain 0 n ω = SuspensionCochain a n (ωV - ω) + (SuspensionCochain a n ω - SuspensionCochain 0 n ω) := by rw [e1]; abel
      rw [e, ← Set.univ_prod_univ]
      exact add_mem (suspensionCochain_mem_BuV hA isOpen_univ isOpen_univ (Set.mem_univ a) hd)
        (suspensionCochain_sub_mem_BuV hA isOpen_univ Set.ordConnected_univ (Set.mem_univ a) (Set.mem_univ 0) h.cyc0)
    · intro z hz
      obtain ⟨c, hc, hzc⟩ := exists_uniform_cocycle_sub_Sc_mem_coboundary hA hJ hJc ha hz
      obtain ⟨r, hr⟩ := hgen c hc
      refine ⟨r, ?_⟩
      have e1 : SuspensionCochain a n (c - r • ωV) = SuspensionCochain a n c - r • SuspensionCochain a n ωV :=
        ((SuspensionCochainLinear Λ a n).map_sub c (r • ωV)).trans (by rw [(SuspensionCochainLinear Λ a n).map_smul]; rfl)
      have e : z - r • SuspensionCochain a n ωV = (z - SuspensionCochain a n c) + SuspensionCochain a n (c - r • ωV) := by rw [e1]; abel
      rw [e]; exact add_mem hzc (hBS hr)

section iso
variable (ψ : X ≃ᵢ Y)

theorem lip_iso : IsLipschitzNonexpanding (ψ : X → Y) := fun a b => (ψ.dist_eq a b).le

theorem pmap_csIn {V : Set Y} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit Y Λ q} (hf : f ∈ csIn Λ V q) :
    pmap (fun _ => (ψ : X → Y)) q f ∈ csIn Λ (ψ ⁻¹' V) q := by
  obtain ⟨A, δ, hA, hAV, hδ, h⟩ := hf
  exact ⟨ψ ⁻¹' A, δ, ψ.toHomeomorph.isCompact_preimage.2 hA, Set.preimage_mono hAV, hδ, pmap_SuppIn (lip_iso ψ) h⟩

theorem pmap_mem_ZuV_preimage (hA : Alg) {V : Set Y} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit Y Λ q} (hf : f ∈ ZuV Λ V q) :
    pmap (fun _ => (ψ : X → Y)) q f ∈ ZuV Λ (ψ ⁻¹' V) q := by
  refine ⟨pmap_csIn ψ hf.1, ?_⟩
  show dif q (pmap (fun _ => (ψ : X → Y)) q f) ∈ smallVanishingCochains X Λ (q + 1)
  rw [(hA Unit Unit Y X Λ).2.2.2.1]
  exact pmap_mem_smallVanishingCochains (lip_iso ψ) hf.2

theorem pmap_mem_BuV_preimage (hA : Alg) {V : Set Y} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit Y Λ q} (hf : f ∈ BuV Λ V q) :
    pmap (fun _ => (ψ : X → Y)) q f ∈ BuV Λ (ψ ⁻¹' V) q := by
  obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.1 hf
  rw [map_add]
  refine add_mem ?_ (smallVanishingCochains_le_BuV _ _ (pmap_mem_smallVanishingCochains (lip_iso ψ) he))
  cases q with
  | zero => rw [(Submodule.mem_bot Λ).1 hy, map_zero]; exact zero_mem _
  | succ q =>
    obtain ⟨b, hb, rfl⟩ := hy
    rw [← (hA Unit Unit Y X Λ).2.2.2.1]
    exact dif_mem_BuV (pmap_csIn ψ hb)

theorem pmap_symm_pmap {q : ℕ} (f : AlexanderSpanierCochain₂ Unit X Λ q) :
    pmap (fun _ => (ψ : X → Y)) q (pmap (fun _ => (ψ.symm : Y → X)) q f) = f := by
  funext σ x
  simp [pmap_apply]

theorem pmap_pmap_symm {q : ℕ} (f : AlexanderSpanierCochain₂ Unit Y Λ q) :
    pmap (fun _ => (ψ.symm : Y → X)) q (pmap (fun _ => (ψ : X → Y)) q f) = f := by
  funext σ x
  simp [pmap_apply]

theorem symm_preimage_preimage_eq (V : Set Y) : (ψ.symm : Y → X) ⁻¹' ((ψ : X → Y) ⁻¹' V) = V := by
  ext y; simp

theorem UniformCompactCohomology.transfer (hA : Alg) {n : ℕ} {B : Set (Set Y)} {ω : AlexanderSpanierCochain₂ Unit Y Λ n} (h : UniformCompactCohomology Λ n B ω) :
    UniformCompactCohomology Λ n ((fun V => (ψ : X → Y) ⁻¹' V) '' B) (pmap (fun _ => (ψ : X → Y)) n ω) := by
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · have := pmap_mem_ZuV_preimage ψ hA h.cyc0
    rwa [Set.preimage_univ] at this
  · have := pmap_mem_BuV_preimage ψ.symm hA hr
    rw [Set.preimage_univ, map_smul, pmap_pmap_symm] at this
    exact h.free r this
  · rintro _ ⟨V, hV, rfl⟩
    obtain ⟨hq, ωV, hωV, hd, hgen⟩ := h.box V hV
    have back : ∀ (q : ℕ) (c : AlexanderSpanierCochain₂ Unit X Λ q), c ∈ ZuV Λ ((ψ : X → Y) ⁻¹' V) q →
        pmap (fun _ => (ψ.symm : Y → X)) q c ∈ ZuV Λ V q := fun q c hc => by
      have := pmap_mem_ZuV_preimage ψ.symm hA hc
      rwa [symm_preimage_preimage_eq] at this
    refine ⟨fun q hqn c hc => ?_, _, pmap_mem_ZuV_preimage ψ hA hωV, ?_, fun c hc => ?_⟩
    · have := pmap_mem_BuV_preimage ψ hA (hq q hqn (back q c hc))
      rwa [pmap_symm_pmap] at this
    · have := pmap_mem_BuV_preimage ψ hA hd
      rwa [map_sub, Set.preimage_univ] at this
    · obtain ⟨r, hr⟩ := hgen _ (back n c hc)
      refine ⟨r, ?_⟩
      have := pmap_mem_BuV_preimage ψ hA hr
      rwa [map_sub, map_smul, pmap_symm_pmap] at this
end iso

end ArithmeticGroupCohomology.Top.SmallZeroCochains
end
end
section
open Topology Filter Metric
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.SmallZeroCochains
open ArithmeticGroupCohomology.Top

variable {Λ : Type} [CommRing Λ]

theorem dist_init_last {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    dist ((Fin.init x : Fin n → ℝ), x (Fin.last n)) ((Fin.init y : Fin n → ℝ), y (Fin.last n)) = dist x y := by
  apply le_antisymm
  · rw [Prod.dist_eq]
    exact max_le ((dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist x y _) (dist_le_pi_dist x y _)
  · refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Prod.dist_eq]; exact le_max_right _ _
    · rw [Prod.dist_eq]
      exact (dist_le_pi_dist (Fin.init x : Fin n → ℝ) (Fin.init y) j).trans (le_max_left _ _)

def splitLastIsometry (n : ℕ) : (Fin (n + 1) → ℝ) ≃ᵢ (Fin n → ℝ) × ℝ where
  toFun x := ((Fin.init x : Fin n → ℝ), x (Fin.last n))
  invFun p := Fin.snoc (α := fun _ => ℝ) p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := by
    refine Prod.ext ?_ ?_
    · exact Fin.init_snoc (α := fun _ => ℝ) _ _
    · exact Fin.snoc_last (α := fun _ => ℝ) _ _
  isometry_toFun := Isometry.of_dist_eq dist_init_last

theorem splitLastIsometry_apply {n : ℕ} (x : Fin (n + 1) → ℝ) :
    splitLastIsometry n x = ((Fin.init x : Fin n → ℝ), x (Fin.last n)) := rfl

def OpenBoxes (n : ℕ) : Set (Set (Fin n → ℝ)) :=
  {V | ∃ J : Fin n → Set ℝ, (∀ i, IsOpen (J i) ∧ (J i).OrdConnected ∧ (J i).Nonempty) ∧ V = {x | ∀ i, x i ∈ J i}}

theorem isOpen_of_mem_openBoxes {n : ℕ} : ∀ V ∈ OpenBoxes n, IsOpen V := by
  rintro _ ⟨J, hJ, rfl⟩
  have : {x : Fin n → ℝ | ∀ i, x i ∈ J i} = Set.pi Set.univ J := by ext; simp
  rw [this]
  exact isOpen_set_pi Set.finite_univ fun i _ => (hJ i).1

theorem openBoxes_succ_subset (n : ℕ) : OpenBoxes (n + 1) ⊆ (fun V => (splitLastIsometry n : (Fin (n + 1) → ℝ) → (Fin n → ℝ) × ℝ) ⁻¹' V) '' prodOpenIntervals (OpenBoxes n) := by
  rintro _ ⟨J, hJ, rfl⟩
  refine ⟨{y | ∀ j, y j ∈ J (Fin.castSucc j)} ×ˢ J (Fin.last n),
    ⟨_, ⟨fun j => J (Fin.castSucc j), fun j => hJ _, rfl⟩, J (Fin.last n), (hJ _).1, (hJ _).2.1, (hJ _).2.2, rfl⟩, ?_⟩
  ext x
  simp only [Set.mem_preimage, splitLastIsometry_apply, Set.mem_prod, Set.mem_ofPred_eq, Fin.forall_fin_succ' (P := fun i => x i ∈ J i)]
  rfl

section point
variable (Λ) in
def onePt : AlexanderSpanierCochain₂ Unit (Fin 0 → ℝ) Λ 0 := fun _ _ => 1

theorem near_pt {q : ℕ} {δ : ℝ} (hδ : 0 < δ) (p : Fin (q + 1) → (Fin 0 → ℝ)) : Near δ p := fun i j => by
  rw [Subsingleton.elim (p i) (p j), dist_self]; exact hδ

theorem all_cs {q : ℕ} (f : AlexanderSpanierCochain₂ Unit (Fin 0 → ℝ) Λ q) : f ∈ csIn Λ (Set.univ : Set (Fin 0 → ℝ)) q :=
  ⟨Set.univ, 1, Set.finite_univ.isCompact, subset_rfl, one_pos, fun _ _ ⟨_, h⟩ => absurd (Set.mem_univ _) h⟩

theorem sz_pt {q : ℕ} {f : AlexanderSpanierCochain₂ Unit (Fin 0 → ℝ) Λ q} (h : f ∈ smallVanishingCochains (Fin 0 → ℝ) Λ q) : f = 0 := by
  obtain ⟨δ, hδ, hf⟩ := h
  funext σ p
  exact hf p (near_pt hδ p)

theorem uniformCompactCohomology_zero : UniformCompactCohomology Λ 0 (OpenBoxes 0) (onePt Λ) := by
  have hz : onePt Λ ∈ ZuV Λ Set.univ 0 := by
    refine ⟨all_cs _, ⟨1, one_pos, fun p _ => ?_⟩⟩
    rw [dif_apply, Fin.sum_univ_two]
    simp [onePt]
  refine ⟨hz, fun r hr => ?_, ?_⟩
  · obtain ⟨y, hy, e, he, hye⟩ := Submodule.mem_sup.1 hr
    have h0 : y = 0 := (Submodule.mem_bot Λ).1 hy
    rw [h0, zero_add, sz_pt he] at hye
    have := congrFun (congrFun hye ()) (fun _ => default)
    simpa [onePt] using this.symm
  · rintro _ ⟨J, hJ, rfl⟩
    have hV : {x : Fin 0 → ℝ | ∀ i, x i ∈ J i} = Set.univ := by ext x; simp
    rw [hV]
    refine ⟨fun q hq c hc => ?_, onePt Λ, hz, by rw [sub_self]; exact zero_mem _, fun c _ => ?_⟩
    · cases q with
      | zero => exact absurd rfl hq
      | succ q =>
        have h0 := sz_pt hc.2
        have e := StarShapedAcyclicity.dif_cone (default : Fin 0 → ℝ) c
        have h1 : dif (q + 1) c = 0 := h0
        rw [h1] at e
        have h2 : StarShapedAcyclicity.cone (default : Fin 0 → ℝ) (0 : AlexanderSpanierCochain₂ Unit (Fin 0 → ℝ) Λ (q + 1 + 1)) = 0 := rfl
        rw [h2, add_zero] at e
        rw [← e]
        exact dif_mem_BuV (all_cs _)
    · refine ⟨c () (fun _ => default), ?_⟩
      have : c - c () (fun _ => default) • onePt Λ = 0 := by
        funext σ p
        have : p = fun _ => default := Subsingleton.elim _ _
        subst this
        cases σ
        simp [onePt]
      rw [this]; exact zero_mem _
end point

theorem uniformCompactCohomology_fin (hA : Alg) : ∀ n : ℕ, ∃ ω : AlexanderSpanierCochain₂ Unit (Fin n → ℝ) Λ n, UniformCompactCohomology Λ n (OpenBoxes n) ω
  | 0 => ⟨_, uniformCompactCohomology_zero⟩
  | n + 1 => by
    obtain ⟨ω, h⟩ := uniformCompactCohomology_fin hA n
    exact ⟨_, ((h.step hA isOpen_of_mem_openBoxes).transfer (splitLastIsometry n) hA).mono (openBoxes_succ_subset n)⟩

end ArithmeticGroupCohomology.Top.SmallZeroCochains
end
end
section
open Topology Filter Metric
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.SmallZeroCochains
open ArithmeticGroupCohomology.Top

variable {X Λ : Type} [CommRing Λ]

section top
variable {D : Type} [TopologicalSpace D]

theorem mem_locallyZeroCochains {W : Set D} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D Λ q} :
    f ∈ locallyZeroCochains Λ W q ↔ ∀ y ∈ W, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y), f () x = 0 :=
  ⟨fun h y hy => h ((), y) hy, fun h _ hy => h _ hy⟩

theorem locallyZeroCochains_anti {W W' : Set D} (h : W' ⊆ W) (q : ℕ) : locallyZeroCochains Λ W q ≤ locallyZeroCochains Λ W' q :=
  fun _ hf => mem_locallyZeroCochains.2 fun y hy => mem_locallyZeroCochains.1 hf y (h hy)

theorem mem_compactSupportCochains₂ {V : Set D} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D Λ q} :
    f ∈ compactSupportCochains Λ V q ↔ ∃ C, IsCompact C ∧ C ⊆ V ∧ f ∈ locallyZeroCochains Λ Cᶜ q := by
  let W : Submodule Λ (AlexanderSpanierCochain₂ Unit D Λ q) :=
    { carrier := {f | ∃ C, IsCompact C ∧ C ⊆ V ∧ f ∈ locallyZeroCochains Λ Cᶜ q}
      add_mem' := by
        rintro f g ⟨C, h1, h2, h3⟩ ⟨C', h1', h2', h3'⟩
        exact ⟨C ∪ C', h1.union h1', Set.union_subset h2 h2',
          add_mem (locallyZeroCochains_anti (Set.compl_subset_compl.2 Set.subset_union_left) q h3)
            (locallyZeroCochains_anti (Set.compl_subset_compl.2 Set.subset_union_right) q h3')⟩
      zero_mem' := ⟨∅, isCompact_empty, Set.empty_subset _, zero_mem _⟩
      smul_mem' := by
        rintro c f ⟨C, h1, h2, h3⟩
        exact ⟨C, h1, h2, Submodule.smul_mem _ _ h3⟩ }
  constructor
  · intro h
    have hle : compactSupportCochains Λ V q ≤ W := iSup₂_le fun C hC f hf => ⟨C, hC.1, hC.2, hf⟩
    exact hle h
  · rintro ⟨C, h1, h2, h3⟩
    exact (le_iSup₂ (f := fun C (_ : C ∈ {C | IsCompact C ∧ C ⊆ V}) => locallyZeroCochains Λ Cᶜ q) C ⟨h1, h2⟩) h3

theorem locallyZeroCochains_le_compactSupportCochains (V : Set D) (q : ℕ) : locallyZeroCochains Λ (Set.univ : Set D) q ≤ compactSupportCochains Λ V q := fun _ hf =>
  mem_compactSupportCochains₂.2 ⟨∅, isCompact_empty, Set.empty_subset _, by rwa [Set.compl_empty]⟩
end top

variable [MetricSpace X]

theorem ev_near {q : ℕ} (y : X) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y), ∀ i, dist (x i) y < δ := by
  filter_upwards [Metric.ball_mem_nhds (fun _ : Fin (q + 1) => y) hδ] with x hx
  exact (dist_pi_lt_iff hδ).1 hx

theorem near_of {q : ℕ} {y : X} {δ : ℝ} {x : Fin (q + 1) → X} (h : ∀ i, dist (x i) y < δ / 2) : Near δ x :=
  fun i j => (dist_triangle_right _ _ y).trans_lt (by linarith [h i, h j])

theorem smallVanishingCochains_le_locallyZeroCochains (W : Set X) (q : ℕ) : smallVanishingCochains X Λ q ≤ locallyZeroCochains Λ W q := by
  rintro f ⟨δ, hδ, h⟩
  refine mem_locallyZeroCochains.2 fun y _ => ?_
  filter_upwards [ev_near y (half_pos hδ)] with x hx
  exact h x (near_of hx)

theorem csIn_le_compactSupportCochains (V : Set X) (q : ℕ) : csIn Λ V q ≤ compactSupportCochains Λ V q := by
  rintro f ⟨A, δ, hA, hAV, hδ, h⟩
  refine mem_compactSupportCochains₂.2 ⟨A, hA, hAV, mem_locallyZeroCochains.2 fun y hy => ?_⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hA.isClosed.isOpen_compl y hy
  filter_upwards [ev_near y (lt_min hε (half_pos hδ))] with x hx
  exact h x (near_of fun i => (hx i).trans_le (min_le_right _ _))
    ⟨0, hb ((hx 0).trans_le (min_le_left _ _))⟩

theorem exists_uniform_vanishing_near_diagonal {W L : Set X} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit X Λ q} (hf : f ∈ locallyZeroCochains Λ W q) (hL : IsCompact L) (hLW : L ⊆ W) :
    ∃ δ > 0, ∀ y ∈ L, ∀ p : Fin (q + 1) → X, (∀ i, dist (p i) y < δ) → f () p = 0 := by
  have h1 : ∀ y : L, ∃ r > 0, ∀ x, dist x (fun _ : Fin (q + 1) => (y : X)) < r → f () x = 0 := fun y =>
    Metric.eventually_nhds_iff.1 (mem_locallyZeroCochains.1 hf y (hLW y.2))
  choose r hr hrz using h1
  obtain ⟨δ, hδ, hl⟩ := lebesgue_number_lemma_of_metric hL (c := fun y : L => ball (y : X) (r y))
    (fun _ => isOpen_ball) (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hr _)⟩)
  refine ⟨δ, hδ, fun y hy p hp => ?_⟩
  obtain ⟨i, hi⟩ := hl y hy
  exact hrz i p ((dist_pi_lt_iff (hr i)).2 fun j => hi (hp j))

def cutoffFirstEntry (A : Set X) {q : ℕ} (f : AlexanderSpanierCochain₂ Unit X Λ q) : AlexanderSpanierCochain₂ Unit X Λ q := fun σ p => if p 0 ∈ A then f σ p else 0

def cutoffDifError (A : Set X) {q : ℕ} (f : AlexanderSpanierCochain₂ Unit X Λ q) : AlexanderSpanierCochain₂ Unit X Λ (q + 1) := fun σ p =>
  ((if p 1 ∈ A then 1 else 0) - (if p 0 ∈ A then 1 else 0)) * f σ (fun j => p j.succ)

theorem cut_sub (A : Set X) {q : ℕ} (f g : AlexanderSpanierCochain₂ Unit X Λ q) : cutoffFirstEntry A (f - g) = cutoffFirstEntry A f - cutoffFirstEntry A g := by
  funext σ p; simp only [cutoffFirstEntry, Pi.sub_apply]; split_ifs <;> simp

theorem cut_dif (A : Set X) {q : ℕ} (f : AlexanderSpanierCochain₂ Unit X Λ q) :
    dif q (cutoffFirstEntry A f) = cutoffFirstEntry A (dif q f) + cutoffDifError A f := by
  funext σ p
  have h0 : (fun j => p ((0 : Fin (q + 2)).succAbove j)) = fun j => p j.succ := by funext j; simp
  have L : dif q (cutoffFirstEntry A f) σ p = cutoffFirstEntry A f σ (fun j => p j.succ) + ∑ k : Fin (q + 1),
      (-1 : Λ) ^ ((k.succ : Fin (q + 2)) : ℕ) * cutoffFirstEntry A f σ (fun j => p (k.succ.succAbove j)) := by
    rw [dif_apply, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, h0]
  have R : dif q f σ p = f σ (fun j => p j.succ) + ∑ k : Fin (q + 1),
      (-1 : Λ) ^ ((k.succ : Fin (q + 2)) : ℕ) * f σ (fun j => p (k.succ.succAbove j)) := by
    rw [dif_apply, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, h0]
  show dif q (cutoffFirstEntry A f) σ p = cutoffFirstEntry A (dif q f) σ p + cutoffDifError A f σ p
  rw [L]
  by_cases a0 : p 0 ∈ A
  · have hk : ∀ k : Fin (q + 1), cutoffFirstEntry A f σ (fun j => p (k.succ.succAbove j)) =
        f σ (fun j => p (k.succ.succAbove j)) := fun k => if_pos (by simpa using a0)
    have e0 : cutoffFirstEntry A (dif q f) σ p = dif q f σ p := if_pos a0
    simp only [hk]
    rw [e0, R]
    by_cases a1 : p 1 ∈ A
    · have c1 : cutoffFirstEntry A f σ (fun j => p j.succ) = f σ (fun j => p j.succ) := if_pos (by simpa using a1)
      rw [c1]; simp only [cutoffDifError, if_pos a0, if_pos a1]; ring
    · have c1 : cutoffFirstEntry A f σ (fun j => p j.succ) = 0 := if_neg (by simpa using a1)
      rw [c1]; simp only [cutoffDifError, if_pos a0, if_neg a1]; ring
  · have hk : ∀ k : Fin (q + 1), cutoffFirstEntry A f σ (fun j => p (k.succ.succAbove j)) = 0 :=
      fun k => if_neg (by simpa using a0)
    have e0 : cutoffFirstEntry A (dif q f) σ p = 0 := if_neg a0
    simp only [hk, mul_zero, Finset.sum_const_zero, add_zero]
    rw [e0]
    by_cases a1 : p 1 ∈ A
    · have c1 : cutoffFirstEntry A f σ (fun j => p j.succ) = f σ (fun j => p j.succ) := if_pos (by simpa using a1)
      rw [c1]; simp only [cutoffDifError, if_neg a0, if_pos a1]; ring
    · have c1 : cutoffFirstEntry A f σ (fun j => p j.succ) = 0 := if_neg (by simpa using a1)
      rw [c1]; simp only [cutoffDifError, if_neg a0, if_neg a1]; ring

theorem cutoffDifError_mem_smallVanishingCochains [ProperSpace X] {C : Set X} (hC : IsCompact C) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) {q : ℕ}
    {f : AlexanderSpanierCochain₂ Unit X Λ q} (hf : f ∈ locallyZeroCochains Λ Cᶜ q) : cutoffDifError (cthickening δ₁ C) f ∈ smallVanishingCochains X Λ (q + 1) := by
  set A := cthickening δ₁ C with hA
  have hL : IsCompact (A \ thickening (δ₁ / 2) C) := hC.cthickening.diff isOpen_thickening
  have hLC : A \ thickening (δ₁ / 2) C ⊆ Cᶜ := fun z hz hzC =>
    hz.2 (self_subset_thickening (half_pos hδ₁) C hzC)
  obtain ⟨δ, hδ, hl⟩ := exists_uniform_vanishing_near_diagonal hf hL hLC
  refine ⟨min δ (δ₁ / 2), lt_min hδ (half_pos hδ₁), fun p hp => ?_⟩
  have key : ∀ a b : Fin (q + 2), p a ∈ A → p b ∉ A → f () (fun j => p j.succ) = 0 := by
    intro a b ha hb
    refine hl (p a) ⟨ha, fun ht => hb ?_⟩ _ fun j => (hp _ _).trans_le (min_le_left _ _)
    obtain ⟨w, hw, hd⟩ := mem_thickening_iff.1 ht
    refine mem_cthickening_of_dist_le _ w _ _ hw ?_
    have h1 : dist (p b) (p a) < δ₁ / 2 := (hp _ _).trans_le (min_le_right _ _)
    linarith [dist_triangle (p b) (p a) w]
  show cutoffDifError A f () p = 0
  simp only [cutoffDifError]
  by_cases a0 : p 0 ∈ A <;> by_cases a1 : p 1 ∈ A
  · simp [a0, a1]
  · rw [key 0 1 a0 a1, mul_zero]
  · rw [key 1 0 a1 a0, mul_zero]
  · simp [a0, a1]

theorem cut_csIn [ProperSpace X] {C V : Set X} (hC : IsCompact C) {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hV : cthickening (δ₁ + δ₁) C ⊆ V) {q : ℕ} (f : AlexanderSpanierCochain₂ Unit X Λ q) : cutoffFirstEntry (cthickening δ₁ C) f ∈ csIn Λ V q := by
  refine ⟨cthickening (δ₁ + δ₁) C, δ₁, hC.cthickening, hV, hδ₁, ?_⟩
  rintro p hp ⟨k, hk⟩
  have : p 0 ∉ cthickening δ₁ C := fun h0 => hk (cthickening_cthickening_subset hδ₁.le hδ₁.le C
    (mem_cthickening_of_dist_le _ _ _ _ h0 (hp k 0).le))
  simp [cutoffFirstEntry, this]

theorem sub_cutoffFirstEntry_mem_locallyZeroCochains {C : Set X} {δ₁ : ℝ} (hδ₁ : 0 < δ₁) {q : ℕ} {c : AlexanderSpanierCochain₂ Unit X Λ q} (hc : c ∈ locallyZeroCochains Λ Cᶜ q) :
    c - cutoffFirstEntry (cthickening δ₁ C) c ∈ locallyZeroCochains Λ (Set.univ : Set X) q := by
  refine mem_locallyZeroCochains.2 fun y _ => ?_
  by_cases hy : y ∈ thickening δ₁ C
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_thickening y hy
    filter_upwards [ev_near y hε] with x hx
    have : x 0 ∈ cthickening δ₁ C := thickening_subset_cthickening _ _ (hb (hx 0))
    simp [cutoffFirstEntry, this]
  · have hyC : y ∈ Cᶜ := fun h => hy (self_subset_thickening hδ₁ C h)
    filter_upwards [mem_locallyZeroCochains.1 hc y hyC] with x hx
    simp [cutoffFirstEntry, hx]

end ArithmeticGroupCohomology.Top.SmallZeroCochains
end
end
section
open Topology Filter Metric
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.SmallZeroCochains
open ArithmeticGroupCohomology.Top

variable {X Λ : Type} [CommRing Λ]

variable (Λ) in
structure CompactSupportCohomology {D : Type} [TopologicalSpace D] (n : ℕ) (B : Set (Set D)) (ω : AlexanderSpanierCochain₂ Unit D Λ n) : Prop where
  cyc0 : ω ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n
  free : ∀ r : Λ, r • ω ∈ coboundaryFamily₂ (compactSupportCochains Λ (Set.univ : Set D)) n → r = 0
  locallyZeroMemCoboundary : ∀ c ∈ cyc (locallyZeroCochains Λ (Set.univ : Set D)) n, c ∈ coboundaryFamily₂ (compactSupportCochains Λ (Set.univ : Set D)) n
  box : ∀ V ∈ B, (∀ q, q ≠ n → cyc (compactSupportCochains Λ V) q ≤ coboundaryFamily₂ (compactSupportCochains Λ V) q) ∧ ∃ ωV ∈ cyc (compactSupportCochains Λ V) n,
    ωV - ω ∈ coboundaryFamily₂ (compactSupportCochains Λ (Set.univ : Set D)) n ∧ ∀ c ∈ cyc (compactSupportCochains Λ V) n, ∃ r : Λ, c - r • ωV ∈ coboundaryFamily₂ (compactSupportCochains Λ V) n

variable [MetricSpace X] [ProperSpace X]

theorem cut_zero (A : Set X) {q : ℕ} : cutoffFirstEntry A (0 : AlexanderSpanierCochain₂ Unit X Λ q) = 0 := by
  funext σ p; simp [cutoffFirstEntry]

theorem down {V : Set X} (hV : IsOpen V) {q : ℕ} {c : AlexanderSpanierCochain₂ Unit X Λ q} (hc : c ∈ cyc (compactSupportCochains Λ V) q) :
    ∃ c' ∈ ZuV Λ V q, c - c' ∈ locallyZeroCochains Λ (Set.univ : Set X) q := by
  obtain ⟨C, hC, hCV, hcv⟩ := mem_compactSupportCochains₂.1 hc.1
  obtain ⟨δ₀, hδ₀, hs⟩ := hC.exists_cthickening_subset_open hV hCV
  have hδ₁ : 0 < δ₀ / 2 := half_pos hδ₀
  have hs' : cthickening (δ₀ / 2 + δ₀ / 2) C ⊆ V := by rwa [add_halves]
  refine ⟨cutoffFirstEntry (cthickening (δ₀ / 2) C) c, ⟨cut_csIn hC hδ₁ hs' c, ?_⟩, sub_cutoffFirstEntry_mem_locallyZeroCochains hδ₁ hcv⟩
  show dif q (cutoffFirstEntry (cthickening (δ₀ / 2) C) c) ∈ smallVanishingCochains X Λ (q + 1)
  have hd : dif q c = 0 := LinearMap.mem_ker.1 hc.2
  rw [cut_dif, hd, cut_zero, zero_add]
  exact cutoffDifError_mem_smallVanishingCochains hC hδ₁ hcv

theorem exists_cyc_sub_mem_locallyZeroCochains (hE : IsExactFamily₂ (locallyZeroCochains Λ (Set.univ : Set X))) (hdd : ∀ q (f : AlexanderSpanierCochain₂ Unit X Λ q), dif (q + 1) (dif q f) = 0)
    {V : Set X} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit X Λ q} (hf : f ∈ ZuV Λ V q) :
    ∃ f₀ ∈ cyc (compactSupportCochains Λ V) q, f - f₀ ∈ locallyZeroCochains Λ (Set.univ : Set X) q := by
  have h1 : dif q f ∈ cyc (locallyZeroCochains Λ (Set.univ : Set X)) (q + 1) :=
    ⟨smallVanishingCochains_le_locallyZeroCochains _ _ hf.2, LinearMap.mem_ker.2 (hdd q f)⟩
  obtain ⟨e, he, hee⟩ := hE (q + 1) h1
  refine ⟨f - e, ⟨sub_mem (csIn_le_compactSupportCochains _ _ hf.1) (locallyZeroCochains_le_compactSupportCochains _ _ he), LinearMap.mem_ker.2 ?_⟩, ?_⟩
  · rw [map_sub, hee, sub_self]
  · rwa [sub_sub_cancel]

theorem upB (hE : IsExactFamily₂ (locallyZeroCochains Λ (Set.univ : Set X))) (hdd : ∀ q (f : AlexanderSpanierCochain₂ Unit X Λ q), dif (q + 1) (dif q f) = 0)
    {V : Set X} {q : ℕ} {g h : AlexanderSpanierCochain₂ Unit X Λ q} (hg : dif q g = 0)
    (hgh : g - h ∈ locallyZeroCochains Λ (Set.univ : Set X) q) (hh : h ∈ BuV Λ V q) : g ∈ coboundaryFamily₂ (compactSupportCochains Λ V) q := by
  obtain ⟨y, hy, s, hs, rfl⟩ := Submodule.mem_sup.1 hh
  have hy' : y ∈ coboundaryFamily₂ (compactSupportCochains Λ V) q := bnd_le_bnd_of_le (csIn_le_compactSupportCochains V) q hy
  have hdy : dif q y = 0 := by
    cases q with
    | zero => rw [(Submodule.mem_bot Λ).1 hy, map_zero]
    | succ q => obtain ⟨b, -, rfl⟩ := hy; exact hdd _ b
  have hw : g - y ∈ cyc (locallyZeroCochains Λ (Set.univ : Set X)) q := by
    refine ⟨?_, LinearMap.mem_ker.2 (by rw [map_sub, hg, hdy, sub_zero])⟩
    have e : g - y = (g - (y + s)) + s := by abel
    rw [e]; exact add_mem hgh (smallVanishingCochains_le_locallyZeroCochains _ _ hs)
  have hb : g - y ∈ coboundaryFamily₂ (compactSupportCochains Λ V) q := bnd_le_bnd_of_le (locallyZeroCochains_le_compactSupportCochains V) q (hE q hw)
  have := add_mem hb hy'
  rwa [sub_add_cancel] at this

theorem mem_BuV_of_mem_bnd_sup_locallyZeroCochains {V : Set X} (hV : IsOpen V) {q : ℕ} {f : AlexanderSpanierCochain₂ Unit X Λ q} (hfc : f ∈ csIn Λ V q)
    (hf : f ∈ coboundaryFamily₂ (compactSupportCochains Λ V) q ⊔ locallyZeroCochains Λ (Set.univ : Set X) q) : f ∈ BuV Λ V q := by
  obtain ⟨y, hy, e, he, hye⟩ := Submodule.mem_sup.1 hf
  cases q with
  | zero =>
    have he0 : e = 0 := by
      funext σ p
      have hp : p = fun _ => p 0 := by funext i; fin_cases i; rfl
      cases σ
      rw [hp]
      exact (mem_locallyZeroCochains.1 he (p 0) (Set.mem_univ _)).self_of_nhds
    rw [← hye, (Submodule.mem_bot Λ).1 hy, he0, add_zero]
    exact zero_mem _
  | succ q =>
    obtain ⟨b, hb, rfl⟩ := hy
    obtain ⟨C, hC, hCV, hbv⟩ := mem_compactSupportCochains₂.1 hb
    obtain ⟨Af, δf, hAf, hAfV, hδf, hfS⟩ := hfc
    have hC2 : IsCompact (C ∪ Af) := hC.union hAf
    obtain ⟨δ₀, hδ₀, hs⟩ := hC2.exists_cthickening_subset_open hV (Set.union_subset hCV hAfV)
    have hδ₁ : 0 < δ₀ / 2 := half_pos hδ₀
    have hs' : cthickening (δ₀ / 2 + δ₀ / 2) (C ∪ Af) ⊆ V := by rwa [add_halves]
    set A := cthickening (δ₀ / 2) (C ∪ Af) with hAdef
    have hAf' : Af ⊆ A := Set.subset_union_right.trans (self_subset_cthickening _)
    have hbv2 : b ∈ locallyZeroCochains Λ (C ∪ Af)ᶜ q := locallyZeroCochains_anti (Set.compl_subset_compl.2 Set.subset_union_left) q hbv
    have hbc : cutoffFirstEntry A b ∈ csIn Λ V q := cut_csIn hC2 hδ₁ hs' b
    have hD : cutoffDifError A b ∈ smallVanishingCochains X Λ (q + 1) := cutoffDifError_mem_smallVanishingCochains hC2 hδ₁ hbv2
    have hdb : dif q b = f - e := by rw [← hye]; abel
    have hf1 : f - cutoffFirstEntry A f ∈ smallVanishingCochains X Λ (q + 1) := by
      refine ⟨δf, hδf, fun p hp => ?_⟩
      show f () p - cutoffFirstEntry A f () p = 0
      by_cases h0 : p 0 ∈ A
      · have : cutoffFirstEntry A f () p = f () p := if_pos h0
        rw [this, sub_self]
      · have h1 : cutoffFirstEntry A f () p = 0 := if_neg h0
        rw [h1, hfS p hp ⟨0, fun h => h0 (hAf' h)⟩, sub_zero]
    have he1 : cutoffFirstEntry A e ∈ smallVanishingCochains X Λ (q + 1) := by
      obtain ⟨δ, hδ, hl⟩ := exists_uniform_vanishing_near_diagonal he hC2.cthickening (Set.subset_univ _)
      refine ⟨δ, hδ, fun p hp => ?_⟩
      by_cases h0 : p 0 ∈ A
      · have : cutoffFirstEntry A e () p = e () p := if_pos h0
        rw [this]; exact hl (p 0) h0 p fun i => hp i 0
      · exact if_neg h0
    have hfin : f = (f - cutoffFirstEntry A f) + dif q (cutoffFirstEntry A b) - cutoffDifError A b + cutoffFirstEntry A e := by
      rw [cut_dif, hdb, cut_sub]; abel
    rw [hfin]
    exact add_mem (sub_mem (add_mem (smallVanishingCochains_le_BuV _ _ hf1) (dif_mem_BuV hbc)) (smallVanishingCochains_le_BuV _ _ hD))
      (smallVanishingCochains_le_BuV _ _ he1)

theorem compactSupportCohomology_of (hA : Alg) (hE : IsExactFamily₂ (locallyZeroCochains Λ (Set.univ : Set X))) {n : ℕ} {B : Set (Set X)}
    (hB : ∀ V ∈ B, IsOpen V) {ω : AlexanderSpanierCochain₂ Unit X Λ n} (h : UniformCompactCohomology Λ n B ω) : ∃ ω₀, CompactSupportCohomology Λ n B ω₀ := by
  have hdd := (hA Unit Unit X X Λ).1
  obtain ⟨ω₀, hω₀, hωd⟩ := exists_cyc_sub_mem_locallyZeroCochains hE hdd h.cyc0
  refine ⟨ω₀, hω₀, fun r hr => ?_, fun c hc => bnd_le_bnd_of_le (locallyZeroCochains_le_compactSupportCochains _) n (hE n hc), fun V hV => ?_⟩
  · apply h.free r
    refine mem_BuV_of_mem_bnd_sup_locallyZeroCochains isOpen_univ (Submodule.smul_mem _ _ h.cyc0.1) ?_
    have e : r • ω = r • ω₀ + r • (ω - ω₀) := by rw [smul_sub]; abel
    rw [e]
    exact Submodule.add_mem_sup hr (Submodule.smul_mem _ _ hωd)
  · obtain ⟨hq, ωV, hωV, hd, hgen⟩ := h.box V hV
    have hVo := hB V hV
    obtain ⟨ω₁, hω₁, hω₁d⟩ := exists_cyc_sub_mem_locallyZeroCochains hE hdd hωV
    refine ⟨fun q hqn c hc => ?_, ω₁, hω₁, ?_, fun c hc => ?_⟩
    · obtain ⟨c', hc', hcc⟩ := down hVo hc
      exact upB hE hdd (LinearMap.mem_ker.1 hc.2) hcc (hq q hqn hc')
    · refine upB hE hdd (g := ω₁ - ω₀) (h := ωV - ω) ?_ ?_ hd
      · rw [map_sub, LinearMap.mem_ker.1 hω₁.2, LinearMap.mem_ker.1 hω₀.2, sub_zero]
      · have e : ω₁ - ω₀ - (ωV - ω) = (ω - ω₀) - (ωV - ω₁) := by abel
        rw [e]; exact sub_mem hωd hω₁d
    · obtain ⟨c', hc', hcc⟩ := down hVo hc
      obtain ⟨r, hr⟩ := hgen c' hc'
      refine ⟨r, upB hE hdd (g := c - r • ω₁) (h := c' - r • ωV) ?_ ?_ hr⟩
      · rw [map_sub, map_smul, LinearMap.mem_ker.1 hc.2, LinearMap.mem_ker.1 hω₁.2, smul_zero, sub_zero]
      · have e : c - r • ω₁ - (c' - r • ωV) = (c - c') + r • (ωV - ω₁) := by rw [smul_sub]; abel
        rw [e]; exact add_mem hcc (Submodule.smul_mem _ _ hω₁d)

end ArithmeticGroupCohomology.Top.SmallZeroCochains
end
end
section
open Topology Filter Metric
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.SmallZeroCochains
open ArithmeticGroupCohomology.Top

variable {D E Λ : Type} [CommRing Λ] [TopologicalSpace D] [TopologicalSpace E]

section homeo
variable (e : D ≃ₜ E)

theorem pmap_mem_locallyZeroCochains_preimage {W : Set E} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit E Λ q} (hf : f ∈ locallyZeroCochains Λ W q) :
    pmap (fun _ => (e : D → E)) q f ∈ locallyZeroCochains Λ ((e : D → E) ⁻¹' W) q := by
  refine mem_locallyZeroCochains.2 fun y hy => ?_
  have hc : Continuous fun x : Fin (q + 1) → D => fun i => e (x i) :=
    continuous_pi fun i => e.continuous.comp (continuous_apply i)
  exact (hc.tendsto (fun _ => y)).eventually (mem_locallyZeroCochains.1 hf (e y) hy)

theorem pmap_mem_compactSupportCochains_preimage {V : Set E} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit E Λ q} (hf : f ∈ compactSupportCochains Λ V q) :
    pmap (fun _ => (e : D → E)) q f ∈ compactSupportCochains Λ ((e : D → E) ⁻¹' V) q := by
  obtain ⟨C, hC, hCV, hv⟩ := mem_compactSupportCochains₂.1 hf
  refine mem_compactSupportCochains₂.2 ⟨(e : D → E) ⁻¹' C, e.isCompact_preimage.2 hC, Set.preimage_mono hCV, ?_⟩
  have := pmap_mem_locallyZeroCochains_preimage e hv
  rwa [Set.preimage_compl] at this

theorem pmap_mem_cyc_locallyZeroCochains (hA : Alg) {W : Set E} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit E Λ q} (hf : f ∈ cyc (locallyZeroCochains Λ W) q) :
    pmap (fun _ => (e : D → E)) q f ∈ cyc (locallyZeroCochains Λ ((e : D → E) ⁻¹' W)) q :=
  ⟨pmap_mem_locallyZeroCochains_preimage e hf.1, LinearMap.mem_ker.2 (by
    rw [(hA Unit Unit E D Λ).2.2.2.1, LinearMap.mem_ker.1 hf.2, map_zero])⟩

theorem pmap_mem_cyc_compactSupportCochains (hA : Alg) {V : Set E} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit E Λ q} (hf : f ∈ cyc (compactSupportCochains Λ V) q) :
    pmap (fun _ => (e : D → E)) q f ∈ cyc (compactSupportCochains Λ ((e : D → E) ⁻¹' V)) q :=
  ⟨pmap_mem_compactSupportCochains_preimage e hf.1, LinearMap.mem_ker.2 (by
    rw [(hA Unit Unit E D Λ).2.2.2.1, LinearMap.mem_ker.1 hf.2, map_zero])⟩

theorem pmap_mem_bnd_cpt0_preimage (hA : Alg) {V : Set E} {q : ℕ} {f : AlexanderSpanierCochain₂ Unit E Λ q} (hf : f ∈ coboundaryFamily₂ (compactSupportCochains Λ V) q) :
    pmap (fun _ => (e : D → E)) q f ∈ coboundaryFamily₂ (compactSupportCochains Λ ((e : D → E) ⁻¹' V)) q := by
  cases q with
  | zero => rw [(Submodule.mem_bot Λ).1 hf, map_zero]; exact zero_mem _
  | succ q =>
    obtain ⟨b, hb, rfl⟩ := hf
    exact ⟨_, pmap_mem_compactSupportCochains_preimage e hb, (hA Unit Unit E D Λ).2.2.2.1 _ _ _⟩

theorem pmap_pmap_symm₂ {q : ℕ} (f : AlexanderSpanierCochain₂ Unit D Λ q) :
    pmap (fun _ => (e : D → E)) q (pmap (fun _ => (e.symm : E → D)) q f) = f := by
  funext σ x; simp [pmap_apply]

theorem pmap_symm_pmap₂ {q : ℕ} (f : AlexanderSpanierCochain₂ Unit E Λ q) :
    pmap (fun _ => (e.symm : E → D)) q (pmap (fun _ => (e : D → E)) q f) = f := by
  funext σ x; simp [pmap_apply]

theorem homeomorph_symm_preimage_preimage (V : Set E) : (e.symm : E → D) ⁻¹' ((e : D → E) ⁻¹' V) = V := by
  ext y; simp

theorem CompactSupportCohomology.transfer (hA : Alg) {n : ℕ} {B : Set (Set E)} {ω : AlexanderSpanierCochain₂ Unit E Λ n} (h : CompactSupportCohomology Λ n B ω) :
    CompactSupportCohomology Λ n ((fun V => (e : D → E) ⁻¹' V) '' B) (pmap (fun _ => (e : D → E)) n ω) := by
  refine ⟨?_, fun r hr => ?_, fun c hc => ?_, ?_⟩
  · have := pmap_mem_cyc_compactSupportCochains e hA h.cyc0
    rwa [Set.preimage_univ] at this
  · have := pmap_mem_bnd_cpt0_preimage e.symm hA hr
    rw [Set.preimage_univ, map_smul, pmap_symm_pmap₂] at this
    exact h.free r this
  · have h1 := pmap_mem_cyc_locallyZeroCochains e.symm hA hc
    rw [Set.preimage_univ] at h1
    have h2 := pmap_mem_bnd_cpt0_preimage e hA (h.locallyZeroMemCoboundary _ h1)
    rwa [Set.preimage_univ, pmap_pmap_symm₂] at h2
  · rintro _ ⟨V, hV, rfl⟩
    obtain ⟨hq, ωV, hωV, hd, hgen⟩ := h.box V hV
    have back : ∀ (q : ℕ) (c : AlexanderSpanierCochain₂ Unit D Λ q), c ∈ cyc (compactSupportCochains Λ ((e : D → E) ⁻¹' V)) q →
        pmap (fun _ => (e.symm : E → D)) q c ∈ cyc (compactSupportCochains Λ V) q := fun q c hc => by
      have := pmap_mem_cyc_compactSupportCochains e.symm hA hc
      rwa [homeomorph_symm_preimage_preimage] at this
    refine ⟨fun q hqn c hc => ?_, _, pmap_mem_cyc_compactSupportCochains e hA hωV, ?_, fun c hc => ?_⟩
    · have := pmap_mem_bnd_cpt0_preimage e hA (hq q hqn (back q c hc))
      rwa [pmap_pmap_symm₂] at this
    · have := pmap_mem_bnd_cpt0_preimage e hA hd
      rwa [map_sub, Set.preimage_univ] at this
    · obtain ⟨r, hr⟩ := hgen _ (back n c hc)
      refine ⟨r, ?_⟩
      have := pmap_mem_bnd_cpt0_preimage e hA hr
      rwa [map_sub, map_smul, pmap_pmap_symm₂] at this
end homeo

theorem isExactFamily_locallyZeroCochains_euclidean (hAc : Acyc) (n : ℕ) : IsExactFamily₂ (locallyZeroCochains Λ (Set.univ : Set (Fin n → ℝ))) := by
  refine hAc Unit (Fin n → ℝ) Λ {p | p.2 ∈ (Set.univ : Set (Fin n → ℝ))} ?_ ?_ ?_
  · intro σ
    have : {x : Fin n → ℝ | (σ, x) ∈ {p : Unit × (Fin n → ℝ) | p.2 ∈ (Set.univ : Set (Fin n → ℝ))}} = Set.univ := by
      ext; simp
    rw [this]; exact isOpen_univ
  · intro σ; exact ⟨0, Set.mem_univ _⟩
  · intro σ C hC _
    obtain ⟨r, hr⟩ := hC.isBounded.subset_closedBall (0 : Fin n → ℝ)
    refine ⟨closedBall 0 (max r 0), isCompact_closedBall _ _,
      hr.trans (closedBall_subset_closedBall (le_max_left _ _)), fun _ _ => Set.mem_univ _,
      n, id, IsEmbedding.id, 0, mem_closedBall_self (le_max_right _ _), fun y hy => ?_⟩
    simp only [id, Set.image_id']
    exact (convex_closedBall _ _).segment_subset (mem_closedBall_self (le_max_right _ _)) hy

theorem compactSupportCohomology_cell (hA : Alg) (hAc : Acyc) {n : ℕ} (e : D ≃ₜ (Fin n → ℝ)) :
    ∃ ω₀ : AlexanderSpanierCochain₂ Unit D Λ n, CompactSupportCohomology Λ n ((fun V => (e : D → Fin n → ℝ) ⁻¹' V) '' OpenBoxes n) ω₀ := by
  obtain ⟨ω, h⟩ := uniformCompactCohomology_fin (Λ := Λ) hA n
  obtain ⟨ω₀, h0⟩ := compactSupportCohomology_of hA (isExactFamily_locallyZeroCochains_euclidean hAc n) isOpen_of_mem_openBoxes h
  exact ⟨_, h0.transfer e hA⟩

theorem box_mem {n : ℕ} (e : D ≃ₜ (Fin n → ℝ)) {V : Set D} (h : IsBox e V) :
    V ∈ (fun V => (e : D → Fin n → ℝ) ⁻¹' V) '' OpenBoxes n := by
  rcases h with rfl | ⟨a, b, hab, rfl⟩
  · exact ⟨Set.univ, ⟨fun _ => Set.univ, fun _ => ⟨isOpen_univ, Set.ordConnected_univ, Set.univ_nonempty⟩,
      by ext; simp⟩, Set.preimage_univ⟩
  · exact ⟨{y | ∀ i, y i ∈ Set.Ioo (a i) (b i)}, ⟨fun i => Set.Ioo (a i) (b i),
      fun i => ⟨isOpen_Ioo, Set.ordConnected_Ioo, Set.nonempty_Ioo.2 (hab i)⟩, rfl⟩, rfl⟩

end ArithmeticGroupCohomology.Top.SmallZeroCochains
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.StarShapedAcyclicity
open ArithmeticGroupCohomology.Top
variable {D : Type} [MetricSpace D]

def InZero {Λ : Type} [Zero Λ] (C : Set D) (δ : ℝ) {q : ℕ} (F : (Fin (q + 1) → D) → Λ) : Prop :=
  ∀ x : Fin (q + 1) → D, ∀ y ∈ C, (∀ i, x i ∈ C ∧ dist (x i) y < δ) → F x = 0

def straightLineHomotopy (C : Set D) {r : ℕ} (φ : D → Fin r → ℝ) (p : D) (t : ℝ) (y : D) : D := by
  classical
  exact if h : ∃ z ∈ C, φ z = φ p + t • (φ y - φ p) then h.choose else p

variable {r : ℕ} {C : Set D} {φ : D → Fin r → ℝ} {p : D}

theorem hom_mem (hp : ∀ y ∈ C, segment ℝ (φ p) (φ y) ⊆ φ '' C) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {y : D}
    (hy : y ∈ C) : straightLineHomotopy C φ p t y ∈ C ∧ φ (straightLineHomotopy C φ p t y) = φ p + t • (φ y - φ p) := by
  have : φ p + t • (φ y - φ p) ∈ φ '' C := hp y hy (by rw [segment_eq_image']; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩)
  have h : ∃ z ∈ C, φ z = φ p + t • (φ y - φ p) := this
  simp only [straightLineHomotopy, dif_pos h]
  exact h.choose_spec

theorem hom_one (hi : Set.InjOn φ C) (hp : ∀ y ∈ C, segment ℝ (φ p) (φ y) ⊆ φ '' C) {y : D} (hy : y ∈ C) :
    straightLineHomotopy C φ p 1 y = y := by
  obtain ⟨h1, h2⟩ := hom_mem hp zero_le_one le_rfl hy
  exact hi h1 hy (by rw [h2]; simp)

theorem hom_zero (hi : Set.InjOn φ C) (hp0 : p ∈ C) (hp : ∀ y ∈ C, segment ℝ (φ p) (φ y) ⊆ φ '' C) {y : D}
    (hy : y ∈ C) : straightLineHomotopy C φ p 0 y = p := by
  obtain ⟨h1, h2⟩ := hom_mem hp le_rfl zero_le_one hy
  exact hi h1 hp0 (by rw [h2]; simp)

theorem inv_unif (hC : IsCompact C) (hφ : Continuous φ) (hi : Set.InjOn φ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ a ∈ C, ∀ b ∈ C, dist (φ a) (φ b) < η → dist a b < δ := by
  set B := (C ×ˢ C) ∩ {w : D × D | δ ≤ dist w.1 w.2}
  have hB : IsCompact B := (hC.prod hC).inter_right (isClosed_le continuous_const continuous_dist)
  rcases B.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun a ha b hb _ => ?_⟩
    by_contra hn
    have : (a, b) ∈ B := ⟨⟨ha, hb⟩, not_lt.1 hn⟩
    rw [hE] at this; exact this
  · obtain ⟨w, hw, hmin⟩ := hB.exists_isMinOn hne
      ((hφ.comp continuous_fst).dist (hφ.comp continuous_snd)).continuousOn
    have hpos : 0 < dist (φ w.1) (φ w.2) := by
      rw [dist_pos]; intro he
      have h1 := hi hw.1.1 hw.1.2 he
      have h2 := hw.2; simp only [Set.mem_ofPred_eq, h1, dist_self] at h2; linarith
    refine ⟨_, hpos, fun a ha b hb hab => ?_⟩
    by_contra hn
    have hab' : (a, b) ∈ B := ⟨⟨ha, hb⟩, not_lt.1 hn⟩
    have := hmin hab'
    simp only [Set.mem_ofPred_eq, Function.comp] at this; linarith

theorem homotopy_dist_estimate (hC : IsCompact C) (hφ : Continuous φ) (hi : Set.InjOn φ C) (hp0 : p ∈ C)
    (hp : ∀ y ∈ C, segment ℝ (φ p) (φ y) ⊆ φ '' C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∃ η > 0, ∀ k < N, ∀ s : ℝ, (s = k / N ∨ s = (k + 1) / N) → ∀ y ∈ C, ∀ z ∈ C,
      dist z y < η → straightLineHomotopy C φ p s z ∈ C ∧ dist (straightLineHomotopy C φ p s z) (straightLineHomotopy C φ p (k / N) y) < δ := by
  obtain ⟨η', hη', hinv⟩ := inv_unif hC hφ hi hδ
  obtain ⟨η, hη, hfw⟩ := Metric.uniformContinuousOn_iff.1
    (hC.uniformContinuousOn_of_continuous hφ.continuousOn) (η' / 2) (by positivity)
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (f := fun w => φ w - φ p)
    (hφ.sub continuous_const).continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM p hp0)
  refine ⟨⌈2 * M / η'⌉₊ + 1, Nat.succ_pos _, η, hη, fun k hk s hs y hy z hz hzy => ?_⟩
  set N : ℕ := ⌈2 * M / η'⌉₊ + 1 with hN
  have hNpos : (0:ℝ) < N := by positivity
  have hMN : M / N < η' / 2 := by
    rw [div_lt_iff₀ hNpos]
    have : 2 * M / η' < N := by
      have := Nat.le_ceil (2 * M / η'); rw [hN]; push_cast; linarith
    rw [div_lt_iff₀ hη'] at this; linarith
  have hk1 : ((k:ℝ) + 1) ≤ N := by exact_mod_cast hk
  have ht0 : 0 ≤ (k:ℝ) / N := by positivity
  have ht1 : (k:ℝ) / N ≤ 1 := by rw [div_le_one hNpos]; linarith
  have hs0 : 0 ≤ s ∧ s ≤ 1 := by
    rcases hs with rfl | rfl
    · exact ⟨ht0, ht1⟩
    · exact ⟨by positivity, by rw [div_le_one hNpos]; exact hk1⟩
  have hds : |s - k / N| ≤ 1 / N := by
    rcases hs with rfl | rfl
    · simp
    · rw [show ((k:ℝ) + 1) / N - k / N = 1 / N by ring, abs_of_pos (by positivity)]
  obtain ⟨hm1, he1⟩ := hom_mem hp hs0.1 hs0.2 hz
  obtain ⟨hm2, he2⟩ := hom_mem hp ht0 ht1 hy
  refine ⟨hm1, hinv _ hm1 _ hm2 ?_⟩
  rw [dist_eq_norm, he1, he2]
  have : φ p + s • (φ z - φ p) - (φ p + (k / N : ℝ) • (φ y - φ p)) =
      (s - k / N) • (φ z - φ p) + (k / N : ℝ) • (φ z - φ y) := by
    simp only [sub_smul, smul_sub]; abel
  rw [this]
  have hz' := hfw z hz y hy hzy
  rw [dist_eq_norm] at hz'
  calc ‖(s - k / N) • (φ z - φ p) + (k / N : ℝ) • (φ z - φ y)‖
      ≤ ‖(s - k / N) • (φ z - φ p)‖ + ‖(k / N : ℝ) • (φ z - φ y)‖ := norm_add_le _ _
    _ ≤ 1 / N * M + 1 * ‖φ z - φ y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0]
        exact add_le_add (mul_le_mul hds (hM z hz) (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right ht1 (norm_nonneg _))
    _ < η' := by
        have : 1 / (N:ℝ) * M = M / N := by ring
        linarith

end ArithmeticGroupCohomology.Top.StarShapedAcyclicity
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.StarShapedAcyclicity
open ArithmeticGroupCohomology.Top
variable {D : Type} [MetricSpace D] {S Λ : Type} [CommRing Λ]
variable {r : ℕ} {C : Set D} {φ : D → Fin r → ℝ} {p : D}

def stepMap (C : Set D) (φ : D → Fin r → ℝ) (p : D) (N k : ℕ) : S → D → D := fun _ y => straightLineHomotopy C φ p ((k : ℝ) / N) y

theorem loc_pos (hA : Alg) (hC : IsCompact C) (hφ : Continuous φ) (hi : Set.InjOn φ C) (hp0 : p ∈ C)
    (hp : ∀ y ∈ C, segment ℝ (φ p) (φ y) ⊆ φ '' C) {q : ℕ} (g : AlexanderSpanierCochain₂ S D Λ (q + 1)) (σ : S) {δ : ℝ}
    (hδ : 0 < δ) (h : InZero C δ (dif (q + 1) g σ)) : ∃ k : AlexanderSpanierCochain₂ S D Λ q, ∃ η > 0, InZero C η ((g - dif q k) σ) := by
  obtain ⟨N, hN, η, hη, hest⟩ := homotopy_dist_estimate hC hφ hi hp0 hp hδ
  obtain ⟨-, -, -, hpm, hpr, -, -⟩ := hA S S D D Λ
  let u : ℕ → S → D → D := stepMap C φ p N
  let P := ∑ k ∈ Finset.range N, prism (u k) (u (k + 1)) q g
  let E := ∑ k ∈ Finset.range N, prism (u k) (u (k + 1)) (q + 1) (dif (q + 1) g)
  let G := pmap (u 0) (q + 1) g
  have h2 : pmap (u N) (q + 1) g - G = dif q P + E := by
    rw [← Finset.sum_range_sub (fun k => pmap (u k) (q + 1) g), map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hpr _ _ q g
  have h1 := dif_cone p G
  refine ⟨P + cone p G, η, hη, ?_⟩
  have key : g - dif q (P + cone p G) = (g - pmap (u N) (q + 1) g) + E + cone p (dif (q + 1) G) := by
    rw [map_add, eq_sub_of_add_eq h1, eq_sub_of_add_eq h2.symm]; abel
  intro x y hy hx
  rw [key]
  simp only [Pi.add_apply, Pi.sub_apply]
  have hN' : (N : ℝ) / N = 1 := div_self (by positivity)
  have e1 : pmap (u N) (q + 1) g σ x = g σ x := by
    show g σ (fun i => straightLineHomotopy C φ p ((N : ℝ) / N) (x i)) = g σ x
    rw [hN']; congr 1; funext i; exact hom_one hi hp (hx i).1
  have e2 : E σ x = 0 := by
    simp only [E, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    simp only [prism, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h _ (straightLineHomotopy C φ p (k / N) y) (hest k hk _ (Or.inl rfl) y hy y hy (by simp [hη])).1, mul_zero]
    intro j
    split_ifs
    · exact hest k hk _ (Or.inl rfl) y hy _ (hx _).1 (hx _).2
    · exact hest k hk _ (Or.inr (by push_cast; ring)) y hy _ (hx _).1 (hx _).2
  have e3 : cone p (dif (q + 1) G) σ x = 0 := by
    simp only [cone, G, hpm]
    have hm := (hom_mem hp le_rfl zero_le_one hp0).1
    have : (fun i => u 0 σ ((Fin.cons p x : Fin (q + 3) → D) i)) = fun _ => straightLineHomotopy C φ p 0 p := by
      funext i
      have hc : (Fin.cons p x : Fin (q + 3) → D) i ∈ C := Fin.cases hp0 (fun j => (hx j).1) i
      show straightLineHomotopy C φ p (((0 : ℕ) : ℝ) / N) _ = _
      rw [Nat.cast_zero, zero_div, hom_zero hi hp0 hp hc, hom_zero hi hp0 hp hp0]
    show dif (q + 1) g σ (fun i => u 0 σ ((Fin.cons p x : Fin (q + 3) → D) i)) = 0
    rw [this]
    exact h _ _ hm fun _ => ⟨hm, by simp [hδ]⟩
  rw [e1, e2, e3]; simp

theorem loc_zero (hC : IsCompact C) (hφ : Continuous φ) (hi : Set.InjOn φ C) (hp0 : p ∈ C)
    (hp : ∀ y ∈ C, segment ℝ (φ p) (φ y) ⊆ φ '' C) (g : AlexanderSpanierCochain₂ S D Λ 0) (σ : S) {δ : ℝ}
    (hδ : 0 < δ) (h : InZero C δ (dif 0 g σ)) : ∀ y ∈ C, g σ (fun _ => y) = g σ (fun _ => p) := by
  obtain ⟨N, hN, η, hη, hest⟩ := homotopy_dist_estimate hC hφ hi hp0 hp hδ
  intro y hy
  have step : ∀ k ≤ N, g σ (fun _ => straightLineHomotopy C φ p ((k : ℝ) / N) y) = g σ (fun _ => p) := by
    intro k
    induction k with
    | zero => intro _; simp [hom_zero hi hp0 hp hy]
    | succ k ih =>
      intro hk
      have hk' : k < N := hk
      obtain ⟨hm1, hd1⟩ := hest k hk' _ (Or.inr rfl) y hy y hy (by simp [hη])
      obtain ⟨hm0, -⟩ := hest k hk' _ (Or.inl rfl) y hy y hy (by simp [hη])
      have hz := h ![straightLineHomotopy C φ p (k / N) y, straightLineHomotopy C φ p ((k + 1) / N) y] (straightLineHomotopy C φ p (k / N) y) hm0
        (by intro i; fin_cases i <;> simp [hm0, hm1, hd1, hδ])
      simp [dif, Fin.sum_univ_two] at hz
      have e : (fun j : Fin 1 => ![straightLineHomotopy C φ p (k / N) y, straightLineHomotopy C φ p ((k + 1) / N) y] (Fin.succAbove 1 j)) =
          fun _ => straightLineHomotopy C φ p (k / N) y := by
        funext j; fin_cases j; rfl
      rw [e, ← sub_eq_add_neg, sub_eq_zero, ih hk'.le] at hz
      rw [← hz]; push_cast; rfl
  have := step N le_rfl
  rwa [div_self (by positivity : (N : ℝ) ≠ 0), hom_one hi hp hy] at this

end ArithmeticGroupCohomology.Top.StarShapedAcyclicity
end
end
section
open Topology Filter Metric
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.StarShapedAcyclicity
open ArithmeticGroupCohomology.Top
variable {D : Type} [MetricSpace D] {Λ : Type} [Zero Λ]

theorem ev_iff {q : ℕ} (F : (Fin (q + 1) → D) → Λ) (y : D) :
    (∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y), F x = 0) ↔
      ∃ ε > 0, ∀ x : Fin (q + 1) → D, (∀ i, dist (x i) y < ε) → F x = 0 := by
  rw [Metric.eventually_nhds_iff]
  refine exists_congr fun ε => and_congr_right fun hε => forall_congr' fun x => ?_
  rw [dist_pi_lt_iff hε]

theorem near_of_ev {V K : Set D} (hK : IsCompact K) (hKV : K ⊆ V) {q : ℕ} (F : (Fin (q + 1) → D) → Λ)
    (hF : ∀ y ∈ V, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y), F x = 0) :
    ∃ δ > 0, ∀ x : Fin (q + 1) → D, ∀ y ∈ K, (∀ i, dist (x i) y < δ) → F x = 0 := by
  have h1 : ∀ y : K, ∃ ε > 0, ∀ x : Fin (q + 1) → D, (∀ i, dist (x i) y < ε) → F x = 0 :=
    fun y => (ev_iff F y).1 (hF y (hKV y.2))
  choose ε hε0 hε using h1
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric hK (c := fun y : K => ball (y : D) (ε y))
    (fun _ => isOpen_ball) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hε0 _)⟩)
  refine ⟨δ, hδ, fun x y hy hx => ?_⟩
  obtain ⟨z, hz⟩ := hL y hy
  exact hε z x fun i => hz (mem_ball.2 (hx i))

theorem exists_radius_eq_zero_near_of_inZero {C K : Set D} (hK : IsCompact K) (hKC : K ⊆ interior C) {q : ℕ} {F : (Fin (q + 1) → D) → Λ}
    {δ : ℝ} (hδ : 0 < δ) (hF : InZero C δ F) :
    ∃ ρ > 0, ∀ x : Fin (q + 1) → D, ∀ y ∈ K, (∀ i, dist (x i) y < ρ) → F x = 0 := by
  obtain ⟨ρ, hρ, hth⟩ := hK.exists_thickening_subset_open isOpen_interior hKC
  refine ⟨min δ ρ, lt_min hδ hρ, fun x y hy hx => hF x y (interior_subset (hKC hy)) fun i => ⟨?_, ?_⟩⟩
  · exact interior_subset (hth (ball_subset_thickening hy ρ (mem_ball.2 ((hx i).trans_le (min_le_right _ _)))))
  · exact (hx i).trans_le (min_le_left _ _)

end ArithmeticGroupCohomology.Top.StarShapedAcyclicity
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.StarShapedAcyclicity
open ArithmeticGroupCohomology.Top
variable {D : Type} [MetricSpace D] {S Λ : Type} [CommRing Λ]

theorem inZero_mono {C C' : Set D} (h : C ⊆ C') {δ : ℝ} {q : ℕ} {F : (Fin (q + 1) → D) → Λ} (hF : InZero C' δ F) :
    InZero C δ F :=
  fun x y hy hx => hF x y (h hy) fun i => ⟨h (hx i).1, (hx i).2⟩

theorem inZero_min_sub {C : Set D} {δ δ' : ℝ} {q : ℕ} {F G : (Fin (q + 1) → D) → Λ} (hF : InZero C δ F) (hG : InZero C δ' G) :
    InZero C (min δ δ') (F - G) := fun x y hy hx => by
  simp only [Pi.sub_apply]
  rw [hF x y hy fun i => ⟨(hx i).1, (hx i).2.trans_le (min_le_left _ _)⟩,
    hG x y hy fun i => ⟨(hx i).1, (hx i).2.trans_le (min_le_right _ _)⟩, sub_zero]

theorem exists_inZero_of_eventually_eq_zero {V C : Set D} (hC : IsCompact C) (hCV : C ⊆ V) {q : ℕ} {F : (Fin (q + 1) → D) → Λ}
    (hF : ∀ y ∈ V, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y), F x = 0) : ∃ δ > 0, InZero C δ F := by
  obtain ⟨δ, hδ, h⟩ := near_of_ev hC hCV F hF
  exact ⟨δ, hδ, fun x y hy hx => h x y hy fun i => (hx i).2⟩

theorem fixPrim (hA : Alg) {V C : Set D} (hC : Good V C) {q : ℕ} (σ : S) (a b : AlexanderSpanierCochain₂ S D Λ q) {δ : ℝ} (hδ : 0 < δ)
    (hab : InZero C δ (dif q (b - a) σ)) : ∃ b', dif q b' = dif q b ∧ ∃ ρ > 0, InZero C ρ ((b' - a) σ) := by
  obtain ⟨hCc, -, r, φ, hφ, hi, p, hp0, hp⟩ := hC
  cases q with
  | zero =>
    have hc := loc_zero hCc hφ hi hp0 hp (b - a) σ hδ hab
    refine ⟨b - fun _ _ => (b - a) σ (fun _ => p), ?_, 1, one_pos, fun x y hy hx => ?_⟩
    · rw [map_sub, sub_eq_self]; funext σ' x; simp [dif, Fin.sum_univ_two]
    · have hx' : x = fun _ => x 0 := by funext i; fin_cases i; rfl
      have := hc (x 0) (hx 0).1
      rw [← hx'] at this
      simp only [Pi.sub_apply] at this ⊢
      linear_combination this
  | succ q' =>
    obtain ⟨e, η, hη, he⟩ := loc_pos hA hCc hφ hi hp0 hp (b - a) σ hδ hab
    refine ⟨b - dif q' e, ?_, η, hη, ?_⟩
    · rw [map_sub, (hA S S D D Λ).1 q' e, sub_zero]
    · have : b - dif q' e - a = b - a - dif q' e := by abel
      rw [this]; exact he

theorem glue_zero {V : Set D} (hV : IsOpen V) (hH : ∀ K, IsCompact K → K ⊆ V → StarHull V K) {y0 : D}
    (hy0 : y0 ∈ V) (g : AlexanderSpanierCochain₂ S D Λ 0) (σ : S)
    (hg : ∀ y ∈ V, ∀ᶠ x in 𝓝 (fun _ : Fin (0 + 1 + 1) => y), dif 0 g σ x = 0) :
    ∀ y ∈ V, ∀ᶠ x in 𝓝 (fun _ : Fin (0 + 1) => y), g σ x - g σ (fun _ => y0) = 0 := by
  have hc : ∀ z ∈ V, g σ (fun _ => z) = g σ (fun _ => y0) := by
    intro z hz
    obtain ⟨C, hC, hKC, hCV, r, φ, hφ, p, hp0, hp⟩ :=
      hH {z, y0} (isCompact_singleton.insert z) (by simp [Set.insert_subset_iff, hz, hy0])
    obtain ⟨δ, hδ, h⟩ := exists_inZero_of_eventually_eq_zero hC hCV hg
    have h1 := loc_zero hC hφ.continuous hφ.injective.injOn hp0 hp g σ hδ h
    rw [h1 z (hKC (by simp)), h1 y0 (hKC (by simp))]
  intro y hy
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV y hy
  refine (ev_iff _ y).2 ⟨ε, hε, fun x hx => ?_⟩
  have hx' : x = fun _ => x 0 := by funext i; fin_cases i; rfl
  rw [hx', hc _ (hb (Metric.mem_ball.2 (hx 0))), sub_self]

end ArithmeticGroupCohomology.Top.StarShapedAcyclicity
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.StarShapedAcyclicity
open ArithmeticGroupCohomology.Top
variable {D : Type} [MetricSpace D] {S Λ : Type} [CommRing Λ]

theorem glue_pos (hA : Alg) {V : Set D} {Cs : ℕ → Set D} (hG : ∀ n, Good V (Cs n))
    (hI : ∀ n, Cs n ⊆ interior (Cs (n + 1))) (hU : ∀ y ∈ V, ∃ n, y ∈ Cs n) {q : ℕ} (g : AlexanderSpanierCochain₂ S D Λ (q + 1))
    (σ : S) (hg : ∀ y ∈ V, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1 + 1 + 1) => y), dif (q + 1) g σ x = 0) :
    ∃ k : AlexanderSpanierCochain₂ S D Λ q, ∀ y ∈ V, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1 + 1) => y), (g - dif q k) σ x = 0 := by
  have loc : ∀ n, ∃ k : AlexanderSpanierCochain₂ S D Λ q, ∃ η > 0, InZero (Cs n) η ((g - dif q k) σ) := by
    intro n
    obtain ⟨hCc, hCV, r, φ, hφ, hi, p, hp0, hp⟩ := hG n
    obtain ⟨δ, hδ, h⟩ := exists_inZero_of_eventually_eq_zero hCc hCV hg
    exact loc_pos hA hCc hφ hi hp0 hp g σ hδ h
  have hsub : ∀ n, Cs n ⊆ Cs (n + 1) := fun n => (hI n).trans interior_subset
  have ext : ∀ n (a : AlexanderSpanierCochain₂ S D Λ q), (∃ η > 0, InZero (Cs n) η ((g - dif q a) σ)) →
      ∃ b : AlexanderSpanierCochain₂ S D Λ q, (∃ η > 0, InZero (Cs (n + 1)) η ((g - dif q b) σ)) ∧
        ∃ ρ > 0, InZero (Cs n) ρ ((b - a) σ) := by
    rintro n a ⟨η, hη, ha⟩
    obtain ⟨b, η', hη', hb⟩ := loc (n + 1)
    have hd : InZero (Cs n) (min η η') (dif q (b - a) σ) := by
      have := inZero_min_sub ha (inZero_mono (hsub n) hb)
      have e : (g - dif q a) σ - (g - dif q b) σ = dif q (b - a) σ := by
        rw [map_sub]; funext x; simp only [Pi.sub_apply]; ring
      rwa [e] at this
    obtain ⟨b', hb', ρ, hρ, hr⟩ := fixPrim hA (hG n) σ a b (lt_min hη hη') hd
    exact ⟨b', ⟨η', hη', by rwa [hb']⟩, ρ, hρ, hr⟩
  choose! nxt hnxt using ext
  obtain ⟨k0, hk0⟩ := loc 0
  let kk : ℕ → AlexanderSpanierCochain₂ S D Λ q := fun n => Nat.rec k0 (fun n a => nxt n a) n
  have hkk : ∀ n, ∃ η > 0, InZero (Cs n) η ((g - dif q (kk n)) σ) := by
    intro n
    induction n with
    | zero => exact hk0
    | succ n ih => exact (hnxt n (kk n) ih).1
  have hstep : ∀ n, ∃ ρ > 0, InZero (Cs n) ρ ((kk (n + 1) - kk n) σ) := fun n => (hnxt n (kk n) (hkk n)).2
  classical
  let idx : D → ℕ := fun z => if h : ∃ n, z ∈ Cs n then Nat.find h + 1 else 0
  refine ⟨(fun σ' x => kk (idx (x 0)) σ' x : AlexanderSpanierCochain₂ S D Λ q), fun y hy => ?_⟩
  have hex : ∃ n, y ∈ Cs n := hU y hy
  have hW : IsOpen (interior (Cs (Nat.find hex + 1)) ∩ ⋂ m ∈ Finset.range (Nat.find hex), (Cs m)ᶜ) :=
    isOpen_interior.inter (isOpen_biInter_finset fun m _ => (hG m).1.isClosed.isOpen_compl)
  have hyW : y ∈ interior (Cs (Nat.find hex + 1)) ∩ ⋂ m ∈ Finset.range (Nat.find hex), (Cs m)ᶜ :=
    ⟨hI _ (Nat.find_spec hex), Set.mem_iInter₂.2 fun m hm => Nat.find_min hex (Finset.mem_range.1 hm)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW y hyW
  obtain ⟨ρ, hρ, hρz⟩ := hstep (Nat.find hex + 1)
  obtain ⟨η, hη, hηz⟩ := hkk (Nat.find hex + 1)
  have hidx : ∀ z, dist z y < ε → idx z = Nat.find hex + 1 ∨ idx z = Nat.find hex + 1 + 1 := by
    intro z hz
    obtain ⟨h1, h2⟩ := hball (Metric.mem_ball.2 hz)
    have hz' : ∃ n, z ∈ Cs n := ⟨_, interior_subset h1⟩
    have hle : Nat.find hz' ≤ Nat.find hex + 1 := Nat.find_min' hz' (interior_subset h1)
    have hge : Nat.find hex ≤ Nat.find hz' := by
      by_contra hlt'
      have hlt := not_le.1 hlt'
      exact Set.mem_iInter₂.1 h2 _ (Finset.mem_range.2 hlt) (Nat.find_spec hz')
    simp only [idx, dif_pos hz']
    omega
  refine (ev_iff _ y).2 ⟨min ε (min ρ η), by positivity, fun x hx => ?_⟩
  have hx1 : ∀ l, dist (x l) y < ε := fun l => (hx l).trans_le (min_le_left _ _)
  have hxC : ∀ l, x l ∈ Cs (Nat.find hex + 1) := fun l => interior_subset (hball (Metric.mem_ball.2 (hx1 l))).1
  have hyC : y ∈ Cs (Nat.find hex + 1) := hsub _ (Nat.find_spec hex)
  have hk : ∀ z : Fin (q + 1) → D, (∀ l, ∃ l', z l = x l') → kk (idx (z 0)) σ z = kk (Nat.find hex + 1) σ z := by
    intro z hz
    obtain ⟨l0, hl0⟩ := hz 0
    rcases hidx (z 0) (by rw [hl0]; exact hx1 l0) with h | h
    · rw [h]
    · rw [h]
      have := hρz z y hyC fun l => by
        obtain ⟨l', hl'⟩ := hz l
        rw [hl']
        exact ⟨hxC l', (hx l').trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
      simpa [sub_eq_zero] using this
  have hd : dif q (fun σ' x => kk (idx (x 0)) σ' x : AlexanderSpanierCochain₂ S D Λ q) σ x = dif q (kk (Nat.find hex + 1)) σ x := by
    simp only [dif, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hk _ fun l' => ⟨_, rfl⟩]
  have := hηz x y hyC fun l => ⟨hxC l, (hx l).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  simp only [Pi.sub_apply] at this ⊢
  rw [hd]
  exact this

end ArithmeticGroupCohomology.Top.StarShapedAcyclicity
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.StarShapedAcyclicity
open ArithmeticGroupCohomology.Top

theorem deg0 {S D Λ : Type} [CommRing Λ] [TopologicalSpace D] (U : Set (S × D)) (hne : ∀ σ, ∃ x, (σ, x) ∈ U)
    (f : AlexanderSpanierCochain₂ S D Λ 0) (hf : f ∈ van Λ U 0) (hd : dif 0 f = 0) : f = 0 := by
  funext σ z
  obtain ⟨x0, hx0⟩ := hne σ
  have h0 : f σ (fun _ => x0) = 0 := (hf (σ, x0) hx0).self_of_nhds
  have h1 : dif 0 f σ ![x0, z 0] = 0 := by rw [hd]; rfl
  simp [dif, Fin.sum_univ_two] at h1
  have e1 : (fun j : Fin 1 => ![x0, z 0] (Fin.succAbove 1 j)) = fun _ => x0 := by funext j; fin_cases j; rfl
  have hz : z = fun _ => z 0 := by funext j; fin_cases j; rfl
  rw [e1, h0, neg_zero, add_zero] at h1
  rw [hz]; exact h1

theorem acyc_of_alg (hA : Alg) : Acyc := by
  intro S D Λ _ _ _ _ _ U hU hne hH
  letI : MetricSpace D := TopologicalSpace.metrizableSpaceMetric D
  intro q f hf
  obtain ⟨hfv, hfd⟩ := hf
  have hfd' : dif q f = 0 := hfd
  cases q with
  | zero => exact (Submodule.mem_bot _).2 (deg0 U hne f hfv hfd')
  | succ m =>
    refine Submodule.mem_map.2 ?_
    rcases isEmpty_or_nonempty D with hD | ⟨⟨a⟩⟩
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      funext σ x
      exact (hD.false (x 0)).elim
    have hc : dif m (cone a f) = f := by
      have := dif_cone a f
      rw [hfd'] at this
      have h0 : cone a (0 : AlexanderSpanierCochain₂ S D Λ (m + 1 + 1)) = 0 := rfl
      rwa [h0, add_zero] at this
    have hg : ∀ σ, ∀ y ∈ {x | (σ, x) ∈ U}, ∀ᶠ x in 𝓝 (fun _ : Fin (m + 1 + 1) => y), dif m (cone a f) σ x = 0 := by
      intro σ y hy
      rw [hc]
      exact hfv (σ, y) hy
    cases m with
    | zero =>
      choose y0 hy0 using hne
      refine ⟨cone a f - fun σ _ => cone a f σ (fun _ => y0 σ), fun p hp => ?_, ?_⟩
      · exact glue_zero (hU p.1) (hH p.1) (hy0 p.1) (cone a f) p.1 (hg p.1) p.2 hp
      · rw [map_sub, hc, sub_eq_self]
        funext σ x
        simp [dif, Fin.sum_univ_two]
    | succ m' =>
      have key : ∀ σ, ∃ k : AlexanderSpanierCochain₂ S D Λ m', ∀ y ∈ {x | (σ, x) ∈ U},
          ∀ᶠ x in 𝓝 (fun _ : Fin (m' + 1 + 1) => y), (cone a f - dif m' k) σ x = 0 := by
        intro σ
        obtain ⟨Cs, hG, hI, hUn⟩ := chain (hU σ) (hH σ)
        exact glue_pos hA hG hI hUn (cone a f) σ (hg σ)
      choose k hk using key
      refine ⟨cone a f - dif m' (fun σ => k σ σ), fun p hp => hk p.1 p.2 hp, ?_⟩
      rw [map_sub, hc, (hA S S D D Λ).1 m' _, sub_zero]

end ArithmeticGroupCohomology.Top.StarShapedAcyclicity
end
end
section
namespace ArithmeticGroupCohomology.Top

theorem acyc : Acyc := StarShapedAcyclicity.acyc_of_alg alg

end ArithmeticGroupCohomology.Top

end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top
namespace SmallZeroCochains

variable {D Λ : Type} [CommRing Λ] [TopologicalSpace D] {n : ℕ} {B : Set (Set D)} {ω : AlexanderSpanierCochain₂ Unit D Λ n}

theorem gen_univ (h : CompactSupportCohomology Λ n B ω) (hU : Set.univ ∈ B) {c : AlexanderSpanierCochain₂ Unit D Λ n}
    (hc : c ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n) : ∃ r : Λ, c - r • ω ∈ coboundaryFamily₂ (compactSupportCochains Λ (Set.univ : Set D)) n := by
  obtain ⟨-, ωV, -, hd, hgen⟩ := h.box _ hU
  obtain ⟨r, hr⟩ := hgen c hc
  refine ⟨r, ?_⟩
  have e : c - r • ω = (c - r • ωV) + r • (ωV - ω) := by rw [smul_sub]; abel
  rw [e]
  exact add_mem hr (Submodule.smul_mem _ _ hd)

theorem uniq_r (h : CompactSupportCohomology Λ n B ω) {c : AlexanderSpanierCochain₂ Unit D Λ n} {r s : Λ}
    (hr : c - r • ω ∈ coboundaryFamily₂ (compactSupportCochains Λ (Set.univ : Set D)) n) (hs : c - s • ω ∈ coboundaryFamily₂ (compactSupportCochains Λ (Set.univ : Set D)) n) :
    r = s := by
  have := h.free (s - r) (by
    have e : (s - r) • ω = (c - r • ω) - (c - s • ω) := by rw [sub_smul]; abel
    rw [e]; exact sub_mem hr hs)
  exact (sub_eq_zero.1 this).symm

def coef (h : CompactSupportCohomology Λ n B ω) (hU : Set.univ ∈ B) (c : cyc (compactSupportCochains Λ (Set.univ : Set D)) n) : Λ :=
  Classical.choose (gen_univ h hU c.2)

theorem coef_spec (h : CompactSupportCohomology Λ n B ω) (hU : Set.univ ∈ B) (c : cyc (compactSupportCochains Λ (Set.univ : Set D)) n) :
    (c : AlexanderSpanierCochain₂ Unit D Λ n) - coef h hU c • ω ∈ coboundaryFamily₂ (compactSupportCochains Λ (Set.univ : Set D)) n :=
  Classical.choose_spec (gen_univ h hU c.2)

def cocycleCoefficient (h : CompactSupportCohomology Λ n B ω) (hU : Set.univ ∈ B) : cyc (compactSupportCochains Λ (Set.univ : Set D)) n →ₗ[Λ] Λ where
  toFun := coef h hU
  map_add' c d := by
    refine uniq_r h (coef_spec h hU (c + d)) ?_
    have e : ((c + d : cyc (compactSupportCochains Λ (Set.univ : Set D)) n) : AlexanderSpanierCochain₂ Unit D Λ n) - (coef h hU c + coef h hU d) • ω =
        ((c : AlexanderSpanierCochain₂ Unit D Λ n) - coef h hU c • ω) + ((d : AlexanderSpanierCochain₂ Unit D Λ n) - coef h hU d • ω) := by
      rw [Submodule.coe_add, add_smul]; abel
    rw [e]
    exact add_mem (coef_spec h hU c) (coef_spec h hU d)
  map_smul' r c := by
    refine uniq_r h (coef_spec h hU (r • c)) ?_
    have e : ((r • c : cyc (compactSupportCochains Λ (Set.univ : Set D)) n) : AlexanderSpanierCochain₂ Unit D Λ n) - (r • coef h hU c) • ω =
        r • ((c : AlexanderSpanierCochain₂ Unit D Λ n) - coef h hU c • ω) := by
      rw [Submodule.coe_smul, smul_sub, smul_eq_mul, mul_smul]
    simp only [RingHom.id_apply]
    rw [e]
    exact Submodule.smul_mem _ _ (coef_spec h hU c)

theorem cocycleCoefficient_eq_of_sub_smul_mem_bnd (h : CompactSupportCohomology Λ n B ω) (hU : Set.univ ∈ B) {c : AlexanderSpanierCochain₂ Unit D Λ n}
    (hc : c ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n) {r : Λ}
    (hr : c - r • ω ∈ coboundaryFamily₂ (compactSupportCochains Λ (Set.univ : Set D)) n) : cocycleCoefficient h hU ⟨c, hc⟩ = r :=
  uniq_r h (coef_spec h hU ⟨c, hc⟩) hr

theorem compactSupportCochains_le_univ (V : Set D) (q : ℕ) : compactSupportCochains Λ V q ≤ compactSupportCochains Λ (Set.univ : Set D) q := fun _ hf => by
  obtain ⟨C, h1, -, h3⟩ := mem_compactSupportCochains₂.1 hf
  exact mem_compactSupportCochains₂.2 ⟨C, h1, Set.subset_univ _, h3⟩

theorem box_of (hA : Alg) (hAc : Acyc) : Box := by
  intro D Λ _ _ n e
  obtain ⟨ω, h⟩ := compactSupportCohomology_cell (Λ := Λ) hA hAc e
  have hU : (Set.univ : Set D) ∈ (fun V => (e : D → Fin n → ℝ) ⁻¹' V) '' OpenBoxes n := box_mem e (Or.inl rfl)
  have hb : ∀ (V : Set D) q, coboundaryFamily₂ (compactSupportCochains Λ V) q ≤ coboundaryFamily₂ (compactSupportCochains Λ (Set.univ : Set D)) q :=
    fun V => bnd_le_bnd_of_le (compactSupportCochains_le_univ V)
  refine ⟨cocycleCoefficient h hU, ⟨?_, ?_, ?_, ?_, ?_⟩, fun g => ?_⟩
  · intro c hc hv
    refine cocycleCoefficient_eq_of_sub_smul_mem_bnd h hU hc ?_
    rw [zero_smul, sub_zero]
    exact h.locallyZeroMemCoboundary c ⟨hv, hc.2⟩
  · intro c hc hb'
    refine cocycleCoefficient_eq_of_sub_smul_mem_bnd h hU hc ?_
    rwa [zero_smul, sub_zero]
  · intro V hV q hq
    exact (h.box V (box_mem e hV)).1 q hq
  · intro V hV c hc hcV h0
    obtain ⟨-, ωV, hωV, hd, hgen⟩ := h.box V (box_mem e hV)
    obtain ⟨r, hr⟩ := hgen c ⟨hcV, hc.2⟩
    have e1 : c - r • ω = (c - r • ωV) + r • (ωV - ω) := by rw [smul_sub]; abel
    have hr2 : c - r • ω ∈ coboundaryFamily₂ (compactSupportCochains Λ (Set.univ : Set D)) n := by
      rw [e1]; exact add_mem (hb V n hr) (Submodule.smul_mem _ _ hd)
    have hr0 : r = 0 := by
      have := cocycleCoefficient_eq_of_sub_smul_mem_bnd h hU hc hr2
      rw [h0] at this; exact this.symm
    rw [hr0, zero_smul, sub_zero] at hr
    exact hr
  · intro V hV
    obtain ⟨-, ωV, hωV, hd, -⟩ := h.box V (box_mem e hV)
    refine ⟨ωV, ⟨compactSupportCochains_le_univ V n hωV.1, hωV.2⟩, hωV.1, cocycleCoefficient_eq_of_sub_smul_mem_bnd h hU _ ?_⟩
    rwa [one_smul]
  · have hω' : pmap (fun _ => (g : D → D)) n ω ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n := by
      have := pmap_mem_cyc_compactSupportCochains g hA h.cyc0
      rwa [Set.preimage_univ] at this
    refine ⟨cocycleCoefficient h hU ⟨_, hω'⟩, fun c c' hc hc' hcc => ?_⟩
    have hcc' : c' = pmap (fun _ => (g : D → D)) n c := hcc
    have s1 : c - cocycleCoefficient h hU ⟨c, hc⟩ • ω ∈ coboundaryFamily₂ (compactSupportCochains Λ (Set.univ : Set D)) n := coef_spec h hU ⟨c, hc⟩
    have s2 : pmap (fun _ => (g : D → D)) n ω - cocycleCoefficient h hU ⟨_, hω'⟩ • ω ∈ coboundaryFamily₂ (compactSupportCochains Λ (Set.univ : Set D)) n :=
      coef_spec h hU ⟨_, hω'⟩
    have s3 := pmap_mem_bnd_cpt0_preimage g hA s1
    rw [Set.preimage_univ, map_sub, map_smul, ← hcc'] at s3
    refine cocycleCoefficient_eq_of_sub_smul_mem_bnd h hU hc' ?_
    have e1 : c' - (cocycleCoefficient h hU ⟨_, hω'⟩ * cocycleCoefficient h hU ⟨c, hc⟩) • ω =
        (c' - cocycleCoefficient h hU ⟨c, hc⟩ • pmap (fun _ => (g : D → D)) n ω) +
          cocycleCoefficient h hU ⟨c, hc⟩ • (pmap (fun _ => (g : D → D)) n ω - cocycleCoefficient h hU ⟨_, hω'⟩ • ω) := by
      rw [smul_sub, smul_smul, mul_comm (cocycleCoefficient h hU ⟨c, hc⟩)]; abel
    rw [e1]
    exact add_mem s3 (Submodule.smul_mem _ _ s2)

end SmallZeroCochains

theorem box : Box := SmallZeroCochains.box_of alg acyc

end ArithmeticGroupCohomology.Top

end
end
