import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.CircleCocycles
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.PlaceValues
section
open CategoryTheory EtaleCohomologyTheory Set
noncomputable section
namespace UniformisedCohomology
set_option linter.style.haveILetI false
variable {Λ : Type} [CommRing Λ] {M : ModuleCat.{0} Λ}
variable {X : Type} [TopologicalSpace X] [CHaus X]

def sinc {A B : Set X} (h : A ⊆ B) : C(A, B) := ⟨Set.inclusion h, continuous_inclusion h⟩

theorem incl_sinc {A B : Set X} (h : A ⊆ B) : (incl B).comp (sinc h) = incl A := rfl

theorem pullback_incl_eq_zero_of_subset {A B : Set X} (h : A ⊆ B) {q : ℤ} (c : ConstantCohomology M X q) (hc : plb (incl B) c = 0) :
    plb (incl A) c = 0 := cohomologyPullback_eq_zero_of_factor _ _ _ (incl_sinc h) c hc

theorem cohomology_eq_zero_of_totallyDisconnected (h0 : CohDimTotallyDisconnected Λ) (Y : Type) [TopologicalSpace Y] [CHaus Y] [TotallyDisconnectedSpace Y] {q : ℤ}
    (hq : 0 < q) (c : ConstantCohomology M Y q) : c = 0 :=
  @Subsingleton.elim _ (h0 Y _ q hq) c 0

theorem near (hTA : CohomologyTautness Λ) (S : Set X) (hS : IsClosed S) {q : ℤ} (c : ConstantCohomology M X q) (hc : plb (incl S) c = 0) :
    ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧ ∀ P : Set X, IsClosed P → P ⊆ U → plb (incl P) c = 0 := by
  haveI : CHaus S := CHaus.closed hS
  obtain ⟨U, hU, hSU, hW⟩ := hTA X S (incl S) (ConstantCoefficientComplex M X) q c Subtype.val_injective (bounded_single₂ _)
    ((cart_act_eq_zero_iff_pullback_eq_zero _ c).2 hc)
  refine ⟨U, hU, fun x hx => hSU ⟨⟨x, hx⟩, rfl⟩, fun P hP hPU => ?_⟩
  haveI : CHaus P := CHaus.closed hP
  exact (cart_act_eq_zero_iff_pullback_eq_zero _ c).1 (hW P (incl P) (by rintro _ ⟨p, rfl⟩; exact hPU p.2))

theorem mvSub (hMV : ClosedMayerVietoris Λ) (A B : Set X) (hA : IsClosed A) (hB : IsClosed B) (q : ℤ) (c : ConstantCohomology M X (q + 1))
    (hcA : plb (incl A) c = 0) (hcB : plb (incl B) c = 0)
    (hext : ∀ η : ConstantCohomology M (A ∩ B : Set X) q, ∃ (x : ConstantCohomology M A q) (y : ConstantCohomology M B q),
      η = plb (sinc inter_subset_left) x - plb (sinc inter_subset_right) y) :
    plb (incl (A ∪ B)) c = 0 := by
  haveI : CHaus (A ∪ B : Set X) := CHaus.closed (hA.union hB)
  haveI : CHaus A := CHaus.closed hA
  haveI : CHaus B := CHaus.closed hB
  haveI : CHaus (A ∩ B : Set X) := CHaus.closed (hA.inter hB)
  let A' : Set (A ∪ B : Set X) := {p | p.1 ∈ A}
  let B' : Set (A ∪ B : Set X) := {p | p.1 ∈ B}
  have hA' : IsClosed A' := hA.preimage continuous_subtype_val
  have hB' : IsClosed B' := hB.preimage continuous_subtype_val
  have hU : A' ∪ B' = univ := by
    ext p; simp only [mem_union, mem_univ, iff_true]; exact p.2
  have hcA' : plb (incl A') (plb (incl (A ∪ B)) c) = 0 := by
    rw [← cohomologyPullback_comp]
    exact cohomologyPullback_eq_zero_of_factor (T'' := A') (incl A) ⟨fun p => ⟨p.1.1, p.2⟩, by fun_prop⟩ ((incl (A ∪ B)).comp (incl A'))
      (ContinuousMap.ext fun _ => rfl) c hcA
  have hcB' : plb (incl B') (plb (incl (A ∪ B)) c) = 0 := by
    rw [← cohomologyPullback_comp]
    exact cohomologyPullback_eq_zero_of_factor (T'' := B') (incl B) ⟨fun p => ⟨p.1.1, p.2⟩, by fun_prop⟩ ((incl (A ∪ B)).comp (incl B'))
      (ContinuousMap.ext fun _ => rfl) c hcB
  obtain ⟨η, hη⟩ := hMV (A ∪ B : Set X) A' B' (ConstantCoefficientComplex M (A ∪ B : Set X)) q (plb (incl (A ∪ B)) c) hA' hB' hU (bounded_single₂ _) ((cart_act_eq_zero_iff_pullback_eq_zero _ (plb (incl (A ∪ B)) c)).2 hcA')
    ((cart_act_eq_zero_iff_pullback_eq_zero _ (plb (incl (A ∪ B)) c)).2 hcB')
  let κ : C((A ∩ B : Set X), (A ∪ B : Set X)) := ⟨fun p => ⟨p.1, Or.inl p.2.1⟩, by fun_prop⟩
  let ψ : C((A ∩ B : Set X), (A' ∩ B' : Set (A ∪ B : Set X))) := ⟨fun p => ⟨κ p, p.2.1, p.2.2⟩, by fun_prop⟩
  let α : C(A, (A ∪ B : Set X)) := ⟨fun p => ⟨p.1, Or.inl p.2⟩, by fun_prop⟩
  let β : C(B, (A ∪ B : Set X)) := ⟨fun p => ⟨p.1, Or.inr p.2⟩, by fun_prop⟩
  have hψ : spc ψ ≫ spc (incl (A' ∩ B')) = spc ((ContinuousMap.id (A ∪ B : Set X)).comp κ) := by rw [spc_comp_spc]; rfl
  obtain ⟨x₀, y₀, hxy⟩ := hext (plb ψ (pullbackClassTransport _ η))
  obtain ⟨x, hx⟩ := (tra_bijective (M := M) ((ContinuousMap.id (A ∪ B : Set X)).comp α) q).2 x₀
  obtain ⟨y, hy⟩ := (tra_bijective (M := M) ((ContinuousMap.id (A ∪ B : Set X)).comp β) q).2 y₀
  have key := hη (A ∪ B : Set X) (A ∩ B : Set X) A B (ContinuousMap.id (A ∪ B : Set X)) κ ψ α β (sinc inter_subset_left)
    (sinc inter_subset_right)
    (fun p p' h => Subtype.ext (congrArg (fun t : (A ∪ B : Set X) => t.1) h))
    (by ext p; simp only [mem_range, mem_preimage, ContinuousMap.id_apply]
        exact ⟨by rintro ⟨r, rfl⟩; exact r.2, fun h => ⟨⟨p.1, h⟩, rfl⟩⟩)
    (fun p p' h => Subtype.ext (congrArg (fun t : (A ∪ B : Set X) => t.1) h))
    (by ext p; simp only [mem_range, mem_preimage, ContinuousMap.id_apply]
        exact ⟨by rintro ⟨r, rfl⟩; exact r.2, fun h => ⟨⟨p.1, h⟩, rfl⟩⟩)
    (fun p p' h => Subtype.ext (congrArg (fun t : (A ∪ B : Set X) => t.1) h))
    (by ext p; simp only [mem_range, mem_preimage, ContinuousMap.id_apply]
        exact ⟨by rintro ⟨r, rfl⟩; exact r.2, fun h => ⟨⟨p.1, h⟩, rfl⟩⟩)
    rfl rfl hψ x y (by
      apply (tra_bijective (M := M) ((ContinuousMap.id (A ∪ B : Set X)).comp κ) q).1
      rw [tra_map_sub, tra_res_eq_plb, tra_res_eq_plb, tra_res_eq_plb, hx, hy, ← hxy])
  rw [cart_act_eq_zero_iff_pullback_eq_zero, cohomologyPullback_id] at key
  exact key
end UniformisedCohomology
end
end
section
open CategoryTheory EtaleCohomologyTheory Set
noncomputable section
namespace UniformisedCohomology
set_option linter.style.haveILetI false
variable {Λ : Type} [CommRing Λ] {M : ModuleCat.{0} Λ}
variable {X : Type} [TopologicalSpace X] [CHaus X]

def SlabGluingHypothesis (Y : Set X) (h : X → ℝ) (q : ℤ) (c : ConstantCohomology M X (q + 1)) (Bad : Set ℝ) : Prop :=
  ∀ s : ℝ, ∃ ε > 0, ∀ u v : ℝ, s - ε < u → v < s + ε → u ≤ v →
    plb (incl (Y ∩ h ⁻¹' Icc u v)) c = 0 ∧ ∀ a : ℝ, u ≤ a → a ≤ v → a ∉ Bad →
      ∀ (S : Set X) (hS : S ⊆ Y ∩ h ⁻¹' Icc u v), S = Y ∩ h ⁻¹' {a} →
        ∀ η : ConstantCohomology M S q, ∃ x : ConstantCohomology M (Y ∩ h ⁻¹' Icc u v : Set X) q, η = plb (sinc hS) x

theorem PartitionPointsAvoidingSet.pts (lo δ : ℝ) (hδ : 0 < δ) (Bad : Set ℝ) (hB : Bad.Finite) : ∃ a : ℕ → ℝ, a 0 = lo ∧
    (∀ i, lo + i * (δ / 2) ≤ a (i + 1) - δ / 2 ∧ a (i + 1) ≤ lo + (i + 1) * (δ / 2) + δ / 4) ∧
    ∀ i, a (i + 1) ∉ Bad := by
  have : ∀ i : ℕ, ∃ t, t ∈ Icc (lo + (i + 1) * (δ / 2)) (lo + (i + 1) * (δ / 2) + δ / 4) ∧ t ∉ Bad := by
    intro i
    obtain ⟨t, ht⟩ := ((Icc_infinite (by linarith : lo + (i + 1) * (δ / 2) < lo + (i + 1) * (δ / 2) + δ / 4)).diff
      hB).nonempty
    exact ⟨t, ht.1, ht.2⟩
  choose t ht using this
  refine ⟨fun i => Nat.casesOn i lo fun j => t j, rfl, fun i => ⟨?_, (ht i).1.2⟩, fun i => (ht i).2⟩
  have := (ht i).1.1; simp only at this ⊢; linarith

theorem pullback_incl_eq_zero_of_slabGluingHypothesis (hMV : ClosedMayerVietoris Λ) (Y : Set X) (hY : IsClosed Y) (h : X → ℝ) (hh : ContinuousOn h Y) (q : ℤ)
    (c : ConstantCohomology M X (q + 1)) (Bad : Set ℝ) (hB : Bad.Finite) (H : SlabGluingHypothesis Y h q c Bad) : plb (incl Y) c = 0 := by
  have hcl : ∀ u v, IsClosed (Y ∩ h ⁻¹' Icc u v) := fun u v => hh.preimage_isClosed_of_isClosed hY isClosed_Icc
  obtain ⟨lo, hlo⟩ := (hY.isCompact.image_of_continuousOn hh).bddBelow
  obtain ⟨hi₀, hhi₀⟩ := (hY.isCompact.image_of_continuousOn hh).bddAbove
  set hi := max hi₀ lo with hhi_def
  have hhi : ∀ x ∈ h '' Y, x ≤ hi := fun x hx => le_trans (hhi₀ hx) (le_max_left _ _)
  have hlohi : lo ≤ hi := le_max_right _ _
  choose ε hε hH using H
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := lo) (b := hi + 1))
    (c := fun s => Ioo (s - ε s) (s + ε s)) (fun s => isOpen_Ioo)
    (fun x _ => mem_iUnion.2 ⟨x, by simp only [mem_Ioo]; constructor <;> linarith [hε x]⟩)
  obtain ⟨a, ha0, ha, hbad⟩ := PartitionPointsAvoidingSet.pts lo (min δ 1) (lt_min hδ one_pos) Bad hB
  have hm : min δ 1 ≤ δ := min_le_left _ _
  have hm1 : min δ 1 ≤ 1 := min_le_right _ _
  have hmp : 0 < min δ 1 := lt_min hδ one_pos
  have hmono : ∀ i, lo ≤ a i := by
    intro i; cases i with
    | zero => rw [ha0]
    | succ i => have := (ha i).1; have : (0 : ℝ) ≤ i * (min δ 1 / 2) := by positivity
                linarith
  have hgap : ∀ i, a i ≤ a (i + 1) ∧ a (i + 1) < a i + δ := by
    intro i; cases i with
    | zero => rw [ha0]; have := (ha 0).1; have := (ha 0).2; simp only [Nat.cast_zero, zero_mul, add_zero] at *
              constructor <;> linarith
    | succ i => have := (ha i).1; have := (ha i).2; have := (ha (i + 1)).1; have := (ha (i + 1)).2
                push_cast at *; constructor <;> nlinarith
  have hwin : ∀ i, a i ≤ hi → ∃ s, s - ε s < a i ∧ a (i + 1) < s + ε s := by
    intro i hi'
    obtain ⟨s, hs⟩ := hL (a i) ⟨hmono i, by linarith⟩
    have h1 := hs (Metric.mem_ball_self hδ)
    have h2 := hs (show a (i + 1) ∈ Metric.ball (a i) δ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hgap i])
    exact ⟨s, h1.1, h2.2⟩
  have hsub : ∀ u, hi ≤ u → Y ⊆ Y ∩ h ⁻¹' Icc lo u := fun u hu p hp =>
    ⟨hp, hlo ⟨p, hp, rfl⟩, le_trans (hhi _ ⟨p, hp, rfl⟩) hu⟩
  have key : ∀ i, 1 ≤ i → plb (incl (Y ∩ h ⁻¹' Icc lo (a i))) c = 0 := by
    intro i hi1
    induction i, hi1 using Nat.le_induction with
    | base =>
      obtain ⟨s, hs1, hs2⟩ := hwin 0 (by rw [ha0]; exact hlohi)
      rw [ha0] at hs1
      exact (hH s lo (a 1) hs1 hs2 (by rw [← ha0]; exact (hgap 0).1)).1
    | succ i hi1 ih =>
      by_cases hc : a i ≤ hi
      · obtain ⟨s, hs1, hs2⟩ := hwin i hc
        obtain ⟨hB1, hB2⟩ := hH s (a i) (a (i + 1)) hs1 hs2 (hgap i).1
        have hU : (Y ∩ h ⁻¹' Icc lo (a i)) ∪ (Y ∩ h ⁻¹' Icc (a i) (a (i + 1))) = Y ∩ h ⁻¹' Icc lo (a (i + 1)) := by
          ext p; simp only [mem_union, mem_inter_iff, mem_preimage, mem_Icc]
          constructor
          · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
            · exact ⟨h1, h2, by linarith [hgap i]⟩
            · exact ⟨h1, by linarith [hmono i], h3⟩
          · rintro ⟨h1, h2, h3⟩
            rcases le_total (h p) (a i) with h4 | h4
            · exact Or.inl ⟨h1, h2, h4⟩
            · exact Or.inr ⟨h1, h4, h3⟩
        have hI : (Y ∩ h ⁻¹' Icc lo (a i)) ∩ (Y ∩ h ⁻¹' Icc (a i) (a (i + 1))) = Y ∩ h ⁻¹' {a i} := by
          ext p; simp only [mem_inter_iff, mem_preimage, mem_Icc, mem_singleton_iff]
          constructor
          · rintro ⟨⟨h1, h2, h3⟩, ⟨-, h5, -⟩⟩; exact ⟨h1, le_antisymm h3 h5⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hmono i, h2.le⟩, ⟨h1, h2.ge, by rw [h2]; exact (hgap i).1⟩⟩
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have := mvSub hMV _ _ (hcl _ _) (hcl _ _) q c ih hB1 (fun η => by
          obtain ⟨x, hx⟩ := hB2 (a (j + 1)) le_rfl (hgap (j + 1)).1 (hbad j) _ inter_subset_right hI η
          exact ⟨0, -x, by rw [cohomologyPullback_zero, pullback_neg, zero_sub, neg_neg]; exact hx⟩)
        rw [hU] at this; exact this
      · push Not at hc
        exact pullback_incl_eq_zero_of_subset (A := Y ∩ h ⁻¹' Icc lo (a (i + 1))) (B := Y) inter_subset_left c
          (pullback_incl_eq_zero_of_subset (A := Y) (B := Y ∩ h ⁻¹' Icc lo (a i)) (hsub _ hc.le) c ih)
  obtain ⟨i, hi'⟩ := exists_nat_gt ((hi - lo) / (min δ 1 / 2))
  have hai : hi ≤ a (i + 1) := by
    have := (ha i).1
    have h2 : hi - lo < i * (min δ 1 / 2) := by rwa [div_lt_iff₀ (by positivity)] at hi'
    linarith
  exact pullback_incl_eq_zero_of_subset (A := Y) (B := Y ∩ h ⁻¹' Icc lo (a (i + 1))) (hsub _ hai) c (key (i + 1) (by omega))
end UniformisedCohomology
end
end
section
open CategoryTheory EtaleCohomologyTheory Set
noncomputable section
namespace UniformisedCohomology
set_option linter.style.haveILetI false
variable {Λ : Type} [CommRing Λ] {M : ModuleCat.{0} Λ}
variable {X : Type} [TopologicalSpace X] [CHaus X]

def restrictToPreimage₂ {X' : Type} [TopologicalSpace X'] (φ : C(X', X)) (S : Set X) : C(φ ⁻¹' S, S) :=
  ⟨fun p => ⟨φ p.1, p.2⟩, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem mvCov (hMV : ClosedMayerVietoris Λ) (A B : Set X) (hA : IsClosed A) (hB : IsClosed B) (hU : A ∪ B = univ) (q : ℤ)
    (c : ConstantCohomology M X (q + 1)) (hcA : plb (incl A) c = 0) (hcB : plb (incl B) c = 0) {X' : Type} [TopologicalSpace X']
    [CHaus X'] (φ : C(X', X)) (hη : ∀ η : ConstantCohomology M (A ∩ B : Set X) q, plb (restrictToPreimage₂ φ (A ∩ B)) η = 0) :
    plb φ c = 0 := by
  haveI : CHaus (A ∩ B : Set X) := CHaus.closed (hA.inter hB)
  obtain ⟨η, hη'⟩ := hMV X A B (ConstantCoefficientComplex M X) q c hA hB hU (bounded_single₂ _) ((cart_act_eq_zero_iff_pullback_eq_zero _ c).2 hcA) ((cart_act_eq_zero_iff_pullback_eq_zero _ c).2 hcB)
  haveI : CHaus (φ ⁻¹' (A ∩ B)) := CHaus.closed ((hA.inter hB).preimage φ.continuous)
  haveI : CHaus (φ ⁻¹' A) := CHaus.closed (hA.preimage φ.continuous)
  haveI : CHaus (φ ⁻¹' B) := CHaus.closed (hB.preimage φ.continuous)
  have hsA : φ ⁻¹' (A ∩ B) ⊆ φ ⁻¹' A := fun p hp => hp.1
  have hsB : φ ⁻¹' (A ∩ B) ⊆ φ ⁻¹' B := fun p hp => hp.2
  have hψ : spc (restrictToPreimage₂ φ (A ∩ B)) ≫ spc (incl (A ∩ B)) = spc (φ.comp (incl (φ ⁻¹' (A ∩ B)))) := by
    rw [spc_comp_spc]; rfl
  have key := hη' X' (φ ⁻¹' (A ∩ B)) (φ ⁻¹' A) (φ ⁻¹' B) φ (incl _) (restrictToPreimage₂ φ (A ∩ B)) (incl _) (incl _)
    (sinc hsA) (sinc hsB) Subtype.val_injective Subtype.range_val Subtype.val_injective Subtype.range_val
    Subtype.val_injective Subtype.range_val rfl rfl hψ 0 0 (by
      apply (tra_bijective (M := M) (φ.comp (incl (φ ⁻¹' (A ∩ B)))) q).1
      rw [tra_map_sub, tra_res_eq_plb, tra_res_eq_plb, tra_res_eq_plb, tra_map_zero, tra_map_zero, cohomologyPullback_zero, cohomologyPullback_zero, sub_zero, hη])
  exact (cart_act_eq_zero_iff_pullback_eq_zero _ c).1 key

theorem exists_closedDisc_preimage_subset (Z : C(X, OnePoint ℂ)) (z₀ : ℂ) (O : Set X) (hO : IsOpen O) (h : Z ⁻¹' {(z₀ : OnePoint ℂ)} ⊆ O) :
    ∃ r > 0, ∀ t, (∃ w : ℂ, Z t = w ∧ ‖w - z₀‖ ≤ r) → t ∈ O := by
  have hK : IsClosed (Z '' Oᶜ) := (hO.isClosed_compl.isCompact.image Z.continuous).isClosed
  have hz : (z₀ : OnePoint ℂ) ∉ Z '' Oᶜ := by rintro ⟨t, ht, he⟩; exact ht (h he)
  have hop : IsOpen (((↑) : ℂ → OnePoint ℂ) ⁻¹' (Z '' Oᶜ)ᶜ) := hK.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hop z₀ hz
  refine ⟨ε / 2, by positivity, fun t ⟨w, hw, hr⟩ => ?_⟩
  by_contra ht
  have : w ∈ Metric.ball z₀ ε := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  exact hb this ⟨t, ht, hw⟩

variable (Z : C(X, OnePoint ℂ)) (z₀ : ℂ) (r : ℝ)
def Out : Set X := {t | Z t = OnePoint.infty ∨ ∃ w : ℂ, Z t = w ∧ r ≤ ‖w - z₀‖}
def ClosedDiscPreimage : Set X := {t | ∃ w : ℂ, Z t = w ∧ ‖w - z₀‖ ≤ r}

theorem isClosed_closedDiscPreimage : IsClosed (ClosedDiscPreimage Z z₀ r) := by
  have : ClosedDiscPreimage Z z₀ r = Z ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall z₀ r) := by
    ext t; simp only [ClosedDiscPreimage, mem_ofPred_eq, mem_preimage, mem_image, Metric.mem_closedBall, dist_eq_norm]
    exact ⟨fun ⟨w, h1, h2⟩ => ⟨w, h2, h1.symm⟩, fun ⟨w, h2, h1⟩ => ⟨w, h1.symm, h2⟩⟩
  rw [this]
  exact ((isCompact_closedBall z₀ r).image OnePoint.continuous_coe).isClosed.preimage Z.continuous

theorem out_closed : IsClosed (Out Z z₀ r) := by
  have : Out Z z₀ r = Z ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball z₀ r)ᶜ := by
    ext t; simp only [Out, mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_image, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro (h | ⟨w, hw, hr⟩) ⟨v, hv, he⟩
      · rw [h] at he; exact OnePoint.coe_ne_infty _ he
      · rw [hw] at he; rw [OnePoint.coe_injective he] at hv; linarith
    · intro h
      by_cases hinf : Z t = OnePoint.infty
      · exact Or.inl hinf
      · obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 hinf
        exact Or.inr ⟨x, hx.symm, not_lt.1 fun hx' => h ⟨x, hx', hx⟩⟩
  rw [this]
  exact ((OnePoint.isOpenMap_coe _ Metric.isOpen_ball).isClosed_compl).preimage Z.continuous

theorem out_union : Out Z z₀ r ∪ ClosedDiscPreimage Z z₀ r = univ := by
  ext t; simp only [mem_union, Out, ClosedDiscPreimage, mem_ofPred_eq, mem_univ, iff_true]
  by_cases hinf : Z t = OnePoint.infty
  · exact Or.inl (Or.inl hinf)
  · obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 hinf
    rcases le_total r ‖x - z₀‖ with h | h
    · exact Or.inl (Or.inr ⟨x, hx.symm, h⟩)
    · exact Or.inr ⟨x, hx.symm, h⟩

theorem out_inter (t : X) (ht : t ∈ Out Z z₀ r ∩ ClosedDiscPreimage Z z₀ r) : ∃ w : ℂ, Z t = w ∧ ‖w - z₀‖ = r := by
  obtain ⟨h1 | ⟨w, hw, hr⟩, ⟨w', hw', hr'⟩⟩ := ht
  · rw [h1] at hw'; exact absurd hw'.symm (OnePoint.coe_ne_infty _)
  · have he := hw.symm.trans hw'; rw [OnePoint.coe_injective he] at hr; exact ⟨w', hw', le_antisymm hr' hr⟩
end UniformisedCohomology
end
end
