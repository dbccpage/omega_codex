import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Order
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas

theorem LastPointFixed.sub {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] {S : Set P} {t : P}
    (h : t ∈ S) : t ∈ cl S :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure h)

theorem LastPointFixed.le {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] {S : Set P} {K : Subgroup P}
    (hK : IsClosed (K : Set P)) (h : ∀ s ∈ S, s ∈ K) : cl S ≤ K :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 h) hK

theorem LastPointFixed.le' {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] {S T : Set P}
    (h : ∀ s ∈ S, s ∈ cl T) : cl S ≤ cl T :=
  LastPointFixed.le (Subgroup.isClosed_topologicalClosure _) h

theorem LastPointFixed.tel {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (n : ℕ) (y : ℕ → P)
    (h : y n = 1) : cl (Set.range fun i : Fin n => y i) =
      cl (Set.range fun i : Fin n => y i * (y (i + 1))⁻¹) := by
  apply le_antisymm
  · have : ∀ d i, i + d = n → y i ∈ cl (Set.range fun i : Fin n => y i * (y (i + 1))⁻¹) := by
      intro d
      induction d with
      | zero => intro i hi; obtain rfl : i = n := hi; rw [h]; exact one_mem _
      | succ d ih =>
        intro i hi
        have h1 := mul_mem (LastPointFixed.sub (S := Set.range fun i : Fin n => y i * (y (i + 1))⁻¹)
          ⟨⟨i, by omega⟩, rfl⟩) (ih (i + 1) (by omega))
        simpa using h1
    refine LastPointFixed.le' ?_
    rintro _ ⟨i, rfl⟩
    exact this (n - i) i (by omega)
  · refine LastPointFixed.le' ?_
    rintro _ ⟨i, rfl⟩
    refine mul_mem (LastPointFixed.sub ⟨i, rfl⟩) (inv_mem ?_)
    by_cases hi : i.1 + 1 = n
    · rw [hi, h]; exact one_mem _
    · exact LastPointFixed.sub ⟨⟨i + 1, by omega⟩, rfl⟩

theorem LastPointFixed.free (H : PureBraidPremises) {I : Type} [Finite I] {o : I ↪ ℝ} {a : M I} {g : Set I → G (M I)}
    (hg : Frm o a g) (hI : 3 ≤ Nat.card I) (w : I) (hw : ∀ i, o i ≤ o w) :
    Free (fun i : {i // i ≠ w} => g {k | o i ≤ o k} * (g ({k | o i ≤ o k} \ {w}))⁻¹) := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card I = n + 1 := ⟨Nat.card I - 1, by omega⟩
  have hs := FiniteOrderEnumeration.sort o
  rw [hn] at hs
  obtain ⟨e, he⟩ := hs
  have hle : ∀ i k, o (e i) ≤ o (e k) ↔ i ≤ k := fun i k => he.le_iff_le
  obtain ⟨w, rfl⟩ := e.surjective w
  obtain rfl : w = Fin.last n := le_antisymm (Fin.le_last _) ((hle _ _).1 (hw _))
  obtain ⟨-, hf, -⟩ := H.sb I n e o a g (by omega) he hg
  have htr := ((H.fr I o a).2.2 g hg).2.1
  let y : ℕ → G (M I) := fun i => g (e '' {k | i ≤ k.1 ∧ k.1 < n + 1}) *
    (g (e '' {k | i ≤ k.1 ∧ k.1 < n}))⁻¹
  have hy : y n = 1 := by
    simp only [y]
    rw [htr _ (Or.inl (Set.Subsingleton.image ?_ _)), htr _ (Or.inl (Set.Subsingleton.image ?_ _))]
    · simp
    · rintro i ⟨h1, h2⟩; omega
    · rintro i ⟨h1, h2⟩ k ⟨h3, h4⟩; apply Fin.ext; omega
  have h1 : Free (fun i : Fin n => y i) :=
    (H.h2.freenessUniversalProperty _ (G (M I)) _ _).2.2.2.2.1 inferInstance hf _ (LastPointFixed.tel n y hy)
  have hlt : ∀ i : {i // i ≠ e (Fin.last n)}, (e.symm i.1).1 < n := fun i =>
    Fin.val_lt_last fun h => i.2 (e.symm_apply_eq.1 h)
  have h2 := (H.h2.freenessUniversalProperty _ (G (M I)) _ _).2.2.2.1 h1 _
    ⟨fun i : {i // i ≠ e (Fin.last n)} => ⟨_, hlt i⟩, fun i k h =>
      Subtype.ext (e.symm.injective (Fin.ext (Fin.mk.inj h)))⟩
  convert h2 using 1
  funext ⟨i, hi⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  change _ = y (e.symm (e i)).1
  rw [e.symm_apply_apply]
  simp only [y]
  congr 2
  · ext k
    obtain ⟨k, rfl⟩ := e.surjective k
    rw [e.injective.mem_set_image]
    exact (hle i k).trans ⟨fun h => ⟨h, k.2⟩, fun h => h.1⟩
  · congr 1
    ext k
    obtain ⟨k, rfl⟩ := e.surjective k
    rw [e.injective.mem_set_image]
    refine and_congr (hle i k) ⟨fun h => Fin.val_lt_last fun h' => h (by rw [h']; rfl), fun h h' => ?_⟩
    have := e.injective h'
    subst this
    simp at h

theorem LastPointFixed.interval_diff_max {I : Type} {o : I ↪ ℝ} {B : Set I} (hB : Itv o B) {u : I}
    (hu : ∀ i, o i ≤ o u) : Itv o (B \ {u}) := by
  intro i hi k hk j h1 h2
  refine ⟨hB i hi.1 k hk.1 j h1 h2, fun h => hk.2 ?_⟩
  obtain rfl : j = u := h
  exact o.injective (le_antisymm (hu k) h2)

theorem LastPointFixed.mem_forgetKernel_iff {I J : Type} {j : J ↪ I} {a : M I} {p : G (M I)} :
    p ∈ ForgetKernel j a ↔ p ∈ ProfiniteFundamentalGroup a ∧ profinitePathMap (fg j) p = 1 := Iff.rfl

theorem LastPointFixed.kill (H : PureBraidPremises) (h0 : LastPointFixedGroupBase) {I : Type} [Finite I] {o : I ↪ ℝ} {L} {a : M I} {g}
    (ht : Tor o L a g) {k : ℕ} (hk : 0 < k) {u w w' : I} {C : Set I} (hC : C ∈ L)
    (hI : 3 ≤ Nat.card {i // i ≠ u}) (hu : u ∉ C) (hw : w ∈ C) (hw' : w' ∈ C) (hne : w' ≠ w)
    (htw : ∀ A ∈ L, A.Nontrivial → (w ∈ A ↔ w' ∈ A)) {p} (h1 : p ∈ PointPushingSubgroup u a) (h2 : p ∈ PointPushingSubgroup w a)
    (hc : Commute (multiTwist L g ^ k) p) : p = 1 := by
  obtain ⟨o', ho', hl⟩ := ((H.ord I).1 L ht.2.1).2.1 w
  obtain ⟨g', hg', hgg⟩ := (H.ro I a o').1 o L g ht ho'
  have hm : multiTwist L g' = multiTwist L g := congrArg List.prod (List.map_congr_left hgg)
  have hp := h0 I o' L a g' w k ⟨hg', ht.2.1, ho'⟩ hl hk (Or.inr ⟨w', hne, htw⟩) p h2 (hm ▸ hc)
  have hwu : w ≠ u := fun h => hu (h ▸ hw)
  obtain ⟨-, htr, -, -, hd⟩ := (H.fr I o' a).2.2 g' hg'
  obtain ⟨g'', hg'', hdn⟩ := hd _ (Function.Embedding.subtype (· ≠ u))
  have hf := LastPointFixed.free H hg'' hI ⟨w, hwu⟩ (fun i => hl i)
  let x : {i // i ≠ w ∧ i ≠ u} → G (M I) := fun i =>
    g' {k | o' i ≤ o' k} * (g' ({k | o' i ≤ o' k} \ {w}))⁻¹
  have hf2 := (H.h2.freenessUniversalProperty _ (G (M I)) _ _).2.2.2.1 hf {i // i ≠ w ∧ i ≠ u}
    ⟨fun i => ⟨⟨i.1, i.2.2⟩, fun h => i.2.1 (congrArg Subtype.val h)⟩, fun i k h =>
      Subtype.ext (congrArg (fun z => z.1.1) h)⟩
  have hf3 : Free (profinitePathMap (fg (Function.Embedding.subtype (· ≠ u))) ∘ x) := by
    convert hf2 using 1
    funext i
    have hi : Itv o' {k | o' i ≤ o' k} := fun b hb c _ d h1 _ => le_trans hb h1
    simp only [x, Function.comp_apply, map_mul, map_inv]
    rw [hdn _ hi, hdn _ (LastPointFixed.interval_diff_max hi hl)]
    refine congrArg₂ (fun b c => g'' b * (g'' c)⁻¹) rfl ?_
    ext z
    exact and_congr Iff.rfl (not_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
  have hinj := (((H.h2.freenessUniversalProperty _ _ _ x).2.2.1 _).1 hf3).2
  refine hinj (LastPointFixed.le' ?_ hp) (one_mem _) ((LastPointFixed.mem_forgetKernel_iff.1 h1).2.trans (map_one _).symm)
  rintro _ ⟨B, hwB, hB, hcp, rfl⟩
  have huB : u ∉ B := by
    intro h
    rcases (hcp C hC).1 with h3 | h3 | h3
    · rcases (hcp C hC).2 with h4 | h4 | h4
      · exact (h4 hw).2 rfl
      · exact hu (h4 ⟨h, hwu.symm⟩)
      · exact Set.disjoint_left.1 h4 hw' ⟨h3 hw', hne⟩
    · exact hu (h3 h)
    · exact Set.disjoint_left.1 h3 hw hwB
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image B o' B.toFinite ⟨w, hwB⟩
  have hBe : B = {k | o' i ≤ o' k} :=
    Set.ext fun z => ⟨hmin z, fun h => hB i hi w hwB z h (hl z)⟩
  by_cases hiw : i = w
  · have hs : B.Subsingleton := Set.subsingleton_of_forall_eq w fun z hz =>
      o'.injective (le_antisymm (hl z) (hiw ▸ hmin z hz))
    rw [htr _ (Or.inl hs), htr _ (Or.inl (hs.anti Set.sdiff_subset))]
    simp
  · refine LastPointFixed.sub ⟨⟨i, hiw, fun h => huB (h ▸ hi)⟩, ?_⟩
    simp only [x]
    rw [← hBe]

theorem LastPointFixed.gen (H : PureBraidPremises) {I : Type} [Finite I] {o : I ↪ ℝ} {L} {a : M I} {g}
    (ht : Tor o L a g) (k : ℕ) {u : I} (hl : ∀ i, o i ≤ o u) {v}
    (hv : v ∈ cl {y | ∃ B, u ∈ B ∧ Itv o B ∧ (∀ A ∈ L, AreCompatibleSets A B ∧ AreCompatibleSets A (B \ {u})) ∧
      y = g B * (g (B \ {u}))⁻¹}) : v ∈ PointPushingSubgroup u a ∧ Commute (multiTwist L g ^ k) v := by
  obtain ⟨hpi, -, -, -, hd⟩ := (H.fr I o a).2.2 g ht.1
  obtain ⟨g'', -, hdn⟩ := hd _ (Function.Embedding.subtype (· ≠ u))
  constructor
  · refine LastPointFixed.le ?_ ?_ hv
    · exact (Subgroup.isClosed_topologicalClosure _).inter
        (isClosed_eq (profinitePathMap _).continuous continuous_const)
    · rintro _ ⟨B, -, hB, -, rfl⟩
      have hB' := LastPointFixed.interval_diff_max hB hl
      refine LastPointFixed.mem_forgetKernel_iff.2 ⟨mul_mem (hpi _ hB).1 (inv_mem (hpi _ hB').1), ?_⟩
      rw [map_mul, map_inv, hdn _ hB, hdn _ hB', mul_inv_eq_one]
      congr 1
      ext z
      exact ⟨fun h => ⟨h, z.2⟩, fun h => h.1⟩
  · refine (H.h1.cl _ (G (M I))).2.2.2.2.1 _ _ ?_ v hv
    rintro _ ⟨B, -, hB, hcp, rfl⟩
    refine Commute.pow_left (Commute.list_prod_left _ _ ?_) k
    intro z hz
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hz
    exact (TwistCommutation.comm H ht.1 (ht.2.2 A hA) hB (hcp A hA).1).mul_right
      (TwistCommutation.comm H ht.1 (ht.2.2 A hA) (LastPointFixed.interval_diff_max hB hl) (hcp A hA).2).inv_right

theorem LastPointFixed.compatible_of_subsingleton {I : Type} {A : Set I} (h : A.Subsingleton) (B : Set I) : AreCompatibleSets A B := by
  by_cases hd : Disjoint A B
  · exact Or.inr (Or.inr hd)
  · obtain ⟨z, h1, h2⟩ := Set.not_disjoint_iff.1 hd
    exact Or.inl fun y hy => h h1 hy ▸ h2

theorem LastPointFixed.cpp {I J : Type} (r : I → J) {A B : Set J} (h : AreCompatibleSets A B) : AreCompatibleSets (r ⁻¹' A) (r ⁻¹' B) :=
  h.imp Set.preimage_mono (Or.imp Set.preimage_mono (Disjoint.preimage r))

theorem LastPointFixed.lift {I : Type} {o : I ↪ ℝ} {L : List (Set I)} {u w w' : I} {C : Set I} (hC : C ∈ L)
    (hCi : Itv o C) (hl : ∀ i, o i ≤ o u)
    (hu : u ∉ C) (hw : w ∈ C) (hw' : w' ∈ C) (hne : w' ≠ w) (huw : u ≠ w)
    (htw : ∀ A ∈ L, A.Nontrivial → (w ∈ A ↔ w' ∈ A)) (B' : Set {i // i ≠ w})
    (h1 : ⟨u, huw⟩ ∈ B') (h2 : Itv ((Function.Embedding.subtype (· ≠ w)).trans o) B')
    (h3 : ∀ A ∈ L, AreCompatibleSets (Subtype.val ⁻¹' A) B' ∧ AreCompatibleSets (Subtype.val ⁻¹' A) (B' \ {⟨u, huw⟩})) :
    ∃ B, u ∈ B ∧ Itv o B ∧ (∀ A ∈ L, AreCompatibleSets A B ∧ AreCompatibleSets A (B \ {u})) ∧ Subtype.val ⁻¹' B = B' := by
  classical
  obtain ⟨r, hr, hrw⟩ : ∃ r : I → {i // i ≠ w}, (∀ i h, r i = ⟨i, h⟩) ∧ r w = ⟨w', hne⟩ :=
    ⟨fun i => if h : i = w then ⟨w', hne⟩ else ⟨i, h⟩, fun i h => dif_neg h, dif_pos rfl⟩
  have up : ∀ i ∈ B', ∀ k : {i // i ≠ w}, o i.1 ≤ o k.1 → k ∈ B' :=
    fun i hi k h => h2 i hi _ h1 k h (hl _)
  have hCB : ∀ i ∈ B', i.1 ∈ C → ∀ k : {i // i ≠ w}, k.1 ∈ C → k ∈ B' := by
    intro i hi hc k hk
    rcases (h3 C hC).1 with h | h | h
    · exact h hk
    · exact (hu (h h1)).elim
    · exact (Set.disjoint_left.1 h hc hi).elim
  refine ⟨r ⁻¹' B', ?_, ?_, ?_, ?_⟩
  · rw [Set.mem_preimage, hr u huw]; exact h1
  · intro i hi _ _ k hik _
    rw [Set.mem_preimage] at hi ⊢
    by_cases hiw : i = w <;> by_cases hkw : k = w
    · rw [hkw.trans hiw.symm]; exact hi
    · rw [hiw, hrw] at hi
      rw [hiw] at hik
      rw [hr k hkw]
      rcases le_total (o w') (o k) with h | h
      · exact up _ hi _ h
      · exact hCB _ hi hw' _ (hCi w hw w' hw' k hik h)
    · rw [hr i hiw] at hi
      rw [hkw] at hik
      rw [hkw, hrw]
      rcases le_total (o i) (o w') with h | h
      · exact up _ hi _ h
      · exact hCB _ hi (hCi w' hw' w hw i h hik) _ hw'
    · rw [hr i hiw] at hi
      rw [hr k hkw]
      exact up _ hi _ hik
  · intro A hA
    rcases A.subsingleton_or_nontrivial with h | h
    · exact ⟨LastPointFixed.compatible_of_subsingleton h _, LastPointFixed.compatible_of_subsingleton h _⟩
    have e1 : r ⁻¹' (Subtype.val ⁻¹' A) = A := by
      ext i
      rw [Set.mem_preimage]
      by_cases hi : i = w
      · rw [hi, hrw]; exact (htw A hA h).symm
      · rw [hr i hi]; rfl
    have e2 : r ⁻¹' (B' \ {⟨u, huw⟩}) = r ⁻¹' B' \ {u} := by
      ext i
      refine and_congr Iff.rfl (not_congr ?_)
      by_cases hi : i = w
      · rw [hi, hrw]
        refine ⟨fun h => (hu ?_).elim, fun h => (huw h.symm).elim⟩
        have h5 : w' = u := congrArg Subtype.val h
        exact h5 ▸ hw'
      · rw [hr i hi]; exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    have a1 := LastPointFixed.cpp r (h3 A hA).1
    have a2 := LastPointFixed.cpp r (h3 A hA).2
    rw [e1] at a1 a2
    rw [e2] at a2
    exact ⟨a1, a2⟩
  · ext i
    rw [Set.mem_preimage, Set.mem_preimage, hr i i.2]

theorem LastPointFixed.exists_minimal_nontrivial_member {I : Type} [Finite I] {L : List (Set I)} (hL : Lam L) {D : Set I} (hD : D ∈ L)
    (hn : D.Nontrivial) : ∃ C ∈ L, C ⊆ D ∧ C.Nontrivial ∧
      ∀ A ∈ L, A.Nontrivial → ∀ i ∈ C, ∀ k ∈ C, i ∈ A → k ∈ A := by
  obtain ⟨C, hCD, hC⟩ := exists_minimal_le_of_wellFoundedLT
    (fun A : Set I => A ∈ L ∧ A.Nontrivial) D ⟨hD, hn⟩
  refine ⟨C, hC.1.1, hCD, hC.1.2, fun A hA h i hi k hk hiA => ?_⟩
  rcases hL A hA C hC.1.1 with h1 | h1 | h1
  · exact hC.2 ⟨hA, h⟩ h1 hk
  · exact h1 hk
  · exact (Set.disjoint_left.1 h1 hiA hi).elim

theorem LastPointFixed.pu {I : Type} {a : M I} {u w : I} (h : u ≠ w) {p} (hp : p ∈ PointPushingSubgroup u a) :
    profinitePathMap (fg (Function.Embedding.subtype (· ≠ w))) p ∈
      PointPushingSubgroup (⟨u, h⟩ : {i // i ≠ w}) (fg (Function.Embedding.subtype (· ≠ w)) a) := by
  obtain ⟨h1, h2⟩ := LastPointFixed.mem_forgetKernel_iff.1 hp
  refine LastPointFixed.mem_forgetKernel_iff.2 ⟨mem_Pi.2 (P.map _ (mem_Pi.1 h1)), ?_⟩
  let j : {i : {i // i ≠ w} // i ≠ ⟨u, h⟩} ↪ {i // i ≠ u} :=
    ⟨fun i => ⟨i.1.1, fun e => i.2 (Subtype.ext e)⟩, fun i k e =>
      Subtype.ext (Subtype.ext (Subtype.mk.inj e))⟩
  have e : (fg (Function.Embedding.subtype (· ≠ (⟨u, h⟩ : {i // i ≠ w})))).comp
      (fg (Function.Embedding.subtype (· ≠ w))) =
      (fg j).comp (fg (Function.Embedding.subtype (· ≠ u))) := by
    ext ⟨b⟩
    rfl
  rw [← profinitePathMap_comp, e, profinitePathMap_comp, h2, map_one]

theorem LastPointFixed.lastPointFixedGroup_of_base (H : PureBraidPremises) (h0 : LastPointFixedGroupBase) : LastPointFixedGroup := by
  intro I hI
  induction hn : Nat.card I using Nat.strong_induction_on generalizing I with
  | _ n ih =>
  intro o L a g u k ht hl hk p hp hc
  by_cases hA : ∀ A ∈ L, u ∈ A → A = {u} ∨ A = Set.univ
  · exact h0 I o L a g u k ht hl hk (Or.inl hA) p hp hc
  push Not at hA
  obtain ⟨A, hA, huA, hA1, hA2⟩ := hA
  have hAn : A.Nontrivial := by
    rcases A.subsingleton_or_nontrivial with h | h
    · exact (hA1 (h.eq_singleton_of_mem huA)).elim
    · exact h
  obtain ⟨C, hC, hCA, hCn, hm⟩ := LastPointFixed.exists_minimal_nontrivial_member ht.2.1 hA hAn
  by_cases hu : u ∈ C
  · obtain ⟨e, he, heu⟩ := hCn.exists_ne u
    exact h0 I o L a g u k ht hl hk (Or.inr ⟨e, heu, fun B hB h =>
      ⟨hm B hB h u hu e he, hm B hB h e he u hu⟩⟩) p hp hc
  obtain ⟨w', hw', w, hw, hne⟩ := hCn
  have htw : ∀ B ∈ L, B.Nontrivial → (w ∈ B ↔ w' ∈ B) := fun B hB h =>
    ⟨hm B hB h w hw w' hw', hm B hB h w' hw' w hw⟩
  have huw : u ≠ w := fun h => hu (h ▸ hw)
  have huw' : u ≠ w' := fun h => hu (h ▸ hw')
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem A).1 hA2
  have h3 : 3 ≤ Nat.card {i // i ≠ u} := by
    have := Fintype.ofFinite {i // i ≠ u}
    rw [Nat.card_eq_fintype_card]
    refine Fintype.two_lt_card_iff.2 ⟨⟨w', huw'.symm⟩, ⟨w, huw.symm⟩, ⟨z, fun h => hz (h ▸ huA)⟩,
      fun h => hne (congrArg Subtype.val h), fun h => hz ?_, fun h => hz ?_⟩
    · have h5 : w' = z := congrArg Subtype.val h
      exact h5 ▸ hCA hw'
    · have h5 : w = z := congrArg Subtype.val h
      exact h5 ▸ hCA hw
  obtain ⟨g', ht', hdn, hmt⟩ := IntervalDescent.down H (Function.Embedding.subtype (· ≠ w)) ht
  have hlt : Nat.card {i // i ≠ w} < n := by
    rw [← hn]
    exact Finite.card_subtype_lt (x := w) (fun h => h rfl)
  have hb := ih _ hlt {i // i ≠ w} rfl _ _ _ g' ⟨u, huw⟩ k ht' (fun i => hl i) hk _
    (LastPointFixed.pu huw hp) (by rw [← hmt, ← map_pow]; exact hc.map _)
  have him := (H.h1.cl _ _).1 (profinitePathMap (fg (Function.Embedding.subtype (· ≠ w))))
    {y | ∃ B, u ∈ B ∧ Itv o B ∧ (∀ A ∈ L, AreCompatibleSets A B ∧ AreCompatibleSets A (B \ {u})) ∧ y = g B * (g (B \ {u}))⁻¹}
  obtain ⟨v, hv, hvp⟩ := him.ge (LastPointFixed.le' (by
    rintro _ ⟨B', b1, b2, b3, rfl⟩
    obtain ⟨B, c1, c2, c3, rfl⟩ := LastPointFixed.lift hC (ht.2.2 C hC) hl hu hw hw' hne huw htw B' b1 b2
      (fun A hA => b3 _ (List.mem_map.2 ⟨A, hA, rfl⟩))
    refine LastPointFixed.sub ⟨_, ⟨B, c1, c2, c3, rfl⟩, ?_⟩
    rw [map_mul, map_inv, hdn _ c2, hdn _ (LastPointFixed.interval_diff_max c2 hl)]
    congr 3
    ext z
    exact and_congr Iff.rfl (not_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩))
    hb)
  obtain ⟨hv1, hv2⟩ := LastPointFixed.gen H ht k hl hv
  have hq := mul_mem hp (inv_mem hv1)
  have := LastPointFixed.kill H h0 ht hk hC h3 hu hw hw' hne htw hq
    (LastPointFixed.mem_forgetKernel_iff.2 ⟨(LastPointFixed.mem_forgetKernel_iff.1 hq).1, by rw [map_mul, map_inv, hvp, mul_inv_cancel]⟩)
    (hc.mul_right hv2.inv_right)
  rw [mul_inv_eq_one.1 this]
  exact hv

end PadicSections.GrothendieckTeichmullerTheory
end
