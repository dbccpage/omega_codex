import Gln.GaussianModel.Cohomology.Formula.Slices.HomomorphismMatrices

namespace GaussianCohomology.Formula
open GaussianFoundations GaussianFoundations.Laurent Function Slices
open RamanujanBound (IsHard)
open FormsAsCovers.Hall (wild)
variable {R R' N J ι κ : Type} [OpField R] [OpField R'] [Ring N] [Norm N] [Neumann N]

variable [IsHard (lin R)] [Saturated R] [Finite J] [Finite κ] {μ ν : κ → Type} [∀ k, Fintype (μ k)] [∀ k, Fintype (ν k)] {S C T : Set Site} {z : J → R} {x y : R}
  {L ε : ℝ} {U₀ V₀ : Submodule R R}

omit [IsHard (lin R)] [Saturated R] in
theorem lying_subset_off (φ : R →ₒ R') : (lying R' Sᶜ : Set R') ⊆ off φ.toRingHom S := fun _ l =>
  let ⟨T, s, c, l⟩ := Lies.exists_countable l
  mem_off.2 ⟨T, c, Set.subset_compl_iff_disjoint_left.1 s, FormsAsCovers.Hall.mem_wild.2 fun _ o => ((φ.lies_iff.2 o).apart l disjoint_compl_left).commute⟩

omit [Saturated R] in
theorem Moderate.along (m : Moderate (ratWords S z) x y L 0 U₀ V₀) (rep : IsRep S z x y) (h : IsFormula (ratWords S z) U₀ V₀) (ρ : R →+* N) {Λ : Set N}
    (o : Λ ⊆ off ρ S) (L0 : 0 < L := by positivity) : Moderate (words (ρ ∘ z) Λ) (ρ x) (ρ y) L 0 (along ρ U₀) (along ρ V₀) := by
  simpa using (((summands (ρ := .id R) rep (coeffs_lying rep.countable).off).between L0 h m).along rep h ρ (words_mono o)).moderate L0

theorem exists_degeneration (rep : IsRep S z x y) (ρ : R →+* N) (c : C.Countable) (d : Disjoint S C) {Λ : Set N} (w : Λ ⊆ wild ρ C) {U V : Submodule N N}
    (h : IsFormula (words (ρ ∘ z) Λ) U V) (L1 : 1 ≤ L) (m : Moderate (words (ρ ∘ z) (Λ ∪ ρ '' lying R Sᶜ)) (ρ x) (ρ y) L 0 U V) {p q : N} (pres : Presents U V p q)
    (t : T.Countable) (dS : Disjoint S T) (dC : Disjoint C T) (f : ∀ k, Matrix (μ k) (ν k) R) (lies : ∀ k a b, Lies (S ∪ T) (f k a b))
    (hom : ∀ k a b j, Commute (z j) (f k a b)) (pos : 0 < ε) :
    ∃ (r : ℝ) (U' V' : Submodule R R) (p' q' : R), 0 < r ∧ Presents U' V' p' q' ∧ Lies Tᶜ (p', q') ∧ IsFormula (ratWords (S ∪ T) z) U' V' ∧
      Moderate (ratWords S z) x y L (ε / r) U' V' ∧ |r * ‖p' * q'‖ - ‖p * q‖| ≤ ε ∧
        ∀ k, r * mrank ((f k).map (p' * · * q')) ≤ mrank ((f k).map (p * ρ · * q)) + ε := by
  have reps : IsReps (S ∪ T) (fun _ : Unit => S) (fun _ => z) (fun _ => x) fun _ => y :=
    ⟨rep.countable.union t, fun _ => Set.subset_union_left, fun _ => rep, Subsingleton.pairwise⟩
  obtain ⟨r, U', V', p', q', r0, pres, l, form, mod, rest⟩ := degenerate (ρ := ρ) (p := p) (q := q) reps L1 Set.subset_union_right (fun _ => dS) c (d.union_left dC.symm)
    (fun _ => h.mono (words_mono w)) (by simpa [h.le] using pres) (fun F sub cF dF n δ δ0 => by
      have o : Λ ∪ ρ '' lying R Fᶜ ⊆ off ρ F := Set.union_subset (w.trans (wild_le_off c dF)) (Set.image_subset_iff.2 fun _ => act_mem_off)
      replace sub := Set.subset_union_left.trans sub
      have co : Coeffs ρ S (Λ ∪ ρ '' lying R Fᶜ) := ⟨o.trans (off_anti sub), F, cF, fun a l => .inr ⟨a, l, rfl⟩⟩
      obtain ⟨W, rfl, rfl, form, thin⟩ := (summands rep co.off).exists_slices (one_pos.trans_le L1) (h.mono (words_mono Set.subset_union_left))
        (fun W w => m W (w.mono (words_mono (Set.union_subset_union_right _ (Set.image_mono fun _ l => Lies.mono l (Set.compl_subset_compl.2 sub)))))) n δ0
      refine ⟨fun _ => W, ⟨fun _ k => (form k).mono (words_le (fun j => arrow_mem_words (ρ ∘ uncurry fun _ => z) _ ((), j)) fun _ m => mem_words (o m)),
        fun _ k l => (thin k l).all rep co (form k), fun _ k => ?_⟩, rfl, rfl⟩
      have : RegularRing (⊤ : Subring N) := ⟨fun a => let ⟨b, e⟩ := Neumann.regular a.1; ⟨⟨b, trivial⟩, Subtype.ext e⟩⟩
      simpa using ((form k).bot.mono le_top).exists_idem) f (fun k a b => ⟨lies k a b, fun j => hom k a b j.2⟩) pos
  exact ⟨r, U', V', p', q', r0, pres, l, form.mono (words_le (fun j => arrow_mem_words z _ j.2) fun _ => mem_words), (mod ()).2, rest⟩

def power {n : ℕ} (γ : Fin n → Laurent.Sym) (p : R') : R' := (List.ofFn fun i => γ i • p).prod

theorem exists_degeneration_power (rep : IsRep S z x y) (φ : R →ₒ R') (c : C.Countable) (d : Disjoint S C) {U V : Submodule R' R'}
    (h : IsFormula (words (φ ∘ z) (lying R' C)) U V) (L1 : 1 ≤ L) (m : Moderate (ratWords S (φ ∘ z)) (φ x) (φ y) L 0 U V) {p q : R'} (pres : Presents U V p q)
    (onSites : Lies (S ∪ C) (p, q)) {n : ℕ} (γ : Fin n → Laurent.Sym) (apart : Pairwise fun i j => Disjoint (γ i '' (S ∪ C)) (γ j '' (S ∪ C)))
    (t : T.Countable) (dT : ∀ i, Disjoint (γ i '' (S ∪ C)) T) (f : ∀ k, Matrix (μ k) (ν k) R) (lies : ∀ k a b, Lies ((⋃ i, γ i '' S) ∪ T) (f k a b))
    (hom : ∀ k a b i j, Commute (γ i • z j) (f k a b)) (pos : 0 < ε) :
    ∃ (r : ℝ) (U' V' : Submodule R R) (p' q' : R), 0 < r ∧ Presents U' V' p' q' ∧ Lies Tᶜ (p', q') ∧
      IsFormula (ratWords ((⋃ i, γ i '' S) ∪ T) fun a : Fin n × J => γ a.1 • z a.2) U' V' ∧
      (∀ i, IsFormula (ratWords (γ i '' S) (γ i • z)) U' V' ∧ Moderate (ratWords (γ i '' S) (γ i • z)) (γ i • x) (γ i • y) L (ε / r) U' V') ∧
      |r * ‖p' * q'‖ - ‖power γ p * power γ q‖| ≤ ε ∧
        ∀ k, r * mrank ((f k).map (p' * · * q')) ≤ mrank ((f k).map (power γ p * φ · * power γ q)) + ε := by
  have : IsHard (lin R') := .map φ.toLin.toEmb
  let j := MulSemiringAction.toRingHom Laurent.Sym R'
  have sub (i) : γ i '' S ⊆ γ i '' (S ∪ C) := Set.image_mono Set.subset_union_left
  have sub' (i) : γ i '' C ⊆ γ i '' (S ∪ C) := Set.image_mono Set.subset_union_right
  have reps : IsReps ((⋃ i, γ i '' S) ∪ T) (γ · '' S) (γ · • z) (γ · • x) (γ · • y) := ⟨(Set.countable_iUnion fun _ => rep.countable.image _).union t,
    fun i => (Set.subset_iUnion (γ · '' S) i).trans Set.subset_union_left, fun _ => rep.smul _, fun _ _ n => (apart n).mono (sub _) (sub _)⟩
  have whole (X) : words (φ ∘ z) (lying R' X) ≤ lying R' (S ∪ X) :=
    words_le (fun a => φ.lies_iff.2 ((rep.lies_arrows.apply a).mono Set.subset_union_left)) fun _ m => Lies.mono m Set.subset_union_right
  have move {X U V} (g : Laurent.Sym) (h : IsFormula (words (φ ∘ z) (lying R' X)) U V) : IsFormula (words (φ.toRingHom ∘ (g • z)) (lying R' (g '' X))) (along (j g) U) (along (j g) V) :=
    h.along (words_le (B := .comap (j g) _) (fun a => by simpa [j] using arrow_mem_words (φ ∘ (g • z)) (lying R' (g '' X)) a)
      fun _ m => Subring.mem_comap.2 (mem_words (Lies.image m g)))
  refine degenerate (ρ := φ.toRingHom) (D := ⋃ i, γ i '' C) reps L1 Set.subset_union_right (fun i => (dT i).mono_left (sub i)) (Set.countable_iUnion fun _ => c.image _)
    (Set.disjoint_iUnion_right.2 fun i => .union_left (Set.disjoint_iUnion_left.2 fun k => ?_) ((dT i).symm.mono_right (sub' i)))
    (fun i => (move (γ i) h).mono (words_mono fun _ l => FormsAsCovers.Hall.mem_wild.2 fun _ o =>
      ((φ.lies_iff.2 o).apart (Lies.mono l (Set.subset_iUnion (γ · '' C) i)) disjoint_compl_left).commute))
    (presents_prod (B := fun i => lying R' (γ i '' (S ∪ C))) (fun i => pres.along (j (γ i))) (fun _ => (h.mono (whole C)).along fun _ m => Lies.image m _)
      (fun _ => (lies_prod.1 onSites).1.image _) (fun _ => (lies_prod.1 onSites).2.image _) fun _ _ n _ a _ b => (Lies.apart a b (apart n)).commute)
    (fun F _ cF dF k δ δ0 => ?_) f (fun k a b => ⟨lies k a b, fun j => hom k a b j.1 j.2⟩) pos
  · rcases eq_or_ne k i with rfl | n
    exacts [Set.disjoint_image_of_injective (γ k).injective d, (apart n).mono (sub k) (sub' i)]
  obtain ⟨W, rfl, rfl, form, thin⟩ := (summands (ρ := .id R') (rep.map φ) (coeffs_lying rep.countable).off).exists_slices (one_pos.trans_le L1) (h.mono
    (words_mono fun _ m => Lies.mono m d.subset_compl_left)) m k δ0
  obtain ⟨X, cX, big, def'⟩ := Site.exists_large ((Site.eventually_subset (rep.countable.union c)).and (eventually_countable_forall.2 fun k => (form k).bot.eventually_lying))
  obtain ⟨g, same, dis, new⟩ := exists_extend_copies apart big cX cF
  have image (i) : γ i '' S = g i '' S := Set.image_congr fun s m => (same i s (.inl m)).symm
  have copy (i) := Prod.mk_inj.1 (rep.lies.congr fun s m => (same i s (.inl m)).symm)
  have ends {Y} (h : Definable (words (φ ∘ z) (lying R' C)) Y) (i) : along (j (g i)) Y = along (j (γ i)) Y := by
    obtain ⟨t, rfl⟩ := h
    rw [along_space, along_space]; exact congrArg _ (RingHom.ext fun b => Lies.congr (whole C b.2) (same i))
  have on' (i k) : Definable (lying R' (g i '' X)) (along (j (g i)) (W k)) := ((def' k).mono (whole _)).along fun _ m =>
    (Lies.mono m (Set.union_subset (Set.subset_union_left.trans big) Set.sdiff_subset)).image _
  simp only [image, (copy _).1, (Prod.mk_inj.1 (copy _).2).1, (Prod.mk_inj.1 (copy _).2).2]
  refine ⟨fun i k => along (j (g i)) (W k), ⟨fun i k => ?_, fun i k l => ?_, fun i k => ?_⟩, funext (ends h.bot), funext (ends h.top)⟩
  · refine (move (g i) ⟨def' _, def' _, (form k).le⟩).mono (words_le (fun a => arrow_mem_words (φ.toRingHom ∘ uncurry (g · • z)) _ (i, a))
      fun _ m => mem_words (lying_subset_off φ (Lies.mono m ?_)))
    rintro _ ⟨s, m, rfl⟩
    by_cases e : s ∈ C
    exacts [dF.notMem_of_mem_right (Set.mem_iUnion.2 ⟨i, s, e, (same i s (.inr e)).symm⟩), new i s ⟨m.1, not_or_intro m.2 e⟩]
  · refine Between.all (rep.smul _) ?_ ⟨lying_subset_off φ, _, rep.countable.image (g i), fun _ => φ.lies_iff.2⟩ ((g i).image_compl S ▸ move (g i) (form k))
    simpa [j] using (thin k l).along (B := words (φ.toRingHom ∘ (g i • z)) (lying R' (g i '' S)ᶜ)) (rep.map φ) (form k) (j (g i))
      (words_le (fun a => by simpa [j] using arrow_mem_words (j (g i) ∘ φ ∘ z) (off (j (g i)) S) a) fun a m => mem_words <| by
        simpa [j] using act_mem_off (ρ := j (g i)) (S := S) ((Lies.image m (g i)⁻¹).mono (by simp [Equiv.image_compl])))
  have := regular_lying (R := R') (Set.countable_iUnion fun a : {a // a ≠ i} => cX.image (g a))
  obtain ⟨E, m, idem, e⟩ := ((on' i k).mono (C := lying R' (⋃ a : {a // a ≠ i}, g a '' X)ᶜ) fun _ m =>
    Lies.mono m (Set.disjoint_iUnion_left.2 fun a : {a // a ≠ i} => dis a.2).subset_compl_left).exists_idem
  refine ⟨E, idem, e, fun a n => ?_⟩
  replace m : Lies (g a '' X)ᶜ E := Lies.mono m (Set.compl_subset_compl.2 (Set.subset_iUnion_of_subset ⟨a, n⟩ le_rfl))
  exact ⟨lying_subset_off φ (m.mono (Set.compl_subset_compl.2 (Set.image_mono (Set.subset_union_left.trans big)))),
    fun l => (on' a l).keeps fun _ o => (Lies.apart o m disjoint_compl_right).commute⟩

end GaussianCohomology.Formula
