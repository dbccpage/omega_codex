import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.EigenspaceReduction
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.ResidueInjectivity
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.ComponentRelations
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.ChainLevelVanishing
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.CycleComponents
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.TopComponent
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.ResidueSurjectivity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂
variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

section Tr
variable {X : Cx A}

def tr {j j' : ℤ} (h : j = j') (x : X.X j) : X.X j' := h ▸ x

theorem tr_cyc {𝔟 : Ideal A} {j j' : ℤ} (h : j = j') {x : X.X j} : tr h x ∈ cyc X 𝔟 j' ↔ x ∈ cyc X 𝔟 j := by
  subst h; rfl
theorem tr_mem_boundaries_iff {𝔟 : Ideal A} {j j' : ℤ} (h : j = j') {x : X.X j} : tr h x ∈ boundary₂ X 𝔟 j' ↔ x ∈ boundary₂ X 𝔟 j := by
  subst h; rfl
theorem tr_sub {j j' : ℤ} (h : j = j') (x y : X.X j) : tr h (x - y) = tr h x - tr h y := by subst h; rfl
theorem tr_add {j j' : ℤ} (h : j = j') (x y : X.X j) : tr h (x + y) = tr h x + tr h y := by subst h; rfl
theorem tr_smul {j j' : ℤ} (h : j = j') (c : A) (x : X.X j) : tr h (c • x) = c • tr h x := by subst h; rfl
theorem tr_app (e : End X) {j j' : ℤ} (h : j = j') (x : X.X j) : app e j' (tr h x) = tr h (app e j x) := by subst h; rfl
theorem tr_tr {j j' : ℤ} (h : j = j') (x : X.X j) : tr h.symm (tr h x) = x := by subst h; rfl
theorem tr_entry {Z : Cx A} (M : Mat Z X) {i j j' : ℤ} (h : j = j') (y : Z.X i) : M i j' y = tr h (M i j y) := by
  subst h; rfl
theorem tr_two {Z W : Cx A} (M : Mat Z X) (N : Mat W Z) {i k k' j j' : ℤ} (hk : k = k') (hj : j = j') (y : W.X i) :
    M k' j' (N i k' y) = tr hj (M k j (N i k y)) := by
  subst hk hj; rfl

end Tr

theorem surj_deg_sort {r : ℕ} (S : Finset (Fin (r + 1))) : deg (S.sort.map some : List (Cap r)) = S.card := by
  have h : ∀ l : List (Fin (r + 1)), deg (l.map some : List (Cap r)) = l.length := by
    intro l
    induction l with
    | nil => simp [deg]
    | cons x l ih => rw [List.map_cons, inj_deg_some, ih, List.length_cons]; push_cast; ring
  rw [h, Finset.length_sort]

theorem surj_z_cap (t : Table p ι₀ ι k O) {𝔟 : Ideal A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E}
    (u : A) (laws : Φ.Laws p 𝔟 g (op t.Z).E dZ op t.own polar b φ) (K : ℕ) (c : Cap r) :
    IntertwinesModBoundaries 𝔟 (capDeg c) (Φ.capB c) (((u • t.z f fun ν => (op ν).B) - 1) ^ K) (((u • t.z f fun ν => (op ν).B) - 1) ^ K) := by
  have hone : ∀ n : ℕ, (1 : A) ^ n - 1 ∈ 𝔟 := fun n => by simp
  have cCapB : ∀ ν c, IntertwinesModBoundaries 𝔟 (capDeg c) (Φ.capB c) ((1 : A) • (op ν).B) ((1 : A) • (op ν).B) := fun ν c => by
    rw [one_smul]; exact intertwinesModBoundaries_of_inter (laws.op_capB ν c)
  have zCap : IntertwinesModBoundaries 𝔟 (capDeg c) (Φ.capB c) (u • t.z f fun ν => (op ν).B) (u • t.z f fun ν => (op ν).B) :=
    ((((intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cCapB (t.lift ν) c⟩).mul
      (intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem₀.even w hw).1, fun ν _ => cCapB (t.lift ν) c⟩)).mul
      ((intertwinesModBoundaries_linearEval_pow (fun ν _ => cCapB ν c) (p - 1)).scal (hone _) (hone _))).mul
      (intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cCapB (t.lift ν) c⟩)).smul u
  exact (com_sub_of_com zCap IntertwinesModBoundaries.one).pow K

theorem exists_dead_cycle_with_component (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    [Fact p.Prime] (odd : 2 < p) (chk : (p : k) = 0) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
    {s γ : A} {σ τ : DegreewiseAddEnd Y.E}
    (ch : σ.IsChainEndomorphism ∧ τ.IsChainEndomorphism) (right : ∀ i v, s • σ i v = v) (left : ∀ i v, τ i (γ • v) = v) (comm : Commute σ τ)
    (lin : σ.Lin γ ∧ τ.Lin s)
    (const : ∀ g ∈ Set.range (fun ν => (op (t.lift ν)).E) ∪ (· • 1) '' insert ϖ (Set.range f),
      Commute σ (DegreewiseAddEnd.of g) ∧ Commute τ (DegreewiseAddEnd.of g)) [IsDomain O] (h : t.Zero (π s) (π γ)) (ne : π s ≠ 0) {a : Fin r} (ha : dZ a.succ = (op t.Za).E) (hσ : dZ 0 = (op t.Zσ).E) (i : ℤ) (S : Finset (Fin (r + 1))) (hS : a.succ ∉ S) (d : Y.E.X (i + S.card + g))
    (hd : d ∈ cyc Y.E (.span {ϖ}) _) (hdR : app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) _ d - d ∈ boundary₂ Y.E (.span {ϖ}) _)
    (hdZ : app ((evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (op t.Z).E) _ d ∈ boundary₂ Y.E (.span {ϖ}) _) :
    ∃ y ∈ Y.dead (.span {ϖ}) i, (∃ k : ℕ, ((((u • t.z f fun ν => (op ν).B) - 1) ^ k : End Y.B).f i).hom y ∈ boundary₂ Y.B (.span {ϖ}) i) ∧
      Φ.aug (i + S.card) (i + S.card + g) (word Φ.capB (S.sort.map some) i (i + S.card) y) - d ∈ boundary₂ Y.E (.span {ϖ}) _ ∧
      ∀ S' : Finset (Fin (r + 1)), a.succ ∉ S' → ¬ S' ⊆ S →
        Φ.aug (i + S'.card) (i + S'.card + g) (word Φ.capB (S'.sort.map some) i (i + S'.card) y) ∈ boundary₂ Y.E (.span {ϖ}) _ := by
  set 𝔟 : Ideal A := .span {ϖ} with h𝔟
  have capCh : ∀ c, IsChainMapMod 𝔟 (capDeg c) (Φ.capB c) := fun c => (laws.cap_isChainMap c).1
  have two := inj_two_unit (k := k) (O := O) (π := π) (f := f) odd chk ker sec
  set U := Finset.univ.erase a.succ with hU
  have hSU : S ⊆ U := fun x hx => Finset.mem_erase.2 ⟨fun e => hS (e ▸ hx), Finset.mem_univ _⟩
  set μ : List (Cap r) := (U \ S).sort.map some
  set L : List (Cap r) := ((List.finRange (r + 1)).filter (· ≠ a.succ)).map some
  have hdμ : deg μ = (U \ S).card := surj_deg_sort _
  have hp : (S.sort.map some ++ μ).Perm L := by
    rw [List.perm_ext_iff_of_nodup]
    · intro x
      rcases x with _ | x
      · simp [μ, L]
      · simp only [μ, L, List.mem_append, List.mem_map, Finset.mem_sort, List.mem_filter, List.mem_finRange, true_and,
          Option.some.injEq, exists_eq_right, Finset.mem_sdiff, hU, Finset.mem_erase, Finset.mem_univ, and_true,
          decide_eq_true_eq]
        constructor
        · rintro (h | h)
          · exact fun e => hS (e ▸ h)
          · exact h.1
        · intro h; by_cases hx : x ∈ S
          · exact Or.inl hx
          · exact Or.inr ⟨h, hx⟩
    · refine List.Nodup.append ((Finset.sort_nodup _ _).map (Option.some_injective _))
        ((Finset.sort_nodup _ _).map (Option.some_injective _)) ?_
      intro x hx1 hx2
      simp only [μ, List.mem_map, Finset.mem_sort, Finset.mem_sdiff] at hx1 hx2
      obtain ⟨b, hb, rfl⟩ := hx1
      obtain ⟨b', hb', e⟩ := hx2
      cases e; exact hb'.2 hb
    · exact (List.nodup_finRange _ |>.filter _).map (Option.some_injective _)
  obtain ⟨ε, hε⟩ := comp_perm capCh laws.cap_comm laws.augmentation_compatibility hp
  have hdL : deg L = S.card + deg μ := by rw [← inj_deg_perm hp, inj_deg_append, surj_deg_sort]
  set i' := i - deg μ
  have hJ : i + S.card + g = i' + deg L + g := by rw [hdL]; ring
  set εA : A := (((ε⁻¹ : ℤˣ) : ℤ) : A)
  set x₀ := tr hJ (εA • d)
  have hx₀c : x₀ ∈ cyc Y.E 𝔟 (i' + deg L + g) := (tr_cyc hJ).2 (Submodule.smul_mem _ _ hd)
  have hx₀R : app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) _ x₀ - x₀ ∈ boundary₂ Y.E 𝔟 (i' + deg L + g) := by
    rw [tr_app, ← tr_sub, tr_mem_boundaries_iff, map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ hdR
  have hx₀Z : app ((evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (op t.Z).E) _ x₀ ∈ boundary₂ Y.E 𝔟 (i' + deg L + g) := by
    rw [tr_app, tr_mem_boundaries_iff, map_smul]; exact Submodule.smul_mem _ _ hdZ
  obtain ⟨yt, hyt, ⟨K, hK⟩, hc⟩ := top_comp t odd chk su ker sec laws po hu faith ch right left comm lin const h ne ha hσ
    i' x₀ hx₀c hx₀R hx₀Z
  have hik : i' + deg μ = i := by simp only [i']; ring
  set y := word Φ.capB μ i' i yt
  have hyd : y ∈ Y.dead 𝔟 i := word_capB_mem_dead laws.toCore μ hik yt hyt
  refine ⟨y, hyd, ⟨K, ?_⟩, ?_, ?_⟩
  · have h1 := intertwinesModBoundaries_word capCh (surj_z_cap t (f := f) u laws K) μ i' i hik yt hyt.1
    have h2 := (pres_word capCh μ i' i hik).2 _ hK
    exact (Submodule.sub_mem_iff_right _ h2).1 h1
  ·
    have e1 : word Φ.capB (S.sort.map some) i (i + S.card) y = word Φ.capB (S.sort.map some ++ μ) i' (i + S.card) yt :=
      (inj_word_append _ _ hik (by rw [surj_deg_sort]) yt).symm
    rw [e1]
    have h1 := hε i' yt hyt.1 (i + S.card) (i + S.card + g) (by rw [inj_deg_append, surj_deg_sort]; omega) rfl
    have h2 : Φ.aug (i + S.card) (i + S.card + g) (word Φ.capB L i' (i + S.card) yt) =
        tr hJ.symm (Φ.aug (i' + deg L) (i' + deg L + g) (word Φ.capB L i' (i' + deg L) yt)) :=
      tr_two _ _ (by omega) hJ.symm yt
    have h3 := (tr_mem_boundaries_iff hJ.symm).2 hc
    rw [comp_app _ _ rfl, tr_sub, ← h2] at h3
    simp only [x₀, tr_tr] at h3
    have h4 := inj_units_mem _ ε h3
    rw [smul_sub] at h4
    have h5 := add_mem h1 h4
    rw [sub_add_sub_cancel] at h5
    convert h5 using 2
    simp only [εA, Units.smul_def, ← Int.cast_smul_eq_zsmul A, smul_smul]
    rw [← Int.cast_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Int.cast_one, one_smul]
  ·
    intro S' hS' hsub
    obtain ⟨x, hx, hxS⟩ := Finset.not_subset.1 hsub
    have e1 : word Φ.capB (S'.sort.map some) i (i + S'.card) y = word Φ.capB (S'.sort.map some ++ μ) i' (i + S'.card) yt :=
      (inj_word_append _ _ hik (by rw [surj_deg_sort]) yt).symm
    rw [e1]
    have hxU : x ∈ U \ S := Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨fun e => hS' (e ▸ hx), Finset.mem_univ _⟩, hxS⟩
    have hc2 : 2 ≤ List.count (some x) (S'.sort.map some ++ μ) := by
      rw [List.count_append]
      have c1 : 1 ≤ List.count (some x) (S'.sort.map some) :=
        List.count_pos_iff.2 (List.mem_map.2 ⟨x, (Finset.mem_sort _).2 hx, rfl⟩)
      have c2 : 1 ≤ List.count (some x) μ := List.count_pos_iff.2 (List.mem_map.2 ⟨x, (Finset.mem_sort _).2 hxU, rfl⟩)
      omega
    exact aug_word_capB_mem_boundaries_of_duplicate capCh laws.cap_comm laws.augmentation_compatibility two hc2 hyt.1 (by rw [inj_deg_append, surj_deg_sort]; omega) rfl

theorem surj_compK0 (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    (odd : 2 < p) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E))) {i : ℤ} {y : Y.B.X i} (hy : y ∈ Y.dead (.span {ϖ}) i)
    (hgen : ∃ K : ℕ, ((((u • t.z f fun ν => (op ν).B) - 1) ^ K : End Y.B).f i).hom y ∈ boundary₂ Y.B (.span {ϖ}) i)
    (η : List (Cap r)) {k' j : ℤ} (hk : i + deg η = k') (hj : k' + g = j) :
    app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) j (Φ.aug k' j (word Φ.capB η i k' y)) - Φ.aug k' j (word Φ.capB η i k' y) ∈ boundary₂ Y.E (.span {ϖ}) j ∧
    app ((evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (op t.Z).E) j (Φ.aug k' j (word Φ.capB η i k' y)) ∈ boundary₂ Y.E (.span {ϖ}) j := by
  refine ⟨comp_inR t (f := f) u sec laws faith hy.1 hgen η hk hj, ?_⟩
  subst hk hj
  have h1 := app_Z_aug_word_mem_boundaries t odd su ker sec laws po hu faith i y hy η
  rw [comp_app _ _ rfl] at h1
  rw [app_mul]
  exact app_mem_boundaries _ h1

theorem exists_prescribed_word_components (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    [Fact p.Prime] (odd : 2 < p) (chk : (p : k) = 0) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
    {s γ : A} {σ τ : DegreewiseAddEnd Y.E}
    (ch : σ.IsChainEndomorphism ∧ τ.IsChainEndomorphism) (right : ∀ i v, s • σ i v = v) (left : ∀ i v, τ i (γ • v) = v) (comm : Commute σ τ)
    (lin : σ.Lin γ ∧ τ.Lin s)
    (const : ∀ g ∈ Set.range (fun ν => (op (t.lift ν)).E) ∪ (· • 1) '' insert ϖ (Set.range f),
      Commute σ (DegreewiseAddEnd.of g) ∧ Commute τ (DegreewiseAddEnd.of g)) [IsDomain O] (h : t.Zero (π s) (π γ)) (ne : π s ≠ 0) {a : Fin r} (ha : dZ a.succ = (op t.Za).E) (hσ : dZ 0 = (op t.Zσ).E) (i : ℤ) (tg : ∀ S : Finset (Fin (r + 1)), Y.E.X (i + S.card + g))
    (htg : ∀ S, a.succ ∉ S → tg S ∈ cyc Y.E (.span {ϖ}) _ ∧ app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) _ (tg S) - tg S ∈ boundary₂ Y.E (.span {ϖ}) _ ∧
      app ((evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (op t.Z).E) _ (tg S) ∈ boundary₂ Y.E (.span {ϖ}) _) :
    ∃ y ∈ Y.dead (.span {ϖ}) i, (∃ k : ℕ, ((((u • t.z f fun ν => (op ν).B) - 1) ^ k : End Y.B).f i).hom y ∈ boundary₂ Y.B (.span {ϖ}) i) ∧
      ∀ S, a.succ ∉ S →
        Φ.aug (i + S.card) (i + S.card + g) (word Φ.capB (S.sort.map some) i (i + S.card) y) - tg S ∈ boundary₂ Y.E (.span {ϖ}) _ := by
  set 𝔟 : Ideal A := .span {ϖ} with h𝔟
  have capCh : ∀ c, IsChainMapMod 𝔟 (capDeg c) (Φ.capB c) := fun c => (laws.cap_isChainMap c).1
  let C : Y.B.X i → ∀ S : Finset (Fin (r + 1)), Y.E.X (i + S.card + g) := fun y S =>
    Φ.aug (i + S.card) (i + S.card + g) (word Φ.capB (S.sort.map some) i (i + S.card) y)
  have Cadd : ∀ y y' S, C (y + y') S = C y S + C y' S := fun y y' S => by simp only [C, map_add]
  have Csum : ∀ (T : Finset (Finset (Fin (r + 1)))) (w : Finset (Fin (r + 1)) → Y.B.X i) S,
      C (∑ x ∈ T, w x) S = ∑ x ∈ T, C (w x) S := fun T w S => by simp only [C, map_sum]
  have gmono : ∀ (w : Y.B.X i) (K K' : ℕ), K ≤ K' → app (((u • t.z f fun ν => (op ν).B) - 1) ^ K) i w ∈ boundary₂ Y.B 𝔟 i →
      app (((u • t.z f fun ν => (op ν).B) - 1) ^ K') i w ∈ boundary₂ Y.B 𝔟 i := by
    intro w K K' hKK' hw
    rw [show K' = (K' - K) + K by omega, pow_add, app_mul]; exact app_mem_boundaries _ hw
  have hcard : ∀ S : Finset (Fin (r + 1)), a.succ ∉ S → S.card ≤ r := fun S hS => by
    have : S ⊆ Finset.univ.erase a.succ := fun x hx => Finset.mem_erase.2 ⟨fun e => hS (e ▸ hx), Finset.mem_univ _⟩
    have := Finset.card_le_card this
    simpa using this
  have P : ∀ n : ℕ, ∃ y ∈ Y.dead 𝔟 i, (∃ K : ℕ, app (((u • t.z f fun ν => (op ν).B) - 1) ^ K) i y ∈ boundary₂ Y.B 𝔟 i) ∧
      ∀ S, a.succ ∉ S → r + 1 ≤ S.card + n → C y S - tg S ∈ boundary₂ Y.E 𝔟 _ := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, zero_mem _, ⟨0, by simp [app]⟩, fun S hS hc => ?_⟩
      have := hcard S hS; omega
    | succ n ih =>
      obtain ⟨y, hy, ⟨K, hK⟩, hc⟩ := ih
      have hcorr : ∀ S : Finset (Fin (r + 1)), ∃ w : Y.B.X i, ∃ kw : ℕ, a.succ ∉ S →
          w ∈ Y.dead 𝔟 i ∧ app (((u • t.z f fun ν => (op ν).B) - 1) ^ kw) i w ∈ boundary₂ Y.B 𝔟 i ∧ C w S - (tg S - C y S) ∈ boundary₂ Y.E 𝔟 _ ∧
          ∀ S', a.succ ∉ S' → ¬ S' ⊆ S → C w S' ∈ boundary₂ Y.E 𝔟 _ := by
        intro S
        by_cases hS : a.succ ∈ S
        · exact ⟨0, 0, fun h => absurd hS h⟩
        have hyc := hy.1
        have hd : tg S - C y S ∈ cyc Y.E 𝔟 _ :=
          sub_mem (htg S hS).1 ((preserves_of_isChainMap laws.augmentation_compatibility _ _ rfl).1 _ ((pres_word capCh _ i _ (by rw [surj_deg_sort])).1 y hyc))
        have hK0 := surj_compK0 t odd su ker sec laws po hu faith hy ⟨K, hK⟩ (S.sort.map some)
          (show i + deg (S.sort.map some : List (Cap r)) = i + (S.card : ℤ) by rw [surj_deg_sort]) rfl
        have hR : app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) _ (tg S - C y S) - (tg S - C y S) ∈ boundary₂ Y.E 𝔟 _ := by
          rw [map_sub]
          have h2 := sub_mem (htg S hS).2.1 hK0.1
          convert h2 using 1; abel
        have hZ : app ((evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (op t.Z).E) _ (tg S - C y S) ∈ boundary₂ Y.E 𝔟 _ := by
          rw [map_sub]; exact sub_mem (htg S hS).2.2 hK0.2
        obtain ⟨w, hw, ⟨kw, hkw⟩, hw1, hw2⟩ := exists_dead_cycle_with_component t odd chk su ker sec laws po hu faith ch right left comm lin const h ne ha hσ
          i S hS _ hd hR hZ
        exact ⟨w, kw, fun _ => ⟨hw, hkw, hw1, hw2⟩⟩
      choose w kw hw using hcorr
      set 𝒮 := Finset.univ.filter fun S : Finset (Fin (r + 1)) => a.succ ∉ S ∧ S.card + n = r
      set K' := K + ∑ S ∈ 𝒮, kw S
      refine ⟨y + ∑ S ∈ 𝒮, w S, add_mem hy (Submodule.sum_mem _ fun S hS => (hw S (Finset.mem_filter.1 hS).2.1).1), ⟨K', ?_⟩, ?_⟩
      · rw [map_add, map_sum]
        refine add_mem (gmono y K K' (by omega) hK) (Submodule.sum_mem _ fun S hS => ?_)
        refine gmono _ (kw S) K' ?_ (hw S (Finset.mem_filter.1 hS).2.1).2.1
        have := Finset.single_le_sum (f := kw) (fun _ _ => Nat.zero_le _) hS
        omega
      · intro S' hS' hc'
        rw [Cadd, Csum]
        by_cases hlev : r + 1 ≤ S'.card + n
        ·
          have h0 : ∑ S ∈ 𝒮, C (w S) S' ∈ boundary₂ Y.E 𝔟 _ := Submodule.sum_mem _ fun S hS => by
            have hS2 := (Finset.mem_filter.1 hS).2
            refine (hw S hS2.1).2.2.2 S' hS' fun hsub => ?_
            have := Finset.card_le_card hsub; omega
          have := add_mem (hc S' hS' hlev) h0
          convert this using 1; abel
        ·
          have hmem : S' ∈ 𝒮 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hS', by omega⟩
          rw [← Finset.add_sum_erase _ _ hmem]
          have h0 : ∑ S ∈ 𝒮.erase S', C (w S) S' ∈ boundary₂ Y.E 𝔟 _ := Submodule.sum_mem _ fun S hS => by
            have hS1 := Finset.ne_of_mem_erase hS
            have hS2 := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hS)).2
            refine (hw S hS2.1).2.2.2 S' hS' fun hsub => hS1 ?_
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have := add_mem (hw S' hS').2.2.1 h0
          convert this using 1; abel
  obtain ⟨y, hy, ⟨K, hK⟩, hc⟩ := P (r + 1)
  exact ⟨y, hy, ⟨K, hK⟩, fun S hS => hc S hS (by omega)⟩

theorem cut_surj (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    [Fact p.Prime] (odd : 2 < p) (chk : (p : k) = 0) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
    {s γ : A} {σ τ : DegreewiseAddEnd Y.E}
    (ch : σ.IsChainEndomorphism ∧ τ.IsChainEndomorphism) (right : ∀ i v, s • σ i v = v) (left : ∀ i v, τ i (γ • v) = v) (comm : Commute σ τ)
    (lin : σ.Lin γ ∧ τ.Lin s)
    (const : ∀ g ∈ Set.range (fun ν => (op (t.lift ν)).E) ∪ (· • 1) '' insert ϖ (Set.range f),
      Commute σ (DegreewiseAddEnd.of g) ∧ Commute τ (DegreewiseAddEnd.of g)) [IsDomain O] (h : t.Zero (π s) (π γ)) (ne : π s ≠ 0) {a : Fin r} (ha : dZ a.succ = (op t.Za).E) (hσ : dZ 0 = (op t.Zσ).E)
    (ε : Finset (Fin r) → DegreewiseAddEnd Y.E)
    (hε : ε = fun J => DegreewiseAddEnd.of (evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (if a ∈ J then DegreewiseAddEnd.of (γ • 1) * τ else 1) * (1 - σ * DegreewiseAddEnd.of (s • 1))) :
    ∀ i (v : ∀ J : Finset (Fin r), cyc Y.E (.span {ϖ}) (i + (g + J.card))), ∃ y ∈ Y.dead (.span {ϖ}) i,
      (∃ k : ℕ, ((((u • t.z f fun ν => (op ν).B) - 1) ^ k : End Y.B).f i).hom y ∈ boundary₂ Y.B (.span {ϖ}) i) ∧
      ∀ J, ε J _ (φ J i (i + (g + J.card)) y - (v J).1) ∈ boundary₂ Y.E (.span {ϖ}) _ := by
  subst hε
  set 𝔟 : Ideal A := .span {ϖ} with h𝔟
  intro i v
  have capCh : ∀ c, IsChainMapMod 𝔟 (capDeg c) (Φ.capB c) := fun c => (laws.cap_isChainMap c).1
  have two := inj_two_unit (k := k) (O := O) (π := π) (f := f) odd chk ker sec
  have cRoot : Φ.c false ^ (p - 2 + 1) - 1 ∈ 𝔟 := by rw [show p - 2 + 1 = p - 1 by omega]; exact laws.root false
  let eE : End Y.E := evalWords f (fun ν => (op (t.lift ν)).E) t.e
  let lE : End Y.E := evalLetters f (fun ν => (op ν).E) t.ℓ
  have σϖ : Commute σ (DegreewiseAddEnd.of (ϖ • 1)) := (const _ (Or.inr ⟨ϖ, Set.mem_insert _ _, rfl⟩)).1
  have τϖ : Commute τ (DegreewiseAddEnd.of (ϖ • 1)) := (const _ (Or.inr ⟨ϖ, Set.mem_insert _ _, rfl⟩)).2
  have ρbdy : ∀ {j} {w : Y.E.X j}, w ∈ boundary₂ Y.E 𝔟 j → ((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) j w ∈ boundary₂ Y.E 𝔟 j := by
    intro j w hw
    show w - σ j (s • w) ∈ _
    exact sub_mem hw (aEnd_map_boundaries_of_isCh_commute ch.1 σϖ (Submodule.smul_mem _ s hw))
  have γτbdy : ∀ {j} {w : Y.E.X j}, w ∈ boundary₂ Y.E 𝔟 j → ((DegreewiseAddEnd.of (γ • 1) * τ : DegreewiseAddEnd Y.E)) j w ∈ boundary₂ Y.E 𝔟 j := by
    intro j w hw
    show γ • τ j w ∈ _
    exact Submodule.smul_mem _ γ (aEnd_map_boundaries_of_isCh_commute ch.2 τϖ hw)
  let EJ : Finset (Fin r) → DegreewiseAddEnd Y.E := fun J => DegreewiseAddEnd.of eE * (if a ∈ J then DegreewiseAddEnd.of (γ • 1) * τ else 1) * (1 - σ * DegreewiseAddEnd.of (s • 1))
  have EJbdy : ∀ J j (w : Y.E.X j), w ∈ boundary₂ Y.E 𝔟 j → EJ J j w ∈ boundary₂ Y.E 𝔟 j := by
    intro J j w hw
    by_cases haJ : a ∈ J
    · show app eE j (((if a ∈ J then DegreewiseAddEnd.of (γ • 1) * τ else 1 : DegreewiseAddEnd Y.E)) j (((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) j w)) ∈ _
      rw [if_pos haJ]; exact app_mem_boundaries _ (γτbdy (ρbdy hw))
    · show app eE j (((if a ∈ J then DegreewiseAddEnd.of (γ • 1) * τ else 1 : DegreewiseAddEnd Y.E)) j (((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) j w)) ∈ _
      rw [if_neg haJ]; exact app_mem_boundaries _ (ρbdy hw)
  let CC : List (Cap r) → ∀ k' j : ℤ, Y.B.X i → Y.E.X j := fun η k' j y => Φ.aug k' j (word Φ.capB η i k' y)
  have CCadd : ∀ η k' j y y', CC η k' j (y + y') = CC η k' j y + CC η k' j y' := fun η k' j y y' => by simp only [CC, map_add]
  have CCtr : ∀ η k₁ j₁ k₂ j₂ (hk : k₁ = k₂) (hj : j₁ = j₂) y, CC η k₂ j₂ y = tr hj (CC η k₁ j₁ y) := fun η k₁ j₁ k₂ j₂ hk hj y =>
    tr_two _ _ hk hj y
  have trtr : ∀ {j₁ j₂ : ℤ} (h₁ : j₁ = j₂) (h₂ : j₂ = j₁) (x : Y.E.X j₁), tr h₂ (tr h₁ x) = x := by
    intro j₁ j₂ h₁ h₂ x; subst h₁; rfl
  have P1 : ∀ J : Finset (Fin r), (J.sort.map fun a => (some a.succ : Cap r)).Perm ((J.map (Fin.succEmb r)).sort.map some) := by
    intro J
    rw [List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).map fun a b h => Fin.succ_injective _ (Option.some_injective _ h))
      ((Finset.sort_nodup _ _).map (Option.some_injective _))]
    intro x
    simp only [List.mem_map, Finset.mem_sort, Finset.mem_map, Fin.coe_succEmb]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j.succ, ⟨j, hj, rfl⟩, rfl⟩
    · rintro ⟨b, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩

  choose uJ huJ using fun J => comp_kos laws.kos J
  choose ε1 hε1 using fun J => comp_perm capCh laws.cap_comm laws.augmentation_compatibility (P1 J)
  have st1 : ∀ J : Finset (Fin r), ∃ x ∈ cyc Y.E 𝔟 (i + (g + J.card)), app eE _ x - x ∈ boundary₂ Y.E 𝔟 _ ∧
      app (eE * (op t.Z).E) _ x ∈ boundary₂ Y.E 𝔟 _ ∧
      app eE _ (((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) _ (x - (v J).1)) ∈ boundary₂ Y.E 𝔟 _ :=
    fun J => res_surj t odd su ker sec laws po hu faith ch right left comm lin const h _ (v J).1 (v J).2
  choose x₁ hx₁c hx₁ using st1
  let Jof : Finset (Fin (r + 1)) → Finset (Fin r) := fun S => Finset.univ.filter fun j => j.succ ∈ S
  have JofMap : ∀ J : Finset (Fin r), Jof (J.map (Fin.succEmb r)) = J := by intro J; ext j; simp [Jof]
  have mapJof : ∀ S : Finset (Fin (r + 1)), (0 : Fin (r + 1)) ∉ S → (Jof S).map (Fin.succEmb r) = S := by
    intro S h0; ext b; simp only [Jof, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_succEmb]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hb
      have hb0 : b ≠ 0 := fun e => h0 (e ▸ hb)
      exact ⟨b.pred hb0, by rwa [Fin.succ_pred], Fin.succ_pred _ _⟩
  have cardJof : ∀ S : Finset (Fin (r + 1)), (0 : Fin (r + 1)) ∉ S → (Jof S).card = S.card := by
    intro S h0
    calc (Jof S).card = ((Jof S).map (Fin.succEmb r)).card := (Finset.card_map _).symm
      _ = S.card := by rw [mapJof S h0]
  let β : Finset (Fin r) → A := fun J => (((uJ J)⁻¹ : Aˣ) : A) * ((((ε1 J)⁻¹ : ℤˣ) : ℤ) : A)
  let t₁ : ∀ S : Finset (Fin (r + 1)), Y.E.X (i + S.card + g) := fun S =>
    if h0 : (0 : Fin (r + 1)) ∉ S then
      tr (show i + (g + ((Jof S).card : ℤ)) = i + S.card + g by rw [cardJof S h0]; ring) (β (Jof S) • x₁ (Jof S))
    else 0
  have htg₁ : ∀ S, a.succ ∉ S → t₁ S ∈ cyc Y.E 𝔟 _ ∧ app eE _ (t₁ S) - t₁ S ∈ boundary₂ Y.E 𝔟 _ ∧
      app (eE * (op t.Z).E) _ (t₁ S) ∈ boundary₂ Y.E 𝔟 _ := by
    intro S _
    by_cases h0 : (0 : Fin (r + 1)) ∉ S
    · simp only [t₁, dif_pos h0]
      refine ⟨(tr_cyc _).2 (Submodule.smul_mem _ _ (hx₁c _)), ?_, ?_⟩
      · rw [tr_app, ← tr_sub, tr_mem_boundaries_iff, map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ (hx₁ _).1
      · rw [tr_app, tr_mem_boundaries_iff, map_smul]; exact Submodule.smul_mem _ _ (hx₁ _).2.1
    · simp only [t₁, dif_neg h0]
      exact ⟨zero_mem _, by simp, by simp⟩
  obtain ⟨y₁, hy₁, hg₁, hc₁⟩ := exists_prescribed_word_components t odd chk su ker sec laws po hu faith ch right left comm lin const h ne ha hσ i t₁ htg₁

  have P3 : ∀ J : Finset (Fin r), a ∈ J → (J.sort.map fun a => (some a.succ : Cap r)).Perm
      (some a.succ :: (J.erase a).sort.map fun a => (some a.succ : Cap r)) := by
    intro J haJ
    rw [List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).map fun a b h => Fin.succ_injective _ (Option.some_injective _ h))]
    · intro x
      simp only [List.mem_map, Finset.mem_sort, List.mem_cons, Finset.mem_erase]
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_cases hja : j = a
        · exact Or.inl (by rw [hja])
        · exact Or.inr ⟨j, ⟨hja, hj⟩, rfl⟩
      · rintro (rfl | ⟨j, ⟨_, hj⟩, rfl⟩)
        · exact ⟨a, haJ, rfl⟩
        · exact ⟨j, hj, rfl⟩
    · refine List.nodup_cons.2 ⟨?_, (Finset.sort_nodup _ _).map fun a b h => Fin.succ_injective _ (Option.some_injective _ h)⟩
      simp
  choose ε3 hε3 using fun J (haJ : a ∈ J) => comp_perm capCh laws.cap_comm laws.augmentation_compatibility (P3 J haJ)
  have P2 : ∀ J : Finset (Fin r), (some (0 : Fin (r + 1)) :: (J.erase a).sort.map fun a => (some a.succ : Cap r)).Perm
      ((insert (0 : Fin (r + 1)) ((J.erase a).map (Fin.succEmb r))).sort.map some) := by
    intro J
    refine (List.Perm.cons _ (P1 _)).trans ?_
    rw [List.perm_ext_iff_of_nodup]
    · intro x
      simp only [List.mem_cons, List.mem_map, Finset.mem_sort, Finset.mem_insert]
      constructor
      · rintro (rfl | ⟨b, hb, rfl⟩)
        · exact ⟨0, Or.inl rfl, rfl⟩
        · exact ⟨b, Or.inr hb, rfl⟩
      · rintro ⟨b, (rfl | hb), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b, hb, rfl⟩
    · refine List.nodup_cons.2 ⟨?_, (Finset.sort_nodup _ _).map (Option.some_injective _)⟩
      simp [Fin.succ_ne_zero]
    · exact (Finset.sort_nodup _ _).map (Option.some_injective _)
  choose ε2 hε2 using fun J => comp_perm capCh laws.cap_comm laws.augmentation_compatibility (P2 J)
  have degE : ∀ J : Finset (Fin r), a ∈ J → ((J.erase a).card : ℤ) + 1 = J.card := by
    intro J haJ; rw [Finset.card_erase_of_mem haJ]; have := Finset.card_pos.2 ⟨a, haJ⟩; push_cast [Nat.sub_add_cancel this]; omega
  let q : ∀ J : Finset (Fin r), a ∈ J → Y.E.X (i + (g + J.card)) := fun J haJ =>
    ((uJ J : Aˣ) : A) • ε3 J haJ • CC (some a.succ :: (J.erase a).sort.map fun a => some a.succ) (i + J.card) (i + (g + J.card)) y₁
  have hqc : ∀ (J : Finset (Fin r)) (haJ : a ∈ J), q J haJ ∈ cyc Y.E 𝔟 (i + (g + J.card)) := by
    intro J haJ
    refine Submodule.smul_mem _ _ (inj_units_mem _ _ ((preserves_of_isChainMap laws.augmentation_compatibility _ _ (by ring)).1 _ ((pres_word capCh _ i _ ?_).1 y₁ hy₁.1)))
    rw [inj_deg_some, inj_deg_w, ← degE J haJ]
  have st2 : ∀ (J : Finset (Fin r)) (haJ : a ∈ J), ∃ x ∈ cyc Y.E 𝔟 (i + (g + J.card)), app eE _ x - x ∈ boundary₂ Y.E 𝔟 _ ∧
      app (eE * (op t.Z).E) _ x ∈ boundary₂ Y.E 𝔟 _ ∧
      ∀ x' ∈ cyc Y.E 𝔟 (i + (g + J.card)), app eE _ x' - x' ∈ boundary₂ Y.E 𝔟 _ →
        app (eE * (op t.Za).E * lE) _ x' + app (eE * (op t.Zσ).E * lE) _ x ∈ boundary₂ Y.E 𝔟 _ →
        ((DegreewiseAddEnd.of eE * (DegreewiseAddEnd.of (γ • 1) * τ) * (1 - σ * DegreewiseAddEnd.of (s • 1)) : DegreewiseAddEnd Y.E)) _ (x' - ((v J).1 - q J haJ)) ∈ boundary₂ Y.E 𝔟 _ :=
    fun J haJ => res_surj_pair t odd su ker sec laws po hu faith ch right left comm lin const h _ _ (sub_mem (v J).2 (hqc J haJ))
  choose x₂ hx₂c hx₂ using st2

  let Jσ : Finset (Fin (r + 1)) → Finset (Fin r) := fun S => insert a (Jof S)
  have haJσ : ∀ S, a ∈ Jσ S := fun S => Finset.mem_insert_self _ _
  have cardJσ : ∀ S : Finset (Fin (r + 1)), (0 : Fin (r + 1)) ∈ S → a.succ ∉ S → ((Jσ S).card : ℤ) = S.card := by
    intro S h0 ha'
    have hnot : a ∉ Jof S := by simp [Jof, ha']
    have hm : (Jof S).map (Fin.succEmb r) = S.erase 0 := by
      ext b; simp only [Jof, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_succEmb, Finset.mem_erase]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨Fin.succ_ne_zero _, hj⟩
      · rintro ⟨hb0, hb⟩; exact ⟨b.pred hb0, by rwa [Fin.succ_pred], Fin.succ_pred _ _⟩
    have c1 : (Jof S).card = (S.erase 0).card := by rw [← hm, Finset.card_map]
    have c2 := Finset.card_erase_add_one h0
    simp only [Jσ, Finset.card_insert_of_notMem hnot]
    push_cast; omega
  let γ₂ : ∀ J : Finset (Fin r), a ∈ J → A := fun J haJ => (((uJ J)⁻¹ : Aˣ) : A) * ((((ε3 J haJ * ε2 J)⁻¹ : ℤˣ) : ℤ) : A)
  let t₂ : ∀ S : Finset (Fin (r + 1)), Y.E.X (i + S.card + g) := fun S =>
    if h0 : (0 : Fin (r + 1)) ∈ S ∧ a.succ ∉ S then
      tr (show i + (g + ((Jσ S).card : ℤ)) = i + S.card + g by rw [cardJσ S h0.1 h0.2]; ring)
        (γ₂ (Jσ S) (haJσ S) • x₂ (Jσ S) (haJσ S))
    else 0
  have htg₂ : ∀ S, a.succ ∉ S → t₂ S ∈ cyc Y.E 𝔟 _ ∧ app eE _ (t₂ S) - t₂ S ∈ boundary₂ Y.E 𝔟 _ ∧
      app (eE * (op t.Z).E) _ (t₂ S) ∈ boundary₂ Y.E 𝔟 _ := by
    intro S haS
    by_cases h0 : (0 : Fin (r + 1)) ∈ S
    · simp only [t₂, dif_pos (And.intro h0 haS)]
      refine ⟨(tr_cyc _).2 (Submodule.smul_mem _ _ (hx₂c _ _)), ?_, ?_⟩
      · rw [tr_app, ← tr_sub, tr_mem_boundaries_iff, map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ (hx₂ _ _).1
      · rw [tr_app, tr_mem_boundaries_iff, map_smul]; exact Submodule.smul_mem _ _ (hx₂ _ _).2.1
    · simp only [t₂, h0, false_and, dite_false]
      exact ⟨zero_mem _, by simp, by simp⟩
  obtain ⟨y₂, hy₂, hg₂, hc₂⟩ := exists_prescribed_word_components t odd chk su ker sec laws po hu faith ch right left comm lin const h ne ha hσ i t₂ htg₂
  have hyc : y₁ + y₂ ∈ cyc Y.B 𝔟 i := add_mem hy₁.1 hy₂.1
  refine ⟨y₁ + y₂, add_mem hy₁ hy₂, ?_, fun J => ?_⟩
  · obtain ⟨K₁, hK₁⟩ := hg₁
    obtain ⟨K₂, hK₂⟩ := hg₂
    refine ⟨K₁ + K₂, ?_⟩
    show app (((u • t.z f fun ν => (op ν).B) - 1) ^ (K₁ + K₂)) i (y₁ + y₂) ∈ _
    rw [map_add]
    refine add_mem ?_ ?_
    · rw [add_comm, pow_add, app_mul]; exact app_mem_boundaries _ hK₁
    · rw [pow_add, app_mul]; exact app_mem_boundaries _ hK₂

  have HJ1 : ∀ J₁ J₂ : Finset (Fin r), J₁ = J₂ → ∀ T (e₁ : i + (g + (J₁.card : ℤ)) = T) (e₂ : T = i + (g + (J₂.card : ℤ))),
      tr e₂ (tr e₁ (β J₁ • x₁ J₁)) = β J₂ • x₁ J₂ := by
    intro J₁ J₂ hJ; subst hJ; intro T e₁ e₂; exact trtr e₁ e₂ _
  have unitC1 : ∀ (w : Aˣ) (ε : ℤˣ) {j : ℤ} (x : Y.E.X j),
      (w : A) • ε • ((((w⁻¹ : Aˣ) : A) * (((ε⁻¹ : ℤˣ) : ℤ) : A)) • x) = x := by
    intro w ε j x
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul A, smul_smul, smul_smul]
    have e : (w : A) * ((ε : ℤ) : A) * (((w⁻¹ : Aˣ) : A) * (((ε⁻¹ : ℤˣ) : ℤ) : A)) = 1 := by
      calc _ = (((ε : ℤ) : A) * (((ε⁻¹ : ℤˣ) : ℤ) : A)) * ((w : A) * ((w⁻¹ : Aˣ) : A)) := by ring
        _ = 1 := by rw [← Int.cast_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Int.cast_one, Units.mul_inv, one_mul]
    rw [e, one_smul]
  show EJ J _ (φ J i (i + (g + J.card)) (y₁ + y₂) - (v J).1) ∈ boundary₂ Y.E 𝔟 _
  have hφ := huJ J i (y₁ + y₂) hyc
  by_cases haJ : a ∈ J
  ·
    set J' := J.erase a with hJ'
    set η' : List (Cap r) := J'.sort.map fun a => some a.succ with hη'
    set S' := J'.map (Fin.succEmb r) with hS'
    have hdη : (deg η' : ℤ) + 1 = J.card := by rw [hη', inj_deg_w]; exact degE J haJ
    have hcardS' : (S'.card : ℤ) = J'.card := by simp [hS']
    have hZ2 : ∀ η : List (Cap r), η.Nodup → (∀ c ∈ η, ∃ b, c = some b ∧ b ≠ 0 ∧ b ≠ a.succ) →
        ∀ k' j, i + deg η = k' → k' + g = j → CC η k' j y₂ ∈ boundary₂ Y.E 𝔟 j := by
      intro η hn hη k' j hk hj
      set S := Finset.univ.filter fun b => (some b : Cap r) ∈ η with hS
      have hp : η.Perm (S.sort.map some) := by
        rw [List.perm_ext_iff_of_nodup hn ((Finset.sort_nodup _ _).map (Option.some_injective _))]
        intro x
        simp only [hS, List.mem_map, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx; obtain ⟨b, rfl, -, -⟩ := hη x hx; exact ⟨b, hx, rfl⟩
        · rintro ⟨b, hb, rfl⟩; exact hb
      have h0 : (0 : Fin (r + 1)) ∉ S := by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h; obtain ⟨b, e, hb, -⟩ := hη _ h; exact hb (Option.some_injective _ e).symm
      have haS : a.succ ∉ S := by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h; obtain ⟨b, e, -, hb⟩ := hη _ h; exact hb (Option.some_injective _ e).symm
      obtain ⟨ε, hε⟩ := comp_perm capCh laws.cap_comm laws.augmentation_compatibility hp
      have hdS : (S.card : ℤ) = deg η := by rw [inj_deg_perm hp, surj_deg_sort]
      have e1 := hε i y₂ hy₂.1 k' j hk hj
      have e2 : CC (S.sort.map some) k' j y₂ = tr (show i + S.card + g = j by rw [hdS]; omega)
          (CC (S.sort.map some) (i + S.card) (i + S.card + g) y₂) := CCtr _ _ _ _ _ (by rw [hdS]; omega) _ _
      have e3 := hc₂ S haS
      have t2z : t₂ S = 0 := by simp only [t₂, h0, false_and, dite_false]
      rw [t2z, sub_zero] at e3
      have e4 : CC (S.sort.map some) k' j y₂ ∈ boundary₂ Y.E 𝔟 j := by rw [e2, tr_mem_boundaries_iff]; exact e3
      exact (Submodule.sub_mem_iff_left _ (inj_units_mem _ ε e4)).1 e1

    have hη'n : η'.Nodup := (Finset.sort_nodup _ _).map fun a b h => Fin.succ_injective _ (Option.some_injective _ h)
    have hη'l : ∀ c ∈ η', ∃ b, c = some b ∧ b ≠ 0 ∧ b ≠ a.succ := by
      intro c hc
      simp only [hη', List.mem_map, Finset.mem_sort, hJ', Finset.mem_erase] at hc
      obtain ⟨j, ⟨hja, -⟩, rfl⟩ := hc
      exact ⟨j.succ, rfl, Fin.succ_ne_zero _, fun e => hja (Fin.succ_injective _ e)⟩
    obtain ⟨N1, hN1, hrel1⟩ := rel_one t odd su ker sec laws po hu faith
    set k₀ := i + deg η' + 1 with hk₀
    set J₀ := k₀ + g with hJ₀
    have R0 := hrel1 i y₂ hy₂ η'
    have hN : N1 (i + deg η' + g) (i + deg η' + 1 + g) ((Φ.aug ∘[deg η'] word Φ.capB η') i (i + deg η' + g) y₂) ∈
        boundary₂ Y.E 𝔟 (i + deg η' + 1 + g) := by
      rw [comp_app _ _ (rfl : i + deg η' = _)]
      exact (preserves_of_isChainMap hN1 _ _ (by ring)).2 _ (hZ2 η' hη'n hη'l _ _ rfl rfl)
    have R1 := inj_unit_cancel _ le_sup_right cRoot ((Submodule.sub_mem_iff_left _ hN).1 R0)
    let T : Fin (r + 1) → Y.E.X J₀ := fun b => app (show End Y.E from dZ b) J₀ (app lE J₀ (CC (some b :: η') k₀ J₀ y₂))
    have R2 : ∑ b : Fin (r + 1), T b ∈ boundary₂ Y.E 𝔟 J₀ := by
      convert R1 using 2 with b
      simp only [T, CC]
      rw [comp_app _ _ (show i + deg (some b :: η') = k₀ by rw [inj_deg_some, hk₀]; ring)]
    have others : ∀ b ∈ (Finset.univ.erase (0 : Fin (r + 1))).erase a.succ, T b ∈ boundary₂ Y.E 𝔟 J₀ := by
      intro b hb
      have hb1 : b ≠ a.succ := Finset.ne_of_mem_erase hb
      have hb0 : b ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
      refine app_mem_boundaries _ (app_mem_boundaries _ ?_)
      by_cases hbm : some b ∈ η'
      · have hc2 : 2 ≤ List.count (some b) (some b :: η') := by
          rw [List.count_cons_self]; have := List.count_pos_iff.2 hbm; omega
        exact aug_word_capB_mem_boundaries_of_duplicate capCh laws.cap_comm laws.augmentation_compatibility two hc2 hy₂.1 (by rw [inj_deg_some, hk₀]; ring) rfl
      · refine hZ2 _ (List.nodup_cons.2 ⟨hbm, hη'n⟩) ?_ _ _ (by rw [inj_deg_some, hk₀]; ring) rfl
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨b, rfl, hb0, hb1⟩
        · exact hη'l c hc
    have hmem : a.succ ∈ Finset.univ.erase (0 : Fin (r + 1)) := Finset.mem_erase.2 ⟨Fin.succ_ne_zero _, Finset.mem_univ _⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin (r + 1))), ← Finset.sum_erase_add _ _ hmem] at R2
    have R3 : T a.succ + T 0 ∈ boundary₂ Y.E 𝔟 J₀ := by
      have := sub_mem R2 (Submodule.sum_mem _ others)
      rwa [add_assoc, add_sub_cancel_left] at this
    simp only [T] at R3
    rw [ha, hσ] at R3
    have R4 := app_mem_boundaries eE R3
    rw [map_add] at R4
    have hk₀J : k₀ = i + J.card := by rw [hk₀, ← hdη]; ring
    have hJ₀J : J₀ = i + (g + J.card) := by rw [hJ₀, hk₀J]; ring
    have trA : ∀ η'' : List (Cap r), CC η'' (i + J.card) (i + (g + J.card)) y₂ = tr hJ₀J (CC η'' k₀ J₀ y₂) :=
      fun η'' => CCtr _ _ _ _ _ hk₀J hJ₀J _
    have relJ : app (eE * (op t.Za).E * lE) _ (CC (some a.succ :: η') (i + J.card) (i + (g + J.card)) y₂) +
        app (eE * (op t.Zσ).E * lE) _ (CC (some 0 :: η') (i + J.card) (i + (g + J.card)) y₂) ∈ boundary₂ Y.E 𝔟 _ := by
      rw [trA, trA, app_mul, app_mul, app_mul, app_mul, tr_app, tr_app, tr_app, tr_app, tr_app, tr_app, ← tr_add, tr_mem_boundaries_iff]
      exact R4

    have HJ2 : ∀ J₁ J₂ : Finset (Fin r), J₁ = J₂ → ∀ (h₁ : a ∈ J₁) (h₂ : a ∈ J₂) T (e₁ : i + (g + (J₁.card : ℤ)) = T)
        (e₂ : T = i + (g + (J₂.card : ℤ))), tr e₂ (tr e₁ (γ₂ J₁ h₁ • x₂ J₁ h₁)) = γ₂ J₂ h₂ • x₂ J₂ h₂ := by
      intro J₁ J₂ hJ; subst hJ; intro h₁ h₂ T e₁ e₂; exact trtr e₁ e₂ _
    have unitC2 : ∀ (w : Aˣ) (ε ε' : ℤˣ) {j : ℤ} (x : Y.E.X j),
        (w : A) • ε • ε' • ((((w⁻¹ : Aˣ) : A) * ((((ε * ε')⁻¹ : ℤˣ) : ℤ) : A)) • x) = x := by
      intro w ε ε' j x
      rw [← mul_smul ε]
      exact unitC1 w (ε * ε') x
    set Sσ := insert (0 : Fin (r + 1)) S' with hSσ
    have h0σ : (0 : Fin (r + 1)) ∈ Sσ := Finset.mem_insert_self _ _
    have h0S' : (0 : Fin (r + 1)) ∉ S' := by simp [hS', Fin.succ_ne_zero]
    have haσ : a.succ ∉ Sσ := by
      simp only [hSσ, Finset.mem_insert, hS', Finset.mem_map, Fin.coe_succEmb, hJ', Finset.mem_erase, not_or]
      refine ⟨Fin.succ_ne_zero _, ?_⟩
      rintro ⟨j, ⟨hja, -⟩, e⟩; exact hja (Fin.succ_injective _ e)
    have hJσ : Jσ Sσ = J := by
      have : Jof Sσ = J' := by
        ext j; simp [Jof, hSσ, hS', Fin.succ_ne_zero]
      simp only [Jσ, this, hJ', Finset.insert_erase haJ]
    have hSσc : (Sσ.card : ℤ) = J.card := by
      have : (Sσ.card : ℤ) = S'.card + 1 := by rw [hSσ, Finset.card_insert_of_notMem h0S']; push_cast; ring
      rw [this, hcardS']; exact degE J haJ
    have q2 := hε2 J i y₂ hy₂.1 (i + J.card) (i + (g + J.card)) (by rw [inj_deg_some, inj_deg_w, ← degE J haJ]) (by ring)
    have e1 : CC (Sσ.sort.map some) (i + J.card) (i + (g + J.card)) y₂ =
        tr (show i + Sσ.card + g = i + (g + J.card) by rw [hSσc]; ring) (CC (Sσ.sort.map some) (i + Sσ.card) (i + Sσ.card + g) y₂) :=
      CCtr _ _ _ _ _ (by rw [hSσc]) _ _
    have t2v : tr (show i + Sσ.card + g = i + (g + J.card) by rw [hSσc]; ring) (t₂ Sσ) = γ₂ J haJ • x₂ J haJ := by
      simp only [t₂, dif_pos (And.intro h0σ haσ)]
      exact HJ2 _ _ hJσ _ _ _ _ _
    have dσ : CC (Sσ.sort.map some) (i + J.card) (i + (g + J.card)) y₂ - γ₂ J haJ • x₂ J haJ ∈ boundary₂ Y.E 𝔟 _ := by
      rw [e1, ← t2v, ← tr_sub, tr_mem_boundaries_iff]; exact hc₂ Sσ haσ
    have dX : ((uJ J : Aˣ) : A) • ε3 J haJ • CC (some 0 :: η') (i + J.card) (i + (g + J.card)) y₂ - x₂ J haJ ∈ boundary₂ Y.E 𝔟 _ := by
      have a1 := Submodule.smul_mem _ ((uJ J : Aˣ) : A) (inj_units_mem _ (ε3 J haJ) q2)
      have a2 := Submodule.smul_mem _ ((uJ J : Aˣ) : A) (inj_units_mem _ (ε3 J haJ) (inj_units_mem _ (ε2 J) dσ))
      have key : ((uJ J : Aˣ) : A) • ε3 J haJ • ε2 J • (γ₂ J haJ • x₂ J haJ) = x₂ J haJ := unitC2 _ _ _ _
      simp only [CC, hSσ, hS', hJ', hη'] at a1 a2 ⊢
      have a3 := add_mem a1 a2
      rw [← key]
      convert a3 using 1
      simp only [smul_sub]
      abel
    set X' := ((uJ J : Aˣ) : A) • ε3 J haJ • CC (some a.succ :: η') (i + J.card) (i + (g + J.card)) y₂ with hX'
    have hka : i + deg (some a.succ :: η') = i + J.card := by rw [inj_deg_some, ← hdη]
    have hX'c : X' ∈ cyc Y.E 𝔟 _ :=
      Submodule.smul_mem _ _ (inj_units_mem _ _ ((preserves_of_isChainMap laws.augmentation_compatibility _ _ (by ring)).1 _ ((pres_word capCh _ i _ hka).1 y₂ hy₂.1)))
    have hX'R : app eE _ X' - X' ∈ boundary₂ Y.E 𝔟 _ := by
      have := (surj_compK0 t odd su ker sec laws po hu faith hy₂ hg₂ (some a.succ :: η') hka (show i + J.card + g = i + (g + J.card) by ring)).1
      have := Submodule.smul_mem _ ((uJ J : Aˣ) : A) (inj_units_mem _ (ε3 J haJ) this)
      rw [hX', map_smul, LinearMap.map_smul_of_tower, ← smul_sub, ← smul_sub]
      exact this
    have hrel : app (eE * (op t.Za).E * lE) _ X' + app (eE * (op t.Zσ).E * lE) _ (x₂ J haJ) ∈ boundary₂ Y.E 𝔟 _ := by
      have h1 := Submodule.smul_mem _ ((uJ J : Aˣ) : A) (inj_units_mem _ (ε3 J haJ) relJ)
      have h2 := app_mem_boundaries (eE * (op t.Zσ).E * lE) dX
      rw [map_sub] at h2
      have h3 := sub_mem h1 h2
      convert h3 using 1
      rw [hX', map_smul, LinearMap.map_smul_of_tower, map_smul, LinearMap.map_smul_of_tower, smul_add, smul_add]
      abel
    have hfin := (hx₂ J haJ).2.2 X' hX'c hX'R hrel
    have dφ : φ J i (i + (g + J.card)) (y₁ + y₂) - (q J haJ + X') ∈ boundary₂ Y.E 𝔟 _ := by
      have d2 := Submodule.smul_mem _ ((uJ J : Aˣ) : A)
        (hε3 J haJ i (y₁ + y₂) hyc (i + J.card) (i + (g + J.card)) (by rw [inj_deg_w]) (by ring))
      have := add_mem hφ d2
      rw [smul_sub, sub_add_sub_cancel] at this
      convert this using 2
      simp only [q, hX', CC, hη', hJ', map_add, smul_add]
    have hEJ : ∀ w : Y.E.X (i + (g + J.card)), EJ J _ w =
        ((DegreewiseAddEnd.of eE * (DegreewiseAddEnd.of (γ • 1) * τ) * (1 - σ * DegreewiseAddEnd.of (s • 1)) : DegreewiseAddEnd Y.E)) _ w := by
      intro w
      show app eE _ (((if a ∈ J then DegreewiseAddEnd.of (γ • 1) * τ else 1 : DegreewiseAddEnd Y.E)) _ _) = _
      rw [if_pos haJ]; rfl
    have := add_mem (EJbdy J _ _ dφ) (show EJ J _ (X' - ((v J).1 - q J haJ)) ∈ boundary₂ Y.E 𝔟 _ by rw [hEJ]; exact hfin)
    rw [← map_add] at this
    convert this using 2
    abel
  · set S := J.map (Fin.succEmb r) with hS
    have h0 : (0 : Fin (r + 1)) ∉ S := by simp [hS, Fin.succ_ne_zero]
    have haS : a.succ ∉ S := by simp [hS, haJ]
    have hSc : (S.card : ℤ) = J.card := by simp [hS]
    have hp := hε1 J i (y₁ + y₂) hyc (i + J.card) (i + (g + J.card)) (by rw [inj_deg_w]) (by ring)
    have e1 : CC (S.sort.map some) (i + J.card) (i + (g + J.card)) (y₁ + y₂) =
        tr (show i + S.card + g = i + (g + J.card) by rw [hSc]; ring) (CC (S.sort.map some) (i + S.card) (i + S.card + g) (y₁ + y₂)) :=
      CCtr _ _ _ _ _ (by rw [hSc]) _ _
    have t2z : t₂ S = 0 := by simp only [t₂, h0, false_and, dite_false]
    have t1v : tr (show i + S.card + g = i + (g + J.card) by rw [hSc]; ring) (t₁ S) = β J • x₁ J := by
      simp only [t₁, dif_pos h0]
      exact HJ1 _ _ (JofMap J) _ _ _
    have c12 : CC (S.sort.map some) (i + S.card) (i + S.card + g) (y₁ + y₂) - t₁ S ∈ boundary₂ Y.E 𝔟 _ := by
      rw [CCadd]
      have := add_mem (hc₁ S haS) (hc₂ S haS)
      rw [t2z, sub_zero] at this
      convert this using 1; abel
    have d3 : CC (S.sort.map some) (i + J.card) (i + (g + J.card)) (y₁ + y₂) - β J • x₁ J ∈ boundary₂ Y.E 𝔟 _ := by
      rw [e1, ← t1v, ← tr_sub, tr_mem_boundaries_iff]; exact c12
    have d2 := Submodule.smul_mem _ ((uJ J : Aˣ) : A) hp
    have d3' := Submodule.smul_mem _ ((uJ J : Aˣ) : A) (inj_units_mem _ (ε1 J) d3)
    have dtot := add_mem (add_mem hφ d2) d3'
    rw [smul_sub, smul_sub, smul_sub, unitC1] at dtot
    have dφ : φ J i (i + (g + J.card)) (y₁ + y₂) - x₁ J ∈ boundary₂ Y.E 𝔟 _ := by
      convert dtot using 1; abel
    have hEJ : EJ J _ (x₁ J - (v J).1) = app eE _ (((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) _ (x₁ J - (v J).1)) := by
      show app eE _ (((if a ∈ J then DegreewiseAddEnd.of (γ • 1) * τ else 1 : DegreewiseAddEnd Y.E)) _ _) = _
      rw [if_neg haJ]; rfl
    have := add_mem (EJbdy J _ _ dφ) (show EJ J _ (x₁ J - (v J).1) ∈ boundary₂ Y.E 𝔟 _ by rw [hEJ]; exact (hx₁ J).2.2)
    rw [← map_add, sub_add_sub_cancel] at this
    exact this

end ArtinAllFieldsProofs.PolynomialRealisedMatrices
