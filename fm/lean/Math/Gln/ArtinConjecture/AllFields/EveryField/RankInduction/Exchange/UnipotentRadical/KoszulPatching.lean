import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.GradedMapPatching
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.KrullExtension
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh CochainComplex HomComplex
open scoped CyclicPatchedModules
variable {A A' ι : Type} [CommRing A] [CommRing A'] {R : ℕ → Type} [∀ j, CommRing (R j)] (x : StageRingProduct R →+* A)

theorem mem_of_stages {I : Ideal (StageRingProduct R)} (fg : I.FG) {a : StageRingProduct R} (h : ∀ i, a i ∈ I.map (Pi.evalRingHom _ i)) : a ∈ I := by
  obtain ⟨n, s, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  simp only [Ideal.submodule_span_eq, Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun] at h ⊢
  choose c e using h
  exact ⟨fun l i => c i l, funext fun i => by rw [Finset.sum_apply]; exact e i⟩

theorem patch_koszul [Fintype ι] [DecidableEq ι] {X Y Z : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (a : Finset ι → ι → StageRingProduct R) (g : ∀ i, Finset ι → ∀ n : ℕ, Cochain (X i) (Y i) n)
    (rel : ∀ (i : StageIndex₂) J (n : ℕ), (-(-1) ^ n : R i.1) • δ n (n + 1 : ℕ) (g i J n) = ∑ l ∈ Jᶜ, a J l i • g i (insert l J) (n + 1)) (top : ∀ i n, g i .univ n = 0)
    (q : ∀ i, X i ⟶ Z i) (q' : ∀ i, Y i ⟶ Z i) (c : StageRingProduct R) (res : ∀ i, g i ∅ 0 ▹ q' i = c i • Cochain.ofHom (q i)) :
    ∃ M : Finset ι → _, (∀ J, MatrixEqCochain (M J) (patchedCochain x (g · J J.card))) ∧
      (∀ (J : Finset ι) (r s : ℤ), r + J.card + 1 = s → CyclicPatchedModules.comm J.card (M J) r s = ∑ l ∈ Jᶜ, x (a J l) • M (insert l J) r s) ∧ M .univ = 0 ∧
      ∀ r z, (((patchingFunctor x).map (X := Y) (Y := Z) q').f r).hom (M ∅ r r z) = x c • (((patchingFunctor x).map (X := X) (Y := Z) q).f r).hom z := by
  refine ⟨fun J => toMat (patchedCochain x (g · J J.card)), fun _ => is_toMat _, fun J r s e => ?_, by simp only [top, patchedCochain_zero, toMat_zero], fun r z => ?_⟩
  · have h : r + (J.card + 1 : ℕ) = s := by omega
    have k := (patchedCochain_smul x _ (-(-1) ^ J.card)).symm.trans (congrArg (patchedCochain x) (funext fun i => rel i J J.card))
    simp only [map_neg, map_pow, map_one, patchedCochain_sum, patchedCochain_smul] at k
    beta_reduce
    rw [(is_toMat _).comm (by omega) r s h, patchedCochain_δ _ _ (by omega), Int.cast_negOnePow_natCast, k]
    let L : Cochain ((patchingFunctor x).obj X) ((patchingFunctor x).obj Y) (J.card + 1 : ℕ) →+ _ := .mk' (fun z => (z.v r s h).hom) fun _ _ => rfl
    refine (map_sum L _ _).trans (Finset.sum_congr rfl fun l m => ?_)
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 m), is_toMat _ r s h]; rfl
  · have k : patchedCochain x (n := 0) (g · ∅ 0) ▹ (patchingFunctor x).map (X := Y) (Y := Z) q' = x c • Cochain.ofHom ((patchingFunctor x).map (X := X) (Y := Z) q) := by
      rw [patchedCochain_ofHom x q, patchedCochain_ofHom x q', ← patchedCochain_smul]; exact (patchedCochain_comp x _ _ _).trans (congrArg (patchedCochain x) (funext res))
    rw [show (fun J => toMat (patchedCochain x (g · J J.card))) ∅ r r = _ from is_toMat (patchedCochain x (n := 0) (g · ∅ 0)) r r (add_zero r)]
    generalize patchedCochain x (n := 0) (g · ∅ 0) = m at k
    simpa using congr(($(k).v r r (add_zero r)).hom z)

theorem patch_diagram [IsNoetherianRing A] [Finite ι] {p : ℕ} {𝔭 : Ideal A} [𝔭.IsPrime] (mem : (p : A) ∈ 𝔭) {ψ : A →+* A'} (hp : IsUnit (ψ p))
    (hψ : ∀ a ∉ 𝔭, IsUnit (ψ a)) {X Y : ι → ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (hX : ∀ a, PerfMod (p : A) ((patchingFunctor x).obj (X a)))
    (hY : ∀ a, PerfMod (p : A) ((patchingFunctor x).obj (Y a))) {O : Type*} (S : ∀ a, O → (X a ⟶ X a)) (S' : ∀ a, O → (Y a ⟶ Y a)) {κ : ι → ι → Type*}
    (F : ∀ a b, κ a b → (X a ⟶ X b)) (F' : ∀ a b, κ a b → (Y a ⟶ Y b)) (le : ι → ι → Prop) {c : ℤ} {o : ι} (g : ∀ i, Cochain (X o i) (Y o i) c) {γ}
    (is : MatrixEqCochain γ (patchedCochain x g)) (cl : ∀ i, δ c (c + 1) (g i) = 0) {Δ} (out : x Δ ∉ 𝔭)
    (h : ∀ e : ℕ, ∃ n : ℕ, ∀ i : StageIndex₂, ∃ (Z : ι → _) (q : ∀ a, Y a i ⟶ Z a) (t : ∀ a, Cochain (X a i) (Z a) c),
      (∀ a k, Red (.span {(p : R i.1) ^ e}) ((q a).f k).hom) ∧ (∀ a, δ c (c + 1) (t a) = 0) ∧
      (∀ a T, ∃ u, q a ≫ u = S' a T i ≫ q a ∧ CochainHomotopic (S a T i ◃ t a) (t a ▹ u)) ∧
      (∀ a b f, le a b → ∃ u, q a ≫ u = F' a b f i ≫ q b ∧ CochainHomotopic (F a b f i ◃ t b) (t a ▹ u)) ∧ CochainHomotopic (t o) (Δ i ^ n • (g i ▹ q o))) :
    let C := patchingFunctor x ⋙ (ArtinAllFields.OperatorCalculus.tens ψ).cx
    ∃ t : ∀ a, CyclicPatchedModules.Mat (C.obj (X a)) (C.obj (Y a)), (∀ a, CyclicPatchedModules.IsChainMapMod ⊥ c (t a)) ∧ (∀ a T, CyclicPatchedModules.Inter ⊥ c (t a) (C.map (S a T)) (C.map (S' a T))) ∧
      (∀ a b f, le a b → CyclicPatchedModules.Null ⊥ c (t b ∘[0] CyclicPatchedModules.mat (C.map (F a b f)) - CyclicPatchedModules.mat (C.map (F' a b f)) ∘[c] t a)) ∧ t o = baseChangeMatrix ψ γ := by
  classical
  choose n Z q t red closed ops arr same using h
  obtain ⟨s, ch, comm, eq⟩ := krull mem hp hψ hX hY (fun a b f f' => ∃ (u : X a ⟶ X b) (u' : Y a ⟶ Y b), (patchingFunctor x).map u = f ∧ (patchingFunctor x).map u' = f' ∧
      ∀ e i, ∃ v, q e i a ≫ v = u' i ≫ q e i b ∧ CochainHomotopic (u i ◃ t e i b) (t e i a ▹ v)) (is.isChain_of_patchedCochain cl) fun e => by
    let Q : ∀ a, Y a ⟶ (Z e · a) := fun a i => q e i a
    refine ⟨_, fun a => (patchingFunctor x).map (Q a), fun a => toMat (patchedCochain x (t e · a)), fun a k => ?_, fun a => (is_toMat _).isChain_of_patchedCochain (closed e · a), ?_,
      x (Δ ^ n e), by rw [map_pow]; exact 𝔭.primeCompl.pow_mem out _, (is_toMat _).null_sub_of_patCo ((is.pcomp (is_mat_patF_map_patchedCochain x (Q o)) (add_zero c)).psmul _) (same e)⟩
    · have := red_patF_map x (a := k) (I := .span {(p : StageRingProduct R) ^ e}) (Submodule.fg_span_singleton _) (Q a)
      simp only [Ideal.map_span, Set.image_singleton, map_pow, map_natCast] at this
      exact this (red e · a k)
    · rintro a b _ _ ⟨u, u', rfl, rfl, k⟩
      choose v sq hm using k e
      exact ⟨_, ((patchingFunctor x).map_commSq (f := Q a) (h := v) (g := u') (i := Q b) ⟨funext sq⟩).w, (is_toMat _).square (is_toMat _) u v hm⟩
  have near : ∀ a, CyclicPatchedModules.Null ⊥ c (s a - Function.update s o (baseChangeMatrix ψ γ) a) :=
    (Function.forall_update_iff s fun a z => CyclicPatchedModules.Null ⊥ c (s a - z)).2 ⟨eq, fun _ _ => by rw [sub_self]; exact .zero⟩
  have move : ∀ {P Q P' Q' : ArtinAllFields.OperatorCalculus.Cx A'} {s t : CyclicPatchedModules.Mat P Q} {s' t' : CyclicPatchedModules.Mat P' Q'} {f f'}, CyclicPatchedModules.Null ⊥ c (s - t) → CyclicPatchedModules.Null ⊥ c (s' - t') →
      CyclicPatchedModules.Null ⊥ c (s' ∘[0] CyclicPatchedModules.mat f - CyclicPatchedModules.mat f' ∘[c] s) → CyclicPatchedModules.Null ⊥ c (t' ∘[0] CyclicPatchedModules.mat f - CyclicPatchedModules.mat f' ∘[c] t) := fun {_ _ _ _ s t s' t' f f'} a b k => by
    convert (k.sub (b.comp (CyclicPatchedModules.isCh_zero_mat f) (by simp))).add ((CyclicPatchedModules.isCh_zero_mat f').comp_null a (by simp)) using 1
    rw [CyclicPatchedModules.sub_comp, CyclicPatchedModules.comp_sub]; abel
  refine ⟨Function.update s o (baseChangeMatrix ψ γ), (Function.forall_update_iff s fun _ z => CyclicPatchedModules.IsChainMapMod ⊥ c z).2 ⟨?_, fun a _ => ch a⟩,
    fun a T => move (near a) (near a) (comm _ _ _ _ ⟨_, _, rfl, rfl, (ops · · a T)⟩),
    fun a b f l => move (near a) (near b) (comm _ _ _ _ ⟨_, _, rfl, rfl, (arr · · a b f l)⟩), Function.update_self ..⟩
  refine MatrixEqCochain.isChainMap_of_cocycle (z := (patchedCochain x g).map (ArtinAllFields.OperatorCalculus.tens ψ).F) (fun a b h => by rw [baseChangeMatrix, is a b h]; rfl) ?_
  simp only [δ_map, patchedCochain_δ, cl, patchedCochain_zero, Cochain.map_zero]
end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
