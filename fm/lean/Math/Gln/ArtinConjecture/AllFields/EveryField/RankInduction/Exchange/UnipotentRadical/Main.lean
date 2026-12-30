import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.StageStatements
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.SimpleCochains
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.KoszulPatching
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.ChartComplexModel
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh _root_.ArtinAllFields.Cx Topology
open CyclicPatchedModules (IsChainMapMod Inter mat)
open scoped CyclicPatchedModules

set_option hygiene false in
local macro "forget_chart" : tactic => `(tactic| (
  simp -dsimp -zeta only [isT_iff]
  have md := model x D y
  have ni := exists_nice D y
  revert md ni
  generalize opW D x y = op; revert op
  generalize patchedChartComplex D x y = C
  generalize stageOp D y = O; revert O
  generalize stage D y = Φ
  rintro O op ⟨⟩ ni
  choose nice nat using ni))

variable {p N M n m : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Num F} {S : F.Lev} {A A' ι : Type} [CommRing A] [CommRing A']
  {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* A} {y y₁ y₂ : Datum N (StageRingProduct R) S} {U V W : Tower N D.K R}
  {γ : CyclicPatchedModules.Mat ((patchedChartComplex D x y).obj U) ((patchedChartComplex D x y).obj V)} {γ' : CyclicPatchedModules.Mat ((patchedChartComplex D x y).obj V) ((patchedChartComplex D x y).obj W)} (ok : y.Ok)
include ok

variable (D) in
theorem isChar_wild [∀ j, Algebra ℤ_[p] (R j)] (i) : IsChar p (wild p D.K) (D.stageCharacter₂ y i) :=
  have h := D.isChar ok i
  ⟨⟨h.lev.finite.subset h.lev.wild, le_rfl⟩, h.nil, fun k => by
    simpa only [Function.comp_def, part_part, Set.inter_eq_right.2 h.lev.wild] using (h.smooth k).comp_continuous (Lc.continuous_part (wild p D.K))⟩

theorem chrs_part_val_eq_chrW [∀ j, Algebra ℤ_[p] (R j)] {T} (le : T ⊆ wild p D.K) (i k a) : (D.stageCharacter₂ y i k (part T a)).val = (wildIdeleCharacter D y k (part T a)).val i := by
  have := D.stageCharacter_part_wild ok i k (part T a)
  rw [part_part, Set.inter_eq_right.2 le] at this
  exact congrArg Units.val this

theorem IsTransform₂.isChainMap_of_isTransform (h : IsTransform₂ D x y n γ) : IsChainMapMod ⊥ n γ :=
  let ⟨g, c, e⟩ := h
  MatrixEqCochain.isChain_of_patchedCochain (g := g) e fun i => (exists_nice D y i).choose.closed (c i)

theorem IsTransform₂.inter (h : IsTransform₂ D x y n γ) (T) : CyclicPatchedModules.Inter ⊥ n γ (opW D x y T U) (opW D x y T V) := by
  revert γ
  forget_chart
  rintro γ ⟨g, _, ⟨⟩, c, e⟩
  exact MatrixEqCochain.square (g := g) (g' := g) e e (fun i => (O T i).app (U i)) (fun i => (O T i).app (V i)) fun i => (nice i).inter _ (c i)

theorem isT_map (sm : ∀ i k, IsSmoothRep ((V i).X k)) (f : U ⟶ V) : IsTransform₂ D x y 0 (mat ((patchedChartComplex D x y).map f)) :=
  ⟨_, fun i => (exists_nice D y i).choose.isCapped (sm i) (f i), is_mat_patF_map_patchedCochain x (X := fun i => (stage D y i).obj (U i)) fun i => (stage D y i).map (f i)⟩

theorem IsTransform₂.comp (h' : IsTransform₂ D x y m γ') (h : IsTransform₂ D x y n γ) : IsTransform₂ D x y (m + n) (γ' ∘[n] γ) :=
  let ⟨g, c, e⟩ := h
  let ⟨g', c', e'⟩ := h'
  ⟨_, fun i => (exists_nice D y i).choose.mul exists_cup (c i) (c' i), MatrixEqCochain.pcomp (g := g) (f := g') e e' _⟩

variable (x) in
theorem IsRed.patch {I : Ideal (StageRingProduct R)} {q : U ⟶ V} (h : IsRed D I q) (fg : I.FG) (sm : ∀ i k, IsSmoothRep ((U i).X k)) (k) :
    Red (I.map x) (((patchedChartComplex D x y).map q).f k).hom :=
  red_patF_map x (X := fun i => (stage D y i).obj (U i)) fg (fun i => (stage D y i).map (q i)) fun i => ((exists_nice D y i).choose.plain k).red (q i) (sm i) (h i)

variable [∀ j, Algebra ℤ_[p] (R j)] (ok₁ : y₁.Ok) (ok₂ : y₂.Ok) {B B' : Blk N M D.K}
include ok₁

omit ok in
theorem IsRed.blk {I : Ideal (StageRingProduct R)} {π₀ π : Tower M D.K R} {q : π₀ ⟶ π} (h : IsRed D I q) (le : B.V ⊆ wild p _) (sm : ∀ i k, IsSmoothRep ((π₀ i).X k)) :
    IsRed D I ((D.blkWild y₁ B).map q) := fun i k => (h i k).par D.X (isChar_wild D ok₁ i) le (sm i k)

include ok₂

omit ok in
theorem chrs_part_congr_of_chrW_eq {T} (le : T ⊆ wild p D.K) (i) {k l a} (e : wildIdeleCharacter D y₂ k (part T a) = wildIdeleCharacter D y₁ l (part T a)) :
    D.stageCharacter₂ y₂ i k (part T a) = D.stageCharacter₂ y₁ i l (part T a) := Units.ext (by rw [chrs_part_val_eq_chrW ok₁ le, chrs_part_val_eq_chrW ok₂ le, e])

variable (x) in
set_option maxHeartbeats 1000000 in
theorem simple {v : Pl D.K} (hv : v ∈ wild p _) {i j : Fin N} (ij : i.1 + 1 = j) (rf : IsReflect (wild p _) (wildIdeleCharacter D y₁) (wildIdeleCharacter D y₂) v i j)
    {I : Ideal (StageRingProduct R)} (fg : I.FG) (le : collision (wildIdeleCharacter D y₁) v i j ≤ I) :
    ∃ (k : ℕ) (a : Fin (locDeg p v + 1) → A) (c : A)
      (M : Finset (Fin (locDeg p v + 1)) → CyclicPatchedModules.Mat ((patchedChartComplex D x y).obj (D.ordWild y₁)) ((patchedChartComplex D x y).obj (D.ordWild y₂))),
      (∀ l, a l ∈ I.map x) ∧ c - p ^ k ∈ I.map x ∧ (∀ z ∈ collision (wildIdeleCharacter D y₁) v i j, c * x z ∈ Ideal.span (Set.range a)) ∧
      (∀ (J : Finset _) (r s : ℤ), r + J.card + 1 = s →
        CyclicPatchedModules.comm J.card (M J) r s = ∑ l ∈ Jᶜ, ((-1) ^ (J.filter (· < l)).card * a l) • M (insert l J) r s) ∧
      M .univ = 0 ∧ (∀ J : Finset _, J.card = locDeg p v → IsTransform₂ D x y J.card (M J)) ∧
      ∃ (V : _) (q₁ : D.ordWild y₁ ⟶ V) (q₂ : D.ordWild y₂ ⟶ V), IsRed D I q₁ ∧ IsRed D I q₂ ∧
        ∀ r z, (((patchedChartComplex D x y).map q₂).f r).hom (M ∅ r r z) = (p : A) ^ k • (((patchedChartComplex D x y).map q₁).f r).hom z := by
  forget_chart
  obtain ⟨k, h⟩ := exists_simple D.X hv ij
  have sv := Set.singleton_subset_iff.2 hv
  have col : ∀ s : StageIndex₂, collision (D.stageCharacter₂ y₁ s) v i j = (collision (wildIdeleCharacter D y₁) v i j).map (Pi.evalRingHom _ s) := fun s => by
    simp only [collision, Ideal.map_span, ← Set.range_comp, chrs_part_val_eq_chrW ok₁ sv]; rfl
  choose a c ψ W q q' ma mc span rel top r r' res using fun s : StageIndex₂ => h _ _ _ (I.map (Pi.evalRingHom _ s)) (isChar_wild D ok₁ s) (isChar_wild D ok₂ s)
    { here := fun l a => chrs_part_congr_of_chrW_eq ok₁ ok₂ sv s (rf.here l a), away := fun l a => chrs_part_congr_of_chrW_eq ok₁ ok₂ Set.diff_subset s (rf.away l a) }
    ((col s).trans_le (Ideal.map_mono le))
  choose g g1 g2 g3 g4 using fun s => (nice s).koszul_one _ _ (rel s) (top s) (r' s) (isSmoothRep_ind _ _)
    (fun l => Ideal.mul_mem_left _ _ (ma s l)) _ _ (res s)
  obtain ⟨M, is, m1, m2, m3⟩ := patch_koszul x (BruhatCochains.kos fun l s => a s l) g g1 g2 _ _ ((p : StageRingProduct R) ^ k) g4
  simp only [BruhatCochains.kos, map_mul, map_pow, map_neg, map_one, map_natCast] at m1 m3
  refine ⟨k, fun l => x (a · l), x c, M, fun l => Ideal.mem_map_of_mem _ (mem_of_stages fg (ma · l)), ?_, fun z m => ?_, m1, m2,
    fun J e => ⟨_, M J, .rfl, fun s => g3 s J _ (by rw [e, Fintype.card_fin]), is J⟩, fun s => one.obj (W s), fun s => one.map (q s), fun s => one.map (q' s),
    fun s => (r s).one, fun s => (r' s).one, m3⟩
  · simpa only [map_sub, map_pow, map_natCast] using Ideal.mem_map_of_mem x (mem_of_stages (a := c - (p : StageRingProduct R) ^ k) fg mc)
  · have := Ideal.mem_map_of_mem x <| mem_of_stages (a := c * z) (I := .span (.range fun l s => a s l)) (Submodule.fg_span (Set.finite_range _)) fun s => by
      rw [Ideal.map_span, ← Set.range_comp]; exact span s _ ((col s).ge (Ideal.mem_map_of_mem _ m))
    rwa [map_mul, Ideal.map_span, ← Set.range_comp] at this

omit ok ok₁ ok₂ in
theorem IsNode.terms {w π} (h : IsNode D x y y₁ y₂ B B' w π) : ∃ J J₀, ∃ 𝒱 ∈ 𝓝 1, ∀ i k, ¬ Limits.IsZero ((π i).X k) →
    ∃ (π₀ : _) (s : π₀ ⟶ (π i).X k), IsTerm D.X B.V J J₀ 𝒱 π₀ ∧ Red (.span {w i}) s.hom.toLinearMap := by
  obtain ⟨π₀, q, r, h, -⟩ := h
  simp only [IsRed, Ideal.map_span, Set.image_singleton] at r
  obtain ⟨-, J, J₀, a, b, h⟩ | ⟨δ₀, lc, h, rfl⟩ := h
  · refine ⟨J, J₀, _, Filter.univ_mem, fun i k _ => ?_⟩
    obtain ⟨W, sm, fr, t, ⟨e⟩⟩ := h i k
    exact ⟨_, e.inv ≫ (q i).f k, .test W a b sm fr t, (r i k).iso e⟩
  · refine ⟨⊥, ⊥, _, h, fun i k n => ?_⟩
    obtain rfl | ne := eq_or_ne k 0
    · exact ⟨_, (q i).f 0, .ps _ (lc i) fun a m => m i, r i 0⟩
    · have := (Rep.epi_iff_surjective ((q i).f k)).2 (r i k).surj
      exact (n (.of_epi ((q i).f k) (HomologicalComplex.isZero_single_obj_X _ _ _ _ ne))).elim

theorem IsNode.perf (hB : Halves p B B') {w π} (h : IsNode D x y y₁ y₂ B B' w π) : (∀ i k, IsSmoothRep ((π i).X k)) ∧
    PerfMod (p : A) ((patchedChartComplex D x y).obj ((D.blkWild y₁ B).obj π)) ∧ PerfMod (p : A) ((patchedChartComplex D x y).obj ((D.blkWild y₂ B').obj π)) := by
  obtain ⟨π₀, q, r, h, a, b⟩ := h
  have sm : ∀ i k, IsSmoothRep ((π₀ i).X k) := fun i k => by
    obtain ⟨-, J, J₀, -, -, h⟩ | ⟨δ₀, -, -, rfl⟩ := h
    · obtain ⟨W, -, -, -, ⟨e⟩⟩ := h i k
      exact isSm_of_surjective e.inv (isSmoothRep_ind _ _) (Par.linEquiv e.symm).surjective
    · exact sm_one_of_isSm (isSmoothRep_ind _ _) k
  have fg : (Ideal.span {w}).FG := Submodule.fg_span_singleton w
  exact ⟨fun i k => isSm_of_surjective _ (sm i k) (r i k).surj, ⟨_, _, _, a, (r.blk ok₁ hB.le sm).patch x ok fg fun _ _ => isSmoothRep_ind _ _⟩,
    _, _, _, b, (r.blk ok₂ (hB.same ▸ hB.le) sm).patch x ok fg fun _ _ => isSmoothRep_ind _ _⟩

set_option maxHeartbeats 1000000 in
theorem transport [IsNoetherianRing A] [Finite ι] (hB : Halves p B B') (sw : IsSwap p B B' (wildIdeleCharacter D y₁) (wildIdeleCharacter D y₂)) {𝔭 : Ideal A} [𝔭.IsPrime]
    (mem : (p : A) ∈ 𝔭) (clear : ∀ v ∈ B.V, ∀ I, NotBig I → ∃ᶠ a in 𝓝 1, x (gap B (wildIdeleCharacter D y₁) v I a) ∉ 𝔭)
    {ψ : A →+* A'} (hp : IsUnit (ψ p)) (hψ : ∀ a ∉ 𝔭, IsUnit (ψ a)) {π : ι → Tower M D.K R} {w : ι → StageRingProduct R}
    (node : ∀ a, IsNode D x y y₁ y₂ B B' (w a) (π a)) {o : ι} (ho : IsPs D B.V (π o))
    {γ : CyclicPatchedModules.Mat ((patchedChartComplex D x y).obj ((D.blkWild y₁ B).obj (π o))) ((patchedChartComplex D x y).obj ((D.blkWild y₂ B').obj (π o)))} (hγ : IsTransform₂ D x y (radDim p B) γ) :
    let bc := (ArtinAllFields.OperatorCalculus.tens ψ).cx
    let C₁ := D.blkWild y₁ B ⋙ patchedChartComplex D x y ⋙ bc
    let C₂ := D.blkWild y₂ B' ⋙ patchedChartComplex D x y ⋙ bc
    let c : ℤ := radDim p B
    ∃ t : ∀ a, CyclicPatchedModules.Mat (C₁.obj (π a)) (C₂.obj (π a)), (∀ a, IsChainMapMod ⊥ c (t a)) ∧
      (∀ a T, CyclicPatchedModules.Inter ⊥ c (t a) (bc.map (opW D x y T ((D.blkWild y₁ B).obj (π a)))) (bc.map (opW D x y T ((D.blkWild y₂ B').obj (π a))))) ∧
      (∀ a b (f : π a ⟶ π b), w b ∣ w a → CyclicPatchedModules.Null ⊥ c (t b ∘[0] mat (C₁.map f) - mat (C₂.map f) ∘[c] t a)) ∧
      t o = baseChangeMatrix ψ γ := by
  choose J J₀ 𝒱 h𝒱 term using fun a => (node a).terms
  choose sm pX pY using fun a => (node a).perf ok ok₁ ok₂ hB
  obtain ⟨𝒲, h𝒲, main⟩ := transport_stage D.X hB J J₀ h𝒱 rfl
  have sv : ∀ v ∈ B.V, {v} ⊆ wild p D.K := fun v m => Set.singleton_subset_iff.2 (hB.le m)
  obtain ⟨Δ, out, dvd⟩ : ∃ Δ, x Δ ∉ 𝔭 ∧ ∀ i, ∀ v ∈ B.V, ∀ I, NotBig I → ∃ a ∈ 𝒲, gap B (D.stageCharacter₂ y₁ i) v I a ∣ Δ i := by
    classical
    have := ((isChar_wild D ok (0, 0)).lev.finite.subset hB.le).fintype
    choose a out m using fun z : B.V × {I : Finset (Fin N) // NotBig I} => ((clear _ z.1.2 _ z.2.2).and_eventually h𝒲).exists
    refine ⟨∏ z : _ × _, gap B (wildIdeleCharacter D y₁) (z.1 : B.V) (z.2 : Subtype NotBig) (a z), by rw [map_prod]; exact 𝔭.primeCompl.prod_mem fun z _ => out z,
      fun i v hv I nb => ⟨_, m (⟨v, hv⟩, ⟨I, nb⟩), ?_⟩⟩
    rw [Finset.prod_apply]
    refine dvd_trans (dvd_of_eq ?_) (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨v, hv⟩, ⟨I, nb⟩)))
    simp only [gap, chrs_part_val_eq_chrW ok₁ (sv v hv), Pi.sub_apply, Finset.prod_apply]
  revert γ
  revert pX pY
  forget_chart
  rintro pX pY γ ⟨g, _, ⟨⟩, cap, is⟩
  obtain ⟨δ₀, lc, -, eo⟩ := ho
  refine patch_diagram x mem hp hψ (X := fun a i => (Φ i).obj ((D.blkWild y₁ B).obj (π a) i))
    (Y := fun a i => (Φ i).obj ((D.blkWild y₂ B').obj (π a) i)) pX pY
    (fun _ T i => (O T i).app _) (fun _ T i => (O T i).app _) (κ := fun a b => π a ⟶ π b)
    (fun _ _ f i => (Φ i).map ((D.blkWild y₁ B).map f i)) (fun _ _ f i => (Φ i).map ((D.blkWild y₂ B').map f i))
    (fun a b => w b ∣ w a) g is (fun i => (nice i).closed (cap i)) out fun e => (main e).imp fun n h i => ?_
  obtain ⟨Q, q, red, hq⟩ := exists_mod (H := GA D.K M) (.span {(p : R i.1) ^ e})
  let I' := onComplexes (Sh.par D.X (wild p _) (D.stageCharacter₂ y₂ i) B')
  obtain ⟨t, t1, t2, t3, t4⟩ := h _ _ _ (Δ i) (ok.ring _) (isChar_wild D ok₁ i) (isChar_wild D ok₂ i)
    ⟨fun v m l a => chrs_part_congr_of_chrW_eq ok₁ ok₂ (sv v m) i (sw.here v m l a), fun v m l n a => chrs_part_congr_of_chrW_eq ok₁ ok₂ (sv v m) i (sw.back v m l n a),
      fun l a => chrs_part_congr_of_chrW_eq ok₁ ok₂ Set.diff_subset i (sw.away l a)⟩ (dvd i) (π · i) _ (w · i) (fun _ => q _) (fun _ => red _) (term · i) o _ (lc i)
    (congrFun eo i) _ I' rfl rfl (nice i) (g i) (cap i)
  exact ⟨_, fun a => (Φ i).map (I'.map (q (π a i))), t,
    fun a k => ((nice i).plain k).red (I'.map (q _)) (fun _ => isSmoothRep_ind _ _) fun k => (red _ k).par D.X (isChar_wild D ok₂ i) (hB.same ▸ hB.le) (sm a i k), t1,
    fun a T => ⟨_, (O T i).naturality _, t2 a _ (nat i T)⟩,
    fun a b f l => ⟨_, ((Φ i).map_commSq (I'.map_commSq ⟨hq _ _ (f i)⟩)).w, t3 a b _ _ (map_dvd (Pi.evalRingHom _ i) l) (hq _ _ (f i))⟩, t4⟩

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
