import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.DeepPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Basic
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Chebotarev

noncomputable section

open Matrix Function

namespace ArtinSoluble.D.Cond
open Tate Selmer Lines

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T Z : Set (Place p)} {A R ν σ : Type} [CommRing A] [CommRing R]
  [Algebra A R] [Fintype ν] [DecidableEq ν] [Fintype σ] {ρ : MatRep K.toSubgroup ν R} {v : σ → Place p}
  {L : Submodule R (∀ i, Loc K.toSubgroup (v i) → ν → R)} {ℓ e : Marked p → ν → R} {q : Marked p} {J W : Finset (Marked p)}
  {h b : K.toSubgroup → ν → R}

structure IsLine (ρ : MatRep K.toSubgroup ν R) (S : Set (Place p)) (q : Marked p) (l e : ν → R) : Prop where
  std : IsStd K q
  unram : q.w.I ≤ K
  not_mem : q.w ∉ S
  line : IsLineMat 1 (ρ (inK K q.φ)) l 0 0
  one : l ⬝ᵥ e = 1
  fix : ρ (inK K q.φ) *ᵥ e = e

structure AreLines (ρ : MatRep K.toSubgroup ν R) (S : Set (Place p)) (ℓ e : Marked p → ν → R) (J : Finset (Marked p)) : Prop where
  line : ∀ q ∈ J, IsLine ρ S q (ℓ q) (e q)
  distinct : Distinct K J

variable (K S J) in
abbrev lev : Set (Place p) := S ∪ primes K (Subtype.val : J → Marked p)

variable (ρ v) in
abbrev Bd : Submodule R (∀ i, Loc K.toSubgroup (v i) → ν → R) := Submodule.pi Set.univ fun i => ρ.localOneCoboundaries (v i)

variable (v) in
def locs : (K.toSubgroup → ν → R) →ₗ[R] ∀ i, Loc K.toSubgroup (v i) → ν → R :=
  ⟨⟨fun h i => loc (v i) h, fun _ _ => rfl⟩, fun _ _ => rfl⟩

structure IsCond (A : Type) [CommRing A] [Algebra A R] (ρ : MatRep K.toSubgroup ν R) (S Z : Set (Place p))
    (L : Submodule R (∀ i, Loc K.toSubgroup (v i) → ν → R)) : Prop where
  complex : TotallyComplex K.toSubgroup
  level : IsLevel K S
  rep : ρ.IsRep A S
  stable : IsStable K Z
  subset : Z ⊆ S
  reps : IsReps K Z v
  cocycle : ∀ x ∈ L, ∀ i, x i ∈ ρ.localOneCocycles A (v i)
  bd : Bd ρ v ≤ L

abbrev Y (A : Type) [CommRing A] [Algebra A R] (ρ : MatRep K.toSubgroup ν R) (S : Set (Place p))
    (L : Submodule R (∀ i, Loc K.toSubgroup (v i) → ν → R)) (W : Finset (Marked p)) : Submodule R (K.toSubgroup → ν → R) :=
  ρ.cocycles A (lev K S W) ⊓ L.comap (locs v)

variable (K ℓ J W) in
def co : (K.toSubgroup → ν → R) →ₗ[R] W → R :=
  .pi fun q => dotProductBilin R R (ℓ q) ∘ₗ .proj (inK K.toSubgroup (if q.1 ∈ J then q.1.φ else q.1.τ))

theorem co_apply (q : W) : co K ℓ J W h q = ℓ q ⬝ᵥ h (inK K (if q.1 ∈ J then q.1.φ else q.1.τ)) := rfl

theorem co_self_eq_zero : co K ℓ J J h = 0 ↔ ∀ q ∈ J, ℓ q ⬝ᵥ h (inK K q.φ) = 0 := by simp [funext_iff, co_apply]

abbrev SelmerCocycles₂ (A : Type) [CommRing A] [Algebra A R] (ρ : MatRep K.toSubgroup ν R) (S : Set (Place p))
    (L : Submodule R (∀ i, Loc K.toSubgroup (v i) → ν → R)) (ℓ : Marked p → ν → R) (J : Finset (Marked p)) :
    Submodule R (K.toSubgroup → ν → R) := Y A ρ S L J ⊓ LinearMap.ker (co K ℓ J J)

variable (A) in
def pr (x : ∀ i, Loc K.toSubgroup (v i) → ν → R) (b : K.toSubgroup → ν → R) : R := ∑ i, pair A (x i) (loc (v i) b)

def atLine (q : Marked p) (l e : ν → R) (h b : K.toSubgroup → ν → R) : R :=
  l ⬝ᵥ h (inK K q.τ) * e ⬝ᵥ b (inK K q.φ) - l ⬝ᵥ h (inK K q.φ) * e ⬝ᵥ b (inK K q.τ)

theorem lev_mono (h : J ⊆ W) : lev K S J ⊆ lev K S W :=
  Set.union_subset_union_right _ (Set.iUnion_mono' fun q => ⟨⟨q, h q.2⟩, le_rfl⟩)

namespace AreLines
variable (hW : AreLines ρ S ℓ e W)
include hW

theorem mono (h : J ⊆ W) : AreLines ρ S ℓ e J := ⟨fun q hq => hW.line q (h hq), hW.distinct.mono h⟩

theorem new : IsNew K S (Subtype.val : W → Marked p) :=
  ⟨fun q => (hW.line q q.2).std.1, fun q => (hW.line q q.2).not_mem, fun a b g hg e => Subtype.ext (hW.distinct a a.2 b b.2 g hg e)⟩

theorem reps (hZ : IsStable K Z) (hZS : Z ⊆ S) (hv : IsReps K Z v) : IsReps K (lev K Z W) (Sum.elim v fun q : W => q.1.w) :=
  reps_sum hZ Set.subset_union_left hv (by
    rw [Set.union_diff_cancel_left fun _ h => (hW.new.anti hZS).disjoint hZ h.2 h.1]; exact hW.new.isReps)

theorem diff (hS : IsStable K S) : lev K S W \ lev K Z W = S \ Z := by
  ext w; have := hW.new.disjoint hS (w := w); simp only [Set.mem_diff, Set.mem_union]; tauto

theorem τ_mem (h : J ⊆ W) (hq : q ∈ W) (hJ : q ∉ J) : inK K q.τ ∈ inertiaOff K (lev K S J) :=
  τ_mem_inertiaOff (hW.line q hq).std.1 fun H => H.elim (hW.line q hq).not_mem fun H =>
    let ⟨a, g, e⟩ := mem_primes.1 H; hJ (hW.distinct a (h a.2) q hq g g.2 e ▸ a.2)

end AreLines

namespace IsLine
variable {l e : ν → R} (hq : IsLine ρ S q l e)
include hq

theorem row : l ᵥ* ρ (inK K q.φ) = l := by simpa using hq.line.vecMul_φ

theorem base (R' : Type) [CommRing R'] [Algebra R R'] : IsLine (ρ.base R') S q (algebraMap R R' ∘ l) (algebraMap R R' ∘ e) :=
  ⟨hq.std, hq.unram, hq.not_mem, by
    have := hq.line.map (algebraMap R R')
    rwa [map_zero, Matrix.map_one _ (map_zero _) (map_one _)] at this, by rw [← RingHom.map_dotProduct, hq.one, map_one],
    funext fun i => (RingHom.map_mulVec _ (ρ _) _ i).symm.trans (by rw [hq.fix]; rfl)⟩

variable (A) in
theorem tate : IsLine (ρ.tate A) S q e l :=
  ⟨hq.std, hq.unram, hq.not_mem, by rw [Bundle.tate_φ hq.std.1]; exact hq.line.dual (by simp [← map_mul]) hq.one hq.fix,
    (dotProduct_comm _ _).trans hq.one, Bundle.tate_mulVec hq.std.1 hq.row⟩

theorem ρ_τ (hρ : ρ.IsRep A S) : ρ (inK K q.τ) = 1 := hρ.unr _ (τ_mem_inertiaOff hq.std.1 hq.not_mem)

theorem τ_eq (hρ : ρ.IsRep A S) (hh : h ∈ ρ.cocycles A T) : h (inK K q.τ) = (l ⬝ᵥ h (inK K q.τ)) • e := by
  have := Bundle.rel hq.std.1 hh
  rw [hq.ρ_τ hρ, one_mulVec] at this
  exact Bundle.eq_smul_of_fixed hq.line ⟨hq.one, hq.fix⟩ (by linear_combination -this)

variable [CA.IsCNL A]

theorem localInv_eq (hρ : ρ.IsRep A S) : localInv ρ.lin q.w = R ∙ e :=
  le_antisymm (fun _ hx => Submodule.mem_span_singleton.2
    ⟨_, (Bundle.eq_smul_of_fixed hq.line ⟨hq.one, hq.fix⟩ (hx _ (Bundle.φ_smul hq.std.1))).symm⟩)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (Bundle.mem_localInv_of hρ hq.std.1 (by simp [hq.ρ_τ hρ]) hq.fix))

theorem trivial (hρ : ρ.IsRep A S) (hh : h ∈ ρ.cocycles A T) (hs : l ⬝ᵥ h (inK K q.τ) = 0) (hf : l ⬝ᵥ h (inK K q.φ) = 0) :
    loc q.w h ∈ ρ.localOneCoboundaries q.w := by
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 (hq.line.isUnit hq.one) (h (inK K q.φ))
  have hx : h (inK K q.φ) = ρ (inK K q.φ) *ᵥ x - x + (l ⬝ᵥ x) • e := by
    simpa [add_mulVec, sub_mulVec, vecMulVec_mulVec] using hx.symm
  have h0 : l ⬝ᵥ x = 0 := by simpa [hx, dotProduct_mulVec, hq.row, hq.one] using hf
  exact ⟨x, funext fun g => (Bundle.eq_on_D hq.std.1 hh (hρ.cobd x) (by rw [hq.τ_eq hρ hh, hs]; simp [hq.ρ_τ hρ])
    (by rw [hx, h0, zero_smul, add_zero]; rfl) (toK g) g.2.1).symm⟩

theorem pair_eq (hρ : ρ.IsRep A S) (hS : pPlaces p ⊆ S) (hh : h ∈ ρ.cocycles A T) (hb : b ∈ (ρ.tate A).cocycles A T) :
    pair A (loc q.w h) (loc q.w b) = atLine q l e h b := by
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) hρ.p_mem
  have d := hq.std.1
  have : ψ (q.w.tame (inK K q.τ)) • pair A (loc q.w h) (loc q.w b) = md A (h (inK K q.τ)) (ρ.tate A (inK K q.τ) *ᵥ b (inK K q.φ)) -
      md A (h (inK K q.φ)) (ρ.tate A (inK K q.φ) *ᵥ b (inK K q.τ)) :=
    (hρ.isTate q.w).pair_deep (loc_mem hh _) (loc_mem hb _) (τ := ⟨_, τ_mem_D d, Subtype.prop _⟩)
      (φ := ⟨_, φ_mem_D d, Subtype.prop _⟩) (by simpa only [coe_τ d, coe_φ d] using d) hq.unram ψ
  rw [coe_τ d, hq.std.tame, map_one, one_smul, md_eq_dotProduct, md_eq_dotProduct, hq.τ_eq hρ hh, (hq.tate A).τ_eq (hρ.tate hS) hb,
    (hq.tate A).ρ_τ (hρ.tate hS), mulVec_smul, (hq.tate A).fix] at this
  simp [this, atLine, dotProduct_comm _ l, mul_comm]

end IsLine

variable [CA.IsCNL A]

theorem AreLines.mem_Sel (hW : AreLines ρ S ℓ e W) (hρ : ρ.IsRep A S) (hJ : J ⊆ W) (hh : h ∈ Y A ρ S L W)
    (h0 : co K ℓ J W h = 0) : h ∈ SelmerCocycles₂ A ρ S L ℓ J := by
  refine ⟨⟨lower hh.1 (fun g hg x => by simp [hρ.unr g (inertiaOff_anti Set.subset_union_left hg)]) fun w hw hn => ?_, hh.2⟩,
    funext fun q => congrFun h0 ⟨q, hJ q.2⟩⟩
  obtain ⟨⟨q, hq⟩, hw⟩ := Set.mem_iUnion.1 (hw.resolve_left fun h => hn (.inl h))
  have hqJ : q ∉ J := fun h => hn (.inr (Set.mem_iUnion.2 ⟨⟨q, h⟩, hw⟩))
  have l := hW.line q hq
  refine ⟨q, l.std.1, fun H => H.elim l.not_mem fun H => ?_, hw, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := hw
    exact hn (.inr ((isPrimeSet_primes _ _).stable g hg _ H))
  · rw [l.τ_eq hρ hh.1, show ℓ q ⬝ᵥ h (inK K q.τ) = 0 by simpa [co_apply, hqJ] using congrFun h0 ⟨q, hq⟩, zero_smul]

namespace IsCond
variable (c : IsCond A ρ S Z L)
include c

theorem cobd_le (hJ : AreLines ρ S ℓ e J) : LinearMap.range (cobd ρ.lin) ≤ SelmerCocycles₂ A ρ S L ℓ J := by
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨(c.rep.mono Set.subset_union_left).cobd x, c.bd fun i _ => ⟨x, rfl⟩⟩, co_self_eq_zero.2 fun q hq => ?_⟩
  rw [cobd_apply, MatRep.lin_apply, dotProduct_sub, dotProduct_mulVec, (hJ.line q hq).row, sub_self]

theorem recip (hW : AreLines ρ S ℓ e W) (hh : h ∈ ρ.cocycles A (lev K S W))
    (hb : b ∈ (ρ.tate A).selmerCocyclesTrivialOn A (lev K S W) (S \ Z)) : pr A (locs v h) b + ∑ q ∈ W, atLine q (ℓ q) (e q) h b = 0 := by
  obtain ⟨n, w, hw⟩ := (c.level.toIsPrimeSet.diff c.stable).exists_reps
  have := sum_pair c.complex (Bundle.level c.level _) (hW.reps c.level.stable le_rfl (reps_sum c.stable c.subset c.reps hw))
    (c.rep.mono Set.subset_union_left) hh hb.1
  obtain ⟨F, hF⟩ : ∃ F : Place p → R, ∀ w, pair A (loc w h) (loc w b) = F w := ⟨_, fun _ => rfl⟩
  have h1 : ∀ i, F (w i) = 0 := fun i => by
    obtain ⟨x, hx⟩ := (mem_trivialOn_iff hb.1 hw).1 hb.2 i
    rw [← hF, ← hx, (c.rep.isTate _).pair_cobd' (loc_mem hh _)]
  have h2 : ∀ q : W, F q.1.w = atLine q (ℓ q) (e q) h b := fun q => by
    rw [← hF, (hW.line q q.2).pair_eq c.rep c.level.pPlaces_subset hh hb.1]
  rw [← W.sum_coe_sort, show pr A (locs v h) b = ∑ i, F (v i) from Finset.sum_congr rfl fun i _ => hF (v i)]
  simpa [hF, h1, h2] using this

def incl : L →ₗ[R] ∀ i, ρ.localOneCocycles A (v i) := ⟨⟨fun x i => ⟨x.1 i, c.cocycle _ x.2 i⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem exists_bilin (T U : Set (Place p)) :
    ∃ B : L →ₗ[R] (ρ.tate A).selmerCocyclesTrivialOn A T U →ₗ[R] R, ∀ x b, B x b = pr A x.1 b.1 :=
  ⟨(pairAll c.rep v).compl₁₂ c.incl (locAll T A v (ρ.tate A) ∘ₗ Submodule.inclusion inf_le_left), fun x b => by
    simp only [LinearMap.compl₁₂_apply, pairAll_apply, IsTate.form_apply]; rfl⟩

theorem pairing_coboundary_eq_zero {x} (hx : x ∈ Bd ρ v) (hb : b ∈ (ρ.tate A).cocycles A T) : pr A x b = 0 :=
  Finset.sum_eq_zero fun i _ => by
    obtain ⟨a, ha⟩ := hx i _root_.trivial
    rw [← ha, (c.rep.isTate _).pair_cobd a (loc_mem hb _)]

variable {m : ℕ} {x : Fin m → ∀ i, Loc K.toSubgroup (v i) → ν → R}

theorem exists_forms (e : Marked p → ν → R) (J : Finset (Marked p)) (T U : Set (Place p))
    (hx : Bd ρ v ⊔ Submodule.span R (Set.range x) = L) : ∃ G : (ρ.tate A).selmerCocyclesTrivialOn A T U →ₗ[R] Fin m ⊕ J → R,
      ∀ b, G b = Sum.elim (fun t => pr A (x t) b.1) (co K e J J b.1) := by
  obtain ⟨B, hB⟩ := c.exists_bilin T U
  exact ⟨.pi (Sum.elim (fun t => B ⟨x t, hx.le (Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩))⟩)
    fun q => .proj q ∘ₗ co K e J J ∘ₗ Submodule.subtype _), fun b => by ext (t | q) <;> simp [hB]⟩

theorem pr_eq_zero_of_generators {U} (hx : Bd ρ v ⊔ Submodule.span R (Set.range x) = L) (hb : b ∈ (ρ.tate A).selmerCocyclesTrivialOn A T U)
    (h0 : ∀ t, pr A (x t) b = 0) : ∀ y ∈ L, pr A y b = 0 := by
  obtain ⟨B, hB⟩ := c.exists_bilin T U
  have H : ∀ y, y ∈ (LinearMap.ker (B.flip ⟨b, hb⟩)).map L.subtype ↔ y ∈ L ∧ pr A y b = 0 := fun y => by simp [hB, and_comm]
  have : Bd ρ v ⊔ Submodule.span R (Set.range x) ≤ (LinearMap.ker (B.flip ⟨b, hb⟩)).map L.subtype :=
    sup_le (fun y hy => (H y).2 ⟨c.bd hy, c.pairing_coboundary_eq_zero hy hb.1⟩) (Submodule.span_le.2 (Set.range_subset_iff.2 fun t =>
      (H _).2 ⟨hx.le (Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩)), h0 t⟩))
  exact fun y hy => ((H y).1 (this (hx.ge hy))).2

end IsCond
end ArtinSoluble.D.Cond
