import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Support
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.PatchingQuotient
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedBaseChange.QuotientComplexes
open CategoryTheory _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]

theorem exists_quot [Nontrivial A] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {x : StageRingProduct (TruncatedStageRing Λ) →+* A} (ae : FactorsThroughGerm x) (st : ∀ j, IsSt p (TruncatedStageRing Λ j)) :
    ∃ (R : ℕ → Type) (_ : ∀ j, CommRing (R j)) (_ : ∀ j, IsSt p (R j)) (φ : ∀ j, TruncatedStageRing Λ j →+* R j) (x' : StageRingProduct R →+* A),
      IsQuot (fun i : StageIndex₂ => φ i.1) ∧ FactorsThroughGerm x' ∧ x = x'.comp (sqMap (R := TruncatedStageRing Λ) fun i => φ i.1) ∧ ∀ a b : Λ, x (algebraMap _ _ a) = x (algebraMap _ _ b) → ∀ j, φ j (algebraMap _ _ a) = φ j (algebraMap _ _ b) := by
  let I := RingHom.ker (x.comp (algebraMap Λ _))
  let φ (j) := Ideal.Quotient.mk (I.map (algebraMap Λ (TruncatedStageRing Λ j)))
  let Φ := sqMap (R := TruncatedStageRing Λ) (R' := fun j => TruncatedStageRing Λ j ⧸ I.map (algebraMap Λ (TruncatedStageRing Λ j))) fun i => φ i.1
  have su : Function.Surjective Φ := Function.Surjective.piMap fun _ => Ideal.Quotient.mk_surjective
  have key (a) (h : ∀ᶠ i in StageUltrafilter₃, Φ a i = 0) : x a = 0 := by
    obtain ⟨n, g, e⟩ : ∃ (n : ℕ) (g : Fin n → Λ), Ideal.span (Set.range g) = I := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
    have ex (i : StageIndex₂) : ∃ c : Fin n → TruncatedStageRing Λ i.1, Φ a i = 0 → ∑ k, c k * algebraMap _ _ (g k) = a i := by
      by_cases h : Φ a i = 0; swap; exact ⟨0, (absurd · h)⟩
      have : a i ∈ I.map (algebraMap Λ (TruncatedStageRing Λ i.1)) := Ideal.Quotient.eq_zero_iff_mem.1 h
      rw [← e, Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun] at this
      exact this.imp fun _ h _ => h
    choose c hc using ex
    have z (k) : x (algebraMap _ _ (g k)) = 0 := e.le (Ideal.subset_span ⟨k, rfl⟩)
    simpa [z] using ae (∑ k, (c · k) * algebraMap _ (StageRingProduct (TruncatedStageRing Λ)) (g k) - a) (h.mono fun i h => by simp [hc i h])
  obtain ⟨n, g, sp⟩ : ∃ (n : ℕ) (g : Fin n → Λ), Ideal.span (Set.range g) = I := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
  obtain ⟨x', e⟩ : ∃ x' : _ →+* A, ∀ a, x' (Φ a) = x a :=
    ⟨Φ.liftOfSurjective su ⟨x, fun a h => key a (.of_forall (congrFun h))⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
  refine ⟨_, inferInstance, fun j => ?_, φ, x', ⟨fun _ => Ideal.Quotient.mk_surjective, n, fun k _ => algebraMap Λ _ (g k), fun i =>
    Ideal.mk_ker.trans (by rw [← sp, Ideal.map_span, ← Set.range_comp]; rfl)⟩, su.forall.2 fun a h => (e a).trans (key a h), (RingHom.ext e).symm,
    fun a b h j => Ideal.Quotient.eq.2 (map_sub (algebraMap Λ (TruncatedStageRing Λ j)) a b ▸ Ideal.mem_map_of_mem _ ((RingHom.sub_mem_ker_iff _).2 h))⟩
  obtain ⟨_, _, n⟩ := st j
  have := IsLocalHom.of_surjective (algebraMap Λ (TruncatedStageRing Λ j)) Ideal.Quotient.mk_surjective
  have := Ideal.Quotient.nontrivial_iff.2 ((Ideal.map_mono (IsLocalRing.le_maximalIdeal (J := I) (RingHom.ker_ne_top _))).trans_lt
    (IsLocalRing.map_maximalIdeal_lt_top (algebraMap Λ (TruncatedStageRing Λ j)))).ne
  exact ⟨.of_surjective' (φ j) Ideal.Quotient.mk_surjective, inferInstance, by simpa using n.map (φ j)⟩

namespace IsQuot
variable {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, CommRing (R' j)] {φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1} (Q : IsQuot φ) {x : StageRingProduct R' →+* A} (ae : FactorsThroughGerm x)
include Q ae

theorem pat {κ : StageIndex₂ → Type 1} {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {Y' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R' i.1)} {top}
    {t : ∀ i, κ i → (Y i ⟶ Y i)} {t' : ∀ i, κ i → (Y' i ⟶ Y' i)} (h : ∀ᶠ i in StageUltrafilter₃, IsOver (φ i) top (Y i) (Y' i) (t i) (t' i)) :
    ∃ c : (patchingFunctor (x.comp (sqMap φ))).obj Y ≅ (patchingFunctor x).obj Y',
      Carries c.hom (fun T : ∀ i, κ i => (patchingFunctor _).map fun i => t i (T i)) fun T => (patchingFunctor x).map fun i => t' i (T i) := Q.pi x h ae

theorem patched {K H : Type} [Field K] [NumberField K] [Group H] (X : Side p K) (S : ℕ → Set (Pl K)) (st : ∀ j, IsSt p (R j))
    {𝒜 : ℕ → Set (Pos K)} (h𝒜 : ∀ m, X.IsSupp (S m) (𝒜 m)) {𝔅 : ∀ i : StageIndex₂, Set (GA K N × H × R i.1)} {𝔅' : ∀ i : StageIndex₂, Set (GA K N × H × R' i.1)}
    (off : ∀ (i : StageIndex₂) b, (part (S i.2)ᶜ b, 1, 1) ∈ 𝔅 i) (off' : ∀ (i : StageIndex₂) b, (part (S i.2)ᶜ b, 1, 1) ∈ 𝔅' i) (un : ∀ i, ∀ b ∈ 𝔅 i, IsUnit b.2.2) (un' : ∀ i, ∀ b ∈ 𝔅' i, IsUnit b.2.2)
    (ex : ∀ i, ∀ b ∈ 𝔅 i, ∃ r, (b.1, b.2.1, r) ∈ 𝔅' i)
    (V : ∀ i : StageIndex₂, RepCochainComplex (R i.1) H) (V' : ∀ i : StageIndex₂, RepCochainComplex (R' i.1) H) (top : ℤ) (z : ∀ i, ∀ a > top, Limits.IsZero ((V i).X a)) (b : ∀ i, ComplexBaseChangeData (φ i) (V i) (V' i))
    (h : ∀ᶠ i in StageUltrafilter₃, ∀ a, IsInducedBaseChange (𝔅 i) (𝔅' i) _ _ ((b i).η a).f) : ∃ c : (patch X S (x.comp (sqMap φ)) 𝔅 𝒜).obj V ≅ (patch X S x 𝔅' 𝒜).obj V',
      Carries c.hom (fun T => (patchOp X S _ 𝔅 𝒜 T).app V) fun T => (patchOp X S x 𝔅' 𝒜 fun i => (T i).push (φ i) _).app V' := by
  have := h.mono fun i k => isOver_tot X (h𝒜 i.2) (off i) (off' i) (un' i) (ex i) (un i) (b i) k (z i) Empty.elim Empty.elim (·.elim)
  obtain ⟨c, k⟩ := Q.pat ae this
  exact ⟨c, fun T => k fun i => .inl (T i)⟩

attribute [local irreducible] patchingFunctor tot chains
variable [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra ℤ_[p] (R' j)] [∀ j, IsSt p (R' j)] {y : Datum N (StageRingProduct R) S} (ok : y.Ok) {𝒜 : ℕ → Set (Pos D.K)}
  (h𝒜 : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m))
include ok h𝒜

set_option maxHeartbeats 1600000 in
theorem exists_patchedFlagComplex_iso_quotient : ∃ c : D.patchedFlagComplex (x.comp (sqMap φ)) 𝒜 y ≅ D.patchedFlagComplex x 𝒜 (y.map (sqMap φ)), Carries c.hom (fun T => D.patchedOperatorEnd _ 𝒜 T y) fun T => D.patchedOperatorEnd x 𝒜 (D.push S φ T) _ := by
  have st := ok.ring
  have key (i : StageIndex₂) := isOver_ps (φ := φ i) (δ' := D.stageCharacter₂ (y.map (sqMap φ)) i) D.X (h𝒜 i.2) (D.isChar ok i)
  have := (eventually_chrs_map D φ ok).mono fun i e => key i fun k a => e k (part (D.lev S i.2) a)
  have := Q.pat ae this
  delta Num.patchedOperatorEnd Num.patchedFlagComplex Num.push
  exact this

theorem bcx {B : Blk N M D.K} (le : B.V ⊆ wild p _) {π π'} (h : IsTower B.V π) (b : ∀ i, ComplexBaseChangeData (φ i) (π i) (π' i)) :
    ∃ c : (D.bcx (x.comp (sqMap φ)) 𝒜 y B).obj π ≅ (D.bcx x 𝒜 (y.map (sqMap φ)) B).obj π',
      Carries c.hom (fun T => (D.blockPatchedOperator _ 𝒜 T y B).app π) fun T => (D.blockPatchedOperator x 𝒜 (D.push S φ T) _ B).app π' := by
  obtain ⟨top, w⟩ := h.within
  obtain ⟨c, k⟩ := Q.patched ae D.X (D.lev S) ok.ring h𝒜 (fun i => ExactFreeChains.off_par D.X (D.stageCharacter₂ y i) B) (fun i => ExactFreeChains.off_par D.X (D.stageCharacter₂ (y.map (sqMap φ)) i) B)
    (fun _ _ ⟨_, _, e⟩ => ⟨_, e.symm⟩) (fun _ _ ⟨_, _, e⟩ => ⟨_, e.symm⟩) 
    (fun i g ⟨t, h, _⟩ => ⟨((D.X.wt (D.lev S i.2) (D.stageCharacter₂ (y.map (sqMap φ)) i) t)⁻¹ *
      ∏ᶠ v ∈ B.V, eps p {v} (R' i.1) (D.X.cls g.2.1) ^ if v ∈ D.X.P then B.o v else N - M - B.o v : (R' i.1)ˣ).val, t, h, rfl⟩) π π' top (fun i a l => w i a (by omega)) b <| by
    refine (eventually_chrs_map D φ ok).mono fun i e a => ?_
    have c := D.isChar ok i
    obtain ⟨w, k, e⟩ := parabolicInduction_baseChange D.X c.lev.1 c.nil c.smooth (φ i) (fun k _ => e k _) (le.trans c.lev.wild) (h.mod i a).smooth ((b i).η a)
    exact ⟨w.f, k ((b i).bc a), e⟩
  exact ⟨c, k⟩

end ArtinAllFields.EF.Sh.PatchedBaseChange.QuotientComplexes.IsQuot
