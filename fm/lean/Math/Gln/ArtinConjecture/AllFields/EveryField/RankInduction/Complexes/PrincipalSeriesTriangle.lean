import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.LongExactSequences
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.KoszulCones
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.InductionComplexes
open CategoryTheory CochainComplex Sh _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Sh.Num F} {S : F.Lev} {A : Type} [CommRing A] {ι : Type*}
  {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, CommRing (R' j)] {x : StageRingProduct R →+* A}

theorem exists_quot [Nontrivial A] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {x : StageRingProduct (TruncatedStageRing Λ) →+* A} (ae : FactorsThroughGerm x) (st : ∀ j, IsSt p (TruncatedStageRing Λ j)) :
    ∃ (R : ℕ → Type) (_ : ∀ j, CommRing (R j)) (_ : ∀ j, IsSt p (R j)) (φ : ∀ j, TruncatedStageRing Λ j →+* R j) (x' : StageRingProduct R →+* A),
      FactorsThroughGerm x' ∧ x = x'.comp (sqMap (R := TruncatedStageRing Λ) fun i => φ i.1) ∧ ∀ a b : Λ, x (algebraMap _ _ a) = x (algebraMap _ _ b) → ∀ j, φ j (algebraMap _ _ a) = φ j (algebraMap _ _ b) := by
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
  obtain ⟨x', e⟩ : ∃ x' : _ →+* A, ∀ a, x' (Φ a) = x a :=
    ⟨Φ.liftOfSurjective su ⟨x, fun a h => key a (.of_forall (congrFun h))⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
  refine ⟨_, inferInstance, fun j => ?_, φ, x', su.forall.2 fun a h => (e a).trans (key a h), (RingHom.ext e).symm,
    fun a b h j => Ideal.Quotient.eq.2 (map_sub (algebraMap Λ (TruncatedStageRing Λ j)) a b ▸ Ideal.mem_map_of_mem _ ((RingHom.sub_mem_ker_iff _).2 h))⟩
  obtain ⟨_, _, n⟩ := st j
  have := IsLocalHom.of_surjective (algebraMap Λ (TruncatedStageRing Λ j)) Ideal.Quotient.mk_surjective
  have := Ideal.Quotient.nontrivial_iff.2 ((Ideal.map_mono (IsLocalRing.le_maximalIdeal (J := I) (RingHom.ker_ne_top _))).trans_lt
    (IsLocalRing.map_maximalIdeal_lt_top (algebraMap Λ (TruncatedStageRing Λ j)))).ne
  exact ⟨.of_surjective' (φ j) Ideal.Quotient.mk_surjective, inferInstance, by simpa using n.map (φ j)⟩

variable (y : Datum N (StageRingProduct R) S) (T : ι → D.Ops N S R)

variable (x) in
abbrev ops (V : Tower N D.K R) (a : ι) := (D.op x ⊥ (T a)).app ((D.sharp y).obj V)

theorem ops_map {V V' : Tower N D.K R} (f : V ⟶ V') : Carries ((D.sharp y ⋙ D.cx S x ⊥).map f) (ops x y T V) (ops x y T V') :=
  fun a => ((D.op x ⊥ (T a)).naturality _).symm

theorem ops_iso {V V' : Tower N D.K R} (e : ∀ i, V i ≅ V' i) : Eqv (ops x y T V) (ops x y T V') :=
  .iso ((D.sharp y ⋙ D.cx S x ⊥).mapIso (Pi.isoMk e)) (ops_map y T _)

theorem triangle_of_mappingCone {V V' C : Tower N D.K R} (f : V ⟶ V') (c : C ≅ fun i => mappingCone (f i)) :
    Tri (fun a => (D.op x ⊥ (T a)).app V) (fun a => (D.op x ⊥ (T a)).app V') fun a => (D.op x ⊥ (T a)).app C := by
  obtain ⟨e, -, h⟩ := patch_cone D.X (D.lev S) x (fun i => idRel N _ (D.lev S i.2)) ⊥ f
  exact ((tri_cone ((D.cx S x ⊥).map f) fun a => (D.op x ⊥ (T a)).naturality f).congr .refl .refl (Eqv.iso e fun a => h (T a)).symm).congr .refl .refl
    (.iso ((D.cx S x ⊥).mapIso c.symm) fun a => ((D.op x ⊥ (T a)).naturality _).symm)

theorem isTower_one {Q} {V : ∀ i : StageIndex₂, Rep.{0} (R i.1) (GA D.K M)} (h : ∀ i, IsMod Q (V i)) : IsTower Q fun i => one.obj (V i) := by
  refine ⟨⟨0, fun i k l => HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩, fun i k => ?_⟩
  rcases eq_or_ne k 0 with rfl | n; exact h i
  have := An.KosBC.subsingleton (V i) n
  exact ⟨fun _ => .of_forall fun _ => Subsingleton.elim .., inferInstance, fun _ => Subsingleton.elim ..⟩

variable [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra ℤ_[p] (R' j)] {y} (ok : y.Ok) (u : IsUnit (p : A))
include ok u

theorem tri_blk (ae : FactorsThroughGerm x) (B : Sh.Blk N M D.K) (le : B.V ⊆ wild p _) (ix : Fin M → Fin N) (hi : ∀ v k, ix k = B.idx v k) {α β : Tower M D.K R}
    (f : ∀ i, α i ⟶ β i) (t : IsTower B.V α) (c : ℕ) (q : ∀ i, ∃ q : α i ⟶ one.obj (ps D.X B.V fun k => D.stageCharacter₂ y i (ix k)), IsIsogenyQuasiIsoUpToScalar ((p : R i.1) ^ c) q) :
    Tri (ops x y T (D.ordWild y)) (ops x y T ((D.blkWild y B).obj β)) (ops x y T ((D.blkWild y B).obj fun i => mappingCone (f i))) := by
  choose q hq using q
  have fin := (D.isLev S 0).finite.subset (D.isLev S 0).wild
  have sm {Q} (l : Q ⊆ wild p D.K) (i k) : IsLocallyConstant (D.stageCharacter₂ y i k ∘ part Q) := by
    simpa only [Function.comp_def, ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 (l.trans (D.isLev S i.2).wild)] using
      ((D.isChar ok i).smooth k).comp_continuous (Lc.continuous_part (T := Q))
  obtain ⟨k, -, h⟩ := D.blockComplex_isogeny ok ae (.inl rfl) le t (isTower_one fun i => isMod_ps D.X (fin.subset le) (ok.ring _).nil fun k => sm le i (ix k))
    (f := q) (u := p ^ c) (.of_forall hq)
  exact ((triangle_of_mappingCone T _ (sharp_cone D y ((D.blkWild y B).map (X := α) (Y := β) f)).some).congr
    (.of (h.isHomotopyEquivalence_of_isog_of_isUnit (by rw [map_pow, map_natCast]; exact (u.pow _).pow _)) (ops_map y T _)) .refl .refl).congr
    (ops_iso y T fun i => (HomologicalComplex.singleMapHomologicalComplex (par D.X (wild p _) (D.stageCharacter₂ y i) B) (.up ℤ) 0).app _ ≪≫
      one.mapIso (par_ps D.X fin (ok.ring _).nil (sm subset_rfl i) le (δ' := fun k => D.stageCharacter₂ y i (ix k)) fun v _ k _ => by rw [hi v]).choose) .refl
    (ops_iso y T fun i => (mappingCone.mapHomologicalComplexIso (f i) (par D.X (wild p _) (D.stageCharacter₂ y i) B)).symm)

theorem eqv_change [∀ j, IsSt p (R' j)] {φ} {x' : StageRingProduct R' →+* A} (ae : FactorsThroughGerm x') (e : x = x'.comp (sqMap φ)) {V} {V' : Tower N D.K R'}
    (fin : ∃ c, D.IsFin y (p ^ c) V) (b : ∀ i, Nonempty (ComplexBaseChangeData (φ i) (V i) (V' i))) : Eqv (ops x' (y.map (sqMap φ)) (D.push S φ) V') (ops x y id V) := by
  subst e
  obtain ⟨c, fin⟩ := fin
  obtain ⟨f, k, a, h⟩ := D.change_sharp φ ok ae (.inl rfl) fin fun i => (b i).some
  exact (Eqv.of (h.isHomotopyEquivalence_of_isog_of_isUnit (by rw [Nat.cast_pow]; exact (u.pow _).pow _)) a).symm

end ArtinAllFields.EF.RankInduction₂.InductionComplexes
