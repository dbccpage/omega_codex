import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FiniteTriangle
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.UniversalComplex
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.RankInduction₂.NumberedRootTwist
open CategoryTheory CochainComplex Sh _root_.ArtinAllFields.Cx InductionComplexes
variable {p N M : ℕ} [Fact p.Prime] {A Λ : Type} [CommRing A] [CommRing Λ] {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, CommRing (R' j)]

theorem isTest_cone {K : Type} [Field K] [NumberField K] [NeZero N] {V : An.Places p K} (e : ℕ) (x : ∀ i : StageIndex₂, V.ι → Fin N → R i.1) {M M' : ∀ (i : StageIndex₂) u, An.LocalMonoidModule N (R i.1) (V.𝒦 u)}
    (h : ∀ i u, An.SmallSlope.Nice (M i u)) (h' : ∀ i u, An.SmallSlope.Nice (M' i u)) (sm : ∀ u, ∀ᶠ g in nhds 1, ∀ i w, ∃ y, (M i u).A g w = w + p • y)
    (sm' : ∀ u, ∀ᶠ g in nhds 1, ∀ i w, ∃ y, (M' i u).A g w = w + p • y) (f : ∀ i, V.test (M i) e (x i) ⟶ V.test (M' i) e (x i)) : Sh.IsTest p V.set fun i => mappingCone (f i) := by
  choose n hn using fun u => An.basis_lev.mem_iff.1 ((sm u).and (sm' u))
  obtain ⟨U, op, hU⟩ : ∃ U : Subgroup (GA K N), IsOpen (U : Set (GA K N)) ∧ ∀ g ∈ U, ∀ u, V.loc u g ∈ An.lev _ N (n u) := by
    refine ⟨⨅ u, (An.lev _ N (n u)).comap (V.loc u), Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, fun g => Subgroup.mem_iInf.1⟩
    rw [Subgroup.coe_iInf]
    exact Filter.iInter_mem.2 fun u => (V.continuous_loc u).tendsto' 1 1 (map_one _) (An.basis_lev.mem (n u))
  have co := V.isCompactOpenSubgroupAt_J (N := N)
  have key (i : StageIndex₂) {M : ∀ u, An.LocalMonoidModule N (R i.1) (V.𝒦 u)} (h : ∀ u, An.SmallSlope.Nice (M u)) (s : ∀ u, ∀ g ∈ An.lev _ N (n u), ∀ w, ∃ y, (M u).A g w = w + p • y) :
      Within (Finset.univ (α := V.ι × Fin N)).toList.length (V.test M e (x i)) ∧ ∀ k, An.SmallSlope.IsInducedFromSmooth (compactInductionFunctor (R i.1) V.set (V.J N)) p (·.1 ∈ V.J N ⊓ U) ((V.test M e (x i)).X k) := by
    have := fun u => (h u).free
    refine An.SmallSlope.IsInducedFromSmooth.cones (A := V.ind M) ⟨_, (An.SmallSlope.good h).isSm_rep, .of_basis (Basis.piTensorProduct fun u => Module.Free.chooseBasis (R i.1) (M u).M), fun g m => ?_, ⟨.refl _⟩⟩ _ _
    rw [(An.SmallSlope.good h).rep_apply]; exact An.SmallSlope.tensor_mod fun u => s u _ (hU _ (U.inv_mem m.2) u)
  have a (i) := key i (h i) fun u _ m => (hn u m).1 i
  have b (i) := key i (h' i) fun u _ m => (hn u m).2 i
  generalize List.length _ = l at a b
  exact ⟨⟨l + 1, fun i k _ => (mappingCone.isZero_X_iff _ _).2 ⟨(a i).1 _ (by omega), (b i).1 _ (by omega)⟩⟩, _, V.J N ⊓ U, co,
    ⟨co.compact.inter_right (U.isClosed_of_isOpen op), co.isOpen.inter (op.preimage (Lc.continuous_part _)), fun j m => co.at_ j m.1⟩,
    fun i k => An.SmallSlope.IsInducedFromSmooth.add (HomologicalComplex.homotopyCofiber.XIsoBiprod (f i) k (k + 1) rfl) ((a i).2 _) ((b i).2 _)⟩

variable [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra ℤ_[p] (R' j)]

section
variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {y z : Datum N (StageRingProduct R) S} {B : Sh.Blk N M D.K}

theorem same_map {y z : Datum N Λ S} (h : y.Same z) (f : Λ →+* A) : (y.map f).Same (z.map f) :=
  ⟨fun i a => congrArg (Units.map f.toMonoidHom) (h.δ i a), by simp only [Datum.map, h.η], by simp only [Datum.map, h.s]⟩

theorem numbered_map {y : Datum N Λ S} (h : y.Numbered) (f : Λ →+* A) : (y.map f).Numbered :=
  ⟨fun v => funext fun i => by simp [Datum.map, h.s, esym, Finset.esymm_map_val, -Fin.univ_val_map], fun v i => (congrArg f (h.τ v i)).trans (by simp [Datum.map, Datum.poly, Polynomial.eval_finsetSum])⟩

theorem ok_map_sqMap (ok : y.Ok) (st : ∀ j, IsSt p (R' j)) (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) : (y.map (sqMap φ)).Ok :=
  have k (i) {a} (h : ¬ IsUnit a) : ¬ IsUnit (φ i a) := (FixedFieldPlaces.nil_iff (st _) _).1 (((FixedFieldPlaces.nil_iff (ok.ring _) _).2 h).map _)
  { deep := ok.deep, ring := st, small := fun i => ⟨fun j a => by have := k i ((ok.small i).δ j a); rwa [map_sub, map_one] at this, fun v j => k i ((ok.small i).η v j)⟩ }

theorem sharp_same (h : y.Same z) : D.sharp y = D.sharp z := by
  obtain ⟨_, a, b⟩ := y
  obtain ⟨-, rfl : a = _, rfl : b = _⟩ := h
  rfl

theorem blkWild_same (ok : y.Ok) (ok' : z.Ok) (h : y.Same z) : D.blkWild y B = D.blkWild z B := by
  have k (i a) : y.δ i (D.toH S a) = z.δ i (D.toH S a) := by
    rw [FixedFieldPlaces.wildPartLimit_apply, D.lim_part S fun _ => wild p D.K]; simp only [(D.stagePlace_wild _ _).1, Filter.eventually_const, h.δ]
  have e (i) : D.X.wt (wild p _) (D.stageCharacter₂ y i) = D.X.wt (wild p _) (D.stageCharacter₂ z i) := Finset.prod_congr rfl fun _ _ => MonoidHom.ext fun t => by
    simp only [MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, D.stageCharacter_part_wild ok, D.stageCharacter_part_wild ok', Datum.map, k]
  exact congrArg Functor.pi (funext fun i => congrArg (fun 𝔅 => onComplexes (ind 𝔅)) (by rw [parRel, parRel, e]))

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild Sh.Num.bcx Sh.Num.blockPatchedOperator

theorem equiv_blk {z : Datum N (StageRingProduct R') S} (ok : y.Ok) (ok' : z.Ok) (nb : z.Numbered) (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) (same : z.Same (y.map (sqMap φ))) {x} {x' : StageRingProduct R' →+* A}
    (ae : FactorsThroughGerm x') (e : x = x'.comp (sqMap φ)) (un : IsUnit (p * x' z.disc)) (le : B.V ⊆ wild p _) {π : Tower M D.K R} {π' : Tower M D.K R'} (t : IsTower B.V π)
    (sl : ∃ c, IsSlope p B.V (p ^ c) π) (t' : IsTower B.V π') (bc : ∀ i, Nonempty (ComplexBaseChangeData (φ i) (π i) (π' i))) {τ} (hτ : τ = (D.blkWild y B).obj π) :
    ∃ e : HomotopyEquiv ((D.cx S x ⊥).obj ((D.sharp y).obj τ)) ((D.bcx x' ⊥ z B).obj π'),
      ∀ X : D.Ops N S R, ArtinAllFields.OperatorCalculus.Htpy ((D.op x ⊥ X).app _ ≫ e.hom) (e.hom ≫ (D.blockPatchedOperator _ _ (D.push S φ X) _ _).app _) := by
  subst hτ
  have := ok'.ring
  have h := (eqv_change ok (isUnit_of_mul_isUnit_left un) ae e (V' := (D.blkWild (y.map (sqMap φ)) B).obj π') (sl.imp fun c => .blk B π c le t) fun i => D.nonempty_baseChange_blkWild φ ok le t i (bc i).some).symm
  obtain ⟨c, hc⟩ := D.compare ok' ae (.inl rfl) nb le
  obtain ⟨k, iso⟩ := (hc π').2 t'
  have key {Z} (h : (D.sharp z).obj ((D.blkWild z B).obj π') = Z) :
      Eqv (fun X : D.Ops N S R => (D.op x' ⊥ (D.push S φ X)).app Z) fun X => (D.blockPatchedOperator x' ⊥ (D.push S φ X) z B).app π' := by
    subst h; exact .of (iso.isHomotopyEquivalence_of_isog_of_isUnit ((isUnit_of_mul_isUnit_right un).pow k)) fun _ => (hc π').1 _
  rw [sharp_same D same, blkWild_same D ok' (ok_map_sqMap ok this φ) same] at key
  obtain ⟨a, ha, -⟩ := h
  obtain ⟨b, hb, -⟩ := key rfl
  exact ⟨a.trans b, fun X => paste (ha X) (hb X)⟩
end

variable {D : Setting p} {𝔫 : Sh.Num D.K} (V : An.Block D 𝔫) (j : ∀ (i : StageIndex₂) u, An.NormalClosureIntegers (V.𝒦 u) →+* R i.1) (w : StageRingProduct R) (r : ∀ i : StageIndex₂, V.ι → Fin D.N → R i.1)

def tw : Bool → Tower D.N 𝔫.K R
  | true => fun i => V.critTest (j i) (w i) 0 (r i)
  | false => fun i => mappingCone (V.toCrit 0 (fun u k => r i u (k - 1)) V.𝒱 V.k (j i))

variable (nil : ∀ n, IsNilpotent (p : R n))
include nil

theorem isTest_tw {c : ℕ} (d : ∀ i u a, r i u a ∣ p ^ c) (t) : IsTower V.set (tw V j w r t) ∧ Sh.IsTest p V.set (tw V j w r t) ∧ ∃ c, IsSlope p V.set (p ^ c) (tw V j w r t) := by
  have hN : 2 ≤ D.N := by have := D.two_le; change 2 ≤ 2 * D.b + 1; omega
  refine (and_iff_right_of_imp fun h => h.1.isTower 𝔫).2 ?_
  cases t <;> rw [tw]
  · exact ⟨isTest_cone 0 _ (M := fun i => V.alg V.𝒱 V.k (j i)) (fun i u => ((An.SmallSlope.isExtendedAlgebraicAction_tensorRepresentation fun _ => V.𝒱).nice (V.k u) (j i u) (nil _) :))
      (fun i => An.SmallSlope.nice_crit _ _ _ (two_lt D) (nil _) (j i) 0) (fun u => ((An.SmallSlope.isExtendedAlgebraicAction_tensorRepresentation fun _ => V.𝒱).mod_p (V.k u)).mono fun _ h i => h (j i u))
      (fun u => (An.SmallSlope.crit_mod V.𝒱 (two_lt D) (V.s u) (V.k u)).mono fun _ h i => h (j i u) 0) _, V.isSlope_toCrit _ _ _ nil j _ (two_lt D) hN fun i u a => d i u (a - 1)⟩
  · exact ⟨V.isTest_crit _ _ _ nil j w _ (two_lt D), V.isSlope_crit _ _ _ nil j w _ (two_lt D) hN fun i u a => d i u (a - 1)⟩

theorem nonempty_baseChange_criticalTest (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) {j' : ∀ (i : StageIndex₂) u, An.NormalClosureIntegers (V.𝒦 u) →+* R' i.1} {w' : StageRingProduct R'} (hj : ∀ i u a, φ i (j i u a) = j' i u a) (hw : ∀ i, φ i (w i) = w' i) (t i) :
    Nonempty (ComplexBaseChangeData (φ i) (tw V j w r t i) (tw V j' w' (fun i u k => φ i (r i u k)) t i)) := by
  obtain rfl : (fun i u => (φ i).comp (j i u)) = j' := funext₂ fun i u => RingHom.ext (hj i u)
  obtain rfl := funext hw
  cases t <;> rw [tw, tw]
  · obtain ⟨_, _, h⟩ := V.exists_baseChange_comm_toCrit V.𝒱 V.k 0 (fun u k => r i u (k - 1)) (j i) (two_lt D) (nil _) (φ i)
    exact (An.KosBC.cone h).nonempty
  · exact V.nonempty_baseChange_critical_test V.𝒱 V.k 0 _ (j i) (two_lt D) (nil _) (φ i) (w i)

end ArtinAllFields.EF.RankInduction₂.NumberedRootTwist
