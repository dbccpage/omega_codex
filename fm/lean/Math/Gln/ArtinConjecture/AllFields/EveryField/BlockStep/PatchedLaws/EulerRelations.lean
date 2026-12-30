import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Letters
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexLimit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Eigenvalue
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.Defs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.CommutingMaps
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.BlockStep₂.PatchedLaws
open CategoryTheory _root_.ArtinAllFields.Cx Sh Filter
open ArtinSoluble (NatHyperfilter)
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A] {T T' : F.Lev}

theorem lower_recCl (le : T ≤ T') (x : F.IdeleSequence) : Fld.Lev.lower le (T'.recCl x) = T.recCl x := by
  obtain ⟨g, e, -⟩ := Fld.exists_artin x; rw [e, e, Fld.Lev.Sd.lower_toCl]

theorem swap {G ι : Type*} [Ring G] [Fintype ι] (z : G) (a b : ι → G) : z - ∑ i, a i + ∑ i, -1 * (b i - a i) * 1 = z - ∑ i, b i := by simp

variable (C : Ctx F W) {𝔯 : Rings p W}

theorem approx_shift (le : T ≤ T') {l : T.LevelClassGroup → 𝔯.Λ} {l' : T'.LevelClassGroup → 𝔯.Λ} {la} (h : C.D.Approx 𝔯.x l la) (b : ℕ → (Af C.D.K)ˣ)
    (e : ∀ g, l' (T'.toCl g) = l (T.toCl g * C.D.limCl T b)) : C.D.Approx 𝔯.x l' fun i z => la i (z * b i.2) := by
  refine ⟨fun i => Zeta.FrameConstruction.cls_mono (by simpa only [mul_comm] using Zeta.FrameConstruction.cls_shift (h.cls i) (b i.2)) (C.D.lev_mono _ le _), fun a => (h.lim fun i => a i * b i.2).trans ?_⟩
  obtain ⟨c, t⟩ : ∃ c, Tendsto (fun j => C.D.limCl T' fun m => a (j, m)) NatHyperfilter (nhds c) := ⟨_, (NatHyperfilter.map _).le_nhds_lim⟩
  rw [t.limUnder_eq, ← T'.toCl_out c, e, ← Fld.Lev.Sd.lower_toCl le, T'.toCl_out]
  refine congrArg l (Tendsto.limUnder_eq (((((Fld.Lev.lower le).continuous.tendsto c).comp t).mul_const _).congr fun j => ?_))
  refine .trans ?_ ((C.D.limCl T).map_mul (fun m => a (j, m)) b).symm
  exact congrArg (· * _) (by simp only [Function.comp_apply, Num.limCl_eq]; exact lower_recCl le _)

variable (𝔯) in
theorem exists_approx (l : LocallyConstant (ClassGroupModTorsion T) ℤ) : ∃ la, C.D.Approx 𝔯.x ((fun g => (l g : 𝔯.Λ)) ∘ ClassGroupModTorsion.mk T) la :=
  C.D.exists_approx 𝔯.lim ((CyclicPatchedModules.MeasureSequences.isLetter_lc (l.map (Int.cast : ℤ → 𝔯.Λ))).comp (ClassGroupModTorsion.mk T))

theorem euler_of [NeZero n] {Y : CyclicPatchedModules.Cx A} (Φ : C.D.Ops n C.S 𝔯.R → (Y ⟶ Y)) (one : Φ 1 = 𝟙 Y) (mul : ∀ U V, Φ (U * V) = Φ V ≫ Φ U) (add : ∀ U V, Φ (U + V) = Φ U + Φ V)
    (same : ∀ U V, C.Same U V → Φ U = Φ V) (null : ∀ U V, (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (U i - V i).Null) → Nonempty (Homotopy (Φ U) (Φ V))) :
    ∃ 𝓗 : Set (Y ⟶ Y), (∀ a ∈ 𝓗, ∀ b ∈ 𝓗, a ≫ b = b ≫ a) ∧
      (∀ a ∈ 𝓗, ∀ T, IsDeepModulus C.S T → ∀ l : LocallyConstant (ClassGroupModTorsion T) ℤ, Nonempty (Homotopy (a ≫ Φ (C.katz 𝔯 n fun g => l g)) (Φ (C.katz 𝔯 n fun g => l g) ≫ a))) ∧
      ∀ T, IsDeepModulus C.S T → ∀ w ∉ T, IsDeepModulus C.S (T.add w) → ∀ φ : F.G, w.IsFrob F.G φ → ∃ (m : ℕ) (a : Fin (m + 1) → 𝓗), Nonempty (Homotopy (a 0).1 (𝟙 _)) ∧
        ∀ (l : LocallyConstant (ClassGroupModTorsion (T.add w)) ℤ) (l' : Fin (m + 1) → LocallyConstant (ClassGroupModTorsion T) ℤ), (∀ i g, l' i (toG _ g) = l (toG _ (g * φ ^ i.1))) →
          Nonempty (Homotopy (Φ (C.katz 𝔯 n fun g => l g)) (∑ i, Φ (C.katz 𝔯 n fun g => l' i g) ≫ (a i).1)) := by
  have std {T} (i : StageIndex₂) {la : _ → 𝔯.R i.1} (h : IsClassFn (C.D.lev T i.2) la) : C.D.X.IsStdZ (C.D.lev T i.2) (StageRingComparison.ker n (𝔯.R i.1) (C.D.kr C.th i.2)) la :=
    Side.isStdZ (C.D.isLev T _) IsSt.nil (StageRingComparison.isKernel _ IsSt.nil) h
  refine ⟨{a | ∃ v k, Φ (C.D.hecke n C.S 𝔯.R v k) = a}, ?_, ?_, fun T m w nw _ φ fr => ?_⟩
  · rintro _ ⟨v, k, rfl⟩ _ ⟨v', k', rfl⟩
    rw [← mul, ← mul]
    exact congrArg Φ (funext fun i => (Oper.hecke_comm C.D.X (C.D.isLev C.S i.2) (C.D.pl v' i.2) (C.D.pl v i.2) k' k).eq)
  · rintro _ ⟨v, k, rfl⟩ T m l
    obtain ⟨la, h⟩ := exists_approx C 𝔯 l
    rw [same _ _ (C.same_katz m.le h), ← mul, ← mul]
    exact (null _ _ (.of_forall fun i => Oper.hecke_zeta_le (std i (h.cls i)) (C.D.isLev C.S i.2) (C.D.lev_mono _ m.le _) (C.D.pl v i.2) k)).map .symm
  have out : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, C.D.pl (F.prime w) i.2 ∉ C.D.lev T i.2 := Pat.StageUltrafilter₃.of_forall fun _ => (C.D.mem_lev T (F.prime w)).mono fun _ h k => nw (by
    rw [h, T.mem_primes, ← F.mover_smul] at k; simpa using T.isLevel.stable _ (inv_mem (F.mover_mem w)) _ k)
  refine ⟨n, fun k => ⟨_, F.prime w, k.1, rfl⟩, ?_, fun l l' e => ?_⟩
  · rw [← one]
    exact null _ _ (out.mono fun i h => Eq.subst (motive := Oper.Null) (sub_eq_zero.2 (MC.OperatorDuality.hecke_zero (C.D.isLev C.S i.2) fun k => h (C.D.lev_mono _ m.le _ k))).symm Oper.null_zero)
  obtain ⟨la, h⟩ := exists_approx C 𝔯 (l' 0)
  have e₀ (g) : l' 0 (toG _ g) = l (toG _ g) := by rw [e, Fin.val_zero, pow_zero, mul_one]
  have a := approx_shift C (T.le_add w) (l' := (fun g => (l g : 𝔯.Λ)) ∘ ClassGroupModTorsion.mk _) h 1 fun g => by rw [map_one, mul_one]; exact congrArg Int.cast (e₀ g).symm
  have b (k : Fin (n + 1)) := approx_shift C le_rfl (l' := (fun g => (l' k g : 𝔯.Λ)) ∘ ClassGroupModTorsion.mk _) h ((fun m => unif (C.D.pl (F.prime w) m)) ^ k.1) fun g => by
    rw [map_pow, (C.D.isLimCl T).frob w nw φ fr, ← map_pow, ← map_mul]; exact congrArg Int.cast ((e k g).trans (e₀ _).symm)
  simp only [Pi.one_apply, mul_one, Pi.pow_apply] at a b
  have sum (U : Fin (n + 1) → _) : ∑ k, Φ (U k) = Φ (∑ k, U k) := (map_sum (AddMonoidHom.mk' Φ add) U _).symm
  simp only [fun k => same _ _ (C.same_katz m.le (b k)), ← mul, sum, same _ _ (C.same_katz (m.le.trans (T.le_add w)) a)]
  refine null _ _ (out.mono fun i o => ?_)
  have lev : C.D.lev (T.add w) i.2 = insert (C.D.pl (F.prime w) i.2) (C.D.lev T i.2) := by simp only [Num.lev, T.primes_add, Finset.coe_insert, Set.image_insert_eq]
  have := Oper.euler_le (std i (h.cls i)) (C.D.isLev C.S i.2) (C.D.lev_mono _ m.le _) o
  replace := this.add (Finset.univ.sum_induction _ Oper.Null (fun _ _ => .add) Oper.null_zero fun k _ =>
    (Oper.hecke_zeta_le (std i ((b k).cls i)) (C.D.isLev C.S i.2) (C.D.lev_mono _ m.le _) (C.D.pl (F.prime w) i.2) k).sandwich (-1) 1)
  rw [Finset.sum_range, swap] at this
  simp only [Finset.sum_apply, Pi.mul_apply, Num.katz, Num.hecke, lev]
  exact this

theorem patched_map_one_mul_add {R : ℕ → Type} [∀ j, CommRing (R j)] (x : StageRingProduct R →+* A) {G : StageIndex₂ → Type 1} [∀ i, Ring (G i)] {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (a : ∀ i, G i → (Y i ⟶ Y i))
    (one : ∀ i, a i 1 = 𝟙 _) (mul : ∀ i U V, a i (U * V) = a i V ≫ a i U) (add : ∀ i U V, a i (U + V) = a i U + a i V) :
    let Φ (U : ∀ i, G i) := (patchingFunctor x).map (X := Y) (Y := Y) fun i => a i (U i)
    Φ 1 = 𝟙 _ ∧ (∀ U V, Φ (U * V) = Φ V ≫ Φ U) ∧ ∀ U V, Φ (U + V) = Φ U + Φ V := by
  simp only [Pi.one_apply, Pi.mul_apply, Pi.add_apply, one, mul, add]
  exact ⟨(patchingFunctor x).map_id Y, fun U V => (patchingFunctor x).map_comp (X := Y) (Y := Y) (Z := Y) (fun i => a i (V i)) fun i => a i (U i), fun U V => patF_map_add x (Y := Y) (Y' := Y) _ _⟩

attribute [local irreducible] Ctx.katz Oper.nat Num.chr Num.lev chains torRel in
theorem low_euler (f : 𝔯.Λ →+* A) (B : Blk n M C.D.K) (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) (V : C.StageRepresentationFamily n M 𝔯) (pos : n ≠ 0) :
    ∃ 𝓗 : Set ((C.low f B δ).obj V ⟶ (C.low f B δ).obj V), (∀ a ∈ 𝓗, ∀ b ∈ 𝓗, a ≫ b = b ≫ a) ∧
      (∀ a ∈ 𝓗, ∀ T, IsDeepModulus C.S T → ∀ l : LocallyConstant (ClassGroupModTorsion T) ℤ, Nonempty (Homotopy (a ≫ C.katzLetterEndomorphism f B δ V fun g => l g) (C.katzLetterEndomorphism f B δ V (fun g => l g) ≫ a))) ∧
      ∀ T, IsDeepModulus C.S T → ∀ w ∉ T, IsDeepModulus C.S (T.add w) → ∀ φ : F.G, w.IsFrob F.G φ → ∃ (m : ℕ) (a : Fin (m + 1) → 𝓗), Nonempty (Homotopy (a 0).1 (𝟙 _)) ∧
        ∀ (l : LocallyConstant (ClassGroupModTorsion (T.add w)) ℤ) (l' : Fin (m + 1) → LocallyConstant (ClassGroupModTorsion T) ℤ), (∀ i g, l' i (toG _ g) = l (toG _ (g * φ ^ i.1))) →
          Nonempty (Homotopy (C.katzLetterEndomorphism f B δ V fun g => l g) (∑ i, C.katzLetterEndomorphism f B δ V (fun g => l' i g) ≫ (a i).1)) := by
  have := NeZero.mk pos
  obtain ⟨a, b, c⟩ := patched_map_one_mul_add (f.comp 𝔯.x) (fun i (U : Oper n (𝔯.R i.1) C.D.X (C.D.lev C.S i.2)) => (U.nat (torRel C.D.X (C.D.lev C.S i.2) (C.D.stageCharacter₂ ⟨δ, 0, 0⟩ i) B id) ∅).app (V i))
    (fun i => by rw [Tot.nat_one _ _ fun _ h _ _ => h]; rfl) (fun i _ _ => by rw [Tot.nat_mul]; rfl) fun i _ _ => by rw [Tot.nat_add]; rfl
  refine euler_of C (fun U => (C.lowOp f B δ U).app V) a b c (fun _ _ h => NatTrans.congr_app (h.lowOp f B δ) V) fun U U' h => ?_
  refine ((factorsThroughGerm_of_isLim 𝔯.lim).comp f).map_htpy (h.mono fun i h => ?_)
  obtain ⟨h, -⟩ := Tot.naturallyHomotopic_of_null_sub (torRel C.D.X (C.D.lev C.S i.2) (C.D.stageCharacter₂ ⟨δ, 0, 0⟩ i) B id) ∅ (U i) (U' i) h
  exact ⟨h (V i)⟩

end ArtinAllFields.EF.BlockStep₂.PatchedLaws
