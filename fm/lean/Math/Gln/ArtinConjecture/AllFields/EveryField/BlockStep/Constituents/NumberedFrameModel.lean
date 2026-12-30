import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.NumberedFrameDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.DualEnd
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts.Main
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Letters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RootNumbering
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open scoped Classical
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {𝔱 : ComplexChoices W D} {S : D.K.Lev}
  {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱) (ν : NumberedSplittingAlgebra (𝔱.fr n S))
namespace BranchLemmas
section
open Limits
open HomologicalComplex (homologyMap homologyMap_comp homologyMap_id)
variable {k L V : Type} [CommRing k] [AddCommGroup V] [Module k V] {Y Z Y' Z' : ArtinAllFields.OperatorCalculus.Cx k} {op : L → (Y ⟶ Y)} {op' : L → (Z ⟶ Z)} {ρ : L → Module.End k V}

theorem sub_of_homotopyEquiv (H : Purity₃.Sub Y op ρ) (e : HomotopyEquiv Y Z) (h : ∀ l, ArtinAllFields.OperatorCalculus.Htpy (op l ≫ e.hom) (e.hom ≫ op' l)) : Purity₃.Sub Z op' ρ := by
  obtain ⟨j, N, π, t, H⟩ := H
  obtain ⟨e, h⟩ : ∃ e : Y.homology j ≃ₗ[k] Z.homology j, ∀ l x, (homologyMap (op' l) j).hom (e x) = e ((homologyMap (op l) j).hom x) :=
    ⟨(e.toHomologyIso j).toLinearEquiv, fun l x => by
      have := ((h l).some.homologyMap_eq j).symm
      rw [homologyMap_comp, homologyMap_comp] at this; exact congr($(this).hom x)⟩
  exact ⟨j, N.comap e.symm.toLinearMap, π ∘ₗ e.symm.toLinearMap, by rw [Submodule.map_comp, Submodule.map_comap_eq_of_surjective e.symm.surjective, t],
    fun l => e.surjective.forall.2 fun x => by simpa [h] using H l x⟩

theorem sub_iso (H : Purity₃.Sub Y op ρ) (e : Y ≅ Z) (h : ∀ l, op l ≫ e.hom = e.hom ≫ op' l) : Purity₃.Sub Z op' ρ := sub_of_homotopyEquiv H (.ofIso e) fun l => ⟨.ofEq (h l)⟩

theorem ker_iso {r : Y ⟶ Y'} {r' : Z ⟶ Z'} (H : SubKer r' op' ρ) (e : Y ≅ Z) (e' : Y' ≅ Z') (sq : e.hom ≫ r' = r ≫ e'.hom) (h : ∀ l, op l ≫ e.hom = e.hom ≫ op' l) : SubKer r op ρ := by
  obtain ⟨o, ho, H⟩ := H
  obtain ⟨i, hi⟩ : ∃ i : kernel r' ≅ kernel r, i.hom ≫ kernel.ι r ≫ e.hom = kernel.ι r' := ⟨(kernel.mapIso r r' e e' sq.symm).symm, by simp⟩
  refine ⟨fun l => i.inv ≫ o l ≫ i.hom, fun l => ?_, sub_iso H i (by simp)⟩
  rw [← cancel_mono e.hom, ← cancel_epi i.hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hi, h, reassoc_of% hi, ho]
end

theorem map_disc {A B : Type} [CommRing A] [CommRing B] (y : Sh.Datum n A S) (f : A →+* B) : (y.map f).disc = f y.disc := by
  simp only [Sh.Datum.disc, Sh.disc, _root_.map_prod, map_sub]; rfl

theorem disc_iff {y : Sh.Datum (n + 1) _ S} (e : y.δ = ν.orientedCharacters C) {O : Type} [CommRing O] [IsDomain O] (f : Sh.StageRingProduct (Sh.TruncatedStageRing ν.Λ) →+* O) : f y.disc ≠ 0 ↔ f ν.y.st.disc ≠ 0 := by
  have k (z : Sh.Datum (n + 1) O S) : z.disc ≠ 0 ↔ ∀ v : Sh.Tame S, Function.Injective fun i => z.δ i v.φ := by
    simp only [Sh.Datum.disc, Sh.disc, Finset.prod_ne_zero_iff]
    exact forall_congr' fun v => by simp [sub_eq_zero, Units.val_inj, not_imp_not, Function.Injective]
  rw [← map_disc, ← map_disc, k, k]
  refine forall_congr' fun v => ?_
  change Function.Injective (fun i => Units.map _ (y.δ i v.φ)) ↔ _
  rw [e]; unfold NumberedSplittingAlgebra.orientedCharacters; cases C.first
  exacts [(inv_injective.of_comp_iff _).trans (Function.Injective.of_comp_iff' (fun i => (ν.y.st.map f).δ i v.φ) Fin.rev_bijective), .rfl]

abbrev psh (X : (𝔱.fr n S).Ops 𝔱.𝔫) : 𝔱.𝔫.Ops (n + 1) S (Sh.TruncatedStageRing ν.Λ) := 𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) X
def tau (c : Bool) (X : (𝔱.fr n S).Ops 𝔱.𝔫) : 𝔱.𝔫.Ops (n + 1) S (Sh.TruncatedStageRing ν.Λ) := bif c then psh ν X else fun i => MC.dualOp (psh ν X i)

variable (dp : S.IsDeep) (hS : S.Large) {N : ℕ}

omit [Algebra (ArtinSoluble.L.Op.Witt p) W] in
theorem frame_p : ¬ IsUnit (p : (𝔱.fr n S).Λ) := fun h => IsScal.p_mem (O := W) (by simpa using h.map MvPowerSeries.constantCoeff)

theorem tau_op (c j a) : tau ν c (𝔷.op n S ((j, !c), a)) = psh ν (𝔷.op₀ n S a j) := by
  cases c
  · funext i
    exact (congrArg _ (Sh.Oper.push_flip _ (𝔱.𝔫.isLev S i.2) (Sh.isSt_st frame_p i.1).nil _ (𝔱.𝔫.isLev S i.2) le_rfl)).trans
      (Sh.Oper.flip_flip _ (𝔱.𝔫.isLev S i.2) (Sh.isSt_st ν.not_isUnit_p i.1).nil)
  · rfl

theorem op_push {W₀ A : Type} [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [CommRing A] {C : BlockStep₂.Ctx D.K W₀} {𝔯 𝔯' : BlockStep₂.Rings p W₀} (φ : 𝔯'.Hom 𝔯) (P : BlockStep₂.Step C 𝔯 n N) (x : 𝔯.Λ →+* A)
    {T} (le : C.S ≤ T) (l : LocallyConstant (BlockStep₂.ClassGroupModTorsion T) ℤ) {la} (ap : C.D.Approx 𝔯'.x (fun g => (l (BlockStep₂.ClassGroupModTorsion.mk T g) : 𝔯'.Λ)) la) {X : C.D.Ops (n + 1) C.S 𝔯'.R}
    (ae : ∀ᶠ i in Pat.StageUltrafilter₃, X i = C.D.katz _ C.S (C.D.kr C.th) T la i) (lt : CyclicPatchedModules.IsLetter fun g => (l g : 𝔯'.Λ)) :
    P.op x ⊥ (C.D.push C.S (fun i => (φ.φ i).toRingHom) X) = P.op x ⊥ (C.katz 𝔯 _ fun g => (l g : 𝔯.Λ)) := by
  have a := C.katz_map (N := n + 1) le lt φ
  simp only [Function.comp_def, map_intCast] at a
  have k {U V : C.D.Ops (n + 1) C.S 𝔯'.R} : C.Same U V → C.Same (𝔯 := 𝔯) (fun i => (U i).push (φ.φ i).toRingHom _) fun i => (V i).push (φ.φ i).toRingHom _ := by
    refine fun ⟨s, c, Z, z, e⟩ => ⟨s, fun a i => φ.φ i (c a i), fun a i => (Z a i).push (φ.φ i).toRingHom _, fun a => by rw [← φ.comm, z, map_zero], fun i => ?_⟩
    obtain ⟨f, hf, sm, -⟩ := Sh.Oper.exists_push (N := n + 1) (X := C.D.X) (φ := (φ.φ i).toRingHom) (lev := C.D.isLev C.S i.2) (lev' := C.D.isLev C.S i.2) (le := le_rfl)
    simp only [← hf, e, f.map_add, map_sum f, Algebra.smul_def, f.map_mul, sm]; rfl
  exact congr_app ((Sh.patchOp_congr (h := (Sh.factorsThroughGerm_of_isLim 𝔯.lim).comp x) (e := ae.mono fun i e => congrArg (Sh.Oper.push · (φ.φ i).toRingHom _) e) ..).trans
    ((a.blockOperator_congr x (BlockStep₂.up P.B) P.y ⊥).trans ((k (C.same_katz (l := fun g => (l g : 𝔯'.Λ)) le ap)).blockOperator_congr x _ _ _)).symm) P.π

set_option maxHeartbeats 800000

theorem op_mass {A : Type} [CommRing A] (P : BlockStep₂.Step (𝔷.ctx dp hS) (𝔷.rings ν) n N) (x : OO ν.Λ →+* A) {T} (le : S ≤ T) {U g l} (c : BlockStep₂.IsCoset U g l) {X : (𝔱.fr n S).Ops 𝔱.𝔫}
    (h : ∃ la, 𝔱.𝔫.Approx (Sh.lim (𝔱.fr n S).Λ) (fun h : T.LevelClassGroup => if h / g ∈ U then 1 else 0) la ∧ ∀ᶠ i : StageIndex₂ in Pat.StageUltrafilter₃, X i = 𝔱.𝔫.katz (n + 1) S (𝔱.𝔫.kr 𝔷.𝒪) T la i)
    (lt : CyclicPatchedModules.IsLetter fun g => (l g : OO (𝔱.fr n S).Λ)) : P.op x ⊥ (psh ν X) = P.op x ⊥ ((𝔷.ctx dp hS).katz (𝔷.rings ν) _ fun g => (l g : OO ν.Λ)) := by
  obtain ⟨la, ap, ae⟩ := h
  have : ArtinSoluble.CA.IsCNL (𝔱.fr n S).Λ := {}
  let _ := Algebra.compHom ν.Λ (algebraMap 𝔷.W₀ W)
  have : IsScalarTower 𝔷.W₀ (𝔱.fr n S).Λ ν.Λ := .of_algebraMap_eq fun w => by
    rw [IsScalarTower.algebraMap_apply 𝔷.W₀ W (𝔱.fr n S).Λ, ← IsScalarTower.algebraMap_apply W]; rfl
  have H := op_push (𝔯' := .ofSt 𝔷.W₀ (𝔱.fr n S).Λ frame_p) (𝔯 := 𝔷.rings ν) ⟨fun i => ⟨(ν.st i.1).toRingHom, fun w => ((ν.st i.1).commutes (algebraMap _ _ w)).trans
    (congrArg (algebraMap ν.Λ (Sh.TruncatedStageRing ν.Λ i.1)) (IsScalarTower.algebraMap_apply 𝔷.W₀ (𝔱.fr n S).Λ ν.Λ w).symm)⟩, ν.oo, ν.ultrapowerMap_lim⟩ P x le l (la := la) (X := X)
  refine H ?_ ae lt
  have e (R : Type) [CommRing R] : (fun h => (l (BlockStep₂.ClassGroupModTorsion.mk T h) : R)) = fun h => if h / g ∈ U then 1 else 0 := by simp [c _]
  rw [← e] at ap; exact ap

variable (C b) in
def IsModel (c o : Bool) (P : BlockStep₂.Step (𝔷.ctx dp hS) (𝔷.rings ν) n N) : Prop := ∀ (𝔞 : LevelAlphabet 𝔱 S) M, 𝔞.Occurs o b M → ∀ x : OO ν.Λ →+* M.k, x.comp ν.oo = M.g.comp (𝔱.fr n S).ι →
  x (Sh.lim _ ν.y.st.disc) ≠ 0 → Purity₃.Sub (P.cx x ⊥) (fun l => P.op x ⊥ (tau ν c (𝔞.ops n l))) (M.full S) ∧
    ∀ s le, SubKer (P.res x (𝔱.𝔫.faces n 1 S {s}) (𝔱.𝔫.faces n 1 S ∅) le) (fun l => P.op x _ (tau ν c (𝔞.ops n l))) (M.full S) → ∃ s, ν.OnFace b 𝔞 C (.of o) s M x

omit [Algebra (ArtinSoluble.L.Op.Witt p) W] in
include dp in
theorem st_tors (i a) (h : IsOfFinOrder a) : ν.y.st.δ i a = 1 := (congrArg (Units.map _) (ν.δ_tors dp i h)).trans (map_one _)

theorem unit_p {k : Type} [Field k] [CharZero k] {a : k} (h : a ≠ 0) : IsUnit (p * a) := (mul_ne_zero (NeZero.ne _) h).isUnit

attribute [local irreducible] Sh.patch Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blockPatchedOperator Sh.Num.patchedFlagComplex Sh.Num.patchedOperatorEnd

theorem model_ord (e : C.edge + 1 = n) : ∃ (N : ℕ) (P : BlockStep₂.Step _ _ n N), IsModel b C 𝔷 ν dp hS true true P ∧ P.y = ν.y.st ∧ P.B.V = ∅ := by
  obtain ⟨N, P, y, V, H⟩ := BlockStep₂.exists_ord (𝔷.ctx dp hS) (𝔯 := 𝔷.rings ν) (by omega) (ν.ok dp).1 (Sh.ChartCharacters.numbered_map ν.nb _) (st_tors ν dp _)
  refine ⟨N, P, fun 𝔞 M occ x ov disc => ?_, y, V⟩
  obtain ⟨i, op, res⟩ := H M.k x
  obtain ⟨j, h⟩ := ν.equiv_ord dp ov (unit_p disc)
  refine ⟨sub_iso (sub_of_homotopyEquiv occ.sub j fun _ => h _) (i ⊥) fun _ => op .., ?_⟩
  rw [show 𝔱.𝔫.faces n 1 S = 𝔱.𝔫.faces (C.edge + 1) (n - C.edge) S by congr 1 <;> omega]
  exact fun s le k => ⟨s, ov, disc, fun _ => ker_iso k (i _) (i _) (res ..) fun _ => op .., fun n => (n rfl).elim⟩

def lastStep (h : b + D.N ≤ n) : BlockStep₂.Step (𝔷.ctx dp hS) (𝔷.rings ν) n D.N :=
  ⟨ν.y.st, ⟨𝔱.V.set, fun _ => b, fun _ => h⟩, ν.test b .comp, Nat.ne_zero_of_lt h, (ν.ok dp).1, Sh.ChartCharacters.numbered_map ν.nb _, st_tors ν dp _, 𝔱.V.set_le, (ν.isTest dp _).2.1, (ν.isTest dp _).2.2⟩

theorem model_last (e : C.edge + 1 = n) (h : b + D.N ≤ n) : IsModel b C 𝔷 ν dp hS true false (lastStep 𝔷 ν dp hS h) := fun 𝔞 M occ x ov disc => by
  obtain ⟨j, k⟩ := ν.equiv_blk dp ov (unit_p disc) (h.trans n.le_succ) (t := .comp) nofun
  refine ⟨sub_of_homotopyEquiv occ.sub j fun _ => k _, ?_⟩
  rw [show 𝔱.𝔫.faces n 1 S = 𝔱.𝔫.faces (C.edge + 1) (n - C.edge) S by congr 1 <;> omega]
  exact fun s le k => ⟨s, ov, disc, nofun, fun _ => ⟨h.trans n.le_succ, k⟩⟩

theorem model_first (e : C.edge = 0) (h : b + D.N ≤ n + 1) (pos : 0 < b) : ∃ P : BlockStep₂.Step _ _ n D.N, IsModel b C 𝔷 ν dp hS false false P ∧ (∀ i, P.y.δ i = (ν.y.st.δ i.rev)⁻¹) ∧
    ∀ (k : Type) [Field k] (f : OO ν.Λ →+* k), (∀ a ∈ S.U, ∏ i, f (Sh.lim _ (ν.y.st.δ i a)) = 1) → BlockStep₂.Apart 𝔱.𝔫 (ν.y.st.map (f.comp (Sh.lim _))) (block 𝔱 h) 0 →
      BlockStep₂.Apart 𝔱.𝔫 (P.at_ f) (BlockStep₂.up P.B) (.last n) := by
  obtain ⟨P, y, ap, H⟩ := BlockStep₂.exists_dual (𝔷.ctx dp hS) (𝔯 := 𝔷.rings ν) (by have := C.sum; omega) (ν.ok dp).1 (Sh.ChartCharacters.numbered_map ν.nb _) (st_tors ν dp _) (B := block 𝔱 h) (fun _ _ => pos) (by omega)
    𝔱.V.set_le (ν.isTest (b := b) dp .comp).2.1 (ν.isTest dp _).2.2
  refine ⟨P, fun 𝔞 M occ x ov disc => ?_, y, ap⟩
  obtain ⟨i₀, σ, i, op₀, op, res⟩ := H M.k x
  obtain ⟨j, k⟩ := ν.equiv_blk dp ov (unit_p disc) h (t := .comp) nofun
  have ff (X) : psh ν X = fun i => MC.dualOp (tau ν false X i) := funext fun i => (Sh.Oper.flip_flip _ (𝔱.𝔫.isLev S i.2) (Sh.isSt_st ν.not_isUnit_p i.1).nil).symm
  replace ff (𝒜 X) := congrArg (fun T => (𝔱.𝔫.blockPatchedOperator (x.comp (Sh.lim _)) 𝒜 T ν.y.st (block 𝔱 h)).app (ν.test b .comp)) (ff X)
  refine ⟨sub_iso (sub_of_homotopyEquiv occ.sub j fun _ => k _) i₀ fun _ => (eq_whisker (ff ..) _).trans (op₀ _), fun s le k => ⟨σ s, ?_⟩⟩
  have fin {𝒜 𝒜'} (a : 𝒜 = faces S 𝔱 C {σ s}) (a' : 𝒜' = faces S 𝔱 C ∅) (le : 𝒜' ≤ 𝒜) (k : SubKer (Y := (𝔱.𝔫.bcx (x.comp (Sh.lim _)) 𝒜 ν.y.st (block 𝔱 h)).obj (ν.test b .comp))
      (Y' := (𝔱.𝔫.bcx (x.comp (Sh.lim _)) 𝒜' ν.y.st (block 𝔱 h)).obj (ν.test b .comp)) ((Sh.patchRes _ _ _ _ le).app (ν.test b .comp))
      (fun l => (𝔱.𝔫.blockPatchedOperator _ _ (psh ν (𝔞.ops n l)) _ _).app _) (M.full S)) : ν.OnFace b 𝔞 C .comp (σ s) M x := by
    subst a a'; exact ⟨ov, disc, nofun, fun _ => ⟨h, k⟩⟩
  exact fin (𝒜 := 𝔱.𝔫.faces 1 n S (σ '' {s})) (𝒜' := 𝔱.𝔫.faces 1 n S (σ '' ∅)) (by simp [faces, e]) (by simp [faces, e]) (𝔱.𝔫.faces_mono (by simp))
    (ker_iso k (i _) (i _) (res ..) fun _ => (eq_whisker (ff ..) _).trans (op ..))

end ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
