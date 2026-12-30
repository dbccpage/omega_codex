import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.NumberedFrameDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.Quotient
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Sums
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModuleAnnihilators.PrimeIdeals
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
open Gal RankInduction₂ RankInduction₂.Purity₃ Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {C : Cut n} {O : Type} [CommRing O]

theorem comp_le {R T k L B B' : Type} [CommRing R] [CommRing T] [CommRing k] [Ring B] [Algebra k B] [Ring B'] [Algebra O B'] (φ : T →+* R) {g : R →+* k} {ρ : L → B}
    {g' : R →+* O} {ρ' : L → B'} (h : kerOf g ρ ≤ kerOf g' ρ') : kerOf (g.comp φ) ρ ≤ kerOf (g'.comp φ) ρ' := fun f => by
  have e {k B : Type} [CommRing k] [Ring B] [Algebra k B] (g : R →+* k) (ρ : L → B) : ev (g.comp φ) ρ f = ev g ρ (MonoidAlgebra.mapRingHom _ φ f) := by
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp only [RingHom.map_zero]
    | add _ _ a b => simp only [RingHom.map_add, a, b]
    | single w r => rw [MonoidAlgebra.mapRingHom_single, ModuleAnnihilators.ev_single, ModuleAnnihilators.ev_single]; rfl
  exact fun m => (e g' ρ').trans (h ((e g ρ).symm.trans m))

theorem diag_le {Z} : (zer D b Z).diag.all W n S ≤ (zeroSetCondition D b Z).diag.all W n S := by
  refine sup_le_sup_left (Ideal.span_mono fun _ h => ?_) _
  cases h with
  | w => exact .w
  | tri v g i k h => exact .tri v g i k h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h a b => exact .wt v g i h a b
  | zero j h => exact .zero j h
  | cut v g i k h => exact .cut v g i k h
  | half v g i k a b => exact .half v g i k a b
  | tie v g i k h => exact .tie v g i k h
  | modp a h k => exact .modp a trivial k

theorem end_mat (e : C.k' = 0) (P : Sol D.K n O) (a) : (P.sub C.c' 0).mat a 0 0 = (P.x a).y (bif C.first then .last n else 0) (bif C.first then .last n else 0) := by
  have : (bif C.first then Fin.last n else 0) = RankInduction₂.sh C.c' (0 : Fin 1) := by
    have : C.k + 1 = n := by have := C.sum; omega
    rw [Cut.c', this]; cases C.first <;> simp [RankInduction₂.sh]
  rw [this]; simp [Sol.mat, Sol.sub, submatrixElement, toMat_apply]

section
variable {g : 𝒰 W D.K n →+* O}

theorem quot_eq {ρ : ArtinSoluble.MatRep D.K.G (Fin (C.k + 1)) O} {χ : D.K.G →* Oˣ} (hρ : ∀ a, ρ a = (((uS W D.K n).sub C.c C.k).mat a).map g)
    (hχ : ∀ a, χ a = g (((uS W D.K n).sub C.c' 0).mat a 0 0)) (a) : ((bif C.first then χ else χ⁻¹)⁻¹ a : O) • (bif C.first then ρ else MC.dualRep ρ) a = (quot W C a).map g := by
  unfold Purity₃.quot
  have : MC.dualRep ρ a = (ρ a⁻¹).transpose := rfl
  ext; cases C.first <;> simp [← hχ, this, hρ]

theorem t_le {Z} : tIdeal W D n Z ≤ (zer D b Z).all W n S := Ideal.span_le.2 (Set.image_subset_iff.2 (zero_condition_all_le_iff.1 le_rfl).2)

variable (e : C.k' = 0) (le : (zer D b {C.edge}).all W n S ≤ RingHom.ker g)
include e le

theorem exists_pair : ∃ (ρ : ArtinSoluble.MatRep D.K.G (Fin (C.k + 1)) O) (χ : D.K.G →* Oˣ), (∀ a, ρ a = (((uS W D.K n).sub C.c C.k).mat a).map g) ∧
    ∀ a, χ a = g (((uS W D.K n).sub C.c' 0).mat a 0 0) := by
  have ex {c k} (h : DirectSums.Half C c k) : ∃ ρ : D.K.G →* Mat k O, ∀ a i l, ρ a i l = g (((uS W D.K n).sub c k).mat a i l) := by
    have : sols W n S ⊔ tIdeal W D n (ends c k) ≤ (zer D b {C.edge}).all W n S :=
      sup_le le_sup_left (.trans (Ideal.span_mono (Set.image_mono fun j => h.edge j j.2)) (t_le (Z := {C.edge})))
    obtain ⟨ρ, e, -⟩ := DirectSums.exists_mat (S := S) (g.comp (subMap W D.K n c k).toRingHom) fun _ m => le (this (sols_le_summand h.le m))
    exact ⟨ρ, fun a i l => by rw [e, DirectSums.sub_mat h.le]; rfl⟩
  obtain ⟨⟨ρ, a⟩, χ, c⟩ := And.intro (ex (DirectSums.half₁ C)) (ex (.inr ⟨rfl, e.symm⟩))
  exact ⟨ρ, (Matrix.detMonoidHom.comp χ).toHomUnits, fun x => Matrix.ext (a x), fun x => (Matrix.det_fin_one (χ x)).trans (c ..)⟩

theorem sum_same : let Φ r := g r = g (sumMap W D C r)
    (∀ a, Φ (data W D.K n a)) ∧ (∀ a i l, Φ (((uS W D.K n).sub C.c C.k).mat a i l)) ∧ ∀ a, Φ (((uS W D.K n).sub C.c' 0).mat a 0 0) := by
  obtain ⟨s₁, s₂, s₀⟩ := sumMap_sub_mem_tIdeal (O := W) (D := D) (C := C)
  have k {r s} (h : r - s ∈ tIdeal W D n {C.edge}) : g s = g r := ((RingHom.sub_mem_ker_iff g).1 (le (t_le h))).symm
  have o {g : 𝒰 W D.K n →+* O} (le : (zer D b {C.edge}).all W n S ≤ RingHom.ker g) (r) : g (C.other W D.K r) = g (subMap W D.K n C.c' C.k' r) :=
    (RingHom.sub_mem_ker_iff g).1 (le (Ideal.mem_of_dvd _ (C.other_sub r) (Ideal.mem_sup_right (Ideal.subset_span Cond.Eqn.w))))
  replace o (r) := (o le r).symm.trans ((k (s₂ r)).trans (o (g := g.comp (sumMap W D C).toRingHom) (zero_condition_all_le_sums.trans (sums_le_sum le)) r))
  rw [e] at o
  refine ⟨fun a => ?_, fun a i l => ?_, fun a => ?_⟩
  · rw [← C.data₃_comp.1]; exact k (s₀ _)
  · rw [DirectSums.sub_mat (DirectSums.half₁ C).le]; exact k (s₁ _)
  · rw [DirectSums.sub_mat (e ▸ (DirectSums.half₂ C).le : C.c' + 0 ≤ n)]; exact o _
end

variable [Algebra ℤ_[p] W] {𝔱 : ComplexChoices W D} (ν : NumberedSplittingAlgebra (𝔱.fr n S)) {y : Sh.Datum (n + 1) (Sh.StageRingProduct (Sh.TruncatedStageRing ν.Λ)) S}

theorem last_one (x : OO ν.Λ →+* O) (e : y.δ = ν.orientedCharacters C) :
    {a | (ν.y.st.map (x.comp (Sh.lim _))).δ (bif C.first then .last n else 0) a = 1} = {a | (y.map (x.comp (Sh.lim _))).δ (.last n) a = 1} := by
  ext a
  change _ ↔ Units.map _ (y.δ _ a) = 1
  rw [e, NumberedSplittingAlgebra.orientedCharacters, Fin.rev_last]
  cases C.first
  exacts [inv_eq_one.symm, .rfl]

theorem last_chr (hS : S.Large) {f : OO ν.Λ →+* O} {χ : D.K.G →* Oˣ} (δ : ∀ a, (ν.y.st.map (f.comp (Sh.lim _))).δ (bif C.first then .last n else 0) a = χ (S.out (S.art a)))
    (lev : ∀ g, BlockStep₂.toG S g = 1 → (bif C.first then χ else χ⁻¹) g = 1) (e : y.δ = ν.orientedCharacters C) :
    (∀ a ∈ S.U, (ν.y.st.map (f.comp (Sh.lim _))).δ (bif C.first then .last n else 0) a = 1) ∧ (bif C.first then χ else χ⁻¹) = BlockStep₂.lastChr (y.map (f.comp (Sh.lim _))) := by
  have k (g) (h : S.toCl g = 1) : χ g = 1 := by
    have := lev g ((congrArg (BlockStep₂.ClassGroupModTorsion.mk S) h).trans (map_one _))
    revert this; cases C.first <;> simp
  refine ⟨fun a h => (δ a).trans (k _ ((S.toCl_out _).trans h)), MonoidHom.ext fun g => ?_⟩
  have : χ g = χ (S.out (S.art (S.sec (S.toCl g)))) := by
    rw [hS.1.ample.hypU.artin_section, ← div_eq_one, ← map_div]; exact k _ (by rw [map_div, S.toCl_out, div_self'])
  rw [← δ] at this
  change _ = Units.map _ (y.δ _ (S.sec (S.toCl g)))
  rw [e, NumberedSplittingAlgebra.orientedCharacters, Fin.rev_last]
  revert this; cases C.first
  exacts [congrArg Inv.inv, id]

open ArtinSoluble.Iwasawa in
theorem map_zeta [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱) (dp : S.IsDeep) (hS : S.Large) {g : 𝒰 (OO W) D.K n →+* O} {f : OO ν.Λ →+* O} {o : OO 𝔷.W₀ →+* O}
    (ov : ∀ a, f (ν.oo a) = g (data (OO W) D.K n ((𝔱.fr n S).ι a))) (ho : ∀ w, o (Pat.ultraLimitHom _ w) = g (algebraMap (OO W) _ (Pat.ultraLimitHom W fun i => algebraMap _ W (w i)))) (T) :
    mapCoeff _ f ((𝔷.ctx dp hS).zeta (𝔷.rings ν) T) = mapCoeff _ o (push _ (BlockStep₂.ClassGroupModTorsion.mk T) ((Pat.real 𝔷.𝒪.κ).katz T)) := by
  let φ := (algebraMap W ν.Λ).comp (algebraMap 𝔷.W₀ W)
  have : IsLocalHom φ := ⟨fun a u => by_contra fun n => ν.not_isUnit_p (isUnit_of_dvd_unit (by
    simpa only [map_natCast] using map_dvd φ (Ideal.mem_span_singleton.1 (IsCoef.maximalIdeal_eq.le n))) u)⟩
  have eps {α : Type} {_ : Nonempty α} {P : α → Prop} (Q : α → Prop) (h : ∃ a, P a) (k : ∀ a, P a → Q a) : Q (Classical.epsilon P) := k _ (Classical.epsilon_spec h)
  refine eps (fun z => mapCoeff (BlockStep₂.ClassGroupModTorsion T) f z = _) ⟨_, ArtinSoluble.UltraRing.map (ArtinSoluble.UltraRing.map φ), fun w => (Sh.lim_red ν.Λ fun i => φ (w i)).symm, rfl⟩ ?_
  rintro _ ⟨o', h, rfl⟩
  suffices f.comp o' = o by rw [← this]; exact mapCoeff_mapCoeff ..
  refine RingHom.ext (ArtinSoluble.UltraRing.mk_surjective.forall.2 fun a => ?_)
  obtain ⟨a, rfl⟩ := ArtinSoluble.UltraRing.mk_surjective.comp_left a
  suffices ∀ w, f (o' (Pat.ultraLimitHom _ w)) = o (Pat.ultraLimitHom _ w) from this fun i => a i.1 i.2
  intro w
  rw [h, ho, ← (data (OO W) D.K n).commutes, ← (𝔱.fr n S).scalar, ← ov, ← Sh.lim_red, ν.ultrapowerMap_lim]
  exact congrArg f (congrArg (Sh.lim ν.Λ) (funext fun i => (congrArg (algebraMap ν.Λ (Sh.TruncatedStageRing ν.Λ i.1))
    (IsScalarTower.algebraMap_apply W (𝔱.fr n S).Λ ν.Λ (algebraMap _ W (w i)))).trans ((ν.st i.1).commutes _).symm))

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
