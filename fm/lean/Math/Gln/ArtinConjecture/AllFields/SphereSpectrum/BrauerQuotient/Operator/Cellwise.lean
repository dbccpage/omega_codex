import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Operator.Pullback
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Operator.StaircasePairing
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Operator.FixedPointSum
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator.GaloisAction
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.O
open Ch ArtinAllFields.Cx Lc Function
open Kron (IsTest IsDist)
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K L R W G : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Algebra ℤ_[p] R]
  [AddCommGroup W] [Module R W] [Group G] [MulSemiringAction G L] (Y : Side p L) (S : Set (Pl L)) (π : Submodule R (GA L N → W)) (la : (Af L)ˣ → R)

variable (G) in
abbrev Src := srcSys G Y (coef S (cong p L N) π)
abbrev Tgt := Y.sys (coef S (cong p L N) π) ∅
variable (G) in
abbrev Big := Ab.big Y S (coef S (cong p L N) π) (tits L N) (Src G Y S π)

def toInt (A : Fam p N L G) (a : List (Set (GA L N) × G)) (t : List (SubspaceFlagVertex L N)) : ℤ := (A a t).val

def op (D g : ℕ) (A : Fam p N L G) (B : EqKer N L R G) : (Src G Y S π).Ch →ₗ[R] (Tgt Y S π).Ch := (Big G Y S π).cap _ Prod.fst g (eqPush B) ∘ₗ
  Pl.NonClosedFamilyPullback.up (tits L N) D (toInt A) _ _ (Y.zetaKernel S (cong p L N) stdTest la) fun v z => (Y.zetaLattice S (cong p L N) v.1 z, v.2)

def co (A : Fam p N L G) (φ : GA L N → W) (u : List (SubspaceFlagVertex L N × G)) (t : List (SubspaceFlagVertex L N)) : Pt N N L → W :=
  Pl.coef (toInt A) (fun v z => (Y.zetaLattice S (cong p L N) v.1 z, v.2)) (Y.zetaKernel S (cong p L N) stdTest la φ) u t

def cell (g : ℕ) (B : EqKer N L R G) (x : Pt N N L → W) (t : List (SubspaceFlagVertex L N)) (v : List (SubspaceFlagVertex L N × G)) : (Tgt Y S π).Ch :=
  ez (cup g (fun r => (Tgt Y S π).of (r.map Prod.fst)) (eqPush B) · x) t v

variable {Y S π la} {D g : ℕ} {A A' : Fam p N L G} {B B' : EqKer N L R G} {φ : GA L N → W}

@[simp] theorem cast_toInt (a t) : (toInt A a t : ZMod p) = A a t := by simp [toInt]

theorem smul_mod (ch : (p : R) = 0) {a b : ℤ} (w : W) (e : (a : ZMod p) = b) : a • w = b • w := by
  obtain ⟨c, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 e.symm
  rw [← sub_eq_zero, ← sub_smul, e, ← Int.cast_smul_eq_zsmul R]; simp [ch]

theorem map_finiteAdeleEmbeddingMap_mem_invs_iff {i : K →+* L} {T} (e : below i ⁻¹' T = S) (y : Mat K N N) : y.map (finiteAdeleEmbeddingMap i) ∈ Ab.invs N S ↔ y ∈ Ab.invs N T := by
  refine (forall_congr' fun w => ?_).trans (below_surjective i).forall.symm
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ev_finiteAdeleEmbeddingMap, map_ne_zero, ← e]; rfl

theorem kerAct_mem (h : IsGalLev G Y S) (τ : G) (b : B ∈ preKer Y S) : kerAct τ B ∈ preKer Y S := by
  have b : IsPreKer Y S B := b
  let e : Mat L N N ≃ₜ Mat L N N := ⟨⟨(·.map (finiteAdeleEmbeddingMap (gal L τ))), (·.map (finiteAdeleEmbeddingMap (gal L τ⁻¹))), fun _ => Matrix.ext (by simp [EquivariantOperator.finiteAdeleEmbeddingMap_gal_mul]),
    fun _ => Matrix.ext (by simp [EquivariantOperator.finiteAdeleEmbeddingMap_gal_mul])⟩, continuous_id.matrix_map (continuous_finiteAdeleEmbeddingMap _), continuous_id.matrix_map (continuous_finiteAdeleEmbeddingMap _)⟩
  have m : Set.MapsTo e (Ab.invs N S) (Ab.invs N S) := fun y => (map_finiteAdeleEmbeddingMap_mem_invs_iff (h.stable τ) y).2
  refine ⟨funext fun _ => congrFun b.nil _, fun s => (b.dist _).image e m, fun γ s U t =>
    (congrArg₂ B ?_ ?_).trans (b.eqv (γ.map (generalLinearEmbeddingMap (gal L τ)) (generalLinearEmbeddingMap (gal L τ))) _ _ (Kron.IsTest.image t e m))⟩
  · simp [comp_def, Prod.map]
  · rw [Set.image_image, Set.image_image]
    refine Set.image_congr' fun y => ?_
    simp only [Side.mvMat, Prod.map, ← adelicGeneralLinearMap_emb (h.side τ), ← map_inv, EquivariantOperator.val_adelicGeneralLinearMap_galois, Matrix.map_mul]

theorem famAct_mem (h : IsGalLev G Y S) (τ : G) (a : A ∈ preFam Y D) : famAct τ A ∈ preFam Y D := by
  classical
  have a : IsPreFam Y D A := a
  refine ⟨funext fun _ => congrFun a.nil _, fun x gd => ?_, fun γ x t => (congrArg₂ A ?_ ?_).trans (a.eqv (generalLinearEmbeddingMap (gal L τ) γ) _ _)⟩
  · obtain ⟨s, T, f⟩ := a.sup (x.map fun x => (adelicGeneralLinearMap (gal L τ) '' x.1, τ * x.2)) (List.forall_mem_map.2 fun y m => EquivariantOperator.good_image τ h (gd y m))
    refine ⟨fun t n => ⟨by simpa using (s _ n).1, trivial, mt (bd_vertexEmbeddingMap _ t).2 (s _ n).2.2⟩,
      T.preimage _ (vertexEmbeddingMap_injective (gal L τ)).list_map.injOn, fun t n => ?_⟩
    obtain ⟨γ, st, m⟩ := (EquivariantOperator.generalLinearEmbeddingMap_bijective τ).2.exists.1 (f _ n)
    refine ⟨γ, Fn.mem_stab.2 fun y k => Prod.ext ((EquivariantOperator.adelicGeneralLinearMap_bijective τ).1.image_injective ?_) rfl, by simpa [tits, comp_def, vertexEmbeddingMap_smul] using m⟩
    exact (EquivariantOperator.image_latAct τ h γ y.1).trans (congrArg Prod.fst (Fn.mem_stab.1 st _ (List.mem_map_of_mem k)))
  · simp [comp_def, latActG, EquivariantOperator.image_latAct τ h]
  · simp [comp_def, vertexEmbeddingMap_smul]

theorem isPre (h : IsGalLev G Y S) (a : A ∈ preFam Y D) : Pl.NonClosedFamilyPullback.IsPre (tits L N) D (latActG G Y) (Prod.fst ⁻¹' Y.good) (toInt A) := by
  have a : IsPreFam Y D A := a
  obtain ⟨f, hf, -⟩ := h.exists_eqFund N
  exact ⟨hf.valid, hf.good_act, hf.comm, by ext; simp [toInt, a.nil], fun x g => (a.sup x g).mono (by simp +contextual [toInt]),
    fun γ x t => congrArg (fun x : ZMod p => (x.val : ℤ)) (a.eqv γ x t)⟩

theorem co_strict (st : ∀ a, A (List.map (·.1, 1) a) = A a) (τ : G) (u : List (SubspaceFlagVertex L N × G)) : co Y S la A φ (u.map (·.1, τ)) = co Y S la A φ u := by
  funext t z; simp only [co, Pl.coef, toInt]; rw [← st, ← st (u.map _)]; simp only [List.map_map, comp_def]

theorem cell_strict (st : ∀ a, B (List.map (·.1, 1) a) = B a) (τ : G) (x t) (v : List (SubspaceFlagVertex L N × G)) :
    cell Y S π g B x t (v.map (·.1, τ)) = cell Y S π g B x t v := by
  nth_rw 1 [← t.map_id]
  refine (Shuffle.ez_list_map_map ..).trans (Pl.sh_congr fun r _ => ?_)
  simp only [cup, ← List.map_take, ← List.map_drop, List.length_map, List.map_map]
  refine congrArg _ (funext fun a => ?_)
  rw [eqPush, eqPush, ← st, ← st ((r.drop _).map _)]; simp only [List.map_map, comp_def, Prod.map, id]

variable (G Y S la) in
structure Ctx : Prop where
  lev : IsGalLev G Y S
  ch : (p : R) = 0
  cl : IsClassFn S la

namespace Ctx
variable (h : Ctx G Y S la)
include h

variable (π) in
theorem pull : (tits L N).IsPull (latActG G Y) (Prod.fst ⁻¹' Y.good) (Src G Y S π) (Big G Y S π) Y.mv (Y.zetaKernel S (cong p L N) stdTest la)
    fun v z => (Y.zetaLattice S (cong p L N) v.1 z, v.2) := EquivariantOperator.isPull h.lev.1 h.ch h.cl

theorem isKer (b : B ∈ preKer Y S) : Ab.IsKer Y S (fun γ (v : SubspaceFlagVertex L N × SubspaceFlagVertex L N × G) => (γ.1 • v.1, γ.2 • v.2.1, v.2.2))
    fun r => B (r.map fun v => ((v.1.g, v.2.1.g), v.2.2)) :=
  Ab.IsKer.comap (act := fun γ => Prod.map (γ * ·) id) (μ := B)
    ⟨IsPreKer.dist b, fun γ r U t => by rw [EquivariantOperator.orientation_eq_one₂ h.ch, one_mul]; exact IsPreKer.eqv b γ r U t⟩ _ fun _ _ => rfl

variable (π g) in
theorem isCap (b : B ∈ preKer Y S) : (Big G Y S π).IsCap (Tgt Y S π) Prod.fst Prod.fst g (eqPush B) :=
  Ab.IsKer.isCap (𝔉 := tits L N) (Ψ := Src G Y S π) (h.isKer b) id (fun _ _ => rfl) (by simp)

variable (π g) in
theorem isCo (b : B ∈ preKer Y S) : (Big G Y S π).IsCo (cup g (fun r => (Tgt Y S π).of (r.map Prod.fst)) (eqPush B)) :=
  (h.isCap π g b).isCo (h.pull π).valid (BorelIwasawa.valid_sys Y) (Sys.isCo_of _)

theorem push_mem (b : B ∈ preKer Y S) {𝒮 : Submodule R (GA L N → W)} {x} (hx : x ∈ Ab.testFunctionsOnInvertibles S 𝒮) (r) : eqPush B r x ∈ 𝒮 := (h.isKer b).push_mem hx r

theorem cell_gal {τ : G} {m : W →ₗ[R] W} (mem : ∀ φ ∈ π, galFn τ m φ ∈ π) (b : B' ∈ preKer Y S)
    (e : ∀ (s : List _) U, s.length = g + 1 → IsTest (Ab.invs N S) U → kerAct τ B s U = B' s U) {x x'} (hx : x ∈ Ab.testFunctionsOnInvertibles S (coef S (cong p L N) π))
    (k : ∀ z, x' (EquivariantOperator.galPt τ z) = m (x z)) (t v) : cell Y S π g B x' (List.map (vertexEmbeddingMap (gal L τ)) t) (List.map (galoisActVertex τ) v) =
      Sys.map _ _ (vertexEmbeddingMap (gal L τ)) (galFn τ m) (cell Y S π g B' x t v) := by
  rw [cell, cell, Shuffle.ez_list_map_map, Shuffle.map_eilenbergZilber₂]
  refine Pl.sh_congr fun r _ => .trans ?_ ((h.lev.isMap_sys mem (.inl rfl)).map_of (h.push_mem b hx _)).symm
  simp only [cup, ← List.map_take, ← List.map_drop, List.length_map, List.map_map]
  obtain z | ⟨-, l⟩ := CapAux.faces g r
  · simp only [z, List.map_nil, Sys.of_nil]
  refine congrArg _ (funext ((EquivariantOperator.adelicGeneralLinearMap_bijective τ).2.forall.2 fun a => ?_))
  rw [galFn, EquivariantOperator.adelicGeneralLinearMap_galois_mul, inv_mul_cancel, gal_one, adelicGeneralLinearMap_id, eqPush, ← integ_image (EquivariantOperator.mat_bij τ).2, eqPush, ← integ_map (IsPreKer.dist b _) (Ab.isSch hx a)]
  refine (congrArg _ (funext fun y => k (a, y))).trans (integ_congr ((Ab.isSch hx a).comp m m.map_zero) fun U t _ => ?_)
  rw [← e _ U (by rwa [List.length_map]) t, kerAct, List.map_map, List.map_map]; rfl

variable (hφ : φ ∈ coef S (cong p L N) π)
include hφ

theorem co_gal {τ : G} (inv : ∀ x, la (ideleMap (gal L τ) x) = la x) (m : W →ₗ[R] W) (e : EqGood Y (famAct τ A) A') (u t z) :
    co Y S la A (galFn τ m φ) (List.map (galoisActVertex τ) u) (List.map (vertexEmbeddingMap (gal L τ)) t) (EquivariantOperator.galPt τ z) = m (co Y S la A' φ u t z) := by
  simp only [co, Pl.coef, toInt]
  rw [EquivariantOperator.zker_galFn_galPt τ h.ch h.lev h.cl inv m hφ, map_zsmul]
  by_cases n : Y.zetaKernel S (cong p L N) stdTest la φ z = 0; simp only [n, map_zero, smul_zero]
  rw [← e _ (List.forall_mem_map.2 fun j _ => ((h.pull π).lat j φ hφ z n).1)]
  simp only [famAct, List.map_map, comp_def, galoisActVertex, EquivariantOperator.zlat_galPt_eq_image τ h.lev]

variable (a : A ∈ preFam Y D)
include a

theorem co_mem (u t) : co Y S la A φ u t ∈ Ab.testFunctionsOnInvertibles S (coef S (cong p L N) π) := by
  obtain ⟨c, e⟩ := Pl.NonClosedFamilyPullback.coef_piece (h.pull π) (isPre h.lev a) hφ (List.subset_cons_self (default, 1) u) t
  rw [co, ← e]
  exact Pl.piece_mem (fun x => (h.pull π).sub ((default, 1) :: u) φ hφ x [(default, default, 1)] (by simp) trivial (by simp)) c

variable (b : B ∈ preKer Y S)
include b

theorem cell_inv (g u v) (γ : GeneralLinearOver L N) (t : List (SubspaceFlagVertex L N)) :
    cell Y S π g B (co Y S la A φ u (t.map (γ • ·))) (t.map (γ • ·)) v = cell Y S π g B (co Y S la A φ u t) t v :=
  have k := h.isCo π g b
  Pl.NonClosedFamilyPullback.term_act (h.pull π) (isPre h.lev a) hφ (List.subset_append_left u v) ⟨k.nil, k.lin, k.null, fun _ => k.inv _⟩ (List.subset_append_right u v) γ t t
    (List.Subset.refl t)

theorem cell_fin (g u v) : (fun t => cell Y S π g B (co Y S la A φ u t) t v) ∈ Pl.fins R (Tgt Y S π).Ch (tits L N) :=
  Pl.map_mem_fins (Pl.NonClosedFamilyPullback.coef_mem_finiteSupport (h.pull π) (isPre h.lev a) hφ (List.Subset.refl u)) (fun t x => cell Y S π g B x t v)
    fun _ => (Pl.sh_congr fun r _ => ((h.isCo π g b).lin r).zero).trans Pl.sh_zero

theorem op_of (s) : op Y S π la D g A B (Sys.of _ s φ) =
    Pl.diag (fun u v => (-1 : ℤ) ^ (D * (v.length + 1)) • (tits L N).sum fun t => cell Y S π g B (co Y S la A φ u t) t v) s := by
  rw [op, LinearMap.comp_apply, Pl.NonClosedFamilyPullback.map_up (h.pull π) (isPre h.lev a) _ hφ, Pl.pull_eq]
  exact congrArg (Pl.diag · s) (funext₂ fun u v => congrArg _ (congrArg _ (funext fun t =>
    Pl.sh_congr fun r _ => (h.isCo π g b).desc_of (h.co_mem hφ a u t))))

theorem map_op {M : Type} [AddCommGroup M] [Module R M] (β : (Tgt Y S π).Ch →ₗ[R] M) (s) : β (op Y S π la D g A B (Sys.of _ s φ)) =
    Pl.diag (fun u v => (-1 : ℤ) ^ (D * (v.length + 1)) • (tits L N).sum fun t => β (cell Y S π g B (co Y S la A φ u t) t v)) s := by
  simp only [h.op_of hφ a b, Pl.diag, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun n _ => congrArg _ (β.toAddMonoidHom.map_finsum (h.cell_fin hφ a b g _ _))

end Ctx

theorem diag_congr {I J M : Type} [AddCommGroup M] (f : I → J) {x : List J → List J → M} {y : List I → List I → M}
    (e : ∀ u v, x (List.map f u) (List.map f v) = y u v) (s) : Pl.diag (fun u v => (-1 : ℤ) ^ (D * (v.length + 1)) • x u v) (List.map f s) =
      Pl.diag (fun u v => (-1 : ℤ) ^ (D * (v.length + 1)) • y u v) s := by
  simp only [Pl.diag, ← List.map_take, ← List.map_drop, List.length_map, e]

end ArtinAllFields.SphereSpectrum.BrauerQuotient.O
