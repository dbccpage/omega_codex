import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.BlockMatrices
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Locality.SchwartzFunctions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Tori.Main
noncomputable section
open scoped Classical
open Matrix Function NumberField
namespace ArtinAllFields.EF.Op.KatzKernel
open Ch ArtinAllFields.Cx KernelFaceDefs KernelFaces
open Kron (IsTest IsDist kuhn)
open Kron.EulerLocalisation (ω)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈)
variable {K R : Type} {p a b g : ℕ} [Field K] [NumberField K] [CommRing R] (X : Side p K)

theorem torus_dvd {N V Q : Type} [AddCommGroup N] [AddAction N V] [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [T2Space Q] {π : N →+ Q}
    {c : Set Q → List V → R} (h : Tori.IsTr π c) {L L' : AddSubgroup Q} (l : Tori.Lat L) (l' : Tori.Lat L') (le : L ≤ L') {t u : Fin g → N} (mt : ∀ j, π (t j) ∈ L)
    (gen : ∀ x, π x ∈ L → x ∈ Submodule.span ℤ (Set.range t)) (mu : ∀ j, π (u j) ∈ L') (v w) : ω v (.ofFn t) (c L) ∣ ω w (.ofFn u) (c L') := by
  obtain ⟨u', k, m, e, -⟩ := h.descend (p := 2) v 0 l' l le u mu
  obtain ⟨F, hF⟩ := Tori.exists_alt v (h.mem_Z l) g
  obtain ⟨r, hr⟩ := Tori.alt_det (F.compLinearMap (Fintype.linearCombination ℤ fun j => ⟨t j, mt j⟩))
  have key (A : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → N) (e : ∀ j, ∑ i, A j i • t i = u j) : ω v (.ofFn u) (c L) = A.det • r := by
    refine .trans ?_ ((hF _).symm.trans (hr A))
    simp [comp_def, Fintype.linearCombination_apply, e]
  choose A hA using fun j => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (gen _ (m j))
  rw [Kron.EulerLocalisation.ω_base w (h.mem_Z l') (List.forall_mem_ofFn_iff.2 mu) v, e, key (of A) u' hA, key 1 t (by simp [one_apply])]
  simp [← mul_assoc]

scoped instance : LocallyCompactSpace (Rad K a b) := inferInstanceAs (LocallyCompactSpace (Fin a → Fin b → Af K))
scoped instance : TotallyDisconnectedSpace (Rad K a b) := inferInstanceAs (TotallyDisconnectedSpace (Fin a → Fin b → Af K))

variable (K a b) in
def intRad : AddSubgroup (Rad K a b) := (integralFiniteAdeles₈ K).toAddSubgroup.matrix

theorem test_pi {I Y : Type} [Finite I] [TopologicalSpace Y] {U : Set Y} (t : IsTest .univ U) : IsTest .univ {x : I → Y | ∀ i, x i ∈ U} := by
  simpa [Set.pi] using IsTest.pi fun _ : I => t
theorem isTest_univ_ints : IsTest .univ (integralFiniteAdeles₈ K : Set (Af K)) := ⟨ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles, ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂, Set.subset_univ _⟩
theorem lat_intRad : Tori.Lat (intRad K a b) := test_pi (test_pi isTest_univ_ints)

def sg : (Af K)ˣ := .mkOfMulEqOne (idem X.P - idem X.Pᶜ) (idem X.P - idem X.Pᶜ) (by simp [sub_mul, mul_sub])

def shift : Matrix (Fin a) (Fin b) K →+ Rad K a b := sg X • (algebraMap K (Af K)).toAddMonoidHom.mapMatrix
theorem shift_apply (m : Matrix (Fin a) (Fin b) K) (i j) : shift X m i j = (idem X.P - idem X.Pᶜ) * algebraMap K _ (m i j) := rfl

theorem dense_shift : DenseRange (shift (a := a) (b := b) X) :=
  DenseRange.piMap fun _ : Fin a => DenseRange.piMap fun _ : Fin b =>
    (sg X).mulLeft.surjective.denseRange.comp (ArtinSoluble.Z.K.Ad.denseRange_algebraMap (k := K)) (continuous_const.mul continuous_id)

theorem idem_mem_ints₃ (S : Set (Pl K)) : idem S ∈ integralFiniteAdeles₈ K := fun v => by by_cases h : v ∈ S <;> simp [ArtinSoluble.Z.K.Ad.val_eq, ArtinSoluble.Z.K.Ad.ev_idem, h]

theorem shift_mem {m} : shift X m ∈ intRad K a b ↔ ∀ i j, algebraMap K _ (m i j) ∈ integralFiniteAdeles₈ K := forall₂_congr fun i j => by
  have k := sub_mem (idem_mem_ints₃ X.P) (idem_mem_ints₃ X.Pᶜ)
  exact ⟨fun h => (sg X).inv_mul_cancel_left (algebraMap K _ (m i j)) ▸ mul_mem k h, mul_mem k⟩

theorem dir_mem (d) : shift X (dir d) ∈ intRad K a b := (shift_mem X).2 fun i j => by
  rw [dir, single_apply, integralBasis_apply]; split_ifs
  exacts [ArtinSoluble.Z.K.Ad.alg_mem _, by simp]

theorem mem_span_dir {m} (h : shift X m ∈ intRad K a b) : m ∈ Submodule.span ℤ (Set.range dir) := by
  rw [matrix_eq_sum_single m]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  exact Submodule.span_le (p := .comap (singleLinearMap ℤ i j) (.span ℤ (Set.range dir))) |>.2 (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨(i, j, k), rfl⟩)
    ((mem_span_integralBasis K).2 (ArtinSoluble.Z.K.Ad.of_alg_mem ((shift_mem X).1 h i j)))

theorem parts_levi (l : GeneralLinearOver K a × GeneralLinearOver K b) : parts (Op.levi l) = (0, l) := by simpa using parts_eq 0 l
theorem diag_mem (m l) : (Op.rad m * Op.levi l, Op.levi l) ∈ PP K a b := mem_parabolicPair_iff.2 ⟨⟨m, l, rfl⟩, 0, l, by simp⟩
theorem mvMat_self (γ : GeneralLinearOver K a) : X.mvMat (γ, γ) 1 = 1 := by simp [Side.mvMat, -coe_units_inv]

theorem mvMat_diag (m l) (z : Rad K a b) : X.mvMat (Op.rad m * Op.levi l, Op.levi l) (blockMat X 1 z) = blockMat X 1 (shift X m + ad (rat l.1, rat l.2) z) := by
  have k {N} (x : GA K N) : mix X.P (x, x) = x := Units.ext (splice_self X.P x.val)
  rw [mvMat_blockMat X (diag_mem m l), show mvL X (Op.rad m * Op.levi l, Op.levi l) 1 = 1 by simp [mvL, Prod.map, lv₁, lv₂, parts_levi, mvMat_self]]
  simp only [KernelFaces.lin, lv₁, lv₂, parts_eq, parts_levi, k]
  congr 2
  exact Matrix.ext fun i j => by simp [org, radicalOriginMap, sp, parts_levi, leviTranspose_apply, shift_apply, add_mul, sub_eq_add_neg]

variable [Fact p.Prime] [Algebra ℤ_[p] R] (T : List (GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b)) → LeviMatrix₄ K a b → Set (Rad K a b) → R)

variable (R) in
def orientationOfPair (γ : GeneralLinearOver K a × GeneralLinearOver K a) : R := X.orientationGenerator R (X.emb γ.1) (X.emb γ.2)

structure IsPreTrace : Prop where
  deg : ∀ s, s.length ≠ 2 * (Cx.deg K * a * b) + 1 → T s = 0
  dist : ∀ s y, IsDist .univ (T s y)
  smooth : ∀ s V, IsTest .univ V → IsLocallyConstant (T s · V)
  closed : ∀ s y V, IsTest .univ V → cob (T · y V) s = 0
  tame : ∀ s y V z, IsTest .univ V → idem (wild p K) • z = 0 → T s y ((z + ·) '' V) = T s (idem (wild p K) • y) V
  eqv : ∀ γ ∈ PP K a b, ∀ s y U, IsTest .univ U →
    orientationOfPair R X γ * alongRad X T (s.map (γ * ·)) (X.mvMat γ '' U) (mvL X γ y) = orientationOfPair R X (lv₁ γ) * orientationOfPair R X (lv₂ γ) * alongRad X T s U y

namespace IsPreTrace
variable {X T} (h : IsPreTrace X T)
include h

theorem diag (m l s) {V} (t : IsTest .univ V) :
    T (List.map ((Op.rad m * Op.levi l, Op.levi l) * ·) s) 1 V = T s 1 ((shift X m + ad (rat l.1, rat l.2) ·) ⁻¹' V) := by
  have i := (isClosedEmbedding_blockMat X).isInducing.comp (isInducing_prodMkRight (Y := Rad K a b) (1 : LeviMatrix₄ K a b))
  simp only [comp_def, uncurry_apply_pair] at i
  obtain ⟨U, u, rfl⟩ := Bd.Loc.exists_test_pre i t
  have H : IsHomeomorph (X.mvMat (Op.rad m * Op.levi l, Op.levi l)) := (Tr.mvHomeo X _).isHomeomorph
  have := h.eqv _ (diag_mem m l) s 1 _ (Bd.Loc.test_pre H.isClosedEmbedding u)
  have o {N} {x y : GeneralLinearOver K N} (e : x.det = y.det) : orientationOfPair R X (x, y) = 1 := by simp [orientationOfPair, Side.orientationGenerator, X.cls_emb, e]
  rw [o (by rw [det_par, det_parts (γ := Op.levi l) (diag_mem m l).2, parts_levi]), H.surjective.image_preimage] at this
  simpa only [mvL, Prod.map, lv₁, lv₂, parts_levi, parts_eq, Prod.fst_one, Prod.snd_one, mvMat_self, o rfl, one_mul, alongRad, Set.preimage_preimage, mvMat_diag,
    Prod.mk_one_one] using this

theorem dvd (e : Fin g ≃ Dir K a b) {V : AddSubgroup (Rad K a b)} (l : Tori.Lat V) {t : Fin g → _} (m : ∀ i, shift X (t i) ∈ V) :
    kuhn (T · 1 (intRad K a b)) (fun I => (Op.rad (∑ i ∈ I, dir (e i)), 1)) ∣ kuhn (T · 1 V) fun I => (Op.rad (∑ i ∈ I, t i), 1) := by
  let _ : AddAction (Matrix (Fin a) (Fin b) K) (GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b)) :=
    { vadd m v := (Op.rad m, 1) * v
      zero_vadd v := show (_, _) * v = v by simp
      add_vadd _ _ v := show (_, _) * v = (_, _) * ((_, _) * v) by simp [KernelFaces.rad_add, ← mul_assoc] }
  have ku (t : Fin g → Matrix (Fin a) (Fin b) K) (v : GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b)) (c : _ → R) :
    ω v (.ofFn t) c = kuhn c fun I => (Op.rad (∑ i ∈ I, t i), 1) * v := (Kron.EulerLocalisation.kuhn_eq ..).symm
  have tr : Tori.IsTr (shift X) fun U s => T s 1 U := ⟨dense_shift X, fun _ _ a b c => funext fun s => h.dist s 1 _ _ a b c, fun U t => funext fun s => h.closed s 1 U t,
    fun m U t => funext fun s => show T (s.map ((Op.rad m, 1) * ·)) 1 U = _ by simpa [Prod.mk_one_one] using h.diag m 1 s t⟩
  obtain ⟨n, n0, le⟩ : ∃ n : ℕ, (n : K) ≠ 0 ∧ intRad K a b ≤ V.comap (nsmulAddMonoidHom n) :=
    ⟨_, Nat.cast_ne_zero.2 (Tori.relIndex_ne lat_intRad l), fun _ => V.nsmul_relIndex_mem⟩
  obtain ⟨x, hx⟩ : ∃ x : GeneralLinearOver K a, x.val = n • 1 := show IsUnit _ by simpa using n0.isUnit.map (algebraMap K (SquareMatrix₁₃ a K))
  have A (z : Rad K a b) : ad (rat x, rat 1) z = n • z := by
    rw [ad_apply, show (rat x).val = (algebraMap K _).mapMatrix x.val from rfl, hx, map_nsmul, map_one, Matrix.smul_mul]; simp
  have B (m : Matrix (Fin a) (Fin b) K) : Op.levi (x, 1) * Op.rad m = Op.rad (n • m) * Op.levi (x, 1) :=
    Units.ext (by simp [KernelFaces.val_rad, KernelFaces.val_levi, tri_mul, show x.val * m = n • m by rw [hx, Matrix.smul_mul, Matrix.one_mul]])
  have C (m : Matrix (Fin a) (Fin b) K) : n • (n : K)⁻¹ • m = m := by rw [← Nat.cast_smul_eq_nsmul K, smul_inv_smul₀ n0]
  have E : (V.comap (nsmulAddMonoidHom n) : Set _) = (shift X 0 + ad (rat x, rat 1) ·) ⁻¹' (V : Set (Rad K a b)) := by simp only [A, map_zero, zero_add]; rfl
  have := torus_dvd tr lat_intRad (by rw [Tori.Lat, E]; exact Kron.EulerLocalisation.test_preimage l (affHomeo _ _)) le (t := dir ∘ e) (u := fun i => (n : K)⁻¹ • t i)
    (fun _ => dir_mem X _) (fun x m => by rw [EquivLike.range_comp]; exact mem_span_dir X m) (fun i => show n • _ ∈ V by rw [← map_nsmul, C]; exact m i)
    1 (Op.levi (x, 1), Op.levi (x, 1))⁻¹
  have D (s) := (h.diag 0 (x, 1) s l).symm
  simp only [ku, E, D, mul_one, Kron.kuhn_map _ _ (T · 1 V)] at this
  simpa only [KernelFaces.rad_zero, one_mul, mul_one, Prod.inv_mk, Prod.mk_mul_mk, ← mul_assoc, B, mul_inv_cancel_right, mul_inv_cancel, Finset.smul_sum, C, comp_def] using this

end ArtinAllFields.EF.Op.KatzKernel.IsPreTrace
