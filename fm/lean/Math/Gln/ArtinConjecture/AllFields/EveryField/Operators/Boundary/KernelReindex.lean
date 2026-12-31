import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CupProductCommutativity
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.ContinuousTrace
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Block
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix Function
namespace ArtinAllFields.EF.Op.Bd.KernelReindex
open Ch ArtinAllFields.Cx KernelFaceBaseChange
open Kron (Site IsTest IsDist kuhn)
open ArtinAllFields.Bd.Loc (test_pre)
variable {K R B : Type} {p a a' n n' N N' : ℕ} [Fact p.Prime] [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing B] (X : Side p K) {S : Set (Pl K)} {χ : Kˣ →* R}

section
variable (e : Fin N' ≃ Fin N)

def rx : Mat K N N ≃ₜ Mat K N' N' := ⟨reindex e.symm e.symm, continuous_id.matrix_submatrix _ _, continuous_id.matrix_submatrix _ _⟩
theorem rx_eq_submatrix (y : Mat K N N) : rx e y = y.submatrix e e := rfl
def rg : GeneralLinearOver K N ≃* GeneralLinearOver K N' := Units.mapEquiv (reindexAlgEquiv K K e.symm).toMulEquiv
theorem val_reindexGL (g : GeneralLinearOver K N) : (rg e g).val = g.val.submatrix e e := rfl
def rs : CoordSubspace K N →o CoordSubspace K N' := ⟨.map (LinearMap.funLeft K K e), fun _ _ => Submodule.map_mono⟩
def rv : Kx N N K → Kx N' N' K := Vx.map (Prod.map (rg e) (rg e)) ((rs e).prodMap (rs e))

theorem det_reindexGL (g : GeneralLinearOver K N) : (rg e g).det = g.det := Units.ext (det_submatrix_equiv_self e g.val)

theorem ori_emb_rg_eq (g h : GeneralLinearOver K N) : X.orientationGenerator R (X.emb (rg e g)) (X.emb (rg e h)) = X.orientationGenerator R (X.emb g) (X.emb h) := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  simp only [Side.orientationGenerator, X.cls_emb, det_reindexGL]

theorem rs_move_eq_move_rg (g : GeneralLinearOver K N) (F) : rs e (CoordSubspace.move g F) = CoordSubspace.move (rg e g) (rs e F) := by
  refine (Submodule.map_comp ..).symm.trans (.trans (congrArg (Submodule.map · F) (LinearMap.ext fun x => ?_)) (Submodule.map_comp ..))
  exact funext fun i => (e.sum_comp fun j => g.val (e i) j * x j).symm

theorem rx_mvMat_eq_mvMat_rg (γ : GeneralLinearOver K N × GeneralLinearOver K N) (y) : rx e (X.mvMat γ y) = X.mvMat (rg e γ.1, rg e γ.2) (rx e y) := by
  have k (g) : (X.emb (rg e g)).val = (X.emb g).val.submatrix e e := rfl
  simp only [Side.mvMat, rx_eq_submatrix, ← map_inv, k, submatrix_mul_equiv]

theorem semiconj_rx_symm_mvMat (γ : GeneralLinearOver K N × GeneralLinearOver K N) : Semiconj (rx e).symm (X.mvMat (rg e γ.1, rg e γ.2)) (X.mvMat γ) := fun y => (rx e).injective (by simp [rx_mvMat_eq_mvMat_rg])

theorem exists_perm (e : Fin N ≃ Fin N) : ∃ w : GeneralLinearOver K N, (∀ g, rg e g = w * (g * w⁻¹)) ∧ rs e = CoordSubspace.move w ∧ ⇑(rx e) = X.mvMat (w, w) := by
  let w (e : Fin N ≃ Fin N) : GeneralLinearOver K N := ⟨e.toPEquiv.toMatrix, e.symm.toPEquiv.toMatrix, by simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans],
    by simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]⟩
  have i (e) : (w e)⁻¹ = w e.symm := rfl
  have v (e) : (w e).val = e.toPEquiv.toMatrix := rfl
  have k (e) : (X.emb (w e)).val = e.toPEquiv.toMatrix := Lc.mat_ext fun u => by
    rw [Lc.map_emb, i, v, v, Equiv.toPEquiv_symm, PEquiv.toMatrix_symm, transpose_transpose, ite_self, PEquiv.map_toMatrix, PEquiv.map_toMatrix]
  refine ⟨w e, fun g => Units.ext ?_, DFunLike.ext _ _ fun F => congrArg (Submodule.map · F) (LinearMap.ext fun x => (PEquiv.toMatrix_toPEquiv_mulVec e x).symm), funext fun y => ?_⟩ <;>
    simp only [Side.mvMat, ← map_inv, i, k, Units.val_mul, v, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] <;> rfl

theorem stable_reindex_symm {F : CoordSubspace K N × CoordSubspace K N} {y} (h : X.Stable S (rs e F.1, rs e F.2) y) : X.Stable S F ((rx e).symm y) := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  obtain ⟨w, -, a, b⟩ := exists_perm X e
  obtain ⟨y, rfl⟩ := (rx e).surjective y
  rw [Homeomorph.symm_apply_apply]
  have := Tr.stable_move X (w, w)⁻¹ _ _ h
  simpa only [a, b, ← Tr.mvMat_mul, inv_mul_cancel, Tr.mvMat_one, Prod.fst_inv, Prod.snd_inv, Tr.move_inv] using this

theorem isExact_sub_pull_reindex [NeZero N] [NeZero N'] (c : ∀ N, [NeZero N] → Ker N N K R) (h : (zetaSite N X S χ).IsCocycle (dimX K N) (c N)) :
    (zetaSite N X S χ).IsExact (c N - Kron.AffineCocycles.pull (rv e) (rx e).symm (c N')) := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
  obtain ⟨w, g, a, b⟩ := exists_perm X e
  let f (v : Kx N' N' K) : Kx N' N' K := { v with g := v.g * (w, w)⁻¹ }
  have := exact_two (S := zetaSite N' X S χ) (cond · id f) h exact_refl (fun _ => trivial) rfl
    (fun s r le y m F sh => m F (List.forall_mem_map.2 fun v k => by cases v.2 <;> exact sh v.1 (le v k)))
    (Set.forall_mem_range.2 fun γ => ⟨_, ⟨γ, rfl⟩, Bool.forall_bool.2 ⟨fun v => Vx.ext (mul_assoc γ v.g _) rfl, fun _ => rfl⟩⟩)
  refine this.imp fun k => And.imp_right fun E s U al t => .trans ?_ (E s U al t)
  simp only [Pi.sub_apply, cond_true, cond_false, List.map_id, ← h.sym _ ⟨(w, w), rfl⟩ (s.map f) U trivial t, Side.orientationGenerator, div_self', map_one, Units.val_one, one_mul,
    Kron.AffineCocycles.pull, Homeomorph.preimage_symm, b, rv, a, funext g, List.map_map]
  rfl
end

variable (e : Fin (a + a') ≃ Fin (n + n')) (j : Fin n × Fin n' ≃ Fin a × Fin a') (l : LeviMatrix₃ n n' K →L[Af K] LeviMatrix₃ a a' K) (b : Bool)

def tau : Matrix (Fin a) (Fin a') B ≃ₗ[B] Fin n × Fin n' → B := mat.symm.trans (.funCongrLeft B B j)
@[simp] theorem tau_apply (z : Matrix (Fin a) (Fin a') B) (i) : tau j z i = z (j i).1 (j i).2 := rfl

theorem emb_tau : Topology.IsClosedEmbedding (tau (B := Af K) j) := LeftInverse.isClosedEmbedding (tau j).symm_apply_apply
  (continuous_matrix fun r c => continuous_apply (j.symm (r, c))) (continuous_pi fun i => continuous_id.matrix_elem (j i).1 (j i).2)

include X in
theorem exists_torus : ∃ t, IsTorus (K := K) t ∧ ∀ (V R : Type) [CommRing R] (c : List V → R) (v : _ → V),
    (kuhn c fun I => v (∑ i ∈ I, t i)) = cube c fun I : Set (Dir K a a') => v (tau j (∑ d with d ∈ I, KernelFaceDefs.dir d)) := by
  have := X.totallyComplex
  have E : Fintype.card (Dir K a a') = 2 * (deg K * (n * n')) := by rw [KernelFaces.card_dir, mul_assoc, show n * n' = a * a' by simpa using Fintype.card_congr j]
  unfold IsTorus
  generalize 2 * (deg K * (n * n')) = g at E
  subst E
  refine ⟨(fun d => tau j (KernelFaceDefs.dir d)) ∘ (Fintype.equivFin (Dir K a a')).symm, fun w => ?_, fun V R _ c v => congrArg (kuhn c) (funext fun I => congrArg v ?_)⟩
  · have k (i x) : tau j (KernelFaceDefs.dir (((j i).1, (j i).2, x) : Dir K a a')) = Pi.single i (NumberField.integralBasis K x) := by
      ext; simp [KernelFaceDefs.dir, single_apply, Pi.single_apply, ← Prod.ext_iff, eq_comm]
    have : (Set.range fun d : Dir K a a' => tau j (KernelFaceDefs.dir d)) = ⋃ i, LinearMap.single ℤ (fun _ => K) i '' .range (NumberField.integralBasis K) := by
      rw [← EquivLike.range_comp _ ((j.prodCongr (.refl _)).trans (.prodAssoc ..))]; ext; simp [k, -EquivLike.range_comp]
    simp only [EquivLike.range_comp, this, Submodule.span_iUnion, Submodule.span_image, Submodule.iSup_map_single, Submodule.mem_pi, Set.mem_univ, true_imp_iff,
      NumberField.mem_span_integralBasis]
    exact forall_congr' fun _ => (IsIntegralClosure.isIntegral_iff (R := ℤ) (A := NumberField.RingOfIntegers K)).symm
  · rw [map_sum]; exact (Finset.sum_equiv (Fintype.equivFin _) (fun x => (@Finset.mem_filter _ _ (_) _ x).trans (by simp)) (by simp)).symm

structure Fits : Prop where
  one : l 1 = 1
  std : rs e (endSub n n' K b) = KernelFaceDefs.std K a a'
  block : ∀ y z, rx e (blockMat X b y (tau j z)) = KernelFaceDefs.blockMat X (l y) z
  rad : ∀ z : Matrix _ _ K, rg e (rad b (tau j z)) = Op.rad z
  levi : ∃ f : LeviGroup n n' K → LeviGroup a a' K, (∀ g, rg e (levi g) = levi (f g)) ∧ ∀ g h,
    (∀ y, l (X.mvMat (g.1, h.1) y.1, X.mvMat (g.2, h.2) y.2) = (X.mvMat ((f g).1, (f h).1) (l y).1, X.mvMat ((f g).2, (f h).2) (l y).2)) ∧
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R], X.orientationGenerator R (X.emb g.1) (X.emb h.1) * X.orientationGenerator R (X.emb g.2) (X.emb h.2) =
      X.orientationGenerator R (X.emb (f g).1) (X.emb (f h).1) * X.orientationGenerator R (X.emb (f g).2) (X.emb (f h).2)

def tr (T : List (GeneralLinearOver K (a + a') × GeneralLinearOver K (a + a')) → LeviMatrix₃ a a' K → Set (KernelFaceDefs.Rad K a a') → R) (s : List (GeneralLinearOver K (n + n') × GeneralLinearOver K (n + n'))) (y : LeviMatrix₃ n n' K) (V : Set (Fin n × Fin n' → Af K)) : R :=
  T (s.map (Prod.map (rg e) (rg e))) (l y) (tau j ⁻¹' V)

namespace Fits
variable {X e j l b} (h : Fits X e j l b) {T : List (GeneralLinearOver K (a + a') × GeneralLinearOver K (a + a')) → LeviMatrix₃ a a' K → Set (KernelFaceDefs.Rad K a a') → R}
include h

theorem mem {γ} (m : γ ∈ par (endSub n n' K b)) : rg e γ ∈ par (KernelFaceDefs.std K a a') := by
  rw [← h.std]; exact (rs_move_eq_move_rg e γ _).symm.trans (congrArg (rs e) m)

theorem along (s U) : alongRad X b (tr e j l T) s U = fun y => KernelFaceDefs.alongRad X T (s.map (Prod.map (rg e) (rg e))) ((rx e).symm ⁻¹' U) (l y) :=
  funext fun y => congrArg (T _ _) (Set.ext fun z => by simp [← h.block])

theorem trace (k : KernelFaceDefs.IsRadTrace X T) {t} (per : ∀ (V R : Type) [CommRing R] (c : List V → R) (v : _ → V),
    (kuhn (n := 2 * (deg K * (n * n'))) c fun I => v (∑ i ∈ I, t i)) = cube c fun I : Set (Dir K a a') => v (tau j (∑ d with d ∈ I, KernelFaceDefs.dir d))) : IsRadTrace X b t (tr e j l T) where
  deg s ne := by
    ext; rw [tr, k.deg _ (by rwa [List.length_map, mul_assoc, show a * a' = n * n' by simpa using Fintype.card_congr j.symm])]; rfl
  dist _ _ := ArtinAllFields.Bd.Loc.dist_pre (emb_tau j) (k.dist _ _)
  smooth _ _ t := (k.smooth _ _ (test_pre (emb_tau j) t)).comp_continuous l.continuous
  closed s y _ t := (ArtinSoluble.Z.K.cob_map _ (T · (l y) _) s).symm.trans (k.closed _ _ _ (test_pre (emb_tau j) t))
  tame s y V z t w := by
    rw [tr, tr, map_smul, ← k.tame _ (l y) _ ((tau j).symm z) (test_pre (emb_tau j) t) (by rw [← map_smul, w, map_zero])]
    congr 1; ext; simp
  eqv γ m δ m' s y U t := by
    obtain ⟨f, A, B⟩ := h.levi
    have P {γ} (m : γ ∈ par (endSub n n' K b)) : (KernelFaceDefs.parts (rg e γ)).2 = f (split b γ).2 := by
      obtain ⟨w, g, rfl⟩ := (Sh.Face.mem_par_end b).1 m
      obtain ⟨w, rfl⟩ := (tau j).surjective w
      rw [map_mul, h.rad, A, KernelFaces.parts_eq, Sh.Face.split_eq]
    have := k.eqv _ (h.mem m) _ (h.mem m') (s.map (Prod.map (rg e) (rg e))) (l y) _ (test_pre (rx e).symm.isClosedEmbedding t)
    simp only [P m, P m', ori_emb_rg_eq] at this
    simp only [h.along]
    rw [(B _ _).1, (B _ _).2, ← this, Homeomorph.preimage_symm, Semiconj.set_image (rx_mvMat_eq_mvMat_rg X e _) U, List.map_map, List.map_map]
    congr 3; exact funext fun x => Prod.ext (map_mul (rg e) γ x.1) (map_mul (rg e) δ x.2)
  period := by
    rw [per _ R _ (Sh.Face.rad b ·, 1), ← k.period]
    refine (KernelFaces.cube_map _ (T · (l 1) _) _).trans ?_
    simp only [Prod.map, h.rad, map_one, h.one]
    have k (P : Af K → Prop) : tau j ⁻¹' {z | ∀ i, P (z i)} = {z | ∀ r c, P (z r c)} :=
      Set.ext fun z => (j.forall_congr_right (q := fun i : Fin a × Fin a' => P (z i.1 i.2))).trans Prod.forall
    rw [k (· ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K)]

theorem mor : Kron.AffineCocycles.Mor (parSite n n' X S b χ) (KernelFaceDefs.parSite a a' X S χ) (rv e) (rx e).symm where
  homeo := (rx e).symm.isHomeomorph
  dom y k v m := det_submatrix_equiv_self e.symm y ▸ k v m
  allowed k := List.forall_mem_map.2 fun v m => ⟨_, k v m, Prod.ext h.std h.std⟩
  supp _ _ y k F sh := stable_reindex_symm X e (k _ (List.forall_mem_map.2 fun v m => ⟨F, sh v m, rfl⟩))
  sym := by
    rintro _ ⟨γ, m, rfl⟩
    exact ⟨_, ⟨(rg e γ.1, rg e γ.2), ⟨h.mem m.1, h.mem m.2⟩, rfl⟩, by simp only [ori_emb_rg_eq, det_reindexGL], semiconj_rx_symm_mvMat X e γ, fun v =>
      Vx.ext (Prod.ext (map_mul (rg e) γ.1 v.g.1) (map_mul (rg e) γ.2 v.g.2)) (Set.image_comm (s := v.fl) fun F => Prod.ext (rs_move_eq_move_rg e γ.1 F.1) (rs_move_eq_move_rg e γ.2 F.2))⟩

theorem exact [NeZero n] [NeZero a] (c : ∀ N, [NeZero N] → Ker N N K R) (k : (zetaSite _ X S χ).IsCocycle (dimX K (n + n')) (c (n + n'))) {π} {cL : LeviKernel n n' K R} {cL' : LeviKernel a a' K R}
    (ex : (KernelFaceDefs.parSite a a' X S χ).IsExact (c _ - KernelFaces.cupIntegral (2 * (deg K * a * a')) π cL' fun s => KernelFaceDefs.alongRad X T (s.map Vx.g)))
    (E : ∀ s : List (Kx _ _ K), cL' (s.map (π ∘ rv e)) = fun U => cL (s.map (leviKernelPair b)) (l ⁻¹' U)) : (parSite n n' X S b χ).IsExact (c _ - inflKer X b (tr e j l T) cL) := by
  obtain ⟨f, co, A⟩ := isExact_sub_pull_reindex X e c k
  refine exact_trans ⟨f, ⟨co.nil, fun s _ => co.dist s trivial, fun s U _ => co.supp s U trivial, fun g m s U _ => co.sym g (Set.image_subset_range _ _ m) s U trivial⟩,
    fun s U _ => A s U trivial⟩ ?_
  convert ArtinAllFields.Bd.Loc.exact_pull h.mor ex using 1
  ext s U
  simp only [Pi.sub_apply, Kron.AffineCocycles.pull, inflKer, KernelFaces.cupIntegral, cup, h.along, List.length_map, ← List.map_take, ← List.map_drop, List.map_map, E, mul_assoc,
    show a * a' = n * n' by simpa using Fintype.card_congr j.symm]
  rfl
end Fits

open scoped KernelFaces

theorem blockMat_eq (y : LeviMatrix₃ n n' K) (z) : blockMat X b y z = blk (fromBlocks y.1 (idem (cond b X.Pᶜ X.P) • mat z) (idem (cond b X.P X.Pᶜ) • (mat z)ᵀ) y.2) := by
  rw [blockMat, ← tri_one]; cases b <;> blockwise <;> simp [radMat, blk, -tri_one]

theorem std_true : endSub n n' K true = KernelFaceDefs.std K n n' := Submodule.ext fun _ => Sh.Face.mem_endSub true

theorem fits_true : Fits X (.refl (Fin (n + n'))) (.refl _) (.id _ _) true :=
  ⟨rfl, (Submodule.map_id _).trans std_true, fun y z => by rw [blockMat_eq]; blockwise <;> simp [rx_eq_submatrix, KernelFaceDefs.blockMat, blk], fun _ => rfl, id, fun _ => rfl,
    fun _ _ => ⟨fun _ => rfl, fun _ _ _ => rfl⟩⟩

theorem rg_finAddFlip_levi_eq_levi_swap (g : LeviGroup n n' K) : rg finAddFlip (levi g) = levi g.swap := Units.ext (by blockwise <;> simp [val_reindexGL, KernelFaces.val_levi])

theorem fits_false : Fits X finAddFlip (.prodComm (Fin n) (Fin n')) (ContinuousLinearEquiv.prodComm (Af K) _ _).toContinuousLinearMap false := by
  refine ⟨rfl, Submodule.ext fun x => (Submodule.mem_map_equiv (e := .funCongrLeft K K finAddFlip) _).trans ((Sh.Face.mem_endSub false).trans (Eq.congr_left ?_)),
    fun y z => by rw [blockMat_eq]; blockwise <;> simp [rx_eq_submatrix, KernelFaceDefs.blockMat, blk],
    fun _ => Units.ext (by blockwise <;> simp [val_reindexGL, KernelFaces.val_rad, Sh.Face.rad, radMat, blk]), Prod.swap, rg_finAddFlip_levi_eq_levi_swap, fun _ _ => ⟨fun _ => rfl, fun _ _ _ => mul_comm ..⟩⟩
  exact funext fun i => congrArg x (finAddFlip.symm_apply_eq.2 (finAddFlip_apply_natAdd i n').symm)

end ArtinAllFields.EF.Op.Bd.KernelReindex
