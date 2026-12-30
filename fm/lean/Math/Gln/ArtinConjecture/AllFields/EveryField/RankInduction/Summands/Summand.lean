import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Traces
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Summands₂
open ArtinSoluble Gal Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n c k c' k' : ℕ} {R R' Φ : Type} [CommRing R] [CommRing R']
  [FunLike Φ R R'] [RingHomClass Φ R R'] (f : Φ) {t : Fin n → R} {P : Sol F n R}

theorem val_map (g : El n R) (a : ElementCoordinate n) : a.val (g.map f) = f (a.val g) := by cases a <;> simp [ElementCoordinate.val, Matrix.one_apply]
theorem val_of (x : ElementCoordinate n → R) (a : ElementCoordinate n) : a.val (ElementCoordinate.of x) = x a := by cases a <;> simp [ElementCoordinate.val, ElementCoordinate.of]
theorem of_val (g : El n R) : ElementCoordinate.of (fun a => a.val g) = g := by ext <;> simp [ElementCoordinate.val, ElementCoordinate.of]
theorem co_map (P : Sol F n R) (a) : (P.map f).co a = f (P.co a) := by
  rcases a with ((_ | _) | _ | _) | _ | _ | _ <;> simp [Sol.co, Loc.co, Par.co, val_map]
theorem co_of (x : SCo F n → R) (a) : (Sol.of x).co a = x a := by
  rcases a with ((_ | _) | _ | _) | _ | _ | _ <;> simp [Sol.co, Loc.co, Par.co, Sol.of, Loc.of, Par.of, val_of]
theorem of_co (P : Sol F n R) : Sol.of P.co = P := by simp [Sol.co, Loc.co, Par.co, Sol.of, Loc.of, Par.of, of_val]

theorem sub_map [l : IsLocalHom f] (P : Sol F n R) : (P.sub c k).map f = (P.map f).sub c k := by
  suffices ∀ f : R →+* R', IsLocalHom f → (P.sub c k).map f = (P.map f).sub c k from this f ⟨l.1⟩
  intro f _
  refine Sol.ext rfl rfl (map_blockParameter f _) (funext₂ fun _ _ => map_submatrixElement f _) (funext fun _ => map_submatrixElement f _) (funext₂ fun v i => ?_)
    (funext fun _ => map_submatrixElement f _)
  simp only [Sol.map, Sol.sub, Loc.map, Function.comp_apply]
  rw [← coeff_map, map_modByMonic _ (Matrix.charpoly_monic _), map_poly, ← Matrix.charpoly_map, Matrix.map_sub _ (map_sub f), map_toMat,
    map_blockParameter, Matrix.map_one _ f.map_zero f.map_one, ← map_submatrixElement, El.map_y]

theorem sub_mem [IsLocalRing R] (m : ∀ a, P.co a ∈ maximalIdeal R) (h : c + k ≤ n) (a) : (P.sub c k).co a ∈ maximalIdeal R := by
  simp only [← residue_eq_zero_iff, ← co_map] at m ⊢
  have o (n) : ElementCoordinate.of (fun _ : ElementCoordinate n => (0 : ResidueField R)) = 1 := by ext <;> simp [ElementCoordinate.of]
  have v (a : ElementCoordinate k) : a.val (1 : El k (ResidueField R)) = 0 := by rw [← o, val_of]
  rw [sub_map, ← of_co (P.map _), funext m]
  rcases a with ((_ | _) | _ | _) | _ | _ | _ <;>
    simp [Sol.co, Loc.co, Par.co, Sol.of, Loc.of, Par.of, Sol.sub, Loc.sub, Par.sub, o, submatrixElement_one h, v, blockParameter_eq h, poly]

theorem isUnit_mn [IsLocalRing R] {g : El n R} (m : ∀ a : ElementCoordinate n, a.val g ∈ maximalIdeal R) {j} : IsUnit (mn t j g.y) := by
  simp only [← residue_eq_zero_iff, ← val_map] at m
  refine .of_map (residue R) _ ?_
  rw [map_orderMinor, show g.y.map (residue R) = 1 from sub_eq_zero.1 (Matrix.ext fun i k => m (.y i k)), orderMinor_one]
  exact isUnit_one

theorem isHom_sub [IsLocalRing R] {G : Type} [Group G] [TopologicalSpace G] {x : G → El n R} (H : IsHom t x)
    (m : ∀ g (a : ElementCoordinate n), a.val (x g) ∈ maximalIdeal R) (h : c + k ≤ n) (z : Ends c k t) : IsHom (blockParameter₂ c k t) fun g => submatrixElement c k t (x g) := by
  have y (i l) : IsCont R fun g => (x g).y i l := ((H.cont (.y i l)).add (.const ((1 : Mat n R) i l))).congr fun _ => sub_add_cancel ..
  refine ⟨by rw [H.one, submatrixElement_one h], fun a b => by rw [H.mul, z.submatrixElement_mul h (isUnit_mn (m a)) (isUnit_mn (m b))], ?_⟩
  rintro (⟨i, l⟩ | j)
  · exact (y _ _).sub (.const _)
  simp only [ElementCoordinate.val, submatrixElement_e, blockParameter_eq h]
  have : IsCont R fun g => mn t (c + k) (x g).y := IsCont.det fun i l => (IsCont.const (wt t i l)).mul (y i l)
  refine (H.cont (.e _)).mul (isCont_self_iff.2 fun e g => (isCont_self_iff.1 this e g).mono fun g' a => ?_)
  rw [Ring.inverse_sub_inverse (iff_of_true (isUnit_mn (m _)) (isUnit_mn (m _)))]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (sub_mem_comm_iff.1 a))

theorem isSol_sub [IsLocalRing R] (s : IsSol S P) (m : ∀ a, P.co a ∈ maximalIdeal R) (h : c + k ≤ n) (z : Ends c k P.t) :
    IsSol S (P.sub c k) where
  chr v _ := s.chr v _
  comp v := isHom_sub (s.comp v) (fun g a => m (.loc (.c v g a))) h z
  tors v g a := z.tors h (s.tors v g a)
  rep := isHom_sub s.rep (fun g a => m (.x g a)) h z
  unr g a := (congrArg _ (s.unr g a)).trans (submatrixElement_one h)
  chart v := (congrArg (sm c k) (s.chart v)).trans (z.chart h _ _)
  η_zero v a := by ext; simp [Sol.sub, s.η_zero v a, poly]
  frame v g := by
    have := congrArg (submatrixElement c k P.t) (s.frame v g)
    rwa [z.submatrixElement_mul h (isUnit_mn fun a => m (.x g a)) (isUnit_mn fun a => m (.j v a)),
      z.submatrixElement_mul h (isUnit_mn fun a => m (.j v a)) (isUnit_mn fun a => m (.loc (.c v g a)))] at this

theorem sub_sub (h : c + k ≤ n) (h' : c' + k' ≤ k) (z : Ends c k P.t) (z' : Ends (c + c') k' P.t) : (P.sub c k).sub c' k' = P.sub (c + c') k' := by
  have z'' : Ends c' k' (blockParameter₂ c k P.t) := fun j a => (blockParameter_eq h ..).trans (z' _ (by simp only [ends, Set.mem_setOf_eq, ed_val_eq_add] at a ⊢; omega))
  simp only [Sol.sub, Loc.sub, Par.sub, ← z.submatrixElement_submatrixElement h h', ← blockParameter_blockParameter h', sh_sh h', (mon_charpoly _).poly_mod, Sol.mk.injEq, true_and, and_true, submatrixElement_y]
  ext v i
  rw [modByMonic_eq_of_dvd_sub (Matrix.charpoly_monic _) ((z''.dvd h' _).trans (dvd_modByMonic_sub ..))]

theorem mon_Q (P : Dat F n R) (v) : Mon n (P.Q v) := mon_poly _
theorem Q_map (f : R →+* R') (P : Dat F n R) (v) : (P.map f).Q v = (P.Q v).map f := by simp [Dat.Q, map_poly, Dat.map]
theorem η_map (f : R →+* R') (P : Dat F n R) (v) : poly ((P.map f).η v) = (poly (P.η v)).map f := (map_poly ..).symm
theorem Q_dat (P : Sol F n R) (v) : P.dat.Q v = (P.mat (frob v.1) - 1).charpoly := (mon_charpoly _).eq_poly
theorem tr_tame (P : Dat F n R) (v a b) :
    (Mark.tame v a b).tr P = ((derivative (P.Q v) * ((1 + X) ^ (a + 1) * (1 + poly (P.η v)) ^ b)) %ₘ P.Q v).coeff n := by
  simp only [Mark.tr, mul_assoc, (mon_Q P v).trace]
theorem map_tr (P : Dat F n R) (μ : Mark F) : f (μ.tr P) = μ.tr (P.map f) := by
  suffices ∀ f : R →+* R', f (μ.tr P) = μ.tr (P.map f) from this f
  intro f
  cases μ
  · rw [tr_tame, tr_tame, ← coeff_map, map_modByMonic _ (mon_Q ..).monic, Q_map, η_map]; simp
  · simp [Mark.tr]

section
variable (C : Cut n)
theorem cut_le : C.c + C.k ≤ n := by obtain ⟨_, _, _ | _, _⟩ := C <;> simp [Cut.c] <;> omega
theorem cut_le' : C.c' + C.k' ≤ n := by obtain ⟨_, _, _ | _, _⟩ := C <;> simp [Cut.c'] <;> omega
theorem eqn_map {P : Dat F n R} {A B r} (h : C.Eqn P A B r) : C.Eqn (P.map f) (A.map f) (B.map f) (f r) := by
  suffices ∀ f : R →+* R', C.Eqn (P.map f) (A.map f) (B.map f) (f r) from this f
  intro f
  cases h with
  | w => rw [map_sub]; exact .w
  | δ v g i => rw [map_sub]; exact .δ v g i
  | δ' v g i => rw [map_sub]; exact .δ' v g i
  | Q v i => simp only [← coeff_map, Polynomial.map_sub, Polynomial.map_mul, ← Q_map]; exact .Q v i
  | η v i => rw [map_sub, ← coeff_map, map_modByMonic _ (mon_Q ..).monic, ← Q_map, ← η_map]; exact .η v i
  | η' v i => rw [map_sub, ← coeff_map, map_modByMonic _ (mon_Q ..).monic, ← Q_map, ← η_map]; exact .η' v i

theorem eqn_lift (f : R →+* R') {P : Dat F n R} {A B : Dat F _ R} {r} (h : C.Eqn (P.map f) (A.map f) (B.map f) r) : ∃ s, C.Eqn P A B s ∧ f s = r := by
  cases h with
  | w => exact ⟨_, .w, map_sub ..⟩
  | δ v g i => exact ⟨_, .δ v g i, map_sub ..⟩
  | δ' v g i => exact ⟨_, .δ' v g i, map_sub ..⟩
  | Q v i => exact ⟨_, .Q v i, by simp only [← coeff_map, Polynomial.map_sub, Polynomial.map_mul, ← Q_map]⟩
  | η v i => exact ⟨_, .η v i, by rw [map_sub, ← coeff_map, map_modByMonic _ (mon_Q ..).monic, ← Q_map, ← η_map]; rfl⟩
  | η' v i => exact ⟨_, .η' v i, by rw [map_sub, ← coeff_map, map_modByMonic _ (mon_Q ..).monic, ← Q_map, ← η_map]; rfl⟩

def withParameterW (P : Sol F n R) (w : R) : Sol F n R := { P with w := w }
theorem eqn_zero (z : ∀ j : Fin n, j.1 = C.edge → P.t j = 0) {w r} (h : C.Eqn P.dat (P.sub C.c C.k).dat (withParameterW (P.sub C.c' C.k') w).dat r) : r = 0 := by
  cases h with
  | w | δ | δ' => exact sub_self _
  | η | η' => rw [Q_dat]; exact sub_self _
  | Q v i =>
    have T : Tri C.edge (toMat P.t (P.x (frob v.1)).y) := fun i l a b => by
      rw [toMat_apply, wt_update P.t (j := ⟨C.edge, by omega⟩) ⟨a, b⟩, z _ rfl, zero_mul, zero_mul]
    rw [sub_eq_zero.2, coeff_zero]
    simp only [Q_dat, Sol.mat, withParameterW, Sol.sub, Loc.sub, submatrixElement_y, toMat_sub (cut_le C), toMat_sub (cut_le' C)]
    obtain ⟨k, k', _ | _, e⟩ := C
    · rw [mul_comm]; exact Tri.charpoly_eq (k := k') (k' := k) T (by omega)
    · exact Tri.charpoly_eq (k := k) T e

theorem sum_sh (e : k + k' + 1 = n) (x : Fin (n + 1) → R) : ∑ i, x i = ∑ i : Fin (k + 1), x (sh 0 i) + ∑ i : Fin (k' + 1), x (sh (k + 1) i) := by
  have := Finset.sum_range_add (fun i => x (Fin.ofNat _ i)) (k + 1) (k' + 1)
  rw [show k + 1 + (k' + 1) = n + 1 by omega] at this
  simpa only [Finset.sum_range, Fin.ofNat_val_eq_self, sh, zero_add] using this

theorem tr_add {P : Dat F n R} {A B} (h : ∀ r, C.Eqn P A B r → r = 0) (μ : Mark F) : μ.tr P = μ.tr A + μ.tr B := by
  cases μ with
  | wild v g =>
    simp only [Mark.tr, ← fun i => sub_eq_zero.1 (h _ (.δ v g i)), ← fun i => sub_eq_zero.1 (h _ (.δ' v g i))]
    obtain ⟨k, k', _ | _, e⟩ := C
    exacts [(sum_sh (k := k') (k' := k) (by omega) _).trans (add_comm ..), sum_sh e _]
  | tame v a b =>
    have q : P.Q v = A.Q v * B.Q v := sub_eq_zero.1 (Polynomial.ext fun i => h _ (.Q v i))
    have key {k} (A : Dat F k R) (e : ∀ i : Fin (k + 1), (poly (P.η v) %ₘ A.Q v).coeff i - A.η v i = 0) :
        (Mark.tame v a b).tr A = ((derivative (A.Q v) * ((1 + X) ^ (a + 1) * (1 + poly (P.η v)) ^ b)) %ₘ A.Q v).coeff k := by
      rw [tr_tame, ← funext fun i => sub_eq_zero.1 (e i), (mon_Q A v).poly_mod]
      congr 2
      refine modByMonic_eq_of_dvd_sub (mon_Q A v).monic (AdjoinRoot.mk_eq_mk.1 ?_)
      simp only [map_mul, map_pow, map_add, AdjoinRoot.mk_eq_mk.2 (dvd_modByMonic_sub _ (A.Q v))]
    rw [key A fun i => h _ (.η v i), key B fun i => h _ (.η' v i), tr_tame, q, (mon_Q A v).trace_mul (mon_Q B v) (q ▸ mon_Q P v) C.sum]
end

theorem spansAt_sub {G : Type} (f : R →+* R') {𝔮 : Ideal R'} [𝔮.IsPrime] {x : G → Mat k R} {y : G → Mat n R'} (h : c + k ≤ n)
    (e : ∀ g i l, f (x g i l) = y g (sh c i) (sh c l)) (s : SpansAt y ⊤ 𝔮) : SpansAt x ⊤ (𝔮.comap f) := by
  let 𝔭 : PrimeSpectrum R := ⟨𝔮.comap f, inferInstance⟩
  let N := Submodule.span R (Set.range x)
  suffices 𝔭 ∉ Module.support R (_ ⧸ N) by
    obtain ⟨u, a, b⟩ := SetLike.not_le_iff_exists.1 (mt Module.mem_support_iff_of_finite.2 this)
    exact ⟨u, b, fun y _ => Submodule.mem_sup_left ((Submodule.Quotient.mk_eq_zero N).1 (Module.mem_annihilator.1 a (N.mkQ y)))⟩
  let φ := Ideal.ResidueField.map 𝔭.1 𝔮 f rfl
  have key (ℓ : Mat k R →ₗ[R] 𝔭.1.ResidueField) (z : ∀ g, ℓ (x g) = 0) (M) : ℓ M = 0 := by
    have ex (M) : ℓ M = ∑ i, ∑ l, M i l • ℓ (Matrix.single i l 1) := by
      simp only [← map_smul, ← map_sum, Matrix.smul_single, smul_eq_mul, mul_one, ← Matrix.matrix_eq_sum_single]
    let L : Mat n R' →ₗ[R'] 𝔮.ResidueField := ∑ i, ∑ l, (Matrix.entryLinearMap R' R' (sh c i) (sh c l)).smulRight (φ (ℓ (Matrix.single i l 1)))
    have le : Submodule.span R' (Set.range y) ⊔ 𝔮 • ⊤ ≤ LinearMap.ker L := by
      refine sup_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ?_)) (Submodule.smul_le.2 fun r a M _ => ?_)
      · simpa [L, φ, Algebra.smul_def, e] using congrArg φ ((ex _).symm.trans (z g))
      · rw [LinearMap.mem_ker, map_smul, Algebra.smul_def, Ideal.algebraMap_residueField_eq_zero.2 a, zero_mul]
    obtain ⟨u, hu, s⟩ := s
    have this (i l) : ℓ (Matrix.single i l 1) = 0 := by
      have := le (s (Matrix.single (sh c i) (sh c l) 1) trivial)
      rw [LinearMap.mem_ker, map_smul, Algebra.smul_def] at this
      have o (a b) : (Matrix.single (sh c i) (sh c l) 1 : Mat n R') (sh c a) (sh c b) = if i = a ∧ l = b then 1 else 0 := by
        simp [Matrix.single_apply, (sh_inj h).eq_iff]
      simpa [L, hu, o, ite_and] using this
    simp [ex M, this]
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton, ← Module.subsingleton_dual_iff 𝔭.1.ResidueField]
  refine subsingleton_of_forall_eq 0 fun ℓ => ?_
  ext M
  exact key (ℓ.restrictScalars R ∘ₗ TensorProduct.mk R _ _ 1 ∘ₗ N.mkQ)
    (fun g => by simp [(Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨g, rfl⟩)]) M

end ArtinAllFields.EF.RankInduction₂.Summands₂
