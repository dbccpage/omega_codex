import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Satake
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Levi
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.BigCell
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.AdelicOperators
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx Lc
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {b : Bool} {E E' : Set Bool} {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)}
  {v : Pl K} {tr : List (GeneralLinearOver K (n + n')) → Set (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)) → R}
open HeckeOperators HeckeOperators.Dvr
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem)

variable (R v) in
def hp₂ (i j : ℕ) : Module.End R (GA K n × GA K n' → W) :=
  (((-1) ^ j * Ideal.absNorm v.asIdeal ^ j.choose 2) * ((-1) ^ i * Ideal.absNorm v.asIdeal ^ i.choose 2) : R) •
    ∑ Z ∈ gr (completionValuationRing v).k n i, ∑ Y ∈ gr (completionValuationRing v).k n' j, LinearMap.funLeft R W (· * (put v (rep Z), put v (rep Y)))
theorem hp₂_apply (i j) (h : GA K n × GA K n' → W) (m) : hp₂ R v i j h m =
    (((-1) ^ j * Ideal.absNorm v.asIdeal ^ j.choose 2) * ((-1) ^ i * Ideal.absNorm v.asIdeal ^ i.choose 2) : R) •
      ∑ Z ∈ gr (completionValuationRing v).k n i, ∑ Y ∈ gr (completionValuationRing v).k n' j, h (m * (put v (rep Z), put v (rep Y))) := by simp [hp₂]

theorem cell_levi (w) (m : GA K n × GA K n') (g t) : cell X b w (m * (put v g, put v t)) = cell X b w m * put v (levi (g, t)) := by
  rw [cell, cell, map_mul, mul_assoc]
  refine congrArg _ (congrArg _ ?_)
  apply ext_at v <;> simp +contextual [Prod.mk_one_one]

variable (lev : IsLev p S) (hv : v ∉ S)
include lev hv

theorem cell_rad (m : GA K n × GA K n') (x) : ∃ y : supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b), idem (wild p K) • y = 0 ∧
    ∀ w, cell X b w m * put v (rad b x) = cell X b (y.1 + w) m := by
  choose y y1 y0 using fun i => exists_update v 0 (((ad b (evG v m.1, evG v m.2)).val *ᵥ x) i)
  have nP := notMem_P X lev hv
  have e (T) : idem T • y = if v ∈ T then y else 0 := funext fun i => ev_ext fun w => by
    rcases eq_or_ne w v with rfl | n <;> split_ifs with h
    iterate 2 simp [ev_idem, h]
    iterate 2 simp [y0 i w n]
  refine ⟨⟨y, y, (e _).trans (if_pos (by cases b <;> simp [Side.cellPlaces, hv, nP]))⟩, Subtype.ext ((e _).trans (if_neg fun h => hv (lev.wild h))), fun w => ?_⟩
  rw [cell, cell, add_comm _ w, rad_add, map_mul, mul_assoc, mul_assoc]
  refine congrArg _ (ext_at v ?_ fun w n => ?_)
  · simp [nP, levi_rad, Function.comp_def, y1]
  · simp [n, show ev w ∘ y = 0 from funext fun i => (y0 i w n).trans (map_zero _)]

theorem cellWeight_mul_eq_absNorm_pow_mul (m : GA K n × GA K n') {i j Z Y} (hZ : Z ∈ gr (completionValuationRing v).k n i) (hY : Y ∈ gr (completionValuationRing v).k n' j) :
    (Ideal.absNorm v.asIdeal : R) ^ (n' * i) * cellWt R X S b (m * (put v (rep Z), put v (rep Y))) =
      (Ideal.absNorm v.asIdeal : R) ^ (if b then j * n else n' * i) * cellWt R X S b m := by
  have e {N i Z} (h : Z ∈ gr (completionValuationRing v).k N i) :
      (eps p (if b then X.P ∪ Sᶜ else X.P) R (X.cls (put v (rep Z))) : R) = if b then (Ideal.absNorm v.asIdeal : R) ^ i else 1 := by
    cases b
    · simp [eps, ← cls_part, part_singleAt₂, notMem_P X lev hv]
    refine left_inv_eq_right_inv (char_cls_put_mul_unif_pow_eq_one X lev hv (fun u => eps_unit _ _ lev.wild) (v_rep h)) ?_
    simp only [if_true]
    rw [← mul_pow, eps_unif (X.P ∪ Sᶜ) (fun h => hv (lev.wild h)) (.inr hv), one_pow]
  have a := e hZ
  have c := e hY
  simp only [cellWt_apply, Prod.fst_mul, Prod.snd_mul, map_mul, map_div, map_pow]
  generalize eps p (if b then X.P ∪ Sᶜ else X.P) R = ε at a c
  have d := (congrArg (· ^ n') (ε (X.cls (put v (rep Z)))).mul_inv).trans (one_pow _)
  simp only [div_eq_mul_inv, ← inv_pow, mul_inv, Units.val_mul, Units.val_pow_eq_pow_val, c]
  refine .trans ?_ ((congrArg (· * _) d).trans (one_mul _))
  rw [a]; cases b <;> simp only [Bool.false_eq_true, if_true, if_false] <;> ring

theorem endCap_hecke (T : IsCellTrace X S b tr) {f : GA K (n + n') → W} (hf : Sph v f) (s) (m : GA K n × GA K n')
    (sch : ∀ g t, IsSch .univ fun w : supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) => f (cell X b w.1 (m * (put v g, put v t)))) (i) :
    endCap X S b tr s (heckeP v i f) m = ∑ j ∈ Finset.range (i + 1), (Ideal.absNorm v.asIdeal : R) ^ (n' * j) • hp₂ R v j (i - j) (endCap X S b tr s f) m := by
  have d : Kron.IsDist .univ (tr (s.map Vx.g)) := T.cocycle.dist _ trivial
  obtain ⟨F, hF⟩ : ∃ F : GL (Fin (n + n')) (v.adicCompletion K) → supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) → W, ∀ g w, f (cell X b w.1 m * put v g) = F g w :=
    ⟨_, fun _ _ => rfl⟩
  replace sch (g t) : IsSch .univ (F (levi (g, t))) := by simpa only [cell_levi, hF] using sch g t
  have FK : ∀ u ∈ (completionValuationRing v).K _, ∀ g, F (g * u) = F g := fun u k g => funext fun w => by rw [← hF, ← hF, map_mul, ← mul_assoc, hf u k]
  have FU (x g) (h : IsSch .univ (F g)) : IsSch .univ (F (rad b x * g)) ∧ integ (tr (s.map Vx.g)) (F (rad b x * g)) = integ (tr (s.map Vx.g)) (F g) := by
    obtain ⟨y, z, e⟩ := cell_rad (X := X) (b := b) lev hv m x
    rw [show F (rad b x * g) = fun w => F g (y + w) from funext fun w => by rw [← hF, ← hF, map_mul, ← mul_assoc, e]; rfl]
    have k : IsSch .univ fun w => F g (y + w) := h.precomp (Homeomorph.addLeft y).isClosedEmbedding
    exact ⟨k, (integ_congr k fun U t _ => (T.tame _ U y t z).symm).trans (integ_image (add_left_surjective y) _ _)⟩
  obtain ⟨t, dec, sum⟩ := satake n n' (completionValuationRing v) b W
  have all (Z) : IsSch .univ (F (rep Z)) ∧ integ (tr (s.map Vx.g)) (F (rep Z)) = integ (tr (s.map Vx.g)) (F (levi (rep (t Z).1, rep (t Z).2))) := by
    obtain ⟨w, u, hu, e⟩ := dec Z
    rw [e, FK u hu]; exact FU _ _ (sch _ _)
  rw [hf.heckeP R]
  simp only [hp₂_apply, endCap, hp_apply, cell_levi, hF]
  rw [integ_smul d (.sum fun Z _ => (all Z).1), integ_sum d fun Z _ => (all Z).1, Finset.sum_congr rfl fun Z _ => (all Z).2,
    sum fun G => integ (tr (s.map Vx.g)) (F (levi (rep G.1, rep G.2)))]
  simp only [Finset.smul_sum, ← Nat.cast_smul_eq_nsmul R, smul_smul, card_residueField_completionValuationRing, Nat.cast_pow]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun Z hZ => Finset.sum_congr rfl fun Y hY => congrArg (fun r : R => r • _) ?_
  rw [mul_left_comm (_ ^ (n' * j)), cellWeight_mul_eq_absNorm_pow_mul lev hv m hZ hY]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hj)
  rw [Nat.add_sub_cancel_left] at hY ⊢
  have c (l : ℕ) : (j + l).choose 2 = j.choose 2 + l.choose 2 + j * l := by
    induction l with
    | zero => simp
    | succ l ih => rw [← add_assoc, Nat.choose_succ_succ' _ 1, Nat.choose_succ_succ' _ 1, ih, Nat.choose_one_right, Nat.choose_one_right]; ring
  have e : (if b then l * n else n' * j) = j * l + if b then l * (n - j) else j * (n' - l) := by split_ifs <;> zify [le_of_gr hZ, le_of_gr hY] <;> ring
  rw [c, e]; ring

variable {W₁ W₂ : Type} [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] {μ : W₁ →ₗ[R] W₂ →ₗ[R] W}
  {π₁ : Submodule R (GA K n → W₁)} {π₂ : Submodule R (GA K n' → W₂)}

theorem alexanderWhitney_hecke (k : IsProd p S σ μ π₁ π₂) {A} (hA : IsAlexanderWhitney X S σ μ π₁ π₂ A) (r i j) : ∀ h ∈ lcoef p S σ,
    hp₂ R v i j h ∈ lcoef p S σ ∧ A (Sys.of _ r (hp₂ R v i j h)) = TensorProduct.map (hecke v i _) (hecke v j _) (A (Sys.of _ r h)) := by
  refine k.induct (fun f hf g hg => ?_) fun f hf g hg a c => by simp only [map_add, add_mem a.1 c.1, of_add hf hg, of_add a.1 c.1, a.2, c.2, and_self]
  have hf' := heckeP_mem (i := i) lev hv hf
  have hg' := heckeP_mem (i := j) lev hv hg
  rw [show hp₂ R v i j (box μ f g) = box μ (heckeP v i f) (heckeP v j g) by
    ext a
    rw [(sph_of lev hv hf.2.1).heckeP R, (sph_of lev hv hg.2.1).heckeP R, hp₂_apply, box_apply, hp_apply, hp_apply, LinearMap.map_smul, LinearMap.map_smul₂,
      smul_smul, LinearMap.map_sum₂]
    simp only [map_sum]; rfl]
  refine ⟨k.mem hf' hg', ?_⟩
  rw [hA r f hf g hg, hA r _ hf' _ hg', map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : X.IsSupp S ∅ := fun _ h => h.elim
  rw [TensorProduct.map_tmul, hecke, hecke, (isMap_sys X lev hv e i).map_of hf, (isMap_sys X lev hv e j).map_of hg, List.map_id, List.map_id]

theorem alexanderWhitney_endCap (k : IsProd p S σ μ π₁ π₂) (T : IsCellTrace X S b tr) {A} (hA : IsAlexanderWhitney X S σ μ π₁ π₂ A) {f : GA K (n + n') → W} (hf : Sph v f) {r s i}
    (sch : ∀ m, IsSch .univ fun w : supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) => f (cell X b w.1 m)) (m : endCap X S b tr s f ∈ lcoef p S σ) :
    A (Sys.of _ r (endCap X S b tr s (heckeP v i f))) =
      (∑ j ∈ Finset.range (i + 1), (Ideal.absNorm v.asIdeal : R) ^ (n' * j) • TensorProduct.map (hecke v j _) (hecke v (i - j) _))
        (A (Sys.of _ r (endCap X S b tr s f))) := by
  have L := (leviSys X S σ).isCo_of.lin r
  have H (j) := alexanderWhitney_hecke lev hv k hA r j (i - j) _ m
  obtain ⟨x, hx⟩ : ∃ x : (leviSys X S σ).sub r,
    x = ∑ j ∈ Finset.range (i + 1), (Ideal.absNorm v.asIdeal : R) ^ (n' * j) • ⟨_, Submodule.mem_sup_left (H j).1⟩ := ⟨_, rfl⟩
  have e : endCap X S b tr s (heckeP v i f) = x.1 := funext fun a => by
    rw [hx, endCap_hecke lev hv T hf s a fun g t => sch _, Submodule.coe_sum, Finset.sum_apply]; rfl
  rw [e, show Sys.of _ r x.1 = L.lm x from rfl, hx]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← (H _).2]
  rfl

end ArtinAllFields.EF.Sh.Face
