import Gln.ArtinConjecture.AllFields.PatchedComplexes.TameLevel.SymmetricLaurent
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.BorelIwasawa
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.LocalOperators
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Blocks
import Gln.ArtinConjecture.AllFields.IwahoriLevel.HeckeValues
noncomputable section
open scoped Classical
namespace ArtinAllFields.Tm
open Cx.HeckeOperators Cx.HeckeOperators.Dvr Loc WithZero
variable {F Λ : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F] [CommRing Λ] {N i : ℕ} (D : Dvr F) {b b' k : GL (Fin N) F}

class Fits : Prop where
  le : ∀ x y, ‖x‖ ≤ ‖y‖ ↔ D.v x ≤ D.v y
  tame : IsTame (units F)

abbrev Tri (b : GL (Fin N) F) : Prop := b.val.BlockTriangular id

theorem tri_inv (h : Tri b) : Tri b⁻¹ := by
  have := b.invertible; rw [Tri, Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular h

theorem tri_ne (h : Tri b) (j) : b.val j j ≠ 0 := fun z => by
  have := IwahoriSchwartzHecke.tri_diag h (tri_inv h) j
  rw [b.mul_inv, z] at this; simp at this

def hb (b : GL (Fin N) F) : Multiplicative (Fin N → ℤ) := .ofAdd fun j => log (D.v (b.val j j))

theorem hb_mul_of_tri (h : Tri b) (h' : Tri b') : hb D (b * b') = hb D b * hb D b' := funext fun j =>
  (congrArg (fun x => log (D.v x)) (IwahoriSchwartzHecke.tri_diag h h' j)).trans (by rw [map_mul]; exact log_mul (by simpa using tri_ne h j) (by simpa using tri_ne h' j))

def ht (g : GL (Fin N) F) := hb D ((Cx.BorelIwasawa.iwasawa_loc g).choose⁻¹ * g)

open Polynomial Cx in
theorem satake_all (y : Fin N → Λˣ) (Φ : GL (Fin N) F → Λ) (hK : ∀ u ∈ D.K N, ∀ g, Φ (g * u) = Φ g)
    (hB : ∀ b : GL (Fin N) F, (∀ i j, i < j → b.val i j = 0) → ∀ g, Φ (b * g) = (∏ j, y j ^ log (D.v (b.val j j)) : Λˣ) * Φ g) (c : Λ) (i : ℕ) :
    (-c) ^ i * (Nat.card D.k : Λ) ^ i.choose 2 * ∑ W ∈ gr D.k N i, Φ (rep W) =
      (∏ j : Fin N, (1 - C (c * (Nat.card D.k : Λ) ^ j.rev.1 * y j) * X)).coeff i * Φ 1 := by
  have zero {N} {Φ : GL (Fin N) F → Λ} (hK : ∀ u ∈ D.K N, ∀ g, Φ (g * u) = Φ g) : Φ (rep (D := D) ⊥) = Φ 1 := by
    obtain ⟨u, m, e⟩ := rep_eq (D := D) (N := N) (W := ⊥) (i := 0) (by simp)
    simpa [e, uniformiserDiagonal_zero₃] using hK u m 1
  induction N generalizing c i with
  | zero => cases i <;> simp [zero hK, gr_big, coeff_one]
  | succ n ih =>
  obtain _ | i := i
  · simp [zero hK, coeff_zero_prod]
  replace ih := ih (y ·.castSucc) (fun g => Φ (levi (g, 1)))
    (by rintro _ ⟨u, rfl⟩ g; simpa [Lc.map_levi, ← map_mul] using hK _ ⟨levi (u, 1), rfl⟩ (levi (g, 1)))
    (fun b h g => by
      have := hB (levi (b, 1)) (by simpa [Fin.forall_fin_succ'] using h) (levi (g, 1))
      simpa [← map_mul, Fin.prod_univ_castSucc] using this) (c * Nat.card D.k)
  have e (g) : Φ (levi (g, D.uniformiserDiagonal₃ 1 1)) = y (.last n) * Φ (levi (g, 1)) := by
    have := hB (levi (1, D.uniformiserDiagonal₃ 1 1)) (by simp +contextual [Fin.forall_fin_succ', ne_of_lt]) (levi (g, 1))
    simpa [← map_mul, Fin.prod_univ_castSucc, val_uniformiserDiagonal, D.unif] using this
  rw [satake false hK fun w g => by
    simpa [Fin.prod_univ_castSucc] using hB (rad false w) (by simp +contextual [Fin.forall_fin_succ', ne_of_lt, (Fin.le_last _).not_gt]) g]
  rw [Fin.prod_univ_castSucc, mul_one_sub, ← mul_assoc, coeff_sub, coeff_mul_X, coeff_mul_C]
  have a := ih i
  have b := ih (i + 1)
  simp only [e, Prod.mk_one_one, map_one, ← Finset.mul_sum, Fin.rev_castSucc, Fin.rev_last, Fin.val_succ, Fin.val_zero, pow_succ', ← mul_assoc, Bool.false_eq_true, if_false, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_mul, Nat.choose_succ_succ', Nat.choose_one_right] at a b ⊢
  linear_combination b - c * y (.last n) * a

variable [fit : Fits D]

theorem max_eq : maxCompact (Fin N) F = D.K N := by
  have (x : F) : ‖x‖ ≤ 1 ↔ D.v x ≤ 1 := by simpa using fit.le x 1
  ext; simp only [mem_maxCompact, mem_K', IsIntegralMatrix₁₅, IsIntegralVector₉, this, forall_and]

theorem ht_eq (m : k ∈ maxCompact _ F) (h : Tri b) : ht D (k * b) = hb D b := by
  have le {b b' : GL (Fin N) F} (h : Tri b) (h' : Tri b') (m : b' * b⁻¹ ∈ maxCompact _ F) (j) : D.v (b'.val j j) ≤ D.v (b.val j j) := by
    rw [← b.inv_mul_cancel_right b'.val, IwahoriSchwartzHecke.tri_diag (h'.mul (tri_inv h)) h, map_mul]
    exact mul_le_of_le_one_left' ((mem_K.1 ((max_eq D).le m)).1 j j)
  obtain ⟨m', h'⟩ := (Cx.BorelIwasawa.iwasawa_loc (k * b)).choose_spec
  exact funext fun j => congrArg log ((le h h' (by rw [mul_assoc, mul_inv_cancel_right]; exact mul_mem (inv_mem m') m) j).antisymm
    (le h' h (by convert mul_mem (inv_mem m) m' using 1; simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]) j))

theorem exists_iwasawa_decomposition₃ (g : GL (Fin N) F) : ∃ k ∈ maxCompact _ F, ∃ b, Tri b ∧ k * b = g :=
  (Cx.BorelIwasawa.iwasawa_loc g).imp fun _ h => ⟨h.1, _, h.2, mul_inv_cancel_left ..⟩

theorem ht_left (m : k ∈ maxCompact _ F) (g) : ht D (k * g) = ht D g := by
  obtain ⟨u, hu, b, h, rfl⟩ := exists_iwasawa_decomposition₃ g
  rw [← mul_assoc, ht_eq D hu h, ht_eq D (mul_mem m hu) h]

theorem ht_right (t : Tri b) (g) : ht D (g * b) = ht D g * hb D b := by
  obtain ⟨u, hu, c, h, rfl⟩ := exists_iwasawa_decomposition₃ g
  rw [mul_assoc, ht_eq D hu h, ht_eq D (b := c * b) hu (h.mul t), hb_mul_of_tri D h t]

include D in
theorem isOpen_max : IsOpen (maxCompact (Fin N) F : Set (GL (Fin N) F)) := Subgroup.isOpen_mono (iwahori_le_maxCompact fit.tame) (isOpen_iwahori₈ fit.tame)

theorem ht_smooth : IsLocallyConstant (ht (N := N) D) :=
  Cx.Ind.lc_of_smooth (Filter.eventually_of_mem ((isOpen_max D).mem_nhds (one_mem _)) fun _ => ht_left D)

variable (F Λ N) in
abbrev Lat : Type := GL (Fin N) F ⧸ maxCompact (Fin N) F →₀ Λ

def tt (i : ℕ) : Module.End Λ (Lat F Λ N) := hk Λ _ _ (D.uniformiserDiagonal₃ N i)⁻¹

theorem lat_ext {M : Type} [AddCommGroup M] [Module Λ M] (f f' : Lat F Λ N →ₗ[Λ] M)
    (h : ∀ g : GL (Fin N) F, f (.single g 1) = f' (.single g 1)) (m) : f m = f' m :=
  LinearMap.congr_fun (Finsupp.lhom_ext' (QuotientGroup.forall_mk.2 fun g => LinearMap.ext_ring (h g))) m

theorem tt_apply (le : i ≤ N) (m : Lat F Λ N) (g : GL (Fin N) F) : tt D i m g = ∑ Z ∈ gr D.k N i, m ↑(g * rep Z) := by
  have key := lat_ext (Λ := Λ) (M := Λ) (Finsupp.lapply (QuotientGroup.mk g) ∘ₗ tt D i) (∑ Z ∈ gr D.k N i, Finsupp.lapply (QuotientGroup.mk (g * rep Z)))
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.lapply_apply] at key
  refine key (fun x => ?_) m
  rw [tt, IwahoriSchwartzHecke.hecke_single_apply₂ (finite_orbit fit.tame le_rfl (iwahori_le_maxCompact fit.tame) _)]
  split_ifs with h <;> rw [max_eq D] at h
  · obtain ⟨a, ha, b, hb, e⟩ := h
    obtain ⟨Z, hZ, m⟩ := rep_surj le (inv_mem hb)
    rw [← QuotientGroup.eq.2 (show (g * rep Z)⁻¹ * x ∈ maxCompact _ F by rw [max_eq D, e]; convert mul_mem m (inv_mem ha) using 1; group),
      Finset.sum_eq_single_of_mem Z hZ, Finsupp.single_eq_same]
    exact fun W _ n => Finsupp.single_eq_of_ne fun e => n (rep_inj (by simpa [max_eq D, mul_assoc] using QuotientGroup.eq.1 e))
  · refine (Finset.sum_eq_zero fun Z hZ => Finsupp.single_eq_of_ne fun e => h ?_).symm
    obtain ⟨u, hu, k⟩ := rep_eq hZ
    exact ⟨_, (max_eq D).le (QuotientGroup.eq.1 e.symm), _, inv_mem hu, by rw [k]; group⟩

theorem tt_single (le : i ≤ N) (x : GL (Fin N) F) : tt (N := N) (Λ := Λ) D i (.single x 1) = ∑ Z ∈ gr D.k N i, .single ↑(x * (tp (rep Z))⁻¹) 1 := by
  have e (x g : GL (Fin N) F) : (.single x 1 : Lat F Λ N) g = D.delta (x⁻¹ * g).val := by
    rw [delta_val, ← max_eq D]; simp [Finsupp.single_apply, QuotientGroup.eq]
  refine Finsupp.ext (QuotientGroup.forall_mk.2 fun g => ?_)
  simp only [tt_apply D le, Finsupp.finset_sum_apply, e, ← Int.cast_sum, mul_inv_rev, inv_inv, ← mul_assoc x⁻¹, mul_assoc (tp _)]
  generalize x⁻¹ * g = g
  refine congrArg _ (((delta_le g.val).antisymm (delta_le _)).trans (Finset.sum_congr rfl fun Z _ => ?_))
  rw [← delta_transpose]; simp

variable (y : Fin N → Λˣ)

def unramifiedPrincipalSeries₃ : Submodule Λ (GL (Fin N) F → Λ) where
  carrier := {q | IsLocallyConstant q ∧ ∀ b, Tri b → ∀ g, q (g * b) = q g * pw y (hb D b)}
  zero_mem' := ⟨.zero, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun c h g => by simp [a.2 c h, b.2 c h, add_mul]⟩
  smul_mem' r _ a := ⟨a.1.comp (r • ·), fun c h g => by simp [a.2 c h, mul_assoc]⟩

def poissonTransform : Lat F Λ N →ₗ[Λ] GL (Fin N) F → Λ := Finsupp.linearCombination Λ fun x g => pw y (ht D (x.out⁻¹ * g))

theorem ht_out (x g : GL (Fin N) F) : ht D ((x : _ ⧸ maxCompact (Fin N) F).out⁻¹ * g) = ht D (x⁻¹ * g) := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (maxCompact _ F) x
  rw [e, mul_inv_rev, mul_assoc, ht_left D (inv_mem k.2)]

theorem pois_single_one (x g : GL (Fin N) F) : poissonTransform D y (.single x 1) g = pw y (ht D (x⁻¹ * g)) := by simp [poissonTransform, ht_out]

theorem pois_mem_prin (m) : poissonTransform D y m ∈ unramifiedPrincipalSeries₃ D y := Submodule.finsuppSum_mem _ _ _ _ fun x _ => Submodule.smul_mem _ _
  ⟨((ht_smooth D).comp_continuous (continuous_const_mul _)).comp (pw y), fun b h g => by simp only [← mul_assoc, ht_right D h, map_mul]⟩

theorem pois_eq_finsum (m : Lat F Λ N) (g) : poissonTransform D y m g = ∑ᶠ x : _ ⧸ maxCompact (Fin N) F, m ↑(g * x.out) * pw y (ht D x.out⁻¹) := by
  refine (IwahoriSchwartzHecke.lin_apply (LinearMap.proj g ∘ₗ poissonTransform D y) m).trans (finsum_eq_of_bijective _ (MulAction.bijective g) fun x => ?_).symm
  rw [← MulAction.Quotient.mk_smul_out, LinearMap.comp_apply, LinearMap.proj_apply, pois_single_one]; simp

theorem smul_pois_tt_eq_cf_smul_pois (le : i ≤ N) (m) : ((-1) ^ i * Nat.card D.k ^ i.choose 2 : Λ) • poissonTransform D y (tt D i m) =
    cf (fun j => (Nat.card D.k : Λ) ^ j.rev.1 * y j) i • poissonTransform D y m := by
  refine lat_ext (M := GL (Fin N) F → Λ) ((_ : Λ) • (poissonTransform D y ∘ₗ tt D i)) ((_ : Λ) • poissonTransform D y) (fun x => funext fun g => ?_) m
  have tm (a b : GL (Fin N) F) : tp (a * b) = tp b * tp a := Units.ext (by simp)
  have e := satake_all D y (fun g => pw y (ht D (tp g))) (fun u m g => by simp only [tm, ht_left D ((max_eq D).ge (transpose_mem₂ m))])
    (fun b h g => by simp only [tm, ht_right D (b := tp b) fun i j => h j i, map_mul]; exact mul_comm ..) 1 i
  obtain ⟨k, m, b, h, eq⟩ := exists_iwasawa_decomposition₃ (x⁻¹ * g)
  rw [← QuotientGroup.mk_mul_of_mem x m, show g = x * k * b by rw [mul_assoc, eq, mul_inv_cancel_left]]
  generalize x * k = x
  have o := ht_right D h 1
  rw [one_mul] at o
  rw [coeff_prod_one_sub_C_mul_X, show tp (1 : GL (Fin N) F) = 1 from Units.ext (by simp)] at e
  simpa [-Fin.val_rev, tt_single D le, pois_single_one, mul_assoc, ht_right D h, o, Finset.sum_mul] using congrArg (· * pw y (hb D b)) e

end ArtinAllFields.Tm
