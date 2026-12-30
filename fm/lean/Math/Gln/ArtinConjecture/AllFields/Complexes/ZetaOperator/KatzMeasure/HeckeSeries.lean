import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.WittVectors
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.RayClassCharacter
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.IdealClassSum
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernel
noncomputable section
open scoped Classical Pointwise
open NumberField Filter Topology WithZero
namespace ArtinAllFields.Zeta.ZetaKatzMeasure
open ArtinAllFields.Cx Lc RankOneMeasure
open Kron (IsTest IsDist)
open Kron.KroneckerKatzMeasure (dot val_dot ev_dot testOf IsUnitFn padicEmbeddingNorm int1)
open ArtinSoluble.Z.K (Witt CMTypeData)
open ArtinSoluble.Z.K.Ad (val val_eq val_alg ev_idem ev_ext)
open ArtinSoluble.C.Zeta (UnitsAt ord)
open ArtinSoluble.C.Zeta.MixedLevelCochains (Setup IsFund GlobalUnits)
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] {p r : ℕ} [hp : Fact p.Prime]
  {X : CMTypeData E p} {Y : Side p K} {Mx T : Set (Pl K)} (κ : Y.KroneckerData (Witt p))

theorem dist_unitCube {n} (u : Fin n → Kˣ) : IsDist .univ (unitCube (κ.c _) u) := fun U V a b d => by
  let i : (Fin 1 × Fin 1 → Af K) ≃ₜ Af K :=
    ⟨⟨(· (0, 0)), fun a _ => a, fun y => funext fun _ => congrArg y (Subsingleton.elim _ _), fun _ => rfl⟩, continuous_apply _, by fun_prop⟩
  have t {U} (t : IsTest .univ U) : IsTest .univ (i ⁻¹' U) := ⟨i.isCompact_preimage.2 t.1, t.2.preimage i.continuous, Set.subset_univ _⟩
  refine (Kron.kuhn_congr fun s _ m => (κ.cocycle _).dist s (fun x hx y hy => ?_) _ _ (t a) (t b) (d.preimage _)).trans (Kron.kuhn_add _ _ _)
  obtain ⟨_, rfl⟩ := m x hx
  obtain ⟨_, rfl⟩ := m y hy
  simp [Kron.along]

theorem isSch_shell_indicator_weight {R : Type} [CommRing R] [Algebra ℤ_[p] R] (nil : IsNilpotent (p : R)) (lev : IsLev p T) {la : (Af K)ˣ → R} (h : IsClassFn T la) (a) :
    IsSch .univ ((shell T a).indicator fun y => weight Y la (glue T a y)) := by
  have := Y.totallyComplex
  obtain ⟨m, e⟩ := (eventually_lvl lev.1 (H := {u | eps p Y.P R u = 1}) (eps_smooth Y.P nil this {1}) fun u m o => by
    rw [← show part Tᶜ u = u from Units.ext (ev_ext fun v => by rw [ev_part, ← val_evalUnits]; simp +contextual [o])]
    exact eps_unit _ _ lev.2 fun v _ => (m v).1).exists
  simpa only [fn, cl_cl] using isSch_fn_of_level_invariant (P := Y.P) (a := a) lev.1 (la := fun x => weight Y la (cl Y.P x)) fun x => (exists_lvl lev.1 h x).elim fun n k =>
    ⟨m + n, fun u hu => by simp [weight, k u (lvl_anti (by omega) le_rfl hu), show eps p Y.P R _ = 1 from e _ (cl_mem (lvl_anti (by omega) le_rfl hu) Y.P)]⟩

variable (T) in
def IsVal (la : (Af K)ˣ → Witt p) (w : Witt p) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (f : Witt p →+* R) (κ' : Y.KroneckerData R), IsNilpotent (p : R) → (∀ s U, kernel κ' 1 1 s U = f (kernel κ 1 1 s U)) →
    zetaOne κ' T (f ∘ la) = f w

theorem exists_val {D} (hD : ArtinSoluble.C.Zeta.KoszulCochains.Reps Y.P ∅ D) : ∃ u : ℤˣ, ∀ T la, IsLev p T → IsClassFn T la → ∃ w, IsVal T κ la w ∧
    Units.torsionOrder K * w.1 = (u : ℤ) * ∑ a ∈ D, int1 (unitCube (κ.c _) (fundUnit K))
      fun y => ((shell T (ideleOfNegDivisor a)).indicator (fun y => weight Y la (glue T (ideleOfNegDivisor a) y)) y).1 := by
  refine (zetaOne_formula Y).imp fun u H T la lev h => ?_
  have this (n : ℕ) : ∃ κ' : Y.KroneckerData (TruncatedWitt p n), ∀ s U, κ'.c (Fin 1 × Fin 1) s U = κ.c _ s U := (κ.exists_map (Ideal.Quotient.mk _)).imp fun _ h => h _
  choose k hk using this
  have red (n a y) : (Ideal.Quotient.mk _ ((shell T a).indicator (fun y => weight Y la (glue T a y)) y) : TruncatedWitt p n) =
      (shell T a).indicator (fun y => weight Y (fun x => (la x : TruncatedWitt p n)) (glue T a y)) y := by
    simp only [Set.indicator_apply]; split_ifs <;> rfl
  choose I i1 i2 using fun a => exists_int (dist_unitCube κ (fundUnit K)) (g := (shell T a).indicator fun y => weight Y la (glue T a y))
    (.intro (isTest_shell lev.1 a).1 fun _ n => if_neg n) fun n => by simp only [red]; exact (isSch_shell_indicator_weight (isNilpotent_p_truncatedWitt n) lev (class_comp h _) a).1
  choose z hz using fun n => Ideal.Quotient.mk_surjective (zetaOne (k n) T fun x => la x)
  have dv (n) : (p : Witt p) ^ n ∣ Units.torsionOrder K * z n - (u : ℤ) * ∑ a ∈ D, I (ideleOfNegDivisor a) := truncatedWitt_coe_eq_iff_dvd.1 <| by
    rw [map_mul, map_natCast, hz, H _ (k n) T _ lev (isNilpotent_p_truncatedWitt n) (class_comp h _) D _ (existsUnique_reps_isSUnit_div_idl hD), map_mul, map_intCast, map_sum, ← D.sum_coe_sort]
    simp only [← i2, red, unitCube, Kron.map_kuhn, ← hk]; rfl
  obtain ⟨j, as⟩ := IsDiscreteValuationRing.associated_pow_irreducible (NeZero.ne (Units.torsionOrder K : Witt p)) witt_irr
  obtain ⟨w, e⟩ := (dvd_sub_right (dvd_mul_right _ _)).1 (as.dvd.trans (dv j))
  refine ⟨w, fun R _ _ f κ' ⟨n, nil⟩ eq => ?_, by simpa [i1] using congrArg Subtype.val e.symm⟩
  have d := dv (j + n)
  rw [e, ← mul_sub, pow_add, ← (as.mul_right _).dvd_iff_dvd_left, mul_dvd_mul_iff_left (NeZero.ne _)] at d
  obtain ⟨g, hg⟩ : ∃ g : TruncatedWitt p (j + n) →+* R, ∀ a : Witt p, g a = f a :=
    ⟨Ideal.Quotient.lift _ f fun a m => by simpa [pow_add, nil] using map_dvd f (Ideal.mem_span_singleton.1 m), fun _ => rfl⟩
  have := zetaOne_map (k (j + n)) lev (isNilpotent_p_truncatedWitt _) ⟨g, hom_unique ⟨n, nil⟩ (g.comp (algebraMap _ _)) _⟩ (κ' := κ')
    (fun s U => (eq s U).trans ((hg _).symm.trans (congrArg g (hk _ _ _).symm))) (class_comp h (Ideal.Quotient.mk _))
  simp only [AlgHom.coe_mk, Function.comp_def, ← hz, hg] at this
  exact this.trans (by simpa [nil, sub_eq_zero] using map_dvd f d)

theorem exists_masses (std : Kron.IsStd X κ) (S : Setup X r Y.P Mx) : ∃ (C : (Witt p)ˣ) (D : _), ArtinSoluble.C.Zeta.IsClasses Y.P D ∧
    ∀ T (lev : IsLev p T) (A : Type) [CommGroup A] [Fintype A] (ρ : (Af K)ˣ →* A) (h : IsClassFn T ρ), ∃ z : A → Witt p,
      (∀ c, IsVal T κ (fun x => if ρ x = c then 1 else 0) (z c)) ∧ ∀ f : A → ℂ, ∃ y : _ → ℂ_[p],
        (∀ a ∈ D, Tendsto (fun j : ℕ => S.val ((ray lev.1 h).test Y.P f a) j.factorial) atTop (𝓝 (y a))) ∧ C.1.1 * ∑ a ∈ D, y a = ∑ c, X.ι (f c) * z c := by
  obtain ⟨D, hD, -⟩ := ArtinSoluble.C.Zeta.KoszulCochains.exists_reps (((finite_wild (p := p) (K := K)).subset Y.nonempty.2.1).union Set.finite_empty)
  obtain ⟨u, H⟩ := exists_val κ hD
  obtain rfl := S.rank
  obtain ⟨C, lim⟩ := std.tendsto_hecke S isFund
  obtain ⟨χ, -, -, -, q, -, hP, -⟩ := std
  generalize int1 (unitCube (κ.c _) (fundUnit K)) = Θ at H lim
  refine ⟨u.map (Int.castRingHom _).toMonoidHom * C, D, hD.isClasses, fun T lev A _ _ ρ h => ?_⟩
  choose z z1 z2 using fun c => H T _ lev (class_comp h fun a => if a = c then 1 else 0)
  have lt := Y.nonempty.2.trans_subset lev.2
  have one (a) (m : a ∈ D) (v) (k : v ∈ Y.P) : val v (ideleOfNegDivisor a).val = 1 := by simp [val_idl_eq_exp, hD.prime a m v (.inl k)]
  have c0 : C.1.1 ≠ 0 := by simp
  have w0 := NeZero.ne (Units.torsionOrder K : ℂ_[p])
  refine ⟨z, z1, fun f => ⟨fun a => Θ (fun y => X.ι (fn Y.P T (ideleOfNegDivisor a) (fun x => f (ρ x)) y) / padicEmbeddingNorm S y) / (C.1.1 * Units.torsionOrder K), fun a m => ?_, ?_⟩⟩
  · rw [test_ray lev.1 h lt.1 (fun v k => hD.prime a m v (.inl k)) (Set.nonempty_of_ssubset lt)]
    exact ((lim _ (unitFn_fn lev.1 (class_comp h f) Y.nonempty.1 lt (one a m))).div_const _).congr fun _ => mul_div_cancel_left₀ _ (mul_ne_zero c0 w0)
  suffices Units.torsionOrder K * ∑ c, X.ι (f c) * z c = (u : ℤ) * ∑ a ∈ D, Θ fun y => X.ι (fn Y.P T (ideleOfNegDivisor a) (fun x => f (ρ x)) y) / padicEmbeddingNorm S y by
    rw [← mul_right_inj' w0, this, ← Finset.sum_div]; simp; field_simp
  rw [Finset.mul_sum]
  simp only [mul_left_comm _ (X.ι _), z2]
  simp only [Finset.mul_sum, mul_left_comm (X.ι _)]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a m => ?_)
  simp only [← Finset.mul_sum, ← smul_eq_mul (X.ι _), ← Θ.map_smul, ← map_sum]
  refine congrArg _ (congrArg Θ (funext fun y => ?_))
  by_cases k : y ∈ shell T (ideleOfNegDivisor a)
  swap; · simp [fn, k]
  have e := eps_nrm q hP S (glue T (ideleOfNegDivisor a) y)
  rw [EpsilonCharacter.absv_eq_one_of_val_eq_one fun v => by simp +contextual [valuation_part, val_shell k, one a m], Rat.cast_one, mul_one] at e
  replace e := e.trans (show _ = padicEmbeddingNorm S y from Fintype.prod_congr _ _ fun i => by
    obtain ⟨w, ind, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces X.ι (S.σ i)
    obtain ⟨e, -, -, -, (eq : ∀ x, _ = e (Cx.ev w x))⟩ := ArtinSoluble.Z.K.Ad.padicEmb_spec ind
    rw [eq, eq, ev_shell k, if_pos (lt.1 ((mem_side q hP ind).2 (S.mem i)))])
  have inv (x : (Witt p)ˣ) : x⁻¹.1.1 = x.1.1⁻¹ := map_units_inv (Witt p).subtype x
  simp [fn, k, weight, apply_ite Subtype.val, inv, e, div_eq_mul_inv]

theorem zetaOne_sum (lev : IsLev p T) {A R : Type} [Fintype A] {ρ : (Af K)ˣ → A} (h : IsClassFn T ρ) [CommRing R] [Algebra ℤ_[p] R] (κ : Y.KroneckerData R)
    (nil : IsNilpotent (p : R)) (f : A → R) : zetaOne κ T (fun x => f (ρ x)) = ∑ c, f c * zetaOne κ T fun x => if ρ x = c then 1 else 0 := by
  obtain ⟨Z, e⟩ : ∃ Z : (A → R) → R, ∀ f, Z f = zetaOne κ T fun x => f (ρ x) := ⟨_, fun _ => rfl⟩
  have lin (a : R) (f g) : Z (a • f + g) = a * Z f + Z g := by simp only [e]; exact zetaOne_lin κ lev nil (class_comp h f) (class_comp h g) a
  have z : Z 0 = 0 := by simpa using lin 1 0 0
  simpa [e, eq_comm] using show Z f = ∑ x, f x * Z fun j => if x = j then 1 else 0 from
    LinearMap.pi_apply_eq_sum_univ ⟨⟨Z, by simpa using lin 1⟩, fun a f => by simpa [z] using lin a f 0⟩ f

end ArtinAllFields.Zeta.ZetaKatzMeasure
