import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
noncomputable section
namespace ArtinSoluble.L.Fix.AA
open IsLocalRing Iwasawa PowerSeries
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {G H Λ Λ' R R' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [IsMulTorsionFree H] [CommRing R] [CommRing R']
  [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ']

theorem kills {I : Ideal R} {T : R} (r : Bdry I T →+* R') (h : ∀ a ∈ I, r (algebraMap _ _ a) = 0) : Bdry.ideal I T ≤ RingHom.ker r :=
  Ideal.map_le_iff_le_comap.2 h

theorem ker_le [IsNoetherianRing R] {I : Ideal R} {T : R} (r : Bdry I T →+* R') (h : Bdry.ideal I T ≤ RingHom.ker r) {J}
    (le : Bdry.ideal I T ≤ J) (k : ∀ a : R, r (algebraMap _ _ a) = 0 → algebraMap _ _ a ∈ J) : RingHom.ker r ≤ J := fun x hx => by
  obtain ⟨a, m, e⟩ := x.approx_one
  exact (J.sub_mem_iff_left (J.mul_mem_right _ (k a ((Ideal.mul_unit_mem_iff_mem _ (Bdry.isUnit_inv.pow m)).1
    (((RingHom.ker r).sub_mem_iff_right hx).1 (h e)))))).1 (le e)

theorem exists_lift [IsNoetherianRing R] [IsNoetherianRing R'] {V : Type} [CommRing V] [IsLocalRing V] {I : Ideal R} {T : R}
    (f : R →+* R') (ρ : R' →+* V) (r : Bdry I T →+* V) (e : ∀ a, r (algebraMap _ _ a) = ρ (f a)) (z : ∀ a ∈ I, ρ (f a) = 0) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (_ : IsNoetherianRing C) (j : R' →+* C) (x : Bdry I T →+* C) (w : C →+* V),
      j.Flat ∧ (∀ a, x (algebraMap _ _ a) = j (f a)) ∧ (∀ a, w (x a) = r a) ∧ IsLocalHom w ∧ RingHom.ker w = (RingHom.ker ρ).map j := by
  obtain ⟨A, _, _, j, x, w, fl, xe, wx, ker⟩ : ∃ (C : Type) (_ : CommRing C) (_ : IsNoetherianRing C) (j : R' →+* C) (x : Bdry I T →+* C) (w : C →+* V),
      j.Flat ∧ (∀ a, x (algebraMap _ _ a) = j (f a)) ∧ w.comp x = r ∧ RingHom.ker w = (RingHom.ker ρ).map j := by
    obtain ⟨x, hx⟩ := Bdry.exists_lift (I := I) (T := T) (Bdry.ideal (RingHom.ker ρ) (f T)) ((algebraMap _ _).comp f)
      (Ideal.map_le_iff_le_comap.2 fun a h => Ideal.mem_map_of_mem (algebraMap R' _) (z a h)) (by rw [RingHom.comp_apply]; exact Bdry.isUnit_T (RingHom.ker ρ) (f T))
    obtain ⟨w, hw⟩ := Bdry.exists_lift (I := RingHom.ker ρ) (T := f T) ⊥ ρ Ideal.map_comap_le (e T ▸ (Bdry.isUnit_T I T).map r)
    have k := kills w fun a h => (hw a).trans h
    exact ⟨_, _, inferInstance, algebraMap _ _, x, w, RingHom.flat_algebraMap_iff.2 inferInstance, hx,
      Bdry.hom_ext ⊥ (by simpa [hx, hw] using z) (by simp [hx, hw, e]),
      (ker_le w k le_rfl fun a h => Ideal.mem_map_of_mem _ ((hw a).symm.trans h)).antisymm k⟩
  let P := (maximalIdeal V).comap w
  have u : ∀ y : P.primeCompl, IsUnit (w y) := fun y => not_not.1 y.2
  refine ⟨Localization.AtPrime P, inferInstance, inferInstance, inferInstance, (algebraMap _ _).comp j, (algebraMap _ _).comp x,
    IsLocalization.lift u, fl.comp (RingHom.flat_algebraMap_iff.2 inferInstance), by simp [xe], by simp [← wx], ⟨fun c h => ?_⟩, ?_⟩
  · obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl c
    rw [IsLocalization.lift_mk'] at h
    exact (IsLocalization.AtPrime.isUnit_mk'_iff _ P _ _).2 (not_not.2 (isUnit_of_mul_isUnit_left h))
  rw [← Ideal.map_map, ← ker, ← IsLocalization.map_under P.primeCompl _ (RingHom.ker (IsLocalization.lift u)), Ideal.under, RingHom.comap_ker,
    IsLocalization.lift_comp]

theorem flat_series [Algebra R R'] [Module.Flat R R'] [IsNoetherianRing R'] : (Polynomial.aeval (R := R) (X + 1 : R'⟦X⟧)).toRingHom.Flat := by
  let _ := Polynomial.algebra R R'
  have a : (algebraMap (Polynomial R) (Polynomial R')).Flat := RingHom.flat_algebraMap_iff.2
    (.isBaseChange R _ R' _ (Algebra.IsPushout.out (R := R) (S := Polynomial R) (R' := R') (S' := Polynomial R')))
  have b : (algebraMap (MvPolynomial Unit R') (MvPowerSeries Unit R')).Flat :=
    RingHom.flat_algebraMap_iff.2 (.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv Unit R').toLinearEquiv)
  let e := (Polynomial.algEquivAevalXAddC (1 : R')).trans (MvPolynomial.uniqueAlgEquiv R' Unit).symm
  refine (congrArg RingHom.Flat (Polynomial.ringHom_ext (fun a => ?_) ?_)).mp ((a.comp (.of_bijective (f := e.toRingHom) e.bijective)).comp b)
  · simp [e, MvPowerSeries.algebraMap_apply']; exact MvPowerSeries.algebraMap_apply.symm
  · simp [e, MvPowerSeries.algebraMap_apply']; rfl

theorem mem_max [IsLocalRing R] {f : R⟦X⟧} : f ∈ maximalIdeal _ ↔ constantCoeff f ∈ maximalIdeal R := isUnit_iff_constantCoeff.not

variable (p Λ) in
theorem p_mem : (p : Λ⟦X⟧) ∈ maximalIdeal _ := mem_max.2 (by rw [map_natCast]; exact PComplete.mem_maximalIdeal p Λ)

variable (p Λ) in
theorem exists_character_ofAdd_one_eq_X_add_one : ∃ χ : Multiplicative ℤ_[p] →* Λ⟦X⟧ˣ, (∀ x, (χ x).1 - 1 ∈ maximalIdeal _) ∧ (χ (.ofAdd 1)).1 = X + 1 :=
  exists_char_padicInt _ (p_mem p Λ) (mem_max.2 (by simp))

variable (p Λ) in
def pw := (exists_character_ofAdd_one_eq_X_add_one p Λ).choose
theorem power_mem_aux (x) : (pw p Λ x).1 - 1 ∈ maximalIdeal _ := (exists_character_ofAdd_one_eq_X_add_one p Λ).choose_spec.1 x
theorem pw_ofAdd_one : (pw p Λ (.ofAdd 1)).1 = X + 1 := (exists_character_ofAdd_one_eq_X_add_one p Λ).choose_spec.2

theorem char_ext (J : Ideal R) [IsHausdorff J R] (pJ : (p : R) ∈ J) (χ ψ : Multiplicative ℤ_[p] →* Rˣ) (a : ∀ x, (χ x).1 - 1 ∈ J)
    (b : ∀ x, (ψ x).1 - 1 ∈ J) (e : χ (.ofAdd 1) = ψ (.ofAdd 1)) (x) : (χ x).1 = ψ x := by
  refine (IsHausdorff.eq_iff_smodEq (I := J)).2 fun n => ?_
  obtain ⟨U, hU⟩ := AdicCont.of_sub_one_mem pJ a n
  obtain ⟨V, hV⟩ := AdicCont.of_sub_one_mem pJ b n
  obtain ⟨k, hk⟩ := PadicInt.denseRange_natCast.exists_mem_open ((U ⊓ V).isOpen.preimage ((continuous_const (y := x)).div' continuous_ofAdd)) ⟨x.toAdd, by simp⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ U ⊓ V, x = y * .ofAdd 1 ^ k := ⟨_, hk, by simp [← ofAdd_nsmul]⟩
  simpa [SModEq.sub_mem, e, sub_mul] using Ideal.mul_mem_right ((ψ (.ofAdd 1)).1 ^ k) _ (sub_mem (hU y hy.1) (hV y hy.2))

theorem map_binomialPower (b : Λ' →+* Λ) [IsLocalHom b] (x) : map b (pw p Λ' x).1 = (pw p Λ x).1 :=
  char_ext _ (p_mem p Λ) ((Units.map (map b).toMonoidHom).comp (pw p Λ')) _ (fun x => by simpa using map_nonunit (map b) _ (power_mem_aux x)) power_mem_aux
    (Units.ext (by simp [pw_ofAdd_one])) x

theorem ser_mem {c : Λ} (h : c - 1 ∈ maximalIdeal Λ) (x) : C c * (pw p Λ x).1 - 1 ∈ maximalIdeal _ := by
  convert add_mem (Ideal.mul_mem_left _ (C c) (power_mem_aux x)) ((mem_max (f := C c - 1)).2 (by simpa using h)) using 1; ring

include hp in
theorem of_mem (g : G) : of Λ g - 1 ∈ maximalIdeal _ := fun h => by simpa using h.map (aug Λ G)

theorem exists_ser' (b : Λ →+* Λ') (χ : G →* Λ'ˣ) (h : ∀ g, (χ g).1 - 1 ∈ maximalIdeal Λ') (a : G →* Multiplicative ℤ_[p]) :
    ∃ f : Iwasawa Λ G →+* Λ'⟦X⟧, (∀ c : Λ, f (algebraMap _ _ c) = C (b c)) ∧ ∀ g, f (of Λ g) = C (χ g).1 * (pw p _ (a g)).1 := by
  have := AdicCont.of_sub_one_mem (χ := (Units.map C.toMonoidHom).comp χ * (pw p Λ').comp a) (p_mem p Λ') fun g => by simpa using ser_mem (h g) (a g)
  exact ⟨Iwasawa.eval (C.comp b) _ _ this, fun c => Iwasawa.eval_algebraMap .., fun g => by rw [Iwasawa.eval_of]; simp⟩

scoped instance cnl : CA.IsCNL (Iwasawa Λ H) := {}

structure Dat (E : Edge p G) (H : Type) [CommGroup H] [TopologicalSpace H] where
  π : G →ₜ* H
  a : G →ₜ* Multiplicative ℤ_[p]
  a_D : ∀ d ∈ E.D, a d = 1
  π_D : ∀ d ∈ E.D, E.ℓ d = 1 → π d = 1
  π_γ : π E.γ ≠ 1

namespace Dat
variable {E : Edge p G} (d : Dat E H) (Λ)

theorem exists_ser : ∃ f : Iwasawa Λ G →+* (Iwasawa Λ H)⟦X⟧, (∀ c : Λ, f (algebraMap _ _ c) = C (algebraMap _ _ c)) ∧
    ∀ g, f (of Λ g) = C (of Λ (d.π g)) * (pw p _ (d.a g)).1 :=
  exists_ser' (algebraMap Λ (Iwasawa Λ H)) ((univChar Λ H).comp d.π.toMonoidHom) (fun g => of_mem (p := p) (d.π g)) d.a.toMonoidHom

def ser := (d.exists_ser Λ).choose
@[simp] theorem ser_algebraMap (c : Λ) : d.ser Λ (algebraMap _ _ c) = C (algebraMap _ _ c) := (d.exists_ser Λ).choose_spec.1 c
@[simp] theorem ser_of (g) : d.ser Λ (of Λ g) = C (of Λ (d.π g)) * (pw p _ (d.a g)).1 := (d.exists_ser Λ).choose_spec.2 g

def P (_ : Dat E H) : Ideal (Iwasawa Λ H) := RingHom.ker (mapCoeff H (residue Λ))

instance : (d.P Λ).IsPrime :=
  have : CharP (ResidueField Λ) p := (CharP.charP_iff_prime_eq_zero hp.1).2 ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p Λ))
  RingHom.ker_isPrime _

theorem P_eq : d.P Λ = (maximalIdeal Λ).map (algebraMap _ _) := by rw [P, ker_mapCoeff _ (IsNoetherian.noetherian _), ker_residue]

def F : Type := (d.P Λ).ResidueField
instance instFieldF : Field (d.F Λ) := inferInstanceAs (Field (d.P Λ).ResidueField)
def toF : Iwasawa Λ H →+* d.F Λ := algebraMap _ (d.P Λ).ResidueField
theorem toF_eq_zero_iff₂ {a} : d.toF Λ a = 0 ↔ a ∈ d.P Λ := Ideal.algebraMap_residueField_eq_zero

theorem toF_of_eq_one_iff {h : H} : d.toF Λ (of Λ h) = 1 ↔ h = 1 := by
  rw [← sub_eq_zero, ← map_one (d.toF Λ), ← map_sub, toF_eq_zero_iff₂, P, RingHom.mem_ker, map_sub, map_one, mapCoeff_of, sub_eq_zero,
    map_eq_one_iff _ of_injective]

theorem ser_I : E.I Λ ≤ RingHom.ker ((map (d.toF Λ)).comp (d.ser Λ)) :=
  E.I_le (fun a h => by simp [(d.toF_eq_zero_iff₂ Λ).2 ((d.P_eq Λ).ge (Ideal.mem_map_of_mem _ h))]) fun g a b => by simp [d.a_D g a, d.π_D g a b]

def res : E.𝔸 Λ →+* (d.F Λ)⟦X⟧ := Bdry.lift ⊥ ((map (d.toF Λ)).comp (d.ser Λ)) (Ideal.map_le_iff_le_comap.2 (d.ser_I Λ))
  (isUnit_iff_constantCoeff.2 (by simp [Edge.T, d.a_D _ E.γ_mem, sub_eq_zero, toF_of_eq_one_iff, d.π_γ]))

@[simp] theorem res_algebraMap (a) : d.res Λ (algebraMap (Iwasawa Λ G) _ a) = map (d.toF Λ) (d.ser Λ a) := Bdry.lift_algebraMap ..

variable {Λ}
theorem res_zero {x} (h : x ∈ E.𝕀 Λ) : d.res Λ x = 0 := kills _ (fun a k => (d.res_algebraMap Λ a).trans (d.ser_I Λ k)) h

theorem order_spec (b : Λ' →+* Λ) [IsLocalHom b] (f : E.𝔸 Λ' →+* E.𝔸 Λ) (e : ∀ a, f (algebraMap _ _ a) = algebraMap _ _ (mapCoeff G b a)) (x) :
    (d.res Λ (f x)).order = (d.res Λ' x).order := by
  obtain ⟨j, hj⟩ : ∃ j : d.F Λ' →+* d.F Λ, ∀ a, j (d.toF Λ' a) = d.toF Λ (mapCoeff H b a) :=
    ⟨Ideal.ResidueField.map (d.P Λ') (d.P Λ) (mapCoeff H b) (Ideal.ext fun a => by
      simp only [P, Ideal.mem_comap, RingHom.mem_ker]
      rw [← map_eq_zero_iff _ (mapCoeff_injective (G := H) (ResidueField.map b).injective), mapCoeff_mapCoeff, mapCoeff_mapCoeff]; rfl),
      Ideal.ResidueField.map_algebraMap (d.P Λ') (d.P Λ) _ _⟩
  have s : ∀ a, d.ser Λ (mapCoeff G b a) = map (mapCoeff H b) (d.ser Λ' a) := RingHom.congr_fun <|
    Iwasawa.ringHom_ext' (F := (d.ser Λ).comp (mapCoeff G b)) (F' := (map (mapCoeff H b)).comp (d.ser Λ')) _ (p_mem p _)
      (fun g => by simpa using ser_mem (of_mem (Λ := Λ) (p := p) (d.π g)) (d.a g)) (by simp [map_binomialPower]) (by simp [map_binomialPower])
  have := RingHom.congr_fun (Bdry.hom_ext (F := (map j).comp (d.res Λ')) (F' := (d.res Λ).comp f) ⊥
    (fun a h => by rw [RingHom.comp_apply, d.res_zero (Ideal.mem_map_of_mem _ h), map_zero]; rfl) fun a => by ext; simp [e, s, hj]) x
  rw [← RingHom.comp_apply, ← this, RingHom.comp_apply]
  exact le_antisymm (le_order _ _ fun i h => by simpa using coeff_of_lt_order i h) (le_order_map _)

theorem constantCoeff_pw₂ (x) : constantCoeff (pw p Λ x).1 = 1 :=
  char_ext _ (PComplete.mem_maximalIdeal p Λ) ((Units.map constantCoeff.toMonoidHom).comp (pw p Λ)) 1
    (fun x => by simpa using mem_max.1 (power_mem_aux (Λ := Λ) x)) (by simp) (Units.ext (by simp [pw_ofAdd_one])) x

theorem const_res (a) : constantCoeff (d.res Λ (algebraMap _ _ a)) = d.toF Λ (Iwasawa.push Λ d.π a) := by
  rw [res_algebraMap]
  exact congrArg (fun f => d.toF Λ (f a)) (Iwasawa.ringHom_ext' (F := (Iwasawa.push Λ d.π).toRingHom) (F' := constantCoeff.comp (d.ser Λ)) _
    (PComplete.mem_maximalIdeal p _) (fun g => by simpa using of_mem (Λ := Λ) (p := p) (d.π g)) (by simp [constantCoeff_pw₂]) (by simp [constantCoeff_pw₂])).symm

theorem le_const : E.𝕀 Λ ≤ RingHom.ker (constantCoeff.comp (d.res Λ)) := fun x h => by simp [d.res_zero h]

theorem const_le (onto : Function.Surjective d.π) {J} (le : E.𝕀 Λ ≤ J) (h : ∀ g, d.π g = 1 → (E.univ Λ g).1 - 1 ∈ J) :
    RingHom.ker (constantCoeff.comp (d.res Λ)) ≤ J := by
  refine ker_le _ d.le_const le fun a z => ?_
  rw [RingHom.comp_apply, const_res, toF_eq_zero_iff₂, P_eq, ← (Iwasawa.push Λ d.π).comp_algebraMap, ← Ideal.map_map] at z
  exact ((Ideal.comap_map_of_surjective (Iwasawa.push Λ d.π) (push_surjective onto) _).trans_le (sup_le (le_sup_left.trans (Ideal.map_le_iff_le_comap.1 le))
    ((ker_push d.π).trans_le (augIdeal_le.2 fun g k => by simpa using h g k)))) z

end Dat

variable {E : Edge p G} (𝔫 : Ideal (E.𝔸 Λ))

def fix : Subgroup G := ((Units.map (Ideal.Quotient.mk 𝔫).toMonoidHom).comp (E.univ Λ)).ker

theorem mem_fix {g} : g ∈ fix 𝔫 ↔ (E.univ Λ g).1 - 1 ∈ 𝔫 := Units.ext_iff.trans Ideal.Quotient.eq

instance : IsClosed (fix 𝔫 : Set G) := isClosed_of_closure_subset fun g h => by
  have : augIdeal Λ (fix 𝔫 : Set G) ≤ 𝔫.comap (algebraMap _ _) := augIdeal_le.2 (by simp [mem_fix])
  rw [← augIdeal_topologicalClosure (p := p), Subgroup.closure_eq] at this
  simpa [mem_fix] using this (of_sub_one_mem_augIdeal h)

variable [pr : 𝔫.IsPrime] (le : E.𝕀 Λ ≤ 𝔫)
include le

theorem fix_sat {g} {n : ℕ} (n0 : n ≠ 0) (h : g ^ n ∈ fix 𝔫) : g ∈ fix 𝔫 := by
  obtain ⟨k, e⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) (g := (g : G ⧸ fix 𝔫)) (isOfFinOrder_iff_pow_eq_one.2 ⟨n, by omega, (QuotientGroup.eq_one_iff _).2 h⟩)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_fix, map_pow] at e
  rw [mem_fix, ← pr.radical]
  exact sub_one_mem_radical_of_pow hp.1 (by simpa using le (Ideal.mem_map_of_mem _ (E.natCast_mem_I Λ))) e

theorem fix_D {g} (h : g ∈ E.D) : g ∈ fix 𝔫 ↔ E.ℓ g = 1 := by
  rw [mem_fix, Edge.coe_univ, ← map_one (algebraMap (Iwasawa Λ G) (E.𝔸 Λ)), ← map_sub]
  exact ⟨fun k => of_not_not fun n => pr.1 (𝔫.eq_top_of_isUnit_mem k (E.isUnit_of_sub_mem h n (by simp))),
    fun k => le (Ideal.mem_map_of_mem _ (E.of_sub_one_mem_I Λ h k))⟩

theorem fix_poly {g} {P : Polynomial Λ} (one : P.coeff 0 = 1) (h : Polynomial.aeval (E.univ Λ g).1 P ∈ 𝔫) : g ∈ fix 𝔫 := by
  by_contra n
  have key : ∀ (i) (P : Polynomial Λ), Polynomial.aeval (of Λ g - 1) P ∈ 𝔫.comap (algebraMap _ _) → P.coeff i ∈ maximalIdeal Λ := by
    have z : ∀ P : Polynomial Λ, Polynomial.aeval (of Λ g - 1) P ∈ 𝔫.comap (algebraMap _ _) → P.coeff 0 ∈ maximalIdeal Λ := fun P h u => by
      rw [← P.divX_mul_X_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
      exact (Ideal.add_mem_iff_right _ (Ideal.mul_mem_left _ _ (of_mem (p := p) g))).1 (le_maximalIdeal_of_isPrime _ h) (u.map _)
    refine Nat.rec z fun i ih P h => P.coeff_divX ▸ ih P.divX ?_
    have := Ideal.map_le_iff_le_comap.1 le (E.algebraMap_mem_I (z P h))
    rw [← P.divX_mul_X_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Ideal.add_mem_iff_left _ this] at h
    exact ((pr.comap _).mem_or_mem h).resolve_right (by simpa [mem_fix] using n)
  have : (P.comp (.X + 1)).eval (-1) ∈ maximalIdeal Λ := by
    rw [Polynomial.eval_eq_sum_range]
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (key i _ (by simpa [Polynomial.aeval_comp, Polynomial.aeval_algebraMap_apply] using h))
  simp [← Polynomial.coeff_zero_eq_eval_zero, one] at this

theorem exists_dat (a b : G →ₜ* Multiplicative ℤ_[p]) (ha : ∀ g ∈ E.D, a g = 1) (hb : ∀ g ∈ E.D, b g = 1) :
    ∃ (H : Type) (_ : CommGroup H) (_ : TopologicalSpace H) (_ : IsFiniteZpModule p H) (_ : IsMulTorsionFree H) (d : Dat E H), d.a = a ∧
      Function.Surjective d.π ∧ ∀ g, d.π g = 1 ↔ g ∈ fix 𝔫 ∧ b g = 1 := by
  let N := fix 𝔫 ⊓ b.ker
  have : IsClosed (N : Set G) := IsClosed.inter (s₁ := (fix 𝔫 : Set G)) inferInstance (isClosed_eq (X := ℤ_[p]) b.continuous continuous_const)
  have e := QuotientGroup.eq_one_iff (N := N)
  refine ⟨G ⧸ N, _, _, .quotient N, .of_not_isOfFinOrder ?_, ⟨⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩, a, ha,
    fun g h k => (e g).2 ⟨(fix_D 𝔫 le h).2 k, hb g h⟩, fun h => E.ℓ_γ ((fix_D 𝔫 le E.γ_mem).1 ((e _).1 h).1)⟩, rfl, QuotientGroup.mk_surjective, e⟩
  refine QuotientGroup.mk_surjective.forall.2 fun g ne fin => ?_
  obtain ⟨n, n0, h⟩ := fin.exists_pow_eq_one
  have := (e (g ^ n)).1 h
  exact ne ((e g).2 ⟨fix_sat 𝔫 le n0.ne' this.1, (pow_eq_one_iff_left n0.ne').1 ((map_pow b g n).symm.trans this.2)⟩)

end ArtinSoluble.L.Fix.AA
