import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Presentation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.GaloisFittingIdeal
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.LimitKatzMeasure

namespace ArtinSoluble.C.Zeta
open Z
variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {E : ImagQuad p} {K : LimitField p} {T : Set (Place p)}

theorem above_conn (h : Fits B star E) : above p (Typ.katz B star).conn = E.P := by
  obtain ⟨v, hv, g, hg, e⟩ := h.place
  ext w
  constructor
  · rintro ⟨v', hv', g', hg', rfl⟩
    obtain ⟨a, ha, rfl⟩ := (B.placesOf_eq _).le hv
    obtain ⟨b, hb, rfl⟩ := (B.placesOf_eq _).le hv'
    have : b⁻¹ * a ∈ B.E.toSubgroup := (Subgroup.mul_mem_iff_of_index_two B.index).2 (inv_mem_iff.trans (Iff.trans hb (Iff.symm ha)))
    refine ⟨g' * ofAbsGaloisRat p (a⁻¹ * b)⁻¹ * g⁻¹, (h.field _).2 (by simpa [hg, hg'] using this), ?_⟩
    rw [e, mul_smul, inv_smul_smul, mul_smul, Place.ofAbsGaloisRat_smul_ofQ, ← B.inducedPlace_mul, mul_inv_cancel_left]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨toAbsoluteGalois p a • v, (B.smul_P (star' := star) (by simpa using (h.field a).1 ha)).le (Set.smul_mem_smul_set hv),
      a * g * (ofAbsGaloisRat p (toAbsoluteGalois p a))⁻¹, by simp [hg], ?_⟩
    rw [← Place.ofAbsGaloisRat_smul_ofQ, mul_smul, inv_smul_smul, mul_smul, e]

namespace Gal
open Expansion PowerSeries
variable {W : Type} [CommRing W] {n : ℕ} {a b : W⟦X⟧} {c d : W}

theorem lead_zero : Lead n (0 : W⟦X⟧) 0 := ⟨0, by simp, rfl⟩

theorem lead_add : Lead n a c → Lead n b d → Lead n (a + b) (c + d)
  | ⟨x, h, k⟩, ⟨y, h', k'⟩ => ⟨x + y, by rw [h, h', mul_add], by rw [map_add, k, k']⟩

theorem lead_det {ι : Type} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι W⟦X⟧} {L : Matrix ι ι W} {n : ι → ℕ}
    (h : ∀ i j, Lead (n j) (R i j) (L i j)) : Lead (∑ j, n j) R.det L.det := by
  choose b h k using h
  exact ⟨(Matrix.of b).det, by rw [← Finset.prod_pow_eq_pow_sum, ← Matrix.det_mul_row]; exact congrArg _ (Matrix.ext h),
    (RingHom.map_det _ _).trans (congrArg _ (Matrix.ext k))⟩
end Gal

open Gal Expansion

theorem lead_xi (W : Type) [CommRing W] [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W] (h : Fits B star E) (hK : K ≤ E.E)
    (hT : IsLevel K T) {r : ℕ} {w : Fin (r + 1) → Place p} (hw : (Typ.katz B star).IsEtale K T w)
    (P : (Typ.katz B star).Pres K T w) :
    ∃ u : Wˣ, ∀ l, ∃ c : ℤ_[p], P.det l = c • 1 ∧
      Expansion.Lead r (ser (Iwasawa.aug W _) l (xi W E K T)) (u * algebraMap _ _ c) := by
  have := Lev.zpFinite hT.toIsPrimeSet
  have : IsEmpty ((Typ.katz B star).Off K) := ⟨fun σ => (Typ.mixed_katz B star).le ⟨σ.2.2, (B.placesOf_eq _).ge ⟨_, σ.2.1, rfl⟩⟩⟩
  obtain ⟨e, he⟩ : ∃ e : P.α ⊕ Fin r ≃ P.β, ∀ j, P.rows j = .inl (e j) :=
    ⟨P.rows.trans (.sumEmpty _ _), fun j => ((Equiv.sumEmpty _ _).symm_apply_apply _).symm⟩
  have reps : IsReps K.toSubgroup (T \ E.P) w := above_conn h ▸
    { mem := hw.mem, surj := fun v hv => (hw.bij v hv).exists
      inj := fun i j g hg k => (hw.bij _ (hw.mem j)).unique ⟨g, hg, k⟩ ((w j).mem_prime_self _) }
  have hb := IsBalanced.xi hK hT
  have hρ := Lev.isRep (K := K) W T
  obtain ⟨n, D, _, -, pr, -⟩ := hρ.exists_square hb
  have sp : Ideal.span {xi W E K T} = Ideal.span {D.det} := (hρ.span_selDet hb).trans pr.symbolIdeal_eq
  let z := (algebraMap W (Iwasawa W (Cl K.toSubgroup T))).comp (algebraMap ℤ_[p] W)
  let I := RingHom.ker (Iwasawa.aug W (Cl K.toSubgroup T))
  have uc (g) : (universalChar W K.toSubgroup T g).1 = Iwasawa.of W (toCl _ T g) := rfl
  obtain ⟨⟨R, hR, dvd⟩, mem⟩ := fitt_approx P z (PComplete.mem_maximalIdeal p _) (I := I) (χ := universalChar W K.toSubgroup T)
    (fun g => by simp [I, uc]) hb.stable reps hρ (RingHom.ker_ne_top _) pr e
  let N (l : Dir p (Cl K.toSubgroup T)) : Matrix _ _ ℤ_[p] :=
    .of fun j => Sum.elim (P.c (e j)) fun i : Fin r => (l (toCl _ T (el P (e j) i.succ))).toAdd
  let Ld (x : Iwasawa W (Cl K.toSubgroup T)) (u : W) := ∀ l, Lead r (ser (Iwasawa.aug W _) l x) (u * algebraMap _ _ (N l).det)
  suffices ∃ u : Wˣ, Ld (xi W E K T) u from this.imp fun u k l => ⟨_, by
    rw [← Algebra.algebraMap_eq_smul_one, RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    rw [Matrix.submatrix_apply, he]
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.algebraMap_eq_smul_one]
    cases j <;> rfl, k l⟩
  have sm {l : Dir p (Cl K.toSubgroup T)} {n x c} (a) (k : Lead n (ser (Iwasawa.aug W _) l x) c) :
      Lead n (ser (Iwasawa.aug W _) l (a * x)) (Iwasawa.aug W _ a * c) := by
    simpa using (Lead.zero (ser (Iwasawa.aug W _) l a)).mul k
  have key {R : Matrix _ _ _} (A : Matrix _ _ (Iwasawa W (Cl K.toSubgroup T)))
      (k : ∀ i, R i - ∑ j, A i j • row P z (universalChar W K.toSubgroup T) (e j) ∈ fil P.α r I 1) : Ld R.det (A.map (Iwasawa.aug W _)).det := by
    intro l
    rw [RingHom.map_det, RingHom.map_det, ← Matrix.det_mul]
    refine Eq.subst (motive := fun n => Lead n _ _) (by simp : ∑ j : P.α ⊕ Fin r, wt j = r) (lead_det fun i j => ?_)
    change Lead (wt j) (ser (Iwasawa.aug W _) l (R i j)) (∑ k, Iwasawa.aug W _ (A i k) * algebraMap _ W (N l k j))
    rw [← sub_add_cancel (R i) (∑ j, A i j • row P z (universalChar W K.toSubgroup T) (e j)), Pi.add_apply, map_add,
      ← zero_add (∑ k, Iwasawa.aug W _ (A i k) * _), Finset.sum_apply, map_sum]
    refine lead_add ?_ (Finset.sum_hom_rel (r := Lead (wt j)) lead_zero fun k _ _ => lead_add (sm _ ?_))
    · have le : I ≤ (Ideal.span {PowerSeries.X}).comap (ser (Iwasawa.aug W _) l) := fun x hx =>
        Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 ((constantCoeff_ser _ _ _).trans hx))
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 ((Ideal.span_singleton_pow _ _).le
        (Ideal.le_comap_pow _ _ (Ideal.pow_right_mono le _ (k i j trivial))))
      exact ⟨.X * b, by rw [hb]; ring, by simp⟩
    · rcases j with a | j
      · exact ⟨_, (one_mul _).symm, by simp [row, z, N]⟩
      · simpa [row, uc, N] using lead_bin (W := W) (R := W) (l (toCl _ T (el P (e k) j.succ)))
  obtain ⟨u, hu⟩ : ∃ u, Ld (xi W E K T) u := by
    rw [← Ideal.span_singleton_le_iff_mem, ← sp, Ideal.span_singleton_le_iff_mem] at mem
    refine Submodule.span_induction (p := fun x _ => ∃ u, Ld x u) ?_ ⟨0, fun l => by simpa using lead_zero⟩
      (fun x y _ _ ⟨u, a⟩ ⟨v, b⟩ => ⟨u + v, fun l => by rw [map_add, add_mul]; exact lead_add (a l) (b l)⟩)
      (fun a x _ ⟨u, k⟩ => ⟨Iwasawa.aug W _ a * u, fun l => by rw [mul_assoc]; exact sm a (k l)⟩) mem
    rintro _ ⟨R, hR, rfl⟩
    rw [← e.surjective.range_comp] at hR
    choose x hx y hy k using fun i => Submodule.mem_sup.1 (hR i)
    choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 (hx i)
    exact ⟨_, key A fun i => by rw [← k, ← hA]; exact (add_sub_cancel_left _ (y i)).symm ▸ hy i⟩
  by_cases un : IsUnit u
  · exact ⟨un.unit, hu⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 (sp.ge (Ideal.mem_span_singleton.2 dvd))
  refine ⟨1, fun l => ?_⟩
  have k := (key (R := R) 1 (fun i => by
    simpa only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] using hR i) l).unique
    (by rw [ha, mul_comm _ a]; exact sm a (hu l))
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.det_one] at k
  have : algebraMap _ W (N l).det = 0 := (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (Iwasawa.aug W _ a * u)
    (mul_mem_nonunits_right un)).mul_right_eq_zero.1 (by linear_combination k)
  simpa only [this, mul_zero] using hu l

end ArtinSoluble.C.Zeta
