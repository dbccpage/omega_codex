import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockDiagonalSmooth.Continuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BlockDiagonalPoints
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal IsLocalRing Filter ArtinAllFieldsProofs.DecompositionCharFormalGroup

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ}

structure IsDiagonalLocalPoint {R : Type} [CommRing R] (Zt : Set ℕ) (P : Loc F n R) : Prop where
  w : P.w = 0
  off : ∀ (v : WildPrime F) (g : Dec v.1) (i k : Fin (n + 1)), i ≠ k → (P.c v g).y i k = 0
  chr : ∀ (v : WildPrime F) (g : Dec v.1) (i : Fin (n + 1)), (P.c v g).y i i = P.δ v g i
  tors : ∀ (v : WildPrime F) (g : Dec v.1) (j : Fin n), ↑g ∈ Tors v.1 → (P.c v g).e j = 0
  zero : ∀ j : Fin n, j.1 ∈ Zt → P.t j = 0

def dg (Zt : Set ℕ) : Cond F := { wt := fun _ _ => none, zero := Zt }

theorem dg_cond_valid (Zt : Set ℕ) : (dg (F := F) Zt).Valid n :=
  ⟨fun _ _ _ _ _ _ h => by simp [dg] at h, fun v h => by simp [dg] at h⟩

section
variable {R : Type} [CommRing R] [Algebra O R] [IsCNL R] {Zt : Set ℕ} (f : 𝕃 O F n →ₐ[O] R) [IsLocalHom f]

theorem Ld_le_ker_iff : DiagonalPartIdeal O n (dg Zt) ≤ RingHom.ker f ↔ IsLoc ((uL O F n).map f) ∧ IsDiagonalLocalPoint Zt ((uL O F n).map f) := by
  rw [DiagonalPartIdeal, sup_le_iff, locs_le_ker_iff_isLoc]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have e {x} (hx : (dg (F := F) Zt).diag.Eqn O (uL O F n) x) : f x = 0 := h (Ideal.subset_span hx)
    refine ⟨?_, fun v g i k ne => ?_, fun v g i => ?_, fun v g j t => ?_, fun j hj => ?_⟩
    · simpa using e .w
    · simpa using e (.cut v g i k (across_univ.2 (Fin.val_ne_of_ne ne)))
    · simpa [sub_eq_zero] using e (.chr v g i)
    · simpa using e (.tors v g j t)
    · simpa [dg, Cond.diag] using e (.zero j hj)
  · refine Ideal.span_le.2 fun r hr => ?_
    cases hr with
    | w => simpa using h.w
    | tri v g i k a => simpa using h.off v g i k (by rintro rfl; simp [Out] at a)
    | chr v g i => simpa [sub_eq_zero] using h.chr v g i
    | tors v g j a => simpa using h.tors v g j a
    | wt v g i k a b => simp [dg, Cond.diag] at a
    | zero j a => simpa using h.zero j a
    | cut v g i k a => simpa using h.off v g i k (fun c => across_univ.1 a (congrArg Fin.val c))
    | half v g i k a b => simp [dg, Cond.diag] at a
    | tie v g i k a => simp [dg, Cond.diag] at a
    | modp c a b => simp [dg, Cond.diag] at a
end

theorem lift {U R : Type} [CommRing U] [Algebra O U] [IsCNL U] [CommRing R] [Algebra O R] [IsCNL R] [IsLocalHom (algebraMap O U)]
    [IsLocalHom (algebraMap O R)] (ρ : R →ₐ[O] U) (sρ : Function.Surjective ρ) (f1 : F.F1) {Zt : Set ℕ} (P : Loc F n U)
    (hm : ∀ a, P.co a ∈ maximalIdeal U) (hP : IsLoc P) (hD : IsDiagonalLocalPoint Zt P) :
    ∃ Q : Loc F n R, (∀ a, Q.co a ∈ maximalIdeal R) ∧ IsLoc Q ∧ IsDiagonalLocalPoint Zt Q ∧ Q.map ρ = P := by
  have : IsLocalHom (P.hom O) := (Ser.isLocalHom_iff _).2 fun i => by rw [Loc.hom, Ser.ev_X hm]; exact hm i
  have hf : DiagonalPartIdeal O n (dg Zt) ≤ RingHom.ker (P.hom O) := (Ld_le_ker_iff _).2 (by rw [Loc.map_hom hm]; exact ⟨hP, hD⟩)
  obtain ⟨a, π, hπ, hC, -⟩ := exists_iso (O := O) (dg_cond_valid (n := n) Zt) f1
  generalize hI : Ideal.span {r : O | (dg (F := F) Zt).modp ∧ ¬ IsUnit r} = I at π
  have hI0 : I = ⊥ := by rw [← hI]; simp [dg]
  let e0 : O ⧸ I ≃+* O := (Ideal.quotEquivOfEq hI0).trans (RingEquiv.quotientBot O)
  have e0r (r : O) : e0 (Ideal.Quotient.mk I r) = r := by simp [e0]
  let e := RingEquiv.ofBijective π hπ
  have : Nontrivial (O ⧸ I) := e0.toEquiv.nontrivial
  let φ : 𝕃 O F n ⧸ DiagonalPartIdeal O n (dg Zt) →+* U := Ideal.Quotient.lift _ (P.hom O).toRingHom fun x hx => hf hx
  have hl : IsLocalHom φ := ⟨Ideal.Quotient.mk_surjective.forall.2 fun x hx => (isUnit_of_map_unit (P.hom O) x hx).map _⟩
  have mem (i : Fin a) : φ (π (.X i)) ∈ maximalIdeal U := fun u =>
    (MvPowerSeries.isUnit_iff_constantCoeff.1.mt (by simp [MvPowerSeries.constantCoeff_X, not_isUnit_zero]))  ((isUnit_map_iff e _).1 (isUnit_of_map_unit φ _ u))
  choose x hx using fun i : Fin a => sρ (φ (π (.X i)))
  have xm (i) : x i ∈ maximalIdeal R := fun u => mem i (hx i ▸ u.map ρ)
  obtain ⟨ev, hev⟩ := ArtinSoluble.CA.exists_eval (R := O) (maximalIdeal R) x xm
  let G0 : 𝕃 O F n →+* R := ((ev.toRingHom.comp (MvPowerSeries.map e0.toRingHom)).comp e.symm.toRingHom).comp (Ideal.Quotient.mk _)
  have G0c (r : O) : G0 (algebraMap O _ r) = algebraMap O R r := by
    have : e.symm (Ideal.Quotient.mk _ (algebraMap O _ r)) = MvPowerSeries.C (Ideal.Quotient.mk I r) :=
      e.symm_apply_eq.2 (hC r).symm
    simp only [G0, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at this ⊢
    rw [this, MvPowerSeries.map_C]
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, e0r]
    simpa [MvPowerSeries.algebraMap_apply] using ev.commutes r
  let G : 𝕃 O F n →ₐ[O] R := ⟨G0, G0c⟩
  have : IsHausdorff (maximalIdeal U) U := inferInstance
  have comp : (ρ.toRingHom.comp (ev.toRingHom.comp (MvPowerSeries.map e0.toRingHom))) = φ.comp π := by
    refine (ArtinSoluble.Iwasawa.Adic.series_ext (maximalIdeal U) (fun i => ?_) (fun c => ?_) fun i => ?_).symm
    · exact mem i
    · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      have := ev.commutes r; simp [MvPowerSeries.algebraMap_apply] at this
      simp [MvPowerSeries.algebraMap_apply, hC, φ, e0r, this, Ideal.Quotient.lift_mk]
      exact (P.hom O).commutes r
    · simp [hev, hx]
  have hρ (z : 𝕃 O F n) : ρ (G z) = P.hom O z := by
    have := congrArg (fun h : MvPowerSeries (Fin a) (O ⧸ I) →+* U => h (e.symm (Ideal.Quotient.mk _ z))) comp
    refine this.trans ?_
    show φ (e (e.symm _)) = _
    rw [e.apply_symm_apply]; rfl
  have : IsLocalHom G := ⟨fun z u => isUnit_of_map_unit (P.hom O) z (hρ z ▸ u.map ρ)⟩
  have kG : DiagonalPartIdeal O n (dg Zt) ≤ RingHom.ker G := fun z hz => by
    show G0 z = 0; simp [G0, Ideal.Quotient.eq_zero_iff_mem.2 hz]
  obtain ⟨h1, h2⟩ := (Ld_le_ker_iff G).1 kG
  refine ⟨(uL O F n).map G, fun b => ?_, h1, h2, ?_⟩
  · exact (Rep.loc_co_map G (uL O F n) b).symm ▸ mem_of_local G (co_mem b)
  · refine Eq.trans ?_ (Loc.map_hom (O := O) hm)
    ext <;> simp [hρ]

end ArtinAllFieldsProofs.BlockDiagonalPoints
