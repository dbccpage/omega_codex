import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.OfComplexes
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Stalk
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.CohenMacaulayCoefficients
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.PrincipalRing

namespace ArtinSoluble.R

open IsLocalRing Iwasawa

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem Main.InFitt.proj_mem {A : Type} [CommRing A] {𝔫 : Ideal A} {n lam t b S x} {Z : Complexes (D.frame n lam) 𝔫}
    (h : Main.InFitt Z t b S x) (m : ℕ) (U : OpenSubgroup (Cl D.K.toSubgroup S)) {L : D.Adm n} (M : (Z.S t).Matrix L)
    (hL : UnramOutside D.K L.L.U S) :
    proj U x ∈ M.fittT (algebraMap A _) (Divides.eta A b U) ⊔ (𝔫 ^ m).map (algebraMap A (Level A U)) := by
  let q := Ideal.Quotient.mk ((𝔫 ^ m).map (algebraMap A (Level A U)))
  have e : (q.comp (proj U).toRingHom).comp (algebraMap A (Iwasawa A _)) = q.comp (algebraMap A _) :=
    RingHom.ext fun a => congrArg q ((proj U).commutes a)
  have := h L M hL _ (q.comp (proj U).toRingHom) m fun a ha => by
    rw [e]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
  rw [e] at this
  rw [← Ideal.mem_quotient_iff_mem_sup, RelFitting.map_minorIdeal_twistRels]
  refine (congrArg (M.fittT _) (funext fun g => ?_)).le this
  rw [← D.map_branch q, mul_comm]
  exact (map_mul q _ _).symm

theorem Main.eq_zero_of_forms (X : Slice D) (ℭ : Type) [CommRing ℭ] [Algebra (Iwasawa X.Λ D.Γ) ℭ]
    [CA.IsBigCM (Iwasawa X.Λ D.Γ) ℭ] (c : ℭ) (h : ∀ ℓ : ℭ →ₗ[Iwasawa X.Λ D.Γ] Iwasawa X.Λ D.Γ, ℓ c = 0) : c = 0 := by
  let f := ResidueField.map (algebraMap X.Λ (Iwasawa X.Λ D.Γ))
  have := charP_of_injective_ringHom f.injective p
  have := IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective f ⟨f.injective, residue_surjective.forall.2 fun a =>
    ⟨residue _ (aug _ _ a), (ResidueField.map_residue _ _).trans
      (Ideal.Quotient.eq.2 (Main.mem_maximalIdeal_of_aug (by simp)))⟩⟩)
  exact CA.IsBigCM.eq_zero_of_forms _ ℭ p c h

theorem Main.exists_complexes {X : Slice D} [X.Principal] (C : X.LagrangianModules) (ℭ : Type) [CommRing ℭ]
    [Algebra (Iwasawa X.Λ D.Γ) ℭ] [CA.IsBigCM (Iwasawa X.Λ D.Γ) ℭ] :
    ∃ Z : Complexes (D.frame X.n C.relabel.lam) (Main.nn (Iwasawa X.Λ D.Γ) ℭ), ∀ t L, Divides.Extends C t (Z.matrix t L) := by
  obtain ⟨K⟩ : Nonempty (D.Cover X.toSliceRing 5) := by apply Setting.nonempty_cover; have := D.seven_le; omega
  obtain ⟨Z, hZ⟩ := C.exists_complexes K ℭ
  refine ⟨Z, fun t L y hy => ?_⟩
  obtain ⟨i, hi⟩ := K.exists_notMem (y := y) (hy.trans_lt (by norm_num))
  obtain ⟨Q, hQ⟩ := (K.probing X.n).exists_good L
  have h := Divides.Stalk.restricts_of_from (C.glue K) (some t) ⟨L, Q, hQ⟩ (hZ t ⟨L, Q, hQ⟩)
    ((C.glue_hyp K C.relabel.lam).isRed (Big.ringHyp D X.toSliceRing ℭ) (C.glue_models K ℭ) _ _) i
  rw [Glue.Datum.probes_of_eq_Q] at h
  exact ⟨_, hQ.suff i y hi, h.mono ((K.onFace_iff (.of i) y).2 (by simpa using hi))⟩

theorem Slice.exists_mainRep_of_principal (X : Slice D) [X.Principal] (h : X.Imports) : Nonempty (MainRep X) := by
  obtain ⟨C⟩ := h.nonempty_graphs
  obtain ⟨ℭ, _, _, _⟩ := (Big.hasBigCM D X.toSliceRing).out
  obtain ⟨Z, hZ⟩ := Main.exists_complexes C.mods ℭ
  refine Main.mainRep_of_complexes C.laws Z C.lam_ne fun hl t b S hS hc x hx => ?_
  have := Main.zpFinite_proPClassGroup hS.toIsPrimeSet
  have := CA.IsBigCM.complete (Iwasawa X.Λ D.Γ) ℭ
  refine Divides.theta_dvd C (Main.eq_zero_of_forms X ℭ) hl (Z.matrix t) (hZ t) b hS hc
    (maximalIdeal.isMaximal _).ne_top fun m U L hL _ => ?_
  have := hx.proj_mem m U (Z.matrix t L) hL
  rwa [← Ideal.map_pow, Ideal.map_map, ← IsScalarTower.algebraMap_eq] at this

end ArtinSoluble.R
