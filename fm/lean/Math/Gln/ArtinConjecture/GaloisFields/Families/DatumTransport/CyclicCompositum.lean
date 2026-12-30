import Gln.ArtinConjecture.GaloisFields.Families.SystemOverGroundFields.TransportStatement
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.Splitting
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.EmbeddingRange
import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.PlaceRepresentatives
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.CyclicCompositumPlaces
open DworkFamily.St (Qb Zb AbsGaloisRat Gal Fld Ql)
open ArtinGalois.Fam (Base Datum PlaceLiesAbove Lies Reach)

theorem gal_iff {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff k g

theorem cyc_sup {e : ℕ} {A A' G : Fld} (hA : A ≤ G) [FiniteDimensional ℚ G] (h : ArtinGalois.Data.CycExt e A A') :
    ∃ e', ArtinGalois.Data.CycExt e' G (G ⊔ A') := by
  obtain ⟨-, fA', -, hst, σ, hσ, hgen⟩ := h
  have := fA'
  have hfd : FiniteDimensional ℚ (G ⊔ A' : Fld) := inferInstance
  refine ⟨Module.finrank ℚ (G ⊔ A' : Fld) / Module.finrank ℚ G, le_sup_left, hfd,
    (Nat.div_mul_cancel (IntermediateField.finrank_dvd_of_le_right le_sup_left)).symm, ?_, ?_⟩
  · intro g hg x hx
    have h1 : (G ⊔ A').map (g : Qb →ₐ[ℚ] Qb) ≤ G ⊔ A' := by
      rw [IntermediateField.map_sup]
      refine sup_le_sup ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        show g y ∈ G
        rw [gal_iff.1 hg y hy]
        exact hy
      · rintro _ ⟨y, hy, rfl⟩
        exact hst g (IntermediateField.fixingSubgroup_antitone hA hg) y hy
    exact h1 ⟨x, hx, rfl⟩
  · let ψ : Gal A →* (A' →ₐ[ℚ] A') :=
      { toFun := fun g => ((g.1 : Qb →ₐ[ℚ] Qb).comp A'.val).codRestrict A'.toSubalgebra fun y => hst g.1 g.2 _ y.2
        map_one' := by apply AlgHom.ext; intro y; apply Subtype.ext; rfl
        map_mul' := fun a b => by apply AlgHom.ext; intro y; apply Subtype.ext; rfl }
    let φ := ψ.toHomUnits
    have hφ : ∀ a b : Gal A, φ a = φ b → ∀ x ∈ A', (a : AbsGaloisRat) x = (b : AbsGaloisRat) x := fun a b hab x hx => by
      have h1 : ψ a = ψ b := congrArg Units.val hab
      exact congrArg Subtype.val (AlgHom.congr_fun h1 ⟨x, hx⟩)
    let R := ((Gal G).subgroupOf (Gal A)).map φ
    have hR : R ≤ Subgroup.zpowers (φ ⟨σ, hσ⟩) := by
      rintro _ ⟨g, -, rfl⟩
      obtain ⟨m, hm⟩ := hgen g.1 g.2
      refine ⟨(m : ℤ), ?_⟩
      simp only [zpow_natCast]
      rw [← map_pow]
      apply Units.ext
      apply AlgHom.ext
      intro y
      apply Subtype.ext
      exact (hm _ y.2).symm
    have hc : IsCyclic R := isCyclic_of_injective (Subgroup.inclusion hR) (Subgroup.inclusion_injective hR)
    obtain ⟨⟨ρ, hρ⟩, hgenR⟩ := hc.exists_generator
    obtain ⟨τ, hτ, hτρ⟩ := hρ
    refine ⟨τ.1, hτ, fun g hg => ?_⟩
    let gA : Gal A := ⟨g, IntermediateField.fixingSubgroup_antitone hA hg⟩
    have hgR : φ gA ∈ R := ⟨gA, hg, rfl⟩
    have hm := hgenR ⟨φ gA, hgR⟩
    rw [← mem_powers_iff_mem_zpowers] at hm
    obtain ⟨m, hm⟩ := hm
    have hm' : φ (τ ^ m) = φ gA := by
      rw [map_pow, hτρ]
      exact congrArg Subtype.val hm
    refine ⟨m, fun x hx => ?_⟩
    have h1 : (τ.1 ^ m)⁻¹ * g ∈ Gal G := mul_mem (inv_mem (pow_mem hτ m)) hg
    have h2 : (τ.1 ^ m)⁻¹ * g ∈ Gal A' := gal_iff.2 fun y hy => by
      show (τ.1 ^ m)⁻¹ (g y) = y
      rw [← show ((τ ^ m : Gal A) : AbsGaloisRat) y = g y from hφ _ _ hm' y hy, SubgroupClass.coe_pow]
      exact AlgEquiv.symm_apply_apply (τ.1 ^ m) y
    have h3 : (τ.1 ^ m)⁻¹ * g ∈ Gal (G ⊔ A') := by
      show _ ∈ (G ⊔ A').fixingSubgroup
      rw [IntermediateField.fixingSubgroup_sup]
      exact ⟨h1, h2⟩
    have h4 := gal_iff.1 h3 x hx
    calc g x = (τ.1 ^ m) ((τ.1 ^ m)⁻¹ (g x)) := (AlgEquiv.apply_symm_apply (τ.1 ^ m) (g x)).symm
      _ = (τ.1 ^ m) x := congrArg (τ.1 ^ m) h4

theorem exists_place_asIdeal_eq_under₃ {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) :
    ∃ v : RamanujanSelberg.Pl K, v.asIdeal = P.under (𝓞 K) := by
  exact ⟨TotallyRealModularity.pl K P hP, rfl⟩

theorem P_iff {B : Base} (D : Datum B) (v : RamanujanSelberg.Pl D.F) :
    v ∈ D.P ↔ D.usesPlaceSet = true ∧ ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 D.F) = v.asIdeal ∧
      (∃ e : RamanujanSelberg.Pl B.E, P.under (𝓞 B.E) = e.asIdeal ∧ ArtinGalois.Fam.Ind (B.jp.comp (algebraMap B.E Qb)) e) ∧
      P.under (𝓞 D.kk) = D.vv.asIdeal := by
  unfold Datum.P
  by_cases hu : D.usesPlaceSet = true
  · rw [if_pos hu]
    constructor
    · rintro ⟨w, ⟨P1, hP1, a1, b1⟩, ⟨e, ⟨P2, -, a2, b2⟩, he⟩, P3, -, a3, b3⟩
      exact ⟨hu, P1, hP1, b1,
        ⟨e, (ArtinGaloisProofs.LocalArtinImage.under_tower le_sup_left (a1.trans a2.symm)).trans b2, he⟩,
        (ArtinGaloisProofs.LocalArtinImage.under_tower D.hkk (a1.trans a3.symm)).trans b3⟩
    · rintro ⟨-, P, hP, h1, ⟨e, h2, he⟩, h3⟩
      have : NumberField D.kF := inferInstanceAs (NumberField (B.E ⊔ D.F : Fld))
      obtain ⟨w, hw⟩ := exists_place_asIdeal_eq_under₃ (K := D.kF) hP
      exact ⟨w, ⟨P, hP, hw.symm, h1⟩, ⟨e, ⟨P, hP, hw.symm, h2⟩, he⟩, P, hP, hw.symm, h3⟩
  · rw [if_neg hu]
    simp [hu]

theorem exists_moves {B : Base} (D : Datum B) : ∃ g ∈ Gal D.F, g ∉ Gal B.E := by
  by_contra hc
  push Not at hc
  have hle : B.E ≤ D.F := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup D.F]
    exact fun g => gal_iff.1 (hc g.1 g.2) x hx
  have hb : B.E = ⊥ := (inf_eq_left.2 hle).symm.trans D.hEF
  have h2 := B.dE
  rw [hb, IntermediateField.finrank_bot] at h2
  omega

end ArtinGaloisProofs.CyclicCompositumPlaces

open DworkFamily.St (Qb Zb AbsGaloisRat Gal Fld) in
open ArtinGalois.Fam (Base Datum PlaceLiesAbove Lies Reach) in
theorem ArtinGaloisProofs.rk_sk.reachK_holds : ArtinGaloisProofs.rk_sk.ReachK := by
  intro B Δ F F' h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail A A' _ hs ih =>
    obtain ⟨e, he⟩ := hs
    by_cases hfA : FiniteDimensional ℚ A
    · have := Δ.d1.fdL
      have : FiniteDimensional ℚ (DworkFamily.St.cyc B.p) := ArtinGaloisProofs.b1_b21.fd_cyc B.p B.fp.out.pos
      have : FiniteDimensional ℚ (ArtinGalois.Data.Kf Δ.d7 A) := by unfold ArtinGalois.Data.Kf; infer_instance
      have hA : A ≤ ArtinGalois.Data.Kf Δ.d7 A := le_sup_right.trans le_sup_left
      obtain ⟨e', he'⟩ := ArtinGaloisProofs.CyclicCompositumPlaces.cyc_sup hA he
      have heq : ArtinGalois.Data.Kf Δ.d7 A ⊔ A' = ArtinGalois.Data.Kf Δ.d7 A' := by
        apply le_antisymm
        · exact sup_le (sup_le_sup_right (sup_le_sup_left he.1 _) _) (le_sup_right.trans le_sup_left)
        · exact sup_le (sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right)
            (le_sup_right.trans le_sup_left)
      exact ih.tail ⟨e', heq ▸ he'⟩
    · have := he.2.1
      exact absurd (FiniteDimensional.of_injective (IntermediateField.inclusion he.1).toLinearMap
        (IntermediateField.inclusion_injective he.1)) hfA

open DworkFamily.St (Qb Zb AbsGaloisRat Gal Fld) in
open ArtinGalois.Fam (Base Datum PlaceLiesAbove Lies Reach) in
theorem ArtinGaloisProofs.rk_sk.pEx_holds : ArtinGaloisProofs.rk_sk.PEx := by
  intro B D D' hF hkk hu ⟨P0, ⟨_, h0⟩, _, h0'⟩ v'
  have tr : ∀ P : Ideal Zb, P.under (𝓞 D'.kk) = D'.vv.asIdeal ↔ P.under (𝓞 D.kk) = D.vv.asIdeal := fun P =>
    ⟨fun h => (ArtinGaloisProofs.LocalArtinImage.under_tower hkk.le (h.trans h0'.symm)).trans h0,
      fun h => (ArtinGaloisProofs.LocalArtinImage.under_tower hkk.ge (h.trans h0.symm)).trans h0'⟩
  constructor
  · intro hv'
    obtain ⟨hu', P, hP, h1, h2, h3⟩ := (ArtinGaloisProofs.CyclicCompositumPlaces.P_iff D' v').1 hv'
    obtain ⟨v, hv⟩ := ArtinGaloisProofs.CyclicCompositumPlaces.exists_place_asIdeal_eq_under₃ (K := D.F) hP
    exact ⟨v, (ArtinGaloisProofs.CyclicCompositumPlaces.P_iff D v).2 ⟨hu.trans hu', P, hP, hv.symm, h2, (tr P).1 h3⟩, P, hP, h1, hv.symm⟩
  · rintro ⟨v, hv, P, hP, h1, h1v⟩
    obtain ⟨huD, Q, hQ, hQv, ⟨e, hQe, he⟩, hQk⟩ := (ArtinGaloisProofs.CyclicCompositumPlaces.P_iff D v).1 hv
    obtain ⟨δ, hδ, hδP⟩ := ArtinGalois.Fam.LocalArtinImage.galTrans_holds D.F inferInstance P Q hP hQ (h1v.trans hQv.symm)
    obtain ⟨g, hgF, hgE⟩ : ∃ g ∈ Gal D'.F, δ * g⁻¹ ∈ Gal B.E := by
      by_cases hδE : δ ∈ Gal B.E
      · exact ⟨1, one_mem _, by simpa using hδE⟩
      · obtain ⟨g, hgF, hgE⟩ := ArtinGaloisProofs.CyclicCompositumPlaces.exists_moves D'
        refine ⟨g, hgF, ?_⟩
        simpa using ArtinGaloisProofs.LocalArtinImage.index_two B (g := g⁻¹) (τ := δ⁻¹) (by simpa using hgE) (by simpa using hδE)
    have hk : δ * g⁻¹ ∈ Gal (B.E ⊔ D.F) := by
      show _ ∈ (B.E ⊔ D.F).fixingSubgroup
      rw [IntermediateField.fixingSubgroup_sup]
      exact ⟨hgE, (Gal D.F).mul_mem hδ ((Gal D.F).inv_mem (IntermediateField.fixingSubgroup_antitone hF hgF))⟩
    have hkQ : (g • P).under (𝓞 ↥(B.E ⊔ D.F)) = Q.under (𝓞 ↥(B.E ⊔ D.F)) := by
      have e1 := ArtinGaloisProofs.LocalArtinImage.under_smul hk (g • P)
      rw [smul_smul, inv_mul_cancel_right, hδP] at e1
      exact e1.symm
    have hmax : (g • P).IsMaximal := by
      have := hP.isPrime
      apply ArtinGaloisProofs.LocalArtinImage.max_of_prime_under D'.F
      rw [ArtinGaloisProofs.LocalArtinImage.under_smul hgF, h1]
      exact v'.isMaximal
    refine (ArtinGaloisProofs.CyclicCompositumPlaces.P_iff D' v').2 ⟨hu ▸ huD, g • P, hmax, (ArtinGaloisProofs.LocalArtinImage.under_smul hgF P).trans h1,
      ⟨e, (ArtinGaloisProofs.LocalArtinImage.under_tower le_sup_left hkQ).trans hQe, he⟩, (tr _).2 ?_⟩
    exact (ArtinGaloisProofs.LocalArtinImage.under_tower D.hkk hkQ).trans hQk
