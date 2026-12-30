import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Statement
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.PlaceRepresentatives

noncomputable section

namespace PadicSections
namespace G
namespace InducedResidueShapiro

open FiniteCoefficientResidues InducedModuleAugmentationCriterion ShapiroThroughQuotient QuotientSectionOrbits

theorem bEv_mem {G : Type} [Group G] (H : Subgroup G) {B : Type} [AddCommGroup B]
    (ch : H →* Multiplicative B) {x : G} (hx : x ∈ H) :
    bEv H ch x = Multiplicative.toAdd (ch ⟨x, hx⟩) := by
  unfold bEv; rw [dif_pos hx]

section
variable {G : Type} [Group G] {N : Subgroup G} [N.Normal] {B : Type} [AddCommGroup B]

theorem nOp_smul (c : G) (φ : InducedCosetFunctions G N B) : c • nOp c φ = nOp c φ := by
  unfold nOp
  rw [Finset.smul_sum]
  simp_rw [← mul_smul, ← pow_succ']
  have h := Finset.sum_range_succ' (fun j => c ^ j • φ) (orderOf (c : G ⧸ N))
  rw [Finset.sum_range_succ, smul_triv _ (by rw [QuotientGroup.mk_pow, pow_orderOf_eq_one]),
    pow_zero, one_smul] at h
  exact (add_right_cancel h).symm

theorem nOp_sub (c : G) (a b : InducedCosetFunctions G N B) : nOp c (a - b) = nOp c a - nOp c b := by
  unfold nOp
  simp only [smul_sub, Finset.sum_sub_distrib]

theorem nOp_orb (c : G) (φ : InducedCosetFunctions G N B) (y z : G ⧸ N) (hz : z ∈ Subgroup.zpowers (c : G ⧸ N)) :
    ev (z * y) (nOp c φ) = ev y (nOp c φ) := by
  set ψ := nOp c φ
  have h1 : ∀ y, ev ((c : G ⧸ N)⁻¹ * y) ψ = ev y ψ := by
    intro y
    have := congrArg (ev y) (nOp_smul c φ)
    rw [ev_smul, smul_quotient_eq_mul₂, QuotientGroup.mk_inv] at this
    exact this
  have h2 : ∀ y, ev ((c : G ⧸ N) * y) ψ = ev y ψ := fun y => by
    have := h1 ((c : G ⧸ N) * y)
    rw [inv_mul_cancel_left] at this
    exact this.symm
  have hk : ∀ k : ℤ, ∀ y, ev ((c : G ⧸ N) ^ k * y) ψ = ev y ψ := by
    intro k
    induction k using Int.induction_on with
    | zero => intro y; rw [zpow_zero, one_mul]
    | succ i ih => intro y; rw [zpow_add_one, mul_assoc, ih, h2]
    | pred i ih => intro y; rw [zpow_sub_one, mul_assoc, ih, h1]
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  exact hk k y
end

variable {l : ℕ} (D : SdDatum l) (N : Subgroup (DatumQuotientGroup D)) [N.Normal]

local notation3 "ρ " g:max => ((QuotientGroup.mk' (sdJ D) g : DatumQuotientGroup D) : DatumQuotientGroup D ⧸ N)
local notation3 "NP" => N.comap (QuotientGroup.mk' (sdJ D))

theorem map_pow_orderOf_eq_one [Finite (DatumQuotientGroup D ⧸ N)] (g : D.E) : ρ (g ^ orderOf (ρ g)) = 1 := by
  rw [map_pow, QuotientGroup.mk_pow, pow_orderOf_eq_one]

theorem plS [Finite (DatumQuotientGroup D ⧸ N)] (g : D.E) (y : DatumQuotientGroup D ⧸ N) :
    placeElement₂ NP g (sec D N y)⁻¹ = (sec D N y)⁻¹ * g ^ orderOf (ρ g) * sec D N y := by
  rw [placeElement_comap_eq_conj_pow_orderOf, inv_inv]


theorem memPl [Finite (DatumQuotientGroup D ⧸ N)] (g : D.E) (y : DatumQuotientGroup D ⧸ N) :
    (sec D N y)⁻¹ * g ^ orderOf (ρ g) * sec D N y ∈ NP := by
  rw [← rho_one_iff, rho_mul, rho_mul, rho_inv, map_pow_orderOf_eq_one]
  group

end InducedResidueShapiro

open FiniteCoefficientResidues InducedModuleAugmentationCriterion ShapiroThroughQuotient QuotientSectionOrbits InducedResidueShapiro

theorem datumInducedAugmentationValues_holds : DatumInducedAugmentationValues := by
  intro l D hl hR N _ hN k B _ _ hk x
  have := fin D N hN
  let _ : Fintype (DatumQuotientGroup D ⧸ N) := Fintype.ofFinite _
  obtain ⟨resA, resB'⟩ :=
    resB D hl hR _ (isOpen_preimage_subgroup D N hN) (PlaceRepresentativeSystem D N hN) (sdReps_placeRepresentatives D N hN) B hk
  rw [aug]
  constructor
  · rintro ⟨f, hfc, hf, hprin, rfl⟩
    have h0 := resA (shapiroCharacter hf) (isOpen_ker_chOf hf hfc)
    rw [sum_placeRepresentatives D N hN] at h0
    have hc : ∑ x ∈ PlaceRepresentativeSystem D N hN, (if x.1 = none then 0 else
        bEv (N.comap (QuotientGroup.mk' (sdJ D))) (shapiroCharacter hf) (placeElement₂ (N.comap (QuotientGroup.mk' (sdJ D))) (sdGen D x.1) x.2)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      obtain ⟨y, hy⟩ := snd_eq_inv_sec_of_mem_representatives D N hN hx
      rcases x with ⟨_ | i, w⟩
      · simp
      · simp only at hy
        subst hy
        simp only [reduceCtorEq, if_false]
        change bEv (N.comap (QuotientGroup.mk' (sdJ D))) (shapiroCharacter hf) (placeElement₂ (N.comap (QuotientGroup.mk' (sdJ D))) (D.c i) (sec D N y)⁻¹) = 0
        rw [plS, bEv_mem _ _ (memPl D N _ y), shapiroCharacter_apply]
        show ev 1 (f ((sec D N y)⁻¹ * D.c i ^ _ * sec D N y)) = 0
        rw [cross_conj_ev (sec_spec D N) hf (map_pow_orderOf_eq_one D N _) y, cross_nOp hf]
        exact (crit _ _).1 (hprin i) y
    rw [hc, add_zero] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro y _
    change ev y (f D.de) = bEv (N.comap (QuotientGroup.mk' (sdJ D))) (shapiroCharacter hf) (placeElement₂ (N.comap (QuotientGroup.mk' (sdJ D))) D.de (sec D N y)⁻¹)
    rw [plS, bEv_mem _ _ (memPl D N _ y), shapiroCharacter_apply]
    show ev y (f D.de) = ev 1 (f ((sec D N y)⁻¹ * D.de ^ _ * sec D N y))
    rw [cross_conj_ev (sec_spec D N) hf (map_pow_orderOf_eq_one D N _) y, quotient_de_eq_one, orderOf_one, pow_one]
  · intro hs
    let F : Option (Fin D.r) × D.E → B := fun p =>
      if p.1 = none then ev ((((QuotientGroup.mk' (sdJ D) p.2 : DatumQuotientGroup D) : DatumQuotientGroup D ⧸ N))⁻¹) x else 0
    have hF : ∑ p ∈ PlaceRepresentativeSystem D N hN, F p = 0 := by
      rw [sum_placeRepresentatives D N hN]
      have h2 : ∑ p ∈ PlaceRepresentativeSystem D N hN, (if p.1 = none then 0 else F p) = 0 :=
        Finset.sum_eq_zero fun p _ => by simp only [F]; split_ifs <;> rfl
      rw [h2, add_zero, ← hs]
      apply Finset.sum_congr rfl
      intro y _
      simp only [F, if_true, rho_inv, sec_spec, inv_inv]
    obtain ⟨χ, hχo, hχv⟩ := resB' F hF
    have hfc := isCrossedHomThrough_shap (sec_spec D N) χ
    refine ⟨shapiroCrossedHom _ (sec D N) (sec_spec D N) χ,
      continuous_shap (sec_spec D N) (isOpen_preimage_subgroup D N hN) χ hχo, hfc, ?_, ?_⟩
    · intro i
      rw [IsPrincipalCrossedHomAt, crit]
      intro y'
      obtain ⟨y, hyR, z, hz, rfl⟩ := exists_representative_in_zpowers_orbit D N hN i y'
      rw [nOp_orb _ _ _ _ hz, ← cross_nOp hfc]
      obtain ⟨hm, hv⟩ := ev_shap_of_mk_eq_one (sec_spec D N) χ (map_pow_orderOf_eq_one D N (D.c i)) y
      rw [hv]
      have := hχv _ hyR
      change bEv (N.comap (QuotientGroup.mk' (sdJ D))) χ (placeElement₂ (N.comap (QuotientGroup.mk' (sdJ D))) (D.c i) (sec D N y)⁻¹) = _ at this
      rw [plS, bEv_mem _ _ hm] at this
      rw [this]
      simp [F]
    · apply ext_ev
      intro y
      obtain ⟨hm, hv⟩ := ev_shap_of_mk_eq_one (sec_spec D N) χ (quotient_de_eq_one D N) y
      rw [hv]
      have := hχv ((none : Option (Fin D.r)), (sec D N y)⁻¹) (none_inv_sec_mem_representatives D N hN y)
      change bEv (N.comap (QuotientGroup.mk' (sdJ D))) χ (placeElement₂ (N.comap (QuotientGroup.mk' (sdJ D))) D.de (sec D N y)⁻¹) = _ at this
      rw [plS, quotient_de_eq_one, orderOf_one, pow_one, bEv_mem _ _ hm] at this
      rw [this]
      simp only [F, if_true, rho_inv, sec_spec, inv_inv]


theorem datumInducedCuspRealization_holds : DatumInducedCuspRealization := by
  intro l D hl hR N _ hN k B _ _ hk yv
  classical
  have := fin D N hN
  let _ : Fintype (DatumQuotientGroup D ⧸ N) := Fintype.ofFinite _
  obtain ⟨-, resB'⟩ :=
    resB D hl hR _ (isOpen_preimage_subgroup D N hN) (PlaceRepresentativeSystem D N hN) (sdReps_placeRepresentatives D N hN) B hk
  let Fc : Option (Fin D.r) × D.E → B := fun p => Option.elim p.1 0 fun i =>
    ev ((((QuotientGroup.mk' (sdJ D) p.2 : DatumQuotientGroup D) : DatumQuotientGroup D ⧸ N))⁻¹)
      (nOp (QuotientGroup.mk' (sdJ D) (D.c i)) (yv i))
  let S : B := ∑ p ∈ PlaceRepresentativeSystem D N hN, Fc p
  let F : Option (Fin D.r) × D.E → B := fun p =>
    (if p.1 = none then
      (if (((QuotientGroup.mk' (sdJ D) p.2 : DatumQuotientGroup D) : DatumQuotientGroup D ⧸ N)) = 1 then -S else 0) else 0) +
      Fc p
  have hF : ∑ p ∈ PlaceRepresentativeSystem D N hN, F p = 0 := by
    simp only [F]
    rw [Finset.sum_add_distrib, sum_placeRepresentatives D N hN]
    have h2 : ∑ p ∈ PlaceRepresentativeSystem D N hN, (if p.1 = none then 0 else
        (if p.1 = none then
          (if (((QuotientGroup.mk' (sdJ D) p.2 : DatumQuotientGroup D) : DatumQuotientGroup D ⧸ N)) = 1 then -S else 0)
          else 0)) = 0 :=
      Finset.sum_eq_zero fun p _ => by split_ifs <;> rfl
    rw [h2, add_zero]
    have h3 : ∑ y : DatumQuotientGroup D ⧸ N, (if ((none : Option (Fin D.r)), (sec D N y)⁻¹).1 = none then
        (if (((QuotientGroup.mk' (sdJ D) ((none : Option (Fin D.r)), (sec D N y)⁻¹).2 : DatumQuotientGroup D) :
          DatumQuotientGroup D ⧸ N)) = 1 then -S else 0) else 0) = -S := by
      simp only [if_true, rho_inv, sec_spec, inv_eq_one]
      rw [Finset.sum_ite_eq' Finset.univ (1 : DatumQuotientGroup D ⧸ N)]
      simp
    rw [h3, neg_add_cancel]
  obtain ⟨χ, hχo, hχv⟩ := resB' F hF
  have hfc := isCrossedHomThrough_shap (sec_spec D N) χ
  refine ⟨shapiroCrossedHom _ (sec D N) (sec_spec D N) χ,
    continuous_shap (sec_spec D N) (isOpen_preimage_subgroup D N hN) χ hχo, hfc, ?_⟩
  intro i
  rw [crit]
  intro y'
  obtain ⟨y, hyR, z, hz, rfl⟩ := exists_representative_in_zpowers_orbit D N hN i y'
  rw [nOp_orb _ _ _ _ hz, nOp_sub, map_sub, ← cross_nOp hfc, sub_eq_zero]
  obtain ⟨hm, hv⟩ := ev_shap_of_mk_eq_one (sec_spec D N) χ (map_pow_orderOf_eq_one D N (D.c i)) y
  rw [hv]
  have := hχv _ hyR
  change bEv (N.comap (QuotientGroup.mk' (sdJ D))) χ (placeElement₂ (N.comap (QuotientGroup.mk' (sdJ D))) (D.c i) (sec D N y)⁻¹) = _ at this
  rw [plS, bEv_mem _ _ hm] at this
  rw [this]
  simp only [F, Fc, reduceCtorEq, if_false, zero_add, Option.elim, rho_inv, sec_spec, inv_inv]

end G
end PadicSections

end
