import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedComparison.ConjugateForms
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.UnramifiedTensorGaloisPlaces
open ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open ArtinGalois.Aut (Sph Unr)
open LocalCorrespondence (lf)

section part
variable {F : Type} [Field F] [NumberField F]

def part (S : RamanujanSelberg.RealIsobaricSum F) (I : Finset (Fin S.r)) : RamanujanSelberg.RealIsobaricSum F :=
  ⟨I.card, fun j => S.f (I.equivFin.symm j).1, fun _ => 0⟩

theorem part_sum {A : Type} [AddCommMonoid A] (S : RamanujanSelberg.RealIsobaricSum F) (I : Finset (Fin S.r)) (g : RamanujanSelberg.Form F → A) :
    ∑ j, g ((part S I).f j) = ∑ i ∈ I, g (S.f i) := by
  rw [← Finset.sum_coe_sort I]
  exact I.equivFin.symm.sum_comp fun i => g (S.f i.1)

theorem part_isSum {S : RamanujanSelberg.RealIsobaricSum F} (h : IsSum S) (I : Finset (Fin S.r)) : IsSum (part S I) :=
  ⟨fun _ => rfl, fun _ => h.2 _⟩

end part

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
variable {K : Type} [Field K] [NumberField K] [Algebra K M]
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

structure Frame (M K : Type) [Field M] [NumberField M] [IsGalois ℚ M] [Field K] [NumberField K] [Algebra K M] where
  c : Dat K
  nb : ℕ
  rk : IsPowerSumDatum (res M c) nb
  k : ℕ
  cc : Fin k → ℤ
  ξ : Fin k → RamanujanSelberg.Form M
  ξ1 : ∀ i, (ξ i).n = 1
  ξs : ∀ i, Sph (ξ i).φ
  Δ : Dat M
  hΔ : Δ = fun w m => ∑ i, (cc i : ℂ) * cuspFormDatum (ξ i) w m
  inv : Inv ℚ Δ
  cancel : ∀ b, IsVirtualSum b → EqAtAlmostAllPlaces (Δ * b) 0 → EqAtAlmostAllPlaces b 0
  rA : ℕ
  gA : Fin rA → RamanujanSelberg.Form M
  nA : Fin rA → ℤ
  gs : ∀ j, Sph (gA j).φ
  hA : EqAtAlmostAllPlaces (Δ * res M c) fun w m => ∑ j, (nA j : ℂ) * cuspFormDatum (gA j) w m
  cj : (M ≃ₐ[ℚ] M) → Fin rA → RamanujanSelberg.Form M
  cjs : ∀ γ j, Sph (cj γ j).φ
  cjd : ∀ γ j, EqAtAlmostAllPlaces (cuspFormDatum (cj γ j)) fun w m => cuspFormDatum (gA j) (gpl γ w) m

variable (D : Frame M K) (H : CorrespondenceInputs a ε r) (χ : RamanujanSelberg.Form K) (h1 : χ.n = 1) (hχ : Sph χ.φ) (S : RamanujanSelberg.RealIsobaricSum M) (hS : IsSum S)
  (hE : EqAtAlmostAllPlaces (isobaricSumDatum S * res M (cuspFormDatum χ)) (res M (ind ℚ (cuspFormDatum χ * D.c))))
include D H h1 hχ hS hE

def unramifiedMemberIndices (Z : Set (RamanujanSelberg.Pl M)) : Finset (Fin S.r) := Finset.univ.filter fun i => ∀ u ∈ Z, Unr u (S.f i).φ

theorem core (Z : Set (RamanujanSelberg.Pl M))
    (hξu : ∀ i, ∀ u ∈ Z, Unr u (D.ξ i).φ) (hgu : ∀ γ j, ∀ u ∈ Z, Unr u (D.cj γ j).φ)
    (hram : ∀ γ : M ≃ₐ[ℚ] M, (∃ x : K, γ (algebraMap K M x) ≠ algebraMap K M x) → ∀ ξ : RamanujanSelberg.Form M, ξ.n = 1 → Sph ξ.φ →
      ConjTw γ (res M (cuspFormDatum χ)) (res M (cuspFormDatum χ) * cuspFormDatum ξ) → ∃ u ∈ Z, ¬ Unr u ξ.φ) :
    EqAtAlmostAllPlaces (D.Δ * isobaricSumDatum (part S (unramifiedMemberIndices S Z))) (D.Δ * res M D.c) ∧ (part S (unramifiedMemberIndices S Z)).rank = D.nb := by
  obtain ⟨g0, g01, g0s, g0d⟩ := norm_form (M := M) H.main.norm H.base.dict χ h1 hχ
  obtain ⟨tw, dual, o, ho, hod⟩ := H.base.tw M
  obtain ⟨g', g's, g'n, g'd⟩ := dual g0 g0s
  choose g0c g0cs g0cn g0cd using fun γ : M ≃ₐ[ℚ] M => conj_form H.main.one H.base.dict γ g0 g0s
  choose ρ ρs ρn ρd using fun γ : M ≃ₐ[ℚ] M => tw (g0c γ) g' (g0cs γ) g's (g'n.trans g01)
  have hρ1 : ∀ γ, (ρ γ).n = 1 := fun γ => by rw [ρn, g0cn, g01]
  choose T Ts Tn Td using fun (γ : M ≃ₐ[ℚ] M) (j : Fin D.rA) => tw (D.cj γ j) (ρ γ) (D.cjs γ j) (ρs γ) (hρ1 γ)
  choose V Vs Vn Vd using fun (i : Fin D.k) (j : Fin S.r) => tw (S.f j) (D.ξ i) (hS.2 j) (D.ξs i) (D.ξ1 i)
  set A : Dat M := D.Δ * res M D.c with hAdef
  set α : Dat M := res M (cuspFormDatum χ) with hα
  have hss : EqAtAlmostAllPlaces (star (cuspFormDatum g0) * cuspFormDatum g0) 1 := star_mul_self g0 g01 g0s
  have hΔγ : ∀ γ : M ≃ₐ[ℚ] M, ∀ᶠ w in cofinite, ∀ m, 0 < m → D.Δ (gpl γ w) m = D.Δ w m := fun γ =>
    (D.inv γ).mono fun w hw m hm => hw (gpl γ w) rfl m hm
  have hρ : ∀ γ, EqAtAlmostAllPlaces (cuspFormDatum (ρ γ)) fun w m => star (α w m) * α (gpl γ w) m := fun γ => by
    refine ((((ρd γ).and (g0cd γ)).and (g'd.and g0d)).and (eventually_cofinite_ratGaloisPlace γ g0d)).mono fun w ⟨⟨⟨e1, e2⟩, e3, e4⟩, e5⟩ m hm => ?_
    rw [e1 m hm, Pi.mul_apply, Pi.mul_apply, e2 m hm, e3 m hm]
    simp only [Pi.star_apply, ← e4 m hm, ← e5 m hm]
    exact mul_comm _ _
  have hconj : ∀ γ, ConjTw γ α (α * cuspFormDatum (ρ γ)) := fun γ => by
    refine ((hρ γ).and (hss.and g0d)).mono fun w ⟨e1, e2, e3⟩ w' hw' m hm => ?_
    obtain rfl : w' = gpl γ w := HeightOneSpectrum.ext hw'
    have h := e2 m hm
    simp only [Pi.mul_apply, Pi.star_apply, Pi.one_apply, e3 m hm] at h
    rw [Pi.mul_apply, Pi.mul_apply, e1 m hm, ← mul_assoc, mul_comm (α w m), h, one_mul]
  have hid : ∀ᶠ w in cofinite, ∀ m, 0 < m →
      (Module.finrank K M : ℂ) * isobaricSumDatum S w m = ∑ γ, cuspFormDatum (ρ γ) w m * res M D.c (gpl γ w) m := by
    refine (((hE.and (good_places M K)).and (hss.and g0d)).and (eventually_all.2 hρ)).mono
      fun w ⟨⟨⟨eE, he⟩, e2, e3⟩, eρ⟩ m hm => ?_
    have h := e2 m hm
    simp only [Pi.mul_apply, Pi.star_apply, Pi.one_apply, e3 m hm] at h
    have hg := gal_tower w he (cuspFormDatum χ * D.c) m
    rw [← eE m hm, Pi.mul_apply, Pi.mul_apply] at hg
    calc (Module.finrank K M : ℂ) * isobaricSumDatum S w m
        = star (α w m) * ((Module.finrank K M : ℂ) * (isobaricSumDatum S w m * α w m)) := by
          linear_combination (-((Module.finrank K M : ℂ) * isobaricSumDatum S w m)) * h
      _ = _ := by
          rw [← hg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [eρ γ m hm, mul_assoc]
          rfl
  have hTd : ∀ γ j, EqAtAlmostAllPlaces (cuspFormDatum (T γ j)) fun w m => cuspFormDatum (ρ γ) w m * cuspFormDatum (D.gA j) (gpl γ w) m := fun γ j =>
    ((Td γ j).and (D.cjd γ j)).mono fun w ⟨e1, e2⟩ m hm => by
      rw [e1 m hm, Pi.mul_apply, Pi.mul_apply, e2 m hm, mul_comm]
  let ι := (Fin D.k × Fin S.r) ⊕ ((M ≃ₐ[ℚ] M) × Fin D.rA)
  let f : ι → RamanujanSelberg.Form M := Sum.elim (fun p => V p.1 p.2) fun p => T p.1 p.2
  let co : ι → ℂ := Sum.elim (fun p => (Module.finrank K M : ℂ) * D.cc p.1) fun p => -(D.nA p.2 : ℂ)
  have hfs : ∀ i, Sph (f i).φ := fun i => by cases i <;> simp [f, Vs, Ts]
  have hrel : EqAtAlmostAllPlaces (fun w m => ∑ i, co i * cuspFormDatum (f i) w m) 0 := by
    refine (((hid.and (eventually_all.2 hΔγ)).and (eventually_all.2 fun γ => eventually_cofinite_ratGaloisPlace γ D.hA)).and
      ((eventually_all.2 fun i => eventually_all.2 (Vd i)).and (eventually_all.2 fun γ => eventually_all.2 (hTd γ)))).mono
      fun w ⟨⟨⟨eid, eΔ⟩, eA⟩, eV, eT⟩ m hm => ?_
    have hl : ∑ p : Fin D.k × Fin S.r, ((Module.finrank K M : ℂ) * D.cc p.1) * cuspFormDatum (V p.1 p.2) w m =
        D.Δ w m * ((Module.finrank K M : ℂ) * isobaricSumDatum S w m) := by
      rw [Fintype.sum_prod_type, isobaricDatum_apply_eq_sum_of_unitary hS.1, D.hΔ]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [eV i j m hm, Pi.mul_apply, Pi.mul_apply]
      ring
    have hr : ∑ p : (M ≃ₐ[ℚ] M) × Fin D.rA, -(D.nA p.2 : ℂ) * cuspFormDatum (T p.1 p.2) w m =
        -(D.Δ w m * ((Module.finrank K M : ℂ) * isobaricSumDatum S w m)) := by
      rw [eid m hm, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun γ _ => ?_
      have h := eA γ m hm
      simp only [Pi.mul_apply, eΔ γ m hm] at h
      calc ∑ j, -(D.nA j : ℂ) * cuspFormDatum (T γ j) w m
          = -(cuspFormDatum (ρ γ) w m * ∑ j, (D.nA j : ℂ) * cuspFormDatum (D.gA j) (gpl γ w) m) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ => by rw [eT γ j m hm]; ring
        _ = _ := by rw [← h]; ring
    show ∑ i, co i * cuspFormDatum (f i) w m = 0
    rw [Fintype.sum_sum_type]
    simp only [co, f, Sum.elim_inl, Sum.elim_inr]
    rw [hl, hr]
    ring
  let P : RamanujanSelberg.Form M → Prop := fun g => ∀ u ∈ Z, Unr u g.φ
  have hres := ae_zero_restrict_near_closed H.base.smo f co hfs hrel P fun i j hij h u hu =>
    (unr_near H (hfs i) (hfs j) hij u).1 (h u hu)
  have hPV : ∀ i j, P (V i j) ↔ j ∈ unramifiedMemberIndices S Z := fun i j => by
    have e : EqAtAlmostAllPlaces (cuspFormDatum (V i j)) (cuspFormDatum (D.ξ i) * cuspFormDatum (S.f j)) :=
      (Vd i j).mono fun w hw m hm => (hw m hm).trans (mul_comm _ _)
    simp only [unramifiedMemberIndices, Finset.mem_filter, Finset.mem_univ, true_and, P]
    exact forall₂_congr fun u hu => twist_swap H (hS.2 j) (D.ξs i) (D.ξ1 i) (Vs i j) (Vd i j) (hξu i u hu)
  have hPT : ∀ γ j, P (T γ j) ↔ ∀ x : K, γ (algebraMap K M x) = algebraMap K M x := fun γ j => by
    refine ⟨fun h x => ?_, fun h u hu => ?_⟩
    · by_contra hx
      obtain ⟨u, hu, hn⟩ := hram γ ⟨x, hx⟩ (ρ γ) (hρ1 γ) (ρs γ) (hconj γ)
      exact hn ((twist_unr H (D.cjs γ j) (ρs γ) (hρ1 γ) (Ts γ j) (Td γ j) (hgu γ j u hu)).1 (h u hu))
    · refine (unr_near H (Ts γ j) (D.cjs γ j) ?_ u).2 (hgu γ j u hu)
      refine ((((hρ γ).and (Td γ j)).and (hss.and g0d))).mono fun w ⟨⟨e1, e2⟩, e3, e4⟩ m hm => ?_
      have h' := e3 m hm
      simp only [Pi.mul_apply, Pi.star_apply, Pi.one_apply, e4 m hm] at h'
      rw [e2 m hm, Pi.mul_apply, Pi.mul_apply, e1 m hm]
      show _ * (star (α w m) * α (gpl γ w) m) = _
      rw [show α (gpl γ w) m = α w m from res_ratGaloisPlace_of_fixes γ h (cuspFormDatum χ) w m, h', mul_one]
  have hI : EqAtAlmostAllPlaces (D.Δ * isobaricSumDatum (part S (unramifiedMemberIndices S Z))) A := by
    refine (((hres.and (eventually_all.2 fun i => eventually_all.2 (Vd i))).and
      (eventually_all.2 fun γ => eventually_all.2 (hTd γ))).and ((eventually_all.2 hΔγ).and
      ((eventually_all.2 fun γ => eventually_cofinite_ratGaloisPlace γ D.hA).and ((eventually_all.2 hρ).and (hss.and g0d))))).mono
      fun w ⟨⟨⟨e0, eV⟩, eT⟩, eΔ, eA, eρ, e3, e4⟩ m hm => ?_
    have h' := e3 m hm
    simp only [Pi.mul_apply, Pi.star_apply, Pi.one_apply, e4 m hm] at h'
    have h : ∑ i : (Fin D.k × Fin S.r) ⊕ ((M ≃ₐ[ℚ] M) × Fin D.rA),
        (if P (f i) then co i else 0) * cuspFormDatum (f i) w m = 0 := e0 m hm
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, co, f, Sum.elim_inl, Sum.elim_inr, hPV, hPT,
      ite_mul, zero_mul, Pi.zero_apply] at h
    rw [show (∑ i : Fin D.k, ∑ j : Fin S.r,
        if j ∈ unramifiedMemberIndices S Z then (Module.finrank K M : ℂ) * D.cc i * cuspFormDatum (V i j) w m else 0) =
        (Module.finrank K M : ℂ) * (D.Δ w m * isobaricSumDatum (part S (unramifiedMemberIndices S Z)) w m) from ?_,
      show (∑ γ : M ≃ₐ[ℚ] M, ∑ j : Fin D.rA, if (∀ x : K, γ (algebraMap K M x) = algebraMap K M x) then
        -(D.nA j : ℂ) * cuspFormDatum (T γ j) w m else 0) = -((Module.finrank K M : ℂ) * A w m) from ?_] at h
    · have hne : (Module.finrank K M : ℂ) ≠ 0 := by
        have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
        exact_mod_cast (Module.finrank_pos (R := K) (M := M)).ne'
      exact mul_left_cancel₀ hne (add_neg_eq_zero.1 h)
    · rw [← fix_card (M := M) (K := K), ← nsmul_eq_mul, ← smul_neg, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ _ => ?_
      split_ifs with hγ
      · have hA' := eA γ m hm
        simp only [Pi.mul_apply, eΔ γ m hm, res_ratGaloisPlace_of_fixes γ hγ] at hA'
        have e1 : cuspFormDatum (ρ γ) w m = 1 := by
          rw [eρ γ m hm]
          show star (α w m) * α (gpl γ w) m = 1
          rw [show α (gpl γ w) m = α w m from res_ratGaloisPlace_of_fixes γ hγ (cuspFormDatum χ) w m]
          exact h'
        rw [hAdef, Pi.mul_apply, Pi.mul_apply, hA', ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [eT γ j m hm]; dsimp only; rw [e1]; ring
      · simp
    · rw [isobaricDatum_apply_eq_sum_of_unitary (part_isSum hS _).1, part_sum S _ (fun g => cuspFormDatum g w m), Finset.mul_sum, Finset.mul_sum,
        Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ unramifiedMemberIndices S Z)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ j ∈ unramifiedMemberIndices S Z) fun j hj =>
        Finset.sum_eq_zero fun i _ => if_neg (Finset.mem_filter.1 hj).2, add_zero, Finset.filter_univ_mem]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [D.hΔ, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_pos hj, eV i j m hm, Pi.mul_apply, Pi.mul_apply]
      ring
  refine ⟨hI, ?_⟩
  set U := part S (unramifiedMemberIndices S Z)
  have hU : IsSum U := part_isSum hS _
  choose R Rs Rn Rd using fun (γ : M ≃ₐ[ℚ] M) (j : Fin U.r) => conj_form H.main.one H.base.dict γ (U.f j) (hU.2 j)
  choose W Ws Wn Wd using fun (γ : M ≃ₐ[ℚ] M) (j : Fin U.r) => tw (R γ j) (ρ γ) (Rs γ j) (ρs γ) (hρ1 γ)
  have hvirt : IsVirtualSum (fun w m => (Module.finrank K M : ℂ) * isobaricSumDatum S w m - ∑ γ, cuspFormDatum (ρ γ) w m * isobaricSumDatum U (gpl γ w) m) := by
    refine virtual_of_ae_eq_int_combination (Sum.elim S.f fun p : (M ≃ₐ[ℚ] M) × Fin U.r => W p.1 p.2)
      (Sum.elim (fun _ => (Module.finrank K M : ℤ)) fun _ => -1) (fun i => by cases i <;> simp [hS.2, Ws])
      (((eventually_all.2 fun γ => eventually_all.2 (Rd γ)).and (eventually_all.2 fun γ => eventually_all.2 (Wd γ))).mono
        fun w ⟨eR, eW⟩ m hm => ?_)
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, isobaricDatum_apply_eq_sum_of_unitary hS.1, isobaricDatum_apply_eq_sum_of_unitary hU.1,
      Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    push_cast
    refine congrArg _ (Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [eW γ j m hm, Pi.mul_apply, Pi.mul_apply, eR γ j m hm]
    ring
  have h0 := D.cancel _ hvirt (((hid.and (eventually_all.2 fun γ => eventually_cofinite_ratGaloisPlace γ hI)).and (eventually_all.2 hΔγ)).mono
    fun w ⟨⟨eid, eI⟩, eΔ⟩ m hm => by
      rw [Pi.mul_apply, Pi.mul_apply, eid m hm, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_eq_zero fun γ _ => ?_
      have h := eI γ m hm
      simp only [hAdef, Pi.mul_apply, eΔ γ m hm] at h
      linear_combination (-cuspFormDatum (ρ γ) w m) * h)
  have k1 : IsPowerSumDatum (fun w m => ∑ γ : M ≃ₐ[ℚ] M, cuspFormDatum (ρ γ) w m * isobaricSumDatum U (gpl γ w) m) (∑ _γ : M ≃ₐ[ℚ] M, U.rank) :=
    rk_sum _ _ fun γ => rk_mul (hρ1 γ ▸ rk_form _ (ρs γ)) (isPowerSumDatum_comp_ratGaloisPlace γ (isPowerSumDatum_isobaricDatum_rank U hU))
  have k2 : IsPowerSumDatum (fun w m => ∑ γ : M ≃ₐ[ℚ] M, cuspFormDatum (ρ γ) w m * res M D.c (gpl γ w) m) (∑ _γ : M ≃ₐ[ℚ] M, D.nb) :=
    rk_sum _ _ fun γ => rk_mul (hρ1 γ ▸ rk_form _ (ρs γ)) (isPowerSumDatum_comp_ratGaloisPlace γ D.rk)
  have k3 := rk_unique (rk_ae ((h0.and hid).mono fun w ⟨e0, e1⟩ m hm => (sub_eq_zero.1 (e0 m hm)).symm.trans (e1 m hm)) k1) k2
  simpa using k3

end ArtinGaloisProofs.UnramifiedTensorGaloisPlaces
