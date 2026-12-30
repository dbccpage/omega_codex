import Gln.ArtinConjecture.GaloisFields.Families.RamifiedDescent.GroupLemmas
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.TotallyRamifiedTowerDescent
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine)
open ArtinGalois.Fam
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LF (deg)
open ArtinGaloisProofs.F8T_tower

def cval {x : LocalCorrespondence.LF} (U : WD x 1) : x.W →* ℂˣ :=
  MonoidHom.mk' (fun u => Units.mk0 (U.ρ u 0 0) (ArtinGaloisProofs.CyclicTowerPrimeRefinement.character_entry_ne_zero U u)) fun a b =>
    Units.ext (ArtinGaloisProofs.CyclicTowerPrimeRefinement.character_entry_mul U a b)

theorem pull_over {A C : Fld} [NumberField A] [NumberField C] (h : A ≤ C) {v : RamanujanSelberg.Pl A} {w : RamanujanSelberg.Pl C}
    (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : EOv h e) {j : Qb →+* (lf w).Kb} (hj : RegularReciprocity.St.Over w j) :
    RegularReciprocity.St.Over v (e.b.symm.toRingHom.comp j) := fun a => by
  show e.b.symm (j (a : Qb)) = _
  rw [RingEquiv.symm_apply_eq, e.comm, he a]
  exact hj (IntermediateField.inclusion h a)

theorem lift_top {A C : Fld} [NumberField A] [NumberField C] (hL : LocalCorrespondence.LLC) (h : A ≤ C) {v : RamanujanSelberg.Pl A} {u : RamanujanSelberg.Pl C}
    (e : LocalCorrespondence.Ext (lf v) (lf u)) (he : EOv h e) {k : ℕ} (hq : (lf u).q = (lf v).q ^ k) (hk : 0 < k)
    {j : Qb →+* (lf u).Kb} (hj : RegularReciprocity.St.Over u j) {w : (lf v).W} {g : AbsGaloisRat}
    (hg : RegularReciprocity.St.IsWeilGroupImage (e.b.symm.toRingHom.comp j) w g) (hg2 : g ∈ Gal C) (hw : deg w = 0) :
    ∃ w' : (lf u).W, deg w' = 0 ∧ e.Im w' w := by
  let τ : (lf u).Kb ≃+* (lf u).Kb := (e.b.symm.trans w.1.1.toRingEquiv).trans e.b
  have τ_apply : ∀ z, τ (e.b z) = e.b (w.1.1 z) := fun z => by
    show e.b (w.1.1 (e.b.symm (e.b z))) = _
    rw [e.b.symm_apply_apply]
  have hτK : ∀ z : C, τ (algebraMap _ _ (algebraMap C (lf u).K z)) = algebraMap _ _ (algebraMap C (lf u).K z) := fun z => by
    rw [← hj z]
    show e.b (w.1.1 (e.b.symm (j (z : Qb)))) = j (z : Qb)
    rw [show w.1.1 (e.b.symm (j (z : Qb))) = e.b.symm (j (g (z : Qb))) from (hg (z : Qb)).symm,
      gal_iff.1 hg2 _ z.2, e.b.apply_symm_apply]
  letI := e.f.toAlgebra
  haveI : ContinuousSMul (lf v).K (lf u).K := continuousSMul_of_algebraMap _ _ e.cont
  let b := Module.finBasis ℚ C
  let S : Submodule (lf v).K (lf u).K :=
    Submodule.span (lf v).K (Set.range fun n => algebraMap C (lf u).K (b n))
  have hS : ∀ z : C, algebraMap C (lf u).K z ∈ S := fun z => by
    rw [← b.sum_repr z, map_sum]
    refine sum_mem fun n _ => ?_
    rw [Algebra.smul_def, map_mul, show algebraMap C (lf u).K (algebraMap ℚ C (b.repr z n)) =
      algebraMap (lf v).K (lf u).K (algebraMap A (lf v).K (algebraMap ℚ A (b.repr z n))) by
        simp only [eq_ratCast, map_ratCast], ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  haveI : FiniteDimensional (lf v).K S := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hST : ∀ c, c ∈ S := fun c =>
    (Submodule.closed_of_finiteDimensional S).closure_subset_iff.2
      (Set.range_subset_iff.2 hS) (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 C) C u c)
  have hτ : ∀ c : (lf u).K, τ (algebraMap _ _ c) = algebraMap _ _ c := fun c => by
    induction hST c using Submodule.span_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact hτK (b n)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, map_mul, hx]
      congr 1
      show τ (algebraMap _ _ (e.f a)) = algebraMap _ _ (e.f a)
      rw [← e.comm, τ_apply, w.1.1.commutes]
  let σ : (lf u).Kb ≃ₐ[(lf u).K] (lf u).Kb := AlgEquiv.ofRingEquiv (f := τ) hτ
  obtain ⟨Φ, hΦ⟩ := (hL.2.1.1 (lf u)).2.2
  have hgen : ((σ * (Φ⁻¹).1.1, Multiplicative.ofAdd (1 : ℤ)) :
      ((lf u).Kb ≃ₐ[(lf u).K] (lf u).Kb) × Multiplicative ℤ) ∈ (lf u).W := by
    refine Subgroup.subset_closure ⟨rfl, fun ζ m hm hz => ?_⟩
    show σ ((Φ⁻¹).1.1 ζ) = _
    have h1 : (Φ⁻¹).1.1 ζ = ζ ^ (lf u).q := by
      have h0 := (AlgebraicClosurePlaces.weilGroup_apply_of_pow_q_pow_eq_self Φ hm hz).2 hΦ
      conv_lhs => rw [← h0]
      exact Φ.1.1.symm_apply_apply _
    have hfix : σ ζ = ζ := by
      show τ ζ = ζ
      have hz' : e.b.symm ζ ^ (lf v).q ^ (k * m) = e.b.symm ζ := by
        rw [← map_pow, pow_mul, ← hq, hz]
      conv_lhs => rw [← e.b.apply_symm_apply ζ]
      rw [τ_apply, (AlgebraicClosurePlaces.weilGroup_apply_of_pow_q_pow_eq_self w (Nat.mul_pos hk hm) hz').1 hw, e.b.apply_symm_apply]
    rw [h1, map_pow, hfix]
  refine ⟨⟨_, hgen⟩ * Φ, ?_, fun z => ?_⟩
  · show Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ) * Φ.1.2) = 0
    rw [toAdd_mul, toAdd_ofAdd]
    have : Φ.1.2.toAdd = -1 := hΦ
    omega
  · show e.b (w.1.1 z) = σ ((Φ⁻¹).1.1 (Φ.1.1 (e.b z)))
    rw [show (Φ⁻¹).1.1 (Φ.1.1 (e.b z)) = e.b z from Φ.1.1.symm_apply_apply _]
    exact (τ_apply z).symm

variable {f n : ℕ} {K K' : Fld} [NumberField K']

def Q (w' : RamanujanSelberg.Pl K') (φ' : RamanujanSelberg.G K' n → ℂ) (C : Fld) [NumberField C] (hC : C ≤ K') (φC : RamanujanSelberg.G C n → ℂ) : Prop :=
  Toral (pu hC w') φC ∧ T3 hC φC φ'

theorem struct (hI : AutomorphicInputs) (hn : 0 < n) (hf : 0 < f) (hc : ArtinGalois.Data.CycExt f K K') [NumberField K] {w' : RamanujanSelberg.Pl K'}
    (hin : ∀ P, Lies P (pu hc.1 w') → ∀ s ∈ Gal K, ∃ s' ∈ Ine P ⊓ Gal K, s'⁻¹ * s ∈ Gal K')
    {φ' : RamanujanSelberg.G K' n → ℂ} (hφ' : IsAlmostSphericalCuspForm φ') (hu : ∃ a, SatAt w' φ' a) {C : Fld} [NumberField C] (hK : K ≤ C) (hC : C ≤ K')
    {φC : RamanujanSelberg.G C n → ℂ} (hQ : Q w' φ' C hC φC) {ar ε r} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) (V : WD (lf (pu hC w')) n)
    (hV : ArtinGalois.Aut.HasFiniteLocalParameter r (pu hC w') φC V) :
    ∃ U : Fin n → WD (lf (pu hC w')) 1, WD.IsSum U 0 V ∧ ∀ k, ∃ θ : Gal K →* ℂˣ,
      (∀ g : Gal K, g.1 ∈ Gal K' → θ g = 1) ∧ ∀ (i : Qb →+* (lf (pu hC w')).Kb) u s, RegularReciprocity.St.Over (pu hC w') i →
        deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i u s → (U k).ρ u 0 0 = galoisCharacterValue θ s := by
  obtain ⟨hT, h3⟩ := hQ
  obtain ⟨U, hU⟩ := hT ar ε r hL V hV
  refine ⟨U, hU, fun k => ?_⟩
  obtain ⟨e, he⟩ := exists_over_ext hC w'
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.e_loc3.over_ex w'
  have hi0 := pull_over hC e he hj
  obtain ⟨⟨V2, hV2⟩, -, hsat⟩ := (hI.smo K' n φ' hn hφ').1 ar ε r hL w'
  obtain ⟨a, ha⟩ := hu
  have hur : V2.Unr := ((hsat V2 a hV2).1 ha).1
  obtain ⟨X, -, hr⟩ := (h3 _ w' rfl hT).2 ar ε r hL e he V V2 hV hV2
  have hker : ∀ u, deg u = 0 → (img hi0 u).1 ∈ Gal K' → cval (U k) u = 1 := fun u hu hg => by
    obtain ⟨u', hu', him⟩ := lift_top hI.llc hC e he (liesOverWithResidueDegree_pu hC w').2 (residueDegree_pos₄ hC w') hj (img_spec hi0 u) hg hu
    have h1 := hr u' u him
    rw [ArtinGaloisProofs.DegreeOneTowerBaseChange.rho_one hur.2 hu', one_mul] at h1
    exact Units.ext (sum_one hU (X.isUnit.mul_eq_left.1 h1.symm) k)
  have hgK : Gal C ≤ Gal K := gal_anti hK
  have hKC : Gal K' ≤ Gal C := gal_anti hC
  have hsur : ∀ s : Gal C, ∃ u, deg u = 0 ∧ (img hi0 u).1⁻¹ * s.1 ∈ Gal K' := fun s => by
    obtain ⟨P, hP⟩ := exists_lies (pu hC w')
    have hP0 : Lies P (pu hc.1 w') := by
      have := under_lies hK hP
      rwa [(pu_pu_and_dg_mul_dg hK hC w').1] at this
    obtain ⟨s', hs', hss⟩ := hin P hP0 s.1 (hgK s.2)
    have hsC : s' ∈ Gal C := by
      have := mul_mem s.2 (inv_mem (hKC hss))
      simpa [_root_.mul_inv_rev] using this
    obtain ⟨i1, hi1, -, hlift⟩ := ArtinGaloisProofs.InertiaWeilLift.loc_lift P hP.1 (pu hC w') hP.2.symm
    obtain ⟨u, hu, him⟩ := hlift s' ⟨hs'.1, hsC⟩
    obtain ⟨τ, hτ, hτi⟩ := over_conj hi0 hi1
    refine ⟨u, hu, ?_⟩
    rw [ArtinGaloisProofs.e_loc3.img_uniq (img_spec hi0 u) (img_conj hτi him)]
    have := mul_mem (comm_mem hc hs'.2 (inv_mem (hgK hτ))) hss
    simpa [_root_.mul_inv_rev, mul_assoc] using this
  choose L hL0 hL1 using hsur
  have huniq : ∀ (s : AbsGaloisRat) u v, deg u = 0 → deg v = 0 → (img hi0 u).1⁻¹ * s ∈ Gal K' →
      (img hi0 v).1⁻¹ * s ∈ Gal K' → cval (U k) u = cval (U k) v := fun s u v hu hv h1 h2 => by
    have h : cval (U k) (u⁻¹ * v) = 1 := by
      refine hker _ ?_ ?_
      · simp only [LocalCorrespondence.LF.deg, Subgroup.coe_mul, Subgroup.coe_inv, Prod.snd_mul, Prod.snd_inv, toAdd_mul, toAdd_inv] at *
        omega
      · show (weilToGaloisHom hi0 (u⁻¹ * v)).1 ∈ Gal K'
        rw [map_mul, map_inv]
        show (img hi0 u).1⁻¹ * (img hi0 v).1 ∈ Gal K'
        have := mul_mem h1 (inv_mem h2)
        simpa [_root_.mul_inv_rev, mul_assoc] using this
    rwa [map_mul, map_inv, inv_mul_eq_one] at h
  let ηC : Gal C →* ℂˣ := MonoidHom.mk' (fun s => cval (U k) (L s)) fun a b => by
    rw [← map_mul]
    refine huniq (a * b : Gal C).1 _ _ (hL0 _) ?_ (hL1 _) ?_
    · have ha := hL0 a
      have hb := hL0 b
      simp only [LocalCorrespondence.LF.deg, Subgroup.coe_mul, Prod.snd_mul, toAdd_mul] at *
      omega
    · show (weilToGaloisHom hi0 (L a * L b)).1⁻¹ * (a.1 * b.1) ∈ Gal K'
      rw [map_mul]
      show ((img hi0 (L a)).1 * (img hi0 (L b)).1)⁻¹ * (a.1 * b.1) ∈ Gal K'
      have := mul_mem (gal_norm hc (hgK (img hi0 (L b)).2) (hL1 a)) (hL1 b)
      simpa [_root_.mul_inv_rev, mul_assoc] using this
  have hηC : ∀ g : Gal C, g.1 ∈ Gal K' → ηC g = 1 := fun g hg =>
    (huniq g.1 (L g) 1 (hL0 g) rfl (hL1 g) (by
      show (weilToGaloisHom hi0 1).1⁻¹ * g.1 ∈ Gal K'
      simpa using hg)).trans (map_one _)
  obtain ⟨θ, hθ1, hθ2⟩ := ext_char hf hc hK hC ηC hηC
  refine ⟨θ, hθ1, fun i u s hi hu hs => ?_⟩
  obtain ⟨τ, hτ, hτi⟩ := over_conj hi0 hi
  have e1 : (img hi0 u).1 = τ * s * τ⁻¹ := ArtinGaloisProofs.e_loc3.img_uniq (img_spec hi0 u) (img_conj hτi hs)
  have hsC : s ∈ Gal C := by
    rw [← ArtinGaloisProofs.e_loc3.img_uniq (img_spec hi u) hs]
    exact (img hi u).2
  have e2 : cval (U k) u = ηC (img hi0 u) := huniq (img hi0 u).1 _ _ hu (hL0 _) (by simp) (hL1 _)
  have e3 : ηC (img hi0 u) = θ ⟨s, hgK hsC⟩ := by
    rw [← hθ2 _ (hgK (img hi0 u).2),
      show (⟨(img hi0 u).1, hgK (img hi0 u).2⟩ : Gal K) = ⟨τ, hgK hτ⟩ * ⟨s, hgK hsC⟩ * ⟨τ, hgK hτ⟩⁻¹ from Subtype.ext e1,
      map_mul, map_mul, map_inv, mul_comm (θ ⟨τ, hgK hτ⟩), mul_inv_cancel_right]
  rw [galoisCharacterValue, dif_pos (hgK hsC)]
  exact congrArg Units.val (e2.trans e3)

end ArtinGaloisProofs.TotallyRamifiedTowerDescent
