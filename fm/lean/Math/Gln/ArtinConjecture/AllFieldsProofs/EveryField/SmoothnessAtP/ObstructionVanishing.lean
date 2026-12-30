import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.CoboundaryCriterion
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.PoitouTateDuality
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA DiscreteCohomology Filter IsLocalRing Function

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem conj_zero {X : Type} [AddCommGroup X] {R : Type} [CommRing R] [Module R X] (χ : D.K.G → R) (χ1 : ∀ g, D.K.ε g = 1 → χ g = 1)
    (χmul : ∀ g h, χ (g * h) = χ g * χ h) (y : D.K.G → X) (mul : ∀ g h, y (g * h) = y g + χ g • y h) {g : D.K.G}
    (e : D.K.ε g = 1) (hy : y g = 0) (h : D.K.G) : y (h * g * h⁻¹) = 0 := by
  have y1 : y 1 = 0 := by
    have := mul 1 1
    rw [one_mul, show χ 1 = 1 from χ1 1 (map_one _), one_smul] at this
    exact left_eq_add.1 this
  rw [mul, mul, hy, smul_zero, add_zero, χmul, χ1 g e, mul_one, ← mul, mul_inv_cancel, y1]

theorem solve_far (A : D.Cls) :
    ∀ᶠ S in far A, ∀ (B κ : Type) [CommRing B] [IsCNL B] [IsDomain B] [Field κ] [CharZero κ] [Algebra B κ] [IsFractionRing B κ],
      ((p : B) ∈ maximalIdeal B) → ∀ (m : ℕ) (v : Fin m → Place p), IsReps D.K.K S.set v →
        ∀ c t x y, Sha.IsLocallyTrivialisedCocycle S.set v {i | v i ∈ pPlaces p} (Representation.trivial B D.K.K.toSubgroup κ) c t x y →
          ∃ u m, Sha.Solves S.set v {i | v i ∈ pPlaces p} (Representation.trivial B D.K.K.toSubgroup κ) 1 c t u m := by
  obtain ⟨Q, hQA, hQ⟩ := exists_Q A (⊥ : A.Level).1
  filter_upwards [far_isLevel (A := A), (Filter.eventually_all_finset Q).2 fun w hw => StableLevel.far_mem (A := A) (hQA w hw)]
    with T hT hTQ
  intro B κ _ _ _ _ _ _ _ hp m v hv c t x y hO
  set Z := {i | v i ∈ pPlaces p} with hZ
  let ρ : MatRep D.K.K.toSubgroup (Fin 1) B := 1
  have hK : TotallyComplex D.K.K.toSubgroup := D.E.complex.mono D.K.le
  have hS : IsLevel D.K.K.toSubgroup T.set := T.isLevel
  have hpn : (p : B) ∈ nonunits B := (mem_maximalIdeal _).1 hp
  have hρ : ρ.IsRep B T.set := ⟨hpn, fun i j => IsCont.const _, fun _ _ => rfl⟩
  have hρt : (ρ.tate B).IsRep B T.set := hρ.tate hS.pPlaces_subset
  have hne : Nonempty (ℤ_[p] →+* B) := padicHom_nonempty hp
  let f : ℤ_[p] →+* B := hne.some
  have eχ (g : D.K.K.toSubgroup) : (epsChar D.K.K.toSubgroup B B g : B) = f (D.K.ε g) := by
    simp only [epsChar, dif_pos hne]; rfl
  have tens (g : D.K.K.toSubgroup) (z : Fin 1 → κ) : ρ.tensor κ g z = z := by
    simp [ρ, MatRep.tensor, matVecLin, matVec_one]
  have tate_apply (g : D.K.K.toSubgroup) (z : Fin 1 → κ) : (ρ.tate B).tensor κ g z = fun _ => f (D.K.ε g) • z 0 := by
    funext i
    simp [ρ, MatRep.tate, MatRep.twist, MatRep.dual, MatRep.tensor, matVecLin, mvec, eχ, Fin.fin_one_eq_zero i]
  have hχ : IsCont B fun g : D.K.G => f (D.K.ε g) := by
    have := isCont_epsChar (K := D.K.K.toSubgroup) (R := B) hp
    simpa only [eχ] using this
  have split (w : Place p) (hw : w ∈ A.set) (g : D.K.G) (hg : (g : 𝔾 p) ∈ w.D) : D.K.ε g = 1 := (A.split w hw hg).2
  have H : ∀ y0, IsContCocycle B ((ρ.tate B).tensor κ) (inertiaOff D.K.K.toSubgroup T.set) y0 →
      (∀ i ∉ Z, y0 ∈ B1 ((ρ.tate B).tensor κ) (v i).D) → y0 ∈ B1 ((ρ.tate B).tensor κ) ⊤ := by
    intro y0 hy hl
    let ys : D.K.G → κ := fun g => y0 g 0
    have mul (g h : D.K.G) : ys (g * h) = ys g + f (D.K.ε g) • ys h := by
      have := congrFun (hy.mul g h) 0
      rw [Pi.add_apply, tate_apply] at this
      exact this
    have cont : IsCont B ys := hy.cont.map (LinearMap.proj 0)
    have locA (w : Place p) (hw : w ∈ T.set) (hwp : w ∉ pPlaces p) (g : D.K.G) (hg : (g : 𝔾 p) ∈ w.D) : ys g = 0 := by
      obtain ⟨i, h, hh, rfl⟩ := hv.surj w hw
      have hi : v i ∉ pPlaces p := fun e => hwp (by simpa [pPlaces] using e)
      have hA : v i ∈ A.set := (hT.1.mem (v i) (hv.mem i)).resolve_left hi
      obtain ⟨x0, hx0⟩ := hl i hi
      let hk : D.K.G := ⟨h, hh⟩
      have hg' : ((hk⁻¹ * g * hk : D.K.G) : 𝔾 p) ∈ (v i).D := by
        rw [Place.mem_D_smul] at hg; simpa [hk] using hg
      have e' := split _ hA _ hg'
      have y' : ys (hk⁻¹ * g * hk) = 0 := by
        have := congrFun (hx0 _ hg') 0
        rw [tate_apply, e'] at this
        simpa using this
      have := conj_zero (fun g => f (D.K.ε g)) (fun g e => by simp [e]) (fun g h => by simp [map_mul]) ys mul e' y' hk
      simpa [mul_assoc] using this
    have ram (w : Place p) (hwp : w ∉ pPlaces p) (g : D.K.G) (hg : (g : 𝔾 p) ∈ w.I) : ys g = 0 := by
      by_cases hw : w ∈ T.set
      · exact locA w hw hwp g (w.I_le_D hg)
      · exact congrFun (hy.unr g ⟨w, hw, hg⟩) 0
    have fr (w : D.K.Prime) (hw : w ∈ Q) : ys (frob w) = 0 :=
      locA _ ((T.mem_primes).1 (hTQ w hw)) (A.moving _ (hQA w hw)).not_mem_pPlaces _ (Subgroup.mem_subgroupOf.1 (frob_mem w))
    have fre (w : D.K.Prime) (hw : w ∈ Q) : D.K.ε (frob w) = 1 := split _ (hQA w hw) _ (Subgroup.mem_subgroupOf.1 (frob_mem w))
    obtain ⟨x1, hx1⟩ := vanish (⊥ : A.Level).1 Q hQ hp f hχ ys mul cont ram fr fre
    refine ⟨fun _ => x1, fun g _ => ?_⟩
    funext i
    rw [Pi.sub_apply, tate_apply, Fin.fin_one_eq_zero i]
    exact hx1 g
  obtain ⟨k, k0, kill⟩ := Sha.exists_kills (ρ := ρ.tate B) (Z := Z) (v := v) hK hS hρt κ H
  let ι1 : κ →ₗ[B] (Fin 1 → κ) := LinearMap.pi fun _ => LinearMap.id
  have hO' : Sha.IsLocallyTrivialisedCocycle T.set v Z (ρ.tensor κ) (fun a b _ => c a b) (fun i a _ => t i a) (fun i _ => x i) (fun i _ => y i) := by
    refine ⟨hO.cont.map ι1, fun a b d => ?_, fun a b j hj => ⟨funext fun _ => (hO.unr a b j hj).1, funext fun _ => (hO.unr a b j hj).2⟩,
      fun i => (hO.tcont i).map ι1, fun i => (hO.loc i).imp (fun e a b ha hb => ?_) fun ⟨n, τ, φ, d, e⟩ => ⟨n, τ, φ, d, ?_⟩⟩
    · rw [tens]; funext _; exact hO.rel a b d
    · rw [tens]; funext _; exact e a b ha hb
    · rw [tens, tens]; funext _; exact e
  obtain ⟨u, m', hs⟩ := hO'.solve hK hS hv hρ kill
  have hk : algebraMap B κ k ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B κ)).2 k0
  refine ⟨fun g => (algebraMap B κ k)⁻¹ * u g 0, fun i => (algebraMap B κ k)⁻¹ * m' i 0,
    (hs.cont.map (LinearMap.proj 0)).map (LinearMap.mulLeft B (algebraMap B κ k)⁻¹), fun a j hj => by simp only [hs.unr a j hj],
    fun a b => ?_, fun i hi g hg => ?_⟩
  · have e := congrFun (hs.rel a b) 0
    rw [tens] at e
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Algebra.smul_def] at e
    rw [one_smul]
    show c a b = (algebraMap B κ k)⁻¹ * u b 0 - (algebraMap B κ k)⁻¹ * u (a * b) 0 + (algebraMap B κ k)⁻¹ * u a 0
    rw [← mul_sub, ← mul_add, ← e, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  · have e := congrFun (hs.loc i hi g hg) 0
    rw [tens, sub_self] at e
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, sub_eq_zero] at e
    rw [Algebra.smul_def] at e
    rw [one_smul]
    show t i g - (algebraMap B κ k)⁻¹ * u g 0 = (algebraMap B κ k)⁻¹ * m' i 0 - (algebraMap B κ k)⁻¹ * m' i 0
    rw [sub_self, sub_eq_zero, ← e, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

end ArtinAllFieldsProofs.LiftingAtP
