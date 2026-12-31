import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.HalvesDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K}

theorem ringHom_padicInt_ext_of_pComplete {A : Type} [CommRing A] [hA : ArtinSoluble.PComplete p A] (f g : ℤ_[p] →+* A) : f = g := by
  ext x
  have hs := hA.out.toIsHausdorff
  refine sub_eq_zero.1 (hs.haus (f x - g x) fun n => ?_)
  obtain ⟨c, hc⟩ : ∃ c : ℤ_[p], x - ((PadicInt.toZModPow n x).val : ℤ_[p]) = (p : ℤ_[p]) ^ n * c := by
    have : x - ((PadicInt.toZModPow n x).val : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (p := p) n) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hc⟩
  have hx : x = ((PadicInt.toZModPow n x).val : ℤ_[p]) + (p : ℤ_[p]) ^ n * c := by rw [← hc]; ring
  rw [SModEq.zero, hx, map_add, map_add, map_natCast, map_natCast, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast,
    add_sub_add_left_eq_sub, ← mul_sub, smul_eq_mul, Ideal.span_singleton_pow]
  rw [Ideal.mul_top]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)


theorem padicIntHom_value_at_point {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι) (y2 : Chars 𝒯.G C) (z : ℤ_[p]) :
    atU (ev pt.point y2) (padicIntHom p (Iwasawa R 𝒯.G) z) = ι (padicIntHom p (𝕆 R) z) := by
  rw [ringHom_padicInt_ext_of_pComplete (padicIntHom p (Iwasawa R 𝒯.G)) ((algebraMap R _).comp (padicIntHom p R)),
    ringHom_padicInt_ext_of_pComplete (padicIntHom p (𝕆 R)) ((algebraMap R _).comp (padicIntHom p R))]
  simp [atU, ev]
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  first
  | rw [L.ev_algebraMap]
  | rw [ringHom_padicInt_ext_of_pComplete (padicIntHom p (Iwasawa (𝕆 R) 𝒯.G)) ((algebraMap (𝕆 R) _).comp (padicIntHom p (𝕆 R))), RingHom.comp_apply,
      L.ev_algebraMap]


theorem reg_beta_ne_one {β : u.Kˣ →ₜ* Cˣ} {σ : Emb p u.K} {n : ℕ} (hn : 1 ≤ n) (hw : L.wt ⇑β σ = (n : C)) :
    ∃ s : Blk.weil u.K, (β (recip s) : C) ≠ 1 := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℂ_[p] C).injective
  by_contra h
  simp only [not_exists, not_not] at h
  have : β = 1 := by
    ext z
    obtain ⟨s, rfl⟩ := Blk.recip_surjective z
    simpa using h s
  subst this
  rw [L.wt_one] at hw
  have : (n : C) = 0 := hw.symm
  exact absurd (Nat.cast_eq_zero.1 this) (by omega)

theorem reg_beta_ne_cyc {β : u.Kˣ →ₜ* Cˣ} {σ : Emb p u.K} {n : ℕ} (hn : 2 ≤ n) (hw : L.wt ⇑β σ = (n : C)) :
    ∃ s : Blk.weil u.K, Blk.deg s.1 = 0 ∧
      (β (recip s) : C) ≠ algebraMap (PadicAlgCl p) C (algebraMap ℚ_[p] (PadicAlgCl p) ((Blk.cyc s.1 : ℤ_[p]) : ℚ_[p])) := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℂ_[p] C).injective
  let _ : NormedAlgebra ℚ_[p] C := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  have hu : ∀ z : u.Kˣ, ‖(z : u.K)‖ = 1 → (β z : C) = algebraMap ℚ_[p] C (Algebra.norm ℚ_[p] (z : u.K) ^ (1 : ℤ)) := by
    intro z hz
    obtain ⟨s, rfl⟩ := Blk.recip_surjective z
    have hd : Blk.deg s.1 = 0 := by
      have e := Blk.norm_recip s
      rw [hz, one_pow] at e
      have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have := (zpow_right_injective₀ (by positivity) hp.ne').eq_iff.1 (e.symm.trans (zpow_zero _).symm)
      omega
    rw [h s hd, Blk.StrictBoundaryNorm.cyc_eq hd, zpow_one]
    rfl
  have w1 := L.wt_of_norm_zpow β ((L.LocalCharacterWeights.eventually_norm p u.K).mono fun z hz => hu z hz) σ
  rw [hw] at w1
  have : ((n : ℤ) : C) = ((1 : ℤ) : C) := by simpa using w1
  have := Int.cast_injective this
  omega

theorem reg_lam {χ : F.G →* Rˣ} {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι) (y2 : Chars 𝒯.G C) (g : u.K.fixingSubgroup) :
    atU (ev pt.point y2) ((locTw 𝒯.π (cpt (.ofChar χ) u)) g () ()) = restrictToBase ι (χ (B.loc F.K u.emb g)) * y2 (𝒯.π g) := by
  simp [locTw, MatRep.twist, MatRep.base, MatRep.ofChar, cpt, MatRep.pull, atU, ev]
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  rw [← IsPoint.evHom_apply pt.point, map_mul, IsPoint.evHom_apply, IsPoint.evHom_apply, L.ev_of, L.ev_algebraMap,
    Algebra.algebraMap_self, RingHom.id_apply, mul_comm]

theorem far_regular {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι) {m : Emb p u.K → ℤ} (hi : High t m ![k]) {V : MatRep u.K.fixingSubgroup Unit C}
    (o : IsOrd V (fun _ => k)) (hV : ∀ g, V g () () = restrictToBase ι (χ (B.loc F.K u.emb g))) :
    ∀ᶠ y in 𝒯.far 𝔈 t C m, Regular (atU (ev pt.point y.2)) (locTw 𝒯.π (cpt (.ofChar χ) u)) (fun g => padicIntHom p _ (fixingCyclotomicCharacter g)) := by
  have mem : {y : Vec.Pt u.K × Chars 𝒯.G C | y.1.η = 1 ∧ y.2 ∈ 𝒯.hyp t C m ∧ ∀ z, (y.2 (𝒯.S.π z) : C) = algebraMap ℂ_[p] C (y.1.χ z)} ∈
      𝒯.far 𝔈 t C m := Filter.mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [mem] with y hy
  obtain ⟨σ⟩ := RigidExponentials.rigid u.K t
  have W := RigidExponentials.wt_hyp (RigidExponentials.weight_ordinary_character o () σ.1) (by have := hi σ σ.2 0; simpa using this) hy.2.1
  have lam : ∀ s, atU (ev pt.point y.2) ((locTw 𝒯.π (cpt (.ofChar χ) u)) (weilToGalois s) () ()) =
      ((LocalAtP.CriticalPoints₂.ch o () * y.2.comp 𝒯.S.π) (recip s) : C) := fun s => by
    rw [reg_lam pt, ← hV, LocalAtP.CriticalPoints₂.diag_galK_eq_ch o s ()]
    simp [Torus.π_recip]
  refine ⟨fun v hv i => ?_, fun v hv i => ?_⟩
  · obtain ⟨s, hs⟩ := reg_beta_ne_one (n := (m σ + k).toNat) (by omega) W.2
    have e := hv (weilToGalois s) ()
    rw [mem_nonunits_iff, isUnit_iff_ne_zero, not_not] at e ⊢
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fintype.univ_unit, Finset.sum_singleton, Matrix.map_apply, lam] at e
    have : ((((LocalAtP.CriticalPoints₂.ch o () * y.2.comp 𝒯.S.π) (recip s) : Cˣ) : C) - 1) * v () = 0 := by rw [sub_mul, one_mul]; exact e
    obtain ⟨⟩ := i
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hs)
  · obtain ⟨s, hd, hs⟩ := reg_beta_ne_cyc (n := (m σ + k).toNat) (by have := hi σ σ.2 0; simp at this; omega) W.2
    have e := hv (weilToGalois s) ()
    rw [mem_nonunits_iff, isUnit_iff_ne_zero, not_not] at e ⊢
    simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, Fintype.univ_unit, Finset.sum_singleton, Matrix.map_apply, lam,
      Pi.smul_apply, smul_eq_mul, padicIntHom_value_at_point pt] at e
    have bridge : ι (padicIntHom p (𝕆 R) ((fixingCyclotomicCharacter (weilToGalois s) : ℤ_[p]))) =
        algebraMap (PadicAlgCl p) C (algebraMap ℚ_[p] (PadicAlgCl p) ((Blk.cyc s.1 : ℤ_[p]) : ℚ_[p])) := by
      rw [ringHom_padicInt_ext_of_pComplete (padicIntHom p (𝕆 R)) ((algebraMap (Z2 p) (𝕆 R)).comp Vec.toUnramifiedQuadraticIntegers), RingHom.comp_apply, pt.toIsPt.z2, IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C.C]
      congr 1
    rw [bridge] at e
    have : ((((LocalAtP.CriticalPoints₂.ch o () * y.2.comp 𝒯.S.π) (recip s) : Cˣ) : C) -
        algebraMap (PadicAlgCl p) C (algebraMap ℚ_[p] (PadicAlgCl p) ((Blk.cyc s.1 : ℤ_[p]) : ℚ_[p]))) * v () = 0 := by
      linear_combination e
    obtain ⟨⟩ := i
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hs)

end ArtinAllFieldsProofs.RankOneLaplace
