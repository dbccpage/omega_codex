import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.GlobalRingFibre
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.df4 Module
open TotallyRealModularity.KhareWintenbergerLifts (M0 IsAd)
open TotallyRealModularity.GlobalRingFibre (dt det_I io dt_io_eq_one dt_gm_val_eq_map pd map_eq_one_iff_mem_range mem_of_ker_eq_range_of_surjective)
open TotallyRealModularity.Q
noncomputable section
namespace TotallyRealModularity.H.o
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {ρb : Rep 2 (kl l)} {T : Finset (Ideal Zb)}
  {w : G → (Ol l)ˣ}

theorem isUnit_coeffCharacter (w : G → (Ol l)ˣ) (E : Cf l) (g : G) : IsUnit (wE w E g) := by
  by_cases h : ((w g : Ol l) : Ql l) ∈ E
  · have e : ((w g : Ol l) : Ql l) * (((w g)⁻¹ : (Ol l)ˣ).val : Ql l) = 1 := by
      have : (((w g : Ol l) * ((w g)⁻¹ : (Ol l)ˣ).val : Ol l) : Ql l) = 1 := by rw [Units.mul_inv]; rfl
      exact this
    have hi : (((w g)⁻¹ : (Ol l)ˣ).val : Ql l) = ((w g : Ol l) : Ql l)⁻¹ := eq_inv_of_mul_eq_one_right e
    refine IsUnit.of_mul_eq_one (⟨((w g : Ol l) : Ql l)⁻¹, mem_coefficientRing_iff.2 ⟨inv_mem h, ?_⟩⟩ : OE E) (Subtype.ext ?_)
    · rw [← hi]; exact mem_padicClosureIntegers_iff_norm_le_one₂.1 ((w g)⁻¹ : (Ol l)ˣ).val.2
    · show ((wE w E g : OE E) : Ql l) * ((w g : Ol l) : Ql l)⁻¹ = 1
      rw [coe_coeffCharacter h, ← hi]; simpa using e
  · simp [wE, h]
def wV (w : G → (Ol l)ˣ) (E : Cf l) (g : G) : (OE E)ˣ := (isUnit_coeffCharacter w E g).unit
theorem coe_wV_eq_wE (g : G) : (wV w E g : OE E) = wE w E g := rfl
theorem coeffCharacterUnit_eq_one {g : G} (h : w g = 1) : wV w E g = 1 := Units.ext (by rw [coe_wV_eq_wE, coeffCharacter_eq_one h]; rfl)
theorem wV_map_mul_of_Tch {H : Subgroup G} (h : IsPrimeToLOrderCharacter H w) (hE : InE w E H) {x y : G} (hx : x ∈ H) (hy : y ∈ H) :
    wV w E (x * y) = wV w E x * wV w E y := Units.ext (Subtype.ext (by
  show ((wE w E (x * y) : OE E) : Ql l) = ((wE w E x : OE E) : Ql l) * ((wE w E y : OE E) : Ql l)
  rw [coe_coeffCharacter (hE _ (mul_mem hx hy)), coe_coeffCharacter (hE x hx), coe_coeffCharacter (hE y hy), h.fz.1 x hx y hy]
  simp))
def cw (w : G → (Ol l)ˣ) (E : Cf l) (A : Type) [CommRing A] [Algebra (OE E) A] (g : G) : Aˣ :=
  chi E 2 A g * Units.map (algebraMap (OE E) A).toMonoidHom (wV w E g)
section
variable {A : Type} [CommRing A] [Algebra (OE E) A]
theorem val_twistedCyclotomicAlgebra (g : G) : (cw w E A g).val = algebraMap _ _ (eO w E g) := by
  rw [cw, Units.val_mul, chi_val]
  simp [eO, coe_wV_eq_wE]
theorem twistedCyclotomicAlgebra_mul {H : Subgroup G} (h : IsPrimeToLOrderCharacter H w) (hE : InE w E H) {x y : G} (hx : x ∈ H) (hy : y ∈ H) :
    cw w E A (x * y) = cw w E A x * cw w E A y := by
  simp only [cw, wV_map_mul_of_Tch h hE hx hy, map_mul]
  exact mul_mul_mul_comm _ _ _ _
theorem twistedCyclotomicAlgebra_levelCoprimality {N : ℕ} (hw : IsPrimeToLOrderCharacter (Gal F) w) (h : (l : A) ^ N = 0) : Sm (Gal F) (cw w E A) := by
  obtain ⟨K, fd, hK⟩ := hw.fz.2
  exact smooth_of_smooth_pair (smooth_chi (E := E) (a := 2) h) (show Sm (Gal F) w from ⟨K, fd, fun g hg h2 => hK g ⟨hg, h2⟩⟩)
    fun g hg e e' => by simp [cw, e trivial, coeffCharacterUnit_eq_one (e' hg)]
end
theorem teich {x : Ol l} {m : ℕ} (hm : ¬ l ∣ m) (h : x ^ m = 1) (h1 : ‖(x : Ql l) - 1‖ < 1) : x = 1 := by
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have hx : residue (Ol l) x = 1 := by
    have h2 : residue (Ol l) (x - 1) = 0 := by
      rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨u, hu⟩
      have e : ((u⁻¹ : (Ol l)ˣ).val : Ql l) * ((x : Ql l) - 1) = 1 := by
        have := congrArg Subtype.val u.inv_mul
        rw [hu] at this
        simpa using this
      have n := congrArg norm e
      rw [norm_mul, norm_one] at n
      have := mem_padicClosureIntegers_iff_norm_le_one₂.1 (u⁻¹ : (Ol l)ˣ).val.2
      nlinarith [norm_nonneg ((x : Ql l) - 1), norm_nonneg (((u⁻¹ : (Ol l)ˣ).val : Ql l))]
    rw [map_sub, map_one, sub_eq_zero] at h2
    exact h2
  have e := mul_neg_geom_sum x m
  rw [h, sub_self] at e
  rcases mul_eq_zero.1 e with e | e
  · exact (sub_eq_zero.1 e).symm
  · exfalso
    have e2 := congrArg (residue (Ol l)) e
    simp only [map_sum, map_pow, hx, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, map_zero] at e2
    exact hm ((CharP.cast_eq_zero_iff (kl l) l m).1 e2)
theorem character_eq_one_of_mem_inertia₂ (hR : TeichmullerResidualData w F T E ρb) {P : Ideal Zb} (hP : P.IsMaximal) (ho : GreenbergWilesCohomology.Out F T P) {g : G}
    (hg : g ∈ Ine P ⊓ Gal F) : w g = 1 := by
  have h1 := hR.det g hg.2
  have e : integralCyclotomicChar E g = 1 := Subtype.ext (LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hP (hR.ell P hP ho) hg.1)
  rw [hR.unr P hP ho g hg, eO, e, one_mul] at h1
  simp only [Units.val_one, Matrix.det_one, mul_one] at h1
  have h2 : rs E (wE w E g - 1) = 0 := by rw [map_sub, h1, map_one, sub_self]
  have h3 := residue_eq_zero_iff_norm_lt_one₃.1 h2
  have e3 : ((wE w E g - 1 : OE E) : Ql l) = ((w g : Ol l) : Ql l) - 1 := by
    show ((wE w E g : OE E) : Ql l) - 1 = _
    rw [coe_coeffCharacter (hR.inE g hg.2)]
  rw [e3] at h3
  obtain ⟨m, hm, hw⟩ := hR.tch.ord
  refine Units.ext (teich hm ?_ h3)
  rw [← Units.val_pow_eq_pow_val, hw g hg.2, Units.val_one]
theorem twistedCyclotomicAlgebra_eq_one_of_mem_inertia {A : Type} [CommRing A] [Algebra (OE E) A] (hR : TeichmullerResidualData w F T E ρb) {P : Ideal Zb}
    (hP : P.IsMaximal) (ho : GreenbergWilesCohomology.Out F T P) {g : G} (hg : g ∈ Ine P ⊓ Gal F) : cw w E A g = 1 := by
  simp [cw, coeffCharacterUnit_eq_one (character_eq_one_of_mem_inertia₂ hR hP ho hg), chi_eq_one_of_mem_inertia hP (hR.ell P hP ho) hg.1]

theorem det_iff {A : Type} [CommRing A] [Algebra (OE E) A] {H} {r : Rep 2 A} :
    Det w E H r ↔ ∀ g ∈ H, dt (r g) = (cw w E A g)⁻¹ := forall₂_congr fun g _ => by
  rw [eq_inv_iff_mul_eq_one, mul_comm, ← Units.val_inj, Units.val_mul, val_twistedCyclotomicAlgebra]
  simp
theorem det_push {A B : Type} [CommRing A] [Algebra (OE E) A] [CommRing B] [Algebra (OE E) B] {H}
    {r : Rep 2 A} (h : Det w E H r) (f : A →ₐ[OE E] B) : Det w E H (push (f : A →+* B) r) := fun g hg => by
  have := congrArg f (h g hg)
  rw [map_mul, map_one, AlgHom.commutes] at this
  rw [← this]; congr 1
  exact (RingHom.map_det (f : A →+* B) (r g).val).symm
theorem gl_push {A B : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} (h : IsFixedDetGlobalLift w F T ρb A r) (f : A.R →ₐ[OE E] B.R) :
    IsFixedDetGlobalLift w F T ρb B (push (f : A.R →+* B.R) r) :=
  ⟨lift_push h.lift f fun _ hy => Ideal.mem_comap.2 (map_max f hy), det_push h.det f,
    fun P hP ho g hg => by rw [push, h.unr P hP ho g hg, map_one]⟩

open Classical in
theorem exists_approximate_lift_fixedDet (hOB : GreenbergWilesCohomology.LiftingObstructions) (hR : TeichmullerResidualData w F T E ρb) {D : Ad E F F ρb} [Finite D.k] {a a' B} (ha : IsAd D a)
    (hs : GreenbergWilesCohomology.Setup l F D.k (M0 D.k) (M0 D.k) a a' B T) (hc : ∀ c ∈ Gal F, GreenbergWilesCohomology.Conj c → GreenbergWilesCohomology.rk a c ≤ 1)
    (h0 : GreenbergWilesCohomology.H0 F a' ⊆ {0}) (h3 : finrank D.k (M0 D.k) = 3) {R : CompleteNoetherianLocalAlgebra E} {J : Ideal R.R} {n : ℕ}
    (X : SmallExtensionData D R J n) {r₁ : Rep 2 X.A₁.R} (hg : IsFixedDetGlobalLift w F T ρb X.A₁ r₁) (γ : T → GL (Fin 2) X.A₂.R)
    (t : T → Rep 2 X.A₂.R) (ht : ∀ P : T, IsLift E (loc F P.1) ρb (maximalIdeal X.A₂.R) (t P))
    (hd : ∀ P : T, Det w E (loc F P.1) (t P))
    (hp : ∀ P : T, ∀ g ∈ loc F P.1, gm (X.p : X.A₂.R →+* X.A₁.R) (t P g) =
      cj (gm (X.p : X.A₂.R →+* X.A₁.R) (γ P)) r₁ g)
    (hlt : finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + finrank ℚ F < n + 3) :
    ∃ (u : Fin n → D.k) (s : G → GL (Fin 2) X.A₂.R) (β : Ideal Zb → Fin n → M0 D.k),
      u ≠ 0 ∧ (∀ g ∈ Gal F, gm (X.p : X.A₂.R →+* X.A₁.R) (s g) = r₁ g) ∧ Det w E (Gal F) s ∧ Sm (Gal F) s ∧
      (∀ g ∈ Gal F, ∀ h ∈ Gal F, ∃ v, ∑ i, u i • v i = 0 ∧ s (g * h) = io X.S v * s g * s h) ∧
      (∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → ∀ g ∈ Ine P ⊓ Gal F,
        ∃ v, ∑ i, u i • v i = 0 ∧ s g = io X.S v) ∧
      ∀ P : T, ∀ g ∈ loc F P.1, ∃ v, ∑ i, u i • v i = 0 ∧ s g = io X.S v * (io X.S (β P) *
        ((γ P)⁻¹ * t P g * γ P) * (io X.S (β P))⁻¹) := by
  have nil2 := X.nil
  have nil1 := nil_of_surj X.p X.ps X.nil
  have := X.fin
  let p : X.A₂.R →+* X.A₁.R := X.p
  let τ : Ideal Zb → G → GL (Fin 2) X.A₂.R := fun P g => if h : P ∈ T then
    (γ ⟨P, h⟩)⁻¹ * t ⟨P, h⟩ g * γ ⟨P, h⟩ else 1
  have hρ : (X.S.ρ : X.A₂.R →+* D.k) = (res D X.A₂ : X.A₂.R →+* D.k) := RingHom.ext X.ρ
  have ex : ∀ g, ∃ y : (pd p).range, g ∈ Gal F → y.1 = (r₁ g, (cw w E X.A₂.R g)⁻¹) := fun g => by
    by_cases h : g ∈ Gal F
    · refine ⟨⟨_, mem_of_ker_eq_range_of_surjective X.S p X.ker (GL_surj X.p X.ps) (r₁ g) (cw w E X.A₂.R g)⁻¹ ?_⟩, fun _ => rfl⟩
      rw [det_iff.1 hg.det g h]
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [show (cw w E X.A₁.R g).val = p (cw w E X.A₂.R g).val by simp [val_twistedCyclotomicAlgebra, p], ← map_mul,
        Units.mul_inv, map_one]
    · exact ⟨1, fun h' => (h h').elim⟩
  choose σ hσ using ex
  have σ1 : ∀ g ∈ Gal F, r₁ g = 1 → cw w E X.A₂.R g = 1 → σ g = 1 := fun g h e e' =>
    Subtype.ext (by rw [hσ g h, e, e', inv_one]; rfl)
  obtain ⟨u, hu, s, β, o1, o2, o3, o4, o5⟩ := hOB l F D.k _ _ a a' B T 1 n
    (pd p).range (GL (Fin 2) X.A₂.R) (pd p).rangeRestrict (io X.S) σ τ hs hR.two hc
    (pd p).rangeRestrict_surjective
    (fun v w e => funext fun m => Subtype.ext (congrFun (X.S.I_inj X.inj e) m))
    (fun v w => X.S.I_add _ _) (fun x => Subtype.ext_iff.trans (map_eq_one_iff_mem_range X.S X.inj p X.ker x))
    (fun g h x e v => by
      have e1 : gm p x = r₁ g := congrArg Prod.fst ((congrArg Subtype.val e).trans (hσ g h))
      rw [io, SquareZeroExtension₄.conj_I, hρ, ← show _ = gm (res D X.A₂ : X.A₂.R →+* D.k) x from rg_gm_algHom D X.p x, e1,
        lift_red D le_rfl hg.lift h]
      simp only [io, ha g h])
    (fun x hx y hy => Subtype.ext (by
      rw [Subgroup.coe_mul, hσ _ (mul_mem hx hy), hσ x hx, hσ y hy, hg.lift.hom x hx y hy, twistedCyclotomicAlgebra_mul hR.tch hR.inE hx hy,
        mul_inv]; rfl))
    (smooth_of_smooth_pair (sm_of_cont_of_pow_eq_bot nil1 hg.lift.cont) (twistedCyclotomicAlgebra_levelCoprimality hR.tch (l_pow nil2))
      fun g h e e' => σ1 g h (e h) (e' h))
    (fun P hP ho g h => σ1 g h.2 (hg.unr P hP ho g h) (twistedCyclotomicAlgebra_eq_one_of_mem_inertia hR hP ho h))
    (fun P hP => by
      simp only [τ, hP, dif_pos]
      refine ⟨fun x hx y hy => ?_, ?_, fun g h => Subtype.ext ?_⟩
      · beta_reduce; rw [(ht ⟨P, hP⟩).hom x hx y hy]; group
      · have := sm_of_cont_of_pow_eq_bot nil2 (ht ⟨P, hP⟩).cont
        exact smooth_of_smooth_pair this this fun g hg h _ => by rw [h hg, mul_one, inv_mul_cancel]
      · rw [hσ g h.2]
        refine Prod.ext ?_ ?_
        · change gm p _ = r₁ g
          rw [map_mul, map_mul, map_inv, hp ⟨P, hP⟩ g h, cj]; simp only [p]; group
        · change dt _ = (cw w E X.A₂.R g)⁻¹
          rw [map_mul, map_mul, map_inv, det_iff.1 (hd ⟨P, hP⟩) g h, inv_mul_cancel_comm])
    (by rw [Submodule.span_eq_bot.2 fun m hm => h0 hm, finrank_bot, h3]; omega)
  have o := fun g h => (congrArg Subtype.val (o1 g h)).trans (hσ g h)
  refine ⟨u, s, β, hu, fun g h => congrArg Prod.fst (o g h),
    det_iff.2 fun g h => congrArg Prod.snd (o g h), o2, o3, o4, fun P g hg => ?_⟩
  obtain ⟨v, hv, e⟩ := o5 P.1 P.2 g hg
  exact ⟨v, hv, by rw [e]; simp only [τ, dif_pos P.2]⟩
end TotallyRealModularity.H.o
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.df4 Module TrivSqZeroExt
open TotallyRealModularity.KhareWintenbergerLifts (M0 IsAd)
open TotallyRealModularity.GlobalRingFibre (io)
open TotallyRealModularity.Q
namespace TotallyRealModularity.H.o
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {ρb : Rep 2 (kl l)} {T : Finset (Ideal Zb)}
  {w : G → (Ol l)ˣ}

theorem contra (hOB : GreenbergWilesCohomology.LiftingObstructions) (hR : TeichmullerResidualData w F T E ρb) {D : Ad E F F ρb} [Finite D.k] {a a' B} (ha : IsAd D a)
    (hs : GreenbergWilesCohomology.Setup l F D.k (M0 D.k) (M0 D.k) a a' B T) (hc : ∀ c ∈ Gal F, GreenbergWilesCohomology.Conj c → GreenbergWilesCohomology.rk a c ≤ 1)
    (h0 : GreenbergWilesCohomology.H0 F a' ⊆ {0}) (h3 : finrank D.k (M0 D.k) = 3) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv} {C : CompleteNoetherianLocalAlgebra E} {r γ f}
    (hL : AreUniversalLocalLifts F ρb Rv ρv) (hF : IsFr w F T ρb C r γ) (hC : Cls F ρv r γ f) {R : CompleteNoetherianLocalAlgebra E}
    {f' : ∀ P, (Rv P).R →ₐ[OE E] R.R} {π : R.R →ₐ[OE E] C.R} (hπ : Function.Surjective π)
    (hπf : ∀ P, π.comp (f' P) = f P)
    (hd : ∀ P : T, Det w E (loc F P.1) (push (f' P : (Rv P).R →+* R.R) (ρv P))) {n : ℕ}
    (X : SmallExtensionData D R (RingHom.ker π) n)
    (hU : ∀ d : R.R →ₐ[OE E] (DualNumberObject D).R, (∀ P m, snd (d (f' P m) : DualNumber D.k) = 0) →
        ∀ j ∈ RingHom.ker π, d j = 0)
    (hlt : finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + finrank ℚ F < n + 3) :
    False := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (R₁ := OE E) (A := R.R) (B := C.R) (f := π) hπ
  have hk : RingHom.ker π ≤ RingHom.ker (X.p.comp X.m₂) := fun j hj =>
    (X.ker1 j).2 (Submodule.mem_sup_left hj)
  let ψ₁ : C.R →ₐ[OE E] X.A₁.R := (Ideal.Quotient.liftₐ (RingHom.ker π) (X.p.comp X.m₂)
    fun j hj => hk hj).comp e.symm.toAlgHom
  have hψ : ∀ r, ψ₁ (π r) = X.p (X.m₂ r) := fun r => by
    change Ideal.Quotient.liftₐ (RingHom.ker π) (X.p.comp X.m₂) (fun j hj => hk hj) (e.symm (π r)) = _
    rw [show e.symm (π r) = Ideal.Quotient.mk _ r from e.symm_apply_eq.2 rfl]; rfl
  clear_value ψ₁
  have hg1 := gl_push hF.1 ψ₁
  choose γ' hγ' using fun P => GL_surj X.p X.ps (gm (ψ₁ : C.R →+* X.A₁.R) (γ P))
  have lp : ∀ (P : T) {A : CompleteNoetherianLocalAlgebra E} (φ : (Rv P).R →ₐ[OE E] A.R), IsLift E (loc F P.1) ρb (maximalIdeal A.R)
      (push (φ : (Rv P).R →+* A.R) (ρv P)) := fun P A φ =>
    lift_push (hL P).1 φ fun y hy => Ideal.mem_comap.2 (map_max φ hy)
  obtain ⟨u, s, β, hu, o1, od, o2, o3, o4, o5⟩ := exists_approximate_lift_fixedDet hOB hR ha hs hc h0 h3 X hg1 γ' _
    (fun P => lp P (X.m₂.comp (f' P))) (fun P => det_push (hd P) X.m₂) (fun P g hg => by
      rw [hγ']
      refine Eq.trans ?_ (push_cls hC ψ₁ P g hg)
      ext i j
      change X.p (X.m₂ (f' _ _)) = ψ₁ (f _ _)
      rw [← hψ, ← AlgHom.comp_apply π, hπf]) hlt
  obtain ⟨Au, mu, pu, S', hmu, hpu, hρ', hinj', hker', hform, hnil⟩ := auxiliaryRing_ex X u hu
  have kill : ∀ v : Fin n → M0 D.k, ∑ i, u i • v i = 0 →
      gm (mu : X.A₂.R →+* Au.R) (io X.S v) = 1 := fun v hv => by
    ext i j
    change mu ((1 + X.S.KernelMatrixMap fun m => (v m).1) i j) = (1 : Matrix (Fin 2) (Fin 2) Au.R) i j
    have h0 : (fun _ : Unit => ∑ m, u m * (v m).1 i j) = 0 := funext fun _ => by
      have := congrFun (congrFun (congrArg Subtype.val hv) i) j
      simpa [Matrix.sum_apply] using this
    rw [Matrix.add_apply, map_add, SquareZeroExtension₄.KM_apply_eq_kappa, hform, h0, map_zero, add_zero]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have pm : ∀ x : GL (Fin 2) X.A₂.R, gm (pu : Au.R →+* X.A₁.R) (gm (mu : X.A₂.R →+* Au.R) x) =
      gm (X.p : X.A₂.R →+* X.A₁.R) x := fun x => by rw [← hpu]; rfl
  let ru : Rep 2 Au.R := push (mu : X.A₂.R →+* Au.R) s
  have hru : IsFixedDetGlobalLift w F T ρb Au ru := by
    refine ⟨lift_of D le_rfl (fun x hx y hy => ?_) (smooth_of_smooth_pair o2 o2 fun g hg h _ => ?_) fun g hg => ?_,
      det_push od mu, fun P hP ho g hg => ?_⟩
    · obtain ⟨v, hv, e⟩ := o3 x hx y hy
      simp only [ru, push, e, map_mul, kill v hv, one_mul]
    · simp only [ru, push, h hg, map_one]
    · rw [← rg_gm_algHom D pu, show gm _ (ru g) = _ from pm _, o1 g hg, lift_red D le_rfl hg1.lift hg]
    · obtain ⟨v, hv, e⟩ := o4 P hP ho g hg
      simp only [ru, push, e, kill v hv]
  let Γu : T → GL (Fin 2) Au.R := fun P => gm (mu : X.A₂.R →+* Au.R) (γ' P * (io X.S (β P))⁻¹)
  have pΓ : ∀ P, gm (pu : Au.R →+* X.A₁.R) (Γu P) = gm (ψ₁ : C.R →+* X.A₁.R) (γ P) := fun P => by
    rw [pm, map_mul, map_inv, hγ', show gm (X.p : X.A₂.R →+* X.A₁.R) (io X.S (β P)) = 1 from
      (X.S.ker_I _ X.ker _).2 ⟨_, rfl⟩, inv_one, mul_one]
  have o1' : ∀ P, One X.A₁ (gm (ψ₁ : C.R →+* X.A₁.R) (γ P)) := fun P =>
    (one_iff D).2 (by rw [rg_gm_algHom, (one_iff D).1 (hF.2.1 P)])
  obtain ⟨Fu, ⟨e1, e2⟩, -⟩ := hF.2.2 Au ru Γu hru fun P => (one_iff D).2 (by
    rw [← rg_gm_algHom D pu, pΓ, (one_iff D).1 (o1' P)])
  have FP : ∀ P, Fu.comp (f P) = mu.comp (X.m₂.comp (f' P)) := fun P => by
    refine ((hL P).2 Au _ (lp P (mu.comp (X.m₂.comp (f' P))))).unique (fun g hg => ?_) fun _ _ => rfl
    obtain ⟨v, hv, e⟩ := o5 P g hg
    rw [push_cls hC Fu P g hg]
    simp only [cj]
    rw [e2 P, e1 g hg.2]
    change _ = gm (mu : X.A₂.R →+* Au.R) (push (X.m₂.comp (f' P) : (Rv P).R →+* X.A₂.R) (ρv P) g)
    simp only [Γu, ru, push, e, map_mul, map_inv, kill v hv]
    group
  have puF : pu.comp Fu = ψ₁ := by
    refine (hF.2.2 X.A₁ _ _ hg1 o1').unique ⟨fun g hg => ?_, fun P => ?_⟩ ⟨fun _ _ => rfl, fun _ => rfl⟩
    · rw [← o1 g hg, ← pm]
      exact congrArg (gm (pu : Au.R →+* X.A₁.R)) (e1 g hg)
    · rw [← pΓ]
      exact congrArg (gm (pu : Au.R →+* X.A₁.R)) (e2 P)
  obtain ⟨d, hw⟩ := der S' hρ' hinj' pu hker' (Fu.comp π) (mu.comp X.m₂) (by
    rw [← AlgHom.comp_assoc, puF, ← AlgHom.comp_assoc, hpu]
    exact AlgHom.ext fun r => hψ r)
  have k0 : S'.κ (fun _ : Unit => (0 : D.k)) = 0 := map_zero S'.κ
  have wU : ∀ P m, snd (d (f' P m) : DualNumber D.k) = 0 := fun P m => by
    have := hw (f' P m)
    rw [AlgHom.comp_apply, ← AlgHom.comp_apply π, hπf, ← AlgHom.comp_apply Fu, FP,
      show (mu.comp (X.m₂.comp (f' P))) m - (mu.comp X.m₂) ((f' P) m) = 0 from sub_self _, ← k0] at this
    exact congrFun (hinj' this) ()
  refine hu (funext fun i => ?_)
  have hb : X.b i ∈ RingHom.ker π := (SetLike.ext_iff.1 X.hb _).2 (Ideal.subset_span ⟨i, rfl⟩)
  have := hw (X.b i)
  rw [hU d wU _ hb, AlgHom.comp_apply, (RingHom.mem_ker).1 hb, map_zero, AlgHom.comp_apply, X.bi,
    hform, zero_sub] at this
  change S'.κ (fun _ => (0 : D.k)) = _ at this
  have e3 : (fun _ : Unit => ∑ j, u j * (Pi.single i (1 : D.k) : Fin n → D.k) j) = fun _ => u i := by
    simp [Pi.single_apply]
  rw [e3, k0, eq_comm, neg_eq_zero, ← k0] at this
  exact congrFun (hinj' this) ()

theorem obs : TotallyRealModularity.Q.DeformationRelationBoundReduction := by
  intro hOB l _ w E F T ρb hR D a a' B Rv ρv C r γ f g R f' x π ha hs hc h0 h3 hL hF hC _ hπ hπf hJ
  have : Finite D.k := hs.fin
  set I := loI f' fun P => dI w (loc F P.1) (Rv P) (ρv P) with hI
  have dC : ∀ P : T, Det w E (loc F P.1) (push (f P : (Rv P).R →+* C.R) (ρv P)) := fun P =>
    det_iff.2 fun g hg => by
      rw [hC P g hg, cj, map_mul, map_mul, map_inv, det_iff.1 hF.1.det g hg.2, mul_inv_cancel_comm]
  have ev : ∀ (P : T) {A : CompleteNoetherianLocalAlgebra E} (φ : (Rv P).R →ₐ[OE E] A.R) g,
      φ (algebraMap _ _ (eO w E g) * (ρv P g).val.det - 1) =
        algebraMap _ _ (eO w E g) * (push (φ : (Rv P).R →+* A.R) (ρv P) g).val.det - 1 := fun P A φ g => by
    rw [map_sub, map_mul, map_one, AlgHom.commutes]
    exact congrArg (fun y => _ * y - 1) (RingHom.map_det (φ : (Rv P).R →+* A.R) (ρv P g).val)
  have IJ : I ≤ RingHom.ker π := iSup_le fun P => Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (by
    rintro _ ⟨g, hg, rfl⟩
    change π (f' P _) = 0
    rw [← AlgHom.comp_apply π, hπf, ev, dC P g hg, sub_self]))
  have km : ∀ {A : CompleteNoetherianLocalAlgebra E} (φ : A.R →ₐ[OE E] C.R), RingHom.ker φ ≤ maximalIdeal A.R := fun φ j hj =>
    (res_zero D).1 (by rw [← res_map D φ, (RingHom.mem_ker).1 hj, map_zero])
  let R' := quotientCompleteLocal R I (IJ.trans (km π))
  let q : R.R →ₐ[OE E] R'.R := Ideal.Quotient.mkₐ (OE E) I
  have qs : Function.Surjective q := Ideal.Quotient.mk_surjective
  have q0 : ∀ y, q y = 0 ↔ y ∈ I := fun y => Ideal.Quotient.eq_zero_iff_mem
  let π' : R'.R →ₐ[OE E] C.R := Ideal.Quotient.liftₐ I π fun j hj => IJ hj
  have πq : ∀ y, π' (q y) = π y := fun _ => rfl
  obtain ⟨n, ⟨X⟩⟩ := exists_nonempty_SX D hR.fd R' _ (km π')
  choose b hb using fun i => qs (X.b i)
  refine ⟨n, b, le_antisymm (fun j hj => ?_) (sup_le IJ (Ideal.span_le.2 ?_)), ?_⟩
  · have h1 : q j ∈ Ideal.span (Set.range X.b) := (SetLike.ext_iff.1 X.hb _).1 hj
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    choose c' hc' using fun i => qs (c i)
    rw [← sub_add_cancel j (∑ i, c' i * b i)]
    refine Submodule.add_mem_sup ((q0 _).1 ?_) (Ideal.mem_span_range_iff_exists_fun.2 ⟨c', rfl⟩)
    simp only [map_sub, map_sum, map_mul, hb, hc', hc, sub_self]
  · rintro _ ⟨i, rfl⟩
    change π (b i) = 0
    rw [← πq, hb]
    exact (SetLike.ext_iff.1 X.hb _).2 (Ideal.subset_span ⟨i, rfl⟩)
  · by_contra h
    refine contra hOB hR ha hs hc h0 h3 hL hF hC (f' := fun P => q.comp (f' P)) (π := π')
      (fun y => let ⟨z, hz⟩ := hπ y; ⟨q z, hz⟩) (fun P => hπf P) (fun P g hg => ?_) X
      (fun d hw j hj => ?_) (not_le.1 h)
    · rw [← sub_eq_zero, ← ev]
      exact (q0 _).2 (le_iSup (fun P : T => (dI w (loc F P.1) (Rv P) (ρv P)).map (f' P)) P
        (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨g, hg, rfl⟩)))
    · obtain ⟨j, rfl⟩ := qs j
      have k := ker_u f' (d.comp q) hw
      refine sup_le (sup_le (le_sup_right.trans k) (Ideal.span_le.2 ?_)) (le_sup_left.trans k) (hJ hj)
      rintro _ ⟨o, ho, rfl⟩
      change (d.comp q) _ = 0
      rw [AlgHom.commutes]
      change inl (algebraMap _ D.k o) = (0 : DualNumber D.k)
      rw [lam_k D o ho, inl_zero]
end TotallyRealModularity.H.o
end
