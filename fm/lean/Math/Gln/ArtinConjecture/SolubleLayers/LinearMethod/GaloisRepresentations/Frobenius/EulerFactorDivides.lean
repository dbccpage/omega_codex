import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingBounds
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Frobenius.CommutativeAlgebra
noncomputable section
namespace ArtinSoluble.L.Rep.Frob
open R hiding Setting
open IsLocalRing Iwasawa
open Polynomial (aeval)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D.toR} [X.Principal] {S T : Set (Place p)} {w : Place p} {φ : D.GK}

def InFitt {B : Type} [CommRing B] (ρ : MatRep D.GK (ZMod p) B) (T : Set (Place p)) (z : B) : Prop :=
  ∀ ⦃C ι : Type⦄ [CommRing C] [Algebra B C] [Fintype ι] [DecidableEq ι] {N N' : Submodule C (ι → C)} {I},
    Realises B (ρ.base C) T N N' → FittLe N (rk D.toR) I → algebraMap B C z ∈ I

theorem InFitt.mem {A B C ι : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [CommRing C] [Algebra A C] [Fintype ι] [DecidableEq ι] {ρ : MatRep D.GK (ZMod p) B} {z}
    (hz : InFitt ρ T z) (ψ : B →ₐ[A] C) {W : MatRep D.GK (ZMod p) C} {N N' : Submodule C (ι → C)} {I}
    (h : Realises A W T N N') (hI : FittLe N (rk D.toR) I) (e : ∀ g i j, ψ (ρ g i j) = W g i j) : ψ z ∈ I := by
  algebraize [ψ.toRingHom]
  obtain rfl : ρ.base C = W := MonoidHom.ext fun g => Matrix.ext (e g)
  obtain ⟨h, ⟨a, b, c⟩, k⟩ := h
  refine hz ⟨h, ⟨a, b.extend ?_, c⟩, k⟩ hI
  rw [ringJacobson_eq_maximalIdeal, ringJacobson_eq_maximalIdeal]
  exact map_nonunit _

variable (S T w φ) in
structure Levels : Prop where
  le : S ⊆ T
  above : pPlaces p ⊆ S
  general : ∀ v ∈ S \ pPlaces p, General D v
  large : D.IsLarge T
  stable : D.CStable T
  mem : w ∈ T \ D.pR
  frob : w.IsFrob D.K φ
  ell : D.B.ell φ = 0

theorem exists_over {y : Ideal (Iwasawa X.Λbar D.Γ)} [y.IsPrime] (h1 : y.height ≤ 1) (hφ : D.toΓ φ ≠ 1) (hℓ : D.B.ell φ = 0)
    {H : Polynomial X.Λbar} (h0 : H.coeff 0 = 1) (h : aeval (of X.Λbar (D.toΓ φ)) H ∈ y) :
    ∃ x : PrimeSpectrum (BoundaryRing D X.Λbar), (under x).asIdeal = y := by
  have := le_line (p := p) (edgeΓ D).ℓ ((LagrangianBundles.Lev.hasEll (D := D) ⊥).ellOn_apply φ |>.trans (congrArg _ hℓ)) h1
    (nonZeroDivisors.ne_zero (isPrimitive_euler (not_isOfFinOrder_of_isMulTorsionFree hφ) h0).mem_nonZeroDivisors) h
  rw [← comap_maximalIdeal_boundaryRing] at this
  obtain ⟨x, -, hx, e⟩ := Ideal.exists_ideal_le_liesOver_of_le (q := (maximalIdeal (BoundaryRing D X.Λbar)).under _) (maximalIdeal (BoundaryRing D X.Λbar)) this
  exact ⟨⟨x, hx⟩, e.over.symm⟩

variable {Y : SelmerModules X} {θ : Bool → Bool → System D.K.toSubgroup (BoundaryRing D X.Λ)} (P : Split Y θ) (hX : HeckeLaws X) (M : Y.Lift) {b : Bool}
  (hk : Kills (θ true b)) (h : Levels S T w φ) [IsFiniteZpModule p (Cl D.K.toSubgroup S)] {z : Iwasawa M.A (Cl D.K.toSubgroup S)}
  (hz : InFitt (D.univ M.V b S) T z)
include P hX hk h hz

theorem vanish (x : PrimeSpectrum (BoundaryRing D X.Λbar)) (h1 : (under x).asIdeal.height ≤ 1) {m : ℕ} {U : OpenSubgroup (Cl D.K.toSubgroup S)}
    {C : Type} [CommRing C] [Algebra (Iwasawa X.Λ D.Γ) C] [Algebra M.A C] [IsScalarTower (Iwasawa X.Λ D.Γ) M.A C]
    (i : BoundaryRing D X.Λ →ₐ[Iwasawa X.Λ D.Γ] C) (hi : ∀ t, (boundaryRingReduction X).π t ∉ x.asIdeal → IsUnit (i t))
    (hP : ∃ f : M.P →+* C, f.comp M.toP = algebraMap M.A C) (ψ : Iwasawa M.A (Cl D.K.toSubgroup S) →ₐ[M.A] C)
    (hm : algebraMap _ C ((X.reduction D.Γ).u ^ m) = 0) (hU : ∀ g ∈ U, ψ (of _ g) = 1)
    (hH : (X.H w).eval₂ ((algebraMap (Iwasawa X.Λ D.Γ) C).comp (algebraMap _ _))
      (D.branch C b φ * (algebraMap _ C (of X.Λ (D.toΓ φ)) * ψ (of _ (toCl _ S φ)))) = 0) : ψ z = 0 := by
  have := R.Main.zpFinite_proPClassGroup h.large.toIsPrimeSet
  obtain ⟨U', hU', f, hf, hf'⟩ : ∃ U' : OpenSubgroup (Cl D.K.toSubgroup T), (∀ g, cl D.K S g = 1 → cl D.K T g ∈ U') ∧
      ∃ f : Level (BoundaryRing D X.Λ) U' →ₐ[Iwasawa X.Λ D.Γ] C, (∀ a, f (algebraMap _ _ a) = i a) ∧
        ∀ g, f (proj U' (of _ (toCl _ T g))) = ψ (of _ (toCl _ S g)) := by
    let q := Cl.map (le_refl D.K.toSubgroup) h.le
    obtain ⟨f, hf, hf'⟩ := exists_levelHom i (U := U.comap q.toMonoidHom q.continuous) (ψ.toMonoidHom.comp ((of _).comp q.toMonoidHom))
      fun g => hU (q g)
    refine ⟨_, fun g e => ?_, f, hf, fun g => (hf' _).trans ?_⟩
    · change Cl.map _ _ _ ∈ U
      rw [System.map_cl, e]; exact one_mem U
    · rw [← cl_coe, ← cl_coe, ← System.map_cl h.le]; rfl
  have hh : ((under x).asIdeal.comap (algebraMap X.Λbar _)).height ≤ 1 := le_self_add.trans
    ((Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown ((under x).asIdeal.under X.Λbar) (under x).asIdeal).ge.trans h1)
  obtain ⟨m', hm', L, Q, hL, hun, hLU, hQ, H⟩ := P.exists_rows hX M.lam true b hk h.large h.stable x
    (R.Setting.memOpenSet_of_height_lt_five (h1.trans_lt (by norm_num))) hh m U'
  obtain ⟨η, hη⟩ : ∃ η : D.GK →* Cˣ, ∀ g, η g = f (R.Divides.eta _ b U' g) :=
    ⟨(f.toMonoidHom.comp (R.Divides.eta _ b U')).toHomUnits, fun _ => rfl⟩
  have fit := (H C f (by rw [hf, ← hm, ← i.commutes, map_pow (algebraMap _ _)]; rfl) (fun t => hf t ▸ hi t) η hη).2.2
    (fun v hv n g hg => hU' g (cl_eq_one_of_mem_I (fun a => n (h.general v ⟨a, fun e => hv.2 (.inl e)⟩)) hg))
    w h.mem (fun g => g φ h.frob h.ell) φ h.frob
  have real := M.realises h.large.toIsGoodModulus h.stable hL hun (.inl (h1.trans (by norm_num))) hQ C hP m'
    (by rw [map_pow] at hm ⊢; exact pow_eq_zero_of_le hm' hm) (fun t ht => i.commutes t ▸ hi _ (by rw [boundaryRing_pi_algebraMap]; exact ht)) η
    fun g hg => Units.ext (by rw [hη, R.Divides.eta_eq_one hLU hg, map_one]; rfl)
  have e : f (proj U' ((θ true b).euler T w φ)) = 0 := by
    rw [System.euler, (P.isSys true b).H_eq w h.mem.2 (h.large.deep w h.mem.1 fun e => h.mem.2 (.inl e)) φ h.frob, cl_coe, ← hH,
      ← Polynomial.aeval_algHom_apply, Polynomial.aeval_def]
    refine (Polynomial.hom_eval₂ _ _ f.toRingHom _).trans ?_
    rw [show f.toRingHom.comp (algebraMap _ _) = i.toRingHom from RingHom.ext hf, Polynomial.eval₂_comp, Polynomial.eval₂_map,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.map_mul, D.map_branch, mul_assoc, ← hf', ← i.commutes]
    exact congrArg (Polynomial.eval₂ · _ _) (RingHom.ext fun a => i.commutes (algebraMap _ _ a))
  rw [← zero_dvd_iff, ← Ideal.mem_span_singleton, ← e]
  refine hz.mem ψ real fit fun g a c => ?_
  have : η g = ψ (of _ (toCl _ S g)) * D.branch C b g := by
    rw [hη, R.Divides.eta_apply, map_mul, ← hf', ← D.map_branch f.toRingHom]; rfl
  rw [MatRep.twistBy_apply, map_mul, ψ.commutes]
  simp only [MatRep.twist_apply, Matrix.smul_apply, smul_eq_mul, map_mul, D.map_branch, this, mul_assoc, MatRep.map_apply, Matrix.map_apply]

theorem euler_dvd : (X.H w).eval₂ ((algebraMap (Iwasawa X.Λ D.Γ) _).comp (algebraMap _ _))
    ((D.branch _ b φ).1 * (algebraMap _ _ (of X.Λ (D.toΓ φ)) * of M.A (toCl _ S φ))) ∣ z := by
  have hπ : Function.Surjective (D.clToΓ h.above) := fun a => by
    obtain ⟨g, -, -, rfl⟩ := D.exists_toΓ_eq a
    exact ⟨_, D.clToΓ_toCl _ g⟩
  have hw : w ∉ pPlaces p := fun e => h.mem.2 (.inl e)
  have hφ : D.toΓ φ ≠ 1 := ((D.good_iff hw h.frob).1 (h.large.good w h.mem.1 hw)).2
  obtain ⟨H, h0, hH⟩ : ∃ H : Polynomial X.Λ, H.coeff 0 = 1 ∧ ∀ {C : Type} [CommRing C] [Algebra (Iwasawa X.Λ D.Γ) C]
      (F : Iwasawa (Iwasawa X.Λ D.Γ) (Cl D.K.toSubgroup S) →+* C), (∀ a : Iwasawa X.Λ D.Γ, F (algebraMap _ _ a) = algebraMap _ _ a) →
      F (R.Divides.shear X.Λ (D.clToΓ h.above) (aeval (of X.Λ (toCl _ S φ)) H)) =
        (X.H w).eval₂ ((algebraMap (Iwasawa X.Λ D.Γ) C).comp (algebraMap _ _))
          (D.branch C b φ * (algebraMap _ C (of X.Λ (D.toΓ φ)) * F (of _ (toCl _ S φ)))) := by
    refine ⟨(X.H w).comp (.C (D.branch X.Λ b φ : X.Λ) * .X), by
      rw [Polynomial.comp_C_mul_X_coeff, hX.H_coeff_zero w h.mem.2]; simp, fun F hF => ?_⟩
    rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_comp, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, D.map_branch, R.Divides.shear_of, map_mul, hF, D.clToΓ_toCl]
    exact congrArg (Polynomial.eval₂ · _ _) (RingHom.ext fun a => hF (algebraMap _ _ a))
  have prim : IsPrimitive (aeval (of X.Λ (toCl _ S φ)) H) := isPrimitive_euler (fun e => hφ
    ((D.clToΓ_toCl h.above φ).symm.trans ((D.clToΓ h.above).toMonoidHom.isOfFinOrder e).eq_one')) h0
  rw [← mapCoeff_of (algebraMap (Iwasawa X.Λ D.Γ) M.A), ← hH _ (mapCoeff_algebraMap _)]
  choose μ hμ hne using fun a : {a : M.A // a ≠ 0} => M.sep a a.2
  refine (R.Divides.isPrimitive_shear _ prim).dvd_of_forall_mapAdd _ (maximalIdeal M.A) (fun a ha => Ideal.le_radical (map_nonunit _ a ha))
    (fun a => (μ a).comp M.toP.toAddMonoidHom) (fun a r c => (congrArg _ (M.toP.map_mul _ _)).trans (hμ a r _))
    (fun a ha => by_contra fun n => hne ⟨a, n⟩ (ha _)) fun a => ?_
  rw [show mapAdd _ ((μ a).comp M.toP.toAddMonoidHom) z = mapAdd _ (μ a) (mapCoeff _ M.toP z) from
    ext_coeff fun U g => by rw [coeff_proj_mapAdd, coeff_proj_mapAdd, coeff_proj_mapCoeff]; rfl]
  refine dvd_of_forall_points (B := X.Λbar) Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans X.span_u) X.u_ne_zero hπ prim
    fun y _ h1 hy m U I hθ hm hU => ?_
  rw [mapCoeff_aeval, ← Polynomial.aeval_algHom_apply, push_of, D.clToΓ_toCl] at hy
  obtain ⟨x, rfl⟩ := exists_over h1 hφ h.ell (by rw [Polynomial.coeff_map, h0, map_one]) hy
  obtain ⟨t, ht, e⟩ := descend (x.asIdeal.comap (boundaryRingReduction X).π) (M.toP.comp (algebraMap _ _)) (μ a) (hμ a) I (mapCoeff _ M.toP z)
    fun C _ _ i j hi hj hI => by
      let _ := ((j.comp (algebraMap M.P _)).comp M.toP).toAlgebra
      have : IsScalarTower (Iwasawa X.Λ D.Γ) M.A C := .of_algebraMap_eq fun a => (hj a).symm
      obtain ⟨ψ, hψ⟩ : ∃ ψ : Iwasawa M.A (Cl D.K.toSubgroup S) →ₐ[M.A] C, ∀ z, ψ z = j (mapCoeff _ M.toP z) :=
        ⟨⟨j.comp (mapCoeff _ M.toP), fun a => congrArg j (mapCoeff_algebraMap _ a)⟩, fun _ => rfl⟩
      rw [← hψ]
      refine vanish P hX M hk h hz x h1 (m := m) (U := U) i hi ⟨_, rfl⟩ ψ ?_ (fun g hg => ?_) ?_
      · rw [← hI _ hm, mapCoeff_algebraMap, hj]; rfl
      · simpa only [hψ, map_sub, map_one, mapCoeff_of, sub_eq_zero] using hI _ (hU g hg)
      · rw [← hI _ hθ, ← RingHom.comp_apply j, hH _ fun a => by rw [RingHom.comp_apply, mapCoeff_algebraMap, hj], hψ,
          RingHom.comp_apply, mapCoeff_of, mapCoeff_of]
  rw [Ideal.mem_comap, boundaryRing_pi_algebraMap] at ht
  exact ⟨t, ht, e⟩

end ArtinSoluble.L.Rep.Frob
