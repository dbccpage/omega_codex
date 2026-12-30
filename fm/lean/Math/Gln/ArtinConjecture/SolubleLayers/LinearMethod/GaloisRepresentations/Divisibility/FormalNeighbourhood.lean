import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingBounds
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Divisibility.Products
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.LeadingForm
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.UniversalTwist
noncomputable section
namespace ArtinSoluble.L.Rep
open R hiding Setting
open IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D.toR} [X.Principal]
variable {Y : SelmerModules X} {θ : Bool → Bool → System D.K.toSubgroup (BoundaryRing D X.Λ)} (P : Split Y θ)

variable (θ) in
structure Formal (M : Y.Lift) where
  k : Type
  [field : Field k]
  [algebra : Algebra M.A k]
  i : BoundaryRing D X.Λ →+* k
  ker : RingHom.ker i = lineIdeal D X.Λ
  comm : ∀ a : Iwasawa X.Λ D.Γ, i (algebraMap _ _ a) = algebraMap M.A k (algebraMap _ _ a)
  solid : ∃ μ : M.A →ₗ[Iwasawa X.Λ D.Γ] Iwasawa X.Λ D.Γ ⧸ (lineIdeal D X.Λ).comap (algebraMap (Iwasawa X.Λ D.Γ) _),
    μ ≠ 0 ∧ ∀ a, algebraMap M.A k a = 0 → μ a = 0
  divides : ∀ s b {S}, D.IsLarge S → D.CStable S → ∀ (σ : Type) [Finite σ]
    (η : Cl D.K.toSubgroup S →* (MvPowerSeries σ (Iwasawa X.Λ D.Γ))ˣ), (∀ g, (η g).1.constantCoeff = 1) →
    ∀ F : Iwasawa (BoundaryRing D X.Λ) (Cl D.K.toSubgroup S) →ₐ[BoundaryRing D X.Λ] MvPowerSeries σ (BoundaryRing D X.Λ),
    (∀ g, F (of _ g) = (η g).1.map (algebraMap _ _)) →
    Divides (MvPowerSeries σ M.A) ((M.V.base (MvPowerSeries σ k)).twist (D.branch _ b *
      (Units.map (MvPowerSeries.map (i.comp (algebraMap _ _))).toMonoidHom).comp (η.comp (toCl _ S).toMonoidHom)))
      S (rk D.toR) ((F ((θ s b).meas S)).map i)

attribute [instance] Formal.field Formal.algebra

include P in
theorem Split.divides_finite (hX : HeckeLaws X) (M : Y.Lift) {s b} (hk : Kills (θ s b)) {S} (hS : D.IsLarge S) (hc : D.CStable S)
    {x : PrimeSpectrum (BoundaryRing D X.Λbar)} (hx : D.MemOpenSet (under x)) (hh : ((under x).asIdeal.comap (algebraMap X.Λbar _)).height ≤ 1)
    (cov : Covered (under x)) {C : Type} [CommRing C] [Algebra M.A C] (c : M.P →+* C) (ec : c.comp M.toP = algebraMap _ _)
    (f : Iwasawa (BoundaryRing D X.Λ) (Cl D.K.toSubgroup S) →+* C) (r : BoundaryRing D X.Λ →+* C) (er : ∀ t, f (algebraMap _ _ t) = r t)
    (comm : ∀ a : Iwasawa X.Λ D.Γ, r (algebraMap _ _ a) = algebraMap M.A C (algebraMap _ _ a)) {m : ℕ} (hu : r (boundaryRingReduction X).u ^ m = 0)
    (un : ∀ t, (boundaryRingReduction X).π t ∉ x.asIdeal → IsUnit (r t)) (η : Cl D.K.toSubgroup S →* Cˣ) (hη : ∀ g, f (of _ g) = η g)
    {I : Ideal C} (hI : I ^ m = ⊥) (one : ∀ g, (η g : C) - 1 ∈ I) :
    Divides M.A ((M.V.base C).twist (D.branch _ b * η.comp (toCl _ S).toMonoidHom)) S (rk D.toR) (f ((θ s b).meas S)) := by
  have := System.zpFinite hS.toIsLevel
  let _ : Algebra (Iwasawa X.Λ D.Γ) C := (r.comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower (Iwasawa X.Λ D.Γ) M.A C := .of_algebraMap_eq comm
  have d : r (boundaryRingReduction X).u ∣ p := by
    have := map_dvd ((algebraMap (Iwasawa X.Λ D.Γ) C).comp (algebraMap X.Λ _)) X.u_dvd_p
    rwa [map_natCast] at this
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup (Cl D.K.toSubgroup S), ∀ g ∈ U, η g = 1 := by
    refine ⟨⟨_, IsFiniteZpModule.isOpen_range_pow (Cl D.K.toSubgroup S) (m + m)⟩, ?_⟩
    rintro _ ⟨g, rfl⟩
    have := Ideal.sup_pow_add_le_pow_sup_pow (pow_pow_sub_one_mem (J := I ⊔ .span {(p : C)})
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) (Ideal.mem_sup_left (one g)) (m + m))
    rw [hI, Ideal.span_singleton_pow, zero_dvd_iff.1 (hu.symm.dvd.trans (pow_dvd_pow_of_dvd d m))] at this
    exact Units.ext (by simpa [sub_eq_zero] using this)
  obtain ⟨f', e⟩ : ∃ f' : Level (BoundaryRing D X.Λ) U →+* C, ∀ y, f' (proj U y) = f y :=
    ⟨_, (proj (A := BoundaryRing D X.Λ) U).toRingHom.liftOfSurjective_comp_apply (proj_surjective U) ⟨f, (ker_proj U).le.trans
      (Ideal.span_le.2 (Set.forall_mem_image.2 fun g h => by simp [hη, hU g h]))⟩⟩
  have e' (t) : f' (algebraMap _ _ t) = r t := by rw [← er, ← e, AlgHom.commutes]
  obtain ⟨m', le, L, Q, adm, unr, sub, suf, H⟩ := P.exists_rows hX M.lam s b hk hS hc x hx hh m U
  obtain ⟨h₁, ⟨l, l', h₂, h₃⟩, -⟩ := H C ⟨f', fun a => e' (algebraMap _ _ a)⟩ ((e' _).trans (by rwa [map_pow]))
    (fun t n => (congrArg IsUnit (e' t)).mpr (un t n)) (D.branch _ b * η.comp (toCl _ S).toMonoidHom) fun g => by
      change (D.branch C b g : C) * η (toCl _ S g) = f' _
      rw [R.Divides.eta_apply, map_mul, R.Setting.map_branch, mul_comm, ← hη, ← e]; rfl
  obtain ⟨h, z, k⟩ := M.realises hS.toIsGoodModulus hc adm unr cov suf C ⟨c, ec⟩ m' (by rw [map_pow]; exact pow_eq_zero_of_le le hu)
    (fun t n => un _ (by rwa [boundaryRing_pi_algebraMap])) (D.branch _ b * η.comp (toCl _ S).toMonoidHom) fun g m => by
      change D.branch C b g * η (toCl _ S g) = 1
      rw [hU _ (sub g m), mul_one]; exact R.Main.branch_eq_one D.toR b (L.le_Kω m)
  refine ⟨Q, inferInstance, _, _, l, l', ⟨h, z, fun E _ _ φ => ⟨(k E φ).1, fun n => (k E φ).2 ?_⟩⟩, h₁, by rw [← e]; exact h₃⟩
  exact h₂.trans (sup_le (c := (φ ∘ₗ Submodule.mkQ _).ker) (fun _ m => (congrArg φ ((Submodule.Quotient.mk_eq_zero _).2 m)).trans φ.map_zero) n)

theorem DivisibilityProducts.exists_loc {R : Type} [CommRing R] [IsNoetherianRing R] {J 𝔮 : Ideal R} [J.IsPrime] [𝔮.IsPrime] (h : J ≤ 𝔮) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsNoetherianRing O) (ι : R →+* O), RingHom.ker ι = J ∧ ∀ t, IsUnit (ι t) ↔ t ∉ 𝔮 := by
  let J' := J.map (algebraMap R (Localization.AtPrime 𝔮))
  have : J'.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime 𝔮 h
  have : IsLocalHom (Ideal.Quotient.mk J') := .of_surjective _ Ideal.Quotient.mk_surjective
  refine ⟨_ ⧸ J', inferInstance, inferInstance, inferInstance, (Ideal.Quotient.mk J').comp (algebraMap _ _), ?_,
    fun t => (isUnit_map_iff (Ideal.Quotient.mk J') _).trans (IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔮 t)⟩
  rw [← RingHom.comap_ker, Ideal.mk_ker]; exact Ideal.under_map_of_isLocalizationAtPrime 𝔮 h

theorem DivisibilityProducts.map_twist {A C C' : Type} [CommRing A] [CommRing C] [CommRing C'] [Algebra A C] [Algebra A C'] (V : MatRep D.GK (ZMod p) A) (b)
    (f : C →+* C') (hf : ∀ a, f (algebraMap A C a) = algebraMap A C' a) {η : D.GK →* Cˣ} {η' : D.GK →* C'ˣ} (h : ∀ g, f (η g) = η' g) :
    ((V.base C).twist (D.branch _ b * η)).map f = (V.base C').twist (D.branch _ b * η') := by
  ext; simp [hf, h]

include P in
theorem Split.nonempty_formal (hX : HeckeLaws X) (M : Y.Lift) (hk : ∀ s b, Kills (θ s b)) : Nonempty (Formal θ M) := by
  obtain ⟨le, bot, hx⟩ := (exists_linePoint X).choose_spec
  have cov : Covered (under (exists_linePoint X).choose) := .inr rfl
  generalize (exists_linePoint X).choose = x at le bot hx cov
  have pr := isPrime_lineIdeal (D := D) X.Λ
  obtain ⟨O, _, _, _, ι, ker, un⟩ := DivisibilityProducts.exists_loc le
  let _ : Algebra (Iwasawa X.Λ D.Γ) O := (ι.comp (algebraMap _ _)).toAlgebra
  let _ : Algebra (Iwasawa X.Λ D.Γ) M.P := (M.toP.comp (algebraMap _ _)).toAlgebra
  obtain ⟨μ, lin, n⟩ := M.sep 1 one_ne_zero
  obtain ⟨μ, n⟩ := DivisibilityProducts.exists_form (P := M.P) (Ideal.comap_ne_top (algebraMap (Iwasawa X.Λ D.Γ) _) pr.ne_top) ⟨μ.toAddHom, lin⟩ n
  obtain ⟨C, _, o, c, k, _, q, comm, nil, cof, inj, μ, n, solid⟩ := DivisibilityProducts.exists_field M.toP (u := ι (boundaryRingReduction X).u)
    (by rw [un, not_not, Ideal.mem_comap, ((boundaryRingReduction X).ker _).2 dvd_rfl]; exact zero_mem _) (by rw [← ker]; rfl) μ n
  let _ : Algebra M.A k := (q.comp (c.comp M.toP)).toAlgebra
  refine ⟨{ k, i := q.comp (o.comp ι), comm := fun a => congrArg q (comm a)
            ker := (RingHom.ker_comp_of_injective ι ((injective_iff_map_eq_zero (q.comp o)).2 inj)).trans ker
            solid := ⟨μ ∘ₗ (AlgHom.mk (R := Iwasawa X.Λ D.Γ) M.toP fun _ => rfl).toLinearMap, fun e => n (M.toP.map_one ▸ LinearMap.congr_fun e 1), solid⟩
            divides := ?_ }⟩
  intro s b S hS hc σ _ η one F hF
  have := System.zpFinite hS.toIsLevel
  obtain ⟨T, _, t, ψ, hψ, zero, I⟩ := DivisibilityProducts.exists_trunc σ q cof
  have : CA.IsCNL M.A := {}
  have : CA.IsCNL (MvPowerSeries σ M.A) := {}
  have : IsLocalHom (algebraMap M.A (MvPowerSeries σ M.A)) := ⟨fun a h => by simpa [MvPowerSeries.algebraMap_apply] using h.map MvPowerSeries.constantCoeff⟩
  have : PComplete p M.A := .of_mem (maximalIdeal _) (by
    simpa only [map_natCast] using map_nonunit (algebraMap _ M.A) _ (PComplete.mem_maximalIdeal p (Iwasawa X.Λ D.Γ)))
  let _ (m) : Algebra (MvPowerSeries σ M.A) (T m) := ((t m).comp (MvPowerSeries.map (c.comp M.toP))).toAlgebra
  let ηA := (Units.map (MvPowerSeries.map (σ := σ) (algebraMap (Iwasawa X.Λ D.Γ) M.A)).toMonoidHom).comp η
  have oneA (g) : ((ηA g).1 - 1).constantCoeff = 0 := by simp [ηA, one]
  have rep : ((M.V.base (MvPowerSeries σ M.A)).twist (D.branch _ b * ηA.comp (toCl _ S).toMonoidHom)).IsRep (MvPowerSeries σ M.A) S := by
    have h := ((M.isLift.isRep hS.toIsModulus).base (MvPowerSeries σ M.A)).extend (MvPowerSeries σ M.A)
    convert R.Main.isRep_branch D.toR (h.twist_cl (χ := ηA) (isCont_char_iff.2 fun n => ?_)) b using 1
    · exact MonoidHom.ext fun g => mul_smul ..
    · refine Filter.eventually_of_mem ((IsFiniteZpModule.isOpen_range_pow (Cl D.K.toSubgroup S) n).mem_nhds (one_mem _)) ?_
      rintro _ ⟨g, rfl⟩
      rw [powMonoidHom_apply, map_pow, Units.val_pow_eq_pow_val]
      exact pow_pow_sub_one_mem (J := maximalIdeal _) h.p_mem (fun u => (u.map MvPowerSeries.constantCoeff).ne_zero (oneA g)) n
  have d := DivisibilityProducts.divides_pi (C := T) (r := rk D.toR) (Θ := (t · ((F ((θ s b).meas S)).map (o.comp ι)))) rep D.K_complex hS.toIsLevel fun m => by
    let j := (t m).comp MvPowerSeries.C
    let _ : Algebra M.A (T m) := ((j.comp c).comp M.toP).toAlgebra
    have e (a) : algebraMap _ (T m) (algebraMap M.A (MvPowerSeries σ M.A) a) = algebraMap M.A (T m) a :=
      congrArg (t m) (MvPowerSeries.map_C (c.comp M.toP) a)
    obtain ⟨I, hI, mem⟩ := I m
    have d := P.divides_finite hX M (hk s b) hS hc hx (by simp [bot]) cov (j.comp c) rfl ((t m).comp ((MvPowerSeries.map (o.comp ι)).comp F.toRingHom))
      (j.comp (o.comp ι)) (fun a => congrArg (t m) ((congrArg _ (F.commutes a)).trans (MvPowerSeries.map_C (o.comp ι) a))) (fun a => congrArg j (comm a))
      ((map_pow j _ m).symm.trans (zero m _ (nil m))) (fun a n => ((un a).2 n).map (j.comp o))
      ((Units.map (algebraMap (MvPowerSeries σ M.A) (T m)).toMonoidHom).comp ηA)
      (fun g => congrArg (t m) ((congrArg (MvPowerSeries.map (o.comp ι)) (hF g)).trans (MvPowerSeries.ext fun _ => comm _))) hI fun g => by
        have := mem (((ηA g).1 - 1).map (c.comp M.toP)) (by rw [MvPowerSeries.constantCoeff_map, oneA, map_zero])
        rwa [map_sub, map_sub, map_one, map_one] at this
    have d := d.map (algebraMap M.A (MvPowerSeries σ M.A)) (.id _) fun a => (e a).symm
    exact (congrArg (Divides _ · _ _ _) (DivisibilityProducts.map_twist M.V b _ e (by exact fun _ => rfl))).mpr d
  have e (a : MvPowerSeries σ M.A) : ψ (algebraMap _ _ a) = a.map (algebraMap M.A k) := hψ (a.map (c.comp M.toP))
  have d := d.map (.id _) ψ e
  rw [hψ] at d
  rw [← DivisibilityProducts.map_twist M.V b (ψ.comp (algebraMap (MvPowerSeries σ M.A) _)) (η := ηA.comp (toCl _ S).toMonoidHom) (fun a => e _)
    (by exact fun g => (e _).trans (MvPowerSeries.ext fun _ => congrArg q (comm _).symm))]
  exact d

end ArtinSoluble.L.Rep
