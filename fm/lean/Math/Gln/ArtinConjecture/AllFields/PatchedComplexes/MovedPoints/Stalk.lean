import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPointDefs
import Gln.ArtinConjecture.AllFields.CharacterSpaces.ProductStalk
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Polar
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.MovedPoints
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n k : ℕ} {O Γ Γ' R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] [CommRing R] [CommRing R']
  {Pa : Patched E O} {A B K K' : Type} [CommRing A] [CommRing B] [Field K] [Field K'] [CharP K p] [CharP K' p]

theorem charP [IsLocalRing R] (h : (p : R) ∈ maximalIdeal R) : CharP (ResidueField R) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rwa [← map_natCast (residue R), residue_eq_zero_iff])

theorem perfect [IsLocalRing R] [PerfectField K] {r : R →+* K} (su : Function.Surjective r) : PerfectField (ResidueField R) :=
  .of_ringEquiv ((Ideal.quotEquivOfEq (ker_eq_maximalIdeal r su).symm).trans (RingHom.quotientKerEquivOfSurjective su)).symm

variable (O Γ) in
theorem patch : IsPatch p (of O (G := Γ)) := by
  have H : ∀ a : O, (p : O) ∣ a ↔ residue O a = 0 := fun a => by rw [residue_eq_zero_iff, IsCoef.maximalIdeal_eq, Ideal.mem_span_singleton]
  have := charP (PComplete.mem_maximalIdeal p O)
  have := FFinite.of_completeNoetherianLocal p O
  have h := RelPerf.Perf.of_hom (residue O) residue_surjective H
  exact .iwasawa Γ (.of_perfect (mem_nonZeroDivisors_of_ne_zero (NeZero.ne _)) h.1 h.2)

scoped instance (priority := 50) fFinite_coef : FFinite p O := .of_completeNoetherianLocal p O

scoped instance isCM_iwasawa : IsCM (Iwasawa O Γ) :=
  have : IsPrincipalIdealRing O := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain O) _ (by simp) (maximalIdeal O).IsPrincipal (by simp)).2
    ⟨_, IsCoef.maximalIdeal_eq⟩
  have := ArtinAllFields.RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ O
  inferInstance

section
variable [IsCNL R] {r : R →+* K} (su : Function.Surjective r) {f : A →+* B} (h : PEtale p f)
include su h
theorem lift' (a : A →+* R) (b : B →+* K) (e : b.comp f = r.comp a) : ∃! x : B →+* R, x.comp f = a ∧ r.comp x = b :=
  have : IsAdicComplete (RingHom.ker r) R := by rw [ker_eq_maximalIdeal r su]; infer_instance
  h.lift r su (by simp) a b e

theorem ext' {x y : B →+* R} (e : x.comp f = y.comp f) (c : r.comp x = r.comp y) : x = y := (lift' su h (y.comp f) (r.comp y) rfl).unique ⟨e, c⟩ ⟨rfl, rfl⟩

omit h in
theorem patch_lift {G : Type} [CommGroup G] {δ : G →* B} (h : IsPatch p δ) (χ : G →* R) (b : B →+* K) (e : ∀ g, b (δ g) = r (χ g)) :
    ∃! x : B →+* R, (∀ g, x (δ g) = χ g) ∧ r.comp x = b :=
  have : IsAdicComplete (RingHom.ker r) R := by rw [ker_eq_maximalIdeal r su]; infer_instance
  h.lift r su (by simp) χ b e

omit h in
theorem patch_ext {G : Type} [CommGroup G] {δ : G →* B} (h : IsPatch p δ) {x y : B →+* R} (e : ∀ g, x (δ g) = y (δ g)) (c : ∀ b, r (x b) = r (y b)) : x = y :=
  (patch_lift su h (y.toMonoidHom.comp δ) (r.comp y) fun _ => rfl).unique ⟨e, RingHom.ext c⟩ ⟨fun _ => rfl, rfl⟩
end

section
variable [IsNoetherianRing A] [IsCM A]
theorem ultra_compl [IsLocalRing A] : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : IsCM B) (f : A →+* B) (e : UltraRing A ≃+* UltraRing B),
    f.Flat ∧ IsLocalHom f ∧ ∀ a, e (UltraRing.mk a) = OperatorCalculus.ultra f a := by
  have fg := IsNoetherian.noetherian (maximalIdeal A)
  let f := algebraMap A (AdicCompletion (maximalIdeal A) A)
  have mx : maximalIdeal _ = (maximalIdeal A).map f := AdicCompletion.maximalIdeal_eq_map
  have ze (a) : OperatorCalculus.ultra f a = 0 ↔ a ∈ UltraRing.null A := UltraRing.mk_eq_zero.trans <| forall_congr' fun n =>
    Filter.eventually_congr (.of_forall fun m => by rw [mx]; exact completion_algebraMap_mem fg n _)
  let g : UltraRing A →+* _ := Ideal.Quotient.lift _ (OperatorCalculus.ultra f) fun a => (ze a).2
  refine ⟨_, _, {}, inferInstance, f, .ofBijective g ⟨RingHom.lift_injective_of_ker_le_ideal _ _ fun a => (ze a).1, UltraRing.mk_surjective.forall.2 fun b => ?_⟩,
    RingHom.flat_algebraMap_iff.2 inferInstance, inferInstance, fun _ => rfl⟩
  choose a ha using fun n => completion_approx fg n (b n)
  refine ⟨UltraRing.mk a, (Ideal.Quotient.eq.2 fun n => ?_).symm⟩
  filter_upwards [Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop n)] with m hm
  exact Ideal.pow_le_pow_right hm (by rw [mx]; exact ha m)

variable [FFinite p A] [IsCNL R] {𝔰 : Ideal A} {y : (ℕ → A) →+* R}

variable (p 𝔰) in
theorem etale_ultra [𝔰.IsPrime] : PEtale p (OperatorCalculus.ultra (algebraMap A (Localization.AtPrime 𝔰))) :=
  .of_comp ((PEtale.ultraRing p (Localization.AtPrime 𝔰)).comp (.of_formallyEtale (A := A))) (.pi p A ℕ)

theorem ultra_flat (h : IsUltra 𝔰 y) [FFinite p R] (et : PEtale p y) (hp : (p : R) ∈ maximalIdeal R) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : IsCM B) (x : A →+* B) (g : UltraRing B →+* R),
      x.Flat ∧ (maximalIdeal B).comap x = 𝔰 ∧ g.Flat ∧ y = g.comp (OperatorCalculus.ultra x) := by
  obtain ⟨_, g, rfl⟩ := h
  obtain ⟨B, _, _, _, f, e, fl, _, he⟩ := ultra_compl (A := Localization.AtPrime 𝔰)
  refine ⟨B, _, ‹_›, ‹_›, f.comp (algebraMap _ _), g.comp e.symm, (RingHom.flat_algebraMap_iff.2 inferInstance).comp fl, ?_,
    (RingHom.Flat.of_bijective e.symm.bijective).comp ((et.of_comp (etale_ultra p 𝔰)).flat (maximalIdeal_le_jacobson _ hp)),
    RingHom.ext fun a => congrArg g (e.eq_symm_apply.2 (he _))⟩
  rw [← Ideal.comap_comap, maximalIdeal_comap]
  exact Localization.AtPrime.under_maximalIdeal
end

section
variable [IsCNL R] [PerfectField (ResidueField R)] (hp : (p : R) ∈ maximalIdeal R) (y : (ℕ → Iwasawa O Γ) →+* R)
include hp

theorem lowStalk : ∃ (R₀ : Type) (_ : CommRing R₀) (_ : IsCNL R₀) (_ : PerfectField (ResidueField R₀)) (y₀ : (ℕ → Iwasawa O Γ) →+* R₀) (ι : R₀ →+* R),
    IsStalk p (base y₀) (residue R₀) ∧ IsLocalHom ι ∧ Function.Surjective ((residue R).comp ι) ∧ ι.comp y₀ = y ∧
    ∀ (k : ℕ) (δ : S.Tor k →ₜ* Γ) 𝔰, IsUltra 𝔰 (movedPointPullback y δ) → IsUltra 𝔰 (movedPointPullback y₀ δ) := by
  have := charP hp
  obtain ⟨R₀, _, f, r, ⟨_, su, et, fl⟩, e⟩ := exists_isStalk p ((residue R).comp (base y))
  obtain ⟨y₀, ⟨rfl, h⟩, -⟩ := lift' su (.pi p _ ℕ) f ((residue R).comp y) e.symm
  obtain ⟨ι, ⟨k, rfl⟩, -⟩ := lift' residue_surjective et (base y) r e
  have := IsLocalHom.of_surjective _ su
  refine ⟨R₀, _, ‹_›, perfect su, y₀, ι, ⟨‹_›, residue_surjective, et, fl⟩, isLocalHom_of_comp _ (residue R), su,
    ext' residue_surjective (.pi p _ ℕ) k h, fun k δ 𝔰 ⟨i, g, hg⟩ => ?_⟩
  obtain ⟨x, hx, -⟩ := lift' su (etale_ultra p 𝔰) (movedPointPullback y₀ δ) ((residue R).comp g) ((congrArg (residue R).comp hg).symm.trans (congrArg (movedPointPullback · δ) h.symm))
  exact ⟨i, x, hx.1.symm⟩

theorem stalk_flat {δ : S.Tor k →ₜ* Γ} (par : IsPar δ) (st : PEtale p (base y)) {𝔰} (h : IsUltra 𝔰 (movedPointPullback y δ)) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : IsCM B) (x : Pt O (S.Tor k) B) (g : UltraRing B →+* R),
      x.Flat ∧ x.centre = 𝔰 ∧ g.Flat ∧ movedPointPullback y δ = g.comp (OperatorCalculus.ultra x) := by
  have := charP hp
  obtain ⟨R₀, _, _, _, y₀, ι, st₀, _, su, e, ul⟩ := lowStalk (S := S) hp (movedPointPullback y δ)
  have id {R : Type} [CommRing R] (y : (ℕ → S.𝔸 O k) →+* R) : movedPointPullback y (.id _) = y :=
    RingHom.ext fun a => congrArg y (funext fun m => RingHom.congr_fun (Pt.univ O _).pull_id (a m))
  have h₀ := ul k (.id _) 𝔰
  rw [id, id] at h₀
  have hp₀ : (p : R₀) ∈ maximalIdeal R₀ := by rwa [← maximalIdeal_comap ι, Ideal.mem_comap, map_natCast]
  have := FFinite.of_completeNoetherianLocal p R₀
  have : PComplete p R₀ := .of_mem _ hp₀
  obtain ⟨B, _, _, _, x, g, a, b, c, d⟩ := ultra_flat (h₀ h) (.of_comp st₀.etale (.pi p _ ℕ)) hp₀
  refine ⟨B, _, ‹_›, ‹_›, x, ι.comp g, a, b, c.comp ?_, by rw [← e, d]; rfl⟩
  obtain ⟨ρ, hρ⟩ := par
  have : IsFiniteZpModule p ρ.toMonoidHom.ker := by have : IsClosed (ρ.toMonoidHom.ker : Set Γ) := isClosed_eq ρ.continuous continuous_const; exact .subgroup _ this
  have hk (a) (h : ρ a = 1) : a / δ (ρ a) = a := by simp [h]
  obtain ⟨π, s, hπ, ker⟩ := Common.exists_split ((patch O Γ).comp st) ((patch O _).comp st₀.etale) ρ.toMonoidHom
    ((MonoidHom.id Γ / (δ.comp ρ).toMonoidHom).codRestrict ρ.toMonoidHom.ker fun a => by simp [hρ]) δ.toMonoidHom (Subgroup.subtype _) hρ
    (fun a => Subtype.ext (div_eq_one.2 (congrArg δ (hρ a).symm))) (·.2) (fun a => Subtype.ext (hk a a.2)) ι
    (fun a => (RingHom.congr_fun e _).trans (congrArg y (funext fun _ => by simp))) (residue R) su
    (fun a h k => by obtain rfl : a = 1 := (hk a h).symm.trans (congrArg Subtype.val k)
                     simp)
  have inj : Function.Injective π := by
    rw [RingHom.injective_iff_ker_eq_bot, ker, Ideal.span_eq_bot]
    rintro _ ⟨a, ⟨h, k⟩, rfl⟩
    obtain rfl : a = 1 := (hk a h).symm.trans (congrArg Subtype.val k)
    simp
  rw [← RingHom.Flat.comp_iff_of_bijective_left ⟨inj, s⟩, hπ]
  exact RingHom.flat_algebraMap_iff.2 inferInstance
end

open Classical in
def ind (U : OpenSubgroup S.LevelClassGroup) (c : S.LevelClassGroup ⧸ U.toSubgroup) (g : F.G) : ℤ_[p] := if (S.toCl g : S.LevelClassGroup ⧸ U.toSubgroup) = c then 1 else 0

open Classical in
theorem isFn_ind (U : OpenSubgroup S.LevelClassGroup) (c) : S.IsFn (ind U c) :=
  have := QuotientGroup.discreteTopology (N := U.toSubgroup) U.isOpen
  ⟨⟨(fun x : S.LevelClassGroup ⧸ U.toSubgroup => if x = c then 1 else 0) ∘ QuotientGroup.mk, 
    Continuous.comp continuous_of_discreteTopology (QuotientGroup.continuous_mk (N := U.toSubgroup))⟩, rfl⟩

theorem int_ind (μ : Iwasawa K S.LevelClassGroup) (U c) : S.int μ (ind U c) = (Iwasawa.proj U μ).coeff c := by
  classical
  have := pow_dvd_moment_sub_sum μ (isFn_ind U c).continuous 1 U (fun x => if x = c then 1 else 0) fun g => by simp [ind]
  rw [pow_one, CharP.cast_eq_zero, zero_dvd_iff, sub_eq_zero] at this
  exact this.trans (by simp +contextual)

theorem int_ext {μ ν : Iwasawa K S.LevelClassGroup} (h : ∀ U c, S.int μ (ind (S := S) U c) = S.int ν (ind U c)) : μ = ν :=
  Iwasawa.ext fun U => by ext c; simpa only [int_ind] using h U c

omit [IsFiniteZpModule p Γ] in
theorem mapCoeff_mem (g : K →+* K') {I : Ideal (Iwasawa K Γ)} {x} : mapCoeff Γ g x ∈ I.map (mapCoeff Γ g) ↔ x ∈ I := by
  refine ⟨fun h => ?_, Ideal.mem_map_of_mem _⟩
  obtain ⟨t, t1, t2⟩ : ∃ t : K' →+ K, t 1 = 1 ∧ ∀ a b, t (a * g b) = t a * b := by
    let := g.toAlgebra
    obtain ⟨t, h⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero' K')
    exact ⟨t, h, fun a b => by rw [mul_comm, mul_comm _ b]; exact t.map_smul b a⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Iwasawa K' Γ → Iwasawa K Γ, ∀ U a, Iwasawa.proj U (ρ a) = (Iwasawa.proj U a).map t :=
    ⟨fun a => .mk (fun U => (Iwasawa.proj U a).map t) fun U V h => by
      simp only [← transition_proj h a]
      induction Iwasawa.proj U a using Level.induction <;> simp_all [MonoidAlgebra.map_add], fun _ _ => rfl⟩
  have mul (a b) : ρ (a * mapCoeff Γ g b) = ρ a * b := Iwasawa.ext fun U => by
    simp only [hρ, map_mul, proj_mapCoeff]
    induction Iwasawa.proj U a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h k => simp only [add_mul, MonoidAlgebra.map_add, h, k]
    | single => induction Iwasawa.proj U b using MonoidAlgebra.induction_linear <;> simp_all [mul_add, MonoidAlgebra.map_add]
  have : ∀ b ∈ I.map (mapCoeff Γ g), ∀ a, ρ (a * b) ∈ I := fun b hb => by
    induction hb using Submodule.span_induction with
    | mem _ h => obtain ⟨b, hb, rfl⟩ := h; exact fun a => mul a b ▸ I.mul_mem_left _ hb
    | zero => intro a; rw [← map_zero (mapCoeff Γ g), mul, mul_zero]; exact zero_mem _
    | add _ _ _ _ h k => intro a; convert add_mem (h a) (k a); exact Iwasawa.ext fun U => by simp [hρ, mul_add, MonoidAlgebra.map_add]
    | smul c _ _ h => intro a; simpa only [smul_eq_mul, mul_assoc] using h (a * c)
  have := this _ h 1
  rwa [mul, show ρ 1 = 1 from Iwasawa.ext fun U => by simp [hρ, MonoidAlgebra.one_def, t1], one_mul] at this

theorem int_taylor (μ : Iwasawa K S.LevelClassGroup) {f f'} (h : S.IsFn f) (h' : S.IsFn f') : S.int (S.int ((Pt.univ K S.LevelClassGroup).taylor μ) f) f' = S.int μ (f * f') := by
  have e (μ) : Pt.taylor (aug K S.LevelClassGroup).toRingHom μ = μ := by
    have : RingHom.id _ = Pt.taylor (aug K S.LevelClassGroup).toRingHom :=
      ringHom_ext' (maximalIdeal _) (PComplete.mem_maximalIdeal p _) (fun g => by simp [isUnit_iff]) (fun a => by simp [PolarWords.taylor_algebraMap])
        fun g => by simp [Pt.taylor_of, Pt.coe_chr]
    exact (RingHom.congr_fun this μ).symm
  have := moment_moment_taylor₂ μ h.continuous h'.continuous (aug K S.LevelClassGroup).toRingHom
  rwa [e, e] at this

theorem isFibreTaylorCondition_mapCoeff_iff (g : K →+* K') (μ : Iwasawa K S.LevelClassGroup) : IsFibreTaylorCondition S (mapCoeff _ g μ) ↔ IsFibreTaylorCondition S μ := by
  have z {f} (h : S.IsFn f) : S.int (mapCoeff _ g μ) f = 0 ↔ S.int μ f = 0 := by rw [← map_int μ h, map_eq_zero]
  have t : mapCoeff _ g (S.int ((Pt.univ K S.LevelClassGroup).taylor μ) F.dε) = S.int ((Pt.univ K' S.LevelClassGroup).taylor (mapCoeff _ g μ)) F.dε := int_ext fun U c => by
    rw [← map_int _ (isFn_ind U c), int_taylor _ isFn_dε (isFn_ind U c), int_taylor _ isFn_dε (isFn_ind U c), map_int _ (isFn_dε.mul (isFn_ind U c))]
  have m := mapCoeff_mem g (I := Ideal.span {μ} ⊔ tors K S.LevelClassGroup) (x := S.int ((Pt.univ K S.LevelClassGroup).taylor μ) F.dε)
  rw [t, show (Ideal.span {μ} ⊔ tors K S.LevelClassGroup).map (mapCoeff _ g) = Ideal.span {mapCoeff _ g μ} ⊔ tors K' S.LevelClassGroup by
    simp [Ideal.map_sup, tors, augIdeal, Ideal.map_span, Set.image_image]] at m
  exact ⟨fun ⟨a, b, ⟨η, h, c⟩, d⟩ => ⟨(z isFn_one).1 a, (z isFn_dε).1 b, ⟨η, h, (z (isFn_of_mem h)).not.1 c⟩, m.not.1 d⟩,
    fun ⟨a, b, ⟨η, h, c⟩, d⟩ => ⟨(z isFn_one).2 a, (z isFn_dε).2 b, ⟨η, h, (z (isFn_of_mem h)).not.2 c⟩, m.not.2 d⟩⟩

end ArtinAllFields.CyclicPatchedModules.MovedPoints
