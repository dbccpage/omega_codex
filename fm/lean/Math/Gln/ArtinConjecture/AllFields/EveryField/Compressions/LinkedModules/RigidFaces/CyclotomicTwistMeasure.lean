import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.TaylorCoefficients
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.RigidZetaProduct
open ArtinSoluble Iwasawa BlockStep₂ IsLocalRing
open scoped BlockStep₂.Dv
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O O' κ K : Type} [CommRing O] [CommRing O'] [Field κ] [CharP κ p] [Field K]

scoped instance completeNoetherianLocal_field : CA.IsCNL κ := {}

theorem of_dvd_prod {ι : Type} [Fintype ι] {L : Iwasawa κ (ClassGroupModTorsion S)} {a : ι → _} (d : L ∣ ∏ i, a i) (m : ∀ i, Moving (a i)) : Moving L := fun h H => by
  have := RegularLocalRings.ufd (Iwasawa κ (ClassGroupModTorsion S))
  by_contra u
  obtain ⟨q, pr, dq⟩ : ∃ q, (Ideal.span {q}).IsPrime ∧ q ∣ h := by
    obtain rfl | z := eq_or_ne h 0
    · exact ⟨0, by rw [Ideal.span_singleton_zero]; infer_instance, dvd_rfl⟩
    exact (WfDvdMonoid.exists_irreducible_factor u z).imp fun q k => ⟨(Ideal.span_singleton_prime k.1.ne_zero).2 k.1.prime, k.2⟩
  obtain ⟨I, pI, mI⟩ := RigidFaces.exists_prime (.span {q}) (by simp)
  simp only [Ideal.mem_span_singleton] at mI
  obtain ⟨i, -, k⟩ := Ideal.IsPrime.prod_mem_iff.1 (I.mem_of_dvd d ((mI L).2 fun ω c => dq.trans (H ω c)))
  exact pr.ne_top (Ideal.span_singleton_eq_top.2 (m i q ((mI _).1 k)))
theorem of_dvd {L a : Iwasawa κ (ClassGroupModTorsion S)} (d : L ∣ a) (m : Moving a) : Moving L := of_dvd_prod (a := fun _ : Unit => a) (by simpa) fun _ => m

theorem exists_class (η : S.homs ℤ_[p]) : ∃ φ : LocallyConstant (ClassGroupModTorsion S) ℤ, ∀ g, φ (toG S g) = (PadicInt.toZMod (η.1 g)).val := by
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 η.2
  obtain ⟨k, hk⟩ : ∃ k : ClassGroupModTorsion S →* Multiplicative ℤ_[p], ∀ g, (k (toG S g)).toAdd = η.1 g :=
    ⟨QuotientGroup.lift (BlockStep₂.tor S) f fun _ m => (f.isOfFinOrder ((IsFiniteZpModule.isClosed_torsion (G := S.LevelClassGroup)).closure_subset m)).eq_one', fun g => (e g).symm⟩
  refine ⟨⟨fun g => (PadicInt.toZMod (k g).toAdd).val, (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_⟩, fun g => by rw [LocallyConstant.coe_mk, hk]⟩
  filter_upwards [((IsFiniteZpModule.isOpen_range_pow (p := p) (ClassGroupModTorsion S) 1).preimage (continuous_div_right' x)).mem_nhds (x := x) ⟨1, by simp⟩] with g ⟨c, (e : c ^ _ = g / x)⟩
  rw [← eq_div_iff_mul_eq'.1 e]; simp

theorem dvd_of_masses {h : Iwasawa κ (ClassGroupModTorsion S)} {ν : Iwasawa (Iwasawa κ (Multiplicative ℤ_[p])) (ClassGroupModTorsion S)} (d : ∀ ω, ∃ μ, h ∣ μ ∧ ∀ φ, integral (integral ν φ) ω = integral μ φ) :
    mapCoeff _ (algebraMap κ _) h ∣ ν := by
  choose μ d e using d
  obtain ⟨s, hs⟩ : ∃ s : Iwasawa κ (ClassGroupModTorsion S) →ₗ[κ] Iwasawa κ (ClassGroupModTorsion S), ∀ x, h ∣ x → h * s x = x := by
    obtain rfl | z := eq_or_ne h 0
    · exact ⟨0, by simp⟩
    refine ((LinearMap.mulLeft κ h).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (mul_right_injective₀ z))).imp ?_
    rintro s k _ ⟨x, rfl⟩; exact congrArg (h * ·) (LinearMap.congr_fun k x)
  have add (a b) : μ (a + b) = μ a + μ b := ext_integral.2 fun φ => by rw [← e, map_add, e, e]; exact ((Kernel.int κ φ).map_add _ _).symm
  have this (φ) : ∃ q : Iwasawa κ (Multiplicative ℤ_[p]), ∀ ω, integral q ω = integral (s (μ ω)) φ :=
    (integral_bijective.2 (.mk' (fun ω => Kernel.int κ φ (s (μ ω))) (by simp [add]))).imp fun _ => DFunLike.congr_fun
  choose q hq using this
  obtain ⟨Q, hQ⟩ := integral_bijective.2 (.mk' q fun a b => ext_integral.2 fun ω => by rw [hq, map_add, ← hq, ← hq]; exact ((Kernel.int κ ω).map_add _ _).symm)
  refine ⟨Q, ext_integral.2 fun φ => ext_integral.2 fun ω => ?_⟩
  have k (x φ) : integral (mapAdd (ClassGroupModTorsion S) (Kernel.int κ ω).toAddMonoidHom x) φ = integral (integral x φ) ω := integral_map _ (coeff_proj_mapAdd _ x) φ
  rw [e, ← k, mapAdd_mapCoeff_mul _ _ (fun a b => by rw [← Algebra.smul_def]; exact (Kernel.int κ ω).map_smul a b),
    show mapAdd _ (Kernel.int κ ω).toAddMonoidHom Q = s (μ ω) from ext_integral.2 fun φ => by rw [k, hQ]; exact hq φ ω, hs _ (d ω)]

variable [CA.IsCNL O] [CharP O p] [CA.IsCNL O'] [CharP O' p]
theorem integral_taylor (μ : Iwasawa O (ClassGroupModTorsion S)) (φ) : integral ((Pt.univ O (ClassGroupModTorsion S)).taylor μ) φ = RigidFaces.wt φ μ := by
  have : IsLocalHom (Pt.univ O (ClassGroupModTorsion S)) := ⟨fun _ h => h⟩
  obtain ⟨l, e⟩ := Dv.letter_int (O := Iwasawa O (ClassGroupModTorsion S)) φ
  rw [← e, wt_eq]
  refine (l.integ_taylor _ μ).trans (congrArg _ (funext fun g => ?_))
  rw [map_intCast, mul_comm]; rfl

theorem integral_single {O G : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (c : O) (g : G) (φ) : integral (c • of O g) φ = φ g • c := by
  rw [← Kernel.int_apply, map_smul, Kernel.int_apply, Div.integral_of (p := p), zsmul_eq_mul']; rfl

variable (O) in
theorem exists_der {η : S.homs ℤ_[p]} {φ : LocallyConstant (ClassGroupModTorsion S) ℤ} (h : ∀ g, φ (toG S g) = (PadicInt.toZMod (η.1 g)).val) :
    ∃ d : Iwasawa O (ClassGroupModTorsion S) →+ Iwasawa O (ClassGroupModTorsion S), (∀ μ, d μ = RigidFaces.wt φ μ) ∧ ∀ μ ν, d (μ * ν) = μ * d ν + ν * d μ := by
  have key {A : Type} [CommRing A] [CA.IsCNL A] [CharP A p] (μ ν : Iwasawa A (ClassGroupModTorsion S)) : integral (μ * ν) φ = integral μ 1 * integral ν φ + integral ν 1 * integral μ φ := by
    have l := Dv.letter_int (p := p) (O := A) (G := ClassGroupModTorsion S)
    have c (g) : (φ (toG S g) : A) = ZMod.castHom dvd_rfl A (PadicInt.toZMod (η.1 g)) := by rw [h, Int.cast_natCast, ZMod.natCast_val]; rfl
    have := Dv.integ_mul (p := p) μ (fun i g => (![1, φ] i g : ℤ)) (fun i g => (![φ, 1] i g : ℤ)) (l φ).1 (fun _ => (l _).1) (fun _ => (l _).1)
      ((toG_surjective S).forall₂.2 fun g k => by rw [← map_mul, c, η.2.1, map_add, map_add, ← c, ← c]; simp) ν
    simp only [(l _).2] at this
    rw [this, Fin.sum_univ_two, mul_comm (integral ν 1)]; rfl
  refine ⟨.mk' (RigidFaces.wt φ) fun μ ν => ?_, fun _ => rfl, fun μ ν => ?_⟩
  · simp only [← integral_taylor, ← Kernel.int_apply, map_add]
  · simp only [AddMonoidHom.mk'_apply]
    rw [← integral_taylor, map_mul, key]; simp only [integral_taylor, RigidFaces.wt_one]

variable (γ : ClassGroupModTorsion S →ₜ* Multiplicative ℤ_[p])
def T : Iwasawa O (ClassGroupModTorsion S) →+* Iwasawa (Iwasawa O (Multiplicative ℤ_[p])) (ClassGroupModTorsion S) := (mapCoeff _ (push O γ).toRingHom).comp (Pt.univ O (ClassGroupModTorsion S)).taylor
theorem integral_T (μ : Iwasawa O (ClassGroupModTorsion S)) (φ ω) : integral (integral (T γ μ) φ) ω = integral μ (φ * ω.comap γ.toContinuousMap) := by
  obtain ⟨l, e⟩ := Dv.letter_int (O := O) ω
  rw [T, RingHom.comp_apply, Dv.integral_coeff (p := p), integral_taylor, ← integral_wt, ← e, ← (Dv.letter_int (p := p) _).2]
  exact l.integ_push γ _
theorem T_single (c : O) (g : ClassGroupModTorsion S) : T γ (c • of O g) = (c • of O (γ g)) • of (Iwasawa O (Multiplicative ℤ_[p])) g := ext_integral.2 fun φ => ext_integral.2 fun ω => by
  rw [integral_T, integral_single, integral_single, ← Kernel.int_apply, map_zsmul, Kernel.int_apply, integral_single, smul_smul]; rfl
theorem T_map (f : O →+* O') (μ : Iwasawa O (ClassGroupModTorsion S)) : T γ (mapCoeff _ f μ) = mapCoeff _ (mapCoeff _ f) (T γ μ) := ext_integral.2 fun φ => ext_integral.2 fun ω => by
  simp only [integral_T, Dv.integral_coeff (p := p)]
theorem aug_eq {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (μ) : aug O G μ = integral μ 1 := by
  rw [← Dv.integ_one (p := p), ← (Dv.letter_int (p := p) _).2]; exact congrArg _ (funext fun _ => Int.cast_one.symm)
instance : IsLocalHom (T (O := O) γ) := ⟨fun μ u => by
  rw [Iwasawa.isUnit_iff, Iwasawa.isUnit_iff, aug_eq (p := p), aug_eq (p := p), integral_T] at u
  rw [Iwasawa.isUnit_iff, aug_eq (p := p)]; exact u⟩

theorem untwist (hγ : ∀ ω : LocallyConstant _ ℤ, Cyc (ω.comap γ.toContinuousMap)) (f : Iwasawa κ (Multiplicative ℤ_[p]) →+* K) {μ : Iwasawa κ (ClassGroupModTorsion S)} (m : Moving (mapCoeff _ f (T γ μ))) : Moving μ := fun h H => by
  have := (m (mapCoeff _ f (mapCoeff _ (algebraMap κ _) h)) fun σ c => by
    rw [wt_map]
    refine map_dvd _ (dvd_of_masses fun ω => ⟨_, H (σ * ω.comap γ.toContinuousMap) fun a b e => congrArg₂ (· * ·) (c a b e) (hγ ω a b e), fun φ => ?_⟩)
    rw [integral_wt, integral_wt, integral_T, mul_right_comm]).map (aug K _)
  exact (Iwasawa.isUnit_iff _).2 (Ne.isUnit fun z => this.ne_zero (by rw [aug_mapCoeff, aug_mapCoeff, z, map_zero, map_zero]))

include p in
theorem eq_one_of_order [IsDomain O] {x : O} (r : residue O x = 1) (o : IsOfFinOrder x) : x = 1 := by
  obtain ⟨N, pos, e⟩ := o.exists_pow_eq_one
  obtain ⟨a, m, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p (Fact.out : p.Prime).ne_one
  rw [ExpChar.pow_prime_pow_mul_eq_one_iff, ← sub_eq_zero, ← geom_sum_mul, mul_eq_zero, sub_eq_zero] at e
  have : CharP (ResidueField O) p := .of_ringHom_of_ne_zero (residue O) p (NeZero.ne p)
  exact e.resolve_left fun z => nd ((CharP.cast_eq_zero_iff (ResidueField O) p m).1 (by simpa [r] using congrArg (residue O) z))

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.RigidZetaProduct
