import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.CyclotomicTwist
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.Div
open ArtinSoluble Iwasawa BlockStep₂ IsLocalRing
open MvPowerSeries (coeff)
variable {p : ℕ} [Fact p.Prime] {O R σ ι : Type} [CommRing O] [CommRing R]

section
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [Finite σ] [DecidableEq σ] (e : G ≃ₜ* Multiplicative (σ → ℤ_[p])) [CharP O p]

theorem mem_pow_iff {μ : Iwasawa O G} {k : ℕ} : μ ∈ augIdeal O .univ ^ k ↔ ∀ d : σ →₀ ℕ, d.degree < k → coeff d (coords O e μ) = 0 := by
  have : augIdeal O (.univ : Set G) = ((⊥ : Ideal O).comap MvPowerSeries.constantCoeff).comap (coords O e).toRingEquiv := by
    rw [← ker_aug (p := p)]; exact Ideal.ext fun x => (constantCoeff_coords e x).symm.congr_left
  rw [← Ideal.apply_mem_of_equiv_iff (f := (coords O e).toRingEquiv), Ideal.map_pow, this, Ideal.map_comap_of_surjective _ (RingEquiv.surjective _)]
  change coords O e μ ∈ _ ↔ _
  generalize coords O e μ = f
  refine ⟨fun h d lt => Ideal.pow_le_self (I := (⊥ : Ideal O)) (Nat.sub_ne_zero_of_lt lt) (CA.coeff_mem_pow ⊥ k h d), fun h => ?_⟩
  rw [← sub_add_cancel f (MvPowerSeries.trunc' O (Finsupp.equivFunOnFinite.symm fun _ => k) f)]
  refine add_mem (CA.mem_pow_of_coeff _ _ fun d le => by simp [MvPowerSeries.coeff_trunc', le])
    (Ideal.le_comap_pow MvPolynomial.coeToMvPowerSeries.ringHom k (Ideal.pow_right_mono (I := MvPolynomial.idealOfVars σ O) (Ideal.span_le.2 (by simp [Set.range_subset_iff])) k ?_))
  rw [MvPolynomial.mem_pow_idealOfVars_iff']
  intro d lt; simp [MvPowerSeries.coeff_trunc', h d lt]

omit [Fact p.Prime] [CharP O p] in
theorem integral_of (g : G) (φ) : integral (of O g) φ = φ g := by
  obtain ⟨U, h⟩ := Integral.exists_inv φ
  rw [integral_eq h, proj_of]; exact (Integral.lev_single h g 1).trans (mul_one _)

variable (O) in
theorem exists_fun (d : σ →₀ ℕ) : ∃ φ : LocallyConstant G ℤ, ∀ μ, coeff d (coords O e μ) = integral μ φ := by
  let U : OpenSubgroup G := ⟨_, IsFiniteZpModule.isOpen_range_pow (p := p) G d.degree⟩
  have key {O : Type} [CommRing O] [CharP O p] {μ ν : Iwasawa O G} (h : proj U μ = proj U ν) : coeff d (coords O e μ) = coeff d (coords O e ν) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    refine (mem_pow_iff e).1 ((augIdeal_le (s := (U : Set G))).2 ?_ (mem_augIdeal_iff.2 fun V le => ?_)) d (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
    · rintro _ ⟨g, rfl⟩
      simpa [sub_pow_char_pow] using Ideal.pow_mem_pow (of_sub_one_mem_augIdeal (A := O) (Set.mem_univ g)) (p ^ d.degree)
    · rw [map_sub, sub_eq_zero]; exact (μ.2 U V le).symm.trans ((congrArg _ h).trans (ν.2 U V le))
  have : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  let φ : LocallyConstant G ℤ := ⟨fun g => (coeff d (coords (ZMod p) e (of _ (g : G ⧸ U.toSubgroup).out))).val,
    (IsLocallyConstant.of_discrete fun g : G ⧸ U.toSubgroup => ((coeff d (coords (ZMod p) e (of _ g.out))).val : ℤ)).comp_continuous continuous_quot_mk⟩
  have inv : Integral.Inv U φ := fun g h k => by simp only [φ, LocallyConstant.coe_mk, k]
  refine ⟨φ, fun μ => ?_⟩
  suffices ∃ ν, proj U μ = proj U ν ∧ coeff d (coords O e ν) = Kernel.int O φ ν from this.elim fun ν h => by
    rw [key h.1, h.2, Kernel.int_apply, integral_eq inv, integral_eq inv, h.1]
  induction proj U μ using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add _ _ a b => obtain ⟨⟨x, a⟩, y, b⟩ := And.intro a b; exact ⟨x + y, by simp only [map_add, a.1, a.2, b.1, b.2, and_self]⟩
  | single g c =>
    refine ⟨c • of O g.out, by simp, ?_⟩
    simp only [map_smul]
    rw [Kernel.int_apply, integral_of, ← mapCoeff_of (ZMod.castHom dvd_rfl O : ZMod p →+* O), coords_mapCoeff]
    simp [φ]
end

open RingTheory.Sequence in
theorem pair_iff {L a : R} : IsWeaklyRegular R [L, a] ↔ IsSMulRegular R L ∧ ∀ z, L ∣ a * z → L ∣ z := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff, isSMulRegular_quotient_iff_mem_of_smul_mem]
  simp [Submodule.mem_smul_pointwise_iff_exists, dvd_def, eq_comm]

open RingTheory.Sequence in
theorem reg_ker (ρ : R →+* O) (su : Function.Surjective ρ) {l : List R} (h : IsWeaklyRegular O (l.map ρ)) : IsWeaklyRegular (R ⧸ RingHom.ker ρ) l :=
  (AddEquiv.isWeaklyRegular_congr (e := (RingHom.quotientKerEquivOfSurjective su).toAddEquiv)
    (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a _ => by rintro ⟨x⟩; exact ρ.map_mul a x))).2 h

theorem ne_zero {E : ImagQuad p} {F : Fld E} {S : F.Lev} [Nontrivial R] {L : Iwasawa R (ClassGroupModTorsion S)} (mov : Moving L) : L ≠ 0 := fun z =>
  ((mov 0 fun ω _ => zero_dvd_iff.2 (ext_integral.2 (by simp [integral_wt, z]))).map (aug R _)).ne_zero (map_zero _)

theorem dvd_of_isRig {E : ImagQuad p} {F : Fld E} {S : F.Lev} [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [CharP R p] {L ζ Z : Iwasawa R (ClassGroupModTorsion S)}
    (mov : Moving (mapCoeff _ (residue R) L)) (ne : mapCoeff _ (residue R) ζ ≠ 0) (rig : IsRig Z (L * ζ)) : L ∣ Z := by
  classical
  have : CharP (ResidueField R) p := .of_ringHom_of_ne_zero (residue R) p (NeZero.ne p)
  have : CA.IsCNL (ResidueField R) := by first | infer_instance | exact {}
  have := RegularLocalRings.ufd (Iwasawa (ResidueField R) (ClassGroupModTorsion S))
  set ρ := mapCoeff (ClassGroupModTorsion S) (residue R)
  have L0 : ρ L ≠ 0 := Div.ne_zero mov
  obtain ⟨a, ma, na⟩ := Set.not_subset.1 ((Ideal.subset_union_prime (I := (Ideal.span {L}).colon {Z}) (s := (UniqueFactorizationMonoid.factors (ρ L)).toFinset)
    (f := fun h => (Ideal.span {h}).comap ρ) 0 0 fun h m _ _ => by
      have pr := UniqueFactorizationMonoid.prime_of_factor h (Multiset.mem_toFinset.1 m)
      exact ((Ideal.span_singleton_prime pr.1).2 pr).comap ρ).not.2 (by
    rintro ⟨h, m, le⟩
    have pr := UniqueFactorizationMonoid.prime_of_factor h (Multiset.mem_toFinset.1 m)
    have := (Ideal.span_singleton_prime pr.1).2 pr
    obtain ⟨I, pI, mI⟩ := RigidFaces.exists_prime (.span {h}) (by simp)
    have : ρ (L * ζ) ∈ I := (mI _).2 fun ω c => by
      rw [wt_map]
      exact le (Submodule.mem_colon_singleton.2 (Ideal.mem_span_singleton.2 ⟨RigidFaces.wt ω Z * ζ, by rw [smul_eq_mul]; linear_combination -rig ω c⟩))
    obtain ⟨q, mq, pq⟩ := pI.exists_mem_prime_of_ne_bot fun z => mul_ne_zero L0 ne (by simpa only [z, map_mul, Ideal.mem_bot] using this)
    simp only [Ideal.mem_span_singleton] at mI
    exact pr.2.1 (mov h ((mI _).1 (I.mem_of_dvd ((pr.irreducible.dvd_symm pq.irreducible (by simpa using (mI q).1 mq 1 cyc_one)).trans
      (UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.1 m))) mq)))))
  have reg := (pair_iff (L := ρ L) (a := ρ a)).2 ⟨mul_right_injective₀ L0, fun z => UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors L0 fun {d} x y pr => by
    obtain ⟨q, m, as⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd L0 pr.irreducible x
    exact na (Set.mem_biUnion (Multiset.mem_toFinset.2 m) (Ideal.mem_span_singleton.2 (as.symm.dvd.trans y)))⟩
  have : IsLocalHom (algebraMap R (Iwasawa R (ClassGroupModTorsion S))) := ⟨fun _ u => by simpa using u.map (aug R _)⟩
  refine (pair_iff.1 (IsCM.flat_quotient (A := R) (l := [L, a]) ?_).1).2 Z (Ideal.mem_span_singleton.1 (Submodule.mem_colon_singleton.1 ma))
  rw [← ker_residue, ← ker_mapCoeff (p := p) _ (IsNoetherian.noetherian _)]
  exact reg_ker ρ (mapCoeff_surjective (p := p) residue_surjective) reg

theorem exists_form {K : Type} [CommRing K] [Algebra R K] (f : (ι → R) →ₗ[R] K) (L) (G : ι → MvPowerSeries σ R) : ∃ H : MvPowerSeries σ K,
    (∀ d, coeff d H = f fun i => coeff d (G i)) ∧ ∀ d, coeff d (MvPowerSeries.map (algebraMap R K) L * H) = f fun i => coeff d (L * G i) := by
  classical
  obtain ⟨H, e⟩ : ∃ H : MvPowerSeries σ K, ∀ d, coeff d H = f fun i => coeff d (G i) := ⟨fun d => f fun i => coeff d (G i), fun _ => rfl⟩
  refine ⟨H, e, fun d => ?_⟩
  simp only [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_map, e, ← Algebra.smul_def, ← f.map_smul, ← map_sum f]
  congr 1; ext; simp

theorem content [Finite ι] [IsLocalRing R] [IsNoetherianRing R] {L : MvPowerSeries σ R} (ne : MvPowerSeries.map (residue R) L ≠ 0) (G : ι → MvPowerSeries σ R) (d) :
    (fun i => coeff d (G i)) ∈ Submodule.span R (.range fun d i => coeff d (L * G i)) := by
  classical
  let M := Submodule.span R (.range fun d i => coeff d (G i))
  let v (d) : M := ⟨_, Submodule.subset_span ⟨d, rfl⟩⟩
  have sp : Submodule.span R (.range v) = ⊤ := (Submodule.span_range_subtype_eq_top_iff _ _).2 rfl
  suffices (Submodule.span R (.range fun d i => coeff d (L * G i))).comap M.subtype = ⊤ from this.ge (Submodule.mem_top (x := v d))
  refine (eq_top_or_exists_le_coatom _).resolve_right fun ⟨N, co, le⟩ => ?_
  obtain ⟨I, mx, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 co)
  obtain rfl := eq_maximalIdeal mx
  obtain ⟨f, hf⟩ : ∃ f : M →ₗ[R] ResidueField R, ∀ x, f x = 0 ↔ x ∈ N := ⟨e.toLinearMap ∘ₗ N.mkQ, fun x => e.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero N)⟩
  obtain ⟨H, e⟩ : ∃ H : MvPowerSeries σ (ResidueField R), ∀ d, coeff d H = f (v d) := ⟨fun d => f (v d), fun _ => rfl⟩
  have : H = 0 := (mul_eq_zero.1 (MvPowerSeries.ext fun d => by
    simp only [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_map, e, ← ResidueField.algebraMap_eq, ← Algebra.smul_def, ← f.map_smul, ← map_sum f]
    exact (hf _).2 (le (Submodule.subset_span ⟨d, funext fun i => by simp [v, MvPowerSeries.coeff_mul]⟩)))).resolve_left ne
  exact co.1 (top_unique (sp.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun d => (hf _).1 (by rw [← e, this, map_zero])))))

theorem clear (U : Submonoid O) [Algebra O R] [IsLocalization U R] {α : Type} {y : α → ι → O} {s v} (m : v ∈ Submodule.span R ((fun d i => algebraMap O R (y d i)) '' s)) :
    ∃ w ∈ Submodule.span O (y '' s), ∃ u ∈ U, ∀ i, algebraMap O R (w i) = algebraMap O R u * v i := by
  obtain ⟨u, h⟩ := multiple_mem_span_of_mem_localization_span U R _ _ m
  obtain ⟨w, m, e⟩ : u • v ∈ (Submodule.span O (y '' s)).map ((Algebra.linearMap O R).compLeft ι) := by rw [Submodule.map_span, Set.image_image]; exact h
  exact ⟨w, m, u, u.2, fun i => (congrFun e i).trans (Algebra.smul_def u.1 _)⟩

theorem exists_vector [Finite ι] [IsDomain O] (𝔮 : Ideal O) [𝔮.IsPrime] [IsNoetherianRing O] {L : MvPowerSeries σ O} (ne : MvPowerSeries.map (algebraMap O 𝔮.ResidueField) L ≠ 0)
    (one : ∃ d : σ →₀ ℕ, d.degree < 2 ∧ coeff d L ≠ 0) (Y : ι → MvPowerSeries σ O) (G : ι → MvPowerSeries σ (Localization.AtPrime 𝔮))
    (e : ∀ i, MvPowerSeries.map (algebraMap O _) (Y i) = MvPowerSeries.map (algebraMap O _) L * G i) {d : σ →₀ ℕ} {N : ℕ} (lt : d.degree + 1 < N) :
    ∃ w : ι → O, ∃ u ∉ 𝔮, (∀ i, algebraMap O _ (w i) = algebraMap O _ u * coeff d (G i)) ∧ w ∈ Submodule.span O ((fun d i => coeff d (Y i)) '' .univ) ∧
      ∃ c : O, c ≠ 0 ∧ c • w ∈ Submodule.span O ((fun d i => coeff d (Y i)) '' {d | d.degree < N}) := by
  have := content (L := MvPowerSeries.map (algebraMap O (Localization.AtPrime 𝔮)) L) ne G d
  simp only [← e, MvPowerSeries.coeff_map, ← Set.image_univ] at this
  obtain ⟨w, m, u, hu, ew⟩ := clear 𝔮.primeCompl this
  obtain ⟨w', m', c, hc, ew'⟩ := clear (R := FractionRing O) (nonZeroDivisors O) (y := fun d i => coeff d (Y i)) (s := {d | d.degree < N}) (v := fun i => algebraMap _ _ (coeff d (G i))) (by
    by_contra h
    obtain ⟨f, f1, f0⟩ := Submodule.exists_le_ker_of_notMem h
    obtain ⟨H, H1, H2⟩ := exists_form (f.restrictScalars (Localization.AtPrime 𝔮) ∘ₗ (Algebra.linearMap _ (FractionRing O)).compLeft ι) (MvPowerSeries.map (algebraMap O _) L) G
    rw [MvPowerSeries.map_map, ← IsScalarTower.algebraMap_eq] at H2
    obtain ⟨d', lt', n'⟩ := one
    have := MvPowerSeries.nat_le_order (n := N) fun d lt => (H2 d).trans (f0 (Submodule.subset_span ⟨d, lt, funext fun i => by simp [← e, ← IsScalarTower.algebraMap_apply]⟩))
    rw [MvPowerSeries.order_mul] at this
    have := this.trans (add_le_add (MvPowerSeries.order_le (d := d') (by simpa)) (MvPowerSeries.order_le ((H1 d).trans_ne f1)))
    norm_cast at this; omega)
  refine ⟨w, u, hu, ew, m, c, nonZeroDivisors.ne_zero hc, ?_⟩
  convert Submodule.smul_mem _ u m' using 1
  refine funext fun i => IsFractionRing.injective O (FractionRing O) ?_
  have := congrArg (algebraMap _ (FractionRing O)) (ew i)
  simp only [map_mul, ← IsScalarTower.algebraMap_apply] at this
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, ew', this]; ring

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces.Div
