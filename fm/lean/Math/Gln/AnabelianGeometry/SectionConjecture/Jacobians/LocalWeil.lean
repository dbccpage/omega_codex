import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs
import Gln.Results.Clauses.AbelianVarieties.Assembly.GeometricTheorems
import Gln.Results.Clauses.AbelianVarieties.Assembly.HypothesesFromFaltings

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MonObj Polynomial Matrix IsLocalRing MainClauses.AbelianCuspForms PointSpecialisation GoodReductionLemmas

namespace LocalWeil
variable {R K κ : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field κ] [Algebra K κ]

theorem exists_residue [Algebra.IsAlgebraic K κ] (w : ValuationSubring κ) (hw : ∀ a : K, algebraMap K κ a ∈ w ↔ a ∈ (algebraMap R K).range)
    (k : Type) [Field k] [IsAlgClosed k] [Algebra (ResidueField R) k] : ∃ (f : R →+* w) (h : w →+* k), w.subtype.comp f = (algebraMap K κ).comp (algebraMap R K) ∧
      h.comp f = (algebraMap _ k).comp (residue R) ∧ ∀ x : w, w.valuation x < 1 → h x = 0 := by
  let f : R →+* w := ((algebraMap K κ).comp (algebraMap R K)).codRestrict w fun r => (hw _).2 ⟨r, rfl⟩
  have hinj : Function.Injective f := fun a b e => IsFractionRing.injective R K ((algebraMap K κ).injective (congrArg Subtype.val e))
  have : IsLocalHom f := ⟨fun r hr => by
    obtain ⟨u, hu⟩ := hr.exists_right_inv
    have h1 : algebraMap K κ (algebraMap R K r) * u = 1 := congrArg Subtype.val hu
    obtain ⟨s, hs⟩ := (hw (algebraMap R K r)⁻¹).1 (by rw [map_inv₀, ← eq_inv_of_mul_eq_one_right h1]; exact u.2)
    have h2 : f s = u := Subtype.ext (by
      change algebraMap K κ (algebraMap R K s) = u
      rw [hs, map_inv₀, eq_inv_of_mul_eq_one_right h1])
    exact IsUnit.of_mul_eq_one s (hinj (by rw [map_mul, h2, hu, map_one]))⟩
  let _ : Algebra (ResidueField R) (ResidueField w) := (ResidueField.map f).toAlgebra
  let _ : Algebra R κ := ((algebraMap K κ).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K κ := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic (ResidueField R) (ResidueField w) := ⟨fun z => by
    obtain ⟨x, rfl⟩ := residue_surjective z
    obtain ⟨p, hp, h0⟩ := (IsFractionRing.isAlgebraic_iff R K κ).2 (Algebra.IsAlgebraic.isAlgebraic (x : κ))
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨n, q, hq, rfl⟩ := WfDvdMonoid.max_power_factor' hp (x := C ϖ) fun h => hϖ.not_isUnit (isUnit_C.1 h)
    have h1 : (C ϖ ^ n * q).eval₂ f x = 0 := Subtype.ext ((hom_eval₂ _ f w.subtype x).trans h0)
    rw [eval₂_mul, eval₂_pow, eval₂_C] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ ((map_ne_zero_iff f hinj).2 hϖ.ne_zero))
    refine ⟨q.map (residue R), fun e => hq ((C_dvd_iff_dvd_coeff _ _).2 fun i => ?_), ?_⟩
    · have := congrArg (coeff · i) e
      simp only [coeff_map, coeff_zero] at this
      rwa [residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at this
    · have := congrArg (residue w) h2
      rw [hom_eval₂, map_zero] at this
      rw [aeval_def, eval₂_map]
      exact this⟩
  let j : ResidueField w →ₐ[ResidueField R] k := IsAlgClosed.lift
  refine ⟨f, (j : ResidueField w →+* k).comp (residue w), rfl, RingHom.ext fun r => j.commutes (residue R r), fun x hx => ?_⟩
  rw [RingHom.comp_apply, (residue_eq_zero_iff _).2 ((w.valuation_lt_one_iff x).2 hx), map_zero]

theorem exists_reduction [Algebra.IsAlgebraic K κ] (w : ValuationSubring κ) (hw : ∀ a : K, algebraMap K κ a ∈ w ↔ a ∈ (algebraMap R K).range)
    (k : Type) [Field k] [IsAlgClosed k] [Algebra (ResidueField R) k] {A : AbelianVariety K} {𝒜 : AbelianScheme R} {pr : A.X.left ⟶ 𝒜.X.left}
    (hb : IsBaseChange (algebraMap R K) 𝒜.X A.X pr) : ∃ red : (specOver K κ ⟶ A.X) →* (specAlongRingHom ((algebraMap _ k).comp (residue R)) ⟶ 𝒜.X),
      (∀ (n : ℕ) y, IsUnit (n : R) → y ^ n = 1 → red y = 1 → y = 1) ∧ ∀ (σ : Gal(κ/K)) (q : ℕ) (τ : k →+* k), ActsAs w q σ → (∀ x, τ x = x ^ q) →
        ∀ y, (red (specAut σ ≫ y)).left = Spec.map (CommRingCat.ofHom τ) ≫ (red y).left := by
  obtain ⟨f, h, hg, hhf, hh⟩ := exists_residue w hw k
  obtain ⟨e, he⟩ := (base_hom _ _ _ 𝒜.X 𝒜.X A.X A.X pr pr hb hb).1 _ (algebraMap K κ)
  have hbij := pointsAlong_bijective w 𝒜.X f _ hg
  let E : (specOver K κ ⟶ A.X) ≃* (specAlongRingHom f ⟶ 𝒜.X) := e.trans (MulEquiv.ofBijective _ hbij).symm
  have hE : ∀ (y : specOver K κ ⟶ A.X) (x : specAlongRingHom f ⟶ 𝒜.X), E y = x ↔ Spec.map (CommRingCat.ofHom w.subtype) ≫ x.left = y.left ≫ pr := fun y x => by
    rw [← he y]
    refine ((MulEquiv.ofBijective _ hbij).symm_apply_eq).trans ⟨fun h => ?_, fun h => Over.OverMorphism.ext h.symm⟩
    exact (congrArg (fun z : specAlongRingHom _ ⟶ 𝒜.X => z.left) h).symm
  refine ⟨(pointsAlong 𝒜.X f h _ hhf).comp E.toMonoidHom, fun n y hu hy hr => ?_, fun σ q τ hσ hτ y => ?_⟩
  · have hr' : pointsAlong 𝒜.X f h _ hhf (E y) = 1 := hr
    have hr'' : pointsAlong 𝒜.X f h _ rfl (E y) = 1 := by
      revert hr'
      generalize (algebraMap _ k).comp (residue R) = g at hhf
      subst hhf
      exact id
    exact E.map_eq_one_iff.1 (torsion_rigid _ w k f h 𝒜 n (PModel.isCommMonObj 𝒜) hu (E y) (by rw [← map_pow, hy, map_one])
      (congrArg (fun z : specAlongRingHom _ ⟶ 𝒜.X => z.left) hr''))
  · let s : w →+* w := ((σ : κ →+* κ).comp w.subtype).codRestrict w fun x => by
      have := add_mem ((w.valuation_le_one_iff _).1 (hσ x x.2).le) (pow_mem x.2 q)
      rwa [sub_add_cancel] at this
    have hsf : s.comp f = f := RingHom.ext fun r => Subtype.ext (by
      have : (f r : κ) = algebraMap K κ (algebraMap R K r) := RingHom.congr_fun hg r
      change σ (f r : κ) = f r
      rw [this, σ.commutes])
    have c1 : w.subtype.comp s = (σ : κ →+* κ).comp w.subtype := rfl
    have c2 : h.comp s = τ.comp h := RingHom.ext fun x => by
      have := hh (s x - x ^ q) (hσ x x.2)
      rw [map_sub, map_pow, sub_eq_zero, ← hτ] at this
      exact this
    have : E (specAut σ ≫ y) = specHom f s f hsf ≫ E y := (hE _ _).2 (by
      change Spec.map (CommRingCat.ofHom w.subtype) ≫ Spec.map (CommRingCat.ofHom s) ≫ (E y).left = (Spec.map (CommRingCat.ofHom (σ : κ →+* κ)) ≫ y.left) ≫ pr
      rw [Category.assoc, ← (hE y _).1 rfl, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, c1])
    change Spec.map (CommRingCat.ofHom h) ≫ (E (specAut σ ≫ y)).left = Spec.map (CommRingCat.ofHom τ) ≫ Spec.map (CommRingCat.ofHom h) ≫ (E y).left
    rw [this]
    change Spec.map (CommRingCat.ofHom h) ≫ Spec.map (CommRingCat.ofHom s) ≫ (E y).left = _
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, c2]

theorem charpoly_holds : St_charpoly :=
  MainClauses.AbelianCuspForms.charpoly degree_form MainClauses.AbelianCuspForms.resultant MainClauses.AbelianCuspForms.integral sizes det_aeval
    (degree_size (rank_points infinitesimal rank_dvd dimension) (finite_subgroup MainClauses.AbelianCuspForms.count) kernel_size MainClauses.AbelianCuspForms.lift) MainClauses.AbelianCuspForms.lift MainClauses.AbelianCuspForms.count end_ring
end LocalWeil

theorem localWeil : LocalWeil := by
  rintro R K κ _ _ _ _ _ _ _ _ _ _ _ _ w hw A ⟨𝒜, pr, generic⟩
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed K
  obtain ⟨g, hsm⟩ := (law 𝒜.X).exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  have hg : SmoothOfRelativeDimension g A.X.hom := (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback generic.isPullback hsm
  obtain ⟨A₀, pr₀, special, hs₀⟩ := base_change.1 _ _ (residue R) 𝒜.X
  obtain ⟨B, pr₁, geometric, hs₁⟩ := base_change.1 _ _ (algebraMap _ (AlgebraicClosure (ResidueField R))) A₀.X
  have hB := hs₁ g (hs₀ g hsm)
  obtain ⟨F, -, -, hF⟩ := frobenius_end _ A₀
  have power := (hF 1).1
  rw [pow_one] at power
  obtain ⟨u, a, b, -⟩ := exists_up geometric
  have lifts := a (F 1)
  have hπ := b _ power.1
  generalize u (F 1) = π at lifts hπ
  obtain ⟨p, hp⟩ := CharP.exists (ResidueField R)
  have : Fact p.Prime := ⟨CharP.char_is_prime (ResidueField R) p⟩
  obtain ⟨P, monic, -, hP⟩ := LocalWeil.charpoly_holds _ p B g π hB hπ
  refine ⟨P, monic, (tree_of fromFermatFiles).weil_bound _ A₀ B pr₁ _ π P geometric power lifts hP, fun ℓ _ n T σ M hℓ hM => ?_⟩
  obtain ⟨red, hi, hG⟩ := LocalWeil.exists_reduction w hw (AlgebraicClosure (ResidueField R)) generic
  have hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : R) := fun m => by rw [Nat.cast_pow]; exact hℓ.pow m
  have hk : ∀ m : ℕ, IsUnit (m : R) → (m : AlgebraicClosure (ResidueField R)) ≠ 0 := fun m h => by
    have := (h.map ((algebraMap _ (AlgebraicClosure (ResidueField R))).comp (residue R))).ne_zero
    rwa [map_natCast] at this
  refine ⟨fun hσ => eq_one_of_bounded _ fun x => (T.ker _).1 ?_, fun hσ => ?_⟩
  · obtain ⟨m, hm⟩ := (T.range _).1 ⟨Multiplicative.ofAdd (M *ᵥ x - x), rfl⟩
    refine hi (ℓ ^ m) _ (hu m) hm ?_
    have e := hG σ 1 (RingHom.id _) hσ (fun x => (pow_one x).symm) (T.p (.ofAdd x))
    rw [CommRingCat.ofHom_id, Spec.map_id] at e
    have e' : red (T.p (.ofAdd (M *ᵥ x))) = red (T.p (.ofAdd x)) := (congrArg red (hM x)).trans (Over.OverMorphism.ext (e.trans (Category.id_comp _)))
    rw [ofAdd_sub, _root_.map_div, div_eq_mul_inv, map_mul, map_inv, e', mul_inv_cancel]
  have both := base_change.2 _ _ _ _ _ _ _ _ _ _ special geometric
  obtain ⟨e, he⟩ : ∃ e : B.Pt ≃* (specAlongRingHom ((algebraMap _ (AlgebraicClosure (ResidueField R))).comp (residue R)) ⟶ 𝒜.X), ∀ y, (e y).left = y.left ≫ pr₁ ≫ pr₀ :=
    both.points (specAlong (algebraMap _ _)) _ (by
      change _ = Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫ _
      rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp])
  let r : (specOver K κ ⟶ A.X) →* B.Pt := e.symm.toMonoidHom.comp red
  have hr : ∀ y, (r y).left ≫ pr₁ ≫ pr₀ = (red y).left := fun y => by
    rw [← he]
    exact congrArg (·.left) (e.apply_symm_apply (red y))
  have hri : ∀ (m : ℕ) y, y ^ ℓ ^ m = 1 → r y = 1 → y = 1 := fun m y hy h => hi (ℓ ^ m) y (hu m) hy (e.symm.map_eq_one_iff.1 h)
  have h0 : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  let S : Coord ℓ n B.Pt :=
    { p := r.comp T.p
      ker := fun x => by
        rw [← T.ker, MonoidHom.comp_apply]
        obtain ⟨m, hm⟩ := (T.range _).1 ⟨Multiplicative.ofAdd x, rfl⟩
        exact ⟨hri m _ hm, fun h => by rw [h, map_one]⟩
      range := fun z => by
        constructor
        · rintro ⟨x, rfl⟩
          obtain ⟨m, hm⟩ := (T.range _).1 ⟨x, rfl⟩
          exact ⟨m, by rw [MonoidHom.comp_apply, ← map_pow, hm, map_one]⟩
        · rintro ⟨m, hm⟩
          obtain ⟨y, hy, rfl⟩ := torsion_surjective (comm_points A _) r (ℓ ^ m) ((ℓ ^ m) ^ (2 * g)) (pow_ne_zero _ (pow_ne_zero _ h0)) (hri m)
            (MainClauses.AbelianCuspForms.count K _ _ A g _ hg (Nat.cast_ne_zero.2 (pow_ne_zero _ h0))) (MainClauses.AbelianCuspForms.count _ _ _ B g _ hB (hk _ (hu m))) z hm
          obtain ⟨x, rfl⟩ := (T.range y).2 ⟨m, hy⟩
          exact ⟨x, rfl⟩ }
  refine (hP ℓ n S M (hk ℓ hℓ) fun x => both.hom_ext ?_).1
  obtain ⟨τ, hτ⟩ := exists_power (ResidueField R) (AlgebraicClosure (ResidueField R))
  change (r (T.p _)).left ≫ pr₁ ≫ pr₀ = ((r (T.p (.ofAdd x))).left ≫ π.left) ≫ pr₁ ≫ pr₀
  rw [hr, hM x, hG σ _ τ hσ hτ, ← hr]
  generalize r (T.p (.ofAdd x)) = z
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : B.Pt ≃* (specAlong (algebraMap _ (AlgebraicClosure (ResidueField R))) ⟶ A₀.X), ∀ y, (e₁ y).left = y.left ≫ pr₁ :=
    geometric.points (specAlong (algebraMap _ _)) _ (by
      change _ = Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫ _
      rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp])
  have h7 := power.2 _ _ τ hτ (e₁ z)
  rw [Over.comp_left, he₁] at h7
  have h8 := congrArg (· ≫ pr₀) h7
  simp only [Category.assoc] at h8 ⊢
  rw [reassoc_of% lifts]
  exact h8.symm

end SectionsAndComplements.Jac
