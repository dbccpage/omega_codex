import Mathlib
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.ExtendingHomomorphisms
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
section

open MonoidAlgebra CategoryTheory

noncomputable section
namespace DerivedPatching
namespace PermutationModuleMap
variable {R Γ X Y : Type} [CommRing R] [Group Γ] [MulAction Γ X] [MulAction Γ Y]

def permutationModulePush (R : Type) [CommRing R] (p : X → Y) : MonoidAlgebra R X →ₗ[R] MonoidAlgebra R Y :=
  (coeffLinearEquiv R).symm.toLinearMap ∘ₗ Finsupp.lmapDomain R R p ∘ₗ (coeffLinearEquiv R).toLinearMap

def permutationModuleFibreSum (c : R) (F : Y → Finset X) : MonoidAlgebra R Y →ₗ[R] MonoidAlgebra R X :=
  Finsupp.linearCombination R (fun y => c • ∑ x ∈ F y, single x (1 : R)) ∘ₗ (coeffLinearEquiv R).toLinearMap

@[simp] theorem permutationModulePush_single (p : X → Y) (x : X) (r : R) : permutationModulePush R p (single x r) = single (p x) r := by
  simp [permutationModulePush]

@[simp] theorem permutationModuleFibreSum_single (c : R) (F : Y → Finset X) (y : Y) :
    permutationModuleFibreSum c F (single y (1 : R)) = c • ∑ x ∈ F y, single x (1 : R) := by
  simp [permutationModuleFibreSum]

theorem fin_split {M N : ModuleCat R} (f : M ⟶ N) (g : N ⟶ M) (e : 𝟙 N = g ≫ f) [Module.Finite R M] :
    Module.Finite R N := by
  have hs : Function.Surjective f.hom := fun z => ⟨g.hom z, by
    have := congr($(e).hom z)
    simpa using this.symm⟩
  exact Module.Finite.of_surjective f.hom hs

theorem fin_of_cover (p : X → Y) (hp : ∀ (g : Γ) x, p (g • x) = g • p x) (F : Y → Finset X)
    (hF : ∀ y x, x ∈ F y ↔ p x = y) (u : Rˣ) (hu : ∀ y, ((F y).card : R) = u) (j : ℕ)
    (h : Module.Finite R (groupHomology (Rep.ofMulAction R Γ X) j)) :
    Module.Finite R (groupHomology (Rep.ofMulAction R Γ Y) j) := by
  let a : Rep.ofMulAction R Γ X ⟶ Rep.ofMulAction R Γ Y := Rep.ofHom
    { toLinearMap := permutationModulePush R p
      isIntertwining' := fun g => by
        ext x
        simp [hp] }
  let b : Rep.ofMulAction R Γ Y ⟶ Rep.ofMulAction R Γ X := Rep.ofHom
    { toLinearMap := permutationModuleFibreSum ((u⁻¹ : Rˣ) : R) F
      isIntertwining' := fun g => by
        ext y
        have : ∑ x ∈ F (g • y), (single x (1 : R) : MonoidAlgebra R X) = ∑ x ∈ F y, single (g • x) (1 : R) := by
          refine Finset.sum_nbij' (fun x => g⁻¹ • x) (fun x => g • x) ?_ ?_ ?_ ?_ ?_
          · intro x hx
            rw [hF] at hx ⊢
            rw [hp, hx, inv_smul_smul]
          · intro x hx
            rw [hF] at hx ⊢
            rw [hp, hx]
          · intro x _; exact smul_inv_smul g x
          · intro x _; exact inv_smul_smul g x
          · intro x _; rw [smul_inv_smul]
        simp [this] }
  have e : b ≫ a = 𝟙 _ := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    show permutationModulePush R p ∘ₗ permutationModuleFibreSum ((u⁻¹ : Rˣ) : R) F = LinearMap.id
    refine MonoidAlgebra.lhom_ext' fun y => LinearMap.ext_ring ?_
    show permutationModulePush R p (permutationModuleFibreSum ((u⁻¹ : Rˣ) : R) F (single y 1)) = single y 1
    have : ∀ x ∈ F y, (single (p x) (1 : R) : MonoidAlgebra R Y) = single y 1 := fun x hx => by rw [(hF y x).1 hx]
    rw [permutationModuleFibreSum_single, map_smul, map_sum]
    simp only [permutationModulePush_single]
    rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul R, hu, smul_smul, Units.inv_mul, one_smul]
  have e2 := groupHomology.map_id_comp b a j
  rw [e, groupHomology.map_id] at e2
  exact fin_split _ _ e2
end PermutationModuleMap
end DerivedPatching
end
end
section

open scoped Classical NumberField
open IsLocalRing IsDedekindDomain

noncomputable section
namespace DerivedPatching
namespace PermutationModuleMap
section red
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem ent_le (g : TameTaylorWilesSystems.Kx w 2) (i j : Fin 2) : g.1.val i j ∈ w.adicCompletionIntegers F :=
  (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (((TameTaylorWilesSystems.UnitaryFormTowers.mem_maximalCompact_iff₃ (v := w) (a := 2)).1 g.2).1 i j)

def integralMatrixAt (g : TameTaylorWilesSystems.Kx w 2) : Matrix (Fin 2) (Fin 2) (w.adicCompletionIntegers F) := fun i j =>
  ⟨g.1.val i j, ent_le w g i j⟩

theorem integralMatrixAt_mul (g h : TameTaylorWilesSystems.Kx w 2) : integralMatrixAt w (g * h) = integralMatrixAt w g * integralMatrixAt w h := by
  ext i j
  simp [integralMatrixAt, Matrix.mul_apply]

theorem integralMatrixAt_one : integralMatrixAt w 1 = 1 := by
  ext i j
  by_cases e : i = j
  · subst e; simp [integralMatrixAt]
  · simp [integralMatrixAt, e]

def residueMatrixHom : TameTaylorWilesSystems.Kx w 2 →* Matrix (Fin 2) (Fin 2) (ResidueField (w.adicCompletionIntegers F)) where
  toFun g := (residue _).mapMatrix (integralMatrixAt w g)
  map_one' := by rw [integralMatrixAt_one, map_one]
  map_mul' g h := by rw [integralMatrixAt_mul, map_mul]

def residueGLHom : TameTaylorWilesSystems.Kx w 2 →* GL (Fin 2) (ResidueField (w.adicCompletionIntegers F)) := (residueMatrixHom w).toHomUnits

theorem residueGLHom_eq_one_iff {g : TameTaylorWilesSystems.Kx w 2} : residueGLHom w g = 1 ↔ ∀ i j, Valued.v (g.1.val i j - (1 : Matrix (Fin 2) (Fin 2) (TameTaylorWilesSystems.Fv w)) i j) < 1 := by
  have e1 : residueGLHom w g = 1 ↔ residueMatrixHom w g = 1 := by
    rw [Units.ext_iff]; rfl
  rw [e1]
  have e2 : residueMatrixHom w g = 1 ↔ (residue _).mapMatrix (integralMatrixAt w g - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]; rfl
  rw [e2]
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    have := (AutomorphyLiftingStatement.nonunit_iff _ _).1 this
    by_cases e : i = j
    · subst e; simpa [integralMatrixAt] using this
    · simpa [integralMatrixAt, Matrix.one_apply, e] using this
  · intro h
    ext i j
    refine (AutomorphyLiftingStatement.nonunit_iff _ _).2 ?_
    have := h i j
    by_cases e : i = j
    · subst e; simpa [integralMatrixAt] using this
    · simpa [integralMatrixAt, Matrix.one_apply, e] using this

def PrincipalCongruenceSubgroupAt : Subgroup (TameTaylorWilesSystems.Gv w 2) := (residueGLHom w).ker.map (TameTaylorWilesSystems.Kx w 2).subtype

theorem mem_principalCongruenceSubgroupAt {g : TameTaylorWilesSystems.Gv w 2} : g ∈ PrincipalCongruenceSubgroupAt w ↔ g ∈ TameTaylorWilesSystems.Kx w 2 ∧
    ∀ i j, Valued.v (g.val i j - (1 : Matrix (Fin 2) (Fin 2) (TameTaylorWilesSystems.Fv w)) i j) < 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, (residueGLHom_eq_one_iff w).1 hx⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨g, h⟩, (residueGLHom_eq_one_iff w).2 h', rfl⟩

theorem isOpen_Cw : IsOpen (PrincipalCongruenceSubgroupAt w : Set (TameTaylorWilesSystems.Gv w 2)) := by
  refine Subgroup.isOpen_mono (fun g hg => ?_) (SymplecticTransfer.principalCongruenceSubgroupGL_open (v := w) (ι := Fin 2) 1)
  refine (mem_principalCongruenceSubgroupAt w).2 ⟨TameTaylorWilesSystems.UnitaryFormTowers.principalCongruenceSubgroupGL_le_Kx 1 hg, fun i j => ?_⟩
  refine (TameTaylorWilesSystems.UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂ _).1 (lt_of_le_of_lt ((SymplecticTransfer.mem_principalCongruenceSubgroupGL.1 hg).1 i j) ?_)
  rw [pow_one]
  exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)
end red

theorem rel_dvd {A B C : Type} [Group A] [Group B] [Group C] [Finite C] (S T : Subgroup A) (q : A →* B)
    (φ : S →* C) (h : ∀ s : S, φ s = 1 → s.1 ∈ T) : (T.map q).relIndex (S.map q) ∣ Nat.card C := by
  have hs : Function.Surjective (q.subgroupMap S) := q.subgroupMap_surjective S
  have h1 : φ.ker.map (q.subgroupMap S) ≤ (T.map q).subgroupOf (S.map q) := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s.1, h s hs, rfl⟩
  calc (T.map q).relIndex (S.map q) ∣ (φ.ker.map (q.subgroupMap S)).index := Subgroup.index_dvd_of_le h1
    _ ∣ φ.ker.index := Subgroup.index_map_dvd _ hs
    _ = Nat.card φ.range := Subgroup.index_ker φ
    _ ∣ Nat.card C := Subgroup.card_subgroup_dvd_card _

section quot
variable {R Γ 𝒢 : Type} [CommRing R] [Group Γ] [Group 𝒢]

theorem fin_quot (ι : Γ →* 𝒢) {K' K : Subgroup 𝒢} (hle : K' ≤ K) (u : Rˣ) (hu : ((K'.relIndex K : ℕ) : R) = u)
    (h0 : K'.relIndex K ≠ 0) (j : ℕ) (h : Module.Finite R (groupHomology (permRep R ι K') j)) :
    Module.Finite R (groupHomology (permRep R ι K) j) := by
  let a1 : MulAction Γ (𝒢 ⧸ K') := MulAction.compHom _ ι
  let a2 : MulAction Γ (𝒢 ⧸ K) := MulAction.compHom _ ι
  have : (K'.subgroupOf K).FiniteIndex := ⟨h0⟩
  have : Finite (K ⧸ K'.subgroupOf K) := Subgroup.finite_quotient_of_finiteIndex
  let e := Subgroup.quotientEquivProdOfLE hle
  let pr : 𝒢 ⧸ K' → 𝒢 ⧸ K := Subgroup.quotientMapOfLE hle
  have he : ∀ x, (e x).1 = pr x := fun x => by
    induction x using QuotientGroup.induction_on with
    | H g => rfl
  have fb : ∀ c, {x // pr x = c} ≃ K ⧸ K'.subgroupOf K := fun c =>
    { toFun := fun x => (e x.1).2
      invFun := fun b => ⟨e.symm (c, b), by rw [← he]; simp⟩
      left_inv := fun x => by
        apply Subtype.ext
        have : (c, (e x.1).2) = e x.1 := Prod.ext (by rw [he, x.2]) rfl
        simp [this]
      right_inv := fun b => by simp }
  have fs : ∀ c, {x | pr x = c}.Finite := fun c => by
    have : Finite {x // pr x = c} := Finite.of_equiv _ (fb c).symm
    exact Set.finite_coe_iff.1 this
  refine @fin_of_cover R Γ _ _ _ _ a1 a2 pr ?_ (fun c => (fs c).toFinset) ?_ u ?_ j h
  · intro g x
    induction x using QuotientGroup.induction_on with
    | H y => rfl
  · intro y x; simp
  · intro c
    rw [← hu]
    congr 1
    rw [← Nat.card_eq_card_finite_toFinset]
    exact (Nat.card_congr (fb c)).trans rfl
end quot

theorem unit_nat {l : ℕ} [Fact l.Prime] (E : LocalLiftingRing.Cf l) {n : ℕ} (h : ¬ l ∣ n) : IsUnit (n : LocalLiftingRing.OE E) := by
  have hl : ¬ IsUnit (l : LocalLiftingRing.OE E) := fun c => by
    have := c.map (LocalLiftingRing.rs E)
    rw [map_natCast, CharP.cast_eq_zero] at this
    exact not_isUnit_zero this
  by_contra c
  have co : (n : ℤ).gcd l = 1 := by
    have := ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h).symm
    simpa [Int.gcd] using this
  have b := Int.gcd_eq_gcd_ab n l
  rw [co] at b
  have m1 := (IsLocalRing.mem_maximalIdeal _).2 c
  have m2 := (IsLocalRing.mem_maximalIdeal _).2 hl
  have m3 := add_mem (Ideal.mul_mem_right (((n : ℤ).gcdA l : ℤ) : LocalLiftingRing.OE E) _ m1)
    (Ideal.mul_mem_right (((n : ℤ).gcdB l : ℤ) : LocalLiftingRing.OE E) _ m2)
  have e : (n : LocalLiftingRing.OE E) * (((n : ℤ).gcdA l : ℤ) : LocalLiftingRing.OE E) + (l : LocalLiftingRing.OE E) * (((n : ℤ).gcdB l : ℤ) : LocalLiftingRing.OE E) = 1 := by
    have := congrArg (Int.cast : ℤ → LocalLiftingRing.OE E) b
    push_cast at this
    exact this.symm
  rw [e] at m3
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 m3)
end PermutationModuleMap
end DerivedPatching
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.df4 TrivSqZeroExt

noncomputable section
namespace DerivedPatching.FramedDeformationTangent
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {ρb : Rep 2 (kl l)}

def matrixConjLinearEquiv {k : Type} [Field k] (u : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k ≃ₗ[k] Matrix (Fin 2) (Fin 2) k where
  toFun X := u.val * X * u⁻¹.val
  invFun X := u⁻¹.val * X * u.val
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp
  left_inv X := by
    simp only [← mul_assoc, Units.inv_mul, one_mul]
    simp only [mul_assoc, Units.inv_mul, mul_one]
  right_inv X := by
    simp only [← mul_assoc, Units.mul_inv, one_mul]
    simp only [mul_assoc, Units.mul_inv, mul_one]

def toAd (D : AdjointTraceZero₂ E F ρb) (he : ∀ g ∈ Gal F, D.e g ≠ 0) : Ad E F F ρb where
  k := D.k
  ι := D.ι
  rng := D.rng
  ρ := D.ρ
  ρ_eq := D.ρ_eq
  e := D.e
  e_eq := D.e_eq
  ad g := matrixConjLinearEquiv (D.ρ g)
  ad' g := open Classical in if h : D.e g = 0 then matrixConjLinearEquiv (D.ρ g) else
    (matrixConjLinearEquiv (D.ρ g)).trans (LinearEquiv.smulOfNeZero _ _ (D.e g) h)
  B := LinearMap.mk₂ _ (fun X Y => (X * Y).trace) (by simp [add_mul]) (by simp) (by simp [mul_add]) (by simp)
  B_eq _ _ := rfl
  inn _ _ _ := rfl
  out s hs h := absurd hs h
  tw g hg X := by rw [dif_neg (he g hg)]; rfl

section
variable (A : Ad E F F ρb) [Finite A.k]
theorem isHom_rho_of_over (h : Over E (Gal F) ρb) : IsHom (Gal F) A.ρ := IsHom.of_push A.ι.injective h.1 A.ρ_eq
theorem smooth_rho_of_over (h : Over E (Gal F) ρb) : Sm (Gal F) A.ρ :=
  smooth_of_smooth_pair h.2.1 h.2.1 fun _ hg h _ => ρ_one A hg (h hg)
theorem isLift_residueField_of_le (h : Over E (Gal F) ρb) {H} (hH : H ≤ Gal F) :
    IsLift E H ρb (maximalIdeal (ResidueFieldObject A).R) (A := (ResidueFieldObject A).R) A.ρ :=
  lift_of A hH (fun x hx y hy => isHom_rho_of_over A h x (hH hx) y (hH hy))
    (smooth_of_smooth_pair (smooth_rho_of_over A h) (smooth_rho_of_over A h) fun _ hg h _ => h (hH hg)) fun _ _ => rg_residueFieldObject A _
theorem ρ0_mul (h : Over E (Gal F) ρb) {x y} (hx : x ∈ Gal F) (hy : y ∈ Gal F) :
    ρ0 A (x * y) = ρ0 A x * ρ0 A y := by
  simp only [ρ0, push, isHom_rho_of_over A h x hx y hy, map_mul]
theorem rg_rho0_eq_rho (g) : rg A (DualNumberObject A) (ρ0 A g) = A.ρ g := gm_rho_gm_il A _
theorem ad_mul (h : Over E (Gal F) ρb) {x y} (hx : x ∈ Gal F) (hy : y ∈ Gal F) (X) :
    A.ad (x * y) X = A.ad x (A.ad y X) := by
  rw [A.inn _ (mul_mem hx hy), A.inn x hx, A.inn y hy, isHom_rho_of_over A h x hx y hy, mul_inv_rev]
  simp only [Units.val_mul, mul_assoc]
theorem ad_tr {g} (hg : g ∈ Gal F) (X) : (A.ad g X).trace = X.trace := by
  rw [A.inn g hg, Matrix.trace_mul_cycle, Units.inv_mul, one_mul]
omit [Finite A.k] in
theorem dn_det {k : Type} [Field k] (a b c d : k) :
    ((1 + inr a) * (1 + inr d) - (0 + inr b) * (0 + inr c) : DualNumber k) = 1 + inr (a + d) := by
  simp only [zero_add, add_mul, mul_add, one_mul, mul_one, inr_mul_inr, add_zero, sub_zero, inr_add, add_assoc]
theorem det_I0 (X : Matrix (Fin 2) (Fin 2) A.k) : (I0 A X).val.det = 1 + inr X.trace := by
  rw [I0, SquareZeroExtension₄.I_val, Matrix.det_fin_two, Matrix.trace_fin_two]
  have e : ∀ i j, (1 + (S0 A).KernelMatrixMap fun _ => X) i j = (if i = j then 1 else 0) + inr (X i j) := fun i j => by
    rw [Matrix.add_apply, Matrix.one_apply]; rfl
  simp only [e, if_true, zero_ne_one, one_ne_zero, if_false]
  change ((1 + inr (X 0 0)) * (1 + inr (X 1 1)) - (0 + inr (X 0 1)) * (0 + inr (X 1 0)) : DualNumber A.k) =
    1 + inr (X 0 0 + X 1 1)
  exact dn_det _ _ _ _
theorem tr_one {X : Matrix (Fin 2) (Fin 2) A.k} (h : (I0 A X).val.det = 1) : X.trace = 0 := by
  rw [det_I0] at h
  have h1 : (inr X.trace : DualNumber A.k) = 0 := add_left_cancel (a := (1 : DualNumber A.k)) (h.trans (add_zero _).symm)
  simpa using congrArg snd h1
theorem dec {σ : Rep 2 (DualNumberObject A).R} (h : IsLift E (Gal F) ρb (maximalIdeal (DualNumberObject A).R) σ) {g} (hg : g ∈ Gal F) :
    ∃ X, σ g = I0 A X * ρ0 A g := by
  obtain ⟨X, hX⟩ := I0_ex A (u := σ g * (ρ0 A g)⁻¹) ((one_iff A).2 (by
    rw [map_mul, map_inv, lift_red A le_rfl h hg, rg_rho0_eq_rho, mul_inv_cancel]))
  exact ⟨X, eq_mul_of_mul_inv_eq hX⟩
theorem det_map {B C : Type} [CommRing B] [CommRing C] (u : B →+* C) (x : GL (Fin 2) B) :
    (gm u x).val.det = u x.val.det := (RingHom.map_det u x.val).symm
theorem ρ0_det (hd : ∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1) {g} (hg : g ∈ Gal F) :
    algebraMap _ (DualNumberObject A).R (integralCyclotomicChar E g) * (ρ0 A g).val.det = 1 := by
  have h1 : algebraMap _ A.k (integralCyclotomicChar E g) * (A.ρ g).val.det = 1 := A.ι.injective (by
    rw [map_mul, ι_alg, map_one, RingHom.map_det, ← hd g hg, ← A.ρ_eq g hg]; rfl)
  have := congrArg (il A) h1
  rw [map_mul, AlgHom.commutes, map_one] at this
  rw [ρ0, push, det_map]; exact this
def tv (T : Finset (Ideal Zb)) (m : Matrix (Fin 2) (Fin 2) A.k) :
    (Gal F → Matrix (Fin 2) (Fin 2) A.k) × (T → Matrix (Fin 2) (Fin 2) A.k) :=
  (fun g => A.ad g m - m, fun _ => m)
theorem tv_mem_selmer_cocycles {T Qs : Finset (Ideal Zb)} {e : Ideal Zb → Matrix (Fin 2) (Fin 2) A.k} (hO : Over E (Gal F) ρb)
    (hu : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → Unram F P ρb)
    (hQ : ∀ P ∈ Qs, P.IsMaximal ∧ GreenbergWilesCohomology.Out F T P) (m) : tv A T m ∈ FramedCocycleSubspace F A.ad T Qs e := by
  have h0 : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → ∀ g : Gal F, g.1 ∈ Ine P → (tv A T m).1 g = 0 :=
    fun P hP ho g hg => by
      have : A.ρ g = 1 := ρ_one A g.2 (hu P hP ho g ⟨hg, g.2⟩)
      simp [tv, A.inn g g.2, this]
  refine ⟨⟨fun g h => ?_, ?_⟩, fun P g hg => rfl, fun P hP ho _ => h0 P hP ho, fun P hP g hg => ⟨0, ?_⟩⟩
  · simp only [tv, Subgroup.coe_mul, ad_mul A hO g.2 h.2, map_sub]; abel
  · obtain ⟨K, fK, hK⟩ := smooth_rho_of_over A hO
    exact ⟨K, fK, fun g hg => by simp [tv, A.inn g g.2, hK g g.2 hg]⟩
  · rw [h0 P (hQ P hP).1 (hQ P hP).2 g hg, zero_smul]
theorem two_ne (hl : l ≠ 2) : (2 : A.k) ≠ 0 := by
  have h : (l : A.k) = 0 := by
    have := l_mem (ResidueFieldObject A)
    rw [← pow_one (maximalIdeal _), maximalIdeal_Kc_pow_one_eq_bot] at this
    exact this
  intro h2
  obtain ⟨n, hn⟩ := (Fact.out : l.Prime).odd_of_ne_two hl
  rw [show (l : A.k) = ((2 * n + 1 : ℕ) : A.k) from congrArg _ hn] at h
  push_cast at h
  rw [h2] at h
  simp at h
theorem sc_zero (hI : Irr (Gal F ⊓ Gal (cyc l)) ρb) (fd : FiniteDimensional ℚ_[l] E) (hO : Over E (Gal F) ρb)
    (hl : l ≠ 2) {X : Matrix (Fin 2) (Fin 2) A.k} (ht : X.trace = 0) (h : ∀ g ∈ Gal F, A.ad g X = X) : X = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : A.k, X = c • 1 := by
    obtain ⟨c, hc⟩ := (PolarisedDeformation.D.schur l 2 E _ ρb (ResidueFieldObject A) A.ρ fd (by norm_num) hI (isLift_residueField_of_le A hO inf_le_left)).1 X
      fun g hg => by
        have := h g hg.1
        rw [A.inn g hg.1, Units.mul_inv_eq_iff_eq_mul] at this
        exact this.symm
    exact ⟨c, hc.trans (Matrix.smul_one_eq_diagonal c).symm⟩
  have h2 : (2 : A.k) * c = 0 := by
    rw [hc, Matrix.trace_fin_two] at ht
    simpa [two_mul] using ht
  rw [hc, (mul_eq_zero.1 h2).resolve_left (two_ne A hl), zero_smul]
end

theorem isTaylorWilesLift_push {T : Finset (Ideal Zb)} {q N} {Q : Fin q → Ideal Zb} {A B : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R}
    (h : IsTaylorWilesLift F T ρb Q N A r) (u : A.R →ₐ[OE E] B.R) : IsTaylorWilesLift F T ρb Q N B (push (u : A.R →+* B.R) r) where
  lift := lift_push h.lift u fun _ hx => map_max u hx
  det g hg := by
    have := congrArg u (h.det g hg)
    rw [map_mul, AlgHom.commutes, map_one] at this
    rw [push, det_map]; exact this
  unr P hP ho hq g hg := by rw [push, h.unr P hP ho hq g hg, map_one]
  com i g hg k hk := by simp only [push, ← map_mul, h.com i g hg k hk]
  ord i g hg := by rw [push, ← map_pow, h.ord i g hg, map_one]
end DerivedPatching.FramedDeformationTangent

end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.df4 TrivSqZeroExt

noncomputable section
namespace DerivedPatching.FramedDeformationTangent
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {ρb : Rep 2 (kl l)} (A : Ad E F F ρb) [Finite A.k]

theorem cocycle (hO : Over E (Gal F) ρb) {σ : Rep 2 (DualNumberObject A).R} (hh : IsHom (Gal F) σ) {c : Gal F → _}
    (hc : ∀ g : Gal F, σ g = I0 A (c g) * ρ0 A g) (g h : Gal F) : c (g * h) = c g + A.ad g (c h) := I0_inj A (by
  have e := hc (g * h)
  rw [Subgroup.coe_mul, hh g g.2 h h.2, hc g, hc h, ρ0_mul A hO g.2 h.2] at e
  rw [I0_add]
  refine mul_right_cancel (b := ρ0 A g * ρ0 A h) ?_
  rw [← e]
  simp only [mul_assoc]
  rw [← mul_assoc (ρ0 A g) (I0 A (c h)), ρ0_conj A g.2]
  simp only [mul_assoc])

theorem ad_eq_self_of_commute {σ : Rep 2 (DualNumberObject A).R} {g h : G} (hh : h ∈ Gal F) {X Y} (h1 : σ g = I0 A X)
    (h2 : σ h = I0 A Y * ρ0 A h) (hc : σ g * σ h = σ h * σ g) : A.ad h X = X := by
  rw [h1, h2, mul_assoc (I0 A Y), ρ0_conj A hh, ← mul_assoc, ← mul_assoc, ← I0_add, ← I0_add] at hc
  have := I0_inj A (mul_right_cancel hc)
  exact (add_left_cancel ((add_comm _ _).trans this)).symm

theorem toZ' {T Qs : Finset (Ideal Zb)} {q N} {Q : Fin q → Ideal Zb}
    {e : Ideal Zb → Matrix (Fin 2) (Fin 2) A.k}
    (hO : Over E (Gal F) ρb) (hd : ∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1)
    (hu : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → Unram F P ρb)
    (hQm : ∀ i, (Q i).IsMaximal ∧ GreenbergWilesCohomology.Out F T (Q i)) (hQs : ∀ P, P ∈ Qs ↔ ∃ i, Q i = P)
    (he : ∀ i X, X.trace = 0 → (∀ g ∈ loc F (Q i), A.ad g X = X) → ∃ t : A.k, X = t • e (Q i))
    {σ} (hσ : IsTaylorWilesLift F T ρb Q N (DualNumberObject A) σ) {γ : T → GL (Fin 2) (DualNumberObject A).R} (hγ : ∀ P, One _ (γ P))
    (hdet : ∀ P, (γ P).val.det = 1) (hl : ∀ P : T, ∀ g ∈ loc F P.1, cj (γ P) σ g = ρ0 A g) :
    ∃ z ∈ FramedCocycleSubspace F A.ad T Qs e, RepresentsFramedLift z σ γ ∧ (∀ g, (z.1 g).trace = 0) ∧ ∀ P, (z.2 P).trace = 0 := by
  choose c hc using fun g : Gal F => dec A hσ.lift g.2
  choose α hα using fun P => I0_ex A (hγ P)
  have hρ : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → ∀ g : Gal F, g.1 ∈ Ine P → ρ0 A g = 1 :=
    fun P hP ho g hg => by rw [ρ0, push, ρ_one A g.2 (hu P hP ho g ⟨hg, g.2⟩), map_one]
  have htr : ∀ g, (c g).trace = 0 := fun g => by
    refine tr_one A ?_
    have h1 := hσ.det g g.2
    have h2 := ρ0_det A hd g.2
    rw [hc g, Units.val_mul, Matrix.det_mul] at h1
    linear_combination h1 - (I0 A (c g)).val.det * h2
  refine ⟨(c, α), ⟨⟨cocycle A hO hσ.lift.hom hc, ?_⟩, fun P g hg => ?_, fun P hP ho hq g hg => ?_, fun P hP g hg => ?_⟩,
    ⟨fun g _ => hc g, hα⟩, htr, fun P => tr_one A (by rw [← hα P]; exact hdet P)⟩
  · obtain ⟨K, fK, hK⟩ := smooth_of_smooth_pair (H'' := Gal F) (f'' := fun g => (σ g, A.ρ g))
      (sm_of_cont_of_pow_eq_bot (maximalIdeal_DE_sq_eq_bot A) hσ.lift.cont) (smooth_rho_of_over A hO) fun g hg h h' => by rw [h hg, h' hg]; rfl
    refine ⟨K, fK, fun g hg => I0_inj A ?_⟩
    have h2 := Prod.ext_iff.1 (hK g g.2 hg)
    have h1 := hc g
    rw [show σ g = 1 from h2.1, ρ0, push, show A.ρ g = 1 from h2.2, map_one, mul_one] at h1
    rw [I0_zero]; exact h1.symm
  · exact (loc_iff g.2 (hc g)).1 (by rw [← hα P]; exact hl P g ⟨hg, g.2⟩)
  · refine I0_inj A ?_
    have h1 := hc g
    rw [hσ.unr P hP ho (fun i => hq _ ((hQs _).2 ⟨i, rfl⟩)) g ⟨hg, g.2⟩, hρ P hP ho g hg, mul_one] at h1
    rw [I0_zero]; exact h1.symm
  · obtain ⟨i, rfl⟩ := (hQs P).1 hP
    obtain ⟨hm, ho⟩ := hQm i
    refine he i (c g) (htr g) fun h hh => ?_
    have h1 := hc g
    rw [hρ _ hm ho g hg, mul_one] at h1
    exact ad_eq_self_of_commute A hh.2 h1 (hc ⟨h, hh.2⟩)
      (hσ.com i g ⟨Ideal.inertia_le_stabilizer _ hg, g.2⟩ h hh)
end DerivedPatching.FramedDeformationTangent
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.df4 TrivSqZeroExt

noncomputable section
namespace DerivedPatching.FramedDeformationTangent
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {ρb : Rep 2 (kl l)} (A : Ad E F F ρb) [Finite A.k]

theorem gm_smul {B C : Type} [CommRing B] [CommRing C] (u : B →+* C) (c : Bˣ) (w : GL (Fin 2) B) :
    gm u (c • w) = Units.map (u : B →* C) c • gm u w := by
  ext i j
  change u (((c • w : GL (Fin 2) B)).val i j) = (Units.map (u : B →* C) c • gm u w).val i j
  rw [Units.val_smul, Units.val_smul, Units.smul_def, Units.smul_def]
  simp

omit [Finite A.k] in
theorem sq_one {k : Type} [Field k] (h2 : (2 : k) ≠ 0) {x : DualNumber k} (h1 : fst x = 1) (h : x ^ 2 = 1) : x = 1 := by
  refine TrivSqZeroExt.ext h1 ?_
  have h5 : snd (x * x) = 0 := by
    rw [show x * x = 1 from (sq _).symm.trans h]; rfl
  rw [snd_mul, h1, one_smul, MulOpposite.op_one, one_smul, ← two_mul] at h5
  exact (mul_eq_zero.1 h5).resolve_left h2

theorem x_one (hl : l ≠ 2) (hd : ∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1) {g} (hg : g ∈ Gal F)
    {x : (DualNumberObject A).Rˣ} {γ y : GL (Fin 2) (DualNumberObject A).R} (hy : rg A (DualNumberObject A) y = A.ρ g) (hγ : One _ γ)
    (hyd : algebraMap _ (DualNumberObject A).R (integralCyclotomicChar E g) * y.val.det = 1) (e : ρ0 A g = x • (γ * y * γ⁻¹)) : x = 1 := by
  have h1 : (ρ0 A g).val.det = (x : (DualNumberObject A).R) ^ 2 * y.val.det := by
    rw [e, Units.val_smul, Units.smul_def, Matrix.det_smul, Units.val_mul, Units.val_mul, Matrix.det_units_conj]
    simp
  have h2 := ρ0_det A hd hg
  have hx2 : (x : (DualNumberObject A).R) ^ 2 = 1 := by
    linear_combination (-algebraMap _ (DualNumberObject A).R (integralCyclotomicChar E g)) * h1 + h2 - (x : (DualNumberObject A).R) ^ 2 * hyd
  have h3 : res A (DualNumberObject A) (x : (DualNumberObject A).R) = 1 := by
    have h4 := congrArg (rg A (DualNumberObject A)) e
    rw [rg_rho0_eq_rho, gm_smul, map_mul, map_mul, map_inv, hy, (one_iff A).1 hγ, one_mul, inv_one, mul_one] at h4
    have h5 := congrArg Units.val h4
    rw [Units.val_smul, Units.smul_def] at h5
    set c := ((Units.map ((res A (DualNumberObject A) : (DualNumberObject A).R →+* A.k) : (DualNumberObject A).R →* A.k) x : A.kˣ) : A.k) with hc
    have h6 : (1 : Matrix (Fin 2) (Fin 2) A.k) = c • 1 := by
      have := congrArg (· * (A.ρ g)⁻¹.val) h5
      simpa only [Matrix.smul_mul, Units.mul_inv] using this
    have := congrFun (congrFun h6 0) 0
    simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at this
    exact this.symm
  exact Units.ext (sq_one (two_ne A hl) ((res_dualNumberObject A _).symm.trans h3) hx2)

theorem loc_eq (hl : l ≠ 2) (hd : ∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1) (fF : FiniteDimensional ℚ F)
    {P : Ideal Zb} (hP : P.IsMaximal) {C Rv : CompleteNoetherianLocalAlgebra E} {ρv : Rep 2 Rv.R} (hv : IsLift E (loc F P) ρb (maximalIdeal Rv.R) ρv)
    {f : Rv.R →ₐ[OE E] C.R} {r : Rep 2 C.R} {γ : GL (Fin 2) C.R} {χ} (hχ : IsUnramifiedCharacterWithFrobenius F P C χ γ.val.det)
    (hcl : ∀ g ∈ loc F P, push (f : Rv.R →+* C.R) ρv g = χ g • cj γ r g) (hγ : One _ γ)
    (hr : IsLift E (Gal F) ρb (maximalIdeal C.R) r)
    (hdr : ∀ g ∈ Gal F, algebraMap _ C.R (integralCyclotomicChar E g) * (r g).val.det = 1)
    (u : C.R →ₐ[OE E] (DualNumberObject A).R) (hu : ∀ m, snd (u (f m)) = 0) :
    (gm (u : C.R →+* (DualNumberObject A).R) γ).val.det = 1 ∧
      ∀ g ∈ loc F P, cj (gm (u : C.R →+* (DualNumberObject A).R) γ) (push (u : C.R →+* (DualNumberObject A).R) r) g = ρ0 A g := by
  have hle : loc F P ≤ Gal F := inf_le_right
  have e0 : u.comp f = (il A).comp (res A Rv) := AlgHom.ext fun m =>
    TrivSqZeroExt.ext ((res_dualNumberObject A _).symm.trans (res_map A (u.comp f) m)) (hu m)
  have h1 : ∀ g ∈ loc F P, gm (u : C.R →+* (DualNumberObject A).R) (push (f : Rv.R →+* C.R) ρv g) = ρ0 A g := fun g hg => by
    rw [ρ0]
    change _ = gm (il A : A.k →+* (DualNumberObject A).R) (A.ρ g)
    rw [← lift_red A hle hv hg]
    ext i j
    exact congrArg (fun w : Rv.R →ₐ[OE E] (DualNumberObject A).R => w ((ρv g).val i j)) e0
  have h2 : ∀ g ∈ loc F P, ρ0 A g = Units.map (u : C.R →+* (DualNumberObject A).R).toMonoidHom (χ g) •
      cj (gm (u : C.R →+* (DualNumberObject A).R) γ) (push (u : C.R →+* (DualNumberObject A).R) r) g := fun g hg => by
    rw [← h1 g hg, hcl g hg, gm_smul]
    simp only [cj, push, map_mul, map_inv]
    rfl
  have hγ' : One (DualNumberObject A) (gm (u : C.R →+* (DualNumberObject A).R) γ) := (one_iff A).2 (by
    rw [show gm (u : C.R →+* (DualNumberObject A).R) γ = gm (u : C.R →+* (DualNumberObject A).R) γ from rfl, rg_gm_algHom, (one_iff A).1 hγ])
  have hl' : IsLift E (Gal F) ρb (maximalIdeal (DualNumberObject A).R) (push (u : C.R →+* (DualNumberObject A).R) r) :=
    lift_push hr u fun _ hx => map_max u hx
  have h3 : ∀ g ∈ loc F P, Units.map (u : C.R →+* (DualNumberObject A).R).toMonoidHom (χ g) = 1 := fun g hg =>
    x_one A hl hd (hle hg) (lift_red A le_rfl hl' (hle hg)) hγ' (by
      have := congrArg u (hdr g (hle hg))
      rw [map_mul, AlgHom.commutes, map_one] at this
      rw [push, det_map]; exact this) (h2 g hg)
  have := nf F
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  refine ⟨?_, fun g hg => ?_⟩
  · rw [det_map, ← hχ.frob φ hφ]
    exact congrArg Units.val (h3 φ ⟨frob_Dec hφ, hφ.1⟩)
  · have := h2 g hg
    rw [h3 g hg, one_smul] at this
    exact this.symm
end DerivedPatching.FramedDeformationTangent
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.df4 PolarisedDeformation.th1 TrivSqZeroExt

noncomputable section
namespace DerivedPatching.FramedDeformationTangent
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {ρb : Rep 2 (kl l)}

theorem frame_ext {T : Finset (Ideal Zb)} {R : CompleteNoetherianLocalAlgebra E} {h₀ : ℕ} (ε : T × Fin 2 × Fin 2 ≃ Fin h₀)
    {γ : T → GL (Fin 2) (psC R h₀).R}
    (hγ : ∀ P, (γ P).val = 1 + Matrix.of fun i j => MvPowerSeries.X (ε (P, i, j)))
    {B : CompleteNoetherianLocalAlgebra E} {u u' : (psC R h₀).R →ₐ[OE E] B.R} (hj : u.comp (constPowerSeriesAlgHom R h₀) = u'.comp (constPowerSeriesAlgHom R h₀))
    (h : ∀ P, gm (u : (psC R h₀).R →+* B.R) (γ P) = gm (u' : (psC R h₀).R →+* B.R) (γ P)) : u = u' := by
  have hX : ∀ i, u (MvPowerSeries.X i) = u' (MvPowerSeries.X i) := fun i => by
    obtain ⟨⟨P, a, b⟩, rfl⟩ := ε.surjective i
    have h1 : u ((γ P).val a b) = u' ((γ P).val a b) := congrArg (fun w => w.val a b) (h P)
    have h2 : u ((1 : Matrix (Fin 2) (Fin 2) (psC R h₀).R) a b) = u' ((1 : Matrix (Fin 2) (Fin 2) (psC R h₀).R) a b) := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    rw [hγ P, Matrix.add_apply, map_add, map_add, h2] at h1
    exact add_left_cancel h1
  exact ((cop_ps R h₀).up B (fun _ => u'.comp (constPowerSeriesAlgHom R h₀)) (fun i => u' (MvPowerSeries.X i))
    fun i => map_max u' ((cop_ps R h₀).mem i)).unique ⟨fun _ => hj, hX⟩ ⟨fun _ => rfl, fun _ => rfl⟩

variable (A : Ad E F F ρb) [Finite A.k]
theorem framed_cocycle_map {T Qs : Finset (Ideal Zb)} {q N} {Q : Fin q → Ideal Zb}
    {e : Ideal Zb → Matrix (Fin 2) (Fin 2) A.k} (hl : l ≠ 2) (fd : FiniteDimensional ℚ_[l] E)
    (fF : FiniteDimensional ℚ F) (hI : Irr (Gal F ⊓ Gal (cyc l)) ρb)
    (hO : Over E (Gal F) ρb) (hd : ∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1)
    (hu : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → Unram F P ρb)
    (hQm : ∀ i, (Q i).IsMaximal ∧ GreenbergWilesCohomology.Out F T (Q i)) (hQs : ∀ P, P ∈ Qs ↔ ∃ i, Q i = P)
    (he : ∀ i X, X.trace = 0 → (∀ g ∈ loc F (Q i), A.ad g X = X) → ∃ t : A.k, X = t • e (Q i))
    (hT : ∀ P ∈ T, P.IsMaximal) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep 2 (Rv P).R} {R : CompleteNoetherianLocalAlgebra E} {r : Rep 2 R.R} {h₀ : ℕ}
    {ε : T × Fin 2 × Fin 2 ≃ Fin h₀} {f : ∀ P, (Rv P).R →ₐ[OE E] (psC R h₀).R} (hL : AreUniversalLocalLifts F ρb Rv ρv)
    (hU : UnG F T ρb Q N R r) (hFr : Frd F ρv R r ε f) :
    ∃ Z : U A f → (Gal F → Matrix (Fin 2) (Fin 2) A.k) × (T → Matrix (Fin 2) (Fin 2) A.k),
      (∀ u, Z u ∈ FramedCocycleSubspace F A.ad T Qs e ∧ (∀ g, ((Z u).1 g).trace = 0) ∧ ∀ P, ((Z u).2 P).trace = 0) ∧
      ∀ u u' m m', m.trace = 0 → m'.trace = 0 → Z u + tv A T m = Z u' + tv A T m' → u = u' ∧ m = m' := by
  have hc0 : ∀ P : T, ∃ γ : GL (Fin 2) (psC R h₀).R,
      (γ.val = 1 + Matrix.of fun i j => MvPowerSeries.X (ε (P, i, j))) ∧ ∃ χ, IsUnramifiedCharacterWithFrobenius F P.1 (psC R h₀) χ γ.val.det ∧
        ∀ g ∈ loc F P.1, push (f P : (Rv P).R →+* (psC R h₀).R) (ρv P) g =
          χ g • cj γ (push (constPowerSeriesAlgHom R h₀ : R.R →+* (psC R h₀).R) r) g := hFr
  choose γ hγ χ hχ hcl using hc0
  have hG : IsTaylorWilesLift F T ρb Q N (psC R h₀) (push (constPowerSeriesAlgHom R h₀ : R.R →+* (psC R h₀).R) r) := isTaylorWilesLift_push hU.1 (constPowerSeriesAlgHom R h₀)
  have h1 : ∀ P, One (psC R h₀) (γ P) := fun P i j => by
    rw [hγ P, add_sub_cancel_left]; exact (cop_ps R h₀).mem _
  let σ : U A f → Rep 2 (DualNumberObject A).R := fun u => push (u.1 : (psC R h₀).R →+* (DualNumberObject A).R) (push (constPowerSeriesAlgHom R h₀ : R.R →+* (psC R h₀).R) r)
  let Γ : U A f → T → GL (Fin 2) (DualNumberObject A).R := fun u P => gm (u.1 : (psC R h₀).R →+* (DualNumberObject A).R) (γ P)
  have hσ : ∀ u, IsTaylorWilesLift F T ρb Q N (DualNumberObject A) (σ u) := fun u => isTaylorWilesLift_push hG u.1
  have hΓ : ∀ u P, One (DualNumberObject A) (Γ u P) := fun u P => (one_iff A).2 ((rg_gm_algHom A u.1 _).trans ((one_iff A).1 (h1 P)))
  have hloc := fun (u : U A f) (P : T) => loc_eq A hl hd fF (hT _ P.2) (hL P).1 (hχ P) (hcl P) (h1 P) hG.lift hG.det u.1 (u.2 P)
  choose Z hZ hZ' using fun u : U A f => toZ' A hO hd hu hQm hQs he (hσ u) (hΓ u) (fun P => (hloc u P).1)
    fun P => (hloc u P).2
  refine ⟨Z, fun u => ⟨hZ u, (hZ' u).2⟩, fun u u' m m' t t' h => ?_⟩
  have e1 : ∀ g : Gal F, (Z u).1 g + (A.ad g m - m) = (Z u').1 g + (A.ad g m' - m') :=
    fun g => congrFun (congrArg Prod.fst h) g
  have e2 : ∀ P, (Z u).2 P + m = (Z u').2 P + m' := fun P => congrFun (congrArg Prod.snd h) P
  obtain ⟨c1, -⟩ := representsFramedLift_conj (hZ' u).1 (hZ' u').1 (m - m') (fun g _ => by
      have := e1 g
      rw [map_sub]; linear_combination (norm := abel_nf) this) (fun P => by
      have := e2 P
      linear_combination (norm := abel_nf) this) le_rfl
  obtain ⟨_, -, hun⟩ := hU.2 (DualNumberObject A) (σ u') (hσ u')
  have hp : ∀ (w : (psC R h₀).R →ₐ[OE E] (DualNumberObject A).R) g, push ((w.comp (constPowerSeriesAlgHom R h₀) : R.R →ₐ[OE E] (DualNumberObject A).R) : R.R →+* (DualNumberObject A).R) r g =
      push (w : (psC R h₀).R →+* (DualNumberObject A).R) (push (constPowerSeriesAlgHom R h₀ : R.R →+* (psC R h₀).R) r) g := fun w g => by
    ext i j; rfl
  have hv : u.1.comp (constPowerSeriesAlgHom R h₀) = u'.1.comp (constPowerSeriesAlgHom R h₀) :=
    (hun _ ⟨_, I0_one A _, fun g hg => (hp u.1 g).trans (c1 g hg)⟩).trans
      (hun _ ⟨1, (one_iff A).2 (map_one _), fun g _ => (hp u'.1 g).trans (by simp only [cj, one_mul, inv_one, mul_one]; rfl)⟩).symm
  have hs : ∀ g, σ u g = σ u' g := fun g => (hp u.1 g).symm.trans
    ((congrArg (fun w : R.R →ₐ[OE E] (DualNumberObject A).R => push (w : R.R →+* (DualNumberObject A).R) r g) hv).trans (hp u'.1 g))
  have hz : ∀ g : Gal F, (Z u).1 g = (Z u').1 g := fun g => I0_inj A (mul_right_cancel (b := ρ0 A g)
    (((hZ' u).1.1 g g.2).symm.trans ((hs g).trans ((hZ' u').1.1 g g.2))))
  have hm : m - m' = 0 := sc_zero A hI fd hO hl (by rw [Matrix.trace_sub, t, t', sub_zero]) fun g hg => by
    have h3 := e1 ⟨g, hg⟩
    rw [hz] at h3
    rw [map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.1 (add_left_cancel h3)
  obtain rfl := sub_eq_zero.1 hm
  have hx : ∀ P, (Z u).2 P = (Z u').2 P := fun P => add_right_cancel (e2 P)
  have hΓe : ∀ P, Γ u P = Γ u' P := fun P => by rw [(hZ' u).1.2 P, (hZ' u').1.2 P, hx]
  exact ⟨Subtype.ext (frame_ext ε hγ hv hΓe), rfl⟩
end DerivedPatching.FramedDeformationTangent
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.df4 PolarisedDeformation.th1 TrivSqZeroExt

noncomputable section
namespace DerivedPatching.FramedDeformationTangent
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {ρb : Rep 2 (kl l)}

abbrev cE (D : AdjointTraceZero₂ E F ρb) (g : G) : Matrix (Fin 2) (Fin 2) D.k ≃ₗ[D.k] Matrix (Fin 2) (Fin 2) D.k := matrixConjLinearEquiv (D.ρ g)
abbrev FramedCochainSpace (D : AdjointTraceZero₂ E F ρb) (T : Finset (Ideal Zb)) : Type :=
  (Gal F → Matrix (Fin 2) (Fin 2) D.k) × (T → Matrix (Fin 2) (Fin 2) D.k)
def adjointCoboundary (D : AdjointTraceZero₂ E F ρb) (T : Finset (Ideal Zb)) (m : Matrix (Fin 2) (Fin 2) D.k) : FramedCochainSpace D T :=
  (fun g => cE D g m - m, fun _ => m)

theorem wrap {T Qs : Finset (Ideal Zb)} (D : AdjointTraceZero₂ E F ρb) {e : Ideal Zb → sl2 D.k} {z : FramedCochainSpace D T}
    (hz : z ∈ FramedCocycleSubspace F (cE D) T Qs (fun P => (e P).1)) (t1 : ∀ g, (z.1 g).trace = 0) (t2 : ∀ P, (z.2 P).trace = 0) :
    ∃ w ∈ FramedCocycleSubspace F D.a T Qs e, (∀ g, (w.1 g).1 = z.1 g) ∧ ∀ P, (w.2 P).1 = z.2 P := by
  obtain ⟨⟨h1, N, fN, h2⟩, h3, h4, h5⟩ := hz
  refine ⟨(fun g => ⟨z.1 g, LinearMap.mem_ker.2 (t1 g)⟩, fun P => ⟨z.2 P, LinearMap.mem_ker.2 (t2 P)⟩),
    ⟨⟨fun g h => Subtype.ext ?_, N, fN, fun g hg => Subtype.ext (h2 g hg)⟩, fun P g hg => Subtype.ext ?_,
      fun P hP ho hq g hg => Subtype.ext (h4 P hP ho hq g hg), fun P hP g hg => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · change z.1 (g * h) = z.1 g + (D.a g ⟨z.1 h, _⟩).1
    rw [D.inn g g.2]; exact h1 g h
  · change z.1 g = (D.a g ⟨z.2 P, _⟩).1 - z.2 P
    rw [D.inn g g.2]; exact h3 P g hg
  · obtain ⟨t, ht⟩ := h5 P hP g hg
    exact ⟨t, Subtype.ext ht⟩

section
variable {T Qs : Finset (Ideal Zb)} {q N : ℕ} (D : AdjointTraceZero₂ E F ρb) (hd0 : ∀ g ∈ Gal F, D.e g ≠ 0) [Finite D.k]
    {Q : Fin q → Ideal Zb} {e : Ideal Zb → sl2 D.k} 
include hd0
theorem adjointCoboundary_mem_ZS (hO : Over E (Gal F) ρb) (hu : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → Unram F P ρb)
    (hQ : ∀ P ∈ Qs, P.IsMaximal ∧ GreenbergWilesCohomology.Out F T P) (m) : adjointCoboundary D T m ∈ FramedCocycleSubspace F (cE D) T Qs (fun P => (e P).1) :=
  have : Finite (toAd D hd0).k := ‹Finite D.k›
  tv_mem_selmer_cocycles (toAd D hd0) hO hu hQ m
theorem zmapD (hl : l ≠ 2) (fd : FiniteDimensional ℚ_[l] E)
    (fF : FiniteDimensional ℚ F) (hI : Irr (Gal F ⊓ Gal (cyc l)) ρb)
    (hO : Over E (Gal F) ρb) (hd : ∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1)
    (hu : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → Unram F P ρb)
    (hQm : ∀ i, (Q i).IsMaximal ∧ GreenbergWilesCohomology.Out F T (Q i)) (hQs : ∀ P, P ∈ Qs ↔ ∃ i, Q i = P)
    (he : ∀ i (X : Matrix (Fin 2) (Fin 2) D.k), X.trace = 0 → (∀ g ∈ loc F (Q i), cE D g X = X) →
      ∃ t : D.k, X = t • (e (Q i)).1)
    (hT : ∀ P ∈ T, P.IsMaximal) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep 2 (Rv P).R} {R : CompleteNoetherianLocalAlgebra E}
    {r : Rep 2 R.R} {h₀ : ℕ} {ε : T × Fin 2 × Fin 2 ≃ Fin h₀} {f : ∀ P, (Rv P).R →ₐ[OE E] (psC R h₀).R}
    (hL : AreUniversalLocalLifts F ρb Rv ρv) (hU : UnG F T ρb Q N R r) (hFr : Frd F ρv R r ε f) {Y : Type}
    (hY : ∀ [Finite (toAd D hd0).k], Y = U (toAd D hd0) f) :
    ∃ Z : Y → FramedCochainSpace D T, (∀ u, Z u ∈ FramedCocycleSubspace F (cE D) T Qs (fun P => (e P).1) ∧ (∀ g, ((Z u).1 g).trace = 0) ∧
        ∀ P, ((Z u).2 P).trace = 0) ∧
      ∀ u u' m m', m.trace = 0 → m'.trace = 0 → Z u + adjointCoboundary D T m = Z u' + adjointCoboundary D T m' → u = u' ∧ m = m' := by
  have : Finite (toAd D hd0).k := ‹Finite D.k›
  have hY' := @hY this
  subst hY'
  exact framed_cocycle_map (toAd D hd0) (e := fun P => (e P).1) hl fd fF hI hO hd hu hQm hQs he hT hL hU hFr

theorem count (hl : l ≠ 2) (fd : FiniteDimensional ℚ_[l] E)
    (fF : FiniteDimensional ℚ F) (hI : Irr (Gal F ⊓ Gal (cyc l)) ρb)
    (hO : Over E (Gal F) ρb) (hd : ∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1)
    (hu : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → Unram F P ρb)
    (hQm : ∀ i, (Q i).IsMaximal ∧ GreenbergWilesCohomology.Out F T (Q i)) (hQs : ∀ P, P ∈ Qs ↔ ∃ i, Q i = P)
    (he : D.Prj Q e) (hT : ∀ P ∈ T, P.IsMaximal) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep 2 (Rv P).R} {R : CompleteNoetherianLocalAlgebra E}
    {r : Rep 2 R.R} {h₀ : ℕ} {ε : T × Fin 2 × Fin 2 ≃ Fin h₀} {f : ∀ P, (Rv P).R →ₐ[OE E] (psC R h₀).R}
    (hL : AreUniversalLocalLifts F ρb Rv ρv) (hU : UnG F T ρb Q N R r) (hFr : Frd F ρv R r ε f) {Y : Type}
    (hY : ∀ [Finite (toAd D hd0).k], Y = U (toAd D hd0) f) [Finite (FramedCocycleSubspace F D.a T Qs e)] :
    Nat.card Y * Nat.card (sl2 D.k) ≤ Nat.card (FramedCocycleSubspace F D.a T Qs e) := by
  obtain ⟨Z, hZ, hinj⟩ := zmapD D hd0 (e := e) hl fd fF hI hO hd hu hQm hQs (fun i X t h => by
    obtain ⟨s, hs⟩ := (he i).2 ⟨X, LinearMap.mem_ker.2 t⟩ fun g hg => Subtype.ext (by
      rw [D.inn g hg.2]; exact h g hg)
    exact ⟨s, congrArg Subtype.val hs⟩) hT hL hU hFr hY
  have hm : ∀ p : Y × sl2 D.k, ∃ w ∈ FramedCocycleSubspace F D.a T Qs e,
      (∀ g, (w.1 g).1 = (Z p.1 + adjointCoboundary D T p.2.1).1 g) ∧ ∀ P, (w.2 P).1 = (Z p.1 + adjointCoboundary D T p.2.1).2 P :=
    fun p => wrap D (add_mem (hZ p.1).1 (adjointCoboundary_mem_ZS D hd0 hO hu (fun P hP => by
      obtain ⟨i, rfl⟩ := (hQs P).1 hP
      exact hQm i) p.2.1)) (fun g => by
        have t1 := (hZ p.1).2.1 g
        have t2 : (cE D g p.2.1).trace = (p.2.1 : Matrix (Fin 2) (Fin 2) D.k).trace := by
          change ((D.ρ g).val * _ * (D.ρ g)⁻¹.val).trace = _
          rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul]
        simp only [adjointCoboundary, Prod.fst_add, Pi.add_apply, Matrix.trace_add, Matrix.trace_sub]
        rw [t1, t2, zero_add, sub_self]) fun P => by
        have t : (p.2.1 : Matrix (Fin 2) (Fin 2) D.k).trace = 0 := LinearMap.mem_ker.1 p.2.2
        have t1 := (hZ p.1).2.2 P
        simp only [adjointCoboundary, Prod.snd_add, Pi.add_apply, Matrix.trace_add]
        rw [t1, zero_add]; exact t
  choose w hw h1 h2 using hm
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun p => (⟨w p, hw p⟩ : FramedCocycleSubspace F D.a T Qs e)) fun p p' h => ?_
  have hww : w p = w p' := congrArg Subtype.val h
  have h3 : Z p.1 + adjointCoboundary D T p.2.1 = Z p'.1 + adjointCoboundary D T p'.2.1 :=
    Prod.ext (funext fun g => by rw [← h1 p g, ← h1 p' g, hww]) (funext fun P => by rw [← h2 p P, ← h2 p' P, hww])
  obtain ⟨a, b⟩ := hinj _ _ _ _ (LinearMap.mem_ker.1 p.2.2) (LinearMap.mem_ker.1 p'.2.2) h3
  exact Prod.ext a (Subtype.ext b)
end

theorem card_sl2 (k : Type) [Field k] [Finite k] : Nat.card (sl2 k) = Nat.card k ^ 3 := by
  have := Module.finite_of_finite (R := k) (M := Matrix (Fin 2) (Fin 2) k)
  rw [card_eq_card_pow_finrank (k := k) (V := sl2 k)]
  congr 1
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 2) k k)
  have h1 : LinearMap.range (Matrix.traceLinearMap (Fin 2) k k) = ⊤ := LinearMap.range_eq_top.2 fun c =>
    ⟨Matrix.diagonal ![c, 0], by simp⟩
  rw [h1, finrank_top, Module.finrank_self, Module.finrank_matrix, Module.finrank_self] at h
  simp only [Fintype.card_fin, mul_one] at h
  change Module.finrank k (LinearMap.ker (Matrix.traceLinearMap (Fin 2) k k)) = 3
  omega
end DerivedPatching.FramedDeformationTangent

namespace DerivedPatching
open FramedDeformationTangent in
theorem G.gen_of_framed_exists (hF : G.FrmEx) : G.Gen := by
  classical
  intro l _ E F T ρb D q N g h₀ Q e Rv ρv R r ε f hR hQ hP hL hU hFr hfin hdim
  have hd0 : ∀ g ∈ Gal F, D.e g ≠ 0 := fun g hg h => by
    have := hR.det g hg
    rw [← D.e_eq, h, map_zero, zero_mul] at this
    exact zero_ne_one this
  have hk' : Finite D.k := fin_k (D := toAd D hd0) hR.fd
  have hk'' : Finite (toAd D hd0).k := hk'
  have hl : l ≠ 2 := by have := hR.big; omega
  rw [span_Zc_eq_framedCocycleSubspace] at hfin hdim
  have : Finite (FramedCocycleSubspace F D.a T (Finset.univ.image Q.P) e) := Module.finite_of_finite D.k
  have h1 := count (Qs := Finset.univ.image Q.P) (Y := U (toAd D hd0) f) D hd0 (Q := Q.P) (N := N) hl hR.fd hR.cm.fd
    hR.irr hR.ovr hR.det hR.unr (fun i => ⟨(hQ.1.ov i).1, (hQ.2 i).1⟩) (fun P => by simp [Finset.mem_image]) hP
    hR.reps.1 hL hU hFr rfl
  rw [card_eq_card_pow_finrank (k := D.k) (V := FramedCocycleSubspace F D.a T (Finset.univ.image Q.P) e), card_sl2] at h1
  have hk : 1 < Nat.card D.k := Finite.one_lt_card
  have h2 : Nat.card (U (toAd D hd0) f) ≤ Nat.card D.k ^ g := by
    have := h1.trans (Nat.pow_le_pow_right hk.le hdim)
    rw [pow_add] at this
    exact Nat.le_of_mul_le_mul_right this (pow_pos (by omega) _)
  obtain ⟨g0, y, hy, hm, hc⟩ := exists_generators_maximalIdeal_card_eq (D := toAd D hd0) f
  rw [hc] at h2
  replace h2 : g0 ≤ g := (Nat.pow_le_pow_iff_right hk).1 h2
  refine ⟨fun i => if h : i.1 < g0 then y ⟨i, h⟩ else 0, fun i => by
    dsimp only
    split_ifs
    · exact hy _
    · exact zero_mem _, hm.trans ?_⟩
  congr 2
  refine le_antisymm ((Ideal.span_le).2 fun _ ⟨j, e⟩ => Ideal.subset_span ⟨⟨j, by omega⟩, by
    simp [← e]⟩) ((Ideal.span_le).2 fun _ ⟨i, e⟩ => ?_)
  rw [← e]
  dsimp only
  split_ifs
  · exact Ideal.subset_span ⟨_, rfl⟩
  · exact zero_mem _
end DerivedPatching
end
end
