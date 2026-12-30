import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TrivialZeros.HeckeMonoid
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TrivialZeros.Hecke
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TrivialZeros.Measures
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.TrivialZeros
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ C A B : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} [CommRing Λ] [IsLocalRing Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} [HasQuad K] [Algebra (NormalClosureIntegers K)[X] Λ] [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ Ψ : GL (Fin N) K → B}
  {Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ} {z ϖ : Kˣ} {ω a : Λ} {n q : ℕ} {χ : Chars G C} {m : Emb p K → ℤ}
local notation "𝔠" => algebraMap ℂ_[p] C

variable (K C) in
def integersToCoefficientField : NormalClosureIntegers K →+* C := RingHom.comp 𝔠 (algebraMap _ _)
variable (C m) in
def wm : GL (Fin N) K →* C := (RingHom.toMonoidHom 𝔠).comp ((Units.coeHom _).comp ((algHom m).toMonoidHom.comp Matrix.GeneralLinearGroup.det)⁻¹)
theorem wm_apply_eq_algHom_det_inv (x : GL (Fin N) K) : wm C m x = 𝔠 (algHom m x.det).val⁻¹ := congrArg 𝔠 (Units.val_inv_eq_inv_val (algHom m x.det))
theorem tw_apply (x : GL (Fin N) K) : tw χ S.π x = χ (S.π x.det) := rfl

variable (S ι P ρ Z χ) in
def integrand (α : Pole p (F.Idx N)) (x : GL (Fin N) K) : A := (χ (S.π x.det) : C)⁻¹ • ev ι (zm Z α (P.hk ρ 1 x)) χ

section
variable [Algebra (NormalClosureIntegers K) B] [IsScalarTower (NormalClosureIntegers K) (NormalClosureIntegers K)[X] B]

theorem relation_monoidOperator_of_scalar_eq {x : GL (Fin N) K} {r : C} {v : B} (b : NormalClosureIntegers K) (hv : v = algebraMap (NormalClosureIntegers K)[X] B (.C b) * ρ (idOrInverseTranspose P.o x))
    (e : 𝔠 (Vec.inc (cycPow P.k x.det.val)) = r * integersToCoefficientField K C b) : Sim (integersToCoefficientField K C) (sg P ρ x) r v := fun l => by
  have k (b v) : integersToCoefficientField K C (l (algebraMap (NormalClosureIntegers K)[X] B (.C b) * v)) = integersToCoefficientField K C b * integersToCoefficientField K C (l v) := by
    rw [← Algebra.smul_def, ← Polynomial.algebraMap_eq, algebraMap_smul, l.map_smul, smul_eq_mul, map_mul]
  rw [hv, k, ← mul_assoc, ← e]; exact k (algebraMap (Z2 p) _ _) _

variable [IsUltrametricDist C]

theorem Sing.good {s T T'} (h : Sing s T m Ψ) (t : IsCut T') (le : T' ⊆ T) : Good s (integersToCoefficientField K C) (fam (integersToCoefficientField K C) (wm C m) (T'.indicator Ψ)) := by
  obtain ⟨h, c, k⟩ := h
  obtain ⟨h, c, u⟩ := Sing.under ⟨h, c, fun d e sub => k d e (sub.trans le)⟩ t
  refine ⟨⟨_, _, rfl⟩, h, _, fun l => BoundedFunctionSets.of_eq ((u l).map (algebraMapCLM ℂ_[p] C)) fun x => (map_mul 𝔠 _ _).trans ?_⟩
  rw [fam, wm_apply_eq_algHom_det_inv]
  by_cases m : x ∈ T'
  · simp only [Set.indicator_of_mem m]; rfl
  · simp only [Set.indicator_of_notMem m, map_zero]

variable (hρ : P.IsSub ρ) (hι : IsPointWithWeightVariable K ι)
include hρ hι

variable (S Z χ) in
theorem exists_link : ∃ D : Dat p B A (integersToCoefficientField K C) χ (Pole p (F.Idx N)), (∀ α, integrand S ι P ρ Z χ α = fun x => (tw χ S.π x)⁻¹ • D.ζ α (P.hk ρ 1 x)) ∧
    ∀ {H n a Φ Φ'}, Eig F P ρ S Z H n a → Good P.s (integersToCoefficientField K C) Φ → Good P.s (integersToCoefficientField K C) Φ' → Eqv χ S.π (P.J K) (P.hk ρ 1) Φ → Hec χ S.π (P.J K) H Φ Φ' →
      (n : A) * th F P.s D Φ' = ι a * th F P.s D Φ := by
  have nm (a) : ‖integersToCoefficientField K C a‖ = ‖algebraMap _ ℂ_[p] a‖ := norm_algebraMap' C _
  have ok : Ok p (integersToCoefficientField K C) := ⟨fun a => nm a ▸ ((BoundaryVector.dvd_iff (e := 0) (a := a)).1 (by simp)).trans_eq (pow_zero _), by
    rw [← map_natCast (integersToCoefficientField K C), nm]
    exact ((BoundaryVector.dvd_iff (e := 1)).1 (pow_one _).dvd).trans_lt ((pow_one _).trans_lt (inv_lt_one_of_one_lt₀ (BoundedFunctionSets.one_lt p))), by
    rw [← map_natCast 𝔠, norm_algebraMap']; exact norm_pos_iff.2 (NeZero.ne _), fun _ => Overconvergence.eq_zero⟩
  have := hρ.free
  obtain ⟨b⟩ := exists_on (p := p) (O := NormalClosureIntegers K) (M := B) (NeZero.ne _) fun v h =>
    nsmul_right_injective (NeZero.ne p) (((Nat.cast_smul_eq_nsmul (NormalClosureIntegers K) p v).symm.trans h).trans (smul_zero p).symm)
  obtain ⟨M, le⟩ := hι.point.bdd
  obtain ⟨D, hY, hζ⟩ := exists_dat ok b (Diag.isPadicallyComplete_of_isAdicComplete (O := (NormalClosureIntegers K)[X]) hρ.complete) (sub_sep hρ) Z.toAddMonoidHom le (fun a t => by
    change ι (Z _) = 𝔠 _ • ι (Z t)
    rw [← algebraMap_smul (NormalClosureIntegers K)[X] a t, Z.map_smul, Algebra.smul_def, map_mul, algebraMap_smul, Algebra.smul_def]
    exact congrArg (· * _) (hι.ok a)) χ
  refine ⟨D, fun α => by simp only [hζ]; rfl, fun eig g g' e h => g.link F D (jz := integersToAlgebraHom K B)
    (fun z => ⟨algebraMap _ _ z, (IsScalarTower.algebraMap_apply (NormalClosureIntegers K) (NormalClosureIntegers K)[X] B _).symm, rfl⟩) S.π g' e h fun t v c => ?_⟩
  rw [hY, hY, ← map_natCast ι, ← map_mul, ← map_mul]; exact congrArg ι (eig t ⟨v, c⟩)

theorem zero_aux (hϖ : IsUnif ϖ q) (hn : n ≠ 0) {y ζ : GL (Fin N) K} {r : Fin N} (hr : r.1 = cond P.o (N - 1) 0) (hy : y ∈ mon K N) (c : ∀ x, Commute ζ x)
    (cr : ζ * idOrInverseTranspose P.o y = cor r ϖ) (eig : Eig F P ρ S Z (P.hk ρ y) n a) (hω : ζ = 1 ∧ ω = 1 ∨ Eig F P ρ S Z (fun x => P.hk ρ 1 (ζ⁻¹ * x)) 1 ω)
    (sing : Sing P.s (plus N K P.o) m Ψ) (anti : ∀ {a b}, a ∈ plus N K P.o → b ∈ plus N K P.o → Ψ (a * b) = Ψ b * Ψ a) (Ψy : Ψ (cor r ϖ) = ρ y) {d : ℕ}
    (ΨJ : ∀ g ∈ P.J K, Ψ g = algebraMap (NormalClosureIntegers K)[X] B (.C ((∏ σ, integralEmbedding σ g.det.val) ^ d)) * ρ (idOrInverseTranspose P.o g)) (hχ : S.Lifts χ (algHom (m · + P.k - d)))
    (e : (χ (S.π ϖ) : C) • ι (a * ω) = algebraMap ℂ_[p] A (n * Vec.inc (cycPow P.k (idOrInverseTranspose P.o y).det.val) * algHom m ϖ)) :
    ∑' α, tt F P.s (integrand S ι P ρ Z χ α) α = 0 := by
  obtain ⟨D, hD, link⟩ := exists_link S Z χ hρ hι
  have pl := plus_J P hr hϖ
  have X : Extends (integersToCoefficientField K C) (tw χ S.π) (wm C m) (P.J K) (plus N K P.o) (P.hk ρ 1) Ψ := ⟨pl.le, pl.mul, anti, fun g h => by
    rw [one_in h]; refine relation_monoidOperator_of_scalar_eq _ (ΨJ g h) ?_
    have N : integersToCoefficientField K C ((∏ σ, integralEmbedding σ g.det.val) ^ d) = 𝔠 (algHom (fun _ => d) g.det) := congrArg 𝔠 <| by
      rw [algHom_apply, map_pow, map_prod, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun σ _ => by rw [zpow_natCast]; exact congrArg (algebraMap (PadicAlgCl p) ℂ_[p] · ^ d) (coe_integralEmbedding σ (norm_det h).le)
    rw [N, tw_apply, hχ _ (norm_det h), wm_apply_eq_algHom_det_inv, ← map_mul, ← map_mul, mul_right_comm, ← algHom_shift, inc_cyc h]
    simp only [sub_add_cancel]
    rw [algHom_shift, mul_right_comm, mul_inv_cancel₀ (Units.ne_zero _), one_mul]⟩
  have g := sing.good (C := C) (cut_plus _) le_rfl
  have g₁ := sing.good (C := C) ((cut_plus P.o).diff (cut_J P)) Set.diff_subset
  have g₀ : Good P.s (integersToCoefficientField K C) (fam (integersToCoefficientField K C) (fun x => (tw χ S.π x)⁻¹) (P.hk ρ 1)) := by
    refine cast (congrArg _ (funext₂ fun l x => ?_)) (sing.good (C := C) (cut_J P) pl.le)
    have := Extends.split (T := (P.J K : Set _)) ⟨le_rfl, mul_mem, fun a b => anti (pl.le a) (pl.le b), X.sim⟩ l one_out x
    rwa [Set.diff_self, Set.indicator_empty, map_zero, map_zero, mul_zero, add_zero] at this
  have gd : Good P.s _ (dil χ S.π ζ⁻¹ _) := (g.move ζ⁻¹ 1).smul _
  have ne : Vec.inc (cycPow P.k (idOrInverseTranspose P.o y).det.val) ≠ 0 := left_ne_zero_of_mul_eq_one (b := Vec.inc (cycPow P.k (idOrInverseTranspose P.o y).det⁻¹.val)) <| by
    rw [← map_mul, ← cycPow_mul, Units.mul_inv, cycPow_one, map_one]
  obtain ⟨t, t0, ht, e⟩ : ∃ t : C, t ≠ 0 ∧ 𝔠 (Vec.inc (cycPow P.k (idOrInverseTranspose P.o y).det.val)) = t * (χ (S.π ϖ) * 𝔠 (algHom m ϖ).val⁻¹) ∧ ι (a * ω) = n * algebraMap C A t := by
    generalize Vec.inc (cycPow P.k (idOrInverseTranspose P.o y).det.val) = u at ne e
    generalize χ (S.π ϖ) = v, algHom m ϖ = w at e
    refine ⟨v.val⁻¹ * 𝔠 (u * w), by simpa, by have : 𝔠 w ≠ 0 := by simp
                                              rw [map_mul, map_inv₀]; field_simp, ?_⟩
    rw [← inv_smul_smul₀ v.ne_zero (ι _), e, Algebra.smul_def, mul_assoc, map_mul, map_natCast, map_mul (algebraMap C A), ← IsScalarTower.algebraMap_apply, mul_left_comm]
  have L := link eig gd (g₁.smul t) (X.eqv.dil fun x => (c x).inv_left) <| X.hec c (cr ▸ pl) (top_J P).1 (top_J P).2 heckeFunction_eq_zero_of_not_mem_doubleCoset (heckeFunction_doubleCoset hρ hy) <|
    relation_monoidOperator_of_scalar_eq 1 (by rw [cr, Ψy, Circ.orient_orient₂, map_one, map_one, one_mul]) (by rw [cr, tw_apply, wm_apply_eq_algHom_det_inv, det_cor, map_one, mul_one, ht])
  have W : th F P.s D (dil χ S.π ζ⁻¹ (fam (integersToCoefficientField K C) (wm C m) ((plus N K P.o).indicator Ψ))) = ι ω * th F P.s D (fam (integersToCoefficientField K C) (wm C m) ((plus N K P.o).indicator Ψ)) := by
    obtain ⟨rfl, rfl⟩ | h := hω
    · rw [inv_one, dil_one, map_one, one_mul]
    · rw [← link h g gd X.eqv (X.eqv.hec c (one_one hρ) one_out), Nat.cast_one, one_mul]
  have sp : th F P.s D (fam (integersToCoefficientField K C) (wm C m) ((plus N K P.o).indicator Ψ)) = _ := (congrArg _ (funext₂ fun l => X.split l one_out)).trans (g₀.th_add F D g₁)
  rw [W, ← mul_assoc, ← map_mul, e, sp, g₁.th_smul, Algebra.smul_def] at L
  simp only [hD]
  rw [g₀.th_eq F D]
  refine (smul_eq_zero_iff_right (mul_ne_zero ((map_ne_zero 𝔠).2 (Nat.cast_ne_zero.2 hn)) t0)).1 ?_
  rw [Algebra.smul_def, map_mul, map_natCast, map_natCast]; unfold fam at L ⊢; linear_combination -L

theorem dilate_aux (hz : (z : K) = p) (eig : Eig F P ρ S Z (fun x => P.hk ρ 1 ((dg N 0 z)⁻¹ * x)) 1 ω) (big : ∀ σ ∈ cmType K P.s, P.big ≤ m σ)
    (ch : ∀ᶠ h in atTop, Under (movingMonomials N K P.s h) 1 ((Vec.cpt K N).indicator fun x => 𝔠 (algHom m x.det) / χ (S.π x.det))) (n : ℕ) :
    ∑' α, tt F P.s (integrand S ι P ρ Z χ α) α = ((χ (S.π z) : C) ^ N • ι ω) ^ n * ∑' α, dilate n (tt F P.s (integrand S ι P ρ Z χ α)) α := by
  obtain ⟨D, hD, link⟩ := exists_link S Z χ hρ hι
  have sh (z : Kˣ) := algHom_shift z (m · - P.k) P.k
  simp only [sub_add_cancel] at sh
  have g : Good P.s (integersToCoefficientField K C) (fam (integersToCoefficientField K C) (fun x => (tw χ S.π x)⁻¹) (P.hk ρ 1)) := by
    obtain ⟨h, c, u⟩ := P.under_coef BoundaryVector.two big
    obtain ⟨h, c, u⟩ := ((sing_of (T := P.J K) (m := (m · - P.k)) hρ (idOrInverseTranspose P.o) (fun _ h => iwahori_le_monoid h) fun f o => BoundedFunctionSets.of_eq (u _ ⟨f, o, rfl⟩) fun x => by
      rw [Par.coef, Par.cut]; split_ifs with h
      · rw [Set.indicator_of_mem (s := (P.J K : Set (GL (Fin N) K))) (a := x) h, sh, mul_comm, mul_div_mul_right _ _ (Units.ne_zero _)]
      · rw [Set.indicator_of_notMem (s := (P.J K : Set (GL (Fin N) K))) (a := x) h, zero_mul, zero_div]).good (C := C) (cut_J P) le_rfl).und
    obtain ⟨h', le, k⟩ := ((eventually_ge_atTop h).and ch).exists
    refine ⟨⟨_, _, rfl⟩, h', _, fun l => BoundedFunctionSets.of_eq (k.under_doms_mul ((u l).under_doms_mono le)) fun x => ?_⟩
    rw [Pi.mul_apply, fam, fam]
    by_cases h : x ∈ (P.J K : Set _)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (s := Vec.cpt K N) (CofactorAnalyticity.ori_mem_iw_iff.1 h).1, one_in h,
        relation_monoidOperator_of_scalar_eq (v := ρ (idOrInverseTranspose P.o x)) (r := 𝔠 (algHom (fun _ => P.k) x.det)) 1 (by rw [map_one, map_one, one_mul]) (by rw [inc_cyc h, map_one, mul_one]) l, wm_apply_eq_algHom_det_inv, tw_apply, sh, map_mul, map_inv₀]
      have := (map_ne_zero 𝔠).2 (algHom (m · - P.k) x.det).ne_zero
      field_simp
    · simp only [Set.indicator_of_notMem h, one_out x h, map_zero, mul_zero]
  have e := Extends.eqv (j := integersToCoefficientField K C) (χ := χ) (ψ := S.π) (w := invMonoidHom.comp (tw χ S.π)) (J := P.J K) (σ := P.hk ρ 1) (Ψ := P.hk ρ 1) ⟨le_rfl, mul_mem,
    fun {x y} a b => by rw [one_in a, one_in b, one_in (mul_mem a b), monoidOperator_mul_rev (x := x) (y := y) hρ (iwahori_le_monoid a) (iwahori_le_monoid b)],
    fun x _ l => (one_mul _).symm.trans (congrArg (· * _) (mul_inv_cancel₀ (char_ne (tw χ S.π) x)).symm)⟩
  rw [Set.indicator_eq_self.2 (Function.support_subset_iff'.2 one_out)] at e
  have key {Φ} (g : Good P.s (integersToCoefficientField K C) Φ) (e : Eqv χ S.π (P.J K) (P.hk ρ 1) Φ) : th F P.s D Φ = ι ω ^ n * th F P.s D (dil χ S.π (dg N 0 z ^ n) Φ) := by
    have gd (ζ) : Good P.s (integersToCoefficientField K C) (dil χ S.π ζ Φ) := (g.move ζ 1).smul _
    induction n with
    | zero => rw [pow_zero, pow_zero, dil_one, one_mul]
    | succ n ih =>
      have e := e.dil fun x => (stepDiagonal_zero_commute z x).pow_left (n + 1)
      have h := e.hec (stepDiagonal_zero_commute z) (one_one hρ) one_out
      rw [dil_dil, mul_inv_eq_of_eq_mul (pow_succ _ n)] at h
      rw [pow_succ (ι ω), mul_assoc, ← link eig (gd _) (gd _) e h, Nat.cast_one, one_mul, ih]
  choose h c u using fun α => (g.hasSum F D.ok D.b (D.ζ α) (D.ζ_le α)).1
  simp only [hD, tt_dilate z F (u _) hz]
  rw [g.th_eq F D, key g e, dil, (g.move _ _).th_smul, Good.th_eq F D (g.move (dg N 0 z ^ n) 1), map_pow, tw_apply, det_stepDiagonal_zero, map_pow, map_pow, smul_pow,
    smul_mul_assoc, mul_smul_comm]; rfl
end

variable (K B) in
theorem exists_alg : ∃ _ : Algebra (NormalClosureIntegers K) B, IsScalarTower (NormalClosureIntegers K) (NormalClosureIntegers K)[X] B :=
  let i := Algebra.compHom B (algebraMap (NormalClosureIntegers K) (NormalClosureIntegers K)[X]); ⟨i, .of_algebraMap_eq' rfl⟩

variable (hρ : P.IsSub ρ) (hι : IsPointWithWeightVariable K ι)
include hρ hι

theorem eig_dilate [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] (hz : (z : K) = p)
    (h : Eig F P ρ S Z (fun x => P.hk ρ 1 ((dg N 0 z)⁻¹ * x)) 1 ω) (big : ∀ σ ∈ cmType K P.s, P.big ≤ m σ) (hχ : χ ∈ hyp C S.π (cmType K P.s) m) (n : ℕ) :
    ∑' α, tt F P.s (integrand S ι P ρ Z χ α) α = ((χ (S.π z) : C) ^ N • ι ω) ^ n * ∑' α, dilate n (tt F P.s (integrand S ι P ρ Z χ α)) α := by
  obtain ⟨_, _⟩ := exists_alg K B
  have : IsUltrametricDist C := .of_normedAlgebra ℂ_[p]
  refine dilate_aux hρ hι hz h big ?_ n
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) C := .of_algebraMap_eq' rfl
  have af (ψ : Chars Kˣ C) : Chars.Affinoid {ψ} := ⟨fun g => ⟨_, forall_eq.2 le_rfl⟩, fun ε hε =>
    (Metric.tendsto_nhds.1 ((Units.continuous_val.comp (map_continuous ψ)).tendsto 1) ε hε).mono fun g h => by simpa [dist_eq_norm] using h.le⟩
  refine (under_char (N := N) (s := P.s) (af ((∏ σ, LocalCharacterWeights.char C σ ^ m σ) / χ.comp S.π)) (by rintro _ rfl σ h; rw [wt_div, wt_prod_char, hχ σ h, sub_self])).mono
    fun h k => BoundedFunctionSets.of_eq (k _ rfl) (congrFun (congrArg _ (funext fun x => ?_)))
  change ((∏ σ, LocalCharacterWeights.char C σ ^ m σ) x.det / χ (S.π x.det)).val = _
  rw [Units.val_div_eq_div_val, LocalCharacterWeights.coe_prod_char, algHom_apply, IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C, map_prod (algebraMap _ ℂ_[p])]
  simp only [map_zpow₀]; rfl

theorem eig_zero (ho : P.o = true) (hN : 2 ≤ N) (hϖ : IsUnif ϖ q) (hn : n ≠ 0) (h : Eig F P ρ S Z (P.hk ρ (dg N (N - 1) ϖ)) n a)
    (big : ∀ σ ∈ cmType K P.s, (N + ∑ i, P.𝒱.hw i : ℕ) ≤ m σ) (neg : ∀ σ ∈ cmType K !P.s, m σ ≤ 0) (hχ : S.Lifts χ (algHom (m · + P.k)))
    (e : (χ (S.π ϖ) : C) • ι a = algebraMap ℂ_[p] A (n * (cycPow P.k (ϖ : K) : PadicAlgCl p) * algHom m ϖ)) : ∑' α, tt F P.s (integrand S ι P ρ Z χ α) α = 0 := by
  obtain ⟨_, _⟩ := exists_alg K B
  have : IsUltrametricDist C := .of_normedAlgebra ℂ_[p]
  have o (x : GL (Fin N) K) : idOrInverseTranspose P.o x = x := ho ▸ rfl
  have mem (x) (h : x ∈ plus N K true) : x ∈ mon K N := CofactorAnalyticity.Good.mon ⟨h.1, h.2.2 0 (by simp; omega), fun i n => h.2.1 i 0 (Fin.pos_iff_ne_zero.2 n)⟩
  obtain ⟨_, _, u⟩ := under_plus BoundaryVector.two hN P.s P.𝒱 big neg
  have sg := sing_of hρ (fun x => x) mem u
  rw [← ho] at mem sg
  exact zero_aux (r := .rev 0) (d := 0) hρ hι hϖ hn (by simp [ho]) (stepDiagonal_mem_monoid ((hϖ.lt _).2 le_rfl).le) .one_left (by rw [o, one_mul, dg_last_eq_cor]) h (.inl ⟨rfl, rfl⟩) sg
    (fun a b => hρ.mul _ (mem _ a) _ (mem _ b)) (by rw [dg_last_eq_cor]) (fun g _ => by rw [o, pow_zero, map_one, map_one, one_mul]) (by simpa only [Nat.cast_zero, sub_zero])
    (by rw [mul_one, o, dg_last_eq_cor, det_cor]; exact e)

set_option maxHeartbeats 1600000 in
theorem eig_companion (ho : P.o = false) (h0 : algebraMap (NormalClosureIntegers K)[X] B .X = 0) (hϖ : IsUnif ϖ q) (hn : n ≠ 0)
    (h : Eig F P ρ S Z (P.hk ρ (dg N 1 ϖ)) n a) (hω : Eig F P ρ S Z (fun x => P.hk ρ 1 ((dg N 0 ϖ)⁻¹ * x)) 1 ω)
    (sing : Sing P.s (plus N K false) m fun x => ρ (dg N 0 x.det * idOrInverseTranspose false x)) (hχ : S.Lifts χ (algHom (m · + P.k - (∑ i, P.𝒱.hw i : ℕ))))
    (e : (χ (S.π ϖ) : C) • ι (a * ω) = algebraMap ℂ_[p] A (n * (cycPow (P.k * (1 - N)) (ϖ : K) : PadicAlgCl p) * algHom m ϖ)) :
    ∑' α, tt F P.s (integrand S ι P ρ Z χ α) α = 0 := by
  obtain ⟨_, _⟩ := exists_alg K B
  have : IsUltrametricDist C := .of_normedAlgebra ℂ_[p]
  have mem {x : GL (Fin N) K} (h : x ∈ plus N K P.o) : dg N 0 x.det * idOrInverseTranspose false x ∈ mon K N := CofactorAnalyticity.Good.mon (by rw [CofactorAnalyticity.val_cof]; rw [ho] at h; exact CofactorAnalyticity.good_cof h)
  have cr : dg N 0 ϖ * idOrInverseTranspose P.o (dg N 1 ϖ) = cor 0 ϖ := by rw [ho, ori_false_eq_inv_of_diagonal (val_stepDiagonal ϖ 1), dg_zero_eq_cor_mul_dg_one, mul_inv_cancel_right]
  refine zero_aux (r := 0) (Ψ := fun x => ρ (dg N 0 x.det * idOrInverseTranspose false x)) hρ hι hϖ hn (by simp [ho]) (stepDiagonal_mem_monoid ((hϖ.lt _).2 le_rfl).le) (stepDiagonal_zero_commute ϖ) cr h (.inr hω)
    (by rwa [ho]) (fun {x y} a b => ?_) (congrArg ρ ?_) (fun g k => ?_) hχ ?_
  · rw [← hρ.mul _ (mem a) _ (mem b), ← (stepDiagonal_zero_commute y.det _).mul_mul_mul_comm]; simp only [stepDiagonal_zero_eq_scalar, map_mul]
  · rw [det_cor, ori_false_eq_inv_of_diagonal (val_cor ϖ), (stepDiagonal_zero_commute ϖ _).eq, dg_zero_eq_cor_mul_dg_one, inv_mul_cancel_left]
  · rw [← sub_centre hρ h0 (norm_det k).le, ← hρ.mul (idOrInverseTranspose P.o g) (iwahori_le_monoid k) _ (stepDiagonal_mem_monoid (norm_det k).le), ho, (stepDiagonal_zero_commute _ _).eq]
  · have : (idOrInverseTranspose P.o (dg N 1 ϖ)).det = ϖ ^ (1 - N : ℤ) := by rw [eq_inv_mul_of_mul_eq cr, map_mul, map_inv, det_cor, det_stepDiagonal_zero, zpow_sub, zpow_one, zpow_natCast, mul_comm]
    rw [e, this, cycPow, cycPow, Units.val_zpow_eq_zpow_val, zpow_mul']; rfl
end ArtinAllFields.EF.An.TrivialZeros
