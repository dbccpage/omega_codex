import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Statements
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormResolution
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ} {r : ℕ} {z : CentralDirections S r} {k : ℕ}
theorem centralSubgroup_le_center : z.CentralFlowSubgroup ≤ Subgroup.center G := (Subgroup.closure_le _).2 fun x ⟨j, t, hx⟩ => by
  subst hx; exact Subgroup.mem_center_iff.2 fun g => (z.comm j t g).symm
theorem basicForms_mul_centralSubgroup {n : G → Finset ι → ℂ} (hn : n ∈ BasicForms S z k) {s : G} (hs : s ∈ z.CentralFlowSubgroup) (x : G) : n (x * s) = n x := by
  induction hs using Subgroup.closure_induction generalizing x with
  | mem a ha => obtain ⟨j, t, rfl⟩ := ha; exact (hn.2.2.1 j x).2 t
  | one => simp
  | mul a b _ _ iha ihb => rw [← mul_assoc, ihb, iha]
  | inv a _ iha => rw [← iha (x * a⁻¹), inv_mul_cancel_right]
theorem basicForms_mul_of_adp_eq_one {n : G → Finset ι → ℂ} (hn : n ∈ BasicForms S z k) {q : G} (hq : q ∈ S.K) (h1 : S.adp q = 1) (x : G) :
    n (x * q) = n x := by
  have := hn.2.1 q hq x
  rwa [h1, Lam_one, complexify₂, Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one, Matrix.one_mulVec] at this
def tl (g : G) : BasicForms S z k →ₗ[ℂ] BasicForms S z k where
  toFun n := ⟨fun x => n.1 (g⁻¹ * x), n.2.1.shL g⁻¹, fun q hq x => by simp only [← mul_assoc]; exact n.2.2.1 q hq _,
    fun j x => ⟨(n.2.2.2.1 j _).1, fun t => by simp only [← mul_assoc]; exact (n.2.2.2.1 j _).2 t⟩, fun x P h => n.2.2.2.2 _ P h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem leftTranslate_apply₂ (g : G) (n : BasicForms S z k) (x : G) : (tl g n).1 x = n.1 (g⁻¹ * x) := rfl
theorem leftTranslate_mul₂ (g g' : G) (n : BasicForms S z k) : tl (g * g') n = tl g (tl g' n) :=
  Subtype.ext (funext fun x => by simp [leftTranslate_apply₂, mul_assoc])
theorem leftTranslate_one (n : BasicForms S z k) : tl 1 n = n := Subtype.ext (funext fun x => by simp [leftTranslate_apply₂])
theorem translate_mul_center {c : G} (hc : c ∈ Subgroup.center G) (h : ∀ n : BasicForms S z k, ∀ x, n.1 (x * c) = n.1 x) (g : G)
    (n : BasicForms S z k) : tl (g * c) n = tl g n := Subtype.ext (funext fun x => by
  simp only [leftTranslate_apply₂, mul_inv_rev]
  rw [mul_assoc, ← Subgroup.mem_center_iff.1 (inv_mem hc) (g⁻¹ * x), ← h n (g⁻¹ * x * c⁻¹), inv_mul_cancel_right])
theorem dG_smul_add {n n' : G → Finset ι → ℂ} (hn : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG n) (hn' : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG n') (s : ℂ) :
    dG S (s • n + n') = s • dG S n + dG S n' := funext fun x => by
  simp only [dG, Pi.add_apply, Pi.smul_apply]
  have e : ∀ i, deriv (fun t => s • n (x * S.ex (S.Y i) t) + n' (x * S.ex (S.Y i) t)) 0 =
      s • deriv (fun t => n (x * S.ex (S.Y i) t)) 0 + deriv (fun t => n' (x * S.ex (S.Y i) t)) 0 := fun i =>
    (((hn.hR (S.Y i) x).const_smul s).add (hn'.hR (S.Y i) x)).deriv.trans (by rw [(hn.hR _ x).deriv, (hn'.hR _ x).deriv])
  simp only [e, Matrix.mulVec_add, Matrix.mulVec_smul, Finset.sum_add_distrib, Finset.smul_sum]
theorem dG_translate (g : G) (n : G → Finset ι → ℂ) : dG S (fun x => n (g⁻¹ * x)) = fun x => dG S n (g⁻¹ * x) :=
  funext fun x => by simp [dG, mul_assoc]
theorem groupDifferential_zero : dG S (0 : G → Finset ι → ℂ) = 0 := funext fun x => by simp [dG]
def dGl (hD : ∀ n, n ∈ BasicForms S z k → dG S n ∈ BasicForms S z (k + 1)) : BasicForms S z k →ₗ[ℂ] BasicForms S z (k + 1) where
  toFun n := ⟨dG S n.1, hD _ n.2⟩
  map_add' a b := Subtype.ext (by simpa using dG_smul_add a.2.1 b.2.1 1)
  map_smul' s a := Subtype.ext (by
    have h := dG_smul_add a.2.1 (n' := 0) (smooth_const_lieGroup 0) s
    rw [add_zero, groupDifferential_zero, add_zero] at h; exact h)
theorem dGl_leftTranslate (hD : ∀ n, n ∈ BasicForms S z k → dG S n ∈ BasicForms S z (k + 1)) (g : G) (n : BasicForms S z k) :
    dGl hD (tl g n) = tl g (dGl hD n) := Subtype.ext (dG_translate g n.1)
theorem lam_single (M : Matrix ι ι ℝ) (c : ℂ) : complexify₂ (Lam M) *ᵥ Pi.single (∅ : Finset ι) c = Pi.single ∅ c := by
  funext P
  rw [Matrix.mulVec_single]
  by_cases h : P = ∅
  · subst h; simp [Lam, complexify₂]
  · have : ¬ (0 : ℕ) = P.card := fun e => h (Finset.card_eq_zero.1 e.symm)
    simp [Lam, complexify₂, h]; exact Or.inl (dif_neg this)
theorem contr_single (v : ι → ℝ) (c : ℂ) : contr v *ᵥ Pi.single (∅ : Finset ι) c = 0 := by
  funext P
  rw [Matrix.mulVec_single]
  simp [contr, eps, Matrix.sum_apply, (Finset.insert_ne_empty _ _).symm]
def const0 : ℂ →ₗ[ℂ] BasicForms S z 0 where
  toFun c := ⟨fun _ => Pi.single ∅ c, smooth_const_lieGroup _, fun q _ x => lam_single _ c, fun j x => ⟨contr_single _ c, fun t => rfl⟩,
    fun x P h => by simp [Finset.card_eq_zero.not.1 h]⟩
  map_add' a b := Subtype.ext (funext fun x => by
    show Pi.single (∅ : Finset ι) (a + b) = (Pi.single ∅ a + Pi.single ∅ b : Finset ι → ℂ); exact Pi.single_add _ _ _)
  map_smul' s a := Subtype.ext (funext fun x => by
    show Pi.single (∅ : Finset ι) (s • a) = (s • Pi.single ∅ a : Finset ι → ℂ); exact Pi.single_smul' _ _ _)
theorem const0_closed (c : ℂ) : dG S (const0 (S := S) (z := z) c).1 = 0 := funext fun x => by simp [dG, const0]
theorem const0_eq (n : BasicForms S z 0) (h : ∀ x x', n.1 x = n.1 x') : n = const0 (n.1 1 ∅) := Subtype.ext (funext fun x => funext fun P => by
  by_cases hP : P = ∅
  · subst hP; simp [const0, h x 1]
  · simp [const0, hP, n.2.2.2.2 x P (by simpa [Finset.card_eq_zero] using hP)])
theorem translate_const₂ (g : G) (c : ℂ) : tl g (const0 (S := S) (z := z) c) = const0 c := rfl
end BasicFormResolution
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormResolution
section tr
variable {𝒢 : Type} [Group 𝒢] {N N' : Type} [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N']
theorem transl_lin (F : N →ₗ[ℂ] N') (t : MonoidAlgebra ℂ 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N' t (fun y => F (f y)) g = F (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]
theorem transl_lin' (F : N →ₗ[ℂ] N') (t : MonoidAlgebra ℂ 𝒢) (f : 𝒢 → N) :
    ArithmeticGroupCohomology.transl N' t (fun y => F (f y)) = fun g => F (ArithmeticGroupCohomology.transl N t f g) := funext (transl_lin F t f)
theorem transl_comp {Gf : Type} [Group Gf] (p : Gf →* 𝒢) (t : MonoidAlgebra ℂ Gf) (f : 𝒢 → N) (y : Gf) :
    ArithmeticGroupCohomology.transl N t (fun y => f (p y)) y = ArithmeticGroupCohomology.transl N (MonoidAlgebra.mapDomain p t) f (p y) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht, MonoidAlgebra.mapDomain_add]
  | single h c => simp [ArithmeticGroupCohomology.transl_single, MonoidAlgebra.mapDomain_single]
variable {T : Type} [CommRing T] [Algebra ℂ T] {L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢} (a : L₀.Act T)
def pw (F : N →ₗ[ℂ] N') : ArithmeticGroupCohomology.Fn a N →ₗ[T] ArithmeticGroupCohomology.Fn a N' where
  toFun Φ := ⟨fun g => F (Φ.val g), fun q g => by
    show F (Φ.val (g * q)) = _; rw [show Φ.val (g * q) = _ from Φ.2 q g, map_smul]; rfl⟩
  map_add' Φ Ψ := ArithmeticGroupCohomology.Fn.ext fun g => map_add F (Φ.val g) (Ψ.val g)
  map_smul' t Φ := ArithmeticGroupCohomology.Fn.ext fun g => (transl_lin F (a.op t) Φ.val g).symm
theorem pointwiseMap_val (F : N →ₗ[ℂ] N') (Φ : ArithmeticGroupCohomology.Fn a N) (g : 𝒢) : (pw a F Φ).val g = F (Φ.val g) := rfl
end tr
section rep
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] {S : Sym G A ι κ} {Γ : Subgroup (G × Gf)} {r : ℕ} {z : CentralDirections S r}
  {Γ₀ 𝒢 T : Type} [Group Γ₀] [Group 𝒢] [CommRing T] [Algebra ℂ T] (i : Γ₀ →* 𝒢) {π : Γ →* Γ₀}
  {L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢} (a : L₀.Act T)
variable (S z π) in
def KernelActsTriviallyOnBasicForms : Prop := ∀ γ : Γ, π γ = 1 → ((γ : G × Gf).1 ∈ Subgroup.center G) ∧
  ∀ k (n : BasicForms S z k) x, n.1 (x * (γ : G × Gf).1) = n.1 x
variable (hs : Function.Surjective π) (hK : KernelActsTriviallyOnBasicForms S z π)
def lift (γ₀ : Γ₀) : G := ((Function.surjInv hs γ₀ : Γ) : G × Gf).1
include hK in
theorem tl_lift_mul_eq_comp {k} (γ₀ γ₀' : Γ₀) (n : BasicForms S z k) :
    tl (lift hs (γ₀ * γ₀')) n = tl (lift hs γ₀) (tl (lift hs γ₀') n) := by
  have hδ : π ((Function.surjInv hs γ₀ * Function.surjInv hs γ₀')⁻¹ * Function.surjInv hs (γ₀ * γ₀')) = 1 := by
    simp [Function.surjInv_eq hs]
  have e : lift hs (γ₀ * γ₀') = lift hs γ₀ * lift hs γ₀' *
      (((Function.surjInv hs γ₀ * Function.surjInv hs γ₀')⁻¹ * Function.surjInv hs (γ₀ * γ₀') : Γ) : G × Gf).1 := by
    simp [lift, mul_assoc]
  rw [e, translate_mul_center (hK _ hδ).1 (fun n x => (hK _ hδ).2 k n x), leftTranslate_mul₂]
include hK in
theorem tl_lift_one_eq_self {k} (n : BasicForms S z k) : tl (lift hs 1) n = n := by
  have hδ : π (Function.surjInv hs 1) = 1 := Function.surjInv_eq hs 1
  have e : lift hs 1 = 1 * ((Function.surjInv hs 1 : Γ) : G × Gf).1 := by simp [lift]
  rw [e, translate_mul_center (hK _ hδ).1 (fun n x => (hK _ hδ).2 k n x), leftTranslate_one]
def rho (k : ℕ) : Representation T Γ₀ (ArithmeticGroupCohomology.Fn a (BasicForms S z k)) where
  toFun γ₀ :=
    { toFun := fun Φ => ⟨fun g => tl (lift hs γ₀) (Φ.val ((i γ₀)⁻¹ * g)), fun q g => by
        show tl _ (Φ.val _) = _ • tl _ (Φ.val _)
        rw [← mul_assoc, show Φ.val (_ * q) = _ from Φ.2 q _, map_smul]; rfl⟩
      map_add' := fun Φ Ψ => ArithmeticGroupCohomology.Fn.ext fun g => map_add (tl _) _ _
      map_smul' := fun t Φ => ArithmeticGroupCohomology.Fn.ext fun g => by
        show tl _ (ArithmeticGroupCohomology.transl _ (a.op t) Φ.val _) = ArithmeticGroupCohomology.transl _ (a.op t) (fun g => tl _ (Φ.val ((i γ₀)⁻¹ * g))) g
        rw [transl_lin (tl _) (a.op t) (fun g => Φ.val ((i γ₀)⁻¹ * g)) g, ArithmeticGroupCohomology.transl_left] }
  map_one' := LinearMap.ext fun Φ => ArithmeticGroupCohomology.Fn.ext fun g => by
    show tl _ (Φ.val _) = Φ.val g; simp [tl_lift_one_eq_self hs hK]
  map_mul' γ₀ γ₀' := LinearMap.ext fun Φ => ArithmeticGroupCohomology.Fn.ext fun g => by
    show tl _ (Φ.val _) = tl _ (tl _ (Φ.val _)); simp [tl_lift_mul_eq_comp hs hK, mul_assoc]
theorem rho_val {k} (γ₀ : Γ₀) (Φ : ArithmeticGroupCohomology.Fn a (BasicForms S z k)) (g : 𝒢) :
    (rho i a hs hK k γ₀ Φ).val g = tl (lift hs γ₀) (Φ.val ((i γ₀)⁻¹ * g)) := rfl
abbrev BasicFormsRep (k : ℕ) : Rep T Γ₀ := Rep.of (rho i a hs hK k)
variable (hD : ∀ k n, n ∈ BasicForms S z k → dG S n ∈ BasicForms S z (k + 1))
def basicFormsDifferential₂ (k : ℕ) : BasicFormsRep i a hs hK k ⟶ BasicFormsRep i a hs hK (k + 1) :=
  Rep.ofHom ⟨pw a (dGl (hD k)), fun γ₀ => LinearMap.ext fun Φ => ArithmeticGroupCohomology.Fn.ext fun g => dGl_leftTranslate (hD k) _ _⟩
def eR : ArithmeticGroupCohomology.coef a ℂ i ⟶ BasicFormsRep i a hs hK 0 :=
  Rep.ofHom ⟨pw a const0, fun γ₀ => LinearMap.ext fun Φ => ArithmeticGroupCohomology.Fn.ext fun g => (translate_const₂ _ _).symm⟩
def BasicDeRhamComplex (hDD : ∀ k n, n ∈ BasicForms S z k → dG S (dG S n) = 0) : RepComplex T Γ₀ :=
  ⟨BasicFormsRep i a hs hK, basicFormsDifferential₂ i a hs hK hD, fun k v => by
    refine ArithmeticGroupCohomology.Fn.ext (a := a) (N := BasicForms S z (k + 1 + 1)) fun g => Subtype.ext ?_
    exact hDD _ _ (ArithmeticGroupCohomology.Fn.val (a := a) (N := BasicForms S z k) v g).2⟩
end rep
end BasicFormResolution
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormResolution
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] {S : Sym G A ι κ} {Γ : Subgroup (G × Gf)} {r : ℕ} {z : CentralDirections S r}
  {Γ₀ 𝒢 T : Type} [Group Γ₀] [Group 𝒢] [CommRing T] [Algebra ℂ T] (i : Γ₀ →* 𝒢) {π : Γ →* Γ₀}
  {L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢} (a : L₀.Act T) (hs : Function.Surjective π) (hK : KernelActsTriviallyOnBasicForms S z π)
  (hD : ∀ k n, n ∈ BasicForms S z k → dG S n ∈ BasicForms S z (k + 1))
theorem augmentation_injective : Function.Injective (eR i a hs hK).hom := fun Φ Ψ h => ArithmeticGroupCohomology.Fn.ext fun g => by
  have := congrArg (fun v : ArithmeticGroupCohomology.Fn a (BasicForms S z 0) => (v.val g).1 1 ∅) h
  simpa [eR, pointwiseMap_val, const0] using this
theorem d0_iff (hE0 : ∀ n, n ∈ BasicForms S z 0 → dG S n = 0 → ∀ x x', n x = n x') (v : ArithmeticGroupCohomology.Fn a (BasicForms S z 0)) :
    (basicFormsDifferential₂ i a hs hK hD 0).hom v = 0 ↔ v ∈ Set.range (eR i a hs hK).hom := by
  constructor
  · intro h
    have hc : ∀ g, v.val g = const0 ((v.val g).1 1 ∅) := fun g => const0_eq _ (hE0 _ (v.val g).2
      (congrArg (fun u : ArithmeticGroupCohomology.Fn a (BasicForms S z 1) => (u.val g).1) h))
    refine ⟨(⟨fun g => (v.val g).1 1 ∅, fun q g => ?_⟩ : ArithmeticGroupCohomology.Fn a ℂ), ArithmeticGroupCohomology.Fn.ext (a := a) fun g => (hc g).symm⟩
    show (v.val (g * q)).1 1 ∅ = _
    rw [show v.val (g * q) = _ from v.2 q g]; rfl
  · rintro ⟨φ, rfl⟩
    exact ArithmeticGroupCohomology.Fn.ext (a := a) (N := BasicForms S z 1) fun g => Subtype.ext (const0_closed _)
def cK (g : 𝒢) : L₀.K := ⟨(Quotient.out (QuotientGroup.mk g : 𝒢 ⧸ L₀.K))⁻¹ * g,
  QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk g : 𝒢 ⧸ L₀.K))⟩
theorem quotient_out_mk_mul_level (g : 𝒢) (q : L₀.K) : Quotient.out (QuotientGroup.mk (g * q) : 𝒢 ⧸ L₀.K) =
    Quotient.out (QuotientGroup.mk g : 𝒢 ⧸ L₀.K) ∧ cK (L₀ := L₀) (g * q) = cK g * q := by
  have e : (QuotientGroup.mk (g * q) : 𝒢 ⧸ L₀.K) = QuotientGroup.mk g := QuotientGroup.eq.2 (by simp)
  refine ⟨by rw [e], Subtype.ext ?_⟩
  simp only [cK, Subgroup.coe_mul, e, mul_assoc]
theorem mem_range_dR_of_dR_eq_zero (hE : ∀ k n, n ∈ BasicForms S z (k + 1) → dG S n = 0 → ∃ m ∈ BasicForms S z k, dG S m = n) (k : ℕ)
    (v : ArithmeticGroupCohomology.Fn a (BasicForms S z (k + 1))) (h : (basicFormsDifferential₂ i a hs hK hD (k + 1)).hom v = 0) :
    v ∈ Set.range (basicFormsDifferential₂ i a hs hK hD k).hom := by
  have hc : ∀ g, dG S (v.val g).1 = 0 := fun g => congrArg (fun u : ArithmeticGroupCohomology.Fn a (BasicForms S z (k + 2)) => (u.val g).1) h
  choose β hβ hdβ using fun g => hE k _ (v.val g).2 (hc g)
  let o : 𝒢 → 𝒢 := fun g => Quotient.out (QuotientGroup.mk g : 𝒢 ⧸ L₀.K)
  refine ⟨⟨fun g => (L₀.χ (cK g)).val • (⟨β (o g), hβ (o g)⟩ : BasicForms S z k), fun q g => ?_⟩, ArithmeticGroupCohomology.Fn.ext fun g => ?_⟩
  · show (L₀.χ (cK (g * q))).val • (⟨β (o (g * q)), _⟩ : BasicForms S z k) = (L₀.χ q).val • (L₀.χ (cK g)).val • _
    have e := quotient_out_mk_mul_level (L₀ := L₀) g q
    simp only [o, e.1, e.2, map_mul, Units.val_mul, mul_comm, mul_smul]
  · apply Subtype.ext
    show dG S ((L₀.χ (cK g)).val • β (o g)) = (v.val g).1
    have e : g = o g * (cK (L₀ := L₀) g : 𝒢) := by simp [o, cK]
    have := dG_smul_add (n' := 0) (hβ (o g)).1 (smooth_const_lieGroup 0) (L₀.χ (cK g)).val
    rw [add_zero, groupDifferential_zero, add_zero] at this
    rw [this, hdβ]
    conv_rhs => rw [e, show v.val (o g * _) = _ from v.2 (cK g) (o g)]
    rfl
end BasicFormResolution
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormResolution
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ} {r : ℕ} {z : CentralDirections S r}
theorem smooth_of_eventuallyEq_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : G → V}
    (h : ∀ x₀, ∃ ψ : G → V, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG ψ ∧ φ =ᶠ[𝓝 x₀] ψ) : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG φ := fun x₀ => by
  obtain ⟨ψ, hψ, e⟩ := h x₀
  obtain ⟨F, hF, e'⟩ := hψ x₀
  exact ⟨F, hF, by filter_upwards [e, e'] with y a b using a.trans b⟩
theorem csm {V : Type} [AddCommGroup V] [Module ℂ V] (s : ℝ) (v : V) : (s : ℂ) • v = s • v := by
  rw [← Complex.coe_smul]
variable {k : ℕ} {J : Type}
theorem hasFiniteSupport_weight_smul_of_finite (w : J → G → ℝ) (n : J → BasicForms S z k) (W : Set G) (hW : {j | ∃ x ∈ W, w j x ≠ 0}.Finite) {x : G}
    (hx : x ∈ W) : HasFiniteSupport fun j => ((w j x : ℝ) : ℂ) • (n j).1 x :=
  hW.subset fun j hj => ⟨x, hx, fun e => hj (by simp [e])⟩
theorem finsum_smul_mem_basicForms (w : J → G → ℝ) (n : J → BasicForms S z k) (hw : ∀ j, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG (w j))
    (hwK : ∀ j, ∀ q ∈ S.K, ∀ x, w j (x * q) = w j x) (hwZ : ∀ j l t x, w j (x * S.ex (z.Z l) t) = w j x)
    (hlf : ∀ x₀, ∃ W ∈ 𝓝 x₀, {j | ∃ x ∈ W, w j x ≠ 0}.Finite) :
    (fun x => ∑ᶠ j, ((w j x : ℝ) : ℂ) • (n j).1 x) ∈ BasicForms S z k := by
  have fs : ∀ x, HasFiniteSupport fun j => ((w j x : ℝ) : ℂ) • (n j).1 x := fun x => by
    obtain ⟨W, hW, hf⟩ := hlf x; exact hasFiniteSupport_weight_smul_of_finite w n W hf (mem_of_mem_nhds hW)
  refine ⟨smooth_of_eventuallyEq_smooth (S := S) (φ := fun x => ∑ᶠ j, ((w j x : ℝ) : ℂ) • (n j).1 x) fun x₀ => ?_, fun q hq x => ?_, fun l x => ⟨?_, fun t => ?_⟩, fun x P hP => ?_⟩
  · obtain ⟨W, hW, hf⟩ := hlf x₀
    refine ⟨fun x => ∑ j ∈ hf.toFinset, ((w j x : ℝ) : ℂ) • (n j).1 x, ?_, ?_⟩
    · refine IsLocallySmoothRestriction.sum _ fun j => ?_
      simp only [csm]; exact (hw j).smul (n j).2.1
    · filter_upwards [hW] with x hx
      exact finsum_eq_sum_of_support_subset_of_finite _
        (fun j hj => (⟨x, hx, fun e => hj (by simp [e])⟩ : ∃ x ∈ W, w j x ≠ 0)) hf
  · beta_reduce
    have e := (Matrix.mulVecLin (complexify₂ (Lam (S.adp q)))).toAddMonoidHom.map_finsum (fs (x * q))
    simp only [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply] at e
    rw [e]; refine finsum_congr fun j => ?_
    simp [Matrix.mulVec_smul, hwK j q hq x, (n j).2.2.1 q hq x]
  · beta_reduce
    have e := (Matrix.mulVecLin (contr (z.z l))).toAddMonoidHom.map_finsum (fs x)
    simp only [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply] at e
    rw [e]; simp [Matrix.mulVec_smul, ((n _).2.2.2.1 l x).1]
  · beta_reduce; exact finsum_congr fun j => by simp [hwZ, ((n j).2.2.2.1 l x).2 t]
  · beta_reduce
    have e := (Pi.evalAddMonoidHom (fun _ : Finset ι => ℂ) P).map_finsum (fs x)
    simp only [Pi.evalAddMonoidHom_apply] at e
    rw [e]; simp [(n _).2.2.2.2 x P hP]
end BasicFormResolution
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormResolution
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {Γ : Subgroup (G × Gf)} {r : ℕ}
  {z : CentralDirections S r} {Γ₀ 𝒢 : Type} [Group Γ₀] [Group 𝒢] {i : Γ₀ →* 𝒢} {p : Gf →* 𝒢} {π : Γ →* Γ₀}
  {L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢}
theorem kernelActsTriviallyOnBasicForms_of_quot (hq : Quot Γ z i p π L₀) (hA : ∀ q ∈ S.K, q ∈ Subgroup.center G → S.adp q = 1) : KernelActsTriviallyOnBasicForms S z π :=
  fun γ h => by
  obtain ⟨s, hs, q, hqK, e, hc⟩ := hq.ker γ h
  refine ⟨e ▸ mul_mem (centralSubgroup_le_center hs) hc, fun k n x => ?_⟩
  rw [e, ← mul_assoc, basicForms_mul_of_adp_eq_one n.2 hqK (hA q hqK hc), basicForms_mul_centralSubgroup n.2 hs]
variable {f : G × Gf → ℝ} (hfK : ∀ q ∈ S.K, ∀ x : G × Gf, f (x.1 * q, x.2) = f x)
  (hfZ : ∀ j t, ∀ x : G × Gf, f (x.1 * S.ex (z.Z j) t, x.2) = f x)
  (hfU : ∀ u, p u ∈ L₀.K → ∀ x : G × Gf, f (x.1, x.2 * u) = f x)
include hfZ in
theorem apply_mul_central_eq {s : G} (hs : s ∈ z.CentralFlowSubgroup) (x : G × Gf) : f (x.1 * s, x.2) = f x := by
  induction hs using Subgroup.closure_induction generalizing x with
  | mem a ha => obtain ⟨j, t, rfl⟩ := ha; exact hfZ j t x
  | one => simp
  | mul a b _ _ iha ihb => rw [← mul_assoc]; exact (ihb (x.1 * a, x.2)).trans (iha x)
  | inv a _ iha => have := iha (x.1 * a⁻¹, x.2); simp only [inv_mul_cancel_right] at this; exact this.symm
include hfK hfZ hfU in
theorem invariant_of_mem_ker (hq : Quot Γ z i p π L₀) (δ : Γ) (h : π δ = 1) (w : G × Gf) : f ((δ : G × Gf)⁻¹ * w) = f w := by
  obtain ⟨s, hs, q, hqK, e, hc⟩ := hq.ker δ h
  have hp : p (δ : G × Gf).2 = 1 := by rw [← hq.cmp δ, h, map_one]
  have c1 : (δ : G × Gf).1 ∈ Subgroup.center G := e ▸ mul_mem (centralSubgroup_le_center hs) hc
  have c2 : (δ : G × Gf).2 ∈ Subgroup.center Gf := hq.kerLeCenter (MonoidHom.mem_ker.2 hp)
  have ew : (δ : G × Gf)⁻¹ * w = (w.1 * (δ : G × Gf).1⁻¹, w.2 * (δ : G × Gf).2⁻¹) := by
    ext
    · exact (Subgroup.mem_center_iff.1 (inv_mem c1) w.1).symm
    · exact (Subgroup.mem_center_iff.1 (inv_mem c2) w.2).symm
  have s1 : f (w.1 * (δ : G × Gf).1⁻¹, w.2 * (δ : G × Gf).2⁻¹) = f (w.1 * (δ : G × Gf).1⁻¹, w.2) :=
    hfU _ (by rw [map_inv, hp, inv_one]; exact L₀.K.one_mem) (w.1 * _, w.2)
  have s2 : f (w.1 * (δ : G × Gf).1⁻¹, w.2) = f w := by
    rw [e, mul_inv_rev, ← mul_assoc]
    have h1 := apply_mul_central_eq hfZ (inv_mem hs) (w.1 * q⁻¹, w.2)
    have h2 := hfK q⁻¹ (inv_mem hqK) w
    exact h1.trans h2
  rw [ew, s1, s2]
include hfK hfZ hfU in
theorem wf (hq : Quot Γ z i p π L₀) (γ γ' : Γ) (h : π γ = π γ') (x : G) (y y' : Gf) (hy : p y = p y') :
    f ((γ : G × Gf)⁻¹ * (x, y)) = f ((γ' : G × Gf)⁻¹ * (x, y')) := by
  have hδ : π (γ⁻¹ * γ') = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  have e : (γ' : G × Gf) = γ * ((γ⁻¹ * γ' : Γ) : G × Gf) := by simp
  rw [e, mul_inv_rev, mul_assoc, invariant_of_mem_ker hfK hfZ hfU hq _ hδ]
  have hu : p (y⁻¹ * y') ∈ L₀.K := by rw [map_mul, map_inv, hy, inv_mul_cancel]; exact L₀.K.one_mem
  rw [← hfU _ hu ((γ : G × Gf)⁻¹ * (x, y))]
  congr 1; ext <;> simp [mul_assoc]
end BasicFormResolution
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormResolution
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {Γ : Subgroup (G × Gf)} {r : ℕ}
  {z : CentralDirections S r} {Γ₀ 𝒢 T : Type} [Group Γ₀] [Group 𝒢] [CommRing T] [Algebra ℂ T] {i : Γ₀ →* 𝒢} {p : Gf →* 𝒢}
  {π : Γ →* Γ₀} {L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢} (hs : Function.Surjective π) (hps : Function.Surjective p) (f : G × Gf → ℝ)
def wt (γ₀ : Γ₀) (x : G) (g : 𝒢) : ℝ := f (((surjInv hs γ₀ : Γ) : G × Gf)⁻¹ * (x, surjInv hps g))
variable {f} (hfS : ∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)) (hfK : ∀ q ∈ S.K, ∀ x : G × Gf, f (x.1 * q, x.2) = f x)
  (hfZ : ∀ j t, ∀ x : G × Gf, f (x.1 * S.ex (z.Z j) t, x.2) = f x)
  (hfU : ∀ u, p u ∈ L₀.K → ∀ x : G × Gf, f (x.1, x.2 * u) = f x)
  (hLF : ∀ x : G × Gf, ∃ W ∈ 𝓝 x.1, {γ₀ : Γ₀ | ∃ γ : Γ, π γ = γ₀ ∧ ∃ w ∈ W, f ((γ : G × Gf)⁻¹ * (w, x.2)) ≠ 0}.Finite)
include hfS in
theorem smooth_partitionWeight (γ₀ : Γ₀) (g : 𝒢) : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => wt hs hps f γ₀ x g :=
  (hfS ((((surjInv hs γ₀ : Γ) : G × Gf)⁻¹).2 * surjInv hps g)).shL (((surjInv hs γ₀ : Γ) : G × Gf)⁻¹).1
include hfK in
theorem wt_K (γ₀ : Γ₀) (g : 𝒢) (q) (hq : q ∈ S.K) (x : G) : wt hs hps f γ₀ (x * q) g = wt hs hps f γ₀ x g := by
  unfold wt; rw [← hfK q hq (((surjInv hs γ₀ : Γ) : G × Gf)⁻¹ * (x, surjInv hps g))]; congr 1; ext <;> simp [mul_assoc]
include hfZ in
theorem wt_Z (γ₀ : Γ₀) (g : 𝒢) (l t) (x : G) :
    wt hs hps f γ₀ (x * S.ex (z.Z l) t) g = wt hs hps f γ₀ x g := by
  unfold wt; rw [← hfZ l t (((surjInv hs γ₀ : Γ) : G × Gf)⁻¹ * (x, surjInv hps g))]; congr 1; ext <;> simp [mul_assoc]
include hfU in
theorem wt_U (γ₀ : Γ₀) (g : 𝒢) (q : L₀.K) (x : G) : wt hs hps f γ₀ x (g * q) = wt hs hps f γ₀ x g := by
  unfold wt
  have hu : p ((surjInv hps g)⁻¹ * surjInv hps (g * q)) ∈ L₀.K := by
    rw [map_mul, map_inv, surjInv_eq hps, surjInv_eq hps, inv_mul_cancel_left]; exact q.2
  rw [← hfU _ hu (((surjInv hs γ₀ : Γ) : G × Gf)⁻¹ * (x, surjInv hps g))]; congr 1; ext <;> simp [mul_assoc]
include hLF in
theorem partitionWeight_locallyFinite (g : 𝒢) (x₀ : G) : ∃ W ∈ 𝓝 x₀, {γ₀ | ∃ x ∈ W, wt hs hps f γ₀ x g ≠ 0}.Finite := by
  obtain ⟨W, hW, hf⟩ := hLF (x₀, surjInv hps g)
  exact ⟨W, hW, hf.subset fun γ₀ ⟨x, hx, h⟩ => ⟨_, surjInv_eq hs γ₀, x, hx, h⟩⟩
end BasicFormResolution
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormResolution
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {Γ : Subgroup (G × Gf)} {r : ℕ}
  {z : CentralDirections S r} {Γ₀ 𝒢 T : Type} [Group Γ₀] [Group 𝒢] [CommRing T] [Algebra ℂ T] {i : Γ₀ →* 𝒢} {p : Gf →* 𝒢}
  {π : Γ →* Γ₀} {L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢} (hs : Function.Surjective π) (hps : Function.Surjective p) {f : G × Gf → ℝ}
  (hfS : ∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)) (hfK : ∀ q ∈ S.K, ∀ x : G × Gf, f (x.1 * q, x.2) = f x)
  (hfZ : ∀ j t, ∀ x : G × Gf, f (x.1 * S.ex (z.Z j) t, x.2) = f x)
  (hfU : ∀ u, p u ∈ L₀.K → ∀ x : G × Gf, f (x.1, x.2 * u) = f x)
  (hLF : ∀ x : G × Gf, ∃ W ∈ 𝓝 x.1, {γ₀ : Γ₀ | ∃ γ : Γ, π γ = γ₀ ∧ ∃ w ∈ W, f ((γ : G × Gf)⁻¹ * (w, x.2)) ≠ 0}.Finite)
  (a : L₀.Act T) {k : ℕ}
include hfK hfZ hfU in
theorem wt_mul (hq : Quot Γ z i p π L₀) (γ₀ δ : Γ₀) (x : G) (g : 𝒢) :
    wt hs hps f (γ₀ * δ) x g = wt hs hps f δ ((lift hs γ₀)⁻¹ * x) ((i γ₀)⁻¹ * g) := by
  unfold wt lift
  rw [wf hfK hfZ hfU hq (surjInv hs (γ₀ * δ)) (surjInv hs γ₀ * surjInv hs δ) (by simp [surjInv_eq hs]) x _ _ rfl]
  have hy : p ((((surjInv hs γ₀ : Γ) : G × Gf).2)⁻¹ * surjInv hps g) = p (surjInv hps ((i γ₀)⁻¹ * g)) := by
    rw [map_mul, map_inv, surjInv_eq hps, surjInv_eq hps, ← hq.cmp, surjInv_eq hs]
  rw [← wf hfK hfZ hfU hq (surjInv hs δ) (surjInv hs δ) rfl _ _ _ hy]
  congr 1; ext <;> simp [mul_assoc]
include hfS hfK hfZ hLF in
theorem auxElement_mem (F : Γ₀ → ArithmeticGroupCohomology.Fn a (BasicForms S z k)) (g : 𝒢) :
    (fun x => ∑ᶠ γ₀, ((wt hs hps f γ₀ x g : ℝ) : ℂ) • ((F γ₀).val g).1 x) ∈ BasicForms S z k :=
  finsum_smul_mem_basicForms (fun γ₀ x => wt hs hps f γ₀ x g) (fun γ₀ => (F γ₀).val g) (fun γ₀ => smooth_partitionWeight hs hps hfS γ₀ g)
    (fun γ₀ q hq x => wt_K hs hps hfK γ₀ g q hq x) (fun γ₀ l t x => wt_Z hs hps hfZ γ₀ g l t x) (partitionWeight_locallyFinite hs hps hLF g)
include hLF in
theorem wt_fs (F : Γ₀ → ArithmeticGroupCohomology.Fn a (BasicForms S z k)) (g : 𝒢) (x : G) :
    HasFiniteSupport fun γ₀ => ((wt hs hps f γ₀ x g : ℝ) : ℂ) • ((F γ₀).val g).1 x := by
  obtain ⟨W, hW, hf⟩ := partitionWeight_locallyFinite hs hps hLF g x
  exact hasFiniteSupport_weight_smul_of_finite _ (fun γ₀ => (F γ₀).val g) W hf (mem_of_mem_nhds hW)
include hfS hfK hfZ hfU hLF in
def sg : (Γ₀ → ArithmeticGroupCohomology.Fn a (BasicForms S z k)) →+ ArithmeticGroupCohomology.Fn a (BasicForms S z k) where
  toFun F := ⟨fun g => ⟨_, auxElement_mem hs hps hfS hfK hfZ hLF a F g⟩, fun q g => Subtype.ext (funext fun x => by
    show ∑ᶠ γ₀, ((wt hs hps f γ₀ x (g * q) : ℝ) : ℂ) • ((F γ₀).val (g * q)).1 x =
      (L₀.χ q).val • ∑ᶠ γ₀, ((wt hs hps f γ₀ x g : ℝ) : ℂ) • ((F γ₀).val g).1 x
    rw [smul_finsum' _ (wt_fs hs hps hLF a F g x)]
    refine finsum_congr fun γ₀ => ?_
    rw [wt_U hs hps hfU, show (F γ₀).val (g * q) = _ from (F γ₀).2 q g]
    show _ • ((L₀.χ q).val • ((F γ₀).val g).1 x) = _
    rw [smul_comm])⟩
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => Subtype.ext (funext fun x => by
    show ∑ᶠ γ₀, ((wt hs hps f γ₀ x g : ℝ) : ℂ) • (0 : Finset ι → ℂ) = 0; simp)
  map_add' F F' := ArithmeticGroupCohomology.Fn.ext fun g => Subtype.ext (funext fun x => by
    show ∑ᶠ γ₀, ((wt hs hps f γ₀ x g : ℝ) : ℂ) • (((F γ₀).val g).1 x + ((F' γ₀).val g).1 x) = _ + _
    simp only [smul_add]
    exact finsum_add_distrib (wt_fs hs hps hLF a F g x) (wt_fs hs hps hLF a F' g x))
end BasicFormResolution
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormResolution
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {Γ : Subgroup (G × Gf)} {r : ℕ}
  {z : CentralDirections S r} {Γ₀ 𝒢 T : Type} [Group Γ₀] [Group 𝒢] [CommRing T] [Algebra ℂ T] {i : Γ₀ →* 𝒢} {p : Gf →* 𝒢}
  {π : Γ →* Γ₀} {L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢} (hs : Function.Surjective π) (hps : Function.Surjective p) {f : G × Gf → ℝ}
  (hfS : ∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)) (hfK : ∀ q ∈ S.K, ∀ x : G × Gf, f (x.1 * q, x.2) = f x)
  (hfZ : ∀ j t, ∀ x : G × Gf, f (x.1 * S.ex (z.Z j) t, x.2) = f x)
  (hfU : ∀ u, p u ∈ L₀.K → ∀ x : G × Gf, f (x.1, x.2 * u) = f x)
  (hLF : ∀ x : G × Gf, ∃ W ∈ 𝓝 x.1, {γ₀ : Γ₀ | ∃ γ : Γ, π γ = γ₀ ∧ ∃ w ∈ W, f ((γ : G × Gf)⁻¹ * (w, x.2)) ≠ 0}.Finite)
  (a : L₀.Act T) {k : ℕ}
theorem sg_equivariant (hq : Quot Γ z i p π L₀) (hK : KernelActsTriviallyOnBasicForms S z π) (F : Γ₀ → ArithmeticGroupCohomology.Fn a (BasicForms S z k)) (γ₀ : Γ₀) :
    sg hs hps hfS hfK hfZ hfU hLF a (fun γ => rho i a hs hK k γ₀ (F (γ₀⁻¹ * γ))) =
      rho i a hs hK k γ₀ (sg hs hps hfS hfK hfZ hfU hLF a F) :=
  ArithmeticGroupCohomology.Fn.ext fun g => Subtype.ext (funext fun x => by
    show ∑ᶠ γ, ((wt hs hps f γ x g : ℝ) : ℂ) • (((rho i a hs hK k γ₀ (F (γ₀⁻¹ * γ))).val g).1 x) =
      ∑ᶠ δ, ((wt hs hps f δ ((lift hs γ₀)⁻¹ * x) ((i γ₀)⁻¹ * g) : ℝ) : ℂ) •
        ((F δ).val ((i γ₀)⁻¹ * g)).1 ((lift hs γ₀)⁻¹ * x)
    rw [← finsum_comp_equiv (Equiv.mulLeft γ₀)]
    refine finsum_congr fun δ => ?_
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
    rw [wt_mul hs hps hfK hfZ hfU hq]; rfl)
theorem weightedSum_const_basicForms (hsum : ∀ σ : Γ₀ → Γ, (∀ γ₀, π (σ γ₀) = γ₀) → ∀ x, ∑ᶠ γ₀, f ((σ γ₀ : G × Gf)⁻¹ * x) = 1)
    (v : ArithmeticGroupCohomology.Fn a (BasicForms S z k)) : sg hs hps hfS hfK hfZ hfU hLF a (fun _ => v) = v :=
  ArithmeticGroupCohomology.Fn.ext fun g => Subtype.ext (funext fun x => by
    show ∑ᶠ γ₀, ((wt hs hps f γ₀ x g : ℝ) : ℂ) • (v.val g).1 x = (v.val g).1 x
    obtain ⟨W, hW, hf⟩ := partitionWeight_locallyFinite hs hps hLF g x
    have fs : HasFiniteSupport fun γ₀ => wt hs hps f γ₀ x g := hf.subset fun γ₀ h => ⟨x, mem_of_mem_nhds hW, h⟩
    have fs' : HasFiniteSupport fun γ₀ => ((wt hs hps f γ₀ x g : ℝ) : ℂ) :=
      fs.subset fun γ₀ h e => h (by simp [show wt hs hps f γ₀ x g = 0 from e])
    rw [← finsum_smul' fs']
    have e2 : ∑ᶠ γ₀, ((wt hs hps f γ₀ x g : ℝ) : ℂ) = ((∑ᶠ γ₀, wt hs hps f γ₀ x g : ℝ) : ℂ) := by
      have := (Complex.ofRealHom.toAddMonoidHom).map_finsum fs; simpa using this.symm
    have e3 : ∑ᶠ γ₀, wt hs hps f γ₀ x g = 1 := hsum (surjInv hs) (surjInv_eq hs) (x, surjInv hps g)
    rw [e2, e3]; simp)
include hps hfS hfK hfZ hfU hLF in
theorem acyc (hAcy : RetractAcyclic) (hq : Quot Γ z i p π L₀) (hK : KernelActsTriviallyOnBasicForms S z π)
    (hsum : ∀ σ : Γ₀ → Γ, (∀ γ₀, π (σ γ₀) = γ₀) → ∀ x, ∑ᶠ γ₀, f ((σ γ₀ : G × Gf)⁻¹ * x) = 1) (k : ℕ) :
    Acyc (BasicFormsRep i a hs hK k) :=
  hAcy T Γ₀ (BasicFormsRep i a hs hK k) (sg hs hps hfS hfK hfZ hfU hLF a) (fun F γ₀ => sg_equivariant hs hps hfS hfK hfZ hfU hLF a hq hK F γ₀)
    (fun v => weightedSum_const_basicForms hs hps hfS hfK hfZ hfU hLF a hsum v)
end BasicFormResolution
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormResolution
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {Γ : Subgroup (G × Gf)} {r : ℕ}
  {z : CentralDirections S r} {Γ₀ 𝒢 T : Type} [Group Γ₀] [Group 𝒢] [CommRing T] [Algebra ℂ T] (i : Γ₀ →* 𝒢) {p : Gf →* 𝒢}
  {π : Γ →* Γ₀} {L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢} (a : L₀.Act T) (hs : Function.Surjective π) (hps : Function.Surjective p)
  (hK : KernelActsTriviallyOnBasicForms S z π) {k : ℕ}
theorem form_eq_of_proj_eq {c : Frm G Gf ι} (hc : IsEquivariantForm₃ S Γ (pullLev p L₀) c) (x : G) (y y' : Gf) (h : p y = p y') :
    c (x, y) = c (x, y') := by
  have hu : y⁻¹ * y' ∈ (pullLev p L₀).K := by
    show p (y⁻¹ * y') ∈ L₀.K; rw [map_mul, map_inv, h, inv_mul_cancel]; exact L₀.K.one_mem
  have e := hc.lev ⟨_, hu⟩ (x, y)
  have e1 : (pullLev p L₀).χ ⟨_, hu⟩ = 1 := by
    show L₀.χ ⟨p (y⁻¹ * y'), _⟩ = 1
    rw [show (⟨p (y⁻¹ * y'), hu⟩ : L₀.K) = 1 from Subtype.ext (by simp [h]), map_one]
  simp only [e1, Units.val_one, one_smul, mul_inv_cancel_left] at e
  exact e.symm
theorem form_mul_eq_smul_of_proj_eq {c : Frm G Gf ι} (hc : IsEquivariantForm₃ S Γ (pullLev p L₀) c) (x : G) (y u : Gf) (q : L₀.K) (h : p u = q) :
    c (x, y * u) = (L₀.χ q).val • c (x, y) := by
  have hu : u ∈ (pullLev p L₀).K := by show p u ∈ L₀.K; rw [h]; exact q.2
  have e := hc.lev ⟨_, hu⟩ (x, y)
  have e1 : (pullLev p L₀).χ ⟨_, hu⟩ = L₀.χ q := by
    show L₀.χ ⟨p u, _⟩ = _; exact congrArg _ (Subtype.ext h)
  rw [e1] at e; exact e
def mkF (c : Frm G Gf ι) (hc : Form S Γ (pullLev p L₀) c ∧ z.Bas c ∧ HasDegree₂ k c) : ArithmeticGroupCohomology.Fn a (BasicForms S z k) :=
  ⟨fun g => ⟨fun x => c (x, surjInv hps g), hc.1.2 _, fun q hq x => hc.1.1.eqK q hq (x, _),
    fun j x => ⟨(hc.2.1 j (x, _)).1, fun t => (hc.2.1 j (x, _)).2 t⟩, fun x P h => hc.2.2 (x, _) P h⟩,
    fun q g => Subtype.ext (funext fun x => by
      show c (x, surjInv hps (g * q)) = (L₀.χ q).val • c (x, surjInv hps g)
      rw [← form_mul_eq_smul_of_proj_eq hc.1.1 x (surjInv hps g) ((surjInv hps g)⁻¹ * surjInv hps (g * q)) q
        (by rw [map_mul, map_inv, surjInv_eq hps, surjInv_eq hps, inv_mul_cancel_left]), mul_inv_cancel_left])⟩
def formOf (v : ArithmeticGroupCohomology.Fn a (BasicForms S z k)) : Frm G Gf ι := fun x => (v.val (p x.2)).1 x.1
theorem formOf_mk (c : Frm G Gf ι) (hc : Form S Γ (pullLev p L₀) c ∧ z.Bas c ∧ HasDegree₂ k c) :
    formOf a (p := p) (mkF a hps c hc) = c := funext fun x =>
  (form_eq_of_proj_eq hc.1.1 x.1 _ _ (surjInv_eq hps _)).trans rfl
theorem mk_formOf (v : ArithmeticGroupCohomology.Fn a (BasicForms S z k)) (hc : Form S Γ (pullLev p L₀) (formOf a (p := p) v) ∧ z.Bas (formOf a v) ∧
    HasDegree₂ k (formOf a v)) : mkF a hps _ hc = v := ArithmeticGroupCohomology.Fn.ext fun g => Subtype.ext (funext fun x => by
  show (v.val (p (surjInv hps g))).1 x = (v.val g).1 x; rw [surjInv_eq hps])
theorem dExt_formOf (hD : ∀ k n, n ∈ BasicForms S z k → dG S n ∈ BasicForms S z (k + 1)) (v : ArithmeticGroupCohomology.Fn a (BasicForms S z k)) :
    dExt S (formOf a (p := p) v) = formOf a (p := p) ((basicFormsDifferential₂ i a hs hK hD k).hom v) := rfl
end BasicFormResolution
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormResolution
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {Γ : Subgroup (G × Gf)} {r : ℕ}
  {z : CentralDirections S r} {Γ₀ 𝒢 T : Type} [Group Γ₀] [Group 𝒢] [CommRing T] [Algebra ℂ T] (i : Γ₀ →* 𝒢) {p : Gf →* 𝒢}
  {π : Γ →* Γ₀} {L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢} (a : L₀.Act T) (hs : Function.Surjective π) (hps : Function.Surjective p)
  (hK : KernelActsTriviallyOnBasicForms S z π) {k : ℕ}
def evN (x : G) : BasicForms S z k →ₗ[ℂ] (Finset ι → ℂ) where
  toFun n := n.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem mk_inv (hq : Quot Γ z i p π L₀) (c : Frm G Gf ι) (hc : Form S Γ (pullLev p L₀) c ∧ z.Bas c ∧ HasDegree₂ k c)
    (γ₀ : Γ₀) : rho i a hs hK k γ₀ (mkF a hps c hc) = mkF a hps c hc :=
  ArithmeticGroupCohomology.Fn.ext fun g => Subtype.ext (funext fun x => by
    show c ((((surjInv hs γ₀ : Γ) : G × Gf).1)⁻¹ * x, surjInv hps ((i γ₀)⁻¹ * g)) = c (x, surjInv hps g)
    rw [← hc.1.1.inv _ (inv_mem (surjInv hs γ₀).2) (x, surjInv hps g)]
    show _ = c ((((surjInv hs γ₀ : Γ) : G × Gf)⁻¹).1 * x, (((surjInv hs γ₀ : Γ) : G × Gf)⁻¹).2 * surjInv hps g)
    simp only [Prod.fst_inv, Prod.snd_inv]
    exact form_eq_of_proj_eq hc.1.1 _ _ _ (by rw [surjInv_eq hps, map_mul, map_inv, surjInv_eq hps, ← hq.cmp, surjInv_eq hs]))
theorem formOf_form (hq : Quot Γ z i p π L₀) (v : ArithmeticGroupCohomology.Fn a (BasicForms S z k)) (hv : ∀ γ₀, rho i a hs hK k γ₀ v = v) :
    Form S Γ (pullLev p L₀) (formOf a (p := p) v) ∧ z.Bas (formOf a (p := p) v) ∧ HasDegree₂ k (formOf a (p := p) v) := by
  refine ⟨⟨⟨fun q hq x => (v.val _).2.2.1 q hq x.1, fun γ hγ x => ?_, fun u x => ?_⟩, fun y => (v.val (p y)).2.1⟩,
    fun j x => ⟨((v.val _).2.2.2.1 j x.1).1, fun t => ((v.val _).2.2.2.1 j x.1).2 t⟩, fun x P h => (v.val _).2.2.2.2 x.1 P h⟩
  · let γ' : Γ := ⟨γ, hγ⟩
    have e := congrArg (fun w : ArithmeticGroupCohomology.Fn a (BasicForms S z k) => (w.val (p (γ * x).2)).1 (γ * x).1) (hv (π γ'))
    show (v.val (p (γ * x).2)).1 (γ * x).1 = (v.val (p x.2)).1 x.1
    rw [← e]
    show (v.val ((i (π γ'))⁻¹ * p (γ * x).2)).1 ((lift hs (π γ'))⁻¹ * (γ * x).1) = _
    have h1 : (i (π γ'))⁻¹ * p (γ * x).2 = p x.2 := by
      rw [hq.cmp γ', Prod.snd_mul, map_mul, inv_mul_cancel_left]
    have hδ : π ((surjInv hs (π γ'))⁻¹ * γ') = 1 := by rw [map_mul, map_inv, surjInv_eq hs, inv_mul_cancel]
    have h2 : (lift hs (π γ'))⁻¹ * (γ * x).1 = (((surjInv hs (π γ'))⁻¹ * γ' : Γ) : G × Gf).1 * x.1 := by
      simp [lift, γ', mul_assoc]
    rw [h1, h2, ← Subgroup.mem_center_iff.1 (hK _ hδ).1 x.1, (hK _ hδ).2 k (v.val (p x.2)) x.1]
  · show (v.val (p (x.2 * u))).1 x.1 = ((pullLev p L₀).χ u : ℂ) • (v.val (p x.2)).1 x.1
    rw [map_mul, show v.val (p x.2 * p u) = _ from v.2 ⟨p u, u.2⟩ (p x.2)]; rfl
theorem mk_lin (c c' : Frm G Gf ι) (hc : Form S Γ (pullLev p L₀) c ∧ z.Bas c ∧ HasDegree₂ k c)
    (hc' : Form S Γ (pullLev p L₀) c' ∧ z.Bas c' ∧ HasDegree₂ k c') (s : ℂ)
    (h : Form S Γ (pullLev p L₀) (s • c + c') ∧ z.Bas (s • c + c') ∧ HasDegree₂ k (s • c + c')) :
    mkF a hps (s • c + c') h = s • mkF a hps c hc + mkF a hps c' hc' := ArithmeticGroupCohomology.Fn.ext fun g => Subtype.ext (funext fun x => rfl)
theorem heckeAction_eq_formOf (c : Frm G Gf ι) (hc : Form S Γ (pullLev p L₀) c ∧ z.Bas c ∧ HasDegree₂ k c) (t : T)
    (t' : MonoidAlgebra ℂ Gf) (ht : MonoidAlgebra.mapDomain p t' = a.op t) :
    heckeAction₂ t' c = formOf a (p := p) (t • mkF a hps c hc) := funext fun x => by
  show ArithmeticGroupCohomology.transl _ t' (fun y => c (x.1, y)) x.2 = ((t • mkF a hps c hc).val (p x.2)).1 x.1
  have e : (fun y => c (x.1, y)) = fun y => (evN x.1) ((mkF a hps c hc).val (p y)) :=
    funext fun y => form_eq_of_proj_eq hc.1.1 x.1 _ _ (surjInv_eq hps _).symm
  rw [e, transl_comp p t' (fun g => evN x.1 ((mkF a hps c hc).val g)) x.2, ht, transl_lin]; rfl
end BasicFormResolution
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormResolution
section prj
variable {ι : Type} [Fintype ι] [LinearOrder ι]
def prj (k : ℕ) (v : Finset ι → ℂ) : Finset ι → ℂ := fun P => if P.card = k then v P else 0
theorem eps_prj (i : ι) (k : ℕ) (v : Finset ι → ℂ) : eps ℂ i *ᵥ prj k v = prj (k + 1) (eps ℂ i *ᵥ v) := by
  funext P
  simp only [Matrix.mulVec, dotProduct, prj]
  split_ifs with hP
  · refine Finset.sum_congr rfl fun Q _ => ?_
    by_cases h : i ∉ Q ∧ P = insert i Q
    · have : Q.card = k := by rw [h.2, Finset.card_insert_of_notMem h.1] at hP; omega
      simp [this]
    · simp [eps, h]
  · refine Finset.sum_eq_zero fun Q _ => ?_
    by_cases h : i ∉ Q ∧ P = insert i Q
    · have : Q.card ≠ k := by rw [h.2, Finset.card_insert_of_notMem h.1] at hP; omega
      simp [this]
    · simp [eps, h]
theorem eps_transpose_mulVec_degreeProjection (i : ι) (k : ℕ) (v : Finset ι → ℂ) :
    (eps ℂ i)ᵀ *ᵥ prj k v = fun P => if P.card + 1 = k then ((eps ℂ i)ᵀ *ᵥ v) P else 0 := by
  funext P
  simp only [Matrix.mulVec, dotProduct, prj, Matrix.transpose_apply]
  split_ifs with hP
  · refine Finset.sum_congr rfl fun Q _ => ?_
    by_cases h : i ∉ P ∧ Q = insert i P
    · have : Q.card = k := by rw [h.2, Finset.card_insert_of_notMem h.1]; omega
      simp [this]
    · simp [eps, h]
  · refine Finset.sum_eq_zero fun Q _ => ?_
    by_cases h : i ∉ P ∧ Q = insert i P
    · have : Q.card ≠ k := by rw [h.2, Finset.card_insert_of_notMem h.1]; omega
      simp [this]
    · simp [eps, h]
theorem contr_prj (v : ι → ℝ) (k : ℕ) (w : Finset ι → ℂ) :
    contr v *ᵥ prj k w = fun P => if P.card + 1 = k then (contr v *ᵥ w) P else 0 := by
  simp only [contr, Matrix.sum_mulVec, Matrix.smul_mulVec, eps_transpose_mulVec_degreeProjection]
  funext P; simp only [Finset.sum_apply, Pi.smul_apply]; split_ifs <;> simp
theorem eps_empty (i : ι) (v : Finset ι → ℂ) : (eps ℂ i *ᵥ v) ∅ = 0 := by
  simp [Matrix.mulVec, dotProduct, eps, (Finset.insert_ne_empty _ _).symm]
end prj
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] {S : Sym G A ι κ}
theorem dExt_prj {β : Frm G Gf ι} (hβ : IsSmoothForm₂ S β) (k : ℕ) :
    dExt S (fun x => prj k (β x)) = fun x => prj (k + 1) (dExt S β x) := funext fun x => by
  have hd : ∀ i, deriv (fun t => prj k (β (x.1 * S.ex (S.Y i) t, x.2))) 0 =
      prj k (deriv (fun t => β (x.1 * S.ex (S.Y i) t, x.2)) 0) := fun i => by
    have h := (hβ x.2).hR (S.Y i) x.1
    have h' : HasDerivAt (fun t => prj k (β (x.1 * S.ex (S.Y i) t, x.2)))
        (prj k (UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) (fun y => β (y, x.2)) x.1)) 0 := by
      refine hasDerivAt_pi.2 fun P => ?_
      unfold prj; split_ifs
      · exact hasDerivAt_pi.1 h P
      · exact hasDerivAt_const _ _
    rw [h'.deriv, h.deriv]
  simp only [dExt, dRight, hd, eps_prj]
  funext P; simp only [prj, Finset.sum_apply]; split_ifs <;> simp
theorem dExt_empty (β : Frm G Gf ι) (x : G × Gf) : dExt S β x ∅ = 0 := by
  simp [dExt, Finset.sum_apply, eps_empty]
end BasicFormResolution
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormResolution
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] {S : Sym G A ι κ} {r : ℕ} {z : CentralDirections S r}
theorem bas_lin {c c' : Frm G Gf ι} (h : z.Bas c) (h' : z.Bas c') (s : ℂ) : z.Bas (s • c + c') := fun j x =>
  ⟨by simp [Matrix.mulVec_add, Matrix.mulVec_smul, (h j x).1, (h' j x).1], fun t => by
    simp [(h j x).2 t, (h' j x).2 t]⟩
theorem phiModuleDegree_lin {k : ℕ} {c c' : Frm G Gf ι} (h : HasDegree₂ k c) (h' : HasDegree₂ k c') (s : ℂ) : HasDegree₂ k (s • c + c') :=
  fun x P hP => by simp [h x P hP, h' x P hP]
theorem bas_zero : z.Bas (0 : Frm G Gf ι) := fun j x => ⟨by simp, fun t => rfl⟩
theorem dExt_zero : dExt S (0 : Frm G Gf ι) = 0 := funext fun x => by simp [dExt, dRight]
theorem bas_prj {β : Frm G Gf ι} (h : z.Bas β) (k : ℕ) : z.Bas fun x => prj k (β x) := fun j x =>
  ⟨by rw [contr_prj, (h j x).1]; funext P; simp, fun t => by simp only [(h j x).2 t]⟩
theorem phiModuleDegree_prj (β : Frm G Gf ι) (k : ℕ) : HasDegree₂ k fun x => prj k (β x) := fun x P hP => by simp [prj, hP]
theorem prj_phiModuleDegree {k : ℕ} {c : Frm G Gf ι} (h : HasDegree₂ k c) (x : G × Gf) : prj k (c x) = c x := funext fun P => by
  unfold prj; split_ifs with hP
  · rfl
  · exact (h x P hP).symm
theorem eq_zero_of_hasDegree_zero_of_exact {β c : Frm G Gf ι} (h : HasDegree₂ 0 c) (e : dExt S β = c) : c = 0 := funext fun x => funext fun P => by
  by_cases hP : P = ∅
  · subst hP; rw [← e]; exact dExt_empty β x
  · exact h x P (by simpa [Finset.card_eq_zero] using hP)
end BasicFormResolution
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormResolution
theorem deRh_of_invariantPartitionOfUnity (hAdC : AdC) (hDG : BasicFormsDifferential) (hExG : ExG) (hInvariantPartitionOfUnity : InvariantPartitionOfUnity) : DeRhamIsomorphism₂ := by
  intro hCalc hPoincareLemmaSymmetricSpace hRes hAcy G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hLG hStar Γ r z Γ₀ 𝒢 T _ _ _ _ i p π L₀ a hq k
  have hA := hAdC G A ι κ Gf S hLG
  have hD : ∀ k n, n ∈ BasicForms S z k → dG S n ∈ BasicForms S z (k + 1) := fun k n hn => (hDG hCalc G A ι κ Gf S hLG r z k n hn).1
  have hDD : ∀ k n, n ∈ BasicForms S z k → dG S (dG S n) = 0 := fun k n hn => (hDG hCalc G A ι κ Gf S hLG r z k n hn).2
  obtain ⟨hE0, hE⟩ := hExG hCalc hPoincareLemmaSymmetricSpace G A ι κ Gf S hLG hStar r z
  obtain ⟨f, -, hfS, hfK, hfZ, hfU, hLF, hsum⟩ := hInvariantPartitionOfUnity G A ι κ Gf S hLG Γ r z Γ₀ 𝒢 i p π L₀ hq
  have hs := hq.πs
  have hps := hq.ps
  have hK := kernelActsTriviallyOnBasicForms_of_quot hq hA
  obtain ⟨cl', hsurj, hlin, hinj0, hker⟩ := hRes T Γ₀ (ArithmeticGroupCohomology.coef a ℂ i) (BasicDeRhamComplex i a hs hK hD hDD) (eR i a hs hK)
    (augmentation_injective i a hs hK) (d0_iff i a hs hK hD hE0) (mem_range_dR_of_dR_eq_zero i a hs hK hD hE)
    (acyc hs hps hfS hfK hfZ hfU hLF a hAcy hq hK hsum)
  have hcalc := hCalc G A ι κ Gf S hLG Γ (pullLev p L₀)
  have cl0 : ∀ k, cl' k 0 = 0 := fun k => by
    have := hlin k 0 0 1 (fun γ => map_zero _) (map_zero _) (fun γ => map_zero _) (map_zero _)
    simpa using this
  let P : Frm G Gf ι → Prop := fun c => Form S Γ (pullLev p L₀) c ∧ z.Bas c ∧ HasDegree₂ k c
  have mkC : ∀ c (hc : P c), dExt S c = 0 → (basicFormsDifferential₂ i a hs hK hD k).hom (mkF a hps c hc) = 0 := fun c hc h =>
    ArithmeticGroupCohomology.Fn.ext (a := a) (N := BasicForms S z (k + 1)) fun g => Subtype.ext (funext fun x => congrFun h (x, surjInv hps g))
  refine ⟨fun c => if h : P c then cl' k (mkF a hps c h) else 0, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro c c' s hcF hcB hcD hcc hc'F hc'B hc'D hc'c
    have h'' : P (s • c + c') := ⟨(hcalc.1 c c' s hcF hc'F).1, bas_lin hcB hc'B s, phiModuleDegree_lin hcD hc'D s⟩
    simp only [dif_pos h'', dif_pos (show P c from ⟨hcF, hcB, hcD⟩), dif_pos (show P c' from ⟨hc'F, hc'B, hc'D⟩)]
    rw [mk_lin a hps c c' ⟨hcF, hcB, hcD⟩ ⟨hc'F, hc'B, hc'D⟩ s h'', ← algebraMap_smul T s]
    exact hlin k _ _ _ (mk_inv i a hs hps hK hq c _) (mkC c _ hcc) (mk_inv i a hs hps hK hq c' _) (mkC c' _ hc'c)
  · intro x
    obtain ⟨v, hv, hvc, rfl⟩ := hsurj k x
    have hP := formOf_form i a hs hK hq v hv
    refine ⟨formOf a (p := p) v, hP.1, hP.2.1, hP.2.2, ?_, ?_⟩
    · funext x
      exact congrArg (fun w => ((ArithmeticGroupCohomology.Fn.val (a := a) (N := BasicForms S z (k + 1)) w) (p x.2)).1 x.1) hvc
    · exact (dif_pos hP).trans (congrArg (cl' k) (mk_formOf a hps v hP))
  · intro c hcF hcB hcD hcc
    have hc : P c := ⟨hcF, hcB, hcD⟩
    simp only [dif_pos hc]
    rcases k with _ | k'
    · constructor
      · intro h0
        have hm := hinj0 _ (mk_inv i a hs hps hK hq c hc) (mkC c hc hcc) h0
        have c0 : c = 0 := by rw [← formOf_mk a hps c hc, hm]; rfl
        refine ⟨0, ?_, bas_zero, by rw [dExt_zero, c0]⟩
        have := (hcalc.1 c c (-1) hcF hcF).1
        rwa [show (-1 : ℂ) • c + c = 0 by funext x; simp] at this
      · rintro ⟨β, -, -, hβ⟩
        have c0 := eq_zero_of_hasDegree_zero_of_exact hcD hβ
        have : mkF a hps c hc = 0 := ArithmeticGroupCohomology.Fn.ext (a := a) (N := BasicForms S z 0) fun g => Subtype.ext (funext fun x => by
          show c (x, surjInv hps g) = 0; rw [c0]; rfl)
        rw [this]; exact cl0 0
    · rw [hker k' _ (mk_inv i a hs hps hK hq c hc) (mkC c hc hcc)]
      constructor
      · rintro ⟨u, hu, hdu⟩
        have hP := formOf_form i a hs hK hq u hu
        refine ⟨formOf a (p := p) u, hP.1, hP.2.1, ?_⟩
        exact (congrArg (fun w => formOf a (p := p) (k := k' + 1) w) hdu).trans (formOf_mk a hps c hc)
      · rintro ⟨β, hβF, hβB, hβ⟩
        have hP : Form S Γ (pullLev p L₀) (fun x => prj k' (β x)) ∧ z.Bas (fun x => prj k' (β x)) ∧
            HasDegree₂ k' (fun x => prj k' (β x)) := ⟨(hcalc.2.1 β hβF).2.2.2.2.2.2.1 k', bas_prj hβB k', phiModuleDegree_prj β k'⟩
        refine ⟨mkF a hps _ hP, mk_inv i a hs hps hK hq _ hP, ArithmeticGroupCohomology.Fn.ext (a := a) (N := BasicForms S z (k' + 1)) fun g =>
          Subtype.ext (funext fun x => ?_)⟩
        show dExt S (fun x => prj k' (β x)) (x, surjInv hps g) = c (x, surjInv hps g)
        rw [dExt_prj hβF.2, hβ]; exact prj_phiModuleDegree hcD _
  · intro c t t' hcF hcB hcD hcc ht
    have hc : P c := ⟨hcF, hcB, hcD⟩
    have hv : ∀ γ₀, rho i a hs hK k γ₀ (t • mkF a hps c hc) = t • mkF a hps c hc := fun γ₀ => by
      rw [map_smul, mk_inv i a hs hps hK hq c hc]
    have hP := formOf_form i a hs hK hq _ hv
    rw [heckeAction_eq_formOf a hps c hc t t' ht]
    show (if h : P (formOf a (p := p) (t • mkF a hps c hc)) then cl' k (mkF a hps _ h) else 0) =
      t • (if h : P c then cl' k (mkF a hps c h) else 0)
    rw [dif_pos hP, dif_pos hc]
    have := hlin k _ 0 t (mk_inv i a hs hps hK hq c hc) (mkC c hc hcc) (fun γ => map_zero _) (map_zero _)
    simp only [add_zero, cl0] at this
    exact (congrArg (cl' k) (mk_formOf a hps _ hP)).trans (by convert this using 2; rfl)
end BasicFormResolution
end LocallySymmetricDeRham
end
end
