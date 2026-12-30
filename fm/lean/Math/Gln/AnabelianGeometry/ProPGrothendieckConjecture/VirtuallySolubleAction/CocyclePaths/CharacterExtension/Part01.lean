import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.CharacterExtension.PathsPreserveCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Descent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CharacterExtension.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.OpenSubgroups

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.IR Module Submodule Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime]
theorem comp_eq_zero_iff_mem_coboundaries {V M : Type} [Group V] [TopologicalSpace V] (i : M → V) {ψ : Pt p V} (h1 : ∀ m, ψ (i m) = 1) (h2 : ∀ x y, ∃ m, i m = x * y * x⁻¹ * y⁻¹) {y} (n : ψ y ≠ 1) {c} (m : c ∈ ContinuousTwistedCocycles ψ) : c ∘ i = 0 ↔ c ∈ TwistedCoboundaries ψ := by
  refine ⟨fun o => mem_span_singleton.2 ⟨c y / (ψ y - 1), funext fun x => ?_⟩, fun o => ?_⟩
  · obtain ⟨z, e⟩ := h2 x y
    have := (mem_Zc_iff_continuous_cocycle.1 m).2 (i z) (y * x)
    rw [h1, show c (i z) = 0 from congrFun o z, e, show x * y * x⁻¹ * y⁻¹ * (y * x) = x * y by group, (mem_Zc_iff_continuous_cocycle.1 m).2, (mem_Zc_iff_continuous_cocycle.1 m).2] at this
    have n := sub_ne_zero.2 n
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  · obtain ⟨a, rfl⟩ := mem_span_singleton.1 o
    exact funext fun m => by simp [h1]
theorem exists_end_descend_of_preserves_ker {C E F : Type} [Field C] [AddCommGroup E] [Module C E] [AddCommGroup F] [Module C F] (r : E →ₗ[C] F) (Z : Submodule C E) (a : End C E) (h : ∀ c ∈ Z, r c = 0 → r (a c) = 0) : ∃ A : End C F, ∀ c ∈ Z, A (r c) = r (a c) := by
  obtain ⟨A, e⟩ := LinearMap.exists_extend ((LinearMap.ker (r.domRestrict Z)).liftQ ((r ∘ₗ a).domRestrict Z) (fun c => h c c.2) ∘ₗ (r.domRestrict Z).quotKerEquivRange.symm.toLinearMap)
  exact ⟨A, fun c m => (LinearMap.congr_fun e ((r.domRestrict Z).quotKerEquivRange (Submodule.Quotient.mk ⟨c, m⟩))).trans (by simp; rfl)⟩
theorem isLocallyConstant_hom_of_eq_one_on_open {V M : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Monoid M] (φ : V →* M) {O : Set V} (o : IsOpen O) (h1 : 1 ∈ O) (h : ∀ y ∈ O, φ y = 1) : IsLocallyConstant φ :=
  (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨(x⁻¹ * ·) ⁻¹' O, o.preimage (continuous_const_mul _), by simpa using h1, fun y m => by rw [← mul_inv_cancel_left x y, map_mul, h _ m, mul_one]⟩
theorem galoisExtendCompletion_one (z : ℂ_[p]) : galoisExtendCompletion 1 z = z := instMulSemiringActionAbsGaloisPadicComplex.one_smul z
theorem galoisExtendCompletion_mul_apply (σ τ : padicAbsGaloisGroup p) (z : ℂ_[p]) : galoisExtendCompletion (σ * τ) z = galoisExtendCompletion σ (galoisExtendCompletion τ z) := instMulSemiringActionAbsGaloisPadicComplex.mul_smul σ τ z
def tbS (σ : padicAbsGaloisGroup p) : ℂ_[p] ≃+* ℂ_[p] := { galoisExtendCompletion σ with invFun := galoisExtendCompletion σ⁻¹, left_inv := fun z => (galoisExtendCompletion_mul_apply ..).symm.trans (by rw [inv_mul_cancel, galoisExtendCompletion_one]), right_inv := fun z => (galoisExtendCompletion_mul_apply ..).symm.trans (by rw [mul_inv_cancel, galoisExtendCompletion_one]) }
section
variable {Q : Type} [Group Q] (V : Subgroup Q) [V.Normal]
def tbA : Q × padicAbsGaloisGroup p →* AddMonoid.End (V → ℂ_[p]) where
  toFun g := AddMonoidHom.mk' (fun (c : V → ℂ_[p]) y => galoisExtendCompletion g.2 (c (MulAut.conjNormal g.1⁻¹ y))) fun _ _ => funext fun _ => map_add _ _ _
  map_one' := AddMonoidHom.ext fun c => funext fun y => (galoisExtendCompletion_one _).trans (congrArg c (Subtype.ext (by simp)))
  map_mul' g h := AddMonoidHom.ext fun c => funext fun y => (galoisExtendCompletion_mul_apply ..).trans (congrArg (fun z => galoisExtendCompletion g.2 (galoisExtendCompletion h.2 (c z))) (Subtype.ext (by simp [mul_assoc])))
def galoisConjugationActionOnCharacters : Q × padicAbsGaloisGroup p →* Monoid.End (V →* ℂ_[p]) where
  toFun g := MonoidHom.mk (M := V →* ℂ_[p]) (N := V →* ℂ_[p]) ⟨fun χ => (galoisExtendCompletion g.2).toMonoidHom.comp (χ.comp (MulAut.conjNormal g.1⁻¹).toMonoidHom), MonoidHom.ext fun _ => (galoisExtendCompletion g.2).map_one⟩ fun χ ω => MonoidHom.ext fun y => by
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, map_mul]
  map_one' := MonoidHom.ext fun χ => MonoidHom.ext fun y => (galoisExtendCompletion_one _).trans (congrArg χ (Subtype.ext (by simp)))
  map_mul' g h := MonoidHom.ext fun χ => MonoidHom.ext fun y => (galoisExtendCompletion_mul_apply ..).trans (congrArg (fun z => galoisExtendCompletion g.2 (galoisExtendCompletion h.2 (χ z))) (Subtype.ext (by simp [mul_assoc])))
variable {V}
theorem tbR_conjNormal_tbA (g : Q × padicAbsGaloisGroup p) (c : V → ℂ_[p]) : tbR (tbS g.2) (MulAut.conjNormal g.1) c (tbA V g c) := fun y => congrArg (fun z => galoisExtendCompletion g.2 (c z)) (Subtype.ext (by simp [mul_assoc]))
theorem tbR_conjNormal_character_action (g : Q × padicAbsGaloisGroup p) (χ : V →* ℂ_[p]) : tbR (tbS g.2) (MulAut.conjNormal g.1) χ (galoisConjugationActionOnCharacters V g χ) := tbR_conjNormal_tbA g χ
theorem conjNormal_galois_condition [TopologicalSpace Q] [IsTopologicalGroup Q] (g : Q × padicAbsGaloisGroup p) : tbH (tbS g.2) (MulAut.conjNormal g.1 : V ≃* V) :=
  ⟨⟨galoisExtendCompletion_continuous _, Continuous.subtype_mk (f := fun y : V => g.1 * y * g.1⁻¹) (by fun_prop) _, fun r => ⟨_, galoisExtendCompletion_coe g.2 r⟩⟩, galoisExtendCompletion_continuous _,
    (Continuous.subtype_mk (f := fun y : V => g.1⁻¹ * y * g.1) (by fun_prop) fun y => ‹V.Normal›.conj_mem' _ y.2 _).congr fun y => Subtype.ext (by simp), fun r => ⟨_, galoisExtendCompletion_coe g.2⁻¹ r⟩⟩
theorem exists_cocycle_extension_of_invariant [TopologicalSpace Q] [IsTopologicalGroup Q] {U : Subgroup Q} (le : V ≤ U) {χ : Pt p U} (cχ : Continuous χ) {y₀} (n : χ (Subgroup.inclusion le y₀) ≠ 1) {c} (m : c ∈ ContinuousTwistedCocycles (χ.comp (Subgroup.inclusion le)))
    (h : ∀ u : U, (fun y => χ u * c (MulAut.conjNormal u.1⁻¹ y)) - c ∈ TwistedCoboundaries (χ.comp (Subgroup.inclusion le))) : ∃ d ∈ ContinuousTwistedCocycles χ, d ∘ Subgroup.inclusion le = c := by
  have n' := sub_ne_zero.2 n
  choose d hd using fun u => mem_span_singleton.1 (h u)
  replace hd : ∀ u y, d u * (χ (Subgroup.inclusion le y) - 1) = χ u * c (MulAut.conjNormal u.1⁻¹ y) - c y := fun u => congrFun (hd u)
  have ci : ∀ (u : U) y, χ (Subgroup.inclusion le (MulAut.conjNormal u.1⁻¹ y)) = χ (Subgroup.inclusion le y) := fun u y => by
    rw [show Subgroup.inclusion le (MulAut.conjNormal u.1⁻¹ y) = u⁻¹ * Subgroup.inclusion le y * u from Subtype.ext (by simp), map_mul, map_mul, mul_right_comm, ← map_mul, inv_mul_cancel, map_one, one_mul]
  refine ⟨d, mem_Zc_iff_continuous_cocycle.2 ⟨?_, fun u v => mul_right_cancel₀ n' ?_⟩, funext fun y => mul_right_cancel₀ n' ?_⟩
  · refine (((cχ.mul ((mem_Zc_iff_continuous_cocycle.1 m).1.comp (Continuous.subtype_mk (f := fun u : U => u.1⁻¹ * y₀ * u.1⁻¹⁻¹) (by fun_prop) fun u => ‹V.Normal›.conj_mem _ y₀.2 _))).sub continuous_const).div_const _).congr fun u => ((eq_div_iff n').2 (hd u y₀)).symm
  · have := hd v (MulAut.conjNormal u.1⁻¹ y₀)
    rw [ci] at this
    rw [hd, map_mul, show MulAut.conjNormal (u * v).1⁻¹ y₀ = MulAut.conjNormal v.1⁻¹ (MulAut.conjNormal u.1⁻¹ y₀) from Subtype.ext (by simp [mul_assoc])]
    linear_combination -hd u y₀ - χ u * this
  · have a := (mem_Zc_iff_continuous_cocycle.1 m).2 y (y⁻¹ * y₀ * y)
    rw [show y * (y⁻¹ * y₀ * y) = y₀ * y by group, (mem_Zc_iff_continuous_cocycle.1 m).2] at a
    rw [Function.comp_apply, hd, show MulAut.conjNormal (Subgroup.inclusion le y).1⁻¹ y₀ = y⁻¹ * y₀ * y from Subtype.ext (by simp)]
    simp only [MonoidHom.comp_apply] at a
    linear_combination -a
end
theorem pow_prime_eq_one_of_galois_fixed {a : ℂ_[p]} {n : ℕ} (h : a ^ p ^ n = 1) (k : ∀ σ : padicAbsGaloisGroup p, (∀ z : ℂ_[p], z ^ p = 1 → galoisExtendCompletion σ z = z) → galoisExtendCompletion σ a = a) : a ^ p = 1 := by
  have pp : p.Prime := Fact.out
  obtain ⟨m, -, o⟩ := (Nat.dvd_prime_pow pp).1 (orderOf_dvd_of_pow_eq_one h)
  have r := o ▸ IsPrimitiveRoot.orderOf a
  rcases m with _ | _ | m
  · rw [show a = 1 by simpa using r, one_pow]
  · simpa using r.pow_eq_one
  obtain ⟨σ, e⟩ := CurvesOverTowers.op_gal r (r.pow_of_coprime (1 + p) (by simp))
  have a0 := r.ne_zero (pow_ne_zero _ pp.ne_zero)
  refine mul_left_cancel₀ a0 (((pow_succ' a p).symm.trans (by rw [add_comm, ← e]; rfl)).trans ((k σ fun z o => ?_).trans (mul_one a).symm))
  have : NeZero p := ⟨pp.ne_zero⟩
  obtain ⟨i, -, rfl⟩ := (r.pow (pow_pos pp.pos _) (pow_succ p (m + 1))).eq_pow_of_pow_eq_one o
  rw [map_pow, map_pow, show galoisExtendCompletion σ a = _ from e, ← pow_mul a, add_mul, one_mul, pow_add, ← pow_succ', r.pow_eq_one, mul_one]
theorem eq_coboundaries_or_eq_cocycles_of_stable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (hQ : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q) {U O : Subgroup Q} [U.Normal] [O.Normal] [CompactSpace U] (le : O ≤ U) (oU : IsOpen (U : Set Q)) (oO : IsOpen (O : Set Q))
    (hO : ∀ y, y ∈ O ↔ y ∈ U ∧ ∀ f : Q → ZMod p, IsZeroExtendedHom U f → f y = 0) (ph : LiesInFrattiniSubgroup p U) (fv : ∀ k, HasFreeFiniteRankHomology p (Fin k → U)) {N : Set (O → O)} (hN : ∀ k ∈ N, Continuous k ∧ (∀ u v, k (u * v) = k u * k v) ∧ ∀ φ : Pt p O, Continuous φ → ∀ y, φ (k y) = φ y)
    (nN : ∀ q : Q, ∀ k ∈ N, (MulAut.conjNormal q : O ≃* O) ∘ k ∘ (MulAut.conjNormal q : O ≃* O).symm ∈ N) (pr : ∀ ψ ω : Pt p O, Continuous ψ → Continuous ω → ∀ y, ψ y * ω y ≠ 1 → ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles ω, ∃ s, IsCupProductPrimitive₂ ψ ω v c s)
    (fd : ∀ ψ : Pt p O, FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)) {R₁ R₂ : Pt p U → Prop} (r₁ : ∀ χ ∈ FiniteOrderCharacters₂ p U, ∀ χ' ∈ FiniteOrderCharacters₂ p U, ∀ ω ∈ FiniteOrderCharacters₂ p U, R₁ χ → R₁ χ' → R₁ ω → ∀ a ∈ GenericPathSpace N (Subgroup.inclusion le) χ' ω, ∀ b ∈ GenericPathSpace N (Subgroup.inclusion le) χ χ', a * b ∈ GenericPathSpace N (Subgroup.inclusion le) χ ω)
    (r₂ : ∀ χ ∈ FiniteOrderCharacters₂ p U, ∀ ω ∈ FiniteOrderCharacters₂ p U, R₂ χ → R₂ ω → ∀ ζ : Pt p U, ζ.comp (Subgroup.inclusion le) = 1 → ∀ c ∈ ContinuousTwistedCocycles (χ * ζ), c ∉ TwistedCoboundaries (χ * ζ) → ∀ c' ∈ ContinuousTwistedCocycles (ω * ζ), ∃ a ∈ GenericPathSpace N (Subgroup.inclusion le) χ ω, a (c ∘ Subgroup.inclusion le) - c' ∘ Subgroup.inclusion le ∈ TwistedCoboundaries (ω.comp (Subgroup.inclusion le)))
    (S : Finset U) (S0 : ∀ y ∈ S, ¬ ∀ l : U →* Multiplicative ℤ_[p], Continuous l → l y = 1) (S1 : S.Nonempty) (hS : ∀ ψ ∈ FiniteOrderCharacters₂ p U, (∀ y ∈ S, ψ y ≠ 1) → R₁ ψ ∧ R₂ ψ) :
    HoldsAtGeneralFiniteOrderPoints fun χ : Pt p U => ∀ W, TwistedCoboundaries (χ.comp (Subgroup.inclusion le)) ≤ W → W ≤ ContinuousTwistedCocycles (χ.comp (Subgroup.inclusion le)) → (∀ ζ : Pt p U, ζ.comp (Subgroup.inclusion le) = 1 → ∀ a ∈ GenericPathSpace N (Subgroup.inclusion le) χ (χ * ζ), ∀ c ∈ W, a c ∈ W) →
      W = TwistedCoboundaries (χ.comp (Subgroup.inclusion le)) ∨ W = ContinuousTwistedCocycles (χ.comp (Subgroup.inclusion le)) := by
  classical
  have pp : p.Prime := Fact.out
  have : NeZero p := ⟨pp.ne_zero⟩
  have cj : Continuous (Subgroup.inclusion le) := continuous_subtype_val.subtype_mk _
  have oO' : IsOpen (O.subgroupOf U : Set U) := oO.preimage continuous_subtype_val
  have := (O.subgroupOf U).quotient_finite_of_isOpen oO'
  have := U.quotient_finite_of_isOpen oU
  have := Fintype.ofFinite (Q ⧸ U)
  let fh (f : Q → ZMod p) (o : IsZeroExtendedHom U f) : U →* Multiplicative (ZMod p) := .mk' (fun y => .ofAdd (f y)) fun u v => congrArg Multiplicative.ofAdd (o.2.2 _ u.2 _ v.2)
  have pw : ∀ u : U, u ^ p ∈ O.subgroupOf U := fun u => (hO _).2 ⟨(u ^ p).2, fun f o => show fh f o (u ^ p) = 1 by rw [map_pow]; exact congrArg Multiplicative.ofAdd (show p • f u = 0 by simp)⟩
  have e : Multiplicative (ZMod p) ≃* rootsOfUnity p ℂ_[p] := mulEquivOfPrimeCardEq (by simp) (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _)
  let i : (⁅O, O⁆ : Subgroup Q) →* O := Subgroup.inclusion (Subgroup.commutator_le_left O O)
  let ρ := LinearMap.funLeft ℂ_[p] ℂ_[p] i
  have i1 : ∀ (ψ : Pt p O) m, ψ (i m) = 1 := fun ψ m => by
    have : ⁅O, O⁆ ≤ ψ.ker.map O.subtype := Subgroup.commutator_le.2 fun x a y b => ⟨⟨x, a⟩ * ⟨y, b⟩ * (⟨x, a⟩ : O)⁻¹ * (⟨y, b⟩ : O)⁻¹, by
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_mul, map_mul, mul_right_comm (ψ _), mul_assoc, ← map_mul, ← map_mul]; simp, rfl⟩
    obtain ⟨y, a, b⟩ := this m.2
    exact (congrArg ψ (Subtype.ext b.symm)).trans a
  set j := Subgroup.inclusion le with hj
  let Gd : Set (Pt p U) := {χ | χ ∈ FiniteOrderCharacters₂ p U ∧ ∀ y ∈ S, ∀ q : Q, χ (MulAut.conjNormal q y) ^ p ≠ 1}
  have g1 : ∀ χ ∈ Gd, R₁ χ ∧ R₂ χ := fun χ m => hS χ m.1 fun y o w => m.2 y o 1 (by simp [w])
  have g2 : ∀ χ ∈ Gd, ∃ y, χ (j y) ≠ 1 := fun χ m => let ⟨y, o⟩ := S1; ⟨⟨_, pw y⟩, fun w => m.2 y o 1 (by rw [map_one, MulAut.one_apply, ← map_pow]; exact w)⟩
  have kr : ∀ χ ∈ Gd, ∀ c ∈ ContinuousTwistedCocycles (χ.comp j), ρ c = 0 ↔ c ∈ TwistedCoboundaries (χ.comp j) := fun χ m c o => let ⟨_, n⟩ := g2 χ m
    comp_eq_zero_iff_mem_coboundaries i (i1 _) (fun x y => ⟨⟨_, Subgroup.commutator_mem_commutator x.2 y.2⟩, rfl⟩) n o
  have cm : ∀ χ ∈ Gd, ∀ ω ∈ Gd, ∀ a ∈ GenericPathSpace N j χ ω, _ := fun χ m ω m' a o => let ⟨_, n⟩ := g2 ω m'; genericPathSpace_maps_cocycles_coboundaries hN cj pr m.1.continuous m'.1.continuous n o
  have lf : ∀ χ ∈ Gd, ∀ ω ∈ Gd, ∀ a ∈ GenericPathSpace N j χ ω, ∃ A : End ℂ_[p] _, ∀ c ∈ ContinuousTwistedCocycles (χ.comp j), A (ρ c) = ρ (a c) := fun χ m ω m' a o =>
    exists_end_descend_of_preserves_ker ρ _ a fun c u w => (kr ω m' _ ((cm χ m ω m' a o).1 c u)).2 ((cm χ m ω m' a o).2 c ((kr χ m c u).1 w))
  let D : Submonoid (Pt p U) := ⟨⟨{ζ | ∀ y ∈ O.subgroupOf U, ζ y = 1}, fun a b y o => by simp [a y o, b y o]⟩, fun _ _ => rfl⟩
  have d1 : ∀ ζ ∈ D, ∀ χ : Pt p U, (χ * ζ).comp j = χ.comp j := fun ζ m χ => MonoidHom.ext fun y => by simp [m (j y) y.2]
  have d2 : ∀ ζ ∈ D, ζ ∈ FiniteOrderCharacters₂ p U := fun ζ m => isLocallyConstant_hom_of_eq_one_on_open ζ oO' (one_mem _) m
  have d3 : ∀ ζ ∈ D, ∀ u, ζ u ^ p = 1 := fun ζ m u => (map_pow ζ u p).symm.trans (m _ (pw u))
  have d4 : ∀ ζ ∈ D, ζ * ζ ^ (p - 1) = 1 := fun ζ m => by rw [mul_pow_sub_one pp.ne_zero]; exact MonoidHom.ext (d3 ζ m)
  have d5 : ∀ χ ω, ∀ ζ ∈ D, GenericPathSpace N j (χ * ζ) (ω * ζ) = GenericPathSpace N j χ ω := fun χ ω ζ m => le_antisymm (by
    simpa only [mul_assoc, d4 ζ m, mul_one] using genericPathSpace_le_translate fv (N := N) (d2 _ (pow_mem m (p - 1))) ((mul_comm _ _).trans (d4 ζ m)) (d1 _ (pow_mem m _)) (χ * ζ) (ω * ζ)) (genericPathSpace_le_translate fv (d2 ζ m) (d4 ζ m) (d1 ζ m) χ ω)
  let T : SubspaceFamilyData ℂ_[p] ((⁅O, O⁆ : Subgroup Q) → ℂ_[p]) (Pt p U) :=
    { Gd := Gd
      D := D
      B := fun χ => (ContinuousTwistedCocycles (χ.comp j)).map ρ
      P := fun χ ω => ⟨⟨⟨{A | ∃ a ∈ GenericPathSpace N j χ ω, ∀ c ∈ ContinuousTwistedCocycles (χ.comp j), A (ρ c) = ρ (a c)}, fun ⟨a, m, u⟩ ⟨b, n, v⟩ => ⟨_, add_mem m n, fun c o => by simp [u c o, v c o]⟩⟩, 0, zero_mem _, by simp⟩,
        fun r A ⟨a, m, u⟩ => ⟨_, smul_mem _ r m, fun c o => by simp [u c o]⟩⟩
      fd := fun χ => have := fd (χ.comp j); inferInstance
      gd := fun m z => ⟨.mul m.1 (d2 _ z), fun y o q => by rw [MonoidHom.mul_apply, mul_pow, d3 _ z, mul_one]; exact m.2 y o q⟩
      tr := fun χ ω ζ m => Submodule.ext fun A => exists_congr fun a => by rw [d5 χ ω ζ m, d1 ζ m]
      cp := fun x y z ⟨a, m, u⟩ ⟨b, n, v⟩ => ⟨_, r₁ _ x.1 _ y.1 _ z.1 (g1 _ x).1 (g1 _ y).1 (g1 _ z).1 a m b n, fun c o => by rw [End.mul_apply, v c o, u _ ((cm _ x _ y b n).1 c o)]; rfl⟩
      pr := fun x y ⟨a, m, u⟩ ⟨c, o, e⟩ => ⟨_, (cm _ x _ y a m).1 c o, e ▸ (u c o).symm⟩ }
  have ri : ∀ (g : Q × padicAbsGaloisGroup p) {c c' : O → ℂ_[p]}, tbR (tbS g.2) (MulAut.conjNormal g.1) c c' → tbR (tbS g.2) (MulAut.conjNormal g.1) (ρ c) (ρ c') := fun g c c' r y => r (i y)
  have rj : ∀ (g : Q × padicAbsGaloisGroup p) (χ : Pt p U), tbR (tbS g.2) (MulAut.conjNormal g.1) (χ.comp j) ((galoisConjugationActionOnCharacters U g χ).comp j) := fun g χ y => tbR_conjNormal_character_action g χ (j y)
  have sy : T.IsStructurePreservingAction (galoisConjugationActionOnCharacters U) (tbA _) := fun g => ⟨fun χ m => ⟨(m.1.comp_continuous (conjNormal_galois_condition (p := p) (g.1⁻¹, 1)).1.2.1).comp (galoisExtendCompletion g.2), fun y o q w => m.2 y o (g.1⁻¹ * q) ((tbS g.2).injective (by
      rw [map_pow, map_one, ← w, map_mul]; rfl))⟩, fun ζ m y o => (congrArg (galoisExtendCompletion g.2) (m _ (‹O.Normal›.conj_mem _ o _))).trans (map_one _),
    by rintro χ _ ⟨c, o, rfl⟩; exact ⟨_, mem_cocycles_of_transport (conjNormal_galois_condition g) (rj g χ) (tbR_conjNormal_tbA g c) o, rfl⟩, by
      rintro χ ω A ⟨a, m, u⟩
      obtain ⟨a', ea⟩ := exists_tbE (tbS g.2) (MulAut.conjNormal g.1) a
      obtain ⟨A', eA⟩ := exists_tbE (tbS g.2) (MulAut.conjNormal g.1) A
      refine ⟨A', ⟨a', paths_natural (conjNormal_galois_condition g) (nN g.1) (conjNormal_galois_condition g) (fun _ => rfl) (tbR_conjNormal_character_action g χ) (tbR_conjNormal_character_action g ω) m ea, fun c o => ?_⟩, fun x => tbR_right_unique (eA _ _ (tbR_conjNormal_tbA g x)) (tbR_conjNormal_tbA g _)⟩
      exact tbR_right_unique (eA _ _ (ri g (tbR_symm_comp_comp c))) (u _ (mem_cocycles_of_transport (characterExtension_hs (conjNormal_galois_condition g)) (tbR_symm (rj g χ)) (tbR_symm (tbR_symm_comp_comp c)) o) ▸ ri g (ea _ _ (tbR_symm_comp_comp c)))⟩
  let t : U →* End ℂ_[p] ((⁅O, O⁆ : Subgroup Q) → ℂ_[p]) := ⟨⟨fun u => LinearMap.funLeft _ _ (MulAut.conjNormal u.1⁻¹), LinearMap.ext fun c => funext fun y => congrArg c (Subtype.ext (by simp))⟩,
    fun u v => LinearMap.ext fun c => funext fun y => congrArg c (Subtype.ext (by simp [mul_assoc]))⟩
  have xt : ∀ χ ∈ Gd, ∀ c ∈ invariantSubspaceOfFamily t T χ, ∃ d ∈ ContinuousTwistedCocycles χ, ρ (d ∘ j) = c := fun χ m c o => by
    obtain ⟨⟨c, w, rfl⟩, v⟩ := (mem_invariantSubspaceOfFamily_iff t).1 o
    obtain ⟨y, n⟩ := g2 χ m
    have cv : ∀ u : U, tbR (tbS (1 : padicAbsGaloisGroup p)) (MulAut.conjNormal u.1) (χ.comp j) (χ.comp j) := fun u y => .trans (by
      show χ (u * j y * u⁻¹) = χ (j y)
      rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]) (galoisExtendCompletion_one _).symm
    obtain ⟨d, a, b⟩ := exists_cocycle_extension_of_invariant le m.1.continuous n w fun u => (kr χ m _ (sub_mem (smul_mem _ (χ u) (mem_cocycles_of_transport (conjNormal_galois_condition (u.1, 1)) (cv u) (c' := fun y => c (MulAut.conjNormal u.1⁻¹ y))
      (fun y => (galoisExtendCompletion_one _).symm.trans (tbR_conjNormal_tbA (u.1, 1) c y)) w)) w)).1 (sub_eq_zero.2 (v u))
    exact ⟨d, a, congrArg ρ b⟩
  refine ⟨(S ×ˢ (Finset.univ : Finset (Q ⧸ U))).image fun y => MulAut.conjNormal y.2.out y.1 ^ p, Finset.forall_mem_image.2 fun y o w => S0 _ (Finset.mem_product.1 o).1 fun l c => ?_, fun χ m _ w W w0 w1 st => by_contra fun n => ?_⟩
  · have := congrArg Multiplicative.toAdd (w (l.comp (MulAut.conjNormal y.2.out : U ≃* U).symm.toMonoidHom) (c.comp (conjNormal_galois_condition (p := p) (y.2.out, 1)).2.2.1))
    simpa [pp.ne_zero] using this
  have g₀ : χ ∈ Gd := ⟨m, fun y o q => by
    obtain ⟨u, f⟩ := QuotientGroup.mk_out_eq_mul U q
    have := w _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product o (Finset.mem_univ (q : Q ⧸ U))))
    rwa [map_pow, f, show MulAut.conjNormal (q * u) y = MulAut.conjNormal q u * MulAut.conjNormal q y * (MulAut.conjNormal q u)⁻¹ from Subtype.ext (by simp [mul_assoc]), map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul] at this⟩
  rw [not_or] at n
  obtain ⟨η, m, n, fx, μ, m1, m2⟩ := exists_twisted_character_of_proper_subspace t (p := p) (MonoidHom.inl Q (padicAbsGaloisGroup p)) Subtype.val (O.subgroupOf U) T sy (fun g => galoisExtendCompletion g.2) (fun g s x => funext fun y => (galoisExtendCompletion g.2).map_mul s (x _)) (fun _ => .rfl) pw
    (fun u o => by
      obtain ⟨f, a, b⟩ : ∃ f : Q → ZMod p, IsZeroExtendedHom U f ∧ f u ≠ 0 := by by_contra! q; exact o ((hO _).2 ⟨u.2, q⟩)
      exact ⟨(rootsOfUnityCoeHom p).comp (e.toMonoidHom.comp (fh f a)), fun y w => (congrArg (fun z => rootsOfUnityCoeHom p (e z)) (show fh f a y = 1 from ((hO _).1 w).2 f a)).trans (by simp),
        fun w => b (show fh f a u = 1 from e.injective (t2_inj (w.trans (by simp))))⟩)
    (fun χ ζ m => congrArg (fun ψ => (ContinuousTwistedCocycles ψ).map ρ) (d1 ζ m χ))
    (fun u => ⟨fun x => funext fun y => galoisExtendCompletion_one _, fun χ => MonoidHom.ext fun y => (galoisExtendCompletion_one _).trans (by
      show χ (u⁻¹ * y * u⁻¹⁻¹) = χ y
      rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul])⟩)
    (by
      rintro χ _ ⟨c, o, rfl⟩ y w
      funext x
      obtain ⟨z, rfl⟩ : ∃ z, j z = y := ⟨⟨y, w⟩, rfl⟩
      have a := (mem_Zc_iff_continuous_cocycle.1 o).2 z (z⁻¹ * i x * z)
      rw [show z * (z⁻¹ * i x * z) = i x * z by group, (mem_Zc_iff_continuous_cocycle.1 o).2, i1, one_mul, add_comm, add_right_inj] at a
      exact .trans (congrArg (fun s => χ (j z) * c s) (Subtype.ext (by simp [i, hj]))) a.symm)
    (fun g u => ⟨MulAut.conjNormal g.1⁻¹ u, fun χ x => funext fun y => ((galoisExtendCompletion g.2).map_mul _ _).symm.trans (congrArg (fun z => galoisExtendCompletion g.2 (χ _ * x z)) (Subtype.ext (by simp [mul_assoc])))⟩)
    (fun q => let ⟨n, f⟩ := hQ U oU ‹_›; ⟨n, ⟨_, f ▸ U.pow_index_mem q⟩, rfl⟩)
    (fun χ x ω y c m n c' m' => by
      obtain ⟨d, a, rfl⟩ := xt χ x c m
      obtain ⟨d', a', rfl⟩ := xt ω y c' m'
      have z : ∀ {ψ : Pt p U} {d}, d ∈ ContinuousTwistedCocycles ψ → d ∘ j ∈ ContinuousTwistedCocycles (ψ.comp j) := fun s => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 s).1.comp cj, fun a b => by simp [(mem_Zc_iff_continuous_cocycle.1 s).2]⟩
      obtain ⟨b, u, v⟩ := r₂ χ x.1 ω y.1 (g1 _ x).2 (g1 _ y).2 1 rfl d ((mul_one χ).symm ▸ a) (fun o => n ((kr χ x _ (z a)).2 (by
        obtain ⟨s, rfl⟩ := mem_span_singleton.1 o
        exact mem_span_singleton.2 ⟨s, funext fun y => by simp⟩))) d' ((mul_one ω).symm ▸ a')
      obtain ⟨A, f⟩ := lf χ x ω y b u
      exact ⟨A, ⟨b, u, f⟩, (f _ (z a)).trans (sub_eq_zero.1 ((map_sub ρ _ _).symm.trans ((kr ω y _ (sub_mem ((cm χ x ω y b u).1 _ (z a)) (z a'))).2 v)))⟩)
    g₀ (W.map ρ) (fun o => n.1 (le_antisymm (fun c u => (kr χ g₀ c (w1 u)).1 (o.le (mem_map_of_mem u))) w0)) (map_mono w1) (fun o => n.2 (le_antisymm w1 fun c u => by
      obtain ⟨d, a, b⟩ := o.ge (mem_map_of_mem u)
      simpa using add_mem (w0 ((kr χ g₀ _ (sub_mem u (w1 a))).1 (by rw [map_sub, b, sub_self]))) a))
    (by
      rintro ζ m A ⟨a, u, v⟩ _ ⟨c, o, rfl⟩
      exact ⟨_, st ζ (MonoidHom.ext fun y => m (j y) y.2) a u c o, (v c (w1 o)).symm⟩)
  have μ1 : μ (1, 1) = 1 := by simpa using m1 1
  let lam : Q →* ℂ_[p] := ⟨⟨fun q => μ (q, 1), μ1⟩, fun q q' => (congrArg μ (by simp)).trans (((m2 _ (fx q)).2 _ (fx q')).trans (congrArg _ (galoisExtendCompletion_one _)))⟩
  have lp : ∀ q, lam q ^ p = 1 := fun q => by
    obtain ⟨k, f⟩ := hQ U oU ‹_›
    refine pow_prime_eq_one_of_galois_fixed (n := k + 1) ?_ fun σ o => ?_
    · have := congrArg (· ^ p) (m1 ⟨_, f ▸ U.pow_index_mem q⟩)
      simp only [mul_pow, d3 η m, mul_one, one_pow] at this
      rw [pow_succ, pow_mul, ← map_pow]; exact this
    have fσ : galoisConjugationActionOnCharacters U ((1 : Q), σ) η = η := MonoidHom.ext fun y => (o _ (d3 η m _)).trans (congrArg η (Subtype.ext (by simp)))
    have a := (m2 _ (fx q)).2 _ fσ
    have b := (m2 _ fσ).2 _ (fx q)
    rw [show MonoidHom.inl Q _ q * (1, σ) = (1, σ) * MonoidHom.inl Q _ q by simp, b, show galoisExtendCompletion (MonoidHom.inl Q (padicAbsGaloisGroup p) q).2 (μ (1, σ)) = μ (1, σ) from galoisExtendCompletion_one _, mul_comm] at a
    exact mul_right_cancel₀ (m2 _ fσ).1 a
  obtain ⟨ζ, hζ⟩ := t2_lift lam lp
  have zl : ∀ q, lam q = 1 ↔ e.symm.toMonoidHom.comp ζ q = 1 := fun q => by rw [← hζ]; exact (map_eq_one_iff _ t2_inj).trans (map_eq_one_iff e.symm e.symm.injective).symm
  have := ph _ (isLocallyConstant_hom_of_eq_one_on_open (e.symm.toMonoidHom.comp ζ) oO (one_mem _) fun y o => (zl y).1 (show μ (y, 1) = 1 by simpa [m ⟨y, le o⟩ o] using m1 ⟨y, le o⟩)).continuous
  exact n (MonoidHom.ext fun u => by simpa [show μ (u.1, 1) = 1 from (zl u).2 (this u.2)] using m1 u)
theorem TB_of_BF_of_PA_of_PS (bf : BoundedFunctionRingProperties) (pa : PathsCompose) (ps : PS') : LoopsPreserveNoProperSubspace := by
  classical
  intro p hp Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U h8 h9 O le hO a2
  obtain ⟨O₁, d₁, cr₁, H₁⟩ := pa p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 h9 O le hO a2
  obtain ⟨O₂, d₂, cr₂, H₂⟩ := ps p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 h9 O le hO a2
  obtain ⟨h, x', χ', u'⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 U h9.1
  obtain ⟨f1, -, f3⟩ := kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 U U h9.1 h9.1
  have ub' := ub_of_uv hQ u'
  have := f1.1
  have crO : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O := by
    have := exists_frattini_sublayer (p := p) x' h9 (mem_closed_subgroup_of_generators_mem₄ ub') (n := 1) le_rfl
    rw [pow_one] at this
    obtain ⟨O', m, c, -⟩ := this
    rwa [show O = O' from Subgroup.ext fun y => (hO y).trans (m y).symm]
  have nm : ∀ {V : Subgroup Q}, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup V → V.Normal := fun cr => ⟨fun u hu g => cr.2 (MulAut.conj g) (show Continuous fun v => g * v * g⁻¹ by fun_prop) u hu⟩
  have := nm h9
  have := nm crO
  refine ⟨O₁ ⊓ O₂ ⊓ O, max d₁ d₂, cr_inf₂ (cr_inf₂ cr₁ cr₂) crO, fun O' l' d' o cr' ph s => ?_⟩
  obtain ⟨R₁, t₁, r₁⟩ := H₁ O' (l'.trans (inf_le_left.trans inf_le_left)) d' (le_of_max_le_left o) cr'
  obtain ⟨R₂, t₂, r₂⟩ := H₂ O' (l'.trans (inf_le_left.trans inf_le_right)) d' (le_of_max_le_right o) cr' s
  obtain ⟨k1, k3, k2⟩ := (deepGroupProperties_holds p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 h9 O le crO.1).2 O' (l'.trans inf_le_right) cr'
  obtain ⟨r, er, hr⟩ := k2 _ ((dr_le_self d').trans k1)
  have hN : ∀ k ∈ rs (dr (HomologyTrivialStabilizer p κ.range O') d') O, Continuous k ∧ (∀ u v, k (u * v) = k u * k v) ∧ ∀ φ : Pt p O, Continuous φ → ∀ y, φ (k y) = φ y := fun k o => by
    obtain ⟨k, rfl⟩ := er.le o; exact ⟨(hr k).1, map_mul (r k), (hr k).2.2⟩
  have nN : ∀ q : Q, ∀ k ∈ rs (dr (HomologyTrivialStabilizer p κ.range O') d') O, (MulAut.conjNormal q : O ≃* O) ∘ k ∘ (MulAut.conjNormal q : O ≃* O).symm ∈ rs (dr (HomologyTrivialStabilizer p κ.range O') d') O := fun q k ⟨k₀, m, e⟩ =>
    ⟨_, (Subgroup.mem_normalizer_iff.1 ((k3 d').1 (h8 ⟨q, rfl⟩)) k₀).1 m, fun y => by simp [e]⟩
  generalize rs (dr (HomologyTrivialStabilizer p κ.range O') d') O = N at *
  obtain ⟨_, z, θ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 O crO.1
  have ub := ub_of_uv hQ u
  have cj : Continuous (Subgroup.inclusion le) := continuous_subtype_val.subtype_mk _
  obtain ⟨J, -, k⟩ := primitivesFromValuesAndPairing_holds p Q g a b G₀ p2 hQ h3 h4 h5 O _ z θ (O × O) u (kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 O O crO.1 crO.1).2.1 ((uc p _).comp (.inl _ _)) ((uc p _).comp (.inr _ _))
    ⟨(·, 1), 1, by fun_prop, .const 1, fun _ _ => (mul_one _).symm⟩ ⟨(1, ·), 1, by fun_prop, .const 1, fun _ _ => (mul_one _).symm⟩
  have pr : ∀ ψ ω : Pt p O, Continuous ψ → Continuous ω → ∀ y, ψ y * ω y ≠ 1 → ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles ω, ∃ s, IsCupProductPrimitive₂ ψ ω v c s := fun ψ ω cψ cω y n v s c t => by
    replace k := (k ⟨ψ.coprod ω, cψ.fst'.mul cω.snd'⟩ ψ ω (ψ.coprod_comp_inl ω).symm (ψ.coprod_comp_inr ω).symm).1 v s c t
    obtain ⟨i, hi⟩ : ∃ i, ψ (z i) * ω (z i) - 1 ≠ 0 := not_forall.1 fun q => n (mem_closed_subgroup_of_generators_mem₄ ub (ψ * ω).ker (isClosed_eq (cψ.mul cω) continuous_const) (fun i => sub_eq_zero.1 (q i)) y)
    obtain ⟨β, k⟩ : ∃ β, ∀ w, (∃ b, IsCupProductPrimitive₂ ψ ω v c b ∧ b ∘ z = w) ↔ SurfaceGroupOuterActions.mu ((ψ * ω) ∘ z - 1) w = β := ⟨_, k⟩
    obtain i | i := i
    · exact ((k (Pi.single (.inr i) (β / (ψ (z (.inl i)) * ω (z (.inl i)) - 1)))).2 (by simp [SurfaceGroupOuterActions.mu, Pi.single_apply, mul_div_cancel₀ _ hi])).imp fun _ => And.left
    · exact ((k (Pi.single (.inl i) (-(β / (ψ (z (.inr i)) * ω (z (.inr i)) - 1))))).2 (by simp [SurfaceGroupOuterActions.mu, Pi.single_apply, mul_div_cancel₀ _ hi])).imp fun _ => And.left
  clear k
  have kb : ∀ ψ : Pt p U, Continuous ψ → ∀ y, (∀ l : U →* Multiplicative ℤ_[p], Continuous l → l y = 1) → ψ y = 1 := fun ψ c y o => by
    obtain ⟨e, he⟩ := exists_evaluation_universalCharacter ub'
    rw [← (he ψ c).2, (((surfaceFoxMatrixProducts_of foxVectorStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 U h x' χ' h9 u').2.1 y).2.1).2 o, map_one]
  obtain ⟨y₀, n₀⟩ : ∃ y : U, ¬ ∀ l : U →* Multiplicative ℤ_[p], Continuous l → l y = 1 := by
    obtain ⟨l, c, w, -⟩ := FinitelyGeneratedFields.et_ex u'.2.1 1 0
    let i : Fin h := ⟨0, by have := u'.2.1.1; omega⟩
    exact ⟨x' (.inl i), fun n => by simpa [show (l (x' (.inl i))).toAdd = 1 from w i] using congrArg Multiplicative.toAdd (n l c)⟩
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ f1
  obtain ⟨_, _, s', _, y', θ', q'⟩ := id f1
  obtain ⟨S, S0, hS⟩ := (bf p _ _ y' θ' s' q'.1 q'.2.1 q'.2.2).2.1 _ (Th_and_of_isDomain t₁ t₂)
  exact eq_coboundaries_or_eq_cocycles_of_stable hQ le h9.1 crO.1 hO ph (fun _ => f3 _) hN nN pr (fun ψ => let ⟨_, _, _, _, x, _, q⟩ := fv_holds₂ ub; i1_fd x q.2.2 ψ) r₁ r₂ (insert y₀ S) (Finset.forall_mem_insert _ _ _ |>.2 ⟨n₀, S0⟩) ⟨_, Finset.mem_insert_self _ _⟩
    fun ψ m o => hS ψ m (kb ψ (IsLocallyConstant.continuous m)) fun y w => o y (Finset.mem_insert_of_mem w)
theorem loopsPreserveNoProperSubspace_of (h : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) (pa : PathsCompose) (ps : PS') : LoopsPreserveNoProperSubspace := TB_of_BF_of_PA_of_PS h.1 pa ps
end ProPGrothendieck.VirtuallySolubleAction
