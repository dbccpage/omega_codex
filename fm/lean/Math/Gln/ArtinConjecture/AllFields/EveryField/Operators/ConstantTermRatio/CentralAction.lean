import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.SmoothSetDistribution
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.WittLinearity
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.ConstantTermRatio.W
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec ArtinAllFields.Cx.Lc
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

theorem DiscreteQuotientSection.shift {Z Q A : Type} [CommGroup Z] [TopologicalSpace Z] [CommGroup Q] [Fintype Q] [CommRing A] (L : DiscreteQuotientSection Z Q) (χ : Q →* Aˣ) (φ : Z → A)
    (h : ∀ z w, L.π z = L.π w → φ z = φ w) (z) : χ (L.π z) * ∑ q, χ q * φ (L.σ q * z) = ∑ q, χ q * φ (L.σ q) := by
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (.mulLeft (L.π z)) _ _ fun q => by rw [h _ (L.σ (L.π z * q)) (by simp [L.sec, mul_comm])]; simp [mul_assoc]

variable (a b) in
structure Dat where
  β : Pole p (F.Idx a) × Pole p (F.Idx b)
  D : Pole p (F.Idx (a + b)) → Witt p
  row : IsRow F s β D
  f : GL (Fin (a + b)) K → Witt p
  I : Type
  [fin : Fintype I]
  f₁ : I → GL (Fin a) K → Witt p
  f₂ : I → GL (Fin b) K → Witt p
  cc : IsCc f
  inv : RadInv f
  cc₁ : ∀ i, IsCc (f₁ i)
  cc₂ : ∀ i, IsCc (f₂ i)
  eq : ∀ l, parabolicConstantTerm f l = ∑ i, f₁ i l.1 * f₂ i l.2

attribute [instance] Dat.fin

variable (a b) in
def cen₂ : (Z2 p)ˣ × (Z2 p)ˣ →* GL (Fin (a + b)) K := levi.comp ((cen a F).prodMap (cen b F))

namespace Dat
variable {F s} (d : Dat F s a b)

def act (z : (Z2 p)ˣ × (Z2 p)ˣ) : Dat F s a b :=
  ⟨d.β, d.D, d.row, fun g => d.f (g * cen₂ F a b z), d.I, fun i g => d.f₁ i (cen a F z.1 * g), fun i g => d.f₂ i (cen b F z.2 * g), cc_homeo d.cc (.mulRight _),
    fun m h g => by simp only [mul_assoc, d.inv m h], fun i => cc_homeo (d.cc₁ i) (.mulLeft _), fun i => cc_homeo (d.cc₂ i) (.mulLeft _), fun l => by
      have := d.eq (l * (cen a F z.1, cen b F z.2))
      simp only [parabolicConstantTerm, map_mul, ← mul_assoc, Prod.fst_mul, Prod.snd_mul, ← cen_comm] at this
      exact this⟩

instance : MulAction ((Z2 p)ˣ × (Z2 p)ˣ) (Dat F s a b) where
  smul z d := d.act z
  one_smul d := show d.act 1 = d by simp only [act, map_one, Prod.fst_one, Prod.snd_one, mul_one, one_mul]
  mul_smul z w d := show d.act _ = (d.act w).act z by
    unfold act
    congr 1
    · simp only [map_mul, mul_assoc]
    · simp only [mul_comm z, Prod.fst_mul, map_mul, mul_assoc]
    · simp only [mul_comm z, Prod.snd_mul, map_mul, mul_assoc]

variable {d} in
theorem smul_eq {z w : (Z2 p)ˣ × (Z2 p)ˣ} : z • d = w • d ↔ (∀ g, d.f (g * cen₂ F a b z) = d.f (g * cen₂ F a b w)) ∧
    (∀ i g, d.f₁ i (cen a F z.1 * g) = d.f₁ i (cen a F w.1 * g)) ∧ ∀ i g, d.f₂ i (cen b F z.2 * g) = d.f₂ i (cen b F w.2 * g) := by
  change d.act z = d.act w ↔ _
  refine (mk.injEq ..).to_iff.trans ?_
  simp only [heq_eq_eq, true_and]
  simp only [funext_iff]

theorem fixed : ∀ᶠ z in 𝓝 (1 : (Z2 p)ˣ × (Z2 p)ˣ), z • d = d := by
  have ca := CoefficientExtension₂.continuous_cen (N := a) F
  have cb := CoefficientExtension₂.continuous_cen (N := b) F
  filter_upwards [cc_fixed d.cc (cen₂ F a b) (ArtinAllFieldsProofs.BigCellConstantTerm.continuous_levi.comp (ca.prodMap cb)),
    (eventually_all.2 fun i => cc_fixed (d.cc₁ i) _ ca).prod_nhds (eventually_all.2 fun i => cc_fixed (d.cc₂ i) _ cb)] with z h k
  refine (smul_eq.2 ?_).trans (one_smul _ d)
  simp only [cen_comm, h, k.1, k.2]; simp

def M : E.𝔸 (Witt p) := ∑ i, mv F s S 0 (d.f₁ i) d.β.1 * mv F s S a (d.f₂ i) d.β.2

theorem exists_R : ∃ y, HasAdicSumModPowers (fun α => d.D α • mv F s S 0 d.f α) y := (existsUnique_wSum_smul_mu F s S _ ((isCont_cyc 0 d.cc).map _ (Weak.max_le (Witt p) E)) d.D).exists

def R : E.𝔸 (Witt p) := (d.exists_R S).choose

theorem weightedSum_centralAction : HasAdicSumModPowers (fun α => d.D α • mv F s S 0 d.f α) (d.R S) := (d.exists_R S).choose_spec

variable {Q : Type} [CommGroup Q] [Fintype Q] (L : DiscreteQuotientSection (Z2 p)ˣ Q)

theorem chr_split {A : Type} [Monoid A] (χ : Q × Q →* A) (q) : χ q = χ.comp (.inl ..) q.1 * χ.comp (.inr ..) q.2 := by simp [← map_mul]

variable (F) in
def av [Algebra (Witt p) Λ] (ϰ : Q →* Λˣ) (f : GL (Fin N) K → Witt p) (g : GL (Fin N) K) : Λ := ∑ q, ϰ q * algebraMap _ Λ (f (cen N F (L.σ q) * g))

variable [Algebra (Witt p) Λ]

theorem isCc_average (ϰ : Q →* Λˣ) {f : GL (Fin N) K → Witt p} (h : IsCc f) : IsCc (av F L ϰ f) := cc_comb _ _ fun _ => cc_homeo h (.mulLeft _)

theorem neb_av_of_isCc (ϰ : Q →* Λˣ) {f : GL (Fin N) K → Witt p} (h : IsCc f) (e : ∀ z w, L.π z = L.π w → ∀ g, f (cen N F z * g) = f (cen N F w * g)) :
    HasNebentypus₃ F (ϰ.comp L.π) (av F L ϰ f) := ⟨isCc_average L ϰ h, fun z g => by
  simpa only [av, map_mul, mul_assoc, MonoidHom.comp_apply] using L.shift ϰ (fun z => algebraMap _ Λ (f (cen N F z * g))) (fun z w k => congrArg _ (e z w k g)) z⟩

variable [Agree p Λ] (χ : Q × Q →* Λˣ)

theorem sum_M : ∑ q, (χ q).1 • E.spec (algebraMap (Witt p) Λ) ((L.sq.σ q • d).M S) =
    ∑ i, mv F s S 0 (av F L (χ.comp (.inl ..)) (d.f₁ i)) d.β.1 * mv F s S a (av F L (χ.comp (.inr ..)) (d.f₂ i)) d.β.2 := by
  have e {N} [NeZero N] {f : GL (Fin N) K → Witt p} (h : IsCc f) (ϰ : Q →* Λˣ) (n α) :
      mv F s S n (av F L ϰ f) α = ∑ q, (ϰ q).1 • E.spec (algebraMap (Witt p) Λ) (mv F s S n (fun g => f (cen N F (L.σ q) * g)) α) :=
    mv_comb F s S (fun q => (ϰ q).1) (fun q => cc_homeo h (.mulLeft (cen N F (L.σ q)))) n α
  rw [Finset.sum_congr rfl fun (i : d.I) _ => by rw [e (d.cc₁ i), e (d.cc₂ i), Finset.sum_mul_sum, ← Fintype.sum_prod_type'], Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [M, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_smul_comm, ← Units.val_mul, ← chr_split, map_mul]; rfl

open scoped Weak in
theorem sum_R (fx : L.sq.Fix d) {c} (h : IsRatio F s a b S ((χ.comp (.inl ..)).comp L.π) ((χ.comp (.inr ..)).comp L.π) c) :
    ∑ q, (χ q).1 • E.spec (algebraMap (Witt p) Λ) ((L.sq.σ q • d).R S) = c * ∑ q, (χ q).1 • E.spec (algebraMap (Witt p) Λ) ((L.sq.σ q • d).M S) := by
  rw [sum_M]
  have cc (q) := (L.sq.σ q • d).cc
  refine HasAdicSumModPowers.unique ?_ (h d.β d.D d.row (fun g => ∑ q, χ q * algebraMap _ Λ ((L.sq.σ q • d).f g)) d.I _ _ ⟨cc_comb _ _ cc, fun z g => ?_⟩
    (fun m k g => by simp only [Dat.inv _ m k])
    (fun i => neb_av_of_isCc L _ (d.cc₁ i) fun z w e => (smul_eq.1 (fx.eq (z := (z, z)) (w := (w, w)) (Prod.ext e e))).2.1 i)
    (fun i => neb_av_of_isCc L _ (d.cc₂ i) fun z w e => (smul_eq.1 (fx.eq (z := (z, z)) (w := (w, w)) (Prod.ext e e))).2.2 i) fun l => ?_)
  · simp only [mv_comb F s S (fun q => (χ q).1) cc, Finset.smul_sum]
    refine wSum_iff_hasSum.2 (hasSum_sum fun q _ => ?_)
    have := ((((L.sq.σ q • d).weightedSum_centralAction S).map (F := E.spec (algebraMap (Witt p) Λ)) (Weak.continuous_map _ _)).mul_left (algebraMap Λ _ (χ q))).hasSum
    simp only [Algebra.smul_def, map_mul, Edge.spec_algebraMap] at this ⊢
    exact this.congr_fun fun _ => mul_left_comm ..
  · refine .trans ?_ (L.sq.shift χ (fun z => algebraMap _ Λ ((z • d).f g)) (fun z w e => by rw [fx.eq e]) (z, z))
    refine congrArg₂ _ (congrArg Units.val (chr_split χ (L.π z, L.π z)).symm) (Finset.sum_congr rfl fun q _ => congrArg (fun g => (χ q).1 * algebraMap _ Λ (d.f g)) ?_)
    rw [mul_comm (L.sq.σ q), map_mul, ← mul_assoc, cen_comm, ← levi_cen]; rfl
  · rw [parabolicConstantTerm_comb _ _ cc, Finset.sum_congr rfl fun (i : d.I) _ => by rw [av, av, Finset.sum_mul_sum, ← Fintype.sum_prod_type'], Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Dat.eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_mul_mul_comm, ← Units.val_mul, ← chr_split, map_mul]; rfl

variable (F s N) in
theorem exists_test (n) (ϰ : Q →* Λˣ) : ∃ f : GL (Fin N) K → Witt p, IsCc f ∧ (∀ z, L.π z = 1 → ∀ g, f (cen N F z * g) = f g) ∧ ∃ α, IsUnit (mv F s S n (av F L ϰ f) α) := by
  obtain ⟨pr, c, e⟩ := GroupRingFactorisation.exists_continuous_center_equivariant (N := N) F
  have cc := GroupRingFactorisation.cc_ind ((L.sm.comp_continuous c).comp fun q => if q = L.π (pr 1) then (1 : Witt p) else 0)
  have one : 1 ∈ cpt K N := by simpa using GroupRingFactorisation.cen_mem (N := N) F 1
  refine ⟨_, cc, fun z h g => ?_, mv_unit F s S n (isCc_average L ϰ cc) (support_subset_iff'.2 fun g h => ?_) ?_⟩
  all_goals simp only [av, Set.indicator_apply, GroupRingFactorisation.cen_mul_mem, Function.comp_apply, e]
  · simp [h]
  · simp [h]
  · simp [one, L.sec]

open ArtinAllFieldsProofs.BigCellConstantTerm in
theorem bigFn_cen {B : Type} [AddCommGroup B] (φ : GL (Fin a) K × GL (Fin b) K → B) (z : (Z2 p)ˣ × (Z2 p)ˣ) (h : ∀ l : _ × _, φ (cen a F z.1 * l.1, cen b F z.2 * l.2) = φ l) (g) :
    bigFn φ (g * cen₂ F a b z) = bigFn φ g := by
  have n0 := KappaUniqueness.ofQuadraticIntegers_ne_zero F
  have n1 (z : (Z2 p)ˣ) : ‖ofUnramifiedQuadraticIntegers F z‖ = 1 := by simpa [GroupRingFactorisation.coe_cen] using (GroupRingFactorisation.cen_mem (N := 1) F z).2
  have un {n} (z : (Z2 p)ˣ) (X : SquareMatrix₁₃ n K) : IsUnit (ofUnramifiedQuadraticIntegers F z • X).det ↔ IsUnit X.det := by simp [n0]
  have tu {n} (z : (Z2 p)ˣ) {X : SquareMatrix₁₃ n K} (k : IsUnit X.det) : toU (ofUnramifiedQuadraticIntegers F z • X) = cen n F z * toU X := Units.ext <| by
    rw [toGeneralLinear_val _ ((un z X).2 k), Units.val_mul, toGeneralLinear_val _ k, GroupRingFactorisation.coe_cen, smul_mul_assoc, one_mul]
  have fl (X Y) : fL φ (ofUnramifiedQuadraticIntegers F z.1 • X) (ofUnramifiedQuadraticIntegers F z.2 • Y) = fL φ X Y := by
    simp only [fL, un]
    exact ite_congr rfl (fun k => by rw [tu _ k.1, tu _ k.2]; exact h (_, _)) fun _ => rfl
  have ri (z : (Z2 p)ˣ) (X) : ofUnramifiedQuadraticIntegers F z • X ∈ radInt K b a ↔ X ∈ radInt K b a := by
    simp only [radInt, Set.mem_setOf_eq, Matrix.smul_apply, smul_eq_mul, norm_mul, n1, one_mul]
  have e := blk_symm_eq (g * cen₂ F a b z)
  rw [Units.val_mul, map_mul, blk_symm_eq g, show (cen₂ F a b z).val = blk (fromBlocks (cen a F z.1).1 0 0 (cen b F z.2).1) from rfl, AlgEquiv.symm_apply_apply] at e
  simp only [fromBlocks_multiply, fromBlocks_inj, GroupRingFactorisation.coe_cen, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add] at e
  simp only [bigFn, ← e.1, ← e.2.1, ← e.2.2.1, ← e.2.2.2, un]
  by_cases u : IsUnit (bD g).det
  · have iv : (ofUnramifiedQuadraticIntegers F z.2 • bD g)⁻¹ = (ofUnramifiedQuadraticIntegers F z.2)⁻¹ • (bD g)⁻¹ := inv_eq_left_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ (n0 _), nonsing_inv_mul _ u])
    have ri' (X) : (ofUnramifiedQuadraticIntegers F z.2)⁻¹ • X ∈ radInt K b a ↔ X ∈ radInt K b a := by rw [← ri z.2, smul_inv_smul₀ (n0 _)]
    simp only [iv, Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ (n0 _), smul_inv_smul₀ (n0 _), ri, ri', ← smul_sub, fl]
  · simp only [u, false_and, if_false]

open ArtinAllFieldsProofs.BigCellConstantTerm in
theorem exists_unit (row : ∀ β : Pole p (F.Idx a) × Pole p (F.Idx b), ∃ D, IsRow F s β D) :
    ∃ d : Dat F s a b, L.sq.Fix d ∧ IsUnit (∑ q, (χ q).1 • E.spec (algebraMap (Witt p) Λ) ((L.sq.σ q • d).M S)) := by
  obtain ⟨f, c, e, α, u⟩ := exists_test F s a S L 0 (χ.comp (.inl ..))
  obtain ⟨f', c', e', α', u'⟩ := exists_test F s b S L a (χ.comp (.inr ..))
  obtain ⟨D, r⟩ := row (α, α')
  have := T2Space.r1Space (X := GL (Fin a) K × GL (Fin b) K)
  have cc : IsCc fun l : _ × _ => f l.1 * f' l.2 := ⟨(c.1.comp_continuous continuous_fst).mul (c'.1.comp_continuous continuous_snd),
    .of_support_subset_isCompact (IsCompact.prod c.2 c'.2) fun l h => ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩⟩
  refine ⟨⟨_, D, r, _, Unit, fun _ => f, fun _ => f', isCc_bigFn _ cc, radInv_bigFn _, fun _ => c, fun _ => c', fun l => (cosetSum_bigFn _ l).trans (by simp)⟩, fun z h => ?_, ?_⟩
  · specialize e z.1 (congrArg Prod.fst h)
    specialize e' z.2 (congrArg Prod.snd h)
    refine (smul_eq.2 ⟨fun g => ?_, by simp [e], by simp [e']⟩).trans (one_smul _ _)
    rw [map_one, mul_one]
    exact bigFn_cen _ z (fun l => by simp only [e, e']) g
  · rw [sum_M]
    have k {x : E.𝔸 Λ} (h : IsUnit x) : IsUnit (∑ _ : Unit, x) := by rwa [Fintype.sum_unique]
    exact k (u.mul u')

end Dat
end ArtinAllFields.EF.Op.ConstantTermRatio.W
