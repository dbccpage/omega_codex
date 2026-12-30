import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part11

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
open AbsoluteGrothendieck.L0 (Qb)
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {X : Mx (cy p K Ω) g n P E}
variable {Q : Subgroup P} {ψ : Q →* ℂ_[p]} {θ : ℂ_[p]} {B : Set P} {m : ℕ}
theorem k2_root (R : Type) [CommRing R] [Algebra R ℂ_[p]] (t : IsPrimitiveRoot θ (p ^ (m + 1))) : aeval θ (cyclotomic (p ^ (m + 1)) R) = 0 := by
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact t.isRoot_cyclotomic (pow_pos hp.out.pos _)
theorem finrank_adjoin_primitiveRoot_le (t : IsPrimitiveRoot θ (p ^ (m + 1))) : FiniteDimensional ℚ_[p] ℚ_[p]⟮θ⟯ ∧ finrank ℚ_[p] ℚ_[p]⟮θ⟯ ≤ p ^ m * (p - 1) := by
  have i : IsIntegral ℚ_[p] θ := ⟨_, cyclotomic.monic _ _, k2_root ℚ_[p] t⟩
  refine ⟨adjoin.finiteDimensional i, ?_⟩
  rw [adjoin.finrank i, ← Nat.totient_prime_pow_succ hp.out, ← natDegree_cyclotomic _ ℚ_[p]]
  exact natDegree_le_natDegree (minpoly.min _ _ (cyclotomic.monic _ _) (k2_root ℚ_[p] t))
def crossedHomZeros₂ {f} (a : f ∈ ContinuousTwistedCocycles ψ) : Subgroup Q where
  carrier := {y | f y = 0}
  one_mem' := by simpa using (IR.mem_Zc_iff_continuous_cocycle.1 a).2 1 1
  mul_mem' {x y} (u : f x = 0) (v : f y = 0) := by simpa [u, v] using (IR.mem_Zc_iff_continuous_cocycle.1 a).2 x y
  inv_mem' {x} (u : f x = 0) := by
    have o : f 1 = 0 := by simpa using (IR.mem_Zc_iff_continuous_cocycle.1 a).2 1 1
    simpa [u, o, eq_comm] using (IR.mem_Zc_iff_continuous_cocycle.1 a).2 x⁻¹ x
theorem k2_zero {J : Set P} (hJ : (Q : Set P) = closure (Subgroup.closure J)) {f} (a : f ∈ ContinuousTwistedCocycles ψ) (z : ∀ y : Q, y.1 ∈ J → f y = 0) (y : Q) : f y = 0 := by
  have le : Subgroup.closure J ≤ (crossedHomZeros₂ a).map Q.subtype := (Subgroup.closure_le _).2 fun s u => ⟨⟨s, hJ.ge (subset_closure (Subgroup.subset_closure u))⟩, z _ u, rfl⟩
  have : y ∈ closure (crossedHomZeros₂ a : Set Q) := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    exact closure_mono le (hJ.le y.2)
  exact (isClosed_eq (IR.mem_Zc_iff_continuous_cocycle.1 a).1 continuous_const).closure_subset this
theorem k2_cob (c : Continuous ψ) (B : Set P) : (fun y => ψ y - 1) ∈ crossedHomsVanishingInKernel ψ B := ⟨IR.mem_Zc_iff_continuous_cocycle.2 ⟨c.sub continuous_const, fun u v => by rw [map_mul]; ring⟩, fun y _ o => by simp [o]⟩
theorem k2_det (c : Continuous ψ) {J : Finset P} (hJ : (Q : Set P) = closure (Subgroup.closure (J : Set P))) : ∃ k : J → ψ.ker, ∀ l : crossedHomKernelRestrictions ψ θ B, (∀ s, l.1 (k s) = 0) → l = 0 := by
  let j : J → Q := fun s => ⟨s, hJ.ge (subset_closure (Subgroup.subset_closure s.2))⟩
  by_cases o : ∀ y, ψ y = 1
  · refine ⟨fun s => ⟨j s, o _⟩, ?_⟩
    rintro ⟨_, v, f, a, rfl⟩ z
    exact Subtype.ext (funext fun y => k2_zero hJ a.1 (fun y u => z ⟨y, u⟩) _)
  push Not at o
  obtain ⟨w, hw⟩ := o
  have k : ∀ y, ψ (y * w * (w * y)⁻¹) = 1 := fun y => by rw [map_mul, map_mul, mul_comm (ψ y), ← map_mul, ← map_mul, mul_inv_cancel, map_one]
  refine ⟨fun s => ⟨_, k (j s)⟩, ?_⟩
  rintro ⟨_, v, f, a, rfl⟩ z
  have b := sub_mem (Submodule.smul_mem _ (ψ w - 1) a.1) (Submodule.smul_mem _ (f w) (k2_cob c B).1)
  refine Subtype.ext (funext fun y => ?_)
  have := k2_zero hJ b (fun y u => by
    have h1 : f (y * w * (w * y)⁻¹) = 0 := z ⟨y, u⟩
    have h2 := (IR.mem_Zc_iff_continuous_cocycle.1 a.1).2 (y * w * (w * y)⁻¹) (w * y)
    rw [inv_mul_cancel_right, h1, k, (IR.mem_Zc_iff_continuous_cocycle.1 a.1).2, (IR.mem_Zc_iff_continuous_cocycle.1 a.1).2] at h2
    change (ψ w - 1) * f y - f w * (ψ y - 1) = 0
    linear_combination -h2) y.1
  change (ψ w - 1) * f y - f w * (ψ y - 1) = 0 at this
  rw [show ψ y = 1 from y.2] at this
  simpa [sub_ne_zero.2 hw] using this
theorem k2_rank (t : IsPrimitiveRoot θ (p ^ (m + 1))) (c : Continuous ψ) {J : Finset P} (hJ : (Q : Set P) = closure (Subgroup.closure (J : Set P))) :
    FiniteDimensional ℚ_[p] (crossedHomKernelRestrictions ψ θ B) ∧ finrank ℚ_[p] (crossedHomKernelRestrictions ψ θ B) ≤ J.card * (p ^ m * (p - 1)) := by
  obtain ⟨k, hk⟩ := k2_det (θ := θ) (B := B) c hJ
  obtain ⟨_, r⟩ := finrank_adjoin_primitiveRoot_le t
  let T : crossedHomKernelRestrictions ψ θ B →ₗ[ℚ_[p]] J → ℚ_[p]⟮θ⟯ := ⟨⟨fun l s => ⟨l.1 (k s), l.2.1 _⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have i : Injective T := (injective_iff_map_eq_zero T).2 fun l u => hk l fun s => congrArg Subtype.val (congrFun u s)
  refine ⟨.of_injective T i, (T.finrank_le_finrank_of_injective i).trans ?_⟩
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe]
  exact Nat.mul_le_mul_left _ r
theorem k2_mono {W V : Type} [AddCommGroup W] [Module ℚ_[p] W] [AddCommGroup V] [Module ℚ_[p] V] {G G' : Set (End ℚ_[p] W × End ℚ_[p] V)} {d} (le : G ⊆ G') (a : S.NoPairEquivariantMap G d) : S.NoPairEquivariantMap G' d :=
  fun n U j k => a n U j fun w u => ⟨(k w u).1, fun b v => (k w u).2 b (le v)⟩
theorem k2_d (ψ : Q →* ℂ_[p]) (θ : ℂ_[p]) (B : Set P) : ∃ d : End ℚ_[p] (crossedHomKernelRestrictions ψ θ B), ∀ l y, (d l).1 y = θ⁻¹ * l.1 y :=
  (k2_op (.id Q) continuous_id (fun _ => rfl) (fun _ u => u) (inv_mem (mem_adjoin_simple_self _ θ))).imp fun _ h l y => h l y y rfl
theorem smul_end_eq_iff_eq_inv_mul {V : Submodule ℚ_[p] (ψ.ker → ℂ_[p])} (z : θ ≠ 0) (d : End ℚ_[p] V) : (∀ l, θ • (d l).1 = l.1) ↔ ∀ l y, (d l).1 y = θ⁻¹ * l.1 y :=
  forall_congr' fun _ => funext_iff.trans (forall_congr' fun _ => (eq_inv_mul_iff_mul_eq₀ z).symm)
theorem k2_cnt [Pf P] [Pf E] (pg : S.FewTwistsHaveMap) (t : IsPrimitiveRoot θ (p ^ (m + 1))) (cψ : Continuous ψ) {J : Finset P} (hJ : (Q : Set P) = closure (Subgroup.closure (J : Set P))) (Z : S.BoundedHomSpace₂ p) (τ : padicAbsGaloisGroup p)
    {e} (he : e ∈ characterStabilizer₅ X ψ) (A : Finset ℕ) (c : ℕ → ℂ_[p]) (c1 : ∀ s, c s ^ p ^ (m + 1) = 1) (ci : ∀ s ∈ A, ∀ s' ∈ A, c s = c s' → s = s') (Γ : ℕ → Set (padicAbsGaloisGroup p × E × ℂ_[p]))
    (lf : ∀ σ ∈ Z.H, ∃ e' ∈ characterStabilizer₅ X ψ, ∀ s ∈ A, (σ, e', 1) ∈ Γ s) (bad : ∀ s ∈ A, ¬ NoTripleEquivariantMap X θ Z (crossedHomKernelRestrictions ψ θ ∅) (insert (τ, e, c s) (Γ s))) : A.card ≤ 2 * J.card := by
  classical
  have z : θ ≠ 0 := t.ne_zero (pow_ne_zero _ hp.out.ne_zero)
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨_, rk⟩ := k2_rank (B := ∅) t cψ hJ
  obtain ⟨d, hd⟩ := k2_d ψ θ ∅
  have dn : ∀ (n : ℕ) l y, ((d ^ n) l).1 y = θ⁻¹ ^ n * l.1 y := fun n => by
    induction n with
    | zero => simp
    | succ n i => intro l y; rw [pow_succ, End.mul_apply, i, hd, pow_succ, mul_assoc]
  have ex : ∀ e ∈ characterStabilizer₅ X ψ, ∃ T : End ℚ_[p] (crossedHomKernelRestrictions ψ θ ∅), k2A X e 1 T ∧ Commute T d ∧ Bijective T := fun e u => by
    obtain ⟨T, h⟩ := k2_ex (θ := θ) (B := ∅) u (fun _ _ _ => Iff.rfl) (one_mem _)
    have i : Injective T := (injective_iff_map_eq_zero T).2 fun l o => Subtype.ext (funext fun x => by
      obtain ⟨y, k⟩ := k2_post u x
      simpa [o, eq_comm] using h l x y k)
    refine ⟨T, h, LinearMap.ext fun l => Subtype.ext (funext fun y => ?_), i, LinearMap.injective_iff_surjective.1 i⟩
    obtain ⟨x, k⟩ := k2_pre u y
    rw [End.mul_apply, End.mul_apply, h _ x y k, hd, hd, h _ x y k, one_mul, one_mul]
  obtain ⟨s₀, s1, s2, s3⟩ := ex e he
  choose! ε e1 e2 using lf
  choose! G g1 g2 using ex
  choose ν n1 n2 using fun s => t.inv.eq_pow_of_pow_eq_one (c1 s)
  have ae : ∀ q : ℤ[X], ∀ l y, ((aeval d q) l).1 y = aeval θ⁻¹ q * l.1 y := fun q l y => by
    induction q using Polynomial.induction_on' with
    | add a b u v => simp [u, v, add_mul]
    | monomial n a => simp [aeval_monomial, dn, mul_assoc]
  rw [← Finset.card_image_of_injOn (f := ν) fun s u s' v k => ci s u s' v (by rw [← n2, k, n2])]
  refine pg p Z _ (fun σ => G (ε σ)) d s₀ (Z.t τ) m _ _ (LinearMap.ext fun l => Subtype.ext (funext fun y => ?_)) s2 s3 (fun σ u => g2 _ (e1 σ u)) rk fun n u' => ?_
  · rw [ae, k2_root ℤ t.inv, zero_mul]
    rfl
  obtain ⟨s, u, rfl⟩ := Finset.mem_image.1 u'
  refine ⟨n1 s, fun k => bad s u fun d' h => ?_⟩
  obtain rfl : d' = d := LinearMap.ext fun l => Subtype.ext (funext fun y => ((smul_end_eq_iff_eq_inv_mul z d').1 h l y).trans (hd l y).symm)
  refine k2_mono ?_ k
  rintro _ (rfl | ⟨σ, v, rfl⟩)
  · exact ⟨_, .inl rfl, rfl, fun l x y a => by rw [End.mul_apply, dn, s1 l x y a, n2, one_mul]⟩
  · exact ⟨_, .inr (e2 σ v s u), rfl, g1 _ (e1 σ v)⟩
theorem k2_join [Pf P] [Pf E] (nx : S.TwoPieceStatement) (z0 : θ ≠ 0) {R : Fin 2 → Subgroup P} (le : ∀ k, R k ≤ Q) (inj : ∀ f ∈ crossedHomsVanishingInKernel ψ B, (∀ k (y : Q), y.1 ∈ R k → ψ y = 1 → f y = 0) → ∀ y, ψ y = 1 → f y = 0)
    (Z : S.BoundedHomSpace₂ p) {G : Set (padicAbsGaloisGroup p × E × ℂ_[p])} {G' : Fin 2 → Set (padicAbsGaloisGroup p × E × ℂ_[p])} (h1 : ∀ k, ∀ z ∈ G, ∃ e ∈ characterStabilizer₅ X (ψ.comp (Subgroup.inclusion (le k))), ∃ q : Q, z.2.1 = e * X.j q)
    (h2 : ∀ k, ∀ z' ∈ G' k, z'.2.1 ∈ characterStabilizer₅ X (ψ.comp (Subgroup.inclusion (le k))) ∧ ∃ z ∈ G, z.1 = z'.1 ∧ z.2.1 ∈ characterStabilizer₅ X ψ ∧ ActionSetCondition X z.2.1 B ∧ z.2.2 ∈ ℚ_[p]⟮θ⟯ ∧ ∃ q : Q, z.2.1 = z'.2.1 * X.j q ∧ z.2.2 = ψ q * z'.2.2)
    (h3 : ∀ k, NoTripleEquivariantMap X θ Z (crossedHomKernelRestrictions (ψ.comp (Subgroup.inclusion (le k))) θ ∅) (G' k)) : NoTripleEquivariantMap X θ Z (crossedHomKernelRestrictions ψ θ B) G := by
  intro d hd
  have nz : ∀ q, ψ q ≠ 0 := fun q => ((Group.isUnit q).map ψ).ne_zero
  choose φ hφ using fun k => k2_op (θ := θ) (B := B) (B' := ∅) (ψ' := ψ.comp (Subgroup.inclusion (le k))) (Subgroup.inclusion (le k)) (continuous_subtype_val.subtype_mk _) (fun _ => rfl) (fun _ u => u.elim) (one_mem _)
  have v : ∀ k l y, (φ k l).1 y = l.1 ⟨Subgroup.inclusion (le k) y.1, y.2⟩ := fun k l y => (hφ k l ⟨Subgroup.inclusion (le k) y.1, y.2⟩ y rfl).trans (one_mul _)
  choose d' hd' using fun k => k2_d (ψ.comp (Subgroup.inclusion (le k))) θ ∅
  refine nx p Z.E _ (fun k => crossedHomKernelRestrictions (ψ.comp (Subgroup.inclusion (le k))) θ ∅) φ _ d _ d' ?_ fun k => ⟨?_, ?_, ?_, h3 k (d' k) ((smul_end_eq_iff_eq_inv_mul z0 _).2 (hd' k))⟩
  · rintro ⟨_, a, f, u, rfl⟩ o
    refine Subtype.ext (funext fun y => inj f u (fun k x b c => ?_) y y.2)
    exact (v k ⟨_, a, f, u, rfl⟩ ⟨⟨x, b⟩, c⟩).symm.trans (by rw [o k]; rfl)
  · refine LinearMap.ext fun l => Subtype.ext (funext fun y => ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hd', v, v, (smul_end_eq_iff_eq_inv_mul z0 d).1 hd]
  · rintro a ⟨z, u, -, w⟩ l o
    obtain ⟨e, e1, q, e2⟩ := h1 k z u
    refine Subtype.ext (funext fun y => ?_)
    obtain ⟨x, b⟩ := k2_pre e1 y
    have := k2_cmp (le k) q (e2 ▸ w : k2A X (e * X.j q) z.2.2 a.2) l x y b
    rw [← v, ← v, o] at this
    simpa [nz] using this
  · rintro b ⟨z', u', b1, w'⟩
    obtain ⟨e1, z, u, z1, z2, z3, z4, q, z5, z6⟩ := h2 k z' u'
    obtain ⟨T, hT⟩ := k2_ex z2 z3 z4
    refine ⟨(Z.t z.1, T), ⟨z, u, rfl, hT⟩, by rw [b1, z1], LinearMap.ext fun l => Subtype.ext (funext fun y => ?_)⟩
    obtain ⟨x, c⟩ := k2_pre e1 y
    have := k2_cmp (le k) q (z5 ▸ hT : k2A X (z'.2.1 * X.j q) z.2.2 T) l x y c
    rw [← v, ← v, z6, mul_assoc] at this
    exact (mul_left_cancel₀ (nz q) this).trans (w' _ x y c).symm
end ProPGrothendieck.MotivicMarkedExtensions.G
