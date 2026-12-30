import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.FiniteSlope
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.Eigenvalues
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.An.SmallSlope
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory _root_.ArtinAllFields.Cx Sh
variable {p N : ℕ} [Fact p.Prime] [NeZero N] (e : ℕ) (𝒱 : Weight N) (hN : 2 ≤ N)

theorem KillsCohomology₄.to_cone {R G : Type} [CommRing R] [Group G] {A : RepCochainComplex R G} {u : R} (h : KillsCohomology₄ u A) (B : RepCochainComplex R G) : ∃ f : A ⟶ CochainComplex.mappingCone (𝟙 B), IsIsogenyQuasiIsoUpToScalar u f := by
  have : KillsCohomology₄ (1 : R) (CochainComplex.mappingCone (𝟙 B)) := ac_cone.2 fun i x y _ t => ⟨y, 0, (one_smul ..).trans (eq_neg_of_add_eq_zero_left t), by rw [one_smul, map_zero, add_zero]; rfl⟩
  exact ⟨0, one_mul u ▸ (h.cone this 0).qIsog⟩

section
variable {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] (V : Places p K)

theorem ind_congr (M : ∀ u, LocalMonoidModule N R (V.𝒦 u)) (A : ∀ u, GL (Fin N) (V.𝒦 u) → Module.End R (M u).M) (h : ∀ u, ∀ g ∈ iwahoriSubgroup₈ _ N, (M u).A g = A u g) :
    V.ind M = V.ind fun u => ⟨(M u).M, A u⟩ :=
  congrArg (fun F : V.J N → ∀ u, Module.End R (M u).M => (compactInductionFunctor R V.set (V.J N)).obj (.of (X := ⨂[R] u, (M u).M) (Classical.epsilon fun ρ => ∀ g, ρ g = PiTensorProduct.map (F g))))
    (funext₂ fun (g : V.J N) u => h u _ (V.loc_J g⁻¹ u))

theorem coef_pow (u) : ∃ g : ℕ, ∀ (R : Type) [CommRing R], (coef V e (u, (0 : Fin N)) * V.q u ^ ∑ i, 𝒱.hw i : R) = p ^ g := by
  obtain ⟨f, h⟩ := q_pow (V.unif u)
  simp only [coef, h, Nat.cast_pow, ← pow_mul, ← pow_add]
  exact ⟨_, fun _ _ => rfl⟩

theorem slope_dichotomy {E : PField p} {B : EveryFieldAutomorphy.Dom E} (b : B.Pt) {u} {j : NormalClosureIntegers (V.𝒦 u) →+* B} (hj : ∀ a, b.f (j a) = a) {x : V.ι → Fin N → B} {c : ℕ} (hx : ∀ a, x u a ∣ p ^ c)
    (sm : ‖b.f (x u 0)‖ * ‖(V.ϖ u).val‖ < ‖(p ^ e * V.q u ^ (𝒱.hw 0 + (0 : Fin N).rev) : PadicAlgCl p)‖) :
    (∃ (m n : ℕ) (r : B), root x (u, ⟨1, hN⟩) ^ m ∣ p ^ n ∧ b.f ((coef V e (u, ⟨1, hN⟩) * j (least (V.q u) 𝒱 (V.ϖ u))) ^ m) = b.f (p * root x (u, ⟨1, hN⟩) ^ m * r)) ∨
      ∃ (m : ℕ) (r : B), b.f (root x (u, 0) ^ m) = b.f (p * (coef V e (u, (0 : Fin N)) * V.q u ^ ∑ i, 𝒱.hw i) ^ m * r) := by
  obtain ⟨g, hg⟩ := coef_pow e 𝒱 V u
  refine (le_or_gt _ _).imp (fun le => ?_) (order_dvd b (hg B).dvd)
  have d : root x (u, ⟨1, hN⟩) ∣ _ := (Finset.prod_dvd_prod_of_dvd _ _ fun a _ => hx a).trans (Finset.prod_pow_eq_pow_sum ..).dvd
  refine (order_dvd b d (a := coef V e (u, ⟨1, hN⟩) * j (least (V.q u) 𝒱 (V.ϖ u))) ?_).imp fun m ⟨r, h⟩ => ⟨_, r, (pow_dvd_pow_of_dvd d m).trans (pow_mul ..).symm.dvd, h⟩
  have sp {M : Type} [CommMonoid M] (f : Fin N → M) : ∏ i ∈ .Ici 0, f i = f 0 * ∏ i ∈ .Ici ⟨1, hN⟩, f i := by
    rw [ici_one hN, Finset.filter_ne', Finset.mul_prod_erase _ _ (Finset.mem_univ _), Finset.eq_univ_of_forall (s := .Ici 0) (by simp)]
  rw [coef_eq, root, sp, sp, ← coef_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), ← Finset.filter_ne', b.f.map_mul (x _ _), norm_mul] at le
  refine lt_of_mul_lt_mul_left (lt_of_lt_of_le ?_ le) (norm_nonneg _)
  obtain ⟨f, h⟩ := q_pow (V.unif u)
  have pos : 0 < ‖((coef V e (u, ⟨1, hN⟩) * V.q u ^ ∑ i with i ≠ 0, 𝒱.hw i : ℕ) : PadicAlgCl p)‖ :=
    norm_pos_iff.2 (Nat.cast_ne_zero.2 (by have := NeZero.pos p; rw [coef, h]; positivity))
  have := mul_lt_mul_of_pos_right sm pos
  rw [b.f.map_mul, hj, norm_mul, norm_least (V.unif u), pow_succ, pow_mul, ← norm_q (V.unif u), Subring.coe_natCast]
  simp only [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, norm_mul, norm_pow, pow_add] at this ⊢
  linarith

variable (k : V.ι → ℤ) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) {𝒲 : ∀ u, Emb p (V.𝒦 u) → Weight N} {B : ∀ u, GL (Fin N) (V.𝒦 u) → Matrix (∀ σ, (𝒲 u σ).d) (∀ σ, (𝒲 u σ).d) (NormalClosureIntegers (V.𝒦 u))}
  (h : ∀ u, IsExtendedAlgebraicAction (𝒲 u) (B u))
include h

theorem ind_mat : (V.ind fun u => mat (k u) (j u) (B u)) = V.ind fun u => .rows' (𝒲 u) (k u) (j u) :=
  (ind_congr V (fun u => mat (k u) (j u) (B u)) (fun u => (LocalMonoidModule.rows' (𝒲 u) (k u) (j u)).A) fun u g m =>
    congrArg (fun b : Matrix (∀ σ, (𝒲 u σ).d) (∀ σ, (𝒲 u σ).d) (NormalClosureIntegers (V.𝒦 u)) => (j u (normUnitPart (g.val.det ^ k u)) • (Matrix.map b (j u)).vecMulLinear :)) ((h u).eq g m)).trans (congrArg V.ind (funext fun _ => rfl))

theorem nonempty_baseChange_test_mat (nil : IsNilpotent (p : R)) (x) (f : R →+* R') :
    Nonempty (ComplexBaseChangeData f (V.test (fun u => mat (k u) (j u) (B u)) e x) (V.test (fun u => mat (k u) (f.comp (j u)) (B u)) e fun u i => f (x u i))) :=
  have a := good fun u => (h u).nice (k u) (j u) nil
  have g := good fun u => (h u).nice (k u) (f.comp (j u)) (by simpa using nil.map f)
  have b (u) := baseChangeMatrix (k u) (j u) (B u) f
  (a.exists_baseChange_comm_map e x a g g b b (fun _ => .id) (fun _ _ _ => rfl) (fun _ => .id) (fun _ _ _ => rfl) fun _ _ => rfl).nonempty
end

variable {Q : ArtinSoluble.ImagQuad p} {F : Fld Q} {D : Sh.Num F} {S : F.Lev} (V : Places p D.K) (k : V.ι → ℤ) (hp : 2 < p) (le : V.set ⊆ wild p _) {w : ℕ}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {ξ : StageRingProduct R →+* PadicAlgCl p} {y : Datum N (StageRingProduct R) S} (ok : y.Ok) (ae : FactorsThroughGerm ξ) {𝒲 : ∀ u, Emb p (V.𝒦 u) → Weight N}

variable (N) in
abbrev full : Sh.Blk N N D.K := ⟨V.set, 0, by simp⟩

include hp le ok ae

theorem oc_full_test_mat_of_test_crit {B : ∀ u, GL (Fin N) (V.𝒦 u) → Matrix (∀ σ, (𝒲 u σ).d) (∀ σ, (𝒲 u σ).d) (NormalClosureIntegers (V.𝒦 u))} (h : ∀ u, IsExtendedAlgebraicAction (𝒲 u) (B u))
    (j : ∀ (i : StageIndex₂) u, NormalClosureIntegers (V.𝒦 u) →+* R i.1) (w' : StageRingProduct R) (x : ∀ i : StageIndex₂, V.ι → Fin N → R i.1)
    (st : ∀ u, ∃ c : ℕ, ∀ i, ∃ φ, IsMonoidEquivariant (mat (k u) (j i u) (B u)) (V.crit 𝒱 k (j i) (w' i) u) φ ∧ Steep _ _ φ 1 (V.ϖ u) (p ^ c) (j i u (least (V.q u) 𝒱 (V.ϖ u))))
    (d : ∀ u, (∃ m n : ℕ, ∀ i, root (x i) (u, ⟨1, hN⟩) ^ m ∣ p ^ n ∧ p * root (x i) (u, ⟨1, hN⟩) ^ m ∣ (coef V e (u, ⟨1, hN⟩) * j i u (least (V.q u) 𝒱 (V.ϖ u))) ^ m) ∨
      ∃ m : ℕ, ∀ i : StageIndex₂, (p * (coef V e (u, (0 : Fin N)) * V.q u ^ ∑ i, 𝒱.hw i) ^ m : R i.1) ∣ root (x i) (u, 0) ^ m)
    {ι : Type} {t : ι → _} {T} (o : EigensystemOccurs₃ t ξ y (full N V) T fun i => V.test (V.crit 𝒱 k (j i) (w' i)) e (x i)) :
    EigensystemOccurs₃ t ξ y (full N V) T fun i => V.test (fun u => mat (k u) (j i u) (B u)) e (x i) := by
  have nil (j) := (ok.ring j).nil
  have a : IsTower V.set fun i => V.test (fun u => mat (k u) (j i u) (B u)) e (x i) := (V.isTest_mat k e nil j x h Finset.univ.toList).isTower D
  have b := (V.isTest_crit 𝒱 k e nil j w' x hp).isTower D
  by_contra no
  replace d := fun u => (d u).resolve_right fun ⟨m, d⟩ => no <| by
    obtain ⟨g, hg⟩ := coef_pow e 𝒱 V u
    refine .cone (fun _ => 𝟙 _) ((oc_iff_of_qIsog (B := full N V) ok le ae b (RankInduction₂.InductionComplexes.isTower_cone a a fun _ => 𝟙 _) (g * m * 2 ^ (Fintype.card (V.ι × Fin N) - 1)) fun i => KillsCohomology₄.to_cone ?_ _).1 o)
    obtain ⟨c, hc⟩ := centre (s := V.s u) (𝒱 := 𝒱) (k u) (j i u) hp (nil _) (V.unif u) (w' i)
    rw [pow_mul, pow_mul, ← hg]
    exact ac_test e (x i) (nil _) (V.good_crit 𝒱 k (j i) hp (nil _) (w' i)) hc (d i)
  choose m n d using d
  choose c φ eq st using st
  obtain ⟨c', H⟩ := SmallSlope.classical V e ⟨1, hN⟩ c m n .univ
  exact no ((oc_iff_of_qIsog (B := full N V) ok le ae a b c' fun i => ⟨_, H (nil _) (x i) (fun u => j i u (least (V.q u) 𝒱 (V.ϖ u))) (fun u _ => d u i) (φ · i) (fun u => (h u).nice (k u) (j i u) (nil _))
    (nice_crit V 𝒱 k hp (nil _) (j i) (w' i)) (eq · i) (fun u => absurd (Finset.mem_univ u)) fun u _ => st u i⟩).2 o)

include hN in
theorem control (dv : (p : ℤ) ^ 2 - 1 ∣ (w : ℤ)) (hw : ∀ u σ, (𝒲 u σ).hw = 𝒱.hw + Pi.single 0 (ell (V.s u) w σ)) {E : PField p} {Λ : EveryFieldAutomorphy.Dom E} (b : Λ.Pt) (r : ∀ n, Λ →+* R n)
    {R' : ℕ → Type} [∀ j, CommRing (R' j)] [st : ∀ j, IsSt p (R' j)] (φ : ∀ n, R n →+* R' n) {ξ' : StageRingProduct R' →+* _} (ae' : FactorsThroughGerm ξ') (hξ : ξ = ξ'.comp (sqMap (R := R) fun i => φ i.1))
    (ker : ∀ a a', b.f a = b.f a' → ∀ n, φ n (r n a) = φ n (r n a')) {j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* Λ} (hj : ∀ u a, b.f (j u a) = a) {w' : Λ} (ew : b.f w' = w)
    (x : V.ι → Fin N → Λ) {c : ℕ} (hx : ∀ u a, x u a ∣ p ^ c) (sm : ∀ u, ‖b.f (x u 0)‖ * ‖(V.ϖ u).val‖ < ‖(p ^ e * V.q u ^ (𝒱.hw 0 + (0 : Fin N).rev) : PadicAlgCl p)‖) {θ}
    (o : Eig ξ y (full N V) (fun i => V.test (V.crit 𝒱 k (fun u => (r i.1).comp (j u)) (r i.1 w')) e fun u a => r i.1 (x u a)) θ) :
    Eig ξ y (full N V) (fun i => Sh.one.obj (V.ind fun u => .rows' (𝒲 u) (k u) ((r i.1).comp (j u)))) θ := by
  have nil (j) := (ok.ring j).nil
  have (n : ℕ) : Algebra ℤ_[p] (R' n) := ((φ n).comp (algebraMap ℤ_[p] _)).toAlgebra
  choose B h hB using fun u => exists_B hp dv (hw u)
  have tc := (V.isTest_crit 𝒱 k e nil (fun i u => (r i.1).comp (j u)) (fun i => r i.1 w') (fun i u a => r i.1 (x u a)) hp).isTower D
  obtain ⟨_, sc⟩ := V.isSlope_crit 𝒱 k e nil (fun i u => (r i.1).comp (j u)) (fun i => r i.1 w') (fun i u a => r i.1 (x u a)) hp hN (c := c) fun i u a => by
    simpa only [map_pow, map_natCast] using map_dvd (r i.1) (hx u a)
  have tm (l) := (V.isTest_mat k e nil (fun i u => (r i.1).comp (j u)) (fun i u a => r i.1 (x u a)) h l).isTower D
  have sl := V.isSlope_mat k e nil (fun i u => (r i.1).comp (j u)) (fun i u a => r i.1 (x u a)) h
  rw [← pow_zero p] at sl
  replace o := (oc_iff_oc_baseChange (B := full N V) ok le tc sc ae' hξ fun i => V.nonempty_baseChange_critical_test 𝒱 k e _ _ hp (nil _) (φ i.1) _).1 ((eig_iff (B := full N V) ok le tc sc ae).1 o)
  replace o := oc_full_test_mat_of_test_crit e 𝒱 hN V k hp le (map_ok (R' := R') ok fun i => φ i.1) ae' h (fun i u => (φ i.1).comp ((r i.1).comp (j u))) (fun i => φ i.1 (r i.1 w'))
    (fun i u a => φ i.1 (r i.1 (x u a))) (fun u => ?_) (fun u => ?_) o
  · replace o := (oc_iff_oc_baseChange (B := full N V) ok le (tm Finset.univ.toList) (sl _) ae' hξ fun i => nonempty_baseChange_test_mat e V k (fun u => (r i.1).comp (j u)) h (nil _) (fun u a => r i.1 (x u a)) (φ i.1)).2 o
    replace o := EigensystemOccurs₃.cones _ _ o
    replace o := (eig_iff (B := full N V) ok le (tm []) (sl []) ae).2 o
    exact (congrArg (Eig ξ y (full N V) · θ) (funext fun i : StageIndex₂ => congrArg Sh.one.obj (ind_mat V k (fun u => (r i.1).comp (j u)) h))).mp o
  · choose F hF using exists_crit_eq_algebraicCoefficient hp (hw u)
    have z (n) : φ n (r n w') = w := by simpa only [map_natCast] using ker w' w (by rw [ew, map_natCast]) n
    obtain ⟨c, s⟩ := steep_comparisonMap (k u) hp hF dv (hw u) (V.unif u)
    exact ⟨c, fun i => ⟨_, eqvt_toC_of_isNilpotent (k u) _ hp hF (hB u) (st _).nil (z _), s _ (B u) (z _)⟩⟩
  · have dv {a l t} (h : b.f a = b.f (l * t)) (n) : φ n (r n l) ∣ φ n (r n a) := ker _ _ h n ▸ map_dvd _ (map_dvd _ (dvd_mul_right l t))
    obtain ⟨m, n, _, d, l⟩ | ⟨m, _, l⟩ := slope_dichotomy e 𝒱 hN V b (hj u) (hx u) (sm u)
    · refine .inl ⟨m, n, fun i => ?_⟩
      simpa only [root, RingHom.map_pow, RingHom.map_mul, map_natCast, map_prod, RingHom.comp_apply] using And.intro (map_dvd (φ i.1) (map_dvd (r i.1) d)) (dv l i.1)
    · exact .inr ⟨m, fun i => by simpa only [root, RingHom.map_pow, RingHom.map_mul, map_natCast, map_prod] using dv l i.1⟩

end ArtinAllFields.EF.An.SmallSlope
