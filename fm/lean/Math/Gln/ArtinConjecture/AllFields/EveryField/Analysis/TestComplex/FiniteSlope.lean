import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.ComparisonMap
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.CriticalModule
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportDefs
noncomputable section
open scoped Classical Polynomial TensorProduct
namespace ArtinAllFields.EF.An.Places
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory _root_.ArtinAllFields.Cx Sh
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] (V : Places p K) (𝒱 : Weight N) (k : V.ι → ℤ) (e : ℕ)

theorem classical (hp : 2 < p) (hN : 2 ≤ N) (m : ℕ) : ∃ c : ℕ, ∀ (R : Type) [CommRing R], IsNilpotent (p : R) → ∀ (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (x : V.ι → Fin N → R),
    (∀ u, p * (∏ i with i ≠ 0, x u i) ^ m ∣ (j u (integralEmbedding (V.𝒦 u).val (V.ϖ u).val) * ∏ i : Fin N with i ≠ 0, (p ^ e * V.q u ^ (𝒱.hw i + i.rev) : R)) ^ m) →
    IsIsogenyQuasiIsoUpToScalar ((p : R) ^ c) (V.toCrit e x 𝒱 k j) := by
  have hF (u v) (ω : AffinoidPoint (V.𝒦 u) N) (z : ω.w = (0 : ℕ)) : Crit.of (V.s u) 𝒱 (An.gen (V.s u) 𝒱 v 0) ω = SmallSlope.cf (V.s u) 0 (fun _ => 𝒱) ω.y v := by
    rw [Crit.of_gen hp v (m := 0) fun _ _ => rfl, RatioSeries.gen_zero_eq_weightPow_mul, z, SmallSlope.cf, SmallSlope.nu, pow_zero, inv_one, mul_one, RatioSeries.tv]
  choose n st using fun u => SmallSlope.steep_comparisonMap (k u) hp (hF u) (dvd_zero _) (by simp [SmallSlope.ell]) (V.unif u)
  have (u : _) : ∃ b : ℕ, SmallSlope.coef V e (u, ⟨1, hN⟩) * SmallSlope.least (V.q u) 𝒱 (V.ϖ u) ∣ (p : NormalClosureIntegers (V.𝒦 u)) ^ b := by
    refine (exists_pow_lt_of_lt_one ?_ (CritCl.p1 (p := p))).imp fun b h => NormalClosureIntegers.dvd_iff.2 ((WeightCharacter.norm_p_pow b).trans_le h.le)
    obtain ⟨f, h⟩ := SmallSlope.q_pow (V.unif u)
    rw [Subring.coe_mul, norm_mul, SmallSlope.norm_least (V.unif u), Subring.coe_natCast]
    exact mul_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (by rw [SmallSlope.coef, h]; positivity))) (pow_pos (norm_pos_iff.2 (Units.ne_zero _)) _)
  choose b hb using this
  obtain ⟨c, H⟩ := SmallSlope.classical V e ⟨1, hN⟩ n (fun _ => m) (b · * m) .univ
  refine ⟨c, fun R _ nil j x h => H nil x (fun u => j u (SmallSlope.least (V.q u) 𝒱 (V.ϖ u))) (fun u _ => ?_) (M := V.alg 𝒱 k j) (M' := V.crit 𝒱 k j 0) (fun u => LocalMonoidModule.ofRow (V.s u) 𝒱 (k u) (j u))
    (fun u => ((SmallSlope.isExtendedAlgebraicAction_tensorRepresentation fun _ => 𝒱).nice (k u) (j u) nil :)) (SmallSlope.nice_crit V 𝒱 k hp nil j 0) (V.ofRow_act 𝒱 k j hp) (fun u => absurd (Finset.mem_univ u))
    fun u _ => (st u (j u) (rho 𝒱) Nat.cast_zero.symm :)⟩
  have : p * SmallSlope.root x (u, ⟨1, hN⟩) ^ m ∣ (SmallSlope.coef V e (u, ⟨1, hN⟩) * j u (SmallSlope.least (V.q u) 𝒱 (V.ϖ u))) ^ m := by
    rw [SmallSlope.coef_eq, SmallSlope.root, SmallSlope.ici_one hN, SmallSlope.least, RingHom.map_mul, RingHom.map_pow, map_natCast]
    refine (h u).trans (pow_dvd_pow_of_dvd (Eq.dvd ?_) m)
    simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, pow_add, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
  have d := map_dvd (j u) (hb u)
  rw [RingHom.map_mul, RingHom.map_pow, map_natCast, map_natCast] at d
  exact ⟨pow_mul (p : R) _ m ▸ (dvd_of_mul_left_dvd this).trans (pow_dvd_pow_of_dvd d m), this⟩

theorem good_rows' {R : Type} [CommRing R] (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (nil : IsNilpotent (p : R)) (𝒲 : ∀ u, Emb p (V.𝒦 u) → Weight N) : V.Good fun u => .rows' (𝒲 u) (k u) (j u) :=
  SmallSlope.good fun u => ((SmallSlope.isExtendedAlgebraicAction_tensorRepresentation (𝒲 u)).nice (k u) (j u) nil :)

variable {R : ℕ → Type} [∀ n, CommRing (R n)] (nil : ∀ n, IsNilpotent (p : R n)) (j : ∀ (i : StageIndex₂) u, NormalClosureIntegers (V.𝒦 u) →+* R i.1) (w : StageRingProduct R) (x : ∀ i : StageIndex₂, V.ι → Fin N → R i.1)
include nil

section
variable {𝒲 : ∀ u, Emb p (V.𝒦 u) → Weight N} {B : ∀ u, GL (Fin N) (V.𝒦 u) → Matrix (∀ σ, (𝒲 u σ).d) (∀ σ, (𝒲 u σ).d) (NormalClosureIntegers (V.𝒦 u))} (h : ∀ u, SmallSlope.IsExtendedAlgebraicAction (𝒲 u) (B u))
include h

theorem isTest_mat (l) : Sh.IsTest p V.set fun i => ((Kos.cones l).obj (V.ops (fun u => SmallSlope.mat (k u) (j i u) (B u)) e (x i))).C :=
  have n (i u) := (h u).nice (k u) (j i u) (nil _)
  SmallSlope.isTest_cones e x (fun i => SmallSlope.good (n i)) (fun i u => (n i u).free) (fun u => ((h u).mod_p (k u)).mono fun _ h i => h (j i u)) l

theorem isSlope_mat (l) : IsSlope p V.set 1 fun i => ((Kos.cones l).obj (V.ops (fun u => SmallSlope.mat (k u) (j i u) (B u)) e (x i))).C :=
  SmallSlope.isSlope_cones e x (fun i => SmallSlope.good fun u => (h u).nice (k u) (j i u) (nil _)) (fun _ _ u => SmallSlope.HasRankLeModulo.pi (α := ∀ σ, (𝒲 u σ).d) _) l
end

theorem isTest_koszul_cones_critical (hp : 2 < p) (l) : Sh.IsTest p V.set fun i => ((Kos.cones l).obj (V.ops (V.crit 𝒱 k (j i) (w i)) e (x i))).C :=
  have n (i) := SmallSlope.nice_crit V 𝒱 k hp (nil _) (j i) (w i)
  SmallSlope.isTest_cones e x (fun i => SmallSlope.good (n i)) (fun i u => (n i u).free) (fun u => (SmallSlope.crit_mod 𝒱 hp (V.s u) (k u)).mono fun _ h i => h (j i u) (w i)) l

theorem isTest_ind_rows' (𝒲 : ∀ u, Emb p (V.𝒦 u) → Weight N) : Sh.IsTest p V.set fun i => one.obj (V.ind fun u => .rows' (𝒲 u) (k u) (j i u)) :=
  (V.isTest_mat k 0 nil j 0 (fun u => SmallSlope.isExtendedAlgebraicAction_tensorRepresentation (𝒲 u)) [] :)
theorem isSlope_ind_rows' (𝒲 : ∀ u, Emb p (V.𝒦 u) → Weight N) : IsSlope p V.set 1 fun i => one.obj (V.ind fun u => .rows' (𝒲 u) (k u) (j i u)) :=
  (V.isSlope_mat k 0 nil j 0 (fun u => SmallSlope.isExtendedAlgebraicAction_tensorRepresentation (𝒲 u)) [] :)

theorem isTest_ind_alg : Sh.IsTest p V.set fun i => one.obj (V.ind (V.alg 𝒱 k (j i))) := V.isTest_ind_rows' k nil j fun _ _ => 𝒱
theorem isTest_ind_crit (hp : 2 < p) : Sh.IsTest p V.set fun i => one.obj (V.ind (V.crit 𝒱 k (j i) (w i))) := V.isTest_koszul_cones_critical 𝒱 k 0 nil j w 0 hp []
theorem isTest_alg : Sh.IsTest p V.set fun i => V.test (V.alg 𝒱 k (j i)) e (x i) := (V.isTest_mat k e nil j x (fun _ => SmallSlope.isExtendedAlgebraicAction_tensorRepresentation fun _ => 𝒱) Finset.univ.toList :)
theorem isTest_crit (hp : 2 < p) : Sh.IsTest p V.set fun i => V.test (V.crit 𝒱 k (j i) (w i)) e (x i) := V.isTest_koszul_cones_critical 𝒱 k e nil j w x hp Finset.univ.toList
theorem isSlope_ind_alg : IsSlope p V.set 1 fun i => one.obj (V.ind (V.alg 𝒱 k (j i))) := V.isSlope_ind_rows' k nil j fun _ _ => 𝒱
theorem isSlope_alg : IsSlope p V.set 1 fun i => V.test (V.alg 𝒱 k (j i)) e (x i) := (V.isSlope_mat k e nil j x (fun _ => SmallSlope.isExtendedAlgebraicAction_tensorRepresentation fun _ => 𝒱) Finset.univ.toList :)
theorem isSlope_crit (hp : 2 < p) (hN : 2 ≤ N) {c : ℕ} (hx : ∀ i u a, x i u a ∣ p ^ c) :
    ∃ b : ℕ, IsSlope p V.set (p ^ b) fun i => V.test (V.crit 𝒱 k (j i) (w i)) e (x i) := 
  have ⟨_, cp⟩ := SmallSlope.cpt_crit V 𝒱 k hp nil j w
  SmallSlope.isSlope_test e x (fun i => V.good_crit 𝒱 k (j i) hp (nil _) (w i)) (a := ⟨1, hN⟩) cp hx

theorem isSlope_toCrit (hp : 2 < p) (hN : 2 ≤ N) {c : ℕ} (hx : ∀ i u a, x i u a ∣ p ^ c) :
    ∃ b : ℕ, IsSlope p V.set (p ^ b) fun i => CochainComplex.mappingCone (V.toCrit e (x i) 𝒱 k (j i)) :=
  have ⟨_, cp⟩ := SmallSlope.cpt_crit V 𝒱 k hp nil j fun _ => 0
  (SmallSlope.isSlope_cone e x (fun i => V.good_alg 𝒱 k (j i) (nil _)) (fun i => V.good_crit 𝒱 k (j i) hp (nil _) 0) (a := ⟨1, hN⟩)
    (fun _ u => ⟨_, fun _ => SmallSlope.HasRankLeModulo.pi (α := Emb p (V.𝒦 u) → 𝒱.d) _⟩) cp hx fun i => V.ofRow_act 𝒱 k (j i) hp :)

end ArtinAllFields.EF.An.Places
