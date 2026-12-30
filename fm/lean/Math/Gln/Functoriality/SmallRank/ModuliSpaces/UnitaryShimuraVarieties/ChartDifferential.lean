import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.AlgebraicityStatements
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RingValuedPoints
section
open MvPolynomial Filter Topology CategoryTheory AlgebraicGeometry
open UnitaryShimuraModels (AbS evalAt)
open scoped TensorProduct
noncomputable section
namespace UniformisedCompactification
def ChartPeriodBoundWithPole : Prop := ∀ (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (g : ℕ) (X : AbS T g)
  (d : X.Lie) (bs : Module.Basis (Fin g) T d.V) (m : Ideal T), m.IsMaximal →
  ∃ (f : T) (r s Nx : ℕ) (A : Fin Nx → Fin g → MvPolynomial (Fin Nx) T) (B : Fin g → Fin Nx → T), f ∉ m ∧
    (∀ i j, ∑ k, B i k * constantCoeff (A k j) = if i = j then f ^ r else 0) ∧
    ∀ (σ : T →ₐ[ℂ] ℂ) (Y : AbS ℂ g) (gA : Y.A ⟶ X.A) (d' : Y.Lie) (b' : Fin g → d'.V) Λ e ℓ,
      UnitaryShimuraModels.AbS.IsBC σ.toRingHom X Y gA →
      (∀ j, letI : Algebra T (DualNumber ℂ) := ((algebraMap ℂ _).comp σ.toRingHom).toAlgebra
        (d'.τ (DualNumber ℂ) UnitaryShimuraModels.dualNumberIdeal UnitaryShimuraModels.dualNumberIdeal_mul_self (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ b' j)).1 ≫ gA =
        (d.τ (DualNumber ℂ) UnitaryShimuraModels.dualNumberIdeal UnitaryShimuraModels.dualNumberIdeal_mul_self (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ bs j)).1) →
      UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e → UnitaryShimuraModels.IsLieDifferentialOfUniformization d' Λ e ℓ → (∀ j, ℓ (b' j) = Pi.single j 1) → σ f ≠ 0 →
      ∃ (U : Set (Fin g → ℂ)) (co : (Fin g → ℂ) → Fin Nx → ℂ), IsOpen U ∧ (∀ v ∈ Λ, v ∈ U ∧ co v = 0) ∧
        (∀ w ∈ U, HasFDerivAt co ((σ f ^ s)⁻¹ • ChartPeriodGap.matCLM A σ.toRingHom (co w)) w) ∧
        ∀ R : ℝ, IsClosed {w | w ∈ U ∧ ‖co w‖ ≤ R}
end UniformisedCompactification
end
end
section
open Filter Topology CategoryTheory AlgebraicGeometry
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.RingValuedSectionValues
open scoped TensorProduct
noncomputable section
namespace UniformisedCompactification
namespace ExponentialChartDifferential
variable {T : Type} [CommRing T] {g : ℕ}

def structureMapToSections {A : SmallScheme₄} (s : A ⟶ Sp T) (W : A.Opens) : T →+* Γ(A, W) :=
  (s.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom

theorem ev_top {K : Type} [CommRing K] (u : T →+* K) (t : Γ(Sp T, ⊤))
    (h : ⊤ ≤ (spm u) ⁻¹ᵁ (⊤ : (Sp T).Opens)) :
    evalAt (spm u) ⊤ h t = u ((Scheme.ΓSpecIso (CommRingCat.of T)).hom t) := by
  have h3 : ⊤ ≤ (𝟙 (Sp T)) ⁻¹ᵁ (⊤ : (Sp T).Opens) := le_top
  have h4 := evalAt_spm_comp u (𝟙 (Sp T)) ⊤ h3 (by simpa using h) t
  simp only [Category.comp_id] at h4
  rw [h4]
  rfl

theorem ev_congr {A : SmallScheme₄} {K : Type} [CommRing K] {x y : Sp K ⟶ A} (h : x = y) {U : A.Opens}
    (hx : ⊤ ≤ x ⁻¹ᵁ U) (hy : ⊤ ≤ y ⁻¹ᵁ U) (s : Γ(A, U)) : evalAt x U hx s = evalAt y U hy s := by
  subst h; rfl

theorem ev_sec {A : SmallScheme₄} {K : Type} [CommRing K] (s : A ⟶ Sp T) (W : A.Opens) (u : T →+* K) (x : Sp K ⟶ A)
    (hx : x ≫ s = spm u) (h : ⊤ ≤ x ⁻¹ᵁ W) (t : T) : evalAt x W h (structureMapToSections s W t) = u t := by
  have h1 := evalAt_comp x s (U := ⊤) (V := W) le_top h le_top ((Scheme.ΓSpecIso (CommRingCat.of T)).inv t)
  refine h1.symm.trans ((ev_congr hx _ le_top _).trans ?_)
  exact (ev_top u _ _).trans (by simp)

theorem over_of_ev {A : SmallScheme₄} {K : Type} [CommRing K] (s : A ⟶ Sp T) (W : A.Opens) (u : T →+* K) (x : Sp K ⟶ A)
    (h : ⊤ ≤ x ⁻¹ᵁ W) (H : ∀ t, evalAt x W h (structureMapToSections s W t) = u t) : x ≫ s = spm u := by
  refine hom_eq (isAffineOpen_top _) le_top le_top fun t => ?_
  refine ((evalAt_comp x s (U := ⊤) (V := W) le_top h le_top t).trans ?_).trans ((H _).trans (ev_top u t _).symm)
  simp [structureMapToSections]

theorem le_comp {A : SmallScheme₄} {K K' : Type} [CommRing K] [CommRing K'] (u : K →+* K') (x : Sp K ⟶ A) {W : A.Opens}
    (h : ⊤ ≤ x ⁻¹ᵁ W) : ⊤ ≤ (spm u ≫ x) ⁻¹ᵁ W := fun p _ => by
  change (spm u ≫ x) p ∈ W
  rw [Scheme.Hom.comp_apply]
  exact h (Set.mem_univ _)

def uAlg {R K : Type} [CommRing R] [CommRing K] [Algebra T R] [Algebra T K] (ρ : R →ₐ[T] K) (a : Fin g → K)
    (ha : ∀ i j, a i * a j = 0) : TrivSqZeroExt R (Fin g → R) →ₐ[T] K where
  toFun z := ρ z.fst + ∑ j, ρ (z.snd j) * a j
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    ring
  map_mul' x y := by
    have : (∑ j, ρ (x.snd j) * a j) * (∑ j, ρ (y.snd j) * a j) = 0 := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        rw [mul_mul_mul_comm, ha, mul_zero]
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, map_add, map_mul, add_mul, mul_add, this, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  commutes' t := by simp [TrivSqZeroExt.algebraMap_eq_inl']

theorem map_map (X : AbS T g) {K K' K'' : Type} [CommRing K] [CommRing K'] [CommRing K''] [Algebra T K]
    [Algebra T K'] [Algebra T K''] (u : K →ₐ[T] K') (v : K' →ₐ[T] K'') (x : X.P K) :
    P.map X v (P.map X u x) = P.map X (v.comp u) x := by
  apply Subtype.ext
  change spm _ ≫ spm _ ≫ x.1 = spm _ ≫ x.1
  rw [← Category.assoc, ← Spec.map_comp]; rfl

theorem exD (X : AbS T g) (d : X.Lie) (bs : Fin g → d.V) (W : X.A.Opens) (hW : IsAffineOpen W) :
    ∃ D : Γ(X.A, W) → Fin g → Γ(X.A, W), ∀ (K : Type) [CommRing K] [Algebra T K] (I : Ideal K) (hI : I * I = ⊥)
      (a : Fin g → I) (x : X.P K) (hx : ⊤ ≤ x.1 ⁻¹ᵁ W),
      ∃ h : ⊤ ≤ (x + ∑ j, d.τ K I hI (a j ⊗ₜ bs j)).1 ⁻¹ᵁ W, ∀ φ,
        evalAt _ W h φ = evalAt x.1 W hx φ + ∑ j, evalAt x.1 W hx (D φ j) * a j := by
  letI : Algebra T Γ(X.A, W) := (structureMapToSections X.f W).toAlgebra
  let S := TrivSqZeroExt Γ(X.A, W) (Fin g → Γ(X.A, W))
  let fs : S →ₐ[T] Γ(X.A, W) := TrivSqZeroExt.fstHom T _ _
  let il : Γ(X.A, W) →ₐ[T] S := TrivSqZeroExt.inlAlgHom T _ _
  let J : Ideal S := RingHom.ker fs.toRingHom
  have hJ0 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0 := fun x hx y hy => by
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    apply TrivSqZeroExt.ext <;> simp [S, TrivSqZeroExt.snd_mul, hx', hy']
  have hJ : J * J = ⊥ := eq_bot_iff.2 (Ideal.mul_le.2 fun x hx y hy => hJ0 x hx y hy)
  have hp := top_le_spec hW (RingHom.id Γ(X.A, W))
  let p : X.P Γ(X.A, W) := ⟨_, over_of_ev X.f W _ _ hp fun t => evalAt_spec hW _ hp _⟩
  let c : Fin g → J := fun j => ⟨TrivSqZeroExt.inr (Pi.single j 1), rfl⟩
  let q : X.P S := P.map X il p + ∑ j, d.τ S J hJ (c j ⊗ₜ bs j)
  have key : ∀ (K : Type) [CommRing K] [Algebra T K] (I : Ideal K) (hI : I * I = ⊥) (a : Fin g → I)
      (u : S →ₐ[T] K), (∀ j, u (c j) = a j) →
      P.map X u q = P.map X (u.comp il) p + ∑ j, d.τ K I hI (a j ⊗ₜ bs j) := fun K _ _ I hI a u hu => by
    simp only [q, map_add, map_sum, map_map]
    congr 1
    exact Finset.sum_congr rfl fun j _ => d.nat _ _ u J I hJ hI _ _ _ (hu j)
  have hfq : P.map X fs q = P.map X (fs.comp il) p := by
    rw [key _ ⊥ (by simp) 0 fs fun j => rfl]; simp
  have hq : ⊤ ≤ q.1 ⁻¹ᵁ W := by
    refine top_le_of_nil fs.toRingHom (fun r => ⟨il r, rfl⟩) (fun t ht => ⟨2, by rw [sq]; exact hJ0 t ht t ht⟩) _ _ ?_
    have : spm fs.toRingHom ≫ q.1 = _ := congrArg Subtype.val hfq
    rw [this]; exact le_comp _ _ hp
  have hq1 : ∀ φ, (evalAt q.1 W hq φ).fst = φ := fun φ => by
    have h1 := evalAt_spm_comp fs.toRingHom q.1 W hq (le_comp _ _ hq) φ
    have h2 := evalAt_spm_comp (fs.comp il).toRingHom p.1 W hp (le_comp _ _ hp) φ
    have h3 := ev_congr (congrArg Subtype.val hfq) (le_comp _ _ hq) (le_comp _ _ hp) φ
    exact h1.symm.trans (h3.trans (h2.trans (evalAt_spec hW _ hp φ)))
  refine ⟨fun φ => (evalAt q.1 W hq φ).snd, fun K _ _ I hI a x hx => ?_⟩
  let ρ : Γ(X.A, W) →ₐ[T] K := { evR x.1 W hx with commutes' := fun t => ev_sec X.f W _ x.1 x.2 hx t }
  let u : S →ₐ[T] K := uAlg ρ (fun j => (a j : K)) fun i j => by
    have := Ideal.mul_mem_mul (a i).2 (a j).2
    rwa [hI] at this
  have hu : P.map X u q = x + ∑ j, d.τ K I hI (a j ⊗ₜ bs j) := by
    rw [key K I hI a u fun j => by simp [u, uAlg, c, S, Pi.single_apply, apply_ite ρ]]
    congr 1
    apply Subtype.ext
    refine hom_eq hW (le_comp _ _ hp) hx fun φ => ?_
    refine (evalAt_spm_comp (u.comp il).toRingHom p.1 W hp _ φ).trans ?_
    rw [show evalAt p.1 W hp φ = φ from evalAt_spec hW _ hp φ]
    simp [u, uAlg, il, S]; rfl
  rw [← hu]
  refine ⟨le_comp _ _ hq, fun φ => (evalAt_spm_comp u.toRingHom q.1 W hq _ φ).trans ?_⟩
  change ρ (evalAt q.1 W hq φ).fst + _ = _
  rw [hq1]; rfl

theorem sepLim {A : SmallScheme₄} [A.IsSeparated] {W V : A.Opens} (hW : IsAffineOpen W) (hV : IsAffineOpen V) {J : Type}
    (F : Filter J) [F.NeBot] (x : J → (Sp ℂ ⟶ A)) (y : Sp ℂ ⟶ A) (h1 : ∀ j, ⊤ ≤ x j ⁻¹ᵁ W) (h2 : ∀ j, ⊤ ≤ x j ⁻¹ᵁ V)
    (hy : ⊤ ≤ y ⁻¹ᵁ V) (cW : ∀ φ, ∃ c, Tendsto (fun j => evalAt (x j) W (h1 j) φ) F (𝓝 c))
    (cV : ∀ φ, Tendsto (fun j => evalAt (x j) V (h2 j) φ) F (𝓝 (evalAt y V hy φ))) : ⊤ ≤ y ⁻¹ᵁ W := by
  let C : Subring (J → ℂ) :=
    { carrier := {a | ∃ c, Tendsto a F (𝓝 c)}
      mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩
      one_mem' := ⟨1, tendsto_const_nhds⟩
      add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add h'⟩
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      neg_mem' := fun ⟨_, h⟩ => ⟨_, h.neg⟩ }
  have hl : ∀ a : C, Tendsto a.1 F (𝓝 a.2.choose) := fun a => a.2.choose_spec
  let lm : C →+* ℂ :=
    { toFun := fun a => a.2.choose
      map_one' := tendsto_nhds_unique (hl 1) tendsto_const_nhds
      map_zero' := tendsto_nhds_unique (hl 0) tendsto_const_nhds
      map_mul' := fun a b => tendsto_nhds_unique (hl (a * b)) ((hl a).mul (hl b))
      map_add' := fun a b => tendsto_nhds_unique (hl (a + b)) ((hl a).add (hl b)) }
  let α : Γ(A, W) →+* C := (RingHom.pi fun j => evR (x j) W (h1 j)).codRestrict C cW
  let β : Γ(A, V) →+* C := (RingHom.pi fun j => evR (x j) V (h2 j)).codRestrict C fun φ => ⟨_, cV φ⟩
  let π : J → (C →+* ℂ) := fun j => (Pi.evalRingHom _ j).comp C.subtype
  have ha := top_le_spec hW α
  have hb := top_le_spec hV β
  haveI : IsDominant (Limits.Sigma.desc fun j => spm (π j)) := by
    refine ⟨?_⟩
    let pt : J → PrimeSpectrum C := fun j => PrimeSpectrum.comap (π j) ⟨⊥, inferInstance⟩
    have : Dense (Set.range pt) := by
      rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, Set.eq_univ_iff_forall]
      intro p a ha
      have : a = 0 := Subtype.ext (funext fun j =>
        (PrimeSpectrum.mem_vanishingIdeal _ _).1 ha _ (Set.mem_range_self j))
      rw [this]; exact p.asIdeal.zero_mem
    refine Dense.mono ?_ this
    rintro _ ⟨j, rfl⟩
    let b : ↥(Sp ℂ) := (⟨⊥, inferInstance⟩ : PrimeSpectrum ℂ)
    refine ⟨Limits.Sigma.ι (fun _ : J => Sp ℂ) j b, ?_⟩
    rw [← Scheme.Hom.comp_apply, Limits.Sigma.ι_desc]; rfl
  haveI : _root_.IsReduced C := isReduced_of_injective C.subtype Subtype.val_injective
  have e := ext_of_isDominant (f := Spec.map (CommRingCat.ofHom α) ≫ hW.fromSpec)
    (g := Spec.map (CommRingCat.ofHom β) ≫ hV.fromSpec) (Limits.Sigma.desc fun j => spm (π j)) (by
      refine Limits.Sigma.hom_ext _ _ fun j => ?_
      rw [Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_desc_assoc]
      refine (hom_eq hW (le_comp _ _ ha) (h1 j) fun φ => ?_).trans
        (hom_eq hV (le_comp _ _ hb) (h2 j) fun φ => ?_).symm
      · rw [evalAt_spm_comp _ _ _ ha, evalAt_spec]; rfl
      · rw [evalAt_spm_comp _ _ _ hb, evalAt_spec]; rfl)
  have e2 : spm lm ≫ Spec.map (CommRingCat.ofHom β) ≫ hV.fromSpec = y :=
    hom_eq hV (le_comp _ _ hb) hy fun φ => by
      rw [evalAt_spm_comp _ _ _ hb, evalAt_spec]
      exact tendsto_nhds_unique (hl (β φ)) (cV φ)
  rw [← e2, ← e]; exact le_comp _ _ ha
end ExponentialChartDifferential
end UniformisedCompactification
end
end
section
open MvPolynomial Filter Topology CategoryTheory AlgebraicGeometry
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.RingValuedSectionValues
open scoped TensorProduct
noncomputable section
namespace UniformisedCompactification
namespace ExponentialChartDifferential
variable {T : Type} [CommRing T] {g : ℕ}

theorem gen_of {R : Type} [CommRing R] [Algebra T R] {N : ℕ} (y x : Fin N → R) (f : T) (n : ℕ) (t : Fin N → T)
    (hy : Function.Surjective (aeval y : MvPolynomial (Fin N) T → R))
    (hx : ∀ k, x k = algebraMap T R f ^ n * y k - algebraMap T R (t k)) (φ : R) :
    ∃ (s : ℕ) (Q : MvPolynomial (Fin N) T), algebraMap T R f ^ s * φ = eval₂ (algebraMap T R) x Q := by
  obtain ⟨p, rfl⟩ := hy φ
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, P, hP⟩ := hp
    obtain ⟨b, Q, hQ⟩ := hq
    refine ⟨a + b, C f ^ b * P + C f ^ a * Q, ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, ← hP, ← hQ, map_add]; ring
  | mul_X p k hp =>
    obtain ⟨a, P, hP⟩ := hp
    refine ⟨a + n, P * (MvPolynomial.X k + C (t k)), ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, ← hP, hx, map_mul, aeval_X]; ring

theorem unif_exp {R ι β : Type} [CommRing R] [Fintype ι] (c : R) (φ : ι → R) (E : β → R) (m : β → β)
    (hm : ∀ b, E (m b) = c * E b) (h : ∀ i, ∃ (s : ℕ) (Q : β), c ^ s * φ i = E Q) :
    ∃ (s : ℕ) (Q : ι → β), ∀ i, c ^ s * φ i = E (Q i) := by
  choose s Q hQ using h
  have hm' : ∀ n b, E (m^[n] b) = c ^ n * E b := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro b; rw [Function.iterate_succ_apply, ih, hm]; ring
  refine ⟨∑ i, s i, fun i => m^[(∑ i, s i) - s i] (Q i), fun i => ?_⟩
  rw [hm', ← hQ, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))]

theorem exData (X : AbS T g) (m : Ideal T) (hm : m.IsMaximal) :
    ∃ (W : X.A.Opens) (_ : IsAffineOpen W) (f : T) (N : ℕ) (x : Fin N → Γ(X.A, W)), f ∉ m ∧
      (∀ φ, ∃ (s : ℕ) (Q : MvPolynomial (Fin N) T), structureMapToSections X.f W f ^ s * φ = eval₂ (structureMapToSections X.f W) x Q) ∧
      ∀ (K : Type) [CommRing K] [Algebra T K], IsUnit (algebraMap T K f) →
        ∃ h : ⊤ ≤ (0 : X.P K).1 ⁻¹ᵁ W, ∀ k, evalAt _ W h (x k) = 0 := by
  let o : Sp T ⟶ X.A := (0 : X.P T).1
  let pm : ↥(Sp T) := (⟨m, hm.isPrime⟩ : PrimeSpectrum T)
  obtain ⟨W, hW, hmW, -⟩ := exists_isAffineOpen_mem_and_subset (x := o pm) (U := ⊤) trivial
  obtain ⟨_, ⟨f, rfl⟩, hf, hfW⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (a := pm) (u := (o ⁻¹ᵁ W : Set (Sp T))) hmW (o ⁻¹ᵁ W).2
  letI : Algebra T Γ(X.A, W) := (structureMapToSections X.f W).toAlgebra
  haveI := X.bundle.proper
  haveI : Algebra.FiniteType T Γ(X.A, W) :=
    RingHom.FiniteType.comp (X.f.finiteType_appLE (isAffineOpen_top _) hW le_top)
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of T)).symm.commRingCatIsoToRingEquiv.surjective)
  obtain ⟨N, e, he⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  let y : Fin N → Γ(X.A, W) := fun k => e (MvPolynomial.X k)
  have hy : Function.Surjective (aeval y : MvPolynomial (Fin N) T → Γ(X.A, W)) := by
    rw [aeval_unique e] at he; exact he
  let F := Localization.Away f
  have h0 : ⊤ ≤ (0 : X.P F).1 ⁻¹ᵁ W := by
    rw [← map_zero (P.map X (Algebra.ofId T F))]
    intro p _
    change (spm (algebraMap T F) ≫ o) p ∈ W
    rw [Scheme.Hom.comp_apply]
    refine hfW (a := PrimeSpectrum.comap (algebraMap T F) p) ?_
    exact (PrimeSpectrum.localization_away_comap_range F f).le ⟨p, rfl⟩
  obtain ⟨n, t, ht⟩ := unif_exp (algebraMap T F f) (fun k => evalAt _ W h0 (y k)) (algebraMap T F) (fun b => f * b)
    (fun b => map_mul _ _ _) fun k => by
      obtain ⟨n, a, h⟩ := IsLocalization.Away.surj f (evalAt _ W h0 (y k))
      exact ⟨n, a, by rw [mul_comm]; exact h⟩
  refine ⟨W, hW, f, N, fun k => structureMapToSections X.f W f ^ n * y k - structureMapToSections X.f W (t k), hf,
    gen_of y _ f n t hy fun _ => rfl, fun K _ _ hK => ?_⟩
  let u : F →ₐ[T] K := IsLocalization.Away.liftAlgHom f (f := Algebra.ofId T K) hK
  rw [← map_zero (P.map X u)]
  refine ⟨le_comp _ _ h0, fun k => (evalAt_spm_comp u.toRingHom _ W h0 _ _).trans ?_⟩
  have hs : ∀ a, evR _ W h0 (structureMapToSections X.f W a) = algebraMap T F a := ev_sec X.f W _ _ (0 : X.P F).2 h0
  rw [evalAt_eq, map_sub, map_mul, map_pow, hs, hs, ← ht, evalAt_eq, sub_self, map_zero]

theorem ev_eval₂ (X : AbS T g) {W : X.A.Opens} {N : ℕ} (x : Fin N → Γ(X.A, W)) {K : Type} [CommRing K] (u : T →+* K)
    (z : Sp K ⟶ X.A) (hz : z ≫ X.f = spm u) (h : ⊤ ≤ z ⁻¹ᵁ W) {f : T} {s : ℕ} {φ : Γ(X.A, W)}
    {Q : MvPolynomial (Fin N) T} (hQ : structureMapToSections X.f W f ^ s * φ = eval₂ (structureMapToSections X.f W) x Q) :
    u f ^ s * evalAt z W h φ = eval₂ u (fun k => evalAt z W h (x k)) Q := by
  have hs : (evR z W h).comp (structureMapToSections X.f W) = u := RingHom.ext (ev_sec X.f W _ _ hz h)
  have := congrArg (evR z W h) hQ
  rw [eval₂_comp_left, hs, map_mul, map_pow, show evR z W h (structureMapToSections X.f W f) = u f from ev_sec X.f W _ _ hz h f] at this
  exact this

theorem linInv {N : ℕ} (M : Matrix (Fin N) (Fin g) T) (m : Ideal T) [m.IsMaximal]
    (h : ∀ v : Fin g → T ⧸ m, (M.map (Ideal.Quotient.mk m)).mulVec v = 0 → v = 0) :
    ∃ (B : Matrix (Fin g) (Fin N) T) (c : T), c ∉ m ∧ B * M = c • (1 : Matrix (Fin g) (Fin g) T) := by
  letI := Ideal.Quotient.field m
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' (M.map (Ideal.Quotient.mk m)))
    (LinearMap.ker_eq_bot'.2 h)
  choose B hB using fun i j => Ideal.Quotient.mk_surjective (LinearMap.toMatrix' L i j)
  have h1 : (Matrix.of B * M).map (Ideal.Quotient.mk m) = 1 := by
    rw [Matrix.map_mul, show (Matrix.of B).map (Ideal.Quotient.mk m) = LinearMap.toMatrix' L from
      Matrix.ext fun i j => hB i j, ← LinearMap.toMatrix'_toLin' (M.map _), ← LinearMap.toMatrix'_comp, hL,
      LinearMap.toMatrix'_id]
  refine ⟨(Matrix.of B * M).adjugate * Matrix.of B, (Matrix.of B * M).det, fun hc => ?_, by
    rw [Matrix.mul_assoc, Matrix.adjugate_mul]⟩
  have := (Ideal.Quotient.mk m).map_det (Matrix.of B * M)
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hc, RingHom.mapMatrix_apply, h1, Matrix.det_one] at this
  exact zero_ne_one this

theorem injMod (X : AbS T g) (d : X.Lie) (bs : Module.Basis (Fin g) T d.V) {W : X.A.Opens} (hW : IsAffineOpen W)
    {f : T} {N : ℕ} (x : Fin N → Γ(X.A, W)) (D : Γ(X.A, W) → Fin g → Γ(X.A, W))
    (hD : ∀ (K : Type) [CommRing K] [Algebra T K] (I : Ideal K) (hI : I * I = ⊥)
      (a : Fin g → I) (x : X.P K) (hx : ⊤ ≤ x.1 ⁻¹ᵁ W),
      ∃ h : ⊤ ≤ (x + ∑ j, d.τ K I hI (a j ⊗ₜ bs j)).1 ⁻¹ᵁ W, ∀ φ,
        evalAt _ W h φ = evalAt x.1 W hx φ + ∑ j, evalAt x.1 W hx (D φ j) * a j)
    (hg : ∀ φ, ∃ (s : ℕ) (Q : MvPolynomial (Fin N) T), structureMapToSections X.f W f ^ s * φ = eval₂ (structureMapToSections X.f W) x Q)
    (h0 : ∀ (K : Type) [CommRing K] [Algebra T K], IsUnit (algebraMap T K f) →
        ∃ h : ⊤ ≤ (0 : X.P K).1 ⁻¹ᵁ W, ∀ k, evalAt _ W h (x k) = 0)
    {s : ℕ} (A : Fin N → Fin g → MvPolynomial (Fin N) T)
    (hA : ∀ k j, structureMapToSections X.f W f ^ s * D (x k) j = eval₂ (structureMapToSections X.f W) x (A k j))
    (k : Type) [CommRing k] [Algebra T k] (hf : IsUnit (algebraMap T k f)) (v : Fin g → k)
    (hv : ∀ i, ∑ j, algebraMap T k (constantCoeff (A i j)) * v j = 0) : v = 0 := by
  let K := TrivSqZeroExt k k
  let I : Ideal K := RingHom.ker (TrivSqZeroExt.fstHom T k k).toRingHom
  have hI : I * I = ⊥ := eq_bot_iff.2 (Ideal.mul_le.2 fun x hx y hy => by
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    apply TrivSqZeroExt.ext <;> simp [K, TrivSqZeroExt.snd_mul, hx', hy'])
  have hK : IsUnit (algebraMap T K f) := by
    rw [← (TrivSqZeroExt.inlAlgHom T k k).commutes]; exact hf.map _
  let a : Fin g → I := fun j => ⟨TrivSqZeroExt.inr (v j), rfl⟩
  obtain ⟨hz, ez⟩ := h0 K hK
  obtain ⟨h, e⟩ := hD K I hI a 0 hz
  have e1 : ∀ i, evalAt _ W h (x i) = evalAt _ W hz (x i) := fun i => by
    rw [e, add_eq_left, ← (hK.pow s).mul_right_eq_zero, Finset.mul_sum]
    have : ∀ j, algebraMap T K f ^ s * (evalAt _ W hz (D (x i) j) * (a j : K)) =
        TrivSqZeroExt.inr (algebraMap T k (constantCoeff (A i j)) * v j) := fun j => by
      rw [← mul_assoc, ev_eval₂ X x _ _ (0 : X.P K).2 hz (hA i j), funext ez, eval₂_zero'_apply]
      exact TrivSqZeroExt.inl_mul_inr (M := k) _ _
    rw [Finset.sum_congr rfl fun j _ => this j, ← TrivSqZeroExt.inr_sum, hv, TrivSqZeroExt.inr_zero]
  have e2 : (0 + ∑ j, d.τ K I hI (a j ⊗ₜ bs j)) = 0 := Subtype.ext (hom_eq hW h hz fun φ => by
    obtain ⟨n, Q, hQ⟩ := hg φ
    rw [← (hK.pow n).mul_right_inj, ev_eval₂ X x _ _ (0 + ∑ j, d.τ K I hI (a j ⊗ₜ bs j)).2 h hQ, ev_eval₂ X x _ _ (0 : X.P K).2 hz hQ,
      funext e1])
  rw [zero_add, ← map_sum, ← map_zero (d.τ K I hI)] at e2
  have e3 := d.inj K I hI e2
  funext j
  let ψ : I ⊗[T] d.V →ₗ[T] I := (TensorProduct.rid T I).toLinearMap ∘ₗ LinearMap.lTensor I (bs.coord j)
  have hψ : ∀ i, ψ (a i ⊗ₜ bs i) = if i = j then a i else 0 := fun i => by
    rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact one_smul T _
    · exact zero_smul T (a i)
  have e4 := congrArg ψ e3
  rw [LinearMap.map_zero, _root_.map_sum ψ, Finset.sum_congr rfl fun i _ => hψ i, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)] at e4
  exact TrivSqZeroExt.inr_injective (R := k) (congrArg Subtype.val e4)
end ExponentialChartDifferential
end UniformisedCompactification
end
end
section
open Filter Topology CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.RingValuedSectionValues
open scoped TensorProduct
noncomputable section
namespace UniformisedCompactification
namespace ExponentialChartDifferential
variable {T : Type} [CommRing T] {g : ℕ} {X : AbS T g} {Y : AbS ℂ g} {gA : Y.A ⟶ X.A} {σ : T →+* ℂ}
  {Λ : Submodule ℤ (Fin g → ℂ)} {e : SchemeHomOver (𝟙 (Sp ℂ)) Y.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)}

theorem baseChange_map_add (hb : IsBC σ X Y gA) {S : SmallScheme₄} {t' : S ⟶ Sp ℂ} {t : S ⟶ Sp T} (ht : t' ≫ spm σ = t)
    (x y : Y.Pt t') (a b : X.Pt t) (ha : x.1 ≫ gA = a.1) (hc : y.1 ≫ gA = b.1) : (x + y).1 ≫ gA = (a + b).1 := by
  subst ht
  rw [hb.add]
  obtain ⟨a, _⟩ := a
  obtain ⟨b, _⟩ := b
  dsimp only at ha hc
  subst ha hc
  rfl

def ex (gA : Y.A ⟶ X.A) (e : SchemeHomOver (𝟙 (Sp ℂ)) Y.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)) (w : Fin g → ℂ) :
    Sp ℂ ⟶ X.A := (e.symm (w : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ≫ gA

theorem ex_over (hb : IsBC σ X Y gA) (w : Fin g → ℂ) : ex gA e w ≫ X.f = spm σ := by
  rw [ex, Category.assoc, hb.pb.w, ← Category.assoc, (e.symm _).2, Category.id_comp]

theorem exists_differentiableOn_evalAt (hu : UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e) (V : X.A.Opens) (φ : Γ(X.A, V)) :
    IsOpen {w | ⊤ ≤ ex gA e w ⁻¹ᵁ V} ∧ ∃ F : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ F {w | ⊤ ≤ ex gA e w ⁻¹ᵁ V} ∧
      ∀ w (h : ⊤ ≤ ex gA e w ⁻¹ᵁ V), F w = evalAt _ V h φ := by
  obtain ⟨h1, F, h2, h3⟩ := hu.an (gA ⁻¹ᵁ V) (gA.appLE V _ le_rfl φ)
  exact ⟨h1, F, h2, fun w h => (h3 w h).trans (evalAt_comp _ gA le_rfl h h φ).symm⟩

theorem symm_add (hu : UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e) (a b : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) :
    e.symm (a + b) = Y.L.mul _ (e.symm a) (e.symm b) := by
  rw [Equiv.symm_apply_eq, hu.add]; simp

theorem ex_zero [Algebra T ℂ] (hb : IsBC (algebraMap T ℂ) X Y gA) (hu : UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e) {v : Fin g → ℂ}
    (hv : v ∈ Λ) : ex gA e v = (0 : X.P ℂ).1 := by
  let a : X.P ℂ := ⟨ex gA e v, ex_over hb v⟩
  have h0 : (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) = 0 := (QuotientAddGroup.eq_zero_iff v).2 hv
  have h1 := baseChange_map_add hb (Category.id_comp _) (e.symm v) (e.symm v) a a rfl rfl
  have h2 : a + a = a := Subtype.ext (h1.symm.trans (by
    change (Y.L.mul _ (e.symm v) (e.symm v)).1 ≫ gA = (e.symm v).1 ≫ gA
    rw [← symm_add hu, h0, add_zero]))
  have h3 : a = 0 := add_eq_left.1 h2
  exact congrArg Subtype.val h3

def idP (Y : AbS ℂ g) : Y.Pt Y.f := ⟨𝟙 _, Category.id_comp _⟩

theorem res_tr (y₀ : Y.Pt (𝟙 _)) {S : SmallScheme₄} {t : S ⟶ Sp ℂ} (z : Y.Pt t) :
    z.1 ≫ (Pt.res Y Y.f (Category.comp_id _) y₀ + (idP Y)).1 =
      (Pt.res Y t (Category.comp_id _) y₀ + z).1 := by
  have := map_add (Pt.res Y z.1 z.2) (Pt.res Y Y.f (Category.comp_id _) y₀) (idP Y)
  refine (congrArg Subtype.val this).trans ?_
  have h1 : Pt.res Y z.1 z.2 (Pt.res Y Y.f (Category.comp_id _) y₀) = Pt.res Y t (Category.comp_id _) y₀ :=
    Subtype.ext (by simp only [Pt.res_val]; rw [← Category.assoc, z.2])
  have h2 : Pt.res Y z.1 z.2 (idP Y) = z := Subtype.ext (Category.comp_id _)
  rw [h1, h2]

theorem ex_der (hb : IsBC σ X Y gA) (hu : UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e) {d' : Y.Lie} {ℓ : d'.V ≃ₗ[ℂ] (Fin g → ℂ)}
    (hl : IsLieDifferentialOfUniformization d' Λ e ℓ) (v : d'.V) {t : Sp (DualNumber ℂ) ⟶ Sp T} (ht : spm (algebraMap ℂ _) ≫ spm σ = t)
    (a b : X.Pt t) (w : Fin g → ℂ) (ha : spm (algebraMap ℂ _) ≫ ex gA e w = a.1)
    (hc : (d'.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ v)).1 ≫ gA = b.1)
    (W : X.A.Opens) (φ : Γ(X.A, W)) (F : (Fin g → ℂ) → ℂ)
    (hF : ∀ w (h : ⊤ ≤ ex gA e w ⁻¹ᵁ W), F w = evalAt _ W h φ) (h : ⊤ ≤ (a + b).1 ⁻¹ᵁ W) :
    (evalAt _ W h φ).snd = fderiv ℂ F w (ℓ v) := by
  let y₀ : Y.Pt (𝟙 _) := e.symm (w : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)
  let tr : Y.A ⟶ X.A :=
    (Pt.res Y Y.f (Category.comp_id _) y₀ + (idP Y)).1 ≫ gA
  have e1 : (d'.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ v)).1 ≫ tr =
      (a + b).1 := by
    rw [← Category.assoc, res_tr]
    exact baseChange_map_add hb ht _ _ a b ((Category.assoc _ _ _).trans ha) hc
  have e2 : ∀ w' : Fin g → ℂ, (e.symm (w' : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ≫ tr = ex gA e (w + w') := fun w' => by
    rw [← Category.assoc, res_tr y₀ (t := 𝟙 _) (e.symm (w' : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)), ex,
      QuotientAddGroup.mk_add, symm_add hu,
      show Pt.res Y (𝟙 _) (Category.comp_id _) y₀ = y₀ from Subtype.ext (Category.id_comp _)]
    rfl
  have h' := h
  rw [← e1] at h'
  have := hl (tr ⁻¹ᵁ W) (tr.appLE W _ le_rfl φ) (fun w' => F (w + w')) v h' fun w' hw => by
    have hw' : ⊤ ≤ ex gA e (w + w') ⁻¹ᵁ W := by rw [← e2]; exact hw
    exact (hF _ hw').trans ((ev_congr (e2 w').symm hw' hw φ).trans (evalAt_comp _ tr le_rfl hw hw φ))
  rw [fderiv_comp_add_left, add_zero, ← evalAt_comp _ tr le_rfl h' h' φ, ev_congr e1 h' h] at this
  exact this

theorem ex_closed (hu : UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e) {W : X.A.Opens} (hW : IsAffineOpen W) {N : ℕ}
    (co : (Fin g → ℂ) → Fin N → ℂ) (hc : ContinuousOn co {w | ⊤ ≤ ex gA e w ⁻¹ᵁ W})
    (hg : ∀ φ, ∃ G : (Fin N → ℂ) → ℂ, Continuous G ∧ ∀ w (h : ⊤ ≤ ex gA e w ⁻¹ᵁ W), evalAt _ W h φ = G (co w))
    (R : ℝ) : IsClosed {w | ⊤ ≤ ex gA e w ⁻¹ᵁ W ∧ ‖co w‖ ≤ R} := by
  refine isClosed_of_closure_subset fun w hw => ?_
  haveI := X.bundle.proper
  haveI : X.A.IsSeparated := ⟨by rw [← Limits.terminal.comp_from X.f]; infer_instance⟩
  let b : ↥(Sp ℂ) := (⟨⊥, inferInstance⟩ : PrimeSpectrum ℂ)
  obtain ⟨V, hV, hbV, -⟩ := exists_isAffineOpen_mem_and_subset (x := ex gA e w b) (U := ⊤) trivial
  have hwV : ⊤ ≤ ex gA e w ⁻¹ᵁ V := fun p _ => by
    rw [show p = b from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]; exact hbV
  have hoV := (exists_differentiableOn_evalAt (gA := gA) hu V 0).1
  have hw2 := hoV.inter_closure ⟨hwV, hw⟩
  haveI := mem_closure_iff_comap_neBot.1 hw2
  obtain ⟨F, hF0⟩ := Ultrafilter.exists_le (comap (Subtype.val : ↥({w | ⊤ ≤ ex gA e w ⁻¹ᵁ V} ∩
    {w | ⊤ ≤ ex gA e w ⁻¹ᵁ W ∧ ‖co w‖ ≤ R}) → _) (𝓝 w))
  have hF := tendsto_iff_comap.2 hF0
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : Fin N → ℂ) R).ultrafilter_le_nhds (F.map fun j => co j.1) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact univ_mem' fun j => mem_closedBall_zero_iff.2 j.2.2.2)
  have hwW : ⊤ ≤ ex gA e w ⁻¹ᵁ W := by
    refine sepLim hW hV F.toFilter (fun j => ex gA e j.1) _ (fun j => j.2.2.1) (fun j => j.2.1) hwV
      (fun φ => ?_) fun φ => ?_
    · obtain ⟨G, hG, h⟩ := hg φ
      exact ⟨G z, ((hG.tendsto z).comp hz).congr fun j => (h _ _).symm⟩
    · obtain ⟨-, G, hG, h⟩ := exists_differentiableOn_evalAt (gA := gA) hu V φ
      rw [← h w hwV]
      exact ((hG.continuousOn.continuousAt (hoV.mem_nhds hwV)).tendsto.comp hF).congr fun j => h _ _
  refine ⟨hwW, le_of_tendsto ((hc.continuousAt ((exists_differentiableOn_evalAt (gA := gA) hu W 0).1.mem_nhds hwW)).norm.tendsto.comp hF)
    (Eventually.of_forall fun j => j.2.2.2)⟩
end ExponentialChartDifferential
end UniformisedCompactification
end
end
section
open MvPolynomial Filter Topology CategoryTheory AlgebraicGeometry
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.RingValuedSectionValues
open scoped TensorProduct
noncomputable section
namespace UniformisedCompactification
open ExponentialChartDifferential
theorem chart_period_bound_with_pole : ChartPeriodBoundWithPole := by
  intro T _ _ _ g X d bs m hm
  obtain ⟨W, hW, f, N, x, hf, hg, h0⟩ := exData X m hm
  obtain ⟨D, hD⟩ := exD X d bs W hW
  obtain ⟨s, A, hA⟩ := unif_exp (structureMapToSections X.f W f) (fun p : Fin N × Fin g => D (x p.1) p.2) (eval₂ (structureMapToSections X.f W) x)
    (fun b => C f * b) (fun b => by simp) fun p => hg _
  obtain ⟨B, c, hc, hB⟩ := linInv (Matrix.of fun k j => constantCoeff (A (k, j))) m fun v hv => by
    letI := Ideal.Quotient.field m
    exact injMod X d bs hW x D hD hg h0 (fun k j => A (k, j)) (fun k j => hA (k, j)) (T ⧸ m)
      (IsUnit.mk0 _ fun h => hf (Ideal.Quotient.eq_zero_iff_mem.1 h)) v fun i => congrFun hv i
  refine ⟨f * c, s + 1, s, N, fun k j => C (c ^ s) * A (k, j), fun i k => f ^ (s + 1) * B i k,
    fun h => (hm.isPrime.mem_or_mem h).elim hf hc, fun i j => ?_, ?_⟩
  · have := congrFun (congrFun hB i) j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    rw [Finset.sum_congr rfl fun k _ => show _ = f ^ (s + 1) * c ^ s * (B i k * constantCoeff (A (k, j))) by
      rw [map_mul, constantCoeff_C]; ring, ← Finset.mul_sum, this]
    split_ifs <;> ring
  intro σ Y gA d' b' Λ e ℓ hb hτ hu hl hℓ hσ
  rw [map_mul, mul_ne_zero_iff] at hσ
  choose F hF1 hF2 using fun φ => (exists_differentiableOn_evalAt (gA := gA) hu W φ).2
  have hU := (exists_differentiableOn_evalAt (gA := gA) hu W 0).1
  have hev : ∀ w (h : ⊤ ≤ ex gA e w ⁻¹ᵁ W) {n φ Q}, structureMapToSections X.f W f ^ n * φ = eval₂ (structureMapToSections X.f W) x Q →
      evalAt _ W h φ = (σ f ^ n)⁻¹ * eval₂ σ.toRingHom (fun k => F (x k) w) Q := fun w h n φ Q hQ => by
    rw [funext fun k => hF2 (x k) w h, ← ev_eval₂ X x σ.toRingHom _ (ex_over hb w) h hQ]
    exact (inv_mul_cancel_left₀ (pow_ne_zero _ hσ.1) _).symm
  refine ⟨{w | ⊤ ≤ ex gA e w ⁻¹ᵁ W}, fun w k => F (x k) w, hU, fun v hv => ?_, fun w hw => ?_,
    ex_closed hu hW _ (continuousOn_pi.2 fun k => (hF1 _).continuousOn) fun φ => ?_⟩
  · letI : Algebra T ℂ := σ.toRingHom.toAlgebra
    obtain ⟨h, hz⟩ := h0 ℂ (IsUnit.mk0 _ hσ.1)
    have e1 := ex_zero hb hu hv
    have h' : ⊤ ≤ ex gA e v ⁻¹ᵁ W := by rw [e1]; exact h
    exact ⟨h', funext fun k => (hF2 _ _ h').trans ((ev_congr e1 h' h _).trans (hz k))⟩
  · have hd : ∀ j φ, fderiv ℂ (F φ) w (Pi.single j 1) = evalAt _ W hw (D φ j) := fun j φ => by
      letI : Algebra T (DualNumber ℂ) := ((algebraMap ℂ _).comp σ.toRingHom).toAlgebra
      have ht : spm (algebraMap ℂ (DualNumber ℂ)) ≫ spm σ.toRingHom = spm (algebraMap T (DualNumber ℂ)) := by
        rw [← Spec.map_comp]; rfl
      let a : X.P (DualNumber ℂ) := ⟨spm (algebraMap ℂ _) ≫ ex gA e w, by rw [Category.assoc, ex_over hb, ht]⟩
      let ε : dualNumberIdeal := ⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩
      obtain ⟨h, hh⟩ := hD (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self (Pi.single j ε) a (le_comp _ _ hw)
      have hs : d.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self (ε ⊗ₜ bs j) =
          ∑ i, d.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self ((Pi.single j ε : Fin g → dualNumberIdeal) i ⊗ₜ bs i) := by
        rw [Finset.sum_eq_single j (fun i _ hi => by
          rw [Pi.single_eq_of_ne hi, TensorProduct.zero_tmul, AddMonoidHom.map_zero]) (by simp), Pi.single_eq_same]
      rw [← hℓ, ← ex_der hb hu hl (b' j) ht a _ w rfl ((hτ j).trans (congrArg Subtype.val hs)) W φ (F φ) (hF2 φ) h, hh,
        Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp), Pi.single_eq_same,
        show ∀ ψ, evalAt a.1 W (le_comp _ _ hw) ψ = _ from evalAt_spm_comp _ _ W hw _,
        show ∀ ψ, evalAt a.1 W (le_comp _ _ hw) ψ = _ from evalAt_spm_comp _ _ W hw _]
      simp [ε, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul]
    refine hasFDerivAt_pi'' fun k => ?_
    refine ((hF1 (x k)).differentiableAt (hU.mem_nhds hw)).hasFDerivAt.congr_fderiv (Eq.symm ?_)
    apply ContinuousLinearMap.coe_injective
    refine (Pi.basisFun ℂ (Fin g)).ext fun j => ?_
    rw [Pi.basisFun_apply]
    have := hd j (x k)
    rw [hev w hw (hA (k, j))] at this
    refine Eq.trans ?_ this.symm
    have h2 := hσ.2
    simp [ChartPeriodGap.matCLM, mul_pow]
    field_simp
  · obtain ⟨n, Q, hQ⟩ := hg φ
    refine ⟨fun z => (σ f ^ n)⁻¹ * eval₂ σ.toRingHom z Q, continuous_const.mul ?_, fun w h => hev w h hQ⟩
    simp only [← MvPolynomial.eval_map]
    exact MvPolynomial.continuous_eval _
end UniformisedCompactification
end
end
section
noncomputable section
namespace UniformisedCompactification
namespace OdeUnitBallBound

theorem rightDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {f' : E} {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) (h : HasDerivWithinAt f f' (Set.Icc 0 1) t) :
    HasDerivWithinAt f f' (Set.Ici t) t :=
  h.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Set.Icc_subset_Icc_left ht.1))

theorem firstBound {N g : ℕ} {A : (Fin N → ℂ) → (Fin g → ℂ) →L[ℂ] (Fin N → ℂ)} {K : ℝ} {v : Fin g → ℂ}
    {x : ℝ → Fin N → ℂ} (hAK : ∀ z, ‖z‖ ≤ 1 → ‖A z‖ ≤ K) (hx0 : x 0 = 0)
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x t‖ ≤ 1 → HasDerivWithinAt x (A (x t) v) (Set.Icc 0 1) t)
    (hc : ContinuousOn x (Set.Icc 0 1)) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hin : ∀ s ∈ Set.Ico (0 : ℝ) b, ‖x s‖ ≤ 1) : ‖x b‖ ≤ K * ‖v‖ * b := by
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment (f := x) (f' := fun s => A (x s) v)
    (C := K * ‖v‖) (a := 0) (b := b) (hc.mono (Set.Icc_subset_Icc_right hb.2))
    (fun s hs => rightDeriv ⟨hs.1, lt_of_lt_of_le hs.2 hb.2⟩
      (hx s ⟨hs.1, (lt_of_lt_of_le hs.2 hb.2).le⟩ (hin s hs)))
    (fun s hs => ((A (x s)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hAK _ (hin s hs)) (norm_nonneg v)))
    b ⟨hb.1, le_rfl⟩
  simpa [hx0] using key

theorem staysIn {N g : ℕ} {A : (Fin N → ℂ) → (Fin g → ℂ) →L[ℂ] (Fin N → ℂ)} {K : ℝ} {v : Fin g → ℂ}
    {x : ℝ → Fin N → ℂ} (hK : 0 < K) (hAK : ∀ z, ‖z‖ ≤ 1 → ‖A z‖ ≤ K) (hx0 : x 0 = 0)
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x t‖ ≤ 1 → HasDerivWithinAt x (A (x t) v) (Set.Icc 0 1) t)
    (hc : ContinuousOn x (Set.Icc 0 1)) (hsm : K * ‖v‖ < 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x t‖ ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, hlt⟩ := hcon
  have hcl : IsClosed (Set.Icc (0 : ℝ) 1 ∩ (fun s => ‖x s‖) ⁻¹' Set.Ici 1) :=
    ContinuousOn.preimage_isClosed_of_isClosed hc.norm isClosed_Icc isClosed_Ici
  have hcp : IsCompact (Set.Icc (0 : ℝ) 1 ∩ (fun s => ‖x s‖) ⁻¹' Set.Ici 1) :=
    isCompact_Icc.of_isClosed_subset hcl Set.inter_subset_left
  obtain ⟨t0, ⟨ht0, ht1⟩, hleast⟩ := hcp.exists_isLeast ⟨t, ht, hlt.le⟩
  have hb := firstBound hAK hx0 hx hc ht0 (fun s hs => by
    by_contra hgt
    push Not at hgt
    have := hleast ⟨⟨hs.1, (lt_of_lt_of_le hs.2 ht0.2).le⟩, hgt.le⟩
    exact absurd hs.2 (not_lt.mpr this))
  have h1 : (1 : ℝ) ≤ ‖x t0‖ := ht1
  have h2 : K * ‖v‖ * t0 ≤ K * ‖v‖ * 1 :=
    mul_le_mul_of_nonneg_left ht0.2 (mul_nonneg hK.le (norm_nonneg v))
  linarith

end OdeUnitBallBound

theorem odeGap : OdePathEscapeBound := by
  intro N g A K L μ v x hK hμ hL hAK hAL hA0 hx0 hx hc hx1 hv
  by_contra hlt
  obtain ⟨h1, h2⟩ := lt_min_iff.mp (not_le.mp hlt)
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsm : K * ‖v‖ < 1 := by
    have := (lt_div_iff₀ hK).mp h1
    linarith
  have hin := OdeUnitBallBound.staysIn hK hAK hx0 hx hc hsm
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := fun t : ℝ => x t - t • (A 0 v)) (f' := fun s => A (x s) v - A 0 v)
    (C := L * (K * ‖v‖) * ‖v‖) (a := 0) (b := 1)
    (hc.sub (continuous_id.smul continuous_const).continuousOn)
    (fun s hs => by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
      have := (OdeUnitBallBound.rightDeriv hs (hx s hs' (hin s hs'))).sub
        ((hasDerivAt_id s).smul_const (A 0 v)).hasDerivWithinAt
      have h' : HasDerivWithinAt (fun t : ℝ => x t - t • (A 0 v)) (A (x s) v - (1 : ℝ) • A 0 v) (Set.Ici s) s := this
      rw [one_smul] at h'
      exact h')
    (fun s hs => by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
      have hxs : ‖x s‖ ≤ K * ‖v‖ := by
        have hb := OdeUnitBallBound.firstBound hAK hx0 hx hc hs' (fun u hu => hin u ⟨hu.1, (lt_of_lt_of_le hu.2 hs'.2).le⟩)
        have : K * ‖v‖ * s ≤ K * ‖v‖ * 1 :=
          mul_le_mul_of_nonneg_left hs'.2 (mul_nonneg hK.le (norm_nonneg v))
        linarith
      have e : A (x s) v - A 0 v = (A (x s) - A 0) v := by simp
      rw [e]
      refine ((A (x s) - A 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
      exact (hAL _ (hin s hs')).trans (mul_le_mul_of_nonneg_left hxs hL))
    1 ⟨zero_le_one, le_rfl⟩
  have hw : ‖A 0 v‖ ≤ L * (K * ‖v‖) * ‖v‖ := by simpa [hx0, hx1] using key
  have hpos : 0 < 2 * L * K + 1 := by positivity
  have h3 := (lt_div_iff₀ hpos).mp h2
  have h4 := hA0 v
  have h5 := mul_lt_mul_of_pos_left h3 hn
  have h6 : 0 ≤ L * K * (‖v‖ * ‖v‖) := by positivity
  nlinarith

end UniformisedCompactification

namespace UniformisedCompactification
end UniformisedCompactification
end
end
section
open MvPolynomial CategoryTheory AlgebraicGeometry
open UnitaryShimuraModels (AbS evalAt)
open scoped TensorProduct
noncomputable section
namespace UniformisedCompactification

def ChartPeriodGap.perSet {T : Type} [CommRing T] [Algebra ℂ T] {g : ℕ} (X : AbS T g) (d : X.Lie)
    (bs : Module.Basis (Fin g) T d.V) (σ : T →ₐ[ℂ] ℂ) : Set ℝ := {ρ | ∃ (Y : AbS ℂ g) (gA : Y.A ⟶ X.A) (d' : Y.Lie)
    (b' : Fin g → d'.V), ∃ Λ e ℓ, UnitaryShimuraModels.AbS.IsBC σ.toRingHom X Y gA ∧
    (∀ j, letI : Algebra T (DualNumber ℂ) := ((algebraMap ℂ _).comp σ.toRingHom).toAlgebra
      (d'.τ (DualNumber ℂ) UnitaryShimuraModels.dualNumberIdeal UnitaryShimuraModels.dualNumberIdeal_mul_self (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ b' j)).1 ≫ gA =
      (d.τ (DualNumber ℂ) UnitaryShimuraModels.dualNumberIdeal UnitaryShimuraModels.dualNumberIdeal_mul_self (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ bs j)).1) ∧
    UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e ∧ UnitaryShimuraModels.IsLieDifferentialOfUniformization d' Λ e ℓ ∧ (∀ j, ℓ (b' j) = Pi.single j 1) ∧ ∃ v ∈ Λ, v ≠ 0 ∧ ρ = ‖v‖}

theorem hodgeBoundVector_of_chartSmooth (ho : OdePathEscapeBound) (hc : ChartPeriodGap.HodgeBoundChartSmooth) : HodgeBoundVector := by
  intro T _ _ _ g X d bs
  classical
  set Per := ChartPeriodGap.perSet X d bs with hPer
  have hP0 : ∀ σ, ∀ ρ ∈ Per σ, 0 ≤ ρ := by
    rintro σ ρ ⟨Y, gA, d', b', Λ, e, ℓ, -, -, -, -, -, v, -, -, rfl⟩
    exact norm_nonneg v
  have hloc : ∀ m : Ideal T, m.IsMaximal → ∃ c, ChartPeriodGap.GoodFor Per c ∧ c ∉ m := by
    intro m hm
    obtain ⟨f, r, s, Nx, A, B, hfm, hB, hch⟩ := hc T g X d bs m hm
    obtain ⟨S, hS⟩ : ∃ S : Finset T, S = insert f ((Finset.univ.biUnion fun k => Finset.univ.biUnion fun j =>
      (A k j).support.image fun m' => (A k j).coeff m') ∪ Finset.univ.biUnion fun i => Finset.univ.image (B i)) := ⟨_, rfl⟩
    obtain ⟨D, hDd⟩ : ∃ D : ℕ, D = ∑ k, ∑ j, (A k j).support.card := ⟨_, rfl⟩
    have hAS : ∀ k j m', m' ∈ (A k j).support → (A k j).coeff m' ∈ S := fun k j m' hm' => hS ▸
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _,
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hm'⟩⟩))
    have hBS : ∀ i k, B i k ∈ S := fun i k => hS ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩))
    have hD : ∀ k j, (A k j).support.card ≤ D := fun k j => hDd ▸
      (Finset.single_le_sum (f := fun j => (A k j).support.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun k => ∑ j, (A k j).support.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    have hC0 : (0 : ℝ) ≤ 3 * (((g : ℝ) + 1) * ((Nx : ℝ) + 1) * ((D : ℝ) + 1)) ^ 3 := by
      have : (0 : ℝ) ≤ ((g : ℝ) + 1) * ((Nx : ℝ) + 1) * ((D : ℝ) + 1) := by positivity
      positivity
    refine ⟨f ^ (r + s + 1), ?_, fun h => hfm (hm.isPrime.mem_of_pow_mem _ h)⟩
    refine ⟨S, r + 2 * s + 4, 3 * (((g : ℝ) + 1) * ((Nx : ℝ) + 1) * ((D : ℝ) + 1)) ^ 3, hC0, ?_⟩
    rintro σ ρ ⟨Y, gA, d', b', Λ, e, ℓ, hBC, hτ, hU, hL, hℓ, v, hvΛ, hv0, rfl⟩
    by_cases hσ : σ f = 0
    · rw [map_pow, hσ, zero_pow (by omega), norm_zero]
      exact mul_nonneg (mul_nonneg hC0
        (pow_nonneg (zero_le_one.trans (ChartPeriodGap.one_le_pointWeight σ S)) _)) (norm_nonneg _)
    obtain ⟨U, co, hUo, hΛ, hd, hcl⟩ := hch σ Y gA d' b' Λ e ℓ hBC hτ hU hL hℓ hσ
    exact ChartPeriodGap.chartGap ho A B f r s hB S (hS ▸ Finset.mem_insert_self f _) hAS hBS D hD σ hσ v U co hUo
      (hΛ 0 (zero_mem _)) (hΛ v hvΛ) hd (hcl 1) hv0
  obtain ⟨S, N, C, -, h1⟩ := ChartPeriodGap.good_one Per hP0 hloc
  refine ⟨1, S, N, C, one_mem _, fun σ Y gA d' b' Λ e ℓ hBC hτ hU hL hℓ v hv hv0 => ?_⟩
  exact h1 σ _ ⟨Y, gA, d', b', Λ, e, ℓ, hBC, hτ, hU, hL, hℓ, v, hv, hv0, rfl⟩

theorem frame_period_bound_of_odeGap (ho : OdePathEscapeBound) (hc : ChartPeriodBoundWithPole) : HodgeBoundVector := hodgeBoundVector_of_chartSmooth ho hc

theorem frame_period_bound_of_pole_chart (hc : ChartPeriodBoundWithPole) : HodgeBoundVector := hodgeBoundVector_of_chartSmooth odeGap hc

theorem frame_period_bound_of_chart (hc : HodgeBoundChart) : HodgeBoundVector := hodgeBoundVector_of_chartSmooth odeGap (fun T _ _ _ g X d bs m hm => by
  obtain ⟨f, r, Nx, A, B, hfm, hB, hch⟩ := hc T g X d bs m hm
  refine ⟨f, r, 0, Nx, A, B, hfm, hB, fun σ Y gA d' b' Λ e ℓ h1 h2 h3 h4 h5 h6 => ?_⟩
  obtain ⟨U, co, a, b, c, e'⟩ := hch σ Y gA d' b' Λ e ℓ h1 h2 h3 h4 h5 h6
  exact ⟨U, co, a, b, fun w hw => by simpa using c w hw, e'⟩)

end UniformisedCompactification
end
end
section
namespace UniformisedCompactification
theorem lie_frame_period_bound : HodgeBoundVector := frame_period_bound_of_pole_chart chart_period_bound_with_pole
end UniformisedCompactification
end
section
open MvPolynomial CategoryTheory AlgebraicGeometry
open UnitaryShimuraModels (AbS evalAt)
open scoped TensorProduct
noncomputable section
namespace UniformisedCompactification
namespace CoverPointsLatticeBasis

def PeriodHeightLowerBound : Prop := ∀ (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (g : ℕ) (X : AbS T g)
  (d : X.Lie) (bs : Module.Basis (Fin g) T d.V), ∃ (S : Finset T) (N : ℕ) (C : ℝ),
  ∀ (σ : T →ₐ[ℂ] ℂ) (Y : AbS ℂ g) (gA : Y.A ⟶ X.A) (d' : Y.Lie) (b' : Fin g → d'.V) Λ e ℓ,
    UnitaryShimuraModels.AbS.IsBC σ.toRingHom X Y gA →
    (∀ j, letI : Algebra T (DualNumber ℂ) := ((algebraMap ℂ _).comp σ.toRingHom).toAlgebra
      (d'.τ (DualNumber ℂ) UnitaryShimuraModels.dualNumberIdeal UnitaryShimuraModels.dualNumberIdeal_mul_self (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ b' j)).1 ≫ gA =
      (d.τ (DualNumber ℂ) UnitaryShimuraModels.dualNumberIdeal UnitaryShimuraModels.dualNumberIdeal_mul_self (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ bs j)).1) →
    UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e → UnitaryShimuraModels.IsLieDifferentialOfUniformization d' Λ e ℓ → (∀ j, ℓ (b' j) = Pi.single j 1) →
    ∀ v ∈ Λ, v ≠ 0 → 1 ≤ C * (1 + ∑ s ∈ S, ‖σ s‖) ^ N * ‖v‖

theorem period_height_lower_bound : PeriodHeightLowerBound := by
  intro T _ _ _ g X d bs
  classical
  have hc : ChartPeriodGap.HodgeBoundChartSmooth := chart_period_bound_with_pole
  have ho := odeGap
  set Per := ChartPeriodGap.perSet X d bs with hPer
  have hP0 : ∀ σ, ∀ ρ ∈ Per σ, 0 ≤ ρ := by
    rintro σ ρ ⟨Y, gA, d', b', Λ, e, ℓ, -, -, -, -, -, v, -, -, rfl⟩
    exact norm_nonneg v
  have hloc : ∀ m : Ideal T, m.IsMaximal → ∃ c, ChartPeriodGap.GoodFor Per c ∧ c ∉ m := by
    intro m hm
    obtain ⟨f, r, s, Nx, A, B, hfm, hB, hch⟩ := hc T g X d bs m hm
    obtain ⟨S, hS⟩ : ∃ S : Finset T, S = insert f ((Finset.univ.biUnion fun k => Finset.univ.biUnion fun j =>
      (A k j).support.image fun m' => (A k j).coeff m') ∪ Finset.univ.biUnion fun i => Finset.univ.image (B i)) := ⟨_, rfl⟩
    obtain ⟨D, hDd⟩ : ∃ D : ℕ, D = ∑ k, ∑ j, (A k j).support.card := ⟨_, rfl⟩
    have hAS : ∀ k j m', m' ∈ (A k j).support → (A k j).coeff m' ∈ S := fun k j m' hm' => hS ▸
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _,
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hm'⟩⟩))
    have hBS : ∀ i k, B i k ∈ S := fun i k => hS ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩))
    have hD : ∀ k j, (A k j).support.card ≤ D := fun k j => hDd ▸
      (Finset.single_le_sum (f := fun j => (A k j).support.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun k => ∑ j, (A k j).support.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    have hC0 : (0 : ℝ) ≤ 3 * (((g : ℝ) + 1) * ((Nx : ℝ) + 1) * ((D : ℝ) + 1)) ^ 3 := by
      have : (0 : ℝ) ≤ ((g : ℝ) + 1) * ((Nx : ℝ) + 1) * ((D : ℝ) + 1) := by positivity
      positivity
    refine ⟨f ^ (r + s + 1), ?_, fun h => hfm (hm.isPrime.mem_of_pow_mem _ h)⟩
    refine ⟨S, r + 2 * s + 4, 3 * (((g : ℝ) + 1) * ((Nx : ℝ) + 1) * ((D : ℝ) + 1)) ^ 3, hC0, ?_⟩
    rintro σ ρ ⟨Y, gA, d', b', Λ, e, ℓ, hBC, hτ, hU, hL, hℓ, v, hvΛ, hv0, rfl⟩
    by_cases hσ : σ f = 0
    · rw [map_pow, hσ, zero_pow (by omega), norm_zero]
      exact mul_nonneg (mul_nonneg hC0
        (pow_nonneg (zero_le_one.trans (ChartPeriodGap.one_le_pointWeight σ S)) _)) (norm_nonneg _)
    obtain ⟨U, co, hUo, hΛ, hd, hcl⟩ := hch σ Y gA d' b' Λ e ℓ hBC hτ hU hL hℓ hσ
    exact ChartPeriodGap.chartGap ho A B f r s hB S (hS ▸ Finset.mem_insert_self f _) hAS hBS D hD σ hσ v U co hUo
      (hΛ 0 (zero_mem _)) (hΛ v hvΛ) hd (hcl 1) hv0
  obtain ⟨S, N, C, -, h1⟩ := ChartPeriodGap.good_one Per hP0 hloc
  refine ⟨S, N, C, fun σ Y gA d' b' Λ e ℓ hBC hτ hU hL hℓ v hv hv0 => ?_⟩
  have := h1 σ _ ⟨Y, gA, d', b', Λ, e, ℓ, hBC, hτ, hU, hL, hℓ, v, hv, hv0, rfl⟩
  simpa [ChartPeriodGap.pw] using this
end CoverPointsLatticeBasis
end UniformisedCompactification
end
end
