import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TopClass.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.RootSystems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.FractionalPowers
section

open Function
namespace PerfectRingCohomology.K.CubeChainAlternatingForms
noncomputable section
variable {p : ℕ} [Fact p.Prime] {d : ℕ} {A : Type} [CommRing A]
abbrev f0 : Fin (d + 1) → A := Pi.single 0 1
abbrev eb (j : Fin d) : Fin (d + 1) → A := Pi.single j.succ 1
def tj (j : Fin d) : (Fin (d + 1) → A) →ₗ[A] (Fin (d + 1) → A) :=
  LinearMap.id + (LinearMap.proj 0).smulRight (eb j)
theorem tj_apply_eq_add_smul (j : Fin d) (w : Fin (d + 1) → A) : tj j w = w + w 0 • eb j := rfl
theorem tj_f0_eq_add (j : Fin d) : tj j (f0 : Fin (d + 1) → A) = f0 + eb j := by simp [tj_apply_eq_add_smul]
theorem tj_eb_eq (j i : Fin d) : tj j (eb i : Fin (d + 1) → A) = eb i := by
  simp [tj_apply_eq_add_smul, Fin.succ_ne_zero]
def ConsOneVector (v : ℤ_[p] →+ A) (y : Fin d → ℤ_[p]) : Fin (d + 1) → A := Fin.cons 1 fun i => v (y i)
theorem Ev_zero (v : ℤ_[p] →+ A) : ConsOneVector (d := d) v 0 = f0 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [ConsOneVector, Fin.succ_ne_zero]
theorem Ev_add (v : ℤ_[p] →+ A) (h1 : v 1 = 1) (j : Fin d) (y : Fin d → ℤ_[p]) :
    ConsOneVector v (Pi.single j 1 + y) = tj j (ConsOneVector v y) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [ConsOneVector, tj_apply_eq_add_smul, Fin.succ_ne_zero]
  · by_cases e : i = j
    · subst e; simp [ConsOneVector, tj_apply_eq_add_smul, h1, add_comm]
    · simp [ConsOneVector, tj_apply_eq_add_smul, e, Pi.single_apply]
theorem card_lt {q : ℕ} (S : Finset (Fin d)) (h : S.card = q) (r : Fin q) :
    (S.filter (· < S.orderEmbOfFin h r)).card = r := by
  have : S.filter (· < S.orderEmbOfFin h r) = (Finset.Iio r).map (S.orderEmbOfFin h).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨a, b⟩
      have : x ∈ Set.range (S.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact a
      obtain ⟨k, rfl⟩ := this
      exact ⟨k, (S.orderEmbOfFin h).lt_iff_lt.1 b, rfl⟩
    · rintro ⟨k, a, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, (S.orderEmbOfFin h).lt_iff_lt.2 a⟩
  rw [this, Finset.card_map, Fin.card_Iio]
theorem erase_emb {q : ℕ} (S : Finset (Fin d)) (h : S.card = q + 1) (r : Fin (q + 1))
    (h' : (S.erase (S.orderEmbOfFin h r)).card = q) :
    ⇑((S.erase (S.orderEmbOfFin h r)).orderEmbOfFin h') = S.orderEmbOfFin h ∘ r.succAbove := by
  refine (Finset.orderEmbOfFin_unique h' (fun x => ?_) ?_).symm
  · simp only [comp_apply, Finset.mem_erase]
    exact ⟨fun e => Fin.succAbove_ne r x ((S.orderEmbOfFin h).injective e),
      Finset.orderEmbOfFin_mem _ _ _⟩
  · exact (S.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove r)
theorem kv_alternating_eq_factorial_smul (v : ℤ_[p] →+ A) (h1 : v 1 = 1) (q : ℕ)
    (B : (Fin (d + 1) → A) [⋀^Fin (q + 1)]→ₗ[A] A) (S : Finset (Fin d)) (h : S.card = q) :
    kv q S (fun y => B fun i => ConsOneVector v (y i)) =
      (q.factorial : ℤ) • B (Fin.cons f0 fun i => eb (S.orderEmbOfFin h i)) := by
  induction q generalizing S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 h
    simp only [kv, if_true, Nat.factorial_zero, Nat.cast_one, one_smul]
    congr 1
    funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    simp [Ev_zero (d := d) v]
  | succ q ih =>
    have key : ∀ j ∈ S, sgn j S • kv q (S.erase j) (fun y =>
        B fun i => ConsOneVector v ((Fin.cons 0 fun i => Pi.single j 1 + y i : Fin (q + 2) → _) i)) =
        (q.factorial : ℤ) • B (Fin.cons f0 fun i => eb (S.orderEmbOfFin h i)) := fun j hj => by
      have : j ∈ Set.range (S.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hj
      obtain ⟨r, rfl⟩ := this
      have h' : (S.erase (S.orderEmbOfFin h r)).card = q := by
        rw [Finset.card_erase_of_mem hj, h]; rfl
      let C := B.curryLeft f0
      let B' := C.compLinearMap (tj (S.orderEmbOfFin h r))
      have e1 : (fun y : Fin (q + 1) → Fin d → ℤ_[p] => B fun i => ConsOneVector v ((Fin.cons 0 fun i =>
          Pi.single (S.orderEmbOfFin h r) 1 + y i : Fin (q + 2) → _) i)) =
          fun y => B' fun i => ConsOneVector v (y i) := by
        funext y
        change _ = B (Matrix.vecCons f0 (fun i => tj _ (ConsOneVector v (y i))))
        congr 1
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [Ev_zero]
        · simp [Ev_add v h1]
      have e2 : B' (Fin.cons f0 fun i => eb ((S.erase (S.orderEmbOfFin h r)).orderEmbOfFin h' i)) =
          C (Matrix.vecCons (eb (S.orderEmbOfFin h r)) fun i => eb (S.orderEmbOfFin h (r.succAbove i))) := by
        have : (fun i => tj (S.orderEmbOfFin h r) ((Fin.cons f0 fun i => eb
            ((S.erase (S.orderEmbOfFin h r)).orderEmbOfFin h' i) : Fin (q + 1) → Fin (d + 1) → A) i)) =
            Matrix.vecCons (f0 + eb (S.orderEmbOfFin h r))
              fun i => eb (S.orderEmbOfFin h (r.succAbove i)) := by
          funext i
          refine Fin.cases ?_ (fun i => ?_) i
          · simp [tj_f0_eq_add]
          · simp [tj_eb_eq, erase_emb S h r h']
        change C _ = _
        erw [this]
        rw [← AlternatingMap.curryLeft_apply_apply, map_add, AlternatingMap.curryLeft_same]
        simp
      have e3 : (Matrix.vecCons (eb (S.orderEmbOfFin h r)) fun i => eb (S.orderEmbOfFin h (r.succAbove i))
          : Fin (q + 1) → Fin (d + 1) → A) =
          (fun i => eb (S.orderEmbOfFin h i)) ∘ r.cycleRange.symm := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [Fin.cycleRange_symm_zero]
        · simp [Fin.cycleRange_symm_succ]
      have e4 : sgn (S.orderEmbOfFin h r) S = (-1) ^ (r : ℕ) := by rw [sgn, card_lt]
      rw [e1, ih B' _ h', e2, e3, AlternatingMap.map_perm, Equiv.Perm.sign_symm, Fin.sign_cycleRange, e4]
      have e5 : C (fun i => eb (S.orderEmbOfFin h i)) =
          B (Fin.cons f0 fun i => eb (S.orderEmbOfFin h i)) := rfl
      rw [e5, Units.smul_def, smul_comm, smul_smul]
      have e6 : ((-1 : A) ^ (r : ℕ)) * (-1) ^ (r : ℕ) = 1 := by rw [← mul_pow]; simp
      simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
      linear_combination ((q.factorial : A) * B (Fin.cons f0 fun i => eb (S.orderEmbOfFin h i))) * e6
    rw [kv, Finset.sum_congr rfl key, Finset.sum_const, h, Nat.factorial_succ]
    simp [mul_smul, Nat.cast_mul]
theorem kv_det_eq_factorial_smul (v : ℤ_[p] →+ A) (h1 : v 1 = 1) (x : A) :
    kv d Finset.univ (fun y : Fin (d + 1) → Fin d → ℤ_[p] => x * vol fun j i => v (y j i)) =
      (d.factorial : ℤ) • x := by
  have := kv_alternating_eq_factorial_smul v h1 d (x • Matrix.detRowAlternating) Finset.univ (by simp)
  have e : (fun y : Fin (d + 1) → Fin d → ℤ_[p] => x * vol fun j i => v (y j i)) = fun y =>
      (x • Matrix.detRowAlternating : (Fin (d + 1) → A) [⋀^Fin (d + 1)]→ₗ[A] A) fun i => ConsOneVector v (y i) := by
    funext y
    rw [vol_eq]
    rfl
  rw [e, this]
  congr 1
  have e2 : (Fin.cons f0 fun i => eb ((Finset.univ.orderEmbOfFin (by simp) : Fin d ↪o Fin d) i) :
      Fin (d + 1) → Fin (d + 1) → A) = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) A) := by
    have hs : ⇑(Finset.univ.orderEmbOfFin (by simp) : Fin d ↪o Fin d) = id :=
      (Finset.orderEmbOfFin_unique _ (fun x => Finset.mem_univ _) strictMono_id).symm
    funext i k
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [hs, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [AlternatingMap.smul_apply, e2]
  change x * Matrix.det 1 = x
  simp
end
end PerfectRingCohomology.K.CubeChainAlternatingForms
end
section

open CategoryTheory Function PadicHodge Ideal
namespace PerfectRingCohomology.K
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ}
variable {R R' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R']
variable (R) in
abbrev AffineModPowCohomology (n q : ℕ) : Type 2 := FunctorExtGroup (ZZ (TestObjectOver ι R)) (RelativeModPowFunctor ι R n) q
variable (R) in
@[reducible] def AffineCoefficients (n : ℕ) : CoefficientsReceivingRing p (TestObjectOver ι R) (IntegralBaseChange ι R) :=
  ⟨CategoryOfElements.π _, RelativeModPowFunctor ι R n, fun c => (RelativeTestRingModPow.mk ι c n).toAddMonoidHom, fun _ _ _ _ => rfl⟩
def IsWedgeDerivationClass (n : ℕ) (x : IntegralBaseChange ι R) (v : Fin d → R) (z : AffineModPowCohomology ι R n d) : Prop :=
  IsBoundaryWedgeClass (AffineCoefficients ι R n) (h := ptF _) (fun c _ => TestObjectOver.ro c x) (fun c _ i => c.2.1 (v i)) z
theorem ro_G_obj (φ : R →ₐ[R₀] R') (c : TestObjectOver ι R') (x : IntegralBaseChange ι R) :
    TestObjectOver.ro ((TestObjectOver.G ι φ).obj c) x = c.ro (IntegralBaseChange.map ι φ x) :=
  RingHom.congr_fun (IntegralBaseChange.ext (f := TestObjectOver.ro ((TestObjectOver.G ι φ).obj c)) (g := c.ro.comp (IntegralBaseChange.map ι φ))
    (fun a => by rw [RingHom.comp_apply, IntegralBaseChange.map_o, TestObjectOver.ro_apply_o, TestObjectOver.ro_apply_o])
    fun a => by rw [RingHom.comp_apply, IntegralBaseChange.map_r, TestObjectOver.ro_apply_r, TestObjectOver.ro_apply_r]; rfl) x
def uA (φ : R →ₐ[R₀] R') (n : ℕ) :
    (ab _).obj (TestObjectOver.G ι φ ⋙ RelativeModPowFunctor ι R n) ⟶ (ab _).obj (RelativeModPowFunctor ι R' n) where
  app c := AddCommGrpCat.ofHom (AddMonoidHom.id (ULift.{1} (RelativeTestRingModPow ι c n)))
  naturality _ _ _ := rfl
theorem semilinear_base_change_map (φ : R →ₐ[R₀] R') (n : ℕ) : Semi (IntegralBaseChange.map ι φ) (uA ι φ n) := fun r => by
  ext c x
  exact congrArg (fun t => ULift.up (RelativeTestRingModPow.mk ι c n t * (show RelativeTestRingModPow ι c n from x.down))) (ro_G_obj ι φ c r)
def ρA (φ : R →ₐ[R₀] R') (n q : ℕ) : AffineModPowCohomology ι R n q →ₛₗ[IntegralBaseChange.map ι φ] AffineModPowCohomology ι R' n q :=
  (FunctorExtGroup.semilinearMap₂ (P := ZZ (TestObjectOver ι R')) (uA ι φ n) (semilinear_base_change_map ι φ n)).comp (FunctorExtGroup.res (TestObjectOver.G ι φ))
theorem ρA_eq (φ : R →ₐ[R₀] R') (n q : ℕ) (z) :
    ρA ι φ n q z = pull (TestObjectOver.G ι φ) (uA ι φ n) q z := rfl
variable (R₀ R) in
def LCh (d : ℕ) : Prop := ∃ s : Finset R, span (s : Set R) = ⊤ ∧
  ∀ x ∈ s, ∃ T : Fin d → Localization.Away x, Chart R₀ T
variable (p)
structure Hyp : Prop where
  ac : L.ChartCohomologyComparison p
  cmp : L.Cmp p
  nat : L.Nat p
  tor : L.TorAll p
  chg : L.ChgAll p
  good : ∀ n, Good (UntiltModPowFunctor p n)
  finitary₂ : ∀ n, IsFinitaryFunctor (UntiltModPowFunctor p n)
  kc : T.KosCont.{0}
  ke : T.KosEnds.{0}
def ChartTopCohomology : Prop := ∀ d : ℕ, ∃ c : ℕ, ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {R : Type} [CommRing R]
  [Algebra R₀ R] (T : Fin d → R), Chart R₀ T → ∀ n,
    (∀ q, d < q → ∀ z : AffineModPowCohomology ι R n q, (p : IntegralBaseChange ι R) ^ c • z = 0) ∧
    (∀ z : AffineModPowCohomology ι R n d, ∃ x, IsWedgeDerivationClass ι n x T ((p : IntegralBaseChange ι R) ^ c • z)) ∧
    ∀ x, IsWedgeDerivationClass ι n x T 0 → (p : IntegralBaseChange ι R) ^ n ∣ (p : IntegralBaseChange ι R) ^ c * x
def LZc : Prop := ∃ c : ℕ, ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ} {R R' : Type}
  [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R'] [Algebra R R'] [IsScalarTower R₀ R R']
  (T : Fin d → R), Chart R₀ T → ∀ (s : R) [IsLocalization.Away s R'] (n q : ℕ),
    (∀ z, ρA ι (IsScalarTower.toAlgHom R₀ R R') n q z = 0 →
      ∃ N : ℕ, ((p : IntegralBaseChange ι R) ^ c * IntegralBaseChange.r ι s ^ N) • z = 0) ∧
    ∀ z', ∃ (N : ℕ) (z : AffineModPowCohomology ι R n q), ρA ι (IsScalarTower.toAlgHom R₀ R R') n q z =
      IntegralBaseChange.map ι (IsScalarTower.toAlgHom R₀ R R') ((p : IntegralBaseChange ι R) ^ c * IntegralBaseChange.r ι s ^ N) • z'
def ChartLocalizationKernel : Prop := ∀ q : ℕ, ∃ c : ℕ, ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ} {R R' : Type}
  [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R'] [Algebra R R'] [IsScalarTower R₀ R R'],
  LCh R₀ R d → ∀ (s : R) [IsLocalization.Away s R'] (n : ℕ) (z : AffineModPowCohomology ι R n q),
    ρA ι (IsScalarTower.toAlgHom R₀ R R') n q z = 0 →
      ∃ N : ℕ, ((p : IntegralBaseChange ι R) ^ c * IntegralBaseChange.r ι s ^ N) • z = 0
end
end PerfectRingCohomology.K
end
section

open CategoryTheory Function PadicHodge Ideal
namespace PerfectRingCohomology.K.CubeChainAlternatingForms
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem zeta_dvd : zeta p 1 - 1 ∣ (p : PadicComplexIntegers₃ p) := by
  have h := (ToricTowerCochains.prim (p := p) 1).geom_sum_eq_zero (by simpa using (Fact.out : p.Prime).one_lt)
  rw [pow_one] at h
  have e : (p : PadicComplexIntegers₃ p) = ∑ i ∈ Finset.range p, (1 - zeta p 1 ^ i) := by
    rw [Finset.sum_sub_distrib, h]; simp
  rw [e]
  refine Finset.dvd_sum fun i _ => ?_
  have := sub_dvd_pow_sub_pow (zeta p 1) 1 i
  rw [one_pow] at this
  exact (dvd_sub_comm).1 this
theorem beta_dvd : beta (ε₀ p) ∣ (p : PadicComplexIntegers₃ p) := by
  obtain ⟨m, h1, h2⟩ := beta_spec (e := ε₀ p) (fl1 (p := p)).ep.1
  obtain ⟨u, hu⟩ := (ai (p := p)).mu
  have e : mu p = xi p * m := h1
  rw [e, mul_assoc, mul_comm (mu1 p)] at hu
  have h3 : m * u = mu1 p := mul_left_cancel₀ (PadicHodge.G.xi_ne (p := p)) hu
  have h4 : θ p (mu1 p) = zeta p 1 - 1 := by
    rw [ToricTowerCochains.zeta_one, mu1, map_sub, map_one]
    exact congrArg (· - 1) (WittVector.fontaineTheta_teichmuller _)
  refine Dvd.dvd.trans ?_ zeta_dvd
  rw [← h4, ← h3, map_mul, h2]
  exact dvd_mul_right _ _
variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {d : ℕ} {R : Type} [CommRing R] [Algebra R₀ R]
  {T : Fin d → R}
omit [Fact p.Prime] in
def a0 : Fin d → FractionalExponent p := fun _ => ⟨0, by simp⟩
omit [Fact p.Prime] in
theorem m_a0 : FractionalExponent.m (a0 : Fin d → FractionalExponent p) = 1 := rfl
variable (b : Module.Basis (Fin d → FractionalExponent p) (IntegralBaseChange ι R) (ToricTowerRing ι T)) (hb : ∀ a, b a = ToricTowerRing.X ι T (FractionalExponent.m a))
include hb
theorem act_b (γ : Gam p d) (a) : ToricTowerRing.act ι T γ (b a) = IntegralBaseChange.o ι R (chi γ (FractionalExponent.m a)) • b a := by
  rw [hb, ToricTowerRing.act_X, Algebra.smul_def]; rfl
theorem coord_act (γ : Gam p d) (w : ToricTowerRing ι T) : b.coord a0 (ToricTowerRing.act ι T γ w) = b.coord a0 w := by
  have : (b.coord a0) ∘ₗ (ToricTowerRing.act ι T γ).toLinearMap = b.coord a0 := b.ext fun a => by
    rw [LinearMap.comp_apply]
    change b.coord a0 (ToricTowerRing.act ι T γ (b a)) = _
    rw [act_b b hb, map_smul]
    by_cases e : a = a0
    · subst e; rw [m_a0, map_one, map_one, one_smul]
    · simp [Module.Basis.coord_apply, e]
  exact LinearMap.congr_fun this w
theorem coord_alg (x : IntegralBaseChange ι R) : b.coord a0 (algebraMap _ _ x) = x := by
  have : (1 : ToricTowerRing ι T) = b a0 := by rw [hb, m_a0, map_one]
  rw [Algebra.algebraMap_eq_smul_one, this, map_smul]
  simp [Module.Basis.coord_apply]
theorem top_inj (n : ℕ) (x : IntegralBaseChange ι R) (h : algebraMap _ (ToricTowerModPow ι T n) x ∈
    (⨆ j, LinearMap.range ((ToricTowerModPow.sm ι T n).D j) : Submodule (IntegralBaseChange ι R) (ToricTowerModPow ι T n))) :
    (p : IntegralBaseChange ι R) ^ n ∣ x := by
  let K : Submodule (IntegralBaseChange ι R) (ToricTowerModPow ι T n) := Submodule.map
    (Ideal.Quotient.mkₐ (IntegralBaseChange ι R) (span {(p : ToricTowerRing ι T) ^ n})).toLinearMap
    (Submodule.comap (b.coord a0) (Ideal.span {(p : IntegralBaseChange ι R) ^ n}))
  have le : (⨆ j, LinearMap.range ((ToricTowerModPow.sm ι T n).D j) : Submodule (IntegralBaseChange ι R) (ToricTowerModPow ι T n)) ≤ K := by
    refine iSup_le fun j => ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨ToricTowerRing.act ι T (Pi.single j 1) w - w, ?_, rfl⟩
    change b.coord a0 _ ∈ Ideal.span {(p : IntegralBaseChange ι R) ^ n}
    rw [map_sub, coord_act b hb, sub_self]
    exact zero_mem _
  obtain ⟨w, hw, e⟩ := le h
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (show
    Ideal.Quotient.mk (span {(p : ToricTowerRing ι T) ^ n}) w = Ideal.Quotient.mk _ (algebraMap _ _ x) from e))
  have e2 : w = algebraMap _ _ x + ((p : IntegralBaseChange ι R) ^ n) • y := by
    rw [Algebra.smul_def, map_pow, map_natCast, mul_comm, hy]; ring
  have hw' : b.coord a0 w ∈ Ideal.span {(p : IntegralBaseChange ι R) ^ n} := hw
  rw [e2, map_add, map_smul, coord_alg b hb, smul_eq_mul] at hw'
  exact (dvd_add_left (dvd_mul_right _ _)).1 (Ideal.mem_span_singleton.1 hw')
theorem top_base (n : ℕ) (a : Fin d → FractionalExponent p) (e : a ≠ a0) :
    (p : IntegralBaseChange ι R) • Ideal.Quotient.mk (span {(p : ToricTowerRing ι T) ^ n}) (b a) ∈
    (⨆ j, LinearMap.range ((ToricTowerModPow.sm ι T n).D j) : Submodule (IntegralBaseChange ι R) (ToricTowerModPow ι T n)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 e
  have h : ∀ k : ℕ, ((FractionalExponent.m a).toAdd j : ℚ) * p ^ 0 ≠ k := fun k hk => by
    have h1 : (((a j).1 : NatAwayP p) : ℚ) < 1 := (a j).2
    have h2 : (((a j).1 : NatAwayP p) : ℚ) = k := by simpa using hk
    have h3 : k = 0 := by
      rw [h2] at h1
      exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast h1)
    exact hj (Subtype.ext (Subtype.ext (by rw [h2, h3]; rfl)))
  obtain ⟨u, hu⟩ := (ToricTowerCochains.den (p := p) (FractionalExponent.m a) j 0 h).trans zeta_dvd
  refine Submodule.mem_iSup_of_mem j ⟨Ideal.Quotient.mk _ (IntegralBaseChange.o ι R u • b a), ?_⟩
  change Ideal.Quotient.mk _ (ToricTowerRing.act ι T (Pi.single j 1) (IntegralBaseChange.o ι R u • b a) - IntegralBaseChange.o ι R u • b a) = _
  have e1 : IntegralBaseChange.o ι R (chi (Pi.single j 1) (FractionalExponent.m a) * u) - IntegralBaseChange.o ι R u = (p : IntegralBaseChange ι R) := by
    rw [← map_sub, show chi (Pi.single j 1) (FractionalExponent.m a) * u - u = (p : PadicComplexIntegers₃ p) by rw [hu]; ring, map_natCast]
  rw [map_smul, act_b b hb, smul_smul, ← sub_smul, ← map_mul, mul_comm u, e1]
  rfl
theorem top_coker (n : ℕ) (y : ToricTowerModPow ι T n) : ∃ r : IntegralBaseChange ι R, (p : IntegralBaseChange ι R) • y - algebraMap _ _ r ∈
    (⨆ j, LinearMap.range ((ToricTowerModPow.sm ι T n).D j) : Submodule (IntegralBaseChange ι R) (ToricTowerModPow ι T n)) := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hw : w ∈ Submodule.span (IntegralBaseChange ι R) (Set.range b) := b.span_eq ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    by_cases e : a = a0
    · subst e
      refine ⟨p, ?_⟩
      have : b a0 = 1 := by rw [hb, m_a0, map_one]
      rw [this, map_one, Algebra.smul_def, mul_one, sub_self]
      exact zero_mem _
    · exact ⟨0, by simpa using top_base b hb n a e⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    refine ⟨r + s, ?_⟩
    have := add_mem hr hs
    rw [map_add, map_add, smul_add]
    convert this using 1
    abel
  | smul c x _ hx =>
    obtain ⟨r, hr⟩ := hx
    refine ⟨c * r, ?_⟩
    have := Submodule.smul_mem _ c hr
    convert this using 1
    rw [smul_sub, smul_comm, Algebra.smul_def c (algebraMap _ _ r), ← map_mul]
    rfl
end
end PerfectRingCohomology.K.CubeChainAlternatingForms
end
section

open Function
namespace PerfectRingCohomology.K.Z
noncomputable section
variable {A B : Type} [CommRing A] [CommRing B] {σ : A →+* B}
def IsLocalizationUpToTorsion {N N' : Type*} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module B N'] (s : A)
    (f : N →ₛₗ[σ] N') : Prop :=
  (∀ y, f y = 0 → ∃ k : ℕ, s ^ k • y = 0) ∧ ∀ z, ∃ (k : ℕ) (y : N), f y = σ (s ^ k) • z
theorem IsLocalizationUpToTorsion.H {K : Cx A} {K' : Cx B} (φ : Cx.Hom σ K K') {s : A} (h : ∀ a, IsLocalizationUpToTorsion s (φ.f a)) (q : ℕ) :
    IsLocalizationUpToTorsion s (φ.H q) := by
  refine ⟨fun x hx => ?_, fun x' => ?_⟩
  · obtain ⟨z, rfl⟩ := K.cl_surj q x
    rw [Cx.Hom.H_cl, Cx.cl_eq_zero] at hx
    cases q with
    | zero =>
      obtain ⟨k, e⟩ := (h 0).1 z.1 hx
      refine ⟨k, ?_⟩
      rw [← map_smul, Cx.cl_eq_zero]
      exact (show (s ^ k • z).1 = 0 from e) ▸ zero_mem _
    | succ q =>
      obtain ⟨w', hw⟩ := hx
      obtain ⟨k, w, e⟩ := (h q).2 w'
      have hz : K.d (q + 1) z.1 = 0 := z.2
      obtain ⟨m, e'⟩ := (h (q + 1)).1 (s ^ k • z.1 - K.d q w) (by
        rw [map_sub, φ.comm, e, map_smulₛₗ, map_smulₛₗ, RingHom.id_apply, hw]
        exact sub_self _)
      refine ⟨m + k, ?_⟩
      rw [← map_smul, Cx.cl_eq_zero]
      refine ⟨s ^ m • w, ?_⟩
      rw [map_smul]
      rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at e'
      exact e'.symm
  · obtain ⟨z', rfl⟩ := K'.cl_surj q x'
    obtain ⟨k, x, e⟩ := (h q).2 z'.1
    have hz : K'.d q z'.1 = 0 := z'.2
    obtain ⟨m, e'⟩ := (h (q + 1)).1 (K.d q x) (by rw [φ.comm, e, map_smul, hz, smul_zero])
    refine ⟨m + k, K.cl q ⟨s ^ m • x, by
      change K.d q (s ^ m • x) = 0
      rw [map_smul]; exact e'⟩, ?_⟩
    rw [Cx.Hom.H_cl]
    refine (congrArg (K'.cl q) (Subtype.ext ?_ : _ = σ (s ^ (m + k)) • z')).trans (map_smul _ _ _)
    change φ.f q (s ^ m • x) = σ (s ^ (m + k)) • z'.1
    rw [map_smulₛₗ, e, smul_smul, pow_add, map_mul]
theorem fin_tors {N : Type*} [AddCommGroup N] [Module A N] {s : A} {S : Set N} (hS : S.Finite)
    (h : ∀ y ∈ S, ∃ k : ℕ, s ^ k • y = 0) : ∃ k : ℕ, ∀ y ∈ S, s ^ k • y = 0 := by
  choose! k hk using h
  obtain ⟨b, hb⟩ := (hS.image k).bddAbove
  refine ⟨b, fun y hy => ?_⟩
  obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le (hb ⟨y, hy, rfl⟩)
  rw [e, add_comm, pow_add, mul_smul, hk y hy, smul_zero]
theorem fin_lift {N N' : Type*} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module B N'] {s : A}
    {f : N →ₛₗ[σ] N'} (h : IsLocalizationUpToTorsion s f) {S : Set N'} (hS : S.Finite) :
    ∃ (k : ℕ) (g : N' → N), ∀ z ∈ S, f (g z) = σ (s ^ k) • z := by
  choose k y e using h.2
  obtain ⟨b, hb⟩ := (hS.image k).bddAbove
  refine ⟨b, fun z => s ^ (b - k z) • y z, fun z hz => ?_⟩
  rw [map_smulₛₗ, e, smul_smul, ← map_mul, ← pow_add, Nat.sub_add_cancel (hb ⟨z, hz, rfl⟩)]
section
variable {p d : ℕ} [Fact p.Prime] {N : Sm.{0} A (Fin d → ℤ_[p])} {N' : Sm.{0} B (Fin d → ℤ_[p])}
theorem IsLocalizationUpToTorsion.cx {s : A} {f : N.N →ₛₗ[σ] N'.N} (e : ∀ g x, f (N.ρ g x) = N'.ρ g (f x)) (h : IsLocalizationUpToTorsion s f)
    (a : ℕ) : IsLocalizationUpToTorsion s ((Sm.contMap f e).f a) := by
  refine ⟨fun y hy => ?_, fun z => ?_⟩
  · obtain ⟨k, hk⟩ := fin_tors (s := s) y.1.range_finite (by
      rintro _ ⟨x, rfl⟩
      exact h.1 _ (congrArg (fun u : N'.HomogeneousLocallyConstantCochains a => u.1 x) hy))
    exact ⟨k, Subtype.ext (LocallyConstant.ext fun x => hk _ ⟨x, rfl⟩)⟩
  · let u := KoszulComparison.homogeneousInhomogeneousEquiv N' a z
    obtain ⟨k, g, hg⟩ := fin_lift h u.range_finite
    refine ⟨k, (KoszulComparison.homogeneousInhomogeneousEquiv N a).symm (u.map g), ?_⟩
    apply (KoszulComparison.homogeneousInhomogeneousEquiv N' a).injective
    refine LocallyConstant.ext fun y => ?_
    have : (KoszulComparison.homogeneousInhomogeneousEquiv N a) ((KoszulComparison.homogeneousInhomogeneousEquiv N a).symm (u.map g)) y = g (u y) := by
      rw [LinearEquiv.apply_symm_apply]; rfl
    exact (congrArg f this).trans (hg _ ⟨y, rfl⟩)
end
end
end PerfectRingCohomology.K.Z
end
section

open CategoryTheory Function PadicHodge Ideal
namespace PerfectRingCohomology.K.Z
noncomputable section
theorem ring_loc {A B L : Type} [CommRing A] [CommRing B] [CommRing L] [Algebra A L] (s : A)
    [IsLocalization.Away s L] (f : A →+* B) (g : B →+* L) (h : L →+* B)
    (gf : ∀ a, g (f a) = algebraMap A L a) (hf : ∀ a, h (algebraMap A L a) = f a)
    (hg : ∀ b, h (g b) = b) :
    (∀ y, f y = 0 → ∃ k : ℕ, s ^ k * y = 0) ∧ ∀ z, ∃ (k : ℕ) (y : A), f y = f (s ^ k) * z := by
  refine ⟨fun y hy => ?_, fun z => ?_⟩
  · have : algebraMap A L y = 0 := by rw [← gf, hy, map_zero]
    obtain ⟨⟨_, k, rfl⟩, e⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers s) L y).1 this
    exact ⟨k, e⟩
  · obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, e⟩ := IsLocalization.surj (Submonoid.powers s) (g z)
    refine ⟨k, a, ?_⟩
    have := congrArg h e
    simp only [map_mul, hg, hf] at this
    rw [← this, mul_comm]
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ}
variable {R R' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R'] [Algebra R R']
  [IsScalarTower R₀ R R'] (T : Fin d → R) (s : R)
abbrev ChartCoordinatesImage (R' : Type) [CommRing R'] [Algebra R R'] (T : Fin d → R) : Fin d → R' := fun j => algebraMap R R' (T j)
variable (R₀ R R') in
abbrev ph : R →ₐ[R₀] R' := IsScalarTower.toAlgHom R₀ R R'
section
variable [IsLocalization.Away s R']
abbrev LocalizedToricTowerRing := Localization.Away (ToricTowerRing.r ι T s)
def yL : R' →+* LocalizedToricTowerRing ι T s := IsLocalization.Away.lift (S := R') s
  (g := (algebraMap (ToricTowerRing ι T) (LocalizedToricTowerRing ι T s)).comp (ToricTowerRing.r ι T))
  (IsLocalization.Away.algebraMap_isUnit (ToricTowerRing.r ι T s) : IsUnit (algebraMap (ToricTowerRing ι T) (LocalizedToricTowerRing ι T s) (ToricTowerRing.r ι T s)))
theorem yL_algebraMap (a : R) : yL ι T s (algebraMap R R' a) = algebraMap _ _ (ToricTowerRing.r ι T a) := by
  unfold yL; exact IsLocalization.Away.lift_eq _ _ _
def tensorToLocalization : IntegralBaseChange ι R' →+* LocalizedToricTowerRing ι T s := IntegralBaseChange.lift ((algebraMap (ToricTowerRing ι T) (LocalizedToricTowerRing ι T s)).comp (ToricTowerRing.o ι T))
  (yL ι T s) (RingHom.ext fun a => by
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R₀ R R', yL_algebraMap]
    exact congrArg (algebraMap (ToricTowerRing ι T) _ ∘ algebraMap (IntegralBaseChange ι R) _) (RingHom.congr_fun (IntegralBaseChange.ro ι) a))
def gS : ToricTowerRing ι (ChartCoordinatesImage R' T) →+* LocalizedToricTowerRing ι T s := ToricTowerRing.lift (tensorToLocalization ι T s)
  ((algebraMap (ToricTowerRing ι T) (LocalizedToricTowerRing ι T s)).toMonoidHom.comp (ToricTowerRing.X ι T)) fun j => by
    rw [MonoidHom.comp_apply, ToricTowerRing.toricTowerRing_X_basis_zero, tensorToLocalization, IntegralBaseChange.lift_r, yL_algebraMap]; rfl
abbrev fS : ToricTowerRing ι T →+* ToricTowerRing ι (ChartCoordinatesImage R' T) := ToricTowerRing.map ι (ph R₀ R R') fun _ => rfl
theorem fS_r (a : R) : fS (R' := R') ι T (ToricTowerRing.r ι T a) = ToricTowerRing.r ι (ChartCoordinatesImage R' T) (algebraMap R R' a) :=
  (ToricTowerRing.map_alg ι _ _ _).trans (congrArg (algebraMap _ _) (IntegralBaseChange.map_r ι _ _))
theorem fS_unit : IsUnit (fS (R' := R') ι T (ToricTowerRing.r ι T s)) := by
  rw [fS_r]
  exact (IsLocalization.Away.algebraMap_isUnit s).map _
def hS : LocalizedToricTowerRing ι T s →+* ToricTowerRing ι (ChartCoordinatesImage R' T) := IsLocalization.Away.lift (ToricTowerRing.r ι T s) (fS_unit ι T s)
theorem hS_alg (a) : hS (R' := R') ι T s (algebraMap _ _ a) = fS ι T a := by
  unfold hS; exact IsLocalization.Away.lift_eq _ _ _
theorem gS_apply_fS (a) : gS (R' := R') ι T s (fS ι T a) = algebraMap _ _ a := by
  refine RingHom.congr_fun (ToricTowerRing.ext (f := (gS ι T s).comp (fS ι T)) (g := algebraMap _ _) (fun a => ?_)
    fun a => ?_) a
  · rw [RingHom.comp_apply]
    refine (congrArg (gS ι T s) (ToricTowerRing.map_alg ι _ _ a)).trans ((ToricTowerRing.lift_alg _ _ _ _).trans ?_)
    refine RingHom.congr_fun (IntegralBaseChange.ext (f := (tensorToLocalization ι T s).comp (IntegralBaseChange.map ι (ph R₀ R R')))
      (g := (algebraMap _ _).comp (algebraMap (IntegralBaseChange ι R) (ToricTowerRing ι T))) (fun a => ?_) fun a => ?_) a
    · rw [RingHom.comp_apply, IntegralBaseChange.map_o]; exact IntegralBaseChange.lift_o _ _ _ _
    · rw [RingHom.comp_apply, IntegralBaseChange.map_r]; exact (IntegralBaseChange.lift_r _ _ _ _).trans (yL_algebraMap ι T s a)
  · rw [RingHom.comp_apply]
    exact (congrArg (gS ι T s) (ToricTowerRing.map_X ι _ _ a)).trans (ToricTowerRing.lift_X _ _ _ _)
theorem localization_map_comp_apply (b) : hS ι T s (gS (R' := R') ι T s b) = b := by
  refine RingHom.congr_fun (ToricTowerRing.ext (f := (hS ι T s).comp (gS ι T s)) (g := RingHom.id _) (fun a => ?_)
    fun a => ?_) b
  · rw [RingHom.comp_apply, gS, ToricTowerRing.lift_alg]
    refine RingHom.congr_fun (IntegralBaseChange.ext (f := (hS ι T s).comp (tensorToLocalization ι T s)) (g := algebraMap _ _)
      (fun a => ?_) fun a => ?_) a
    · rw [RingHom.comp_apply, tensorToLocalization, IntegralBaseChange.lift_o, RingHom.comp_apply, hS_alg]
      exact RingHom.congr_fun (ToricTowerRing.map_o ι (ph R₀ R R') (T := T) fun _ => rfl) a
    · refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers s)
        (j := ((hS ι T s).comp (tensorToLocalization ι T s)).comp (IntegralBaseChange.r ι)) (k := ToricTowerRing.r ι (ChartCoordinatesImage R' T))
        (RingHom.ext fun b => ?_)) a
      simp only [RingHom.comp_apply]
      rw [tensorToLocalization, IntegralBaseChange.lift_r, yL_algebraMap, hS_alg, fS_r]
  · rw [RingHom.comp_apply, gS, ToricTowerRing.lift_X, RingHom.id_apply]
    exact (hS_alg ι T s _).trans (ToricTowerRing.map_X ι (ph R₀ R R') (fun _ => rfl) _)
end
end
end PerfectRingCohomology.K.Z
end
section

open CategoryTheory Function PadicHodge Ideal
namespace PerfectRingCohomology.K.Z
noncomputable section
theorem chase {A B : Type} [CommRing A] [CommRing B] {σ : A →+* B} {M P : Type*} {M' P' : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup P] [Module A P] [AddCommGroup M'] [Module B M']
    [AddCommGroup P'] [Module B P'] (c : M →ₗ[A] P) (c' : M' →ₗ[B] P') (g : M →ₛₗ[σ] M')
    (ρ : P →ₛₗ[σ] P') (e : ∀ x, ρ (c x) = c' (g x)) (t s : A) (h1 : IsoUp t c) (h2 : IsoUp (σ t) c')
    (hg : IsLocalizationUpToTorsion s g) : (∀ z, ρ z = 0 → ∃ N : ℕ, (t ^ 2 * s ^ N) • z = 0) ∧
      ∀ z', ∃ (N : ℕ) (z : P), ρ z = σ (t ^ 2 * s ^ N) • z' := by
  refine ⟨fun z hz => ?_, fun z' => ?_⟩
  · obtain ⟨y, hy⟩ := h1.2 z
    have a : c' (g y) = 0 := by rw [← e, hy, map_smulₛₗ, hz, smul_zero]
    have b := h2.1 _ a
    obtain ⟨k, hk⟩ := hg.1 (t • y) (by rw [map_smulₛₗ]; exact b)
    refine ⟨k, ?_⟩
    have := congrArg c hk
    rw [map_smul, map_smul, hy, map_zero, smul_smul, smul_smul] at this
    rw [← this]; congr 1; ring
  · obtain ⟨y', hy⟩ := h2.2 z'
    obtain ⟨k, y, e'⟩ := hg.2 y'
    refine ⟨k, t • c y, ?_⟩
    rw [map_smulₛₗ, e, e', map_smul, hy, smul_smul, smul_smul]
    congr 1
    simp only [map_mul, map_pow]; ring
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ}
variable {R R' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R'] [Algebra R R']
  [IsScalarTower R₀ R R'] (T : Fin d → R) (s : R)
theorem TowerQuotientAction.smul_mk (n : ℕ) (a : IntegralBaseChange ι R) (y : ToricTowerRing ι T) :
    a • (Ideal.Quotient.mk _ y : ToricTowerModPow ι T n) = Ideal.Quotient.mk _ (algebraMap _ _ a * y) := by
  rw [← Algebra.smul_def]; rfl
def Sqm (n : ℕ) : ToricTowerModPow ι T n →ₛₗ[IntegralBaseChange.map ι (ph R₀ R R')] ToricTowerModPow ι (ChartCoordinatesImage R' T) n where
  toFun := Ideal.quotientMap _ (fS ι T) (by simp [span_le])
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [TowerQuotientAction.smul_mk, Ideal.quotientMap_mk, map_mul, Ideal.quotientMap_mk, TowerQuotientAction.smul_mk]
    exact congrArg (fun t => Ideal.Quotient.mk _ (t * _)) (ToricTowerRing.map_alg ι _ _ r)
theorem Sqm_mk (n : ℕ) (y : ToricTowerRing ι T) : Sqm (R' := R') ι T n (Ideal.Quotient.mk (span {(p : ToricTowerRing ι T) ^ n}) y) =
    Ideal.Quotient.mk (span {(p : ToricTowerRing ι (ChartCoordinatesImage R' T)) ^ n}) (fS ι T y) := rfl
theorem Sqm_lc [IsLocalization.Away s R'] (n : ℕ) : IsLocalizationUpToTorsion (IntegralBaseChange.r ι s) (Sqm (R' := R') ι T n) := by
  obtain ⟨k1, k2⟩ := ring_loc (L := LocalizedToricTowerRing ι T s) (ToricTowerRing.r ι T s) (fS (R' := R') ι T) (gS ι T s) (hS ι T s)
    (gS_apply_fS ι T s) (hS_alg ι T s) (localization_map_comp_apply ι T s)
  have hs (k : ℕ) : algebraMap (IntegralBaseChange ι R) (ToricTowerRing ι T) (IntegralBaseChange.r ι s ^ k) = ToricTowerRing.r ι T s ^ k := by
    rw [map_pow]; rfl
  refine ⟨fun x hx => ?_, fun z => ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Sqm_mk, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton'] at hx
    obtain ⟨w, hw⟩ := hx
    obtain ⟨k, v, hv⟩ := k2 w
    obtain ⟨m, hm⟩ := k1 (ToricTowerRing.r ι T s ^ k * y - (p : ToricTowerRing ι T) ^ n * v) (by
      rw [map_sub, map_mul, map_mul, hv, ← hw]
      simp only [map_pow, map_natCast]
      ring)
    refine ⟨m + k, ?_⟩
    rw [TowerQuotientAction.smul_mk, hs, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton']
    exact ⟨ToricTowerRing.r ι T s ^ m * v, by linear_combination -hm⟩
  · obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨k, y, e⟩ := k2 y'
    refine ⟨k, Ideal.Quotient.mk _ y, ?_⟩
    rw [Sqm_mk, e, TowerQuotientAction.smul_mk]
    refine congrArg (fun t => Ideal.Quotient.mk _ (t * _)) ?_
    rw [← hs]
    exact ToricTowerRing.map_alg ι _ _ _
theorem chart_loc [IsLocalization.Away s R'] (hT : Chart R₀ T) : Chart R₀ (ChartCoordinatesImage R' T) := by
  refine ⟨fun j => (hT.1 j).map _, ?_⟩
  have : (MvPolynomial.aeval (R := R₀) (ChartCoordinatesImage R' T)).toRingHom =
      (algebraMap R R').comp (MvPolynomial.aeval (R := R₀) T).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun j => ?_
    · simp [IsScalarTower.algebraMap_apply R₀ R R']
    · simp
  rw [this]
  exact RingHom.Etale.propertyIsLocal.StableUnderCompositionWithLocalizationAwayTarget R' s _ hT.2
theorem algebraMap_tm_pb_eq_p : algebraMap (Ainf p) (IntegralBaseChange ι R) (tm (pb p)) = (p : IntegralBaseChange ι R) := by
  rw [IntegralBaseChange.alg, theta_teichmuller_eq_untilt₂, fl1.pb, map_natCast]
variable (p) in
theorem localization_statement_of_hypothesis (H : Hyp p) : LZc p := ⟨2, by
  intro R₀ _ ι d R R' _ _ _ _ _ _ T hT s _ n q
  have hT' := chart_loc (R' := R') T s hT
  have ok := (H.ac ι T hT).2.2 n (H.good n) (H.finitary₂ n)
  have ok' := (H.ac ι _ hT').2.2 n (H.good n) (H.finitary₂ n)
  have nF1 : nF (pb p) < 1 := tiltNorm_pFlat_lt_one₂ fl1
  have c1 := ((H.cmp ι T hT _ ok).2.2.2 q) (pb p) nF1
  have c2 := ((H.cmp ι _ hT' _ ok').2.2.2 q) (pb p) nF1
  rw [algebraMap_tm_pb_eq_p] at c1 c2
  have chg := H.chg ι T (ph R₀ R R') (T' := ChartCoordinatesImage R' T) fun _ => rfl
  have e : ∀ g x, Sqm (R' := R') ι T n ((toricTowerModPowData ι T n).N.ρ g x) =
      (toricTowerModPowData ι (ChartCoordinatesImage R' T) n).N.ρ g (Sqm ι T n x) := fun g x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (chg.act g.toAdd y)
  refine chase ((toricTowerModPowData ι T n).cmp q) ((toricTowerModPowData ι (ChartCoordinatesImage R' T) n).cmp q) ((Sm.contMap _ e).H q)
    (ρA ι (ph R₀ R R') n q) (fun x => ?_) _ (IntegralBaseChange.r ι s) c1 (by rwa [map_natCast])
    (IsLocalizationUpToTorsion.H _ (IsLocalizationUpToTorsion.cx e (Sqm_lc ι T s n)) q)
  rw [ρA_eq]
  refine H.nat ι hT hT' (ph R₀ R R') (fun _ => rfl) _ _ ok ok' (uA ι (ph R₀ R R') n) _ e
    (fun c τ x => ?_) q x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (fun t => ULift.up (RelativeTestRingModPow.mk ι c n t)) (chg.ev c τ y).symm⟩
end
end PerfectRingCohomology.K.Z
end
section

open CategoryTheory Function
namespace PerfectRingCohomology.K.Z
noncomputable section
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] {S : Type} [CommRing S]
def elF (G : D ⥤ C) (h : C ⥤ Type) (w : ptF D ⟶ G ⋙ h) : D ⥤ h.Elements where
  obj d := h.elementsMk (G.obj d) (w.app d ⟨⟩)
  map a := ⟨G.map a, (NatTrans.naturality_apply w a ⟨⟩).symm⟩
  map_id d := Functor.Elements.hom_ext (G.map_id d)
  map_comp a b := Functor.Elements.hom_ext (G.map_comp a b)
def tau (h : C ⥤ Type) : ptF h.Elements ⟶ CategoryOfElements.π h ⋙ h where
  app c := TypeCat.ofHom fun _ => c.2
  naturality c c' g := by ext; exact g.2.symm
theorem tau_tot (h : C ⥤ Type) : IsTot (tau h) := fun c =>
  ⟨fun ⟨x, _⟩ ⟨y, _⟩ e => by
    obtain rfl : x = y := e
    rfl, fun z => ⟨⟨z, ⟨⟩⟩, rfl⟩⟩
theorem rep_bij (G : D ⥤ C) (h : C ⥤ Type) (w : ptF D ⟶ G ⋙ h) [(elF G h w).IsEquivalence]
    (F : C ⥤ ModuleCat.{0} S) (q : ℕ) :
    Bijective fun x : FunctorExtGroup (FreeAbelianFunctor.obj h) F q =>
      FunctorExtGroup.pb (P := G ⋙ FreeAbelianFunctor.obj h) (F := G ⋙ F) (FreeAbelianFunctor.map w) (FunctorExtGroup.res G x) := by
  have a := slice C h _ h (tau h) (tau_tot h) S F q
  have b := PerfectRingCohomology.eqv h.Elements D (elF G h w) (FreeAbelianFunctor.obj (ptF h.Elements)) S (CategoryOfElements.π h ⋙ F) q
  have e : ∀ x : FunctorExtGroup (FreeAbelianFunctor.obj h) F q, FunctorExtGroup.res (elF G h w) (FunctorExtGroup.pb (P := CategoryOfElements.π h ⋙ FreeAbelianFunctor.obj h)
      (F := CategoryOfElements.π h ⋙ F) (FreeAbelianFunctor.map (tau h)) (FunctorExtGroup.res (CategoryOfElements.π h) x)) =
      FunctorExtGroup.pb (P := G ⋙ FreeAbelianFunctor.obj h) (F := G ⋙ F) (FreeAbelianFunctor.map w) (FunctorExtGroup.res G x) := fun x => by
    refine (FunctorExtGroup.res_pullback (elF G h w) (FreeAbelianFunctor.map (tau h)) _).trans ?_
    exact congrArg (FunctorExtGroup.pb (P := G ⋙ FreeAbelianFunctor.obj h) (F := G ⋙ F) (FreeAbelianFunctor.map w))
      (PerfectRingCohomology.resComp C h.Elements D (CategoryOfElements.π h) (elF G h w) (FreeAbelianFunctor.obj h) S F q x).1.symm
  exact ⟨fun x y k => (b.comp a).1 ((e x).trans (k.trans (e y).symm)),
    fun z => ((b.comp a).2 z).imp fun x k => (e x).symm.trans k⟩
theorem pb_restriction_comp {C' : Type 1} [Category.{0} C'] (G₂ : D ⥤ C') (G₃ : C' ⥤ C) {h h' : C ⥤ Type}
    (t : h' ⟶ h) (w' : ptF D ⟶ (G₂ ⋙ G₃) ⋙ h') (w : ptF C' ⟶ G₃ ⋙ h)
    (hw : w' ≫ Functor.whiskerLeft (G₂ ⋙ G₃) t = (Functor.whiskerLeft G₂ w : ptF D ⟶ _))
    (F : C ⥤ ModuleCat.{0} S) (q : ℕ) (x : FunctorExtGroup (FreeAbelianFunctor.obj h) F q) :
    FunctorExtGroup.pb (P := (G₂ ⋙ G₃) ⋙ FreeAbelianFunctor.obj h') (F := (G₂ ⋙ G₃) ⋙ F) (FreeAbelianFunctor.map w')
      (FunctorExtGroup.res (G₂ ⋙ G₃) (FunctorExtGroup.pb (FreeAbelianFunctor.map t) x)) =
    FunctorExtGroup.res G₂ (FunctorExtGroup.pb (P := G₃ ⋙ FreeAbelianFunctor.obj h) (F := G₃ ⋙ F) (FreeAbelianFunctor.map w) (FunctorExtGroup.res G₃ x)) := by
  have e : (FreeAbelianFunctor.map w' : FreeAbelianFunctor.obj (ptF D) ⟶ (G₂ ⋙ G₃) ⋙ FreeAbelianFunctor.obj h') ≫
      Functor.whiskerLeft (G₂ ⋙ G₃) (FreeAbelianFunctor.map t) = Functor.whiskerLeft G₂ (FreeAbelianFunctor.map w) :=
    (FreeAbelianFunctor.map_comp w' (Functor.whiskerLeft (G₂ ⋙ G₃) t)).symm.trans ((congrArg FreeAbelianFunctor.map hw).trans
      (NatTrans.ext (funext fun _ => rfl)))
  let P₁ := (G₂ ⋙ G₃) ⋙ FreeAbelianFunctor.obj h
  let P₂ := (G₂ ⋙ G₃) ⋙ FreeAbelianFunctor.obj h'
  let F₁ := (G₂ ⋙ G₃) ⋙ F
  let a : FunctorExtGroup (G₃ ⋙ FreeAbelianFunctor.obj h) (G₃ ⋙ F) q := FunctorExtGroup.res G₃ x
  let y : FunctorExtGroup P₁ F₁ q := FunctorExtGroup.res (G₂ ⋙ G₃) x
  have s1 : FunctorExtGroup.res (G₂ ⋙ G₃) (FunctorExtGroup.pb (FreeAbelianFunctor.map t) x) =
      FunctorExtGroup.pb (P := P₁) (P' := P₂) (F := F₁) (Functor.whiskerLeft (G₂ ⋙ G₃) (FreeAbelianFunctor.map t)) y :=
    FunctorExtGroup.res_pullback _ _ _
  have s2 := FunctorExtGroup.pullback_pullback₂ (P := P₁) (P' := P₂) (P'' := FreeAbelianFunctor.obj (ptF D)) (F := F₁) (q := q)
    (Functor.whiskerLeft (G₂ ⋙ G₃) (FreeAbelianFunctor.map t)) (FreeAbelianFunctor.map w') y
  have s3 : FunctorExtGroup.res G₂ (FunctorExtGroup.pb (P := G₃ ⋙ FreeAbelianFunctor.obj h) (F := G₃ ⋙ F) (FreeAbelianFunctor.map w) a) =
      FunctorExtGroup.pb (P := G₂ ⋙ G₃ ⋙ FreeAbelianFunctor.obj h) (P' := G₂ ⋙ FreeAbelianFunctor.obj (ptF C')) (F := G₂ ⋙ G₃ ⋙ F)
        (Functor.whiskerLeft G₂ (FreeAbelianFunctor.map w)) (FunctorExtGroup.res G₂ a) :=
    FunctorExtGroup.res_pullback G₂ (P := G₃ ⋙ FreeAbelianFunctor.obj h) (P' := FreeAbelianFunctor.obj (ptF C')) (F := G₃ ⋙ F) (FreeAbelianFunctor.map w) a
  have s4 : FunctorExtGroup.res G₂ a = y := (PerfectRingCohomology.resComp _ _ _ G₃ G₂ (FreeAbelianFunctor.obj h) S F q x).1.symm
  refine (congrArg (FunctorExtGroup.pb (P := P₂) (P' := FreeAbelianFunctor.obj (ptF D)) (F := F₁) (FreeAbelianFunctor.map w')) s1).trans
    (s2.trans ((congrArg (fun v => FunctorExtGroup.pb (P := P₁) (P' := FreeAbelianFunctor.obj (ptF D)) (F := F₁) v y) e).trans ?_))
  refine Eq.trans ?_ s3.symm
  exact (congrArg (FunctorExtGroup.pb (P := P₁) (P' := FreeAbelianFunctor.obj (ptF D)) (F := F₁)
    (Functor.whiskerLeft G₂ (FreeAbelianFunctor.map w))) s4.symm)
theorem pb_restriction_section_point (G : D ⥤ C) {h' : C ⥤ Type} (t : h' ⟶ ptF C) (w' : ptF D ⟶ G ⋙ h')
    (F : C ⥤ ModuleCat.{0} S) (q : ℕ) (x : FunctorExtGroup (FreeAbelianFunctor.obj (ptF C)) F q) :
    FunctorExtGroup.pb (P := G ⋙ FreeAbelianFunctor.obj h') (F := G ⋙ F) (FreeAbelianFunctor.map w') (FunctorExtGroup.res G (FunctorExtGroup.pb (FreeAbelianFunctor.map t) x)) =
      FunctorExtGroup.res G x := by
  let P₁ := G ⋙ FreeAbelianFunctor.obj (ptF C)
  let P₂ := G ⋙ FreeAbelianFunctor.obj h'
  let F₁ := G ⋙ F
  let y : FunctorExtGroup P₁ F₁ q := FunctorExtGroup.res G x
  have e : (FreeAbelianFunctor.map w' : FreeAbelianFunctor.obj (ptF D) ⟶ G ⋙ FreeAbelianFunctor.obj h') ≫ Functor.whiskerLeft G (FreeAbelianFunctor.map t) = 𝟙 _ :=
    (FreeAbelianFunctor.map_comp w' (Functor.whiskerLeft G t)).symm.trans
      ((congrArg FreeAbelianFunctor.map (NatTrans.ext (funext fun _ => by ext; rfl) :
        w' ≫ Functor.whiskerLeft G t = 𝟙 (ptF D))).trans (FreeAbelianFunctor.map_id _))
  have s1 : FunctorExtGroup.res G (FunctorExtGroup.pb (FreeAbelianFunctor.map t) x) =
      FunctorExtGroup.pb (P := P₁) (P' := P₂) (F := F₁) (Functor.whiskerLeft G (FreeAbelianFunctor.map t)) y := FunctorExtGroup.res_pullback _ _ _
  have s2 := FunctorExtGroup.pullback_pullback₂ (P := P₁) (P' := P₂) (P'' := FreeAbelianFunctor.obj (ptF D)) (F := F₁) (q := q)
    (Functor.whiskerLeft G (FreeAbelianFunctor.map t)) (FreeAbelianFunctor.map w') y
  refine (congrArg (FunctorExtGroup.pb (P := P₂) (P' := FreeAbelianFunctor.obj (ptF D)) (F := F₁) (FreeAbelianFunctor.map w')) s1).trans
    (s2.trans ((congrArg (fun v => FunctorExtGroup.pb (P := P₁) (P' := FreeAbelianFunctor.obj (ptF D)) (F := F₁) v y) e).trans ?_))
  exact FunctorExtGroup.pullback_id₂ y
end
end PerfectRingCohomology.K.Z
end
section

open CategoryTheory Function PadicHodge
namespace PerfectRingCohomology.K.Z
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p)
variable {R B : Type} [CommRing R] [Algebra R₀ R] [CommRing B] [Algebra R₀ B]
structure Rep (h : TestObjectOver ι R ⥤ Type) (φ : R →ₐ[R₀] B) where
  r : ∀ c : TestObjectOver ι R, h.obj c → (ptR ι B).obj c.1
  nat : ∀ {c c' : TestObjectOver ι R} (a : c ⟶ c') z, r c' (h.map a z) = (ptR ι B).map a.1 (r c z)
  ov : ∀ c z, (r c z).1.comp (φ : R →+* B) = c.2.1
  ex : ∀ c (y : (ptR ι B).obj c.1), y.1.comp (φ : R →+* B) = c.2.1 → ∃ z, r c z = y
  inj : ∀ c z z', r c z = r c z' → z = z'
namespace Rep
variable {ι} {h : TestObjectOver ι R ⥤ Type} {φ : R →ₐ[R₀] B} (P : Rep ι h φ)
def sec (d : TestObjectOver ι B) : h.obj ((TestObjectOver.G ι φ).obj d) := (P.ex ((TestObjectOver.G ι φ).obj d) d.2 rfl).choose
theorem sec_r (d : TestObjectOver ι B) : P.r _ (P.sec d) = d.2 := (P.ex ((TestObjectOver.G ι φ).obj d) d.2 rfl).choose_spec
def w : ptF (TestObjectOver ι B) ⟶ TestObjectOver.G ι φ ⋙ h where
  app d := TypeCat.ofHom fun _ => P.sec d
  naturality d d' a := by
    ext
    refine P.inj _ _ _ ?_
    change P.r _ (P.sec d') = P.r _ (h.map ((TestObjectOver.G ι φ).map a) (P.sec d))
    rw [P.nat, P.sec_r, P.sec_r]
    exact a.2.symm
instance : (elF (TestObjectOver.G ι φ) h P.w).Faithful where
  map_injective e := Functor.Elements.hom_ext (congrArg (fun t => t.1.1) e)
instance : (elF (TestObjectOver.G ι φ) h P.w).Full where
  map_surjective {d d'} f := ⟨⟨f.1.1, by
    have a : P.r ((TestObjectOver.G ι φ).obj d') (P.sec d') =
        (ptR ι B).map f.1.1 (P.r ((TestObjectOver.G ι φ).obj d) (P.sec d)) :=
      (congrArg _ (show h.map f.1 (P.sec d) = P.sec d' from f.2)).symm.trans (P.nat f.1 (P.sec d))
    rw [P.sec_r, P.sec_r] at a
    exact a.symm⟩, Functor.Elements.hom_ext (Functor.Elements.hom_ext rfl)⟩
instance : (elF (TestObjectOver.G ι φ) h P.w).EssSurj where
  mem_essImage := by
    rintro @⟨c, z⟩
    let d : TestObjectOver ι B := (ptR ι B).elementsMk c.1 (P.r c z)
    have e : ((TestObjectOver.G ι φ).obj d).2 = c.2 := Subtype.ext (P.ov c z)
    let f : (TestObjectOver.G ι φ).obj d ⟶ c := ⟨𝟙 c.1, (Functor.map_id_apply (ptR ι R) c.1 _).trans e⟩
    let g : c ⟶ (TestObjectOver.G ι φ).obj d := ⟨𝟙 c.1, (Functor.map_id_apply (ptR ι R) c.1 _).trans e.symm⟩
    have hf : h.map f (P.sec d) = z := P.inj _ _ _ (by
      rw [P.nat, P.sec_r]; exact Functor.map_id_apply _ _ _)
    have hg : h.map g z = P.sec d := P.inj _ _ _ (by
      rw [P.nat, P.sec_r]; exact Functor.map_id_apply _ _ _)
    exact ⟨d, ⟨⟨⟨f, hf⟩, ⟨g, hg⟩,
      Functor.Elements.hom_ext (Functor.Elements.hom_ext (Category.comp_id _)),
      Functor.Elements.hom_ext (Functor.Elements.hom_ext (Category.comp_id _))⟩⟩⟩
instance : (elF (TestObjectOver.G ι φ) h P.w).IsEquivalence where
end Rep
def uB (φ : R →ₐ[R₀] B) (n : ℕ) :
    (ab _).obj (RelativeModPowFunctor ι B n) ⟶ (ab _).obj (TestObjectOver.G ι φ ⋙ RelativeModPowFunctor ι R n) where
  app c := AddCommGrpCat.ofHom (AddMonoidHom.id (ULift.{1} (RelativeTestRingModPow ι c n)))
  naturality _ _ _ := rfl
theorem uA_mapS_bijective (φ : R →ₐ[R₀] B) (n q : ℕ) (P : Fab (TestObjectOver ι B)) :
    Bijective (FunctorExtGroup.semilinearMap₂ (P := P) (uA ι φ n) (semilinear_base_change_map ι φ n) (q := q)) := by
  refine bijective_iff_has_inverse.2 ⟨fun x => Abelian.Ext.comp x (Abelian.Ext.mk₀ (uB ι φ n)) (add_zero q),
    fun x => ?_, fun x => ?_⟩
  · exact (post_post (P := P) x _ _).trans ((congrArg (fun u => Abelian.Ext.comp (X := P) x
      (Abelian.Ext.mk₀ u) (add_zero q)) (NatTrans.ext (funext fun _ => rfl) :
        uA ι φ n ≫ uB ι φ n = 𝟙 _)).trans (Abelian.Ext.comp_mk₀_id x))
  · exact (post_post (P := P) x _ _).trans ((congrArg (fun u => Abelian.Ext.comp (X := P) x
      (Abelian.Ext.mk₀ u) (add_zero q)) (NatTrans.ext (funext fun _ => rfl) :
        uB ι φ n ≫ uA ι φ n = 𝟙 _)).trans (Abelian.Ext.comp_mk₀_id x))
end
end PerfectRingCohomology.K.Z
end
section

open CategoryTheory Function PadicHodge
namespace PerfectRingCohomology.K.Z
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p}
variable {R B : Type} [CommRing R] [Algebra R₀ R] [CommRing B] [Algebra R₀ B]
variable {h h' : TestObjectOver ι R ⥤ Type} {φ : R →ₐ[R₀] B}
def Rep.ψ (P : Rep ι h φ) (n q : ℕ) : FunctorExtGroup (FreeAbelianFunctor.obj h) (RelativeModPowFunctor ι R n) q →ₛₗ[IntegralBaseChange.map ι φ] AffineModPowCohomology ι B n q :=
  (FunctorExtGroup.semilinearMap₂ (P := ZZ (TestObjectOver ι B)) (uA ι φ n) (semilinear_base_change_map ι φ n)).comp
    ((FunctorExtGroup.pb (P := TestObjectOver.G ι φ ⋙ FreeAbelianFunctor.obj h) (F := TestObjectOver.G ι φ ⋙ RelativeModPowFunctor ι R n) (FreeAbelianFunctor.map P.w)).comp
      (FunctorExtGroup.res (TestObjectOver.G ι φ)))
theorem Rep.ψ_bij (P : Rep ι h φ) (n q : ℕ) : Bijective (P.ψ n q) :=
  (uA_mapS_bijective ι φ n q _).comp (rep_bij (TestObjectOver.G ι φ) h P.w (RelativeModPowFunctor ι R n) q)
structure IsAwayLocalizationFunctor (t : h' ⟶ h) (s : R) : Prop where
  unit : ∀ c (_ : h'.obj c), IsUnit (c.2.1 s)
  inj : ∀ c, Injective (t.app c)
  surj : ∀ c z, IsUnit (c.2.1 s) → ∃ z', t.app c z' = z
variable {B' : Type} [CommRing B'] [Algebra R₀ B'] [Algebra B B'] [IsScalarTower R₀ B B']
section
variable (φ' : R →ₐ[R₀] B') (e : ∀ x, φ' x = algebraMap B B' (φ x)) {t : h' ⟶ h} {s : R}
  (hs : IsAwayLocalizationFunctor t s) (P : Rep ι h φ) [IsLocalization.Away (φ s) B']
include hs in
omit [IsLocalization.Away (φ s) B'] in
theorem Rep.lr_u (c : TestObjectOver ι R) (z : h'.obj c) : IsUnit ((P.r c (t.app c z)).1 (φ s)) := by
  have := congrArg (fun f : R →+* c.1.A => f s) (P.ov c (t.app c z))
  change (P.r c (t.app c z)).1 (φ s) = c.2.1 s at this
  rw [this]; exact hs.unit c z
def Rep.lr (c : TestObjectOver ι R) (z : h'.obj c) : (ptR ι B').obj c.1 :=
  ⟨IsLocalization.Away.lift (S := B') (φ s) (g := (P.r c (t.app c z)).1) (P.lr_u hs c z), by
    refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R₀ B B', IsLocalization.Away.lift_eq]
    exact RingHom.congr_fun (P.r c (t.app c z)).2 a⟩
theorem Rep.lr_alg (c z) (b : B) : (P.lr hs c z).1 (algebraMap B B' b) = (P.r c (t.app c z)).1 b :=
  IsLocalization.Away.lift_eq (φ s) (P.lr_u hs c z) b
theorem lr_ext {A : Type} [CommRing A] (x : B) [IsLocalization.Away x B'] {f g : B' →+* A}
    (e : ∀ b, f (algebraMap B B' b) = g (algebraMap B B' b)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers x) (RingHom.ext e)
def Rep.loc : Rep ι h' φ' where
  r := P.lr hs
  nat {c c'} a z := Subtype.ext (lr_ext (φ s) fun b => by
    rw [P.lr_alg, NatTrans.naturality_apply t a z, P.nat]
    change _ = a.1.g ((P.lr hs c z).1 (algebraMap B B' b))
    rw [P.lr_alg]; rfl)
  ov c z := RingHom.ext fun x => by
    change (P.lr hs c z).1 (φ' x) = _
    rw [e, P.lr_alg]
    exact RingHom.congr_fun (P.ov c _) x
  ex c y hy := by
    let y₀ : (ptR ι B).obj c.1 := ⟨y.1.comp (algebraMap B B'), by
      rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, y.2]⟩
    obtain ⟨z, hz⟩ := P.ex c y₀ (RingHom.ext fun x => by
      rw [← RingHom.congr_fun hy x]
      change y.1 (algebraMap B B' (φ x)) = y.1 (φ' x)
      rw [e])
    have hu : IsUnit (c.2.1 s) := by
      rw [← RingHom.congr_fun hy s]
      change IsUnit (y.1 (φ' s))
      rw [e]
      exact (IsLocalization.Away.algebraMap_isUnit (φ s)).map _
    obtain ⟨z', rfl⟩ := hs.surj c z hu
    refine ⟨z', Subtype.ext (lr_ext (φ s) fun b => ?_)⟩
    rw [P.lr_alg, hz]; rfl
  inj c z z' k := hs.inj c (P.inj c _ _ (Subtype.ext (RingHom.ext fun b =>
    (P.lr_alg hs c z b).symm.trans ((congrArg (fun y : (ptR ι B').obj c.1 => y.1 (algebraMap B B' b)) k).trans
      (P.lr_alg hs c z' b)))))
end
end
end PerfectRingCohomology.K.Z
end
section

open CategoryTheory Function PadicHodge
namespace PerfectRingCohomology.K.Z
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p}
variable {R B : Type} [CommRing R] [Algebra R₀ R] [CommRing B] [Algebra R₀ B]
variable {h h' : TestObjectOver ι R ⥤ Type} {φ : R →ₐ[R₀] B}
variable {B' : Type} [CommRing B'] [Algebra R₀ B'] [Algebra B B'] [IsScalarTower R₀ B B']
variable {t : h' ⟶ h} {s : R} (hs : IsAwayLocalizationFunctor t s) (P : Rep ι h φ) [IsLocalization.Away (φ s) B']
theorem ZF_map_comp_whiskerLeft {C D : Type 1} [Category.{0} C] [Category.{0} D] (G : D ⥤ C) {k : D ⥤ Type}
    {h' h : C ⥤ Type} (a : k ⟶ G ⋙ h') (t : h' ⟶ h) :
    (FreeAbelianFunctor.map a : FreeAbelianFunctor.obj k ⟶ G ⋙ FreeAbelianFunctor.obj h') ≫ Functor.whiskerLeft G (FreeAbelianFunctor.map t) =
      FreeAbelianFunctor.map (a ≫ Functor.whiskerLeft G t) :=
  (FreeAbelianFunctor.map_comp a (Functor.whiskerLeft G t)).symm
abbrev phL (φ : R →ₐ[R₀] B) (B' : Type) [CommRing B'] [Algebra R₀ B'] [Algebra B B']
    [IsScalarTower R₀ B B'] : R →ₐ[R₀] B' := (ph R₀ B B').comp φ
abbrev Rep.lc : Rep ι h' (phL φ B') := P.loc (phL φ B') (fun _ => rfl) hs
theorem Rep.sec_lc (d : TestObjectOver ι B') :
    t.app _ ((P.lc hs).sec d) = P.sec ((TestObjectOver.G ι (ph R₀ B B')).obj d) := by
  refine P.inj _ _ _ (Subtype.ext (RingHom.ext fun b => ?_))
  exact (P.lr_alg hs _ _ b).symm.trans
    ((congrArg (fun y : (ptR ι B').obj d.1 => y.1 (algebraMap B B' b)) ((P.lc hs).sec_r d)).trans
      (congrArg (fun y : (ptR ι B).obj d.1 => y.1 b)
        (P.sec_r ((TestObjectOver.G ι (ph R₀ B B')).obj d)).symm))
theorem Rep.w_lc : (P.lc (B' := B') hs).w ≫ Functor.whiskerLeft (TestObjectOver.G ι (phL φ B')) t =
    Functor.whiskerLeft (TestObjectOver.G ι (ph R₀ B B')) P.w :=
  NatTrans.ext (funext fun d => by ext; exact P.sec_lc hs d)
theorem Rep.ψ_loc (n q : ℕ) (x : FunctorExtGroup (FreeAbelianFunctor.obj h) (RelativeModPowFunctor ι R n) q) :
    (P.lc (B' := B') hs).ψ n q (FunctorExtGroup.pb (FreeAbelianFunctor.map t) x) = ρA ι (ph R₀ B B') n q (P.ψ n q x) := by
  let G₂ := TestObjectOver.G ι (ph R₀ B B')
  let G₃ := TestObjectOver.G ι φ
  have a := pb_restriction_comp G₂ G₃ t (P.lc (B' := B') hs).w P.w (P.w_lc hs) (RelativeModPowFunctor ι R n) q x
  let M : FunctorExtGroup (FreeAbelianFunctor.obj (ptF _)) (G₃ ⋙ RelativeModPowFunctor ι R n) q :=
    FunctorExtGroup.pb (P := G₃ ⋙ FreeAbelianFunctor.obj h) (F := G₃ ⋙ RelativeModPowFunctor ι R n) (FreeAbelianFunctor.map P.w) (FunctorExtGroup.res G₃ x)
  have b := FunctorExtGroup.res_semilinearMap G₂ (P := ZZ (TestObjectOver ι B)) (uA ι φ n) (semilinear_base_change_map ι φ n) M
  have c : Functor.whiskerLeft G₂ (uA ι φ n) ≫ uA ι (ph R₀ B B') n = uA ι (phL φ B') n :=
    NatTrans.ext (funext fun _ => rfl)
  refine (congrArg (FunctorExtGroup.semilinearMap₂ (P := ZZ (TestObjectOver ι B')) (uA ι (phL φ B') n) (semilinear_base_change_map ι _ n)) a).trans ?_
  refine Eq.trans ?_ (congrArg (FunctorExtGroup.semilinearMap₂ (P := ZZ (TestObjectOver ι B')) (uA ι (ph R₀ B B') n) (semilinear_base_change_map ι _ n)) b).symm
  refine Eq.trans ?_ (post_post (P := ZZ (TestObjectOver ι B')) (FunctorExtGroup.res G₂ M) _ _).symm
  exact congrArg (fun u => Abelian.Ext.comp (FunctorExtGroup.res G₂ M) (Abelian.Ext.mk₀ u) (add_zero q)) c.symm
end
end PerfectRingCohomology.K.Z
end
section

open CategoryTheory Function PadicHodge
namespace PerfectRingCohomology.K.Z
noncomputable section
section
variable {A : Type} [CommRing A]
def KernelKilledByMulPow {N N' : Type*} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N'] (c s : A)
    (f : N →ₗ[A] N') : Prop := ∀ y, f y = 0 → ∃ k : ℕ, (c * s ^ k) • y = 0
def CokernelKilledByPow {N N' : Type*} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N'] (c s : A)
    (f : N →ₗ[A] N') : Prop := ∀ z, ∃ (k : ℕ) (y : N), f y = (c * s ^ k) • z
universe u u'
theorem kernelKilledByPow_of_double_filtration {K : Couple.{u} A} {K' : Couple.{u'} A} (φ : Couple.Hom (RingHom.id A) K K') (c s : A)
    (q : ℕ) : ∀ a,
    (∀ q' a', q' ≤ q → q' + a' = q + a → KernelKilledByMulPow c s (φ.f q' a')) →
    (∀ q' a', q' < q → q' + a' + 1 = q + a → CokernelKilledByPow c s (φ.f q' a')) →
    KernelKilledByMulPow (c ^ (2 * q + 1)) s (φ.e q a) := by
  induction q with
  | zero =>
    intro a h _ x hx
    obtain ⟨k, hk⟩ := h 0 a le_rfl rfl (K.r 0 a x) (by rw [φ.hr, hx, map_zero])
    exact ⟨k, K.inj a (by rw [map_smul, map_zero, mul_zero, zero_add, pow_one, hk])⟩
  | succ q ih =>
    intro a h h' x hx
    obtain ⟨k, hk⟩ := h _ a le_rfl rfl (K.r (q + 1) a x) (by rw [φ.hr, hx, map_zero])
    obtain ⟨y, hy⟩ := (K.exD q a ((c * s ^ k) • x)).1 (by rw [map_smul]; exact hk)
    obtain ⟨w', hw'⟩ := (K'.exS q a (φ.e _ _ y)).1 (by
      rw [← φ.hδ, hy, map_smul, hx, smul_zero])
    obtain ⟨k₂, w, hw⟩ := h' q a (by omega) (by omega) w'
    obtain ⟨k₃, hk₃⟩ := ih (a + 1) (fun q' a' e e' => h q' a' (by omega) (by omega))
      (fun q' a' e e' => h' q' a' (by omega) (by omega)) ((c * s ^ k₂) • y - K.s _ _ w) (by
        rw [map_sub, map_smul, φ.hs, hw, map_smul, hw', sub_self])
    refine ⟨k₃ + k₂ + k, ?_⟩
    have := congrArg (K.δ q a) hk₃
    rw [map_smul, map_sub, (K.exS q a).apply_apply_eq_zero, sub_zero, map_smul, hy, map_zero,
      smul_smul, smul_smul] at this
    rw [← this]; congr 1; ring
end
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p}
variable {R B : Type} [CommRing R] [Algebra R₀ R] [CommRing B] [Algebra R₀ B]
variable {h h' : TestObjectOver ι R ⥤ Type} {φ : R →ₐ[R₀] B}
variable {B' : Type} [CommRing B'] [Algebra R₀ B'] [Algebra B B'] [IsScalarTower R₀ B B']
variable {t : h' ⟶ h} {s : R} (hs : IsAwayLocalizationFunctor t s) (P : Rep ι h φ) [IsLocalization.Away (φ s) B']
omit [Algebra B B'] [IsScalarTower R₀ B B'] [IsLocalization.Away (φ s) B'] [CommRing B'] [Algebra R₀ B'] in
theorem integralBaseChange_map_pow_mul_pow (c N : ℕ) : IntegralBaseChange.map ι φ ((p : IntegralBaseChange ι R) ^ c * IntegralBaseChange.r ι s ^ N) =
    (p : IntegralBaseChange ι B) ^ c * IntegralBaseChange.r ι (φ s) ^ N := by
  simp only [map_mul, map_pow, map_natCast, IntegralBaseChange.map_r]
omit [IsLocalization.Away (φ s) B'] in
theorem integralBaseChange_map_pow_mul_pow_comp (c N : ℕ) : IntegralBaseChange.map ι (phL φ B') ((p : IntegralBaseChange ι R) ^ c * IntegralBaseChange.r ι s ^ N) =
    IntegralBaseChange.map ι (ph R₀ B B') ((p : IntegralBaseChange ι B) ^ c * IntegralBaseChange.r ι (φ s) ^ N) := by
  simp only [map_mul, map_pow, map_natCast, IntegralBaseChange.map_r]
  rfl
include hs P in
theorem Rep.up {c n q : ℕ} (h₁ : ∀ z, ρA ι (ph R₀ B B') n q z = 0 →
      ∃ N : ℕ, ((p : IntegralBaseChange ι B) ^ c * IntegralBaseChange.r ι (φ s) ^ N) • z = 0)
    (h₂ : ∀ z', ∃ (N : ℕ) (z : AffineModPowCohomology ι B n q), ρA ι (ph R₀ B B') n q z =
      IntegralBaseChange.map ι (ph R₀ B B') ((p : IntegralBaseChange ι B) ^ c * IntegralBaseChange.r ι (φ s) ^ N) • z') :
    KernelKilledByMulPow ((p : IntegralBaseChange ι R) ^ c) (IntegralBaseChange.r ι s) (FunctorExtGroup.pb (F := RelativeModPowFunctor ι R n) (q := q) (FreeAbelianFunctor.map t)) ∧
      CokernelKilledByPow ((p : IntegralBaseChange ι R) ^ c) (IntegralBaseChange.r ι s) (FunctorExtGroup.pb (F := RelativeModPowFunctor ι R n) (q := q) (FreeAbelianFunctor.map t)) := by
  have i₁ := (P.ψ_bij n q).1
  have i₂ := ((P.lc (B' := B') hs).ψ_bij n q).1
  refine ⟨fun x hx => ?_, fun z => ?_⟩
  · have e := P.ψ_loc (B' := B') hs n q x
    rw [hx, map_zero] at e
    obtain ⟨N, hN⟩ := h₁ _ e.symm
    refine ⟨N, i₁ ?_⟩
    rw [map_smulₛₗ, integralBaseChange_map_pow_mul_pow, hN, map_zero]
  · obtain ⟨N, y, hy⟩ := h₂ ((P.lc (B' := B') hs).ψ n q z)
    obtain ⟨x, rfl⟩ := (P.ψ_bij n q).2 y
    refine ⟨N, x, i₂ ?_⟩
    rw [P.ψ_loc, hy, map_smulₛₗ, integralBaseChange_map_pow_mul_pow_comp]
end
end PerfectRingCohomology.K.Z
end
section

open CategoryTheory Function PadicHodge
namespace PerfectRingCohomology.K.Z
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p}
variable {R : Type} [CommRing R] [Algebra R₀ R]
theorem unit_map {c c' : TestObjectOver ι R} (a : c ⟶ c') {s : R} (h : IsUnit (c.2.1 s)) : IsUnit (c'.2.1 s) := by
  have e : a.1.g (c.2.1 s) = c'.2.1 s := congrArg (fun y : (ptR ι R).obj c'.1 => y.1 s) a.2
  rw [← e]; exact h.map _
def sub (h : TestObjectOver ι R ⥤ Type) (s : R) : TestObjectOver ι R ⥤ Type where
  obj c := {_z : h.obj c // IsUnit (c.2.1 s)}
  map a := TypeCat.ofHom fun z => ⟨h.map a z.1, unit_map a z.2⟩
  map_id c := by ext z; exact Functor.map_id_apply h c z.1
  map_comp a b := by ext z; exact Functor.map_comp_apply h a b z.1
def awaySubfunctorInclusion (h : TestObjectOver ι R ⥤ Type) (s : R) : sub h s ⟶ h where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl
theorem isAwayLocalizationFunctor_inclusion (h : TestObjectOver ι R ⥤ Type) (s : R) : IsAwayLocalizationFunctor (awaySubfunctorInclusion h s) s :=
  ⟨fun _ z => z.2, fun _ _ _ e => Subtype.ext e, fun _ z u => ⟨⟨z, u⟩, rfl⟩⟩
def awaySubfunctorMap {h₀ h : TestObjectOver ι R ⥤ Type} (u : h₀ ⟶ h) (s : R) : sub h₀ s ⟶ sub h s where
  app c := TypeCat.ofHom fun z => ⟨u.app c z.1, z.2⟩
  naturality _ _ a := by
    ext z
    apply Subtype.ext
    exact NatTrans.naturality_apply u a z.1
section
variable {h₀ : TestObjectOver ι R ⥤ Type} (u : h₀ ⟶ ptF (TestObjectOver ι R)) (hu : ∀ c, Surjective (u.app c)) (s : R)
include hu in
theorem awaySubfunctorMap_surjective (c) : Surjective ((awaySubfunctorMap u s).app c) := fun z => by
  obtain ⟨y, hy⟩ := hu c z.1
  exact ⟨⟨y, z.2⟩, Subtype.ext hy⟩
theorem sub_e : awaySubfunctorMap u s ≫ awaySubfunctorInclusion (ptF _) s = awaySubfunctorInclusion h₀ s ≫ u := rfl
def cechNerveSubInclusion (a : ℕ) : cechNerveTuples (awaySubfunctorMap u s) a ⟶ cechNerveTuples u a :=
  cechNerveMap u (awaySubfunctorMap u s) (𝟭 _) (awaySubfunctorInclusion h₀ s) (awaySubfunctorInclusion (ptF _) s) (sub_e u s) a
theorem isAwayLocalizationFunctor_cechNerveSubInclusion (a : ℕ) : IsAwayLocalizationFunctor (cechNerveSubInclusion u s a) s := by
  refine ⟨fun c z => (z.1 0).2, fun c z z' e => Subtype.ext (funext fun i => Subtype.ext ?_),
    fun c z hz => ⟨⟨fun i => ⟨z.1 i, hz⟩, fun _ _ => rfl⟩, Subtype.ext (funext fun _ => rfl)⟩⟩
  exact congrArg (fun t => t.1 i) e
def localizationCoupleMap (F : TestObjectOver ι R ⥤ ModuleCat.{0} (IntegralBaseChange ι R)) :
    Couple.Hom (RingHom.id _) ((nerve u hu).resolutionCouple F) ((nerve (awaySubfunctorMap u s) (awaySubfunctorMap_surjective u hu s)).resolutionCouple F) :=
  let φ₀ := nerveResolutionHom Φ₀ u hu (awaySubfunctorMap u s) (awaySubfunctorMap_surjective u hu s) (𝟭 _) (awaySubfunctorInclusion h₀ s) (awaySubfunctorInclusion (ptF _) s) (sub_e u s)
  let φ₁ : Res.Hom (nerve (awaySubfunctorMap u s) (awaySubfunctorMap_surjective u hu s)) (nerve u hu) := ⟨φ₀.x, φ₀.z, φ₀.hπ, φ₀.hι⟩
  φ₁.resolutionCouplePullback F
theorem cplS_f_eq_pb (F) (q a : ℕ) : (localizationCoupleMap u hu s F).f q a = FunctorExtGroup.pb (FreeAbelianFunctor.map (cechNerveSubInclusion u s a)) := rfl
theorem cplS_e_eq_pb (F) (q : ℕ) : (localizationCoupleMap u hu s F).e q 0 = FunctorExtGroup.pb (FreeAbelianFunctor.map (awaySubfunctorInclusion (ptF _) s)) := rfl
end
def repPt : Rep ι (ptF (TestObjectOver ι R)) (AlgHom.id R₀ R) where
  r c _ := c.2
  nat a _ := a.2.symm
  ov _ _ := rfl
  ex _ _ hy := ⟨⟨⟩, Subtype.ext hy.symm⟩
  inj _ _ _ _ := rfl
variable {R' : Type} [CommRing R'] [Algebra R₀ R'] [Algebra R R'] [IsScalarTower R₀ R R'] (s : R)
  [IsLocalization.Away s R']
abbrev awayPointRepresentation : Rep ι (sub (ptF (TestObjectOver ι R)) s) (ph R₀ R R') :=
  haveI : IsLocalization.Away ((AlgHom.id R₀ R) s) R' := ‹IsLocalization.Away s R'›
  (repPt (ι := ι)).loc (B' := R') (ph R₀ R R') (fun _ => rfl) (isAwayLocalizationFunctor_inclusion _ s)
theorem awayPointRepresentation_psi (n q : ℕ) (z : AffineModPowCohomology ι R n q) :
    (awayPointRepresentation (R' := R') (ι := ι) s).ψ n q (FunctorExtGroup.pb (FreeAbelianFunctor.map (awaySubfunctorInclusion (ptF _) s)) z) =
      ρA ι (ph R₀ R R') n q z :=
  congrArg (FunctorExtGroup.semilinearMap₂ (P := ZZ (TestObjectOver ι R')) (uA ι _ n) (semilinear_base_change_map ι _ n))
    (pb_restriction_section_point (TestObjectOver.G ι (ph R₀ R R')) (awaySubfunctorInclusion (ptF _) s) (awayPointRepresentation (R' := R') (ι := ι) s).w (RelativeModPowFunctor ι R n) q z)
end
end PerfectRingCohomology.K.Z
end
section

open CategoryTheory Function PadicHodge
namespace PerfectRingCohomology.K.Z
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p}
variable {R : Type} [CommRing R] [Algebra R₀ R]
theorem localization_abs {d c₀ : ℕ} {h₀ : TestObjectOver ι R ⥤ Type} (u : h₀ ⟶ ptF (TestObjectOver ι R))
    (hu : ∀ c, Surjective (u.app c))
    (tw : ∀ a, ∃ (B : Type) (_ : CommRing B) (_ : Algebra R₀ B) (φ : R →ₐ[R₀] B) (T : Fin d → B),
      Chart R₀ T ∧ Nonempty (Rep ι (cechNerveTuples u a) φ))
    (hB : ∀ (B : Type) [CommRing B] [Algebra R₀ B] (T : Fin d → B), Chart R₀ T → ∀ (x : B) (n q : ℕ),
      (∀ z, ρA ι (ph R₀ B (Localization.Away x)) n q z = 0 →
        ∃ N : ℕ, ((p : IntegralBaseChange ι B) ^ c₀ * IntegralBaseChange.r ι x ^ N) • z = 0) ∧
      ∀ z', ∃ (N : ℕ) (z : AffineModPowCohomology ι B n q), ρA ι (ph R₀ B (Localization.Away x)) n q z =
        IntegralBaseChange.map ι (ph R₀ B (Localization.Away x)) ((p : IntegralBaseChange ι B) ^ c₀ * IntegralBaseChange.r ι x ^ N) • z')
    {R' : Type} [CommRing R'] [Algebra R₀ R'] [Algebra R R'] [IsScalarTower R₀ R R'] (s : R)
    [IsLocalization.Away s R'] (n q : ℕ) (z : AffineModPowCohomology ι R n q) (hz : ρA ι (ph R₀ R R') n q z = 0) :
    ∃ N : ℕ, ((p : IntegralBaseChange ι R) ^ (c₀ * (2 * q + 1)) * IntegralBaseChange.r ι s ^ N) • z = 0 := by
  have key : ∀ a q', KernelKilledByMulPow ((p : IntegralBaseChange ι R) ^ c₀) (IntegralBaseChange.r ι s) ((localizationCoupleMap u hu s (RelativeModPowFunctor ι R n)).f q' a) ∧
      CokernelKilledByPow ((p : IntegralBaseChange ι R) ^ c₀) (IntegralBaseChange.r ι s) ((localizationCoupleMap u hu s (RelativeModPowFunctor ι R n)).f q' a) := fun a q' => by
    obtain ⟨B, _, _, φ, T, hT, ⟨P⟩⟩ := tw a
    have := hB B T hT (φ s) n q'
    exact P.up (B' := Localization.Away (φ s)) (isAwayLocalizationFunctor_cechNerveSubInclusion u s a) this.1 this.2
  have := kernelKilledByPow_of_double_filtration (localizationCoupleMap u hu s (RelativeModPowFunctor ι R n)) ((p : IntegralBaseChange ι R) ^ c₀) (IntegralBaseChange.r ι s) q 0
    (fun q' a' _ _ => (key a' q').1) (fun q' a' _ _ => (key a' q').2)
  have e : FunctorExtGroup.pb (FreeAbelianFunctor.map (awaySubfunctorInclusion (ptF _) s)) z = 0 := ((awayPointRepresentation (R' := R') (ι := ι) s).ψ_bij n q).1 (by
    rw [awayPointRepresentation_psi, hz, map_zero])
  obtain ⟨N, hN⟩ := this z e
  exact ⟨N, by rw [pow_mul]; exact hN⟩
end
end PerfectRingCohomology.K.Z
end
section

open CategoryTheory Function PadicHodge
open scoped TensorProduct
namespace PerfectRingCohomology.K.Z
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p}
variable {R : Type} [CommRing R] [Algebra R₀ R]
def TestRingAlgebra (c : TestObjectOver ι R) : Type := c.1.A
instance (c : TestObjectOver ι R) : CommRing (TestRingAlgebra c) := inferInstanceAs (CommRing c.1.A)
instance (c : TestObjectOver ι R) : Algebra R (TestRingAlgebra c) := RingHom.toAlgebra (S := TestRingAlgebra c) c.2.1
variable {B E : Type} [CommRing B] [Algebra R B] [Algebra R₀ B] [IsScalarTower R₀ R B]
  [CommRing E] [Algebra R E] [Algebra R₀ E] [IsScalarTower R₀ R E]
def aH {c : TestObjectOver ι R} (y : (ptR ι B).obj c.1) (e : y.1.comp (algebraMap R B) = c.2.1) : B →ₐ[R] TestRingAlgebra c :=
  { (y.1 : B →+* TestRingAlgebra c) with commutes' := RingHom.congr_fun e }
section
def tl {c : TestObjectOver ι R} (y₁ : (ptR ι B).obj c.1) (y₂ : (ptR ι E).obj c.1)
    (e₁ : y₁.1.comp (algebraMap R B) = c.2.1) (e₂ : y₂.1.comp (algebraMap R E) = c.2.1) :
    (ptR ι (B ⊗[R] E)).obj c.1 :=
  ⟨(Algebra.TensorProduct.productMap (aH y₁ e₁) (aH y₂ e₂)).toRingHom, RingHom.ext fun a => by
    change Algebra.TensorProduct.productMap (aH y₁ e₁) (aH y₂ e₂) (algebraMap R₀ (B ⊗[R] E) a) = _
    rw [IsScalarTower.algebraMap_apply R₀ R (B ⊗[R] E)]
    exact ((Algebra.TensorProduct.productMap (aH y₁ e₁) (aH y₂ e₂)).commutes _).trans
      (RingHom.congr_fun c.2.2 a)⟩
omit [IsScalarTower R₀ R E] in
theorem tl_tmul_one {c : TestObjectOver ι R} (y₁ : (ptR ι B).obj c.1) (y₂ : (ptR ι E).obj c.1) (e₁ e₂) (b : B) :
    (tl y₁ y₂ e₁ e₂).1 (b ⊗ₜ 1) = y₁.1 b :=
  Algebra.TensorProduct.productMap_left_apply (S := TestRingAlgebra c) (aH y₁ e₁) (aH y₂ e₂) b
omit [IsScalarTower R₀ R E] in
theorem tl_one_tmul {c : TestObjectOver ι R} (y₁ : (ptR ι B).obj c.1) (y₂ : (ptR ι E).obj c.1) (e₁ e₂) (b : E) :
    (tl y₁ y₂ e₁ e₂).1 (1 ⊗ₜ b) = y₂.1 b :=
  Algebra.TensorProduct.productMap_right_apply (S := TestRingAlgebra c) (aH y₁ e₁) (aH y₂ e₂) b
omit [Algebra R₀ B] [IsScalarTower R₀ R B] [Algebra R₀ E] [IsScalarTower R₀ R E] in
theorem tensorProduct_ringHom_ext₂ {A : Type} [CommRing A] {f g : B ⊗[R] E →+* A} (h₁ : ∀ b, f (b ⊗ₜ 1) = g (b ⊗ₜ 1))
    (h₂ : ∀ e, f (1 ⊗ₜ e) = g (1 ⊗ₜ e)) : f = g := RingHom.ext fun x => by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul b e =>
    have : b ⊗ₜ[R] e = (b ⊗ₜ[R] (1 : E)) * ((1 : B) ⊗ₜ[R] e) := by simp
    rw [this, map_mul, map_mul, h₁, h₂]
def rsP {C C' : Type} [CommRing C] [Algebra R C] [Algebra R₀ C] [IsScalarTower R₀ R C] [CommRing C']
    [Algebra R C'] [Algebra R₀ C'] [IsScalarTower R₀ R C'] {c : TestObjectOver ι R} (y : (ptR ι C').obj c.1)
    (e : y.1.comp (algebraMap R C') = c.2.1) (f : C →ₐ[R] C') : (ptR ι C).obj c.1 :=
  ⟨y.1.comp f, RingHom.ext fun a => by
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R₀ R C, RingHom.comp_apply, RingHom.coe_coe,
      f.commutes]
    exact (RingHom.congr_fun e _).trans (RingHom.congr_fun c.2.2 a)⟩
theorem restrictPoint_comp_algebraMap {C C' : Type} [CommRing C] [Algebra R C] [Algebra R₀ C] [IsScalarTower R₀ R C]
    [CommRing C'] [Algebra R C'] [Algebra R₀ C'] [IsScalarTower R₀ R C'] {c : TestObjectOver ι R}
    (y : (ptR ι C').obj c.1) (e : y.1.comp (algebraMap R C') = c.2.1) (f : C →ₐ[R] C') :
    (rsP y e f).1.comp (algebraMap R C) = c.2.1 := RingHom.ext fun a => by
  change y.1 (f _) = _
  rw [f.commutes]; exact RingHom.congr_fun e a
variable {k k' h₀ : TestObjectOver ι R ⥤ Type}
def Rep.step (P : Rep ι k (ph R₀ R B)) (P₀ : Rep ι h₀ (ph R₀ R E)) (a : k' ⟶ k) (b : k' ⟶ h₀)
    (hi : ∀ c z z', a.app c z = a.app c z' → b.app c z = b.app c z' → z = z')
    (hs : ∀ c x y, ∃ z, a.app c z = x ∧ b.app c z = y) : Rep ι k' (ph R₀ R (B ⊗[R] E)) where
  r c z := tl (P.r c (a.app c z)) (P₀.r c (b.app c z)) (P.ov _ _) (P₀.ov _ _)
  nat {c c'} g z := Subtype.ext (tensorProduct_ringHom_ext₂ (fun x => (tl_tmul_one _ _ _ _ x).trans (Eq.trans
      (congrArg (fun y : (ptR ι B).obj c'.1 => y.1 x) ((congrArg (P.r c')
        (NatTrans.naturality_apply a g z)).trans (P.nat g _)))
      (congrArg g.1.g (tl_tmul_one _ _ _ _ x).symm))) fun x => (tl_one_tmul _ _ _ _ x).trans (Eq.trans
      (congrArg (fun y : (ptR ι E).obj c'.1 => y.1 x) ((congrArg (P₀.r c')
        (NatTrans.naturality_apply b g z)).trans (P₀.nat g _)))
      (congrArg g.1.g (tl_one_tmul _ _ _ _ x).symm)))
  ov c z := RingHom.ext fun x =>
    (Algebra.TensorProduct.productMap (aH _ (P.ov c (a.app c z))) (aH _ (P₀.ov c (b.app c z)))).commutes x
  ex c y hy := by
    obtain ⟨x₁, h₁⟩ := P.ex c (rsP y hy Algebra.TensorProduct.includeLeft) (restrictPoint_comp_algebraMap y hy _)
    obtain ⟨x₂, h₂⟩ := P₀.ex c (rsP y hy Algebra.TensorProduct.includeRight) (restrictPoint_comp_algebraMap y hy _)
    obtain ⟨z, rfl, rfl⟩ := hs c x₁ x₂
    refine ⟨z, Subtype.ext (tensorProduct_ringHom_ext₂ (fun x => ?_) fun x => ?_)⟩
    · exact (tl_tmul_one _ _ _ _ x).trans (congrArg (fun y : (ptR ι B).obj c.1 => y.1 x) h₁)
    · exact (tl_one_tmul _ _ _ _ x).trans (congrArg (fun y : (ptR ι E).obj c.1 => y.1 x) h₂)
  inj c z z' e := hi c z z' (P.inj c _ _ (Subtype.ext (RingHom.ext fun x =>
      (tl_tmul_one _ _ _ _ x).symm.trans ((congrArg (fun y : (ptR ι (B ⊗[R] E)).obj c.1 => y.1 (x ⊗ₜ 1)) e).trans
        (tl_tmul_one _ _ _ _ x))))) (P₀.inj c _ _ (Subtype.ext (RingHom.ext fun x =>
      (tl_one_tmul _ _ _ _ x).symm.trans ((congrArg (fun y : (ptR ι (B ⊗[R] E)).obj c.1 => y.1 (1 ⊗ₜ x)) e).trans
        (tl_one_tmul _ _ _ _ x)))))
end
end
end PerfectRingCohomology.K.Z
end
section

open CategoryTheory Function PadicHodge
open scoped TensorProduct
namespace PerfectRingCohomology.K.Z
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p}
variable {R : Type} [CommRing R] [Algebra R₀ R]
variable {E : Type} [CommRing E] [Algebra R₀ E]
def rp (ι : R₀ →+* PadicComplexIntegers₃ p) (φ : R →ₐ[R₀] E) : TestObjectOver ι R ⥤ Type where
  obj c := {y : (ptR ι E).obj c.1 // y.1.comp (φ : R →+* E) = c.2.1}
  map {c c'} a := TypeCat.ofHom fun y => ⟨(ptR ι E).map a.1 y.1, RingHom.ext fun x =>
    (congrArg a.1.g (RingHom.congr_fun y.2 x)).trans
      (congrArg (fun t : (ptR ι R).obj c'.1 => t.1 x) a.2)⟩
  map_id c := by ext y; exact Functor.map_id_apply (ptR ι E) c.1 y.1
  map_comp a b := by ext y; exact Functor.map_comp_apply (ptR ι E) a.1 b.1 y.1
def rpRepresentation (φ : R →ₐ[R₀] E) : Rep ι (rp ι φ) φ where
  r _ y := y.1
  nat _ _ := rfl
  ov _ y := y.2
  ex _ y hy := ⟨⟨y, hy⟩, rfl⟩
  inj _ _ _ e := Subtype.ext e
variable {h₀ : TestObjectOver ι R ⥤ Type} (u : h₀ ⟶ ptF (TestObjectOver ι R))
def cechNerveZeroRepresentation {φ : R →ₐ[R₀] E} (P₀ : Rep ι h₀ φ) : Rep ι (cechNerveTuples u 0) φ where
  r c z := P₀.r c (z.1 0)
  nat a z := P₀.nat a (z.1 0)
  ov c z := P₀.ov c (z.1 0)
  ex c y hy := by
    obtain ⟨z, e⟩ := P₀.ex c y hy
    exact ⟨⟨fun _ => z, fun _ _ => rfl⟩, e⟩
  inj c z z' e := Subtype.ext (funext fun i => by
    rw [Fin.fin_one_eq_zero i]; exact P₀.inj c _ _ e)
def cechNerveInit (a : ℕ) : cechNerveTuples u (a + 1) ⟶ cechNerveTuples u a := cechNerveFace u (Fin.last _)
def cechNerveLast (a : ℕ) : cechNerveTuples u (a + 1) ⟶ h₀ where
  app _ := TypeCat.ofHom fun z => z.1 (Fin.last _)
  naturality _ _ _ := rfl
theorem cechNerve_ext_init_last (a : ℕ) (c) (z z' : (cechNerveTuples u (a + 1)).obj c) (e : (cechNerveInit u a).app c z = (cechNerveInit u a).app c z')
    (e' : (cechNerveLast u a).app c z = (cechNerveLast u a).app c z') : z = z' :=
  Subtype.ext (funext fun i => by
    refine Fin.lastCases e' (fun i => ?_) i
    have : z.1 ((Fin.last _).succAbove i) = z'.1 ((Fin.last _).succAbove i) :=
      congrArg (fun t : (cechNerveTuples u a).obj c => t.1 i) e
    rwa [Fin.succAbove_last] at this)
theorem exists_cechNerve_init_last (a : ℕ) (c) (x : (cechNerveTuples u a).obj c) (y : h₀.obj c) :
    ∃ z, (cechNerveInit u a).app c z = x ∧ (cechNerveLast u a).app c z = y := by
  refine ⟨⟨Fin.snoc (α := fun _ => h₀.obj c) x.1 y, fun _ _ => rfl⟩, Subtype.ext (funext fun i => ?_), ?_⟩
  · change Fin.snoc (α := fun _ => h₀.obj c) x.1 y ((Fin.last _).succAbove i) = _
    rw [Fin.succAbove_last, Fin.snoc_castSucc]
  · exact Fin.snoc_last (α := fun _ => h₀.obj c) _ _
section
variable {d : ℕ} {E : Type} [CommRing E] [Algebra R E] [Algebra R₀ E] [IsScalarTower R₀ R E]
  {B : Type} [CommRing B] [Algebra R B] [Algebra R₀ B] [IsScalarTower R₀ R B]
omit [Algebra R₀ E] [IsScalarTower R₀ R E] in
theorem chart_tensorProduct_of_etale [Algebra.Etale R E] {T : Fin d → B} (hT : Chart R₀ T) :
    Chart R₀ (fun j => algebraMap B (B ⊗[R] E) (T j)) := by
  refine ⟨fun j => (hT.1 j).map _, ?_⟩
  have : (MvPolynomial.aeval (R := R₀) (fun j => algebraMap B (B ⊗[R] E) (T j))).toRingHom =
      (algebraMap B (B ⊗[R] E)).comp (MvPolynomial.aeval (R := R₀) T).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun j => ?_
    · simp [IsScalarTower.algebraMap_apply R₀ B (B ⊗[R] E)]
    · simp
  rw [this]
  exact RingHom.Etale.stableUnderComposition _ _ hT.2 (RingHom.etale_algebraMap.2 inferInstance)
end
variable {d : ℕ} {E : Type} [CommRing E] [Algebra R E] [Algebra R₀ E] [IsScalarTower R₀ R E]
theorem tower [Algebra.Etale R E] {T : Fin d → E} (hT : Chart R₀ T) (P₀ : Rep ι h₀ (ph R₀ R E))
    (a : ℕ) : ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra R₀ B)
      (_ : IsScalarTower R₀ R B) (T : Fin d → B), Chart R₀ T ∧ Nonempty (Rep ι (cechNerveTuples u a) (ph R₀ R B)) := by
  induction a with
  | zero => exact ⟨E, _, _, _, _, T, hT, ⟨cechNerveZeroRepresentation u P₀⟩⟩
  | succ a ih =>
    obtain ⟨B, _, _, _, _, T', hT', ⟨P⟩⟩ := ih
    exact ⟨B ⊗[R] E, inferInstance, inferInstance, inferInstance, inferInstance, _, chart_tensorProduct_of_etale hT',
      ⟨P.step P₀ (cechNerveInit u a) (cechNerveLast u a) (cechNerve_ext_init_last u a) (exists_cechNerve_init_last u a)⟩⟩
end
end PerfectRingCohomology.K.Z
end
section

open CategoryTheory Function PadicHodge Ideal
namespace PerfectRingCohomology.K.Z
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {d : ℕ}
variable {R : Type} [CommRing R] [Algebra R₀ R]
theorem chart_pi {I : Type} [Finite I] {L : I → Type} [∀ i, CommRing (L i)] [∀ i, Algebra R₀ (L i)]
    (T : ∀ i, Fin d → L i) (h : ∀ i, Chart R₀ (T i)) : Chart R₀ (fun j i => T i j) := by
  refine ⟨fun j => Pi.isUnit_iff.2 fun i => (h i).1 j, ?_⟩
  let _ : ∀ i, Algebra (MvPolynomial (Fin d) R₀) (L i) :=
    fun i => (MvPolynomial.aeval (R := R₀) (T i)).toRingHom.toAlgebra
  have : ∀ i, Algebra.Etale (MvPolynomial (Fin d) R₀) (L i) := fun i => (h i).2
  have : (MvPolynomial.aeval (R := R₀) (fun j i => T i j)).toRingHom =
      algebraMap (MvPolynomial (Fin d) R₀) (∀ i, L i) := by
    refine MvPolynomial.ringHom_ext (fun a => funext fun i => ?_) fun j => funext fun i => ?_
    · exact (congrFun (MvPolynomial.aeval_C _ a) i).trans (MvPolynomial.aeval_C (T i) a).symm
    · exact (congrFun (MvPolynomial.aeval_X _ j) i).trans (MvPolynomial.aeval_X (T i) j).symm
  rw [this]
  exact RingHom.etale_algebraMap.2 inferInstance
theorem lift_pi {A X I : Type} [CommRing A] [CommRing X] {Q : I → Type} [∀ i, CommRing (Q i)]
    (Φ : A →+* ∀ i, Q i) (hb : Bijective Φ) (G : X →+* ∀ i, Q i) : ∃ g : X →+* A, ∀ x, Φ (g x) = G x :=
  ⟨(RingEquiv.ofBijective Φ hb).symm.toRingHom.comp G,
    fun x => (RingEquiv.ofBijective Φ hb).apply_symm_apply (G x)⟩
theorem sec_of {A I : Type} [CommRing A] {Q : I → Type} [∀ i, CommRing (Q i)] (m : ∀ i, A →+* Q i)
    (hb : Bijective (RingHom.pi m)) (x : I → R) (y : R →+* A) (hu : ∀ i, IsUnit (m i (y (x i)))) :
    ∃ g : (∀ i, Localization.Away (x i)) →+* A, g.comp (algebraMap R _) = y := by
  let l : ∀ i, Localization.Away (x i) →+* Q i :=
    fun i => IsLocalization.Away.lift (x i) (g := (m i).comp y) (hu i)
  obtain ⟨g, hg⟩ := lift_pi (RingHom.pi m) hb (RingHom.pi fun i => (l i).comp (Pi.evalRingHom _ i))
  refine ⟨g, RingHom.ext fun r => hb.1 (funext fun i => ?_)⟩
  exact (congrFun (hg _) i).trans (IsLocalization.Away.lift_eq (x i) (hu i) r)
theorem sec_pi {A : Type} [CommRing A] (hA : T.Split A) (y : R →+* A) (t : Finset R)
    (ht : span (t : Set R) = ⊤) : ∃ g : (∀ x : t, Localization.Away x.1) →+* A,
      g.comp (algebraMap R _) = y := by
  have hs : span (Set.range fun x : t => y x.1) = ⊤ := by
    have e : (Set.range fun x : t => y x.1) = y '' (t : Set R) := by
      ext a; simp
    rw [e, ← Ideal.map_span, ht, Ideal.map_top]
  obtain ⟨e, he, hd⟩ := hA.unit t _ hs
  refine sec_of (fun i => Ideal.Quotient.mk (span {1 - e i})) he.bijective_pi (fun x : t => x.1) y
    fun i => isUnit_of_dvd_one ?_
  have hm : Ideal.Quotient.mk (span {1 - e i}) (e i) = 1 := by
    rw [← map_one (Ideal.Quotient.mk (span {1 - e i}))]
    exact Ideal.Quotient.eq.2 (by
      rw [show e i - 1 = -(1 - e i) by ring]
      exact neg_mem (subset_span rfl))
  rw [← hm]
  exact map_dvd _ (hd i)
section
variable (t : Finset R)
abbrev ProdLocalizationAway (t : Finset R) : Type := ∀ x : t, Localization.Away x.1
abbrev h0 (ι : R₀ →+* PadicComplexIntegers₃ p) (t : Finset R) : TestObjectOver ι R ⥤ Type := rp ι (ph R₀ R (ProdLocalizationAway t))
def u0 : h0 ι t ⟶ ptF (TestObjectOver ι R) where
  app _ := TypeCat.ofHom fun _ => ⟨⟩
  naturality _ _ _ := rfl
variable {t}
theorem u0_surj (ht : span (t : Set R) = ⊤) (c) : Surjective ((u0 (ι := ι) t).app c) := fun _ => by
  obtain ⟨g, hg⟩ := sec_pi (PerfectTestObject.splitA c.1) c.2.1 t ht
  refine ⟨⟨⟨g, RingHom.ext fun a => ?_⟩, hg⟩, rfl⟩
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R₀ R (ProdLocalizationAway t)]
  exact (RingHom.congr_fun hg _).trans (RingHom.congr_fun c.2.2 a)
instance (t : Finset R) : Algebra.Etale R (ProdLocalizationAway t) := by
  have : ∀ x : t, Algebra.Etale R (Localization.Away x.1) :=
    fun x => Algebra.Etale.of_isLocalizationAway x.1
  infer_instance
end
end
end PerfectRingCohomology.K.Z
namespace PerfectRingCohomology.K
variable (p : ℕ) [Fact p.Prime]
theorem lz : LZc p → ChartLocalizationKernel p := by
  rintro ⟨c₀, hc⟩ q
  refine ⟨c₀ * (2 * q + 1), ?_⟩
  intro R₀ _ ι d R R' _ _ _ _ _ _ ⟨t, ht, hT⟩ s _ n z hz
  choose T hT using hT
  have hE := Z.chart_pi (L := fun x : t => Localization.Away x.1) (fun x => T x.1 x.2) fun x => hT x.1 x.2
  refine Z.localization_abs (d := d) (Z.u0 t) (Z.u0_surj ht) (fun a => ?_) (fun B _ _ T hT x n q => hc ι T hT x n q)
    s n q z hz
  obtain ⟨B, _, _, _, _, T', hT', P⟩ := Z.tower (Z.u0 (ι := ι) t) hE (Z.rpRepresentation _) a
  exact ⟨B, _, _, _, T', hT', P⟩
theorem hypothesis_imp_localization_statement : Hyp p → LZc p := Z.localization_statement_of_hypothesis p
end PerfectRingCohomology.K
end
section

open CategoryTheory Function PadicHodge Ideal
namespace PerfectRingCohomology.K.CubeChainAlternatingForms
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {A : Type} [CommRing A] {n : ℕ} (h : (p : A) ^ n = 0)
include h
omit [Fact p.Prime] in
theorem cast_mod (m : ℕ) : ((m % p ^ n : ℕ) : A) = m := by
  conv_rhs => rw [← Nat.mod_add_div m (p ^ n)]
  push_cast
  rw [h]; simp
def vz : ℤ_[p] →+ A where
  toFun a := ((PadicInt.toZModPow n a).val : A)
  map_zero' := by simp
  map_add' a b := by
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    rw [map_add, ZMod.val_add, cast_mod h, Nat.cast_add]
theorem vz_eq_toZModPow_val (a : ℤ_[p]) : vz h a = ((PadicInt.toZModPow n a).val : A) := rfl
theorem vz_map_one : vz h 1 = 1 := by
  rw [vz_eq_toZModPow_val, map_one, ZMod.val_one_eq_one_mod, cast_mod h, Nat.cast_one]
theorem padicIntImage_eq_of_dist_le {a b : ℤ_[p]} (e : dist a b ≤ (p : ℝ) ^ (-(n : ℤ))) : vz h a = vz h b := by
  rw [vz_eq_toZModPow_val, vz_eq_toZModPow_val, ToricTowerCochains.eq_of_dist e]
end
variable {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ} {R : Type} [CommRing R] [Algebra R₀ R]
  (T : Fin d → R) (n : ℕ)
theorem p_Sq : (p : ToricTowerModPow ι T n) ^ n = 0 := by
  have := Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self ((p : ToricTowerRing ι T) ^ n))
  rwa [map_pow, map_natCast] at this
abbrev vS : ℤ_[p] →+ ToricTowerModPow ι T n := vz (p_Sq ι T n)
def determinantCochain₂ (x : ToricTowerModPow ι T n) : LocallyConstant (Fin (d + 1) → Gam p d) (ToricTowerModPow ι T n) where
  toFun y := x * vol fun j i => vS ι T n (y j i)
  isLocallyConstant := (IsLocallyConstant.iff_exists_open _).2 fun y => by
    refine ⟨Metric.ball y ((p : ℝ) ^ (-(n : ℤ))), Metric.isOpen_ball, Metric.mem_ball_self
      (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _), fun y' hy => ?_⟩
    congr 2
    funext j i
    refine padicIntImage_eq_of_dist_le _ (le_of_lt (lt_of_le_of_lt ?_ hy))
    exact (dist_le_pi_dist _ _ i).trans (dist_le_pi_dist _ _ j)
theorem act_nat (γ : Gam p d) (m : ℕ) : ToricTowerModPow.act ι T n γ (m : ToricTowerModPow ι T n) = m := map_natCast _ _
def psi (r : IntegralBaseChange ι R) : (ToricTowerModPow.sm ι T n).HomogeneousLocallyConstantCochains d := ⟨determinantCochain₂ ι T n (algebraMap _ _ r), fun g y => by
  change algebraMap _ _ r * vol _ = ToricTowerModPow.act ι T n g (algebraMap _ _ r * vol _)
  have e : ToricTowerModPow.act ι T n g (vol fun j i => vS ι T n (y j i)) =
      vol fun j i => ToricTowerModPow.act ι T n g (vS ι T n (y j i)) := vol_map (ToricTowerModPow.act ι T n g).toRingHom _
  rw [map_mul, AlgHom.commutes, e]
  congr 1
  rw [← vol_shift (fun j i => ToricTowerModPow.act ι T n g (vS ι T n (y j i))) fun i => - vS ι T n (g i)]
  congr 1
  funext j i
  have e3 : ToricTowerModPow.act ι T n g (vS ι T n (y j i)) = vS ι T n (y j i) := act_nat ι T n g _
  rw [e3]
  change vS ι T n (g i + y j i) = _
  rw [map_add]
  ring⟩
theorem psi_apply (r : IntegralBaseChange ι R) (y) :
    (psi ι T n r).1 y = algebraMap _ _ r * vol fun j i => vS ι T n (y j i) := rfl
theorem psi_d (r : IntegralBaseChange ι R) : (ToricTowerModPow.sm ι T n).cont.d d (psi ι T n r) = 0 := by
  refine (Cx.alt_d _ _ d _).trans (Subtype.ext (LocallyConstant.ext fun y => ?_))
  have := congrArg (algebraMap (IntegralBaseChange ι R) (ToricTowerModPow ι T n) r * ·)
    (vol_cyc fun j i => vS ι T n (y j i))
  simp only [Finset.mul_sum, mul_zero, mul_smul_comm] at this
  refine Eq.trans ?_ this
  let E : (ToricTowerModPow.sm ι T n).HomogeneousLocallyConstantCochains (d + 1) →+ ToricTowerModPow ι T n :=
    { toFun := fun φ => φ.1 y, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change E _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  rfl
def determinantCocycle₂ (r : IntegralBaseChange ι R) : (ToricTowerModPow.sm ι T n).cont.Z d := ⟨psi ι T n r, psi_d ι T n r⟩
theorem exists_pow_smul_sm_eq_zero : ∃ m : ℕ, ∀ x : (ToricTowerModPow.sm ι T n).N, p ^ m • x = 0 := ⟨n, fun x => by
  have (x : ToricTowerModPow ι T n) : p ^ n • x = 0 := by rw [nsmul_eq_mul, Nat.cast_pow, p_Sq, zero_mul]
  exact this x⟩
abbrev TopKoszulCohomology : Type := (ToricTowerModPow.sm ι T n).N ⧸
  (⨆ j, LinearMap.range ((ToricTowerModPow.sm ι T n).D j) : Submodule (IntegralBaseChange ι R) (ToricTowerModPow.sm ι T n).N)
variable {T}
theorem phi_ex (kc : _root_.PerfectRingCohomology.T.KosCont.{0}) (ke : _root_.PerfectRingCohomology.T.KosEnds.{0}) :
    ∃ Φ : (ToricTowerModPow.sm ι T n).cont.H d ≃ₗ[IntegralBaseChange ι R] TopKoszulCohomology ι T n, ∀ r, Φ ((ToricTowerModPow.sm ι T n).cont.cl d (determinantCocycle₂ ι T n r)) =
      Submodule.Quotient.mk (((d.factorial : ℤ) • algebraMap _ _ r : ToricTowerModPow ι T n)) := by
  obtain ⟨κ, h1, h2⟩ := kc (IntegralBaseChange ι R) p d (ToricTowerModPow.sm ι T n)
  obtain ⟨-, -, e, he⟩ := ke (IntegralBaseChange ι R) d (ToricTowerModPow.sm ι T n).N (ToricTowerModPow.sm ι T n).D (ToricTowerModPow.sm ι T n).D_comm
  refine ⟨(LinearEquiv.ofBijective (κ.H d) (h2 (exists_pow_smul_sm_eq_zero ι T n) d)).trans e, fun r => ?_⟩
  change e (κ.H d _) = _
  rw [Cx.Hom.H_cl]
  refine (he _).trans ?_
  congr 1
  refine (h1 d _ _).trans ?_
  exact (kv_det_eq_factorial_smul (vS ι T n) (vz_map_one _) (algebraMap _ _ r))
theorem top_zero (kc : _root_.PerfectRingCohomology.T.KosCont.{0}) (ke : _root_.PerfectRingCohomology.T.KosEnds.{0}) (q : ℕ) (hq : d < q) :
    Subsingleton ((ToricTowerModPow.sm ι T n).cont.H q) := by
  obtain ⟨κ, h1, h2⟩ := kc (IntegralBaseChange ι R) p d (ToricTowerModPow.sm ι T n)
  obtain ⟨a, -, -⟩ := ke (IntegralBaseChange ι R) d (ToricTowerModPow.sm ι T n).N (ToricTowerModPow.sm ι T n).D (ToricTowerModPow.sm ι T n).D_comm
  have : Subsingleton ((ToricTowerModPow.sm ι T n).kos.H q) := a q hq
  exact (h2 (exists_pow_smul_sm_eq_zero ι T n) q).1.subsingleton
end
end PerfectRingCohomology.K.CubeChainAlternatingForms
end
section

open CategoryTheory Function PadicHodge Ideal
namespace PerfectRingCohomology.K.CubeChainAlternatingForms
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d : ℕ} {R : Type}
  [CommRing R] [Algebra R₀ R] {T : Fin d → R}
theorem vol_col {A : Type} [CommRing A] (a : Fin (d + 1) → Fin d → A) (w : Fin d → A) :
    vol (fun j i => w i * a j i) = (∏ i, w i) * vol a := by
  unfold vol
  rw [← Matrix.det_mul_row]
  congr 1
  ext j i
  simp [mul_sub]
variable {ι}
abbrev lT (c : TestObjectOver ι R) (τ : (compatibleRootsFunctor ι T).obj c) (i : Fin d) : WittVector p c.1.T := c.1.tm (τ.1 i)
theorem isUnit_compatibleRoots (hT : ∀ j, IsUnit (T j)) {c : TestObjectOver ι R} (τ : (compatibleRootsFunctor ι T).obj c) (i : Fin d) :
    IsUnit (τ.1 i) :=
  ((basic c.1).sh_unit _).1 (by rw [τ.2]; exact (hT i).map c.2.1)
theorem theta_lift_compatibleRoots {c : TestObjectOver ι R} (τ : (compatibleRootsFunctor ι T).obj c) (i : Fin d) : c.1.θ (lT c τ i) = c.2.1 (T i) :=
  (c.1.sh_def _).symm.trans (τ.2 i)
theorem kummerQuotient_mod_pow_eq (hT : ∀ j, IsUnit (T j)) {n : ℕ} {c : TestObjectOver ι R} (τ τ' : (compatibleRootsFunctor ι T).obj c) (a : Gam p d)
    (h : compatibleRootsFunctor.Cl n τ' (compatibleRootsFunctor.act a τ)) (i : Fin d) :
    RelativeTestRingModPow.mk ι c n (dv c.1 (lT c τ' i - lT c τ i)) =
      RelativeTestRingModPow.mk ι c n (c.2.1 (T i) * c.1.o (beta (ε₀ p))) * (((PadicInt.toZModPow n (a i)).val : ℕ) : RelativeTestRingModPow ι c n) := by
  have e1 := dv_sub_eq_dv_sub_sub_dv_sub (c := c.1) (x := lT c τ' i) (y := lT c (compatibleRootsFunctor.act a τ) i) (z := lT c τ i)
    (by rw [theta_lift_compatibleRoots, theta_lift_compatibleRoots]) (by rw [theta_lift_compatibleRoots, theta_lift_compatibleRoots])
  have e2 := pow_dvd_kummerQuotient_of_root_eq (c := c.1) (isUnit_compatibleRoots hT (compatibleRootsFunctor.act a τ) i) n (h i)
  have e3 := pow_dvd_dv_eps_sub (c := c.1) (isUnit_compatibleRoots hT τ i) (a i) n
  have z (y : c.1.A) (hy : (p : c.1.A) ^ n ∣ y) : RelativeTestRingModPow.mk ι c n y = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hy)
  have e4 := z _ e2
  have e5 := z _ e3
  rw [e1, map_sub] at e4
  rw [map_sub] at e5
  refine (sub_eq_zero.1 e4).trans ?_
  change RelativeTestRingModPow.mk ι c n (dv c.1 (c.1.tm (c.1.s (eps (a i)) * τ.1 i) - c.1.tm (τ.1 i))) = _
  rw [sub_eq_zero.1 e5, τ.2 i]
  simp only [map_mul, map_natCast]
  ring
abbrev rr (T : Fin d → R) (x : IntegralBaseChange ι R) : IntegralBaseChange ι R :=
  x * IntegralBaseChange.o ι R (beta (ε₀ p)) ^ d * ∏ i, IntegralBaseChange.r ι (T i)
theorem ev_psi (n : ℕ) {c : TestObjectOver ι R} (τ : (compatibleRootsFunctor ι T).obj c) (r : IntegralBaseChange ι R) (γ : Fin (d + 1) → Gam p d) :
    ToricTowerModPow.ev n c τ ((psi ι T n r).1 γ) = RelativeTestRingModPow.mk ι c n (c.ro r) *
      vol fun j i => (((PadicInt.toZModPow n (γ j i)).val : ℕ) : RelativeTestRingModPow ι c n) := by
  change ToricTowerModPow.ev n c τ (algebraMap _ (ToricTowerModPow ι T n) r * vol fun j i => vS ι T n (γ j i)) = _
  rw [map_mul, AlgHom.commutes]
  have e := vol_map (ToricTowerModPow.ev n c τ).toRingHom fun j i => vS ι T n (γ j i)
  refine congrArg₂ (· * ·) rfl (e.trans ?_)
  congr 1
  funext j i
  exact map_natCast (ToricTowerModPow.ev n c τ).toRingHom _
theorem coc_eq_ev_psi_of_close (hT : ∀ j, IsUnit (T j)) {n : ℕ} {c : TestObjectOver ι R} (x : IntegralBaseChange ι R)
    (z : (cechNerveTuples (compatibleRootsFunctor.u ι T) d).obj c) (τ : (compatibleRootsFunctor ι T).obj c) (γ : Fin (d + 1) → Gam p d)
    (h : ∀ j, compatibleRootsFunctor.Cl n (z.1 j) (compatibleRootsFunctor.act (γ j) τ)) :
    dividedDeterminantCocycle (AffineCoefficients ι R n) (compatibleRootsFunctor.u ι T) (fun c _ => TestObjectOver.ro c x) lT c z =
      ToricTowerModPow.ev n c τ ((psi ι T n (rr T x)).1 γ) := by
  rw [ev_psi]
  change RelativeTestRingModPow.mk ι c n (c.ro x * dividedDeterminant c.1 fun j => lT c (z.1 j)) = _
  rw [dividedDeterminant_eq _ (lT c τ) fun j i => by rw [theta_lift_compatibleRoots, theta_lift_compatibleRoots], map_mul]
  have e := vol_map (RelativeTestRingModPow.mk ι c n) fun j i => dv c.1 (lT c (z.1 j) i - lT c τ i)
  rw [e]
  have e2 : (fun j i => RelativeTestRingModPow.mk ι c n (dv c.1 (lT c (z.1 j) i - lT c τ i))) = fun j i =>
      RelativeTestRingModPow.mk ι c n (c.2.1 (T i) * c.1.o (beta (ε₀ p))) *
        (((PadicInt.toZModPow n (γ j i)).val : ℕ) : RelativeTestRingModPow ι c n) := by
    funext j i
    exact kummerQuotient_mod_pow_eq hT τ _ (γ j) (h j) i
  rw [e2, vol_col, ← mul_assoc, ← map_prod, ← map_mul]
  congr 2
  simp only [rr, map_mul, map_pow, map_prod, TestObjectOver.ro_apply_o, TestObjectOver.ro_apply_r, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring
end
end PerfectRingCohomology.K.CubeChainAlternatingForms
end
section

open CategoryTheory Function PadicHodge Ideal
namespace PerfectRingCohomology.K.CubeChainAlternatingForms
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {d : ℕ} {R : Type}
  [CommRing R] [Algebra R₀ R] {T : Fin d → R}
theorem idem_prod {J A : Type} [CommRing A] (s : Finset J) (f : J → A)
    (h : ∀ i ∈ s, IsIdempotentElem (f i)) : IsIdempotentElem (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsIdempotentElem.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem piece_obj (n : ℕ) (c : TestObjectOver ι R) (e : c.1.T) (he : IsIdempotentElem e) :
    ∃ (c' : TestObjectOver ι R) (A : c ⟶ c'), A.1.f.f e = 1 ∧
      ∀ w : c.1.A, (p : c'.1.A) ^ n ∣ A.1.g w → (p : c.1.A) ^ n ∣ c.1.sh e * w := by
  obtain ⟨c', a, -, fk, gs, gk, -⟩ := (piece (p := p)).ob c.1 e he
  refine ⟨(ptR ι R).elementsMk c' ((ptR ι R).map a c.2), ⟨a, rfl⟩, ?_, fun w hw => ?_⟩
  · have : a.f.f (1 - e) = 0 := RingHom.mem_ker.1 (fk ▸ mem_span_singleton_self _)
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this.symm
  · obtain ⟨u', hu'⟩ := hw
    obtain ⟨u, rfl⟩ := gs u'
    have : w - (p : c.1.A) ^ n * u ∈ RingHom.ker a.g := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_pow, map_natCast]
      exact sub_eq_zero.2 hu'
    rw [gk] at this
    obtain ⟨s, hs⟩ := mem_span_singleton'.1 this
    have hi : c.1.sh e * c.1.sh e = c.1.sh e := by rw [← map_mul, he.eq]
    exact ⟨c.1.sh e * u, by linear_combination (-c.1.sh e) * hs - s * hi⟩
theorem sh_map {c c' : TestObjectOver ι R} (A : c ⟶ c') (k : ℕ) (x : c.1.T) :
    c'.1.sh (c'.1.rt k (A.1.f.f x)) = A.1.g (c.1.sh (c.1.rt k x)) := by
  rw [(basic c.1).hom_sh, c.1.map_iterateRoot]
theorem act_map {c c' : TestObjectOver ι R} (A : c ⟶ c') (γ : Gam p d) (τ : (compatibleRootsFunctor ι T).obj c) (i : Fin d) :
    (compatibleRootsFunctor.act γ ((compatibleRootsFunctor ι T).map A τ)).1 i = A.1.f.f ((compatibleRootsFunctor.act γ τ).1 i) := by
  change c'.1.s _ * A.1.f.f (τ.1 i) = A.1.f.f (c.1.s _ * τ.1 i)
  rw [map_mul]
  exact congrArg (· * _) (RingHom.congr_fun A.1.f.hs _).symm
theorem isL (n : ℕ) : IsNaturalLift (d := d) (AffineCoefficients ι R n).π (compatibleRootsFunctor.u ι T) (fun c _ i => c.2.1 (T i)) lT :=
  ⟨fun _ _ _ _ _ => (WittVector.map_teichmuller _ _ _).symm, fun _ z i => theta_lift_compatibleRoots z i⟩
theorem derivationDomain_ro (n : ℕ) (x : IntegralBaseChange ι R) {k : TestObjectOver ι R ⥤ Type} :
    IsNaturalFunction (AffineCoefficients ι R n).π (k := k) fun c _ => TestObjectOver.ro c x := fun _ _ g _ => (TestObjectOver.ro_naturality g x).symm
theorem coc_map_naturality {C : Type 1} [Category.{0} C] {S : Type} [CommRing S] {K : CoefficientsReceivingRing p C S}
    {h₀ h : C ⥤ Type} {u : h₀ ⟶ h} {w : ∀ c, h.obj c → (K.π.obj c).A}
    {Y : ∀ c, h.obj c → Fin d → (K.π.obj c).A} {l : ∀ c, h₀.obj c → Fin d → WittVector p (K.π.obj c).T}
    (L : IsNaturalLift K.π u Y l) (n : IsNaturalFunction K.π w) {c c' : C} (g : c ⟶ c') (z : (cechNerveTuples u d).obj c) :
    dividedDeterminantCocycle K u w l c' ((cechNerveTuples u d).map g z) = K.F.map g (dividedDeterminantCocycle K u w l c z) := by
  rw [dividedDeterminantCocycle, dividedDeterminantCocycle, ← K.nat, n.nu, L.dividedDeterminant_naturality, ← map_mul]
theorem coc_rts_naturality (n : ℕ) (x : IntegralBaseChange ι R) {c c' : TestObjectOver ι R} (A : c ⟶ c') (z : (cechNerveTuples (compatibleRootsFunctor.u ι T) d).obj c) :
    dividedDeterminantCocycle (AffineCoefficients ι R n) (compatibleRootsFunctor.u ι T) (fun c _ => TestObjectOver.ro c x) lT c' ((cechNerveTuples (compatibleRootsFunctor.u ι T) d).map A z) =
      (RelativeModPowFunctor ι R n).map A (dividedDeterminantCocycle (AffineCoefficients ι R n) (compatibleRootsFunctor.u ι T) (fun c _ => TestObjectOver.ro c x) lT c z) :=
  coc_map_naturality (isL n) (derivationDomain_ro n x) A z
theorem near_of {n : ℕ} {c c' : TestObjectOver ι R} (A : c ⟶ c') (e : c.1.T)
    (hp : ∀ w : c.1.A, (p : c'.1.A) ^ n ∣ A.1.g w → (p : c.1.A) ^ n ∣ c.1.sh e * w)
    (X Y : RelativeTestRingModPow ι c n) (h : RelativeTestRingModPow.map ι A n X = RelativeTestRingModPow.map ι A n Y) :
    RelativeTestRingModPow.mk ι c n (c.1.sh e) * X = RelativeTestRingModPow.mk ι c n (c.1.sh e) * Y := by
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (X - Y)
  have e1 : RelativeTestRingModPow.map ι A n (X - Y) = 0 := by rw [map_sub, h, sub_self]
  rw [← hw] at e1
  have e2 := hp w (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 e1))
  have e3 : RelativeTestRingModPow.mk ι c n (c.1.sh e * w) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 e2)
  rw [← sub_eq_zero, ← mul_sub, ← hw]
  rw [map_mul] at e3
  exact e3
theorem eval_determinantCocycle_eq (hT : ∀ j, IsUnit (T j)) (tor : L.Tor ι T) {n : ℕ} {j}
    (hj : (toricTowerModPowData ι T n).IsEvaluationCochainMap j) (x : IntegralBaseChange ι R) (c : TestObjectOver ι R) (z : (cechNerveTuples (compatibleRootsFunctor.u ι T) d).obj c) :
    FunctorExtGroup.ev (h := cechNerveTuples (compatibleRootsFunctor.u ι T) d ⋙ uliftFunctor.{1}) (F := RelativeModPowFunctor ι R n) c ⟨z⟩
      (j.f d (psi ι T n (rr T x))) =
      dividedDeterminantCocycle (AffineCoefficients ι R n) (compatibleRootsFunctor.u ι T) (fun c _ => TestObjectOver.ro c x) lT c z := by
  obtain ⟨k₀, hk⟩ := hj d (psi ι T n (rr T x))
  let π : WittVector p c.1.T →+* RelativeTestRingModPow ι c n := (RelativeTestRingModPow.mk ι c n).comp c.1.θ
  refine (lc c.1).ext (RelativeTestRingModPow ι c n) π _ _ fun q => ?_
  set X := FunctorExtGroup.ev (h := cechNerveTuples (compatibleRootsFunctor.u ι T) d ⋙ uliftFunctor.{1}) (F := RelativeModPowFunctor ι R n) c ⟨z⟩
      (j.f d (psi ι T n (rr T x))) with hX
  set Y := dividedDeterminantCocycle (AffineCoefficients ι R n) (compatibleRootsFunctor.u ι T) (fun c _ => TestObjectOver.ro c x) lT c z with hY
  let K := max k₀ n
  choose g hg using fun i => (tor.ex c (z.1 0) (z.1 i)).exists
  choose ε he hq hn using fun (i : Fin (d + 1)) (m : Fin d) => hg i q K m
  let e : c.1.T := ∏ i, ∏ m, ε i m
  have he' : IsIdempotentElem e := idem_prod _ _ fun i _ => idem_prod _ _ fun m _ => he i m
  have hq' : c.1.sh e ∉ q.asIdeal := by
    intro h
    rw [show c.1.sh e = ∏ i, ∏ m, c.1.sh (ε i m) by simp [e, map_prod]] at h
    obtain ⟨i, -, h⟩ := (q.isPrime.prod_mem_iff).1 h
    obtain ⟨m, -, h⟩ := (q.isPrime.prod_mem_iff).1 h
    exact hq i m h
  have hd (i m) : ε i m ∣ e := (Finset.dvd_prod_of_mem _ (Finset.mem_univ m)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ m, ε i m) (Finset.mem_univ i))
  obtain ⟨c', A, ha, hp⟩ := piece_obj n c e he'
  have hA : A.1.g (c.1.sh e) = 1 := by rw [(basic c.1).hom_sh, ha, map_one]
  let z' := (cechNerveTuples (compatibleRootsFunctor.u ι T) d).map A z
  let τ' := (compatibleRootsFunctor ι T).map A (z.1 0)
  have hcl (i) : compatibleRootsFunctor.Cl K (z'.1 i) (compatibleRootsFunctor.act (g i q) τ') := fun m => by
    obtain ⟨f, hf⟩ := hd i m
    have h1 : c.1.sh e * c.1.sh (c.1.rt K ((z.1 i).1 m)) =
        c.1.sh e * c.1.sh (c.1.rt K ((compatibleRootsFunctor.act (g i q) (z.1 0)).1 m)) := by
      rw [hf, map_mul, mul_comm (c.1.sh (ε i m)), mul_assoc, mul_assoc]
      exact congrArg (_ * ·) (hn i m)
    have h2 := congrArg A.1.g h1
    rw [map_mul, map_mul, hA, one_mul, one_mul] at h2
    change c'.1.sh (c'.1.rt K (A.1.f.f ((z.1 i).1 m))) = c'.1.sh (c'.1.rt K ((compatibleRootsFunctor.act (g i q) τ').1 m))
    rw [act_map, sh_map, sh_map]
    exact h2
  have e1 := hk c' z' τ' (fun i => g i q) fun i => (hcl i).mono (le_max_left _ _)
  have e2 := coc_eq_ev_psi_of_close hT x z' τ' (fun i => g i q) fun i => (hcl i).mono (le_max_right _ _)
  have e3 := FunctorExtGroup.ev_nat (h := cechNerveTuples (compatibleRootsFunctor.u ι T) d ⋙ uliftFunctor.{1}) (F := RelativeModPowFunctor ι R n) A ⟨z⟩
    (j.f d (psi ι T n (rr T x)))
  have e4 := coc_rts_naturality n x A z
  have e5 : RelativeTestRingModPow.map ι A n X = RelativeTestRingModPow.map ι A n Y := e3.symm.trans (e1.trans (e2.symm.trans e4))
  exact ⟨e, he', hq', near_of A e hp X Y e5⟩
end
end PerfectRingCohomology.K.CubeChainAlternatingForms
end
section

open CategoryTheory Function PadicHodge Ideal
namespace PerfectRingCohomology.K
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace CubeChainAlternatingForms
variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {d : ℕ} {R : Type} [CommRing R] [Algebra R₀ R]
  {T : Fin d → R}
theorem comparison_determinantCocycle_eq_wedge (hT : ∀ j, IsUnit (T j)) (tor : L.Tor ι T) {n : ℕ}
    (hj : (toricTowerModPowData ι T n).IsEvaluationCochainMap (toricTowerModPowData ι T n).j) (x : IntegralBaseChange ι R) :
    IsWedgeDerivationClass ι n x T ((toricTowerModPowData ι T n).cmp d ((ToricTowerModPow.sm ι T n).cont.cl d (determinantCocycle₂ ι T n (rr T x)))) := by
  obtain ⟨e, he⟩ := (((compatibleRootsFunctor.nv ι T).resolutionCouple (RelativeModPowFunctor ι R n)).cyc d).surjective
    ((toricTowerModPowData ι T n).j.z d (determinantCocycle₂ ι T n (rr T x)))
  refine ⟨compatibleRootsFunctor ι T, compatibleRootsFunctor.u ι T, compatibleRootsFunctor.hu ι T, lT, isL n, e, ?_, fun c z => ?_⟩
  · exact (((compatibleRootsFunctor.nv ι T).resolutionCouple (RelativeModPowFunctor ι R n)).edge_cl d e).symm.trans
      (congrArg (((compatibleRootsFunctor.nv ι T).resolutionCouple (RelativeModPowFunctor ι R n)).edge d) (congrArg (Cx.cl _ d) he))
  · have : ((compatibleRootsFunctor.nv ι T).resolutionCouple (RelativeModPowFunctor ι R n)).r 0 d e = (toricTowerModPowData ι T n).j.f d (psi ι T n (rr T x)) :=
      congrArg Subtype.val he
    refine (congrArg _ this).trans ?_
    exact eval_determinantCocycle_eq hT tor hj x c z
theorem RO_algebraMap_tm_pb : algebraMap (Ainf p) (IntegralBaseChange ι R) (tm (pb p)) = (p : IntegralBaseChange ι R) := by
  rw [IntegralBaseChange.alg]
  have : θ p (tm (pb p)) = (p : PadicComplexIntegers₃ p) :=
    (WittVector.fontaineTheta_teichmuller _).trans (fl1 (p := p)).pb
  rw [this, map_natCast]
theorem algebraMap_p_pow_mul_eq_zero (n : ℕ) (s : IntegralBaseChange ι R) : algebraMap (IntegralBaseChange ι R) (ToricTowerModPow ι T n) ((p : IntegralBaseChange ι R) ^ n * s) = 0 := by
  rw [map_mul, map_pow, map_natCast, p_Sq, zero_mul]
theorem fact_ex (p d : ℕ) [Fact p.Prime] : ∃ (v m : ℕ), d.factorial = p ^ v * m ∧ ∀ n,
    ∃ a b : ℤ, a * m + b * (p : ℤ) ^ n = 1 := by
  obtain ⟨v, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd d.factorial_ne_zero p
    (Fact.out : p.Prime).ne_one
  refine ⟨v, m, e, fun n => ?_⟩
  have : Nat.Coprime m (p ^ n) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm).symm
  have := Nat.isCoprime_iff_coprime.2 this
  obtain ⟨a, b, h⟩ := this
  exact ⟨a, b, by simpa using h⟩
end CubeChainAlternatingForms
open CubeChainAlternatingForms in
theorem ch (H : Hyp p) : ChartTopCohomology p := by
  intro d
  obtain ⟨v, m, hv, hm⟩ := fact_ex p d
  refine ⟨d + v + 2, ?_⟩
  intro R₀ _ ι R _ _ T hch n
  have ok := (H.ac ι T hch).2.2 n (H.good n) (H.finitary₂ n)
  obtain ⟨hJ, -, -, hA⟩ := H.cmp ι T hch (toricTowerModPowData ι T n) ok
  have hU := hch.1
  have tor := H.tor ι T hU
  obtain ⟨b, hb⟩ := (H.ac ι T hch).2.1.bas
  have hI (q) : IsoUp (p : IntegralBaseChange ι R) ((toricTowerModPowData ι T n).cmp q) := by
    have := hA q (pb p) (tiltNorm_pFlat_lt_one₂ fl1)
    rwa [RO_algebraMap_tm_pb] at this
  obtain ⟨Φ, hΦ⟩ := phi_ex (T := T) ι n H.kc H.ke
  obtain ⟨β', hβ'⟩ : IntegralBaseChange.o ι R (beta (ε₀ p)) ∣ (p : IntegralBaseChange ι R) := by
    simpa using map_dvd (IntegralBaseChange.o ι R) (beta_dvd (p := p))
  obtain ⟨u', hu'⟩ : ∃ u', (∏ i, IntegralBaseChange.r ι (T i)) * u' = 1 :=
    (Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
      fun i _ => (hU i).map (IntegralBaseChange.r ι)).exists_right_inv
  obtain ⟨a₀, b₀, hab₀⟩ := hm n
  have hab : (a₀ : IntegralBaseChange ι R) * m + b₀ * (p : IntegralBaseChange ι R) ^ n = 1 := by
    have := congrArg (Int.cast : ℤ → IntegralBaseChange ι R) hab₀
    push_cast at this
    exact this
  have hd : (d.factorial : IntegralBaseChange ι R) = (p : IntegralBaseChange ι R) ^ v * m := by rw [hv]; push_cast; rfl
  have h1 : IntegralBaseChange.o ι R (beta (ε₀ p)) ^ d * β' ^ d = (p : IntegralBaseChange ι R) ^ d := by rw [hβ', mul_pow]
  have e0 (r : IntegralBaseChange ι R) : ((d.factorial : ℤ) • algebraMap _ (ToricTowerModPow ι T n) r : ToricTowerModPow ι T n) =
      algebraMap _ _ ((d.factorial : IntegralBaseChange ι R) * r) := by
    rw [map_mul, map_natCast, zsmul_eq_mul]; simp
  refine ⟨fun q hq z => ?_, fun z => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy⟩ := (hI q).2 z
    have : Subsingleton ((toricTowerModPowData ι T n).N.cont.H q) := top_zero (T := T) ι n H.kc H.ke q hq
    rw [Subsingleton.elim y 0, map_zero] at hy
    rw [pow_succ, mul_smul, ← hy, smul_zero]
  · obtain ⟨y, hy⟩ : ∃ y : (ToricTowerModPow.sm ι T n).cont.H d, (toricTowerModPowData ι T n).cmp d y = (p : IntegralBaseChange ι R) • z :=
      (hI d).2 z
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (Φ y)
    obtain ⟨r, hr⟩ := top_coker b hb n w
    have ex : rr T ((a₀ : IntegralBaseChange ι R) * r * β' ^ d * u') = a₀ * r * (p : IntegralBaseChange ι R) ^ d := by
      linear_combination ((a₀ : IntegralBaseChange ι R) * r * u' * ∏ i, IntegralBaseChange.r ι (T i)) * h1 +
        ((a₀ : IntegralBaseChange ι R) * r * (p : IntegralBaseChange ι R) ^ d) * hu'
    have e1 : Φ ((ToricTowerModPow.sm ι T n).cont.cl d (determinantCocycle₂ ι T n (rr T ((a₀ : IntegralBaseChange ι R) * r * β' ^ d * u')))) =
        Φ ((p : IntegralBaseChange ι R) ^ (d + v + 1) • y) := by
      rw [hΦ, e0, map_smul, ← hw, ex]
      have k : (p : IntegralBaseChange ι R) • (Submodule.Quotient.mk w : TopKoszulCohomology ι T n) =
          Submodule.Quotient.mk (algebraMap _ (ToricTowerModPow ι T n) r) := by
        rw [← Submodule.Quotient.mk_smul]; exact (Submodule.Quotient.eq _).2 hr
      rw [pow_succ, mul_smul, k]
      have k2 : (p : IntegralBaseChange ι R) ^ (d + v) • algebraMap _ (ToricTowerModPow ι T n) r =
          algebraMap _ _ ((p : IntegralBaseChange ι R) ^ (d + v) * r) := by rw [Algebra.smul_def, map_mul]
      have k3 : (d.factorial : IntegralBaseChange ι R) * (a₀ * r * (p : IntegralBaseChange ι R) ^ d) = (p : IntegralBaseChange ι R) ^ (d + v) * r +
          (p : IntegralBaseChange ι R) ^ n * (-((p : IntegralBaseChange ι R) ^ (d + v) * b₀ * r)) := by
        linear_combination ((a₀ : IntegralBaseChange ι R) * r * (p : IntegralBaseChange ι R) ^ d) * hd +
          ((p : IntegralBaseChange ι R) ^ (d + v) * r) * hab
      have k4 : algebraMap (IntegralBaseChange ι R) (ToricTowerModPow ι T n) ((d.factorial : IntegralBaseChange ι R) * (a₀ * r * (p : IntegralBaseChange ι R) ^ d)) =
          (p : IntegralBaseChange ι R) ^ (d + v) • algebraMap _ (ToricTowerModPow ι T n) r := by
        rw [k2, k3, map_add, algebraMap_p_pow_mul_eq_zero, add_zero]
      exact congrArg (fun t : ToricTowerModPow ι T n => (Submodule.Quotient.mk t : TopKoszulCohomology ι T n)) k4
    have e2 := Φ.injective e1
    refine ⟨(a₀ : IntegralBaseChange ι R) * r * β' ^ d * u', ?_⟩
    have e3 : (p : IntegralBaseChange ι R) ^ (d + v + 2) • z = (toricTowerModPowData ι T n).cmp d ((ToricTowerModPow.sm ι T n).cont.cl d
        (determinantCocycle₂ ι T n (rr T ((a₀ : IntegralBaseChange ι R) * r * β' ^ d * u')))) := by
      refine Eq.trans ?_ (congrArg ((toricTowerModPowData ι T n).cmp d) e2).symm
      refine Eq.trans ?_ (map_smul ((toricTowerModPowData ι T n).cmp d) ((p : IntegralBaseChange ι R) ^ (d + v + 1))
        (show (toricTowerModPowData ι T n).N.cont.H d from y)).symm
      rw [show (toricTowerModPowData ι T n).cmp d (show (toricTowerModPowData ι T n).N.cont.H d from y) = (p : IntegralBaseChange ι R) • z from hy,
        smul_smul, ← pow_succ]
    rw [e3]
    exact comparison_determinantCocycle_eq_wedge hU tor hJ _
  · have h2 := comparison_determinantCocycle_eq_wedge hU tor hJ x
    have e1 := IsBoundaryWedgeClass.uniq (derivationDomain_ro n x) hx h2
    have e2 := (hI d).1 _ e1.symm
    have e3 : Φ ((p : IntegralBaseChange ι R) • (ToricTowerModPow.sm ι T n).cont.cl d (determinantCocycle₂ ι T n (rr T x))) = 0 :=
      (congrArg Φ e2).trans (map_zero _)
    rw [map_smul, hΦ, e0] at e3
    have e4 : (p : IntegralBaseChange ι R) • algebraMap _ (ToricTowerModPow ι T n) ((d.factorial : IntegralBaseChange ι R) * rr T x) ∈
        (⨆ j, LinearMap.range ((ToricTowerModPow.sm ι T n).D j) : Submodule (IntegralBaseChange ι R) (ToricTowerModPow ι T n)) :=
      (Submodule.Quotient.mk_eq_zero _).1 e3
    have k : (p : IntegralBaseChange ι R) • algebraMap _ (ToricTowerModPow ι T n) ((d.factorial : IntegralBaseChange ι R) * rr T x) =
        algebraMap _ _ ((p : IntegralBaseChange ι R) * ((d.factorial : IntegralBaseChange ι R) * rr T x)) := by
      rw [Algebra.smul_def, ← map_mul]
    obtain ⟨s, hs⟩ := top_inj b hb n _ (k ▸ e4)
    refine ⟨(p : IntegralBaseChange ι R) * (a₀ * s * β' ^ d * u' + b₀ * ((p : IntegralBaseChange ι R) ^ (d + v + 1) * x)), ?_⟩
    linear_combination (-((p : IntegralBaseChange ι R) * ((p : IntegralBaseChange ι R) ^ (d + v + 1) * x))) * hab +
      ((p : IntegralBaseChange ι R) * a₀ * (β' ^ d * u')) * hs +
      (-((p : IntegralBaseChange ι R) ^ 2 * a₀ * (β' ^ d * u') *
        (x * IntegralBaseChange.o ι R (beta (ε₀ p)) ^ d * ∏ i, IntegralBaseChange.r ι (T i)))) * hd +
      (-((p : IntegralBaseChange ι R) ^ (2 + v) * a₀ * m * x * u' * ∏ i, IntegralBaseChange.r ι (T i))) * h1 +
      (-((p : IntegralBaseChange ι R) ^ (2 + v) * a₀ * m * x * (p : IntegralBaseChange ι R) ^ d)) * hu'
end

end PerfectRingCohomology.K
end
