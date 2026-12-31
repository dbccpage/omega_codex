import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand.Rank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.BasicTestFiniteness.DevissageHomological
open CategoryTheory

section FinRk
variable {R : Type} [CommRing R] {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

def FinRk (r : ℕ) (F : M →ₗ[R] N) : Prop :=
  ∃ (s : Fin r → M →ₗ[R] R) (t : Fin r → N), F = ∑ k, (s k).smulRight (t k)

theorem FinRk.zero (r : ℕ) : FinRk r (0 : M →ₗ[R] N) :=
  ⟨0, 0, by ext; simp⟩

theorem FinRk.add {r r' : ℕ} {F G : M →ₗ[R] N} (hF : FinRk r F) (hG : FinRk r' G) : FinRk (r + r') (F + G) := by
  obtain ⟨s, t, rfl⟩ := hF
  obtain ⟨s', t', rfl⟩ := hG
  exact ⟨Fin.append s s', Fin.append t t', by rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩

theorem FinRk.mono {r r' : ℕ} {F : M →ₗ[R] N} (hF : FinRk r F) (le : r ≤ r') : FinRk r' F := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  simpa using hF.add (FinRk.zero (M := M) (N := N) (R := R) k)

theorem FinRk.comp_left {r : ℕ} {F : M →ₗ[R] N} (hF : FinRk r F) (G : N →ₗ[R] P) : FinRk r (G ∘ₗ F) := by
  obtain ⟨s, t, rfl⟩ := hF
  exact ⟨s, fun k => G (t k), by ext; simp⟩

theorem FinRk.comp_right {r : ℕ} {F : N →ₗ[R] P} (hF : FinRk r F) (G : M →ₗ[R] N) : FinRk r (F ∘ₗ G) := by
  obtain ⟨s, t, rfl⟩ := hF
  exact ⟨fun k => s k ∘ₗ G, t, by ext; simp⟩

theorem FinRk.smul {r : ℕ} {F : M →ₗ[R] N} (hF : FinRk r F) (c : R) : FinRk r (c • F) := by
  obtain ⟨s, t, rfl⟩ := hF
  exact ⟨fun k => c • s k, t, by ext; simp [Finset.smul_sum, smul_smul]⟩

theorem FinRk.neg {r : ℕ} {F : M →ₗ[R] N} (hF : FinRk r F) : FinRk r (-F) := by
  simpa using hF.smul (-1)

theorem FinRk.sub {r r' : ℕ} {F G : M →ₗ[R] N} (hF : FinRk r F) (hG : FinRk r' G) : FinRk (r + r') (F - G) := by
  simpa [sub_eq_add_neg] using hF.add hG.neg

theorem FinRk.of_fintype {ι : Type} [Fintype ι] (s : ι → M →ₗ[R] R) (t : ι → N) :
    FinRk (Fintype.card ι) (∑ i, (s i).smulRight (t i)) :=
  ⟨fun k => s ((Fintype.equivFin ι).symm k), fun k => t ((Fintype.equivFin ι).symm k),
    (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => (s i).smulRight (t i)).symm⟩

end FinRk

section Pow

theorem exists_sub_one_pow (p e : ℕ) [hp : Fact p.Prime] :
    ∃ P : Polynomial ℤ, (Polynomial.X - 1) ^ (p ^ (e + 1)) = Polynomial.X ^ (p ^ (e + 1)) - 1 + Polynomial.C (p : ℤ) * P := by
  have hm : (Polynomial.X - 1 : Polynomial ℤ) ^ (p ^ (e + 1)) - (Polynomial.X ^ (p ^ (e + 1)) - 1) ∈
      RingHom.ker (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
    rw [RingHom.mem_ker]
    simp only [map_sub, map_pow, Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_one]
    rw [sub_pow_char_pow, one_pow, sub_self]
  rw [Polynomial.ker_mapRingHom, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton'] at hm
  obtain ⟨P, hP⟩ := hm
  exact ⟨P, by rw [mul_comm, hP]; ring⟩

theorem exists_sub_one_pow_eq {B : Type} [CommRing B] (p e : ℕ) [Fact p.Prime] {y : B} (hy : y ^ (p ^ (e + 1)) = 1) :
    ∃ w : B, (y - 1) ^ (p ^ (e + 1)) = (p : B) * w := by
  obtain ⟨P, hP⟩ := exists_sub_one_pow p e
  refine ⟨Polynomial.aeval y P, ?_⟩
  have := congrArg (Polynomial.aeval y) hP
  simp only [map_pow, map_sub, map_add, map_mul, Polynomial.aeval_X, map_one, map_natCast] at this
  rw [this, hy, sub_self, zero_add]

variable {R A : Type} [CommRing R] [AddCommGroup A] [Fintype A]

theorem exists_prod_eq (p e : ℕ) [Fact p.Prime] (hA : ∀ a : A, (p ^ (e + 1)) • a = 0) {L : ℕ}
    (hL : Fintype.card A * (p ^ (e + 1) - 1) < L) (f : Fin L → A) :
    ∃ z : AddMonoidAlgebra R A, ∏ l, (AddMonoidAlgebra.single (f l) (1 : R) - 1) = (p : AddMonoidAlgebra R A) * z := by
  classical
  set g : A → AddMonoidAlgebra R A := fun a => AddMonoidAlgebra.single a (1 : R) - 1
  obtain ⟨a₀, h₀⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (by simpa using hL)
  have e₁ : ∏ l, g (f l) = ∏ a, g a ^ (Finset.univ.filter fun l => f l = a).card := by
    rw [← Finset.prod_fiberwise Finset.univ f (fun l => g (f l))]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Finset.prod_congr rfl (fun l hl => by rw [(Finset.mem_filter.1 hl).2]), Finset.prod_const]
  obtain ⟨w, hw⟩ := exists_sub_one_pow_eq (B := AddMonoidAlgebra R A) p e (y := AddMonoidAlgebra.single a₀ 1)
    (by rw [AddMonoidAlgebra.single_pow, hA, one_pow]; rfl)
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show p ^ (e + 1) ≤ (Finset.univ.filter fun l => f l = a₀).card by omega)
  refine ⟨w * g a₀ ^ c * ∏ a ∈ Finset.univ.erase a₀, g a ^ (Finset.univ.filter fun l => f l = a).card, ?_⟩
  show ∏ l, g (f l) = _
  rw [e₁, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀), hc, pow_add, hw]
  ring

end Pow

section Cx
variable {R R' : Type} [CommRing R] [CommRing R'] (x : R →+* R')

abbrev Ker (M : Type) [AddCommGroup M] [Module R M] : Submodule R (Module.End R M) := RingHom.ker x • ⊤

variable {x}

theorem Ker.mul_left {M : Type} [AddCommGroup M] [Module R M] {F : Module.End R M} (h : F ∈ Ker x M) (G : Module.End R M) :
    G * F ∈ Ker x M :=
  ArtinAllFields.OperatorCalculus.OperatorSummand.mem_of h (LinearMap.mulLeft R G) rfl

theorem Ker.mul_right {M : Type} [AddCommGroup M] [Module R M] {F : Module.End R M} (h : F ∈ Ker x M) (G : Module.End R M) :
    F * G ∈ Ker x M :=
  ArtinAllFields.OperatorCalculus.OperatorSummand.mem_of h (LinearMap.mulRight R G) rfl

theorem Ker.smul_mem {M : Type} [AddCommGroup M] [Module R M] {c : R} (hc : x c = 0) (F : Module.End R M) : c • F ∈ Ker x M :=
  Submodule.smul_mem_smul (RingHom.mem_ker.2 hc) Submodule.mem_top

variable (x) in
def IsNullHomotopicUpToRank (Y : ArtinAllFields.OperatorCalculus.Cx R) (i : ℤ) (r : ℕ) (F : Module.End R (Y.X i)) : Prop :=
  ∃ (a : Y.X i →ₗ[R] Y.X (i - 1)) (b : Y.X (i + 1) →ₗ[R] Y.X i) (G : Module.End R (Y.X i)), FinRk r G ∧
    F - (Y.d (i - 1) i).hom ∘ₗ a - b ∘ₗ (Y.d i (i + 1)).hom - G ∈ Ker x (Y.X i)

variable {Y : ArtinAllFields.OperatorCalculus.Cx R} {i : ℤ}

theorem IsNullHomotopicUpToRank.add {r r' : ℕ} {F F' : Module.End R (Y.X i)} (h : IsNullHomotopicUpToRank x Y i r F) (h' : IsNullHomotopicUpToRank x Y i r' F') :
    IsNullHomotopicUpToRank x Y i (r + r') (F + F') := by
  obtain ⟨a, b, G, hG, e⟩ := h
  obtain ⟨a', b', G', hG', e'⟩ := h'
  refine ⟨a + a', b + b', G + G', hG.add hG', ?_⟩
  convert add_mem e e' using 1
  simp only [LinearMap.comp_add, LinearMap.add_comp]
  abel

theorem IsNullHomotopicUpToRank.smul {r : ℕ} {F : Module.End R (Y.X i)} (h : IsNullHomotopicUpToRank x Y i r F) (c : R) : IsNullHomotopicUpToRank x Y i r (c • F) := by
  obtain ⟨a, b, G, hG, e⟩ := h
  refine ⟨c • a, c • b, c • G, hG.smul c, ?_⟩
  convert Submodule.smul_mem _ c e using 1
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_sub]

theorem IsNullHomotopicUpToRank.mono {r r' : ℕ} {F : Module.End R (Y.X i)} (h : IsNullHomotopicUpToRank x Y i r F) (le : r ≤ r') : IsNullHomotopicUpToRank x Y i r' F := by
  obtain ⟨a, b, G, hG, e⟩ := h
  exact ⟨a, b, G, hG.mono le, e⟩

theorem IsNullHomotopicUpToRank.of_ker {F : Module.End R (Y.X i)} (h : F ∈ Ker x (Y.X i)) : IsNullHomotopicUpToRank x Y i 0 F :=
  ⟨0, 0, 0, FinRk.zero 0, by simpa using h⟩

theorem IsNullHomotopicUpToRank.sum {r : ℕ} (L : ℕ) {F : ℕ → Module.End R (Y.X i)} (h : ∀ k < L, IsNullHomotopicUpToRank x Y i r (F k)) :
    IsNullHomotopicUpToRank x Y i (L * r) (∑ k ∈ Finset.range L, F k) := by
  induction L with
  | zero => simpa using IsNullHomotopicUpToRank.of_ker (x := x) (Y := Y) (i := i) (Submodule.zero_mem _)
  | succ L ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul]
    exact (ih fun k hk => h k (by omega)).add (h L (by omega))

theorem rankAt_of_negligible {r : ℕ} {f : End Y} {h : R} (hu : IsUnit (x h)) (hN : IsNullHomotopicUpToRank x Y i r ((h • f).f i).hom) :
    ArtinAllFields.OperatorCalculus.RankAt x f i r := by
  obtain ⟨a, b, G, ⟨s, t, rfl⟩, e⟩ := hN
  refine ArtinAllFields.OperatorCalculus.OperatorSummand.rankAt_iff_triv.2 ⟨h, hu, s, t, a, b, ?_⟩
  convert e using 1
  change ((h • f).f i).hom - _ - _ - _ = _
  abel

theorem exists_negligible_of_rankAt {r : ℕ} {f : End Y} (hf : ArtinAllFields.OperatorCalculus.RankAt x f i r) :
    ∃ h : R, IsUnit (x h) ∧ IsNullHomotopicUpToRank x Y i r ((h • f).f i).hom := by
  obtain ⟨h, hu, s, t, a, b, e⟩ := ArtinAllFields.OperatorCalculus.OperatorSummand.rankAt_iff_triv.1 hf
  refine ⟨h, hu, a, b, _, ⟨s, t, rfl⟩, ?_⟩
  convert e using 1
  change _ = ((h • f).f i).hom - _ - _ - _
  abel

theorem rankAt_mono {r r' : ℕ} {f : End Y} (hf : ArtinAllFields.OperatorCalculus.RankAt x f i r) (le : r ≤ r') : ArtinAllFields.OperatorCalculus.RankAt x f i r' := by
  obtain ⟨h, u, hN⟩ := exists_negligible_of_rankAt hf
  exact rankAt_of_negligible u (hN.mono le)

theorem rankAt_smul {r : ℕ} {f : End Y} (hf : ArtinAllFields.OperatorCalculus.RankAt x f i r) (c : R) : ArtinAllFields.OperatorCalculus.RankAt x (c • f) i r := by
  obtain ⟨h, u, hN⟩ := exists_negligible_of_rankAt hf
  refine rankAt_of_negligible u ?_
  have e : ((h • (c • f)).f i).hom = c • ((h • f).f i).hom := by
    rw [smul_comm h c]
    rfl
  rw [e]
  exact hN.smul c

theorem comm_hom {Y' : ArtinAllFields.OperatorCalculus.Cx R} (f : Y ⟶ Y') (j k : ℤ) :
    (f.f k).hom ∘ₗ (Y.d j k).hom = (Y'.d j k).hom ∘ₗ (f.f j).hom :=
  LinearMap.ext fun y => congr(($(f.comm j k)).hom y).symm

theorem d_hom_comp_d_hom (j k l : ℤ) : (Y.d k l).hom ∘ₗ (Y.d j k).hom = 0 :=
  LinearMap.ext fun y => congr(($(Y.d_comp_d j k l)).hom y)

end Cx

section Lift
variable {R R' : Type} [CommRing R] [CommRing R'] {x : R →+* R'}
  {Y Yb : ArtinAllFields.OperatorCalculus.Cx R} {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  (θ : ∀ j, (A → Yb.X j) ≃ₗ[R] Y.X j)

def lift {j k : ℤ} (m : Yb.X j →ₗ[R] Yb.X k) : Y.X j →ₗ[R] Y.X k :=
  (θ k).toLinearMap ∘ₗ LinearMap.compLeft m A ∘ₗ (θ j).symm.toLinearMap

theorem lift_apply {j k : ℤ} (m : Yb.X j →ₗ[R] Yb.X k) (φ : A → Yb.X j) : lift θ m (θ j φ) = θ k fun a => m (φ a) := by
  simp only [lift, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_apply_apply,
    LinearMap.compLeft_apply]
  rfl

def liftLinearMap (j k : ℤ) : (Yb.X j →ₗ[R] Yb.X k) →ₗ[R] (Y.X j →ₗ[R] Y.X k) where
  toFun := lift θ
  map_add' m m' := LinearMap.ext fun y => by
    obtain ⟨φ, rfl⟩ := (θ j).surjective y
    rw [LinearMap.add_apply, lift_apply, lift_apply, lift_apply, ← map_add]
    rfl
  map_smul' c m := LinearMap.ext fun y => by
    obtain ⟨φ, rfl⟩ := (θ j).surjective y
    rw [LinearMap.smul_apply, lift_apply, lift_apply, RingHom.id_apply, ← map_smul]
    rfl

theorem liftLinearMap_apply {j k : ℤ} (m : Yb.X j →ₗ[R] Yb.X k) : liftLinearMap θ j k m = lift θ m := rfl

theorem lift_finRk {j k : ℤ} {r : ℕ} {m : Yb.X j →ₗ[R] Yb.X k} (h : FinRk r m) : FinRk (Fintype.card A * r) (lift θ m) := by
  obtain ⟨s, t, rfl⟩ := h
  have e : lift θ (∑ l, (s l).smulRight (t l)) = ∑ q : A × Fin r,
      ((s q.2) ∘ₗ LinearMap.proj q.1 ∘ₗ (θ j).symm.toLinearMap).smulRight (θ k (Pi.single q.1 (t q.2))) := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨φ, rfl⟩ := (θ j).surjective y
    rw [lift_apply, LinearMap.sum_apply, Fintype.sum_prod_type]
    have : (fun a => (∑ l, (s l).smulRight (t l)) (φ a)) = ∑ a, ∑ l, (s l (φ a)) • Pi.single a (t l) := by
      funext b
      simp [Finset.sum_apply, Pi.single_apply, Finset.smul_sum]
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp
  rw [e]
  simpa [Fintype.card_prod] using FinRk.of_fintype (R := R)
    (fun q : A × Fin r => (s q.2) ∘ₗ LinearMap.proj q.1 ∘ₗ (θ j).symm.toLinearMap) fun q => θ k (Pi.single q.1 (t q.2))

theorem lift_mem_ker {j : ℤ} {P : Module.End R (Yb.X j)} (h : P ∈ Ker x (Yb.X j)) : lift θ P ∈ Ker x (Y.X j) :=
  ArtinAllFields.OperatorCalculus.OperatorSummand.mem_of h (liftLinearMap θ j j) rfl

variable (T : A → (Y ⟶ Y)) (ε : Y ⟶ Yb)
  (h1 : ∀ j (φ : A → Yb.X j), (ε.f j).hom (θ j φ) = ∑ a, φ a)
  (h2 : ∀ j c (φ : A → Yb.X j), ((T c).f j).hom (θ j φ) = θ j fun a => φ (a + c))

include h1 in
theorem eps_lift {j k : ℤ} (m : Yb.X j →ₗ[R] Yb.X k) (y : Y.X j) : (ε.f k).hom (lift θ m y) = m ((ε.f j).hom y) := by
  obtain ⟨φ, rfl⟩ := (θ j).surjective y
  rw [lift_apply, h1, h1, map_sum]

include h2 in
theorem T_lift {j k : ℤ} (c : A) (m : Yb.X j →ₗ[R] Yb.X k) (y : Y.X j) :
    ((T c).f k).hom (lift θ m y) = lift θ m (((T c).f j).hom y) := by
  obtain ⟨φ, rfl⟩ := (θ j).surjective y
  rw [lift_apply, h2, h2, lift_apply]

include h2 in
theorem T_zero (j : ℤ) (y : Y.X j) : ((T 0).f j).hom y = y := by
  obtain ⟨φ, rfl⟩ := (θ j).surjective y
  rw [h2]
  simp

include h2 in
theorem T_add (j : ℤ) (a b : A) (y : Y.X j) : ((T (a + b)).f j).hom y = ((T a).f j).hom (((T b).f j).hom y) := by
  obtain ⟨φ, rfl⟩ := (θ j).surjective y
  rw [h2, h2, h2]
  congr 1
  funext c
  congr 1
  abel

include h2 in
theorem theta_single (j : ℤ) (a : A) (w : Yb.X j) : θ j (Pi.single a w) = ((T (-a)).f j).hom (θ j (Pi.single 0 w)) := by
  rw [h2]
  congr 1
  funext b
  simp only [Pi.single_apply, add_neg_eq_zero]

def coef (i : ℤ) (F : Module.End R (Y.X i)) (a : A) : Module.End R (Yb.X i) :=
  LinearMap.proj a ∘ₗ (θ i).symm.toLinearMap ∘ₗ F ∘ₗ (θ i).toLinearMap ∘ₗ LinearMap.single R (fun _ : A => Yb.X i) 0

theorem coef_apply (i : ℤ) (F : Module.End R (Y.X i)) (a : A) (w : Yb.X i) :
    coef θ i F a w = (θ i).symm (F (θ i (Pi.single 0 w))) a := rfl

include h2 in
theorem decomp (i : ℤ) (F : Module.End R (Y.X i)) (hF : ∀ c y, ((T c).f i).hom (F y) = F (((T c).f i).hom y)) :
    F = ∑ a, ((T (-a)).f i).hom ∘ₗ lift θ (coef θ i F a) := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨φ, rfl⟩ := (θ i).surjective y
  have hc (w : Yb.X i) : F (θ i (Pi.single 0 w)) = θ i fun b => coef θ i F b w := by
    rw [← (θ i).apply_symm_apply (F _)]
    rfl
  have lhs : F (θ i φ) = θ i (∑ c, fun b => coef θ i F (b + -c) (φ c)) := by
    conv_lhs => rw [← Finset.univ_sum_single φ]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [theta_single θ T h2, ← hF, hc, h2]
  rw [lhs, LinearMap.sum_apply]
  simp only [LinearMap.comp_apply, lift_apply, h2]
  rw [← map_sum]
  congr 1
  funext b
  simp only [Finset.sum_apply]
  refine Fintype.sum_equiv (Equiv.subLeft b) _ _ fun c => ?_
  simp only [Equiv.subLeft_apply]
  rw [show b + -(b - c) = c by abel, sub_eq_add_neg]

include h1 h2 in
theorem decomp' (i : ℤ) (F : Module.End R (Y.X i)) (hF : ∀ c y, ((T c).f i).hom (F y) = F (((T c).f i).hom y))
    (P : Module.End R (Yb.X i)) (hε : ∀ y, (ε.f i).hom (F y) = P ((ε.f i).hom y)) :
    F = lift θ P + ∑ a, (((T (-a)).f i).hom - LinearMap.id) ∘ₗ lift θ (coef θ i (F - lift θ P) a) := by
  set F₀ := F - lift θ P
  have hF₀ : ∀ c y, ((T c).f i).hom (F₀ y) = F₀ (((T c).f i).hom y) := fun c y => by
    simp only [F₀, LinearMap.sub_apply, map_sub, hF, T_lift θ T h2]
  have hs : ∑ a, coef θ i F₀ a = 0 := by
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    simp only [coef_apply]
    rw [← h1, LinearEquiv.apply_symm_apply]
    simp only [F₀, LinearMap.sub_apply, map_sub, hε, eps_lift θ ε h1, sub_self]
  have e2 : ∑ a, lift θ (coef θ i F₀ a) = 0 := by
    show ∑ a, liftLinearMap θ i i (coef θ i F₀ a) = 0
    rw [← map_sum, hs, map_zero]
  have key : F₀ = ∑ a, (((T (-a)).f i).hom - LinearMap.id) ∘ₗ lift θ (coef θ i F₀ a) := by
    calc F₀ = ∑ a, ((T (-a)).f i).hom ∘ₗ lift θ (coef θ i F₀ a) := decomp θ T h2 i F₀ hF₀
      _ = ∑ a, ((T (-a)).f i).hom ∘ₗ lift θ (coef θ i F₀ a) - ∑ a, lift θ (coef θ i F₀ a) := by rw [e2, sub_zero]
      _ = _ := by simp only [LinearMap.sub_comp, LinearMap.id_comp, Finset.sum_sub_distrib]
  have e3 : F = lift θ P + F₀ := by simp only [F₀, add_sub_cancel]
  rw [e3]
  congr 1

end Lift

section Main
variable {R R' : Type} [CommRing R] [CommRing R'] {x : R →+* R'}
  {Y Yb : ArtinAllFields.OperatorCalculus.Cx R} {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  (θ : ∀ j, (A → Yb.X j) ≃ₗ[R] Y.X j) (T : A → (Y ⟶ Y)) (ε : Y ⟶ Yb)
  (h1 : ∀ j (φ : A → Yb.X j), (ε.f j).hom (θ j φ) = ∑ a, φ a)
  (h2 : ∀ j c (φ : A → Yb.X j), ((T c).f j).hom (θ j φ) = θ j fun a => φ (a + c))

omit [CommRing R'] in
theorem smul_id_hom (Z : ArtinAllFields.OperatorCalculus.Cx R) (h d : R) (j : ℤ) :
    ((h • (d • 𝟙 Z) : Z ⟶ Z).f j).hom = (h * d) • (LinearMap.id : Module.End R (Z.X j)) := by
  ext y
  simp [mul_smul]

include h2 in
noncomputable def gam (i : ℤ) : AddMonoidAlgebra R A →ₐ[R] Module.End R (Y.X i) :=
  AddMonoidAlgebra.lift R (Module.End R (Y.X i)) A
    { toFun := fun a => ((T a.toAdd).f i).hom
      map_one' := LinearMap.ext fun y => T_zero θ T h2 i y
      map_mul' := fun a b => LinearMap.ext fun y => T_add θ T h2 i a.toAdd b.toAdd y }

theorem gam_single (i : ℤ) (a : A) : gam θ T h2 i (AddMonoidAlgebra.single a 1) = ((T a).f i).hom := by
  simp [gam]

theorem gam_commute (i : ℤ) {U : Module.End R (Y.X i)} (hU : ∀ c y, ((T c).f i).hom (U y) = U (((T c).f i).hom y))
    (z : AddMonoidAlgebra R A) : gam θ T h2 i z * U = U * gam θ T h2 i z := by
  have : Commute (gam θ T h2 i z) U := by
    rw [gam, AddMonoidAlgebra.lift_apply]
    refine Commute.sum_left _ _ _ fun a _ => Commute.smul_left ?_ _
    exact LinearMap.ext fun y => hU a y
  exact this.eq


include h1 h2 in
theorem main (p e : ℕ) [Fact p.Prime] (hp : x p = 0) (hA : ∀ a : A, (p ^ (e + 1)) • a = 0) {L : ℕ}
    (hL : Fintype.card A * (p ^ (e + 1) - 1) < L) (d : R) (i : ℤ) {r r' : ℕ}
    (hr : ArtinAllFields.OperatorCalculus.RankAt x (d • 𝟙 Yb) i r) (hr' : ArtinAllFields.OperatorCalculus.RankAt x (d • 𝟙 Yb) (i + 1) r') :
    ArtinAllFields.OperatorCalculus.RankAt x (d ^ L • 𝟙 Y) i
      (L * (Fintype.card A * r + 3 ^ L * (Fintype.card A * r + Fintype.card A * r'))) := by
  obtain ⟨h₁, u₁, n₁⟩ := exists_negligible_of_rankAt hr
  obtain ⟨h₂, u₂, n₂⟩ := exists_negligible_of_rankAt hr'
  rw [smul_id_hom] at n₁ n₂
  set c := h₁ * h₂ with hc
  have m₁ : IsNullHomotopicUpToRank x Yb i r ((c * d) • LinearMap.id) := by
    have := n₁.smul h₂
    rwa [smul_smul, show h₂ * (h₁ * d) = c * d by rw [hc]; ring] at this
  have m₂ : IsNullHomotopicUpToRank x Yb (i + 1) r' ((c * d) • LinearMap.id) := by
    have := n₂.smul h₁
    rwa [smul_smul, show h₁ * (h₂ * d) = c * d by rw [hc]; ring] at this
  obtain ⟨a₁, b₁, G₁, hG₁, P₁m⟩ := m₁
  obtain ⟨a₂, b₂, G₂, hG₂, -⟩ := m₂
  set K := Fintype.card A * r + Fintype.card A * r' with hK
  set P₁ : Module.End R (Yb.X i) :=
    (c * d) • LinearMap.id - (Yb.d (i - 1) i).hom ∘ₗ a₁ - b₁ ∘ₗ (Yb.d i (i + 1)).hom - G₁ with hP₁
  set D := (Y.d i (i + 1)).hom with hD
  set N : Module.End R (Y.X i) := (Y.d (i - 1) i).hom ∘ₗ lift θ a₁ + lift θ b₁ ∘ₗ D + lift θ G₁ with hN
  set Z : Module.End R (Y.X i) := (c * d) • LinearMap.id - N with hZ
  set Z' : Module.End R (Y.X (i + 1)) := (c * d) • LinearMap.id - ((Y.d (i + 1 - 1) (i + 1)).hom ∘ₗ lift θ a₂ +
    lift θ b₂ ∘ₗ (Y.d (i + 1) (i + 1 + 1)).hom + lift θ G₂) with hZ'
  set J : Module.End R (Y.X (i + 1)) := (Y.d (i + 1 - 1) (i + 1)).hom ∘ₗ lift θ a₂ - D ∘ₗ lift θ b₁ with hJ
  have dd1 (y : Y.X (i - 1)) : D ((Y.d (i - 1) i).hom y) = 0 := LinearMap.congr_fun (d_hom_comp_d_hom (Y := Y) (i - 1) i (i + 1)) y
  have dd2 (y : Y.X i) : (Y.d (i + 1) (i + 1 + 1)).hom (D y) = 0 :=
    LinearMap.congr_fun (d_hom_comp_d_hom (Y := Y) i (i + 1) (i + 1 + 1)) y
  have hDZ (y : Y.X i) : D (Z y) = Z' (D y) + J (D y) + lift θ G₂ (D y) - D (lift θ G₁ y) := by
    simp only [hZ, hZ', hJ, hN, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_add, map_smul, dd1, dd2, map_zero]
    abel
  have recD : ∀ (m : ℕ) (β : Y.X (i + 1) →ₗ[R] Y.X i), ∃ γ : Y.X (i + 1) →ₗ[R] Y.X i,
      FinRk (3 ^ m * K) (β ∘ₗ D ∘ₗ Z ^ m - γ ∘ₗ D) := by
    intro m
    induction m with
    | zero =>
      intro β
      refine ⟨β, ?_⟩
      have e0 : β ∘ₗ D ∘ₗ Z ^ 0 - β ∘ₗ D = 0 := LinearMap.ext fun y => by simp
      rw [e0]
      exact FinRk.zero _
    | succ m ih =>
      intro β
      obtain ⟨γ₁, hγ₁⟩ := ih (β ∘ₗ Z')
      obtain ⟨γ₂, hγ₂⟩ := ih (β ∘ₗ J)
      refine ⟨γ₁ + γ₂, ?_⟩
      have e : β ∘ₗ D ∘ₗ Z ^ (m + 1) - (γ₁ + γ₂) ∘ₗ D = ((β ∘ₗ Z') ∘ₗ D ∘ₗ Z ^ m - γ₁ ∘ₗ D) +
          ((β ∘ₗ J) ∘ₗ D ∘ₗ Z ^ m - γ₂ ∘ₗ D) + ((β ∘ₗ lift θ G₂ ∘ₗ D) ∘ₗ Z ^ m - (β ∘ₗ D ∘ₗ lift θ G₁) ∘ₗ Z ^ m) := by
        refine LinearMap.ext fun y => ?_
        simp only [pow_succ', Module.End.mul_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
          hDZ, map_add, map_sub]
        abel
      rw [e]
      have f₂ := (((lift_finRk θ hG₂).comp_right D).comp_left β).comp_right (Z ^ m)
      have f₁ := (((lift_finRk θ hG₁).comp_left D).comp_left β).comp_right (Z ^ m)
      refine ((hγ₁.add hγ₂).add (f₂.sub f₁)).mono ?_
      have : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]
      nlinarith
  have term : ∀ m ≤ L, IsNullHomotopicUpToRank x Y i (Fintype.card A * r + 3 ^ L * K) (N * Z ^ m) := by
    intro m hm
    obtain ⟨γ, hγ⟩ := recD m (lift θ b₁)
    refine ⟨lift θ a₁ ∘ₗ Z ^ m, γ, (lift θ b₁ ∘ₗ D ∘ₗ Z ^ m - γ ∘ₗ D) + lift θ G₁ ∘ₗ Z ^ m, ?_, ?_⟩
    · refine (hγ.add ((lift_finRk θ hG₁).comp_right _)).mono ?_
      have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) hm
      nlinarith
    · convert Submodule.zero_mem (Ker x (Y.X i)) using 1
      refine LinearMap.ext fun y => ?_
      simp only [hN, Module.End.mul_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.zero_apply]
      abel
  have Tc (c' : A) (j k : ℤ) (y : Y.X j) : ((T c').f k).hom ((Y.d j k).hom y) = (Y.d j k).hom (((T c').f j).hom y) :=
    LinearMap.congr_fun (comm_hom (T c') j k) y
  have Ec (j k : ℤ) (y : Y.X j) : (ε.f k).hom ((Y.d j k).hom y) = (Yb.d j k).hom ((ε.f j).hom y) :=
    LinearMap.congr_fun (comm_hom ε j k) y
  have hTZ : ∀ c' y, ((T c').f i).hom (Z y) = Z (((T c').f i).hom y) := by
    intro c' y
    simp only [hZ, hN, hD, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_add, map_smul, Tc, T_lift θ T h2]
  have hεZ : ∀ y, (ε.f i).hom (Z y) = P₁ ((ε.f i).hom y) := by
    intro y
    simp only [hZ, hN, hD, hP₁, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_add, map_smul, Ec, eps_lift θ ε h1]
    abel
  obtain ⟨U, hU, dec⟩ : ∃ U : A → Module.End R (Y.X i), (∀ a c' y, ((T c').f i).hom (U a y) = U a (((T c').f i).hom y)) ∧
      Z = lift θ P₁ + ∑ a, (((T (-a)).f i).hom - LinearMap.id) ∘ₗ U a :=
    ⟨fun a => lift θ (coef θ i (Z - lift θ P₁) a), fun a c' y => T_lift θ T h2 c' _ y, decomp' θ T ε h1 h2 i Z hTZ P₁ hεZ⟩
  have hsub (a : A) : ((T (-a)).f i).hom - LinearMap.id = gam θ T h2 i (AddMonoidAlgebra.single (-a) 1 - 1) := by
    rw [map_sub, gam_single, map_one]
    rfl
  have good : ∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (f : ι → Fin k → A) (W : ι → Module.End R (Y.X i)),
      (∀ j c' y, ((T c').f i).hom (W j y) = W j (((T c').f i).hom y)) ∧
      Z ^ k - ∑ j, gam θ T h2 i (∏ l, (AddMonoidAlgebra.single (f j l) (1 : R) - 1)) * W j ∈ Ker x (Y.X i) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Unit, inferInstance, fun _ => Fin.elim0, fun _ => 1, fun _ _ _ => rfl, ?_⟩
      simp
    | succ k ih =>
      obtain ⟨ι, _, f, W, hW, hm⟩ := ih
      refine ⟨ι × A, inferInstance, fun q => Fin.cons (-q.2) (f q.1), fun q => U q.2 * W q.1, ?_, ?_⟩
      · intro q c' y
        simp only [Module.End.mul_apply, hU, hW]
      · have hterm (j : ι) : Z * (gam θ T h2 i (∏ l, (AddMonoidAlgebra.single (f j l) (1 : R) - 1)) * W j) =
            lift θ P₁ * (gam θ T h2 i (∏ l, (AddMonoidAlgebra.single (f j l) (1 : R) - 1)) * W j) +
            ∑ a, gam θ T h2 i (∏ l : Fin (k + 1), (AddMonoidAlgebra.single ((Fin.cons (-a) (f j) : Fin (k + 1) → A) l) (1 : R) - 1)) *
              (U a * W j) := by
          conv_lhs => rw [dec]
          rw [add_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hsub, Fin.prod_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          rw [map_mul, ← Module.End.mul_eq_comp, mul_assoc, ← mul_assoc (U a), ← gam_commute θ T h2 i (hU a)]
          simp only [mul_assoc]
        have e : Z ^ (k + 1) - ∑ q : ι × A, gam θ T h2 i (∏ l, (AddMonoidAlgebra.single ((Fin.cons (-q.2) (f q.1) : Fin (k + 1) → A) l)
            (1 : R) - 1)) * (U q.2 * W q.1) =
            Z * (Z ^ k - ∑ j, gam θ T h2 i (∏ l, (AddMonoidAlgebra.single (f j l) (1 : R) - 1)) * W j) +
            ∑ j, lift θ P₁ * (gam θ T h2 i (∏ l, (AddMonoidAlgebra.single (f j l) (1 : R) - 1)) * W j) := by
          rw [pow_succ', mul_sub, Finset.mul_sum, Fintype.sum_prod_type]
          simp only [hterm, Finset.sum_add_distrib]
          abel
        rw [e]
        exact add_mem (Ker.mul_left hm Z) (Submodule.sum_mem _ fun j _ => Ker.mul_right (lift_mem_ker θ P₁m) _)
  have hZL : Z ^ L ∈ Ker x (Y.X i) := by
    obtain ⟨ι, _, f, W, -, hm⟩ := good L
    have : ∑ j, gam θ T h2 i (∏ l, (AddMonoidAlgebra.single (f j l) (1 : R) - 1)) * W j ∈ Ker x (Y.X i) := by
      refine Submodule.sum_mem _ fun j _ => Ker.mul_right ?_ _
      obtain ⟨z, hz⟩ := exists_prod_eq (R := R) p e hA hL (f j)
      rw [hz, map_mul, map_natCast]
      refine Ker.mul_right ?_ _
      have := Ker.smul_mem (M := Y.X i) hp 1
      rwa [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one] at this
    simpa using add_mem hm this
  have hXZ : (c * d) • (LinearMap.id : Module.End R (Y.X i)) - Z = N := by simp [hZ]
  have comm : Commute ((c * d) • (LinearMap.id : Module.End R (Y.X i))) Z := (Commute.one_left Z).smul_left (c * d)
  have geom := comm.mul_geom_sum₂ L
  rw [hXZ] at geom
  have hsum : IsNullHomotopicUpToRank x Y i (L * (Fintype.card A * r + 3 ^ L * K))
      (N * ∑ k ∈ Finset.range L, ((c * d) • (LinearMap.id : Module.End R (Y.X i))) ^ k * Z ^ (L - 1 - k)) := by
    rw [Finset.mul_sum]
    refine IsNullHomotopicUpToRank.sum L fun k hk => ?_
    have : N * (((c * d) • (LinearMap.id : Module.End R (Y.X i))) ^ k * Z ^ (L - 1 - k)) =
        ((c * d) ^ k) • (N * Z ^ (L - 1 - k)) := by
      rw [smul_pow, ← Module.End.one_eq_id, one_pow, smul_mul_assoc, one_mul, mul_smul_comm]
    rw [this]
    exact (term _ (by omega)).smul _
  have final := hsum.add (IsNullHomotopicUpToRank.of_ker hZL)
  rw [add_zero, geom, sub_add_cancel] at final
  refine rankAt_of_negligible (h := c ^ L) ?_ ?_
  · rw [map_pow, hc, map_mul]
    exact (u₁.mul u₂).pow L
  · rw [smul_id_hom]
    convert final using 1
    rw [smul_pow, ← Module.End.one_eq_id, one_pow, mul_pow]
    congr 1
    rw [hc]
    ring

end Main

end ArtinAllFieldsProofs.BasicTestFiniteness.DevissageHomological
