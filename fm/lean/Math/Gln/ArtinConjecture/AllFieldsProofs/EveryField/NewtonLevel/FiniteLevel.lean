import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.EndomorphismObstruction
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.UniformPrimes
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLevel.InverseLimit
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLevel.Cochains
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.ObstructionAnnihilation
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NewtonLifting
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinAllFields.Gal.Framed (IsLocallyConstantOfLevel Sm₂)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

section
variable {D : Setting p} {A : D.Cls}

structure KillingDataAtLevel (S T : A.Level) (J : Ideal R) (N : ℕ) where
  k : D.K.G → Mat n (R ⧸ lvl J N)
  m : S.1.primes → Mat n (R ⧸ lvl J N)
  η : ↥(T.1.primes \ S.1.primes) → Fin (n + 1) → R ⧸ lvl J N

structure KillingDataAtLevel.Good {S T : A.Level} {J : Ideal R} {N : ℕ} (𝔟 : Ideal R) (ρ : D.K.G → Mat n R) (κ : R)
    (f : D.K.G → D.K.G → Mat n R) (u : S.1.primes → D.K.G → Mat n R) (e : ↥(T.1.primes \ S.1.primes) → Mat n R)
    (d : KillingDataAtLevel (n := n) S T J N) : Prop where
  sm : IsLocallyConstantOfLevel T.1.set d.k
  sl : ∀ g, d.k g * red _ (ρ g⁻¹) ∈ slB n 𝔟 (lvl J N)
  bk : ∀ g, EntriesInIdealImage 𝔟 (d.k g)
  bm : ∀ v, EntriesInIdealImage 𝔟 (d.m v)
  bη : ∀ w a, d.η w a ∈ 𝔟.map (Ideal.Quotient.mk (lvl J N))
  co : ∀ g h, κ • red _ (f g h) = red _ (ρ g) * d.k h - d.k (g * h) + d.k g * red _ (ρ h)
  fr : ∀ v : S.1.primes, ∀ g ∈ Dec v.1, κ • red _ (u v g) = d.k g + (red _ (ρ g) * d.m v - d.m v * red _ (ρ g))
  ch : ∀ w, κ • red _ (e w) = d.k (tau w.1) + ∑ a, d.η w a • (red _ (ρ (frob w.1)) - 1) ^ a.1

theorem isAdm_of [CA.IsCNL R] {u : R} {𝔟 I₀ : Ideal R} {S : D.K.Lev} {P : Sol D.K n R}
    (hP : IsSolMod S (Ideal.span {u ^ 7} * 𝔟 ⊔ I₀) P) :
    IsAdm (Ideal.span {u ^ 7} * 𝔟 ⊔ I₀) 𝔟 (Ideal.span {u ^ 4} * 𝔟 ⊔ I₀) P.x := by
  have : IsLocalRing R := CA.IsCNL.isLocalRing
  refine ⟨?_, ?_, hP.mul⟩
  · rw [Ideal.sup_mul]
    refine sup_le_sup ?_ Ideal.mul_le_left
    rw [mul_assoc]
    exact (Ideal.mul_mono_right Ideal.mul_le_left).trans
      (Ideal.mul_mono_left (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow u (by norm_num))))
  · set x := P.x 1
    have hm : ∀ i k, x i k - (1 : Mat n R) i k ∈ IsLocalRing.maximalIdeal R := fun i k => by
      have := hP.res 1 i k
      rw [Matrix.sub_apply] at this
      exact (IsLocalRing.mem_maximalIdeal _).2 this
    have hmap : x.map (IsLocalRing.residue R) = 1 := by
      ext i k
      have := hm i k
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero] at this
      rw [Matrix.map_apply, this]
      by_cases h : i = k <;> simp [Matrix.one_apply, h]
    have hdet : IsUnit x.det := by
      by_contra h
      have h' : IsLocalRing.residue R x.det = 0 := (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 h)
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_one] at h'
      exact one_ne_zero h'
    have hsq : ∀ i k, (x * x - x) i k ∈ Ideal.span {u ^ 7} * 𝔟 ⊔ I₀ := fun i k => by
      have := hP.mul 1 1 i k
      rw [mul_one] at this
      rw [Matrix.sub_apply]
      simpa using neg_mem this
    have e : x - 1 = x⁻¹ * (x * x - x) := by
      rw [Matrix.mul_sub, ← mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]
    intro i k
    rw [← Matrix.sub_apply, e, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hsq j k)

omit [Fact p.Prime] in
theorem red_smul (I : Ideal R) (κ : R) (a : Mat n R) : red I (κ • a) = κ • red I a := by
  ext i k
  show Ideal.Quotient.mk I ((κ • a) i k) = (κ • a.map (Ideal.Quotient.mk I)) i k
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq]

omit [Fact p.Prime] in
theorem red_add (I : Ideal R) (a b : Mat n R) : red I (a + b) = red I a + red I b := by
  ext i k; simp [red]

omit [Fact p.Prime] in
theorem red_factor (J : Ideal R) (N : ℕ) (a : Mat n R) :
    (Ideal.Quotient.factor (lvl_anti J N.le_succ)).mapMatrix (red (lvl J (N + 1)) a) = red (lvl J N) a := by
  ext i k; simp [red]

omit [Fact p.Prime] in
theorem matrixCongruent_of_forall_reduction_eq [CA.IsCNL R] {J : Ideal R} {a b : Mat n R} (h : ∀ N, red (lvl J N) a = red (lvl J N) b) :
    MatrixCongruent J a b := fun i k => mem_of_forall_lvl fun N => by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  exact congrFun₂ (h N) i k

omit [Fact p.Prime] in
theorem exists_lift_fun [CA.IsCNL R] {𝔟 J : Ideal R} (hJ : J ≤ 𝔟) {ι : Type} (x : ∀ N, ι → R ⧸ lvl J N)
    (hx : ∀ N i, x N i ∈ 𝔟.map (Ideal.Quotient.mk (lvl J N)))
    (hc : ∀ N i, Ideal.Quotient.factor (lvl_anti J N.le_succ) (x (N + 1) i) = x N i) :
    ∃ b : ι → R, (∀ i, b i ∈ 𝔟) ∧ ∀ N i, Ideal.Quotient.mk (lvl J N) (b i) = x N i := by
  choose b hb e using fun i => exists_lift hJ (fun N => x N i) (fun N => hx N i) (fun N => hc N i)
  exact ⟨b, hb, fun N i => e i N⟩

theorem killed_of_good [CA.IsCNL R] {S T : A.Level} {𝔟 J : Ideal R} (hJ : J ≤ 𝔟) {ρ : D.K.G → Mat n R} {κ : R}
    {f : D.K.G → D.K.G → Mat n R} {u : S.1.primes → D.K.G → Mat n R} {e : ↥(T.1.primes \ S.1.primes) → Mat n R}
    (ex : ∀ N, ∃ d : KillingDataAtLevel (n := n) S T J N, d.Good 𝔟 ρ κ f u e)
    (fin : ∀ N, Finite {d : KillingDataAtLevel (n := n) S T J N // d.Good 𝔟 ρ κ f u e}) :
    KilledM S.1 T.1 𝔟 J ρ κ f u e := by
  classical
  let X : ℕ → Type := fun N => {d : KillingDataAtLevel (n := n) S T J N // d.Good 𝔟 ρ κ f u e}
  have ne : ∀ N, Nonempty (X N) := fun N => let ⟨d, hd⟩ := ex N; ⟨⟨d, hd⟩⟩
  let φ : ∀ N, R ⧸ lvl J (N + 1) →+* R ⧸ lvl J N := fun N => Ideal.Quotient.factor (lvl_anti J N.le_succ)
  have φmk : ∀ N (r : R), φ N (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r := fun N r => rfl
  have φB : ∀ N (z : R ⧸ lvl J (N + 1)), z ∈ 𝔟.map (Ideal.Quotient.mk _) → φ N z ∈ 𝔟.map (Ideal.Quotient.mk _) :=
    fun N z hz => by
      obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hz
      exact Ideal.mem_map_of_mem _ hb
  have φred : ∀ N (a : Mat n R), (φ N).mapMatrix (red _ a) = red _ a := fun N a => red_factor J N a
  have φκ : ∀ N (z : Mat n (R ⧸ lvl J (N + 1))), (φ N).mapMatrix (κ • z) = κ • (φ N).mapMatrix z := fun N z => by
    ext i k
    show φ N ((κ • z) i k) = (κ • z.map (φ N)) i k
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, Algebra.smul_def, Algebra.smul_def, map_mul,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq]
    rfl
  have φs : ∀ N (c : R ⧸ lvl J (N + 1)) (z : Mat n (R ⧸ lvl J (N + 1))),
      (φ N).mapMatrix (c • z) = φ N c • (φ N).mapMatrix z := fun N c z => by
    ext i k; simp [Matrix.smul_apply]
  let π : ∀ N, X (N + 1) → X N := fun N d => ⟨⟨fun g => (φ N).mapMatrix (d.1.k g), fun v => (φ N).mapMatrix (d.1.m v),
    fun w a => φ N (d.1.η w a)⟩, by
      obtain ⟨⟨k, m, η⟩, G⟩ := d
      refine ⟨?_, fun g => ?_, fun g i j => φB N _ (G.bk g i j), fun v i j => φB N _ (G.bm v i j),
        fun w a => φB N _ (G.bη w a), fun g h => ?_, fun v g hg => ?_, fun w => ?_⟩
      · obtain ⟨U, hU⟩ := G.sm
        exact ⟨U, fun x hx a => congrArg (φ N).mapMatrix (hU x hx a)⟩
      · have h := G.sl g
        refine ⟨fun i j => ?_, ?_⟩
        · rw [← φred, ← map_mul]; exact φB N _ (h.1 i j)
        · rw [← φred, ← map_mul, RingHom.mapMatrix_apply, Matrix.trace, ]
          simp only [Matrix.diag, Matrix.map_apply, ← map_sum]
          have : (k g * red _ (ρ g⁻¹)).trace = 0 := h.2
          rw [Matrix.trace] at this
          simp only [Matrix.diag] at this
          rw [this, map_zero]
      · have := congrArg (φ N).mapMatrix (G.co g h)
        simpa only [φκ, φred, map_add, map_sub, map_mul] using this
      · have := congrArg (φ N).mapMatrix (G.fr v g hg)
        simpa only [φκ, φred, map_add, map_sub, map_mul] using this
      · have := congrArg (φ N).mapMatrix (G.ch w)
        simpa only [φκ, φred, map_add, map_sum, φs, map_pow, map_sub, map_one] using this⟩
  obtain ⟨s, hs⟩ := exists_sections (X := X) π
  have hsk : ∀ N g, (φ N).mapMatrix ((s (N + 1)).1.k g) = (s N).1.k g := fun N g =>
    congrArg (fun d : X N => d.1.k g) (hs N)
  have hsm : ∀ N v, (φ N).mapMatrix ((s (N + 1)).1.m v) = (s N).1.m v := fun N v =>
    congrArg (fun d : X N => d.1.m v) (hs N)
  have hsη : ∀ N w a, φ N ((s (N + 1)).1.η w a) = (s N).1.η w a := fun N w a =>
    congrArg (fun d : X N => d.1.η w a) (hs N)
  obtain ⟨kk, hkb, hkk⟩ := exists_lift_fun hJ (ι := D.K.G × Fin (n + 1) × Fin (n + 1))
    (fun N x => (s N).1.k x.1 x.2.1 x.2.2) (fun N x => (s N).2.bk x.1 x.2.1 x.2.2)
    (fun N x => congrFun₂ (hsk N x.1) x.2.1 x.2.2)
  obtain ⟨mm, hmb, hmm⟩ := exists_lift_fun hJ (ι := S.1.primes × Fin (n + 1) × Fin (n + 1))
    (fun N x => (s N).1.m x.1 x.2.1 x.2.2) (fun N x => (s N).2.bm x.1 x.2.1 x.2.2)
    (fun N x => congrFun₂ (hsm N x.1) x.2.1 x.2.2)
  obtain ⟨ηη, hηb, hηη⟩ := exists_lift_fun hJ (ι := ↥(T.1.primes \ S.1.primes) × Fin (n + 1))
    (fun N x => (s N).1.η x.1 x.2) (fun N x => (s N).2.bη x.1 x.2) (fun N x => hsη N x.1 x.2)
  let k : D.K.G → Mat n R := fun g i j => kk (g, i, j)
  let M : S.1.primes → Mat n R := fun v i j => mm (v, i, j)
  have rk : ∀ N g, red (lvl J N) (k g) = (s N).1.k g := fun N g => Matrix.ext fun i j => hkk N (g, i, j)
  have rm : ∀ N v, red (lvl J N) (M v) = (s N).1.m v := fun N v => Matrix.ext fun i j => hmm N (v, i, j)
  have rη : ∀ N w a, Ideal.Quotient.mk (lvl J N) (ηη (w, a)) = (s N).1.η w a := fun N w a => hηη N (w, a)
  refine ⟨k, fun N => ?_, fun g i j => hkb (g, i, j), fun g h => matrixCongruent_of_forall_reduction_eq fun N => ?_, fun v =>
    ⟨M v, fun i j => hmb (v, i, j), fun g hg => matrixCongruent_of_forall_reduction_eq fun N => ?_⟩,
    fun w => ⟨fun a => ηη (w, a), fun a => hηb (w, a), matrixCongruent_of_forall_reduction_eq fun N => ?_⟩⟩
  · show IsLocallyConstantOfLevel T.1.set fun g => red (lvl J N) (k g)
    simp only [rk]; exact (s N).2.sm
  · rw [red_smul, (s N).2.co g h, red_add, red_sub, red_mul, red_mul, rk, rk, rk]
  · rw [red_smul, (s N).2.fr v g hg, red_add, red_sub, red_mul, red_mul, rk, rm]
  · rw [red_smul, (s N).2.ch w, red_add, rk]
    congr 1
    rw [show red (lvl J N) (∑ a, ηη (w, a) • (ρ (frob w.1) - 1) ^ a.1) =
      (Ideal.Quotient.mk (lvl J N)).mapMatrix (∑ a, ηη (w, a) • (ρ (frob w.1) - 1) ^ a.1) from rfl, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← rη N w a, show red (lvl J N) (ρ (frob w.1)) = (Ideal.Quotient.mk (lvl J N)).mapMatrix (ρ (frob w.1)) from rfl,
      ← map_one (Ideal.Quotient.mk (lvl J N)).mapMatrix, ← map_sub, ← map_pow]
    ext i j
    simp [Matrix.smul_apply]

omit [Fact p.Prime] in
theorem le_lvl (J : Ideal R) (N : ℕ) : J ≤ lvl J N := le_sup_left

omit [Fact p.Prime] in
theorem reduction_eq_of_matrixCongruent {I I' : Ideal R} (hI : I ≤ I') {a b : Mat n R} (h : MatrixCongruent I a b) : red I' a = red I' b := by
  ext i k; exact Ideal.Quotient.eq.2 (hI (h i k))

def reducedRepAtLevel {G : Type} [Group G] {I₁ 𝔟 J : Ideal R} {ρ : G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) (hI : I₁ ≤ J) (N : ℕ) :
    G →* Mat n (R ⧸ lvl J N) where
  toFun g := red _ (ρ g)
  map_one' := by rw [reduction_eq_of_matrixCongruent (hI.trans (le_lvl J N)) hρ.one, red_one]
  map_mul' g h := by rw [← red_mul]; exact reduction_eq_of_matrixCongruent (hI.trans (le_lvl J N)) (hρ.mul g h)

omit [Fact p.Prime] in
theorem rbar_apply_eq_red {G : Type} [Group G] {I₁ 𝔟 J : Ideal R} {ρ : G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) (hI : I₁ ≤ J)
    (N : ℕ) (g : G) : reducedRepAtLevel hρ hI N g = red _ (ρ g) := rfl

omit [Fact p.Prime] in
theorem mIn_of_mem_smul_top {I : Ideal R} {x : Mat n R} (h : x ∈ I • (⊤ : Submodule R (Mat n R))) : MIn I x := by
  refine Submodule.smul_induction_on h (fun r hr m _ i k => ?_) (fun a b ha hb i k => ?_)
  · rw [Matrix.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hr
  · rw [Matrix.add_apply]; exact add_mem (ha i k) (hb i k)

theorem sm_rbar_of_cont_of_inertia {I₁ 𝔟 J : Ideal R} {S : D.K.Lev} {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) (hI : I₁ ≤ J)
    (cont : IsCont R ρ) (unr : ∀ g ∈ inertiaOff D.K.G S.set, MatrixCongruent I₁ (ρ g) 1) (N : ℕ) :
    IsLocallyConstantOfLevel S.set (reducedRepAtLevel hρ hI N) := by
  refine Framed.smooth_of_trivial_on_inertiaOff (K := D.K.K) (reducedRepAtLevel hρ hI N) ?_ fun g hg => ?_
  · obtain ⟨N₀, -, -, h⟩ := cont
    filter_upwards [h N 1] with g hg
    rw [← map_one (reducedRepAtLevel hρ hI N), rbar_apply_eq_red, rbar_apply_eq_red]
    refine Matrix.ext fun i k => Ideal.Quotient.eq.2 ?_
    have := mIn_of_mem_smul_top (Submodule.smul_mono le_rfl le_top hg) i k
    exact Submodule.mem_sup_right this
  · rw [rbar_apply_eq_red, reduction_eq_of_matrixCongruent (hI.trans (le_lvl J N)) (unr g hg), red_one]

theorem isFin_adB [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)] (hp : ¬ IsUnit (p : R)) {I₁ 𝔟 J : Ideal R}
    {S : D.K.Lev} {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) (hI : I₁ ≤ J) (cont : IsCont R ρ)
    (unr : ∀ g ∈ inertiaOff D.K.G S.set, MatrixCongruent I₁ (ρ g) 1) (N : ℕ) : DiscreteCohomology.IsFin p (adB hρ N) := by
  have : IsLocalRing R := CA.IsCNL.isLocalRing
  have := finite_lvl (R := R) J N
  refine ⟨inferInstance, fun m => ?_, N, fun m => ?_⟩
  · obtain ⟨U, hU⟩ := sm_rbar_of_cont_of_inertia hρ hI cont unr N
    refine ⟨U, fun g hg => Subtype.ext ?_⟩
    have h1 : reducedRepAtLevel hρ hI N g = 1 := by simpa using hU g (.inl hg) 1
    have h2 : reducedRepAtLevel hρ hI N g⁻¹ = 1 := by simpa using hU g⁻¹ (.inl (by simpa using hg)) 1
    rw [adjointAction_apply, ← rbar_apply_eq_red hρ hI, ← rbar_apply_eq_red hρ hI, h1, h2, one_mul, mul_one]
  · apply Subtype.ext
    ext i k
    have hpm : (p : R) ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 hp
    have : ((p : R) ^ N) ∈ lvl J N := by
      rw [lvl, jac_eq]; exact Submodule.mem_sup_right (Ideal.pow_mem_pow hpm N)
    simp only [Submodule.coe_smul_of_tower, Matrix.smul_apply, Submodule.coe_zero, Matrix.zero_apply, nsmul_eq_mul]
    rw [Nat.cast_pow, ← map_natCast (Ideal.Quotient.mk (lvl J N)), ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 this,
      zero_mul]

theorem finite_good [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)] (hp : ¬ IsUnit (p : R)) {I₁ 𝔟 J : Ideal R}
    {S T : A.Level} (hST : S ≤ T) {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) (hI : I₁ ≤ J) (cont : IsCont R ρ)
    (unr : ∀ g ∈ inertiaOff D.K.G S.1.set, MatrixCongruent I₁ (ρ g) 1) {κ : R}
    {f : D.K.G → D.K.G → Mat n R} {u : S.1.primes → D.K.G → Mat n R} {e : ↥(T.1.primes \ S.1.primes) → Mat n R}
    (N : ℕ) : Finite {d : KillingDataAtLevel (n := n) S T J N // d.Good 𝔟 ρ κ f u e} := by
  classical
  rcases isEmpty_or_nonempty {d : KillingDataAtLevel (n := n) S T J N // d.Good 𝔟 ρ κ f u e} with h | ⟨⟨d₀, g₀⟩⟩
  · exact Finite.of_subsingleton
  have := finite_lvl (R := R) J N
  have hfin := Dual.finite_Z1S (isFin_adB hp hρ hI cont unr N) T.1.isLevel.toIsPrimeSet
  have rinv : ∀ g, red (lvl J N) (ρ g⁻¹) * red (lvl J N) (ρ g) = 1 := fun g => by
    rw [← rbar_apply_eq_red hρ hI, ← rbar_apply_eq_red hρ hI, ← map_mul, inv_mul_cancel, map_one]
  have rinv' : ∀ g, red (lvl J N) (ρ g) * red (lvl J N) (ρ g⁻¹) = 1 := fun g => by
    rw [← rbar_apply_eq_red hρ hI, ← rbar_apply_eq_red hρ hI, ← map_mul, mul_inv_cancel, map_one]
  have rmul : ∀ a b, red (lvl J N) (ρ (a * b)) = red (lvl J N) (ρ a) * red (lvl J N) (ρ b) := fun a b => by
    rw [← rbar_apply_eq_red hρ hI, ← rbar_apply_eq_red hρ hI, ← rbar_apply_eq_red hρ hI, map_mul]
  have r1 : red (lvl J N) (ρ 1) = 1 := by rw [← rbar_apply_eq_red hρ hI, map_one]
  have k1 : ∀ d : {d : KillingDataAtLevel (n := n) S T J N // d.Good 𝔟 ρ κ f u e}, d.1.k 1 = κ • red _ (f 1 1) := fun d => by
    have := d.2.co 1 1
    rw [r1, one_mul, mul_one, mul_one, sub_self, zero_add] at this
    exact this.symm
  have sinv : IsLocallyConstantOfLevel T.1.set fun g => red (lvl J N) (ρ g⁻¹) :=
    ((sm_rbar_of_cont_of_inertia hρ hI cont unr N).inv).mono (Set.Subset.refl _ |>.trans hST)
  let c : {d : KillingDataAtLevel (n := n) S T J N // d.Good 𝔟 ρ κ f u e} → D.K.G → slB n 𝔟 (lvl J N) := fun d g =>
    ⟨(d.1.k g - d₀.k g) * red _ (ρ g⁻¹), by rw [sub_mul]; exact sub_mem (d.2.sl g) (g₀.sl g)⟩
  have cZ : ∀ d, c d ∈ Dual.Z1S (adB hρ N) T.1.set := fun d => by
    have hsm : IsLocallyConstantOfLevel T.1.set fun g => (d.1.k g - d₀.k g) * red (lvl J N) (ρ g⁻¹) :=
      (d.2.sm.comp₂ g₀.sm fun a b => a - b).comp₂ sinv fun x y => x * y
    have δco : ∀ a b, d.1.k (a * b) - d₀.k (a * b) =
        red _ (ρ a) * (d.1.k b - d₀.k b) + (d.1.k a - d₀.k a) * red _ (ρ b) := fun a b => by
      have h1 := d.2.co a b
      have h2 := g₀.co a b
      rw [h1] at h2
      rw [mul_sub, sub_mul, ← sub_eq_zero]
      have := sub_eq_zero.2 h2
      rw [← neg_eq_zero, ← this]; abel
    refine ⟨⟨?_, fun a b _ _ => Subtype.ext ?_⟩, fun w hw g hg => Subtype.ext ?_⟩
    · obtain ⟨U, hU⟩ := hsm.smoothOn ⊤
      exact ⟨U, fun a x ha hx hxU => Subtype.ext (hU a x ha hx hxU)⟩
    · show (d.1.k (a * b) - d₀.k (a * b)) * red _ (ρ (a * b)⁻¹) =
        (d.1.k a - d₀.k a) * red _ (ρ a⁻¹) + red _ (ρ a) * ((d.1.k b - d₀.k b) * red _ (ρ b⁻¹)) * red _ (ρ a⁻¹)
      rw [δco, mul_inv_rev, rmul, add_mul]
      rw [show (d.1.k a - d₀.k a) * red (lvl J N) (ρ b) * (red (lvl J N) (ρ b⁻¹) * red (lvl J N) (ρ a⁻¹)) =
        (d.1.k a - d₀.k a) * (red (lvl J N) (ρ b) * red (lvl J N) (ρ b⁻¹)) * red (lvl J N) (ρ a⁻¹) by
          simp only [mul_assoc], rinv', mul_one]
      simp only [mul_assoc]; abel
    · have hu : g ∈ inertiaOff D.K.G T.1.set := ⟨w, hw, hg⟩
      have e1 := d.2.sm.unr hu 1
      have e2 := g₀.sm.unr hu 1
      rw [one_mul] at e1 e2
      show (d.1.k g - d₀.k g) * red _ (ρ g⁻¹) = 0
      rw [e1, e2, k1 d, show d₀.k 1 = κ • red _ (f 1 1) from k1 ⟨d₀, g₀⟩, sub_self, zero_mul]
  let Φ : {d : KillingDataAtLevel (n := n) S T J N // d.Good 𝔟 ρ κ f u e} → Dual.Z1S (adB hρ N) T.1.set ×
      (S.1.primes → Mat n (R ⧸ lvl J N)) × (↥(T.1.primes \ S.1.primes) → Fin (n + 1) → R ⧸ lvl J N) :=
    fun d => (⟨c d, cZ d⟩, d.1.m, d.1.η)
  refine Finite.of_injective Φ fun d d' h => ?_
  simp only [Φ, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨hc, hm, hη⟩ := h
  have hk : ∀ g, d.1.k g = d'.1.k g := fun g => by
    have := congrArg Subtype.val (congrFun hc g)
    have := congrArg (· * red (lvl J N) (ρ g)) this
    simp only [c, mul_assoc, rinv, mul_one, sub_left_inj] at this
    exact this
  obtain ⟨⟨k, m, η⟩, G⟩ := d
  obtain ⟨⟨k', m', η'⟩, G'⟩ := d'
  simp only at hk hm hη
  have : k = k' := funext hk
  subst this hm hη
  rfl

omit [Fact p.Prime] in
def matricesInImageIdeal (n : ℕ) (𝔟 I : Ideal R) : Submodule (R ⧸ I) (Mat n (R ⧸ I)) where
  carrier := {m | EntriesInIdealImage 𝔟 m}
  add_mem' := fun ha hb i k => by simpa using add_mem (ha i k) (hb i k)
  zero_mem' := fun i k => by simp
  smul_mem' := fun c m hm i k => by simpa using Ideal.mul_mem_left _ c (hm i k)

omit [Fact p.Prime] in
theorem unit_succ [CA.IsCNL R] (hp' : p.Prime) (hN : ¬ p ∣ n + 1) (hp : ¬ IsUnit (p : R)) :
    IsUnit ((n + 1 : ℕ) : R) := by
  have : IsLocalRing R := CA.IsCNL.isLocalRing
  by_contra h
  have h1 : ((n + 1 : ℕ) : R) ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 h
  have h2 : (p : R) ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 hp
  have cop : Nat.Coprime (n + 1) p := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp').2 hN))
  have e := Nat.gcd_eq_gcd_ab (n + 1) p
  rw [cop.gcd_eq_one] at e
  have : (1 : R) = ((n + 1 : ℕ) : R) * ((Nat.gcdA (n + 1) p : ℤ) : R) + (p : R) * ((Nat.gcdB (n + 1) p : ℤ) : R) := by
    have := congrArg (Int.cast : ℤ → R) e
    push_cast at this ⊢
    linear_combination this
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 (this ▸
    add_mem (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_right _ _ h2)))

theorem kill_C [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)] (hN : ¬ p ∣ n + 1) (hp : ¬ IsUnit (p : R)) {u : R}
    {I₁ 𝔟 J : Ideal R} {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) (hI : I₁ ≤ J)
    (hΓ : ∀ m : Mat n R, u • m ∈ Submodule.span R (ρ '' {g | (g : 𝔾 p) ∈ D.Γ})) (N a : ℕ)
    (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a)))
    (hB : Dual.IsDual (adB hρ N) ρ' AddMonoidHom.eval) (y : D.K.G → _) (hy : y ∈ DiscreteCohomology.Z1 ρ' ⊤)
    (h0 : ∀ g : D.K.G, (g : 𝔾 p) ∈ D.Γ → ∀ m : slB n 𝔟 (lvl J N),
      Mult 𝔟 _ (ρ g) (m : Mat n (R ⧸ lvl J N)) → y g m = 0) :
    (fun g => (y g).comp (DistribSMul.toAddMonoidHom _ (u ^ 3))) ∈ DiscreteCohomology.B1 ρ' ⊤ := by
  classical
  let r := reducedRepAtLevel hρ hI N
  have rapp : ∀ g, r g = red (lvl J N) (ρ g) := fun g => rfl
  obtain ⟨ν, hν⟩ : ∃ ν : R ⧸ lvl J N, ((n + 1 : ℕ) : R ⧸ lvl J N) * ν = 1 := by
    obtain ⟨w, hw⟩ := unit_succ (Fact.out : p.Prime) hN hp (R := R) (n := n)
    refine ⟨Ideal.Quotient.mk _ ↑w⁻¹, ?_⟩
    rw [← map_natCast (Ideal.Quotient.mk (lvl J N)), ← hw, ← map_mul, Units.mul_inv, map_one]
  let tv : Mat n (R ⧸ lvl J N) → Mat n (R ⧸ lvl J N) := fun x => x - (ν * x.trace) • (1 : Mat n (R ⧸ lvl J N))
  have tv_mem : ∀ x, EntriesInIdealImage 𝔟 x → tv x ∈ slB n 𝔟 (lvl J N) := fun x hx => by
    have htr : x.trace ∈ 𝔟.map (Ideal.Quotient.mk (lvl J N)) := Ideal.sum_mem _ fun i _ => hx i i
    refine ⟨fun i k => sub_mem (hx i k) ?_, ?_⟩
    · rw [Matrix.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ ν htr)
    · show (x - (ν * x.trace) • (1 : Mat n (R ⧸ lvl J N))).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      linear_combination (-(x.trace)) * hν
  have tv_id : ∀ x : Mat n (R ⧸ lvl J N), x.trace = 0 → tv x = x := fun x hx => by
    simp only [tv, hx, mul_zero, zero_smul, sub_zero]
  have rinv : ∀ g, r g⁻¹ * r g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  have rinv' : ∀ g, r g * r g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  have tv_conj : ∀ g x, tv (r g⁻¹ * x * r g) = r g⁻¹ * tv x * r g := fun g x => by
    simp only [tv, Matrix.trace_mul_cycle (r g⁻¹), rinv', one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, rinv]
  let Γ' : Subgroup D.K.G := D.Γ.comap D.K.G.subtype
  let r' : Γ' →* Mat n (R ⧸ lvl J N) := r.comp Γ'.subtype
  let BM := matricesInImageIdeal n 𝔟 (lvl J N)
  have hL : ∀ (a : Mat n (R ⧸ lvl J N)), ∀ x ∈ BM, a * x ∈ BM := fun a x hx => EntriesInIdealImage.mul_left hx a
  have hR : ∀ (a : Mat n (R ⧸ lvl J N)), ∀ x ∈ BM, x * a ∈ BM := fun a x hx => EntriesInIdealImage.mul_right hx a
  have hE : ∀ x ∈ BM, ∀ i j, x i j • (1 : Mat n (R ⧸ lvl J N)) ∈ BM := fun x hx i j k l => by
    rw [Matrix.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_right _ _ (hx i j)
  let tr0 : BM →+ slB n 𝔟 (lvl J N) := AddMonoidHom.mk' (fun x => ⟨tv x.1, tv_mem x.1 x.2⟩) fun x x' =>
    Subtype.ext (by simp only [tv, Submodule.coe_add, Matrix.trace_add, mul_add, add_smul]; abel)
  have tr0v : ∀ x : BM, ((tr0 x : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) = tv x.1 := fun x => rfl
  have dual : ∀ (g : D.K.G) (Z : slB n 𝔟 (lvl J N) →+ ZMod (p ^ a)) m,
      ρ' g Z m = pmul (p := p) ↑((eps p) ↑g) (Z (adB hρ N g⁻¹ m)) := fun g Z m => ArtinSoluble.R.ModelComparison₂.dual_apply (K := D.K.K) hB g Z m
  have dualΓ : ∀ g : D.K.G, (g : 𝔾 p) ∈ D.Γ → ∀ (Z : slB n 𝔟 (lvl J N) →+ ZMod (p ^ a)) m,
      ρ' g Z m = Z (adB hρ N g⁻¹ m) := fun g hg Z m => by
    rw [dual, show (eps p) ↑g = 1 from hg.2, Units.val_one, pmul_one hB.tors]
  have adinv : ∀ (g : D.K.G) (m : slB n 𝔟 (lvl J N)),
      ((adB hρ N g⁻¹ m : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) = r g⁻¹ * m * r g := fun g m => by
    rw [adjointAction_apply, inv_inv]; rfl
  let yt : Γ' → BM →+ ZMod (p ^ a) := fun g => (y g).comp tr0
  have hyt : ∀ (g h : Γ') (x : BM), yt (g * h) x = yt g x + yt h ⟨r' g⁻¹ * x * r' g, hR _ _ (hL _ _ x.2)⟩ := by
    intro g h x
    show y (g.1 * h.1) (tr0 x) = y g.1 (tr0 x) + y h.1 (tr0 ⟨r' g⁻¹ * x * r' g, hR _ _ (hL _ _ x.2)⟩)
    rw [hy.2 g.1 h.1 trivial trivial, AddMonoidHom.add_apply, dualΓ g.1 g.2]
    congr 2
    apply Subtype.ext
    rw [adinv, tr0v, tr0v, ← tv_conj]; rfl
  have hyt0 : ∀ (g : Γ') (c : R ⧸ lvl J N) (hc : c • (1 : Mat n (R ⧸ lvl J N)) ∈ BM),
      yt g ⟨r' g * c • (1 : Mat n (R ⧸ lvl J N)), hL _ _ hc⟩ = 0 := by
    intro g c hc
    have hc0 : c ∈ 𝔟.map (Ideal.Quotient.mk (lvl J N)) := by simpa using hc 0 0
    obtain ⟨l, hl, rfl⟩ := (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk (lvl J N))
      Ideal.Quotient.mk_surjective).1 hc0
    refine h0 g.1 g.2 _ ⟨l, hl, -(ν * (r' g * (Ideal.Quotient.mk (lvl J N) l) • (1 : Mat n (R ⧸ lvl J N))).trace), ?_⟩
    show tv (r' g * (Ideal.Quotient.mk (lvl J N) l) • (1 : Mat n (R ⧸ lvl J N))) = _
    simp only [tv, neg_smul, ← sub_eq_add_neg]
    congr 1
    rw [mul_scal]
    ext i k
    simp only [red, r', rapp, Matrix.smul_apply, smul_eq_mul, MonoidHom.comp_apply, Subgroup.coe_subtype, Matrix.map_apply,
      map_mul]
  have hs : ∀ m : Mat n (R ⧸ lvl J N), Ideal.Quotient.mk (lvl J N) u • m ∈ Submodule.span (R ⧸ lvl J N) (Set.range r') := by
    intro m
    obtain ⟨m', rfl⟩ : ∃ m', red (lvl J N) m' = m :=
      ⟨m.map Quotient.out, Matrix.ext fun _ _ => Quotient.out_eq _⟩
    have key : ∀ x ∈ Submodule.span R (ρ '' {g | (g : 𝔾 p) ∈ D.Γ}),
        red (lvl J N) x ∈ Submodule.span (R ⧸ lvl J N) (Set.range r') := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, hg, rfl⟩ := hx
        exact Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩
      | zero => simp [red]
      | add x x' _ _ h h' => rw [red_add]; exact add_mem h h'
      | smul c x _ h =>
        rw [red_smul, ← algebraMap_smul (R ⧸ lvl J N) c]; exact Submodule.smul_mem _ _ h
    have := key _ (hΓ m')
    rwa [red_smul, ← algebraMap_smul (R ⧸ lvl J N) u, Ideal.Quotient.algebraMap_eq] at this
  obtain ⟨Z, hZ⟩ := exists_on_sub hL hR hE hyt hyt0 hs
  let M := slB n 𝔟 (lvl J N)
  let incl : M →+ BM := AddMonoidHom.mk' (fun m => ⟨m.1, m.2.1⟩) fun _ _ => rfl
  let Z₁ : M →+ ZMod (p ^ a) := Z.comp incl
  let sc : R → M →+ M := fun c => DistribSMul.toAddMonoidHom M c
  have comm : ∀ (g : D.K.G) (W : M →+ ZMod (p ^ a)) (c : R) (m : M), ρ' g (W.comp (sc c)) m = ρ' g W (c • m) := by
    intro g W c m
    rw [dual, dual, map_smul]; rfl
  have tsm : ∀ (m : M) (k : ℕ), tr0 ((Ideal.Quotient.mk (lvl J N) u) ^ k • incl m) = u ^ k • m := fun m k => by
    apply Subtype.ext
    rw [tr0v]
    have htr : (((Ideal.Quotient.mk (lvl J N) u) ^ k • incl m : BM) : Mat n (R ⧸ lvl J N)).trace = 0 := by
      rw [Submodule.coe_smul, Matrix.trace_smul, show ((incl m : BM) : Mat n (R ⧸ lvl J N)) = m.1 from rfl, m.2.2,
        smul_zero]
    rw [tv_id _ htr, Submodule.coe_smul, Submodule.coe_smul_of_tower]
    ext i j
    simp [Matrix.smul_apply, Algebra.smul_def, incl]
  let y₂ : D.K.G → (M →+ ZMod (p ^ a)) := fun g => (y g).comp (sc (u ^ 2)) + (ρ' g Z₁ - Z₁)
  have A : ∀ γ : D.K.G, (γ : 𝔾 p) ∈ D.Γ → y₂ γ = 0 := fun γ hγ => by
    ext m
    have h := hZ ⟨γ, hγ⟩ (incl m)
    show y γ (u ^ 2 • m) + (ρ' γ Z₁ m - Z₁ m) = 0
    have e1 : yt ⟨γ, hγ⟩ ((Ideal.Quotient.mk (lvl J N) u) • (Ideal.Quotient.mk (lvl J N) u) • incl m) = y γ (u ^ 2 • m) := by
      show y γ (tr0 _) = _
      rw [smul_smul, ← pow_two, tsm]
    rw [e1] at h
    rw [h, dualΓ γ hγ]
    have e2 : Z₁ (adB hρ N γ⁻¹ m) = Z ⟨r' ⟨γ, hγ⟩⁻¹ * (incl m : BM).1 * r' ⟨γ, hγ⟩, hR _ _ (hL _ _ (incl m).2)⟩ :=
      congrArg Z (Subtype.ext (adinv γ m))
    rw [e2]; simp [Z₁]
  have B : ∀ g h, y₂ (g * h) = y₂ g + ρ' g (y₂ h) := fun g h => by
    ext m
    have hyg := hy.2 g h trivial trivial
    simp only [y₂, hyg, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, map_add, map_sub,
      map_mul, Module.End.mul_apply, comm, sc, DistribSMul.toAddMonoidHom_apply]
    abel
  have C : ∀ g : D.K.G, ∀ γ : D.K.G, (γ : 𝔾 p) ∈ D.Γ → ρ' γ (y₂ g) = y₂ g := fun g γ hγ => by
    have hn : ((g⁻¹ * γ * g : D.K.G) : 𝔾 p) ∈ D.Γ := by
      refine ⟨?_, ?_⟩
      · have hg : ((g⁻¹ : D.K.G) : 𝔾 p) ∈ D.F := D.K_le_F (g⁻¹).2
        have := D.galois.conj_mem _ hg _ hγ.1
        simpa using this
      · show (eps p) _ = 1
        have h1 : (eps p) (γ : 𝔾 p) = 1 := hγ.2
        simp [map_mul, h1]
    have e1 := B γ g
    have e2 := B g (g⁻¹ * γ * g)
    rw [A γ hγ, zero_add] at e1
    rw [A _ hn, map_zero, add_zero, show g * (g⁻¹ * γ * g) = γ * g by group] at e2
    rw [← e1, e2]
  refine ⟨-(Z₁.comp (sc u)), fun g _ => ?_⟩
  ext m
  have hY : ∀ (γ : Γ') (x : BM), ((y₂ g).comp tr0) ⟨r' γ⁻¹ * x * r' γ, hR _ _ (hL _ _ x.2)⟩ = ((y₂ g).comp tr0) x := by
    intro γ x
    simp only [AddMonoidHom.comp_apply]
    calc (y₂ g) (tr0 ⟨r' γ⁻¹ * x * r' γ, hR _ _ (hL _ _ x.2)⟩) = (y₂ g) (adB hρ N γ.1⁻¹ (tr0 x)) :=
          congrArg _ (Subtype.ext (by rw [adinv, tr0v, tr0v, ← tv_conj]; rfl))
      _ = ρ' γ.1 (y₂ g) (tr0 x) := (dualΓ γ.1 γ.2 _ _).symm
      _ = y₂ g (tr0 x) := by rw [C g γ.1 γ.2]
  have k0 := kill_of_inv hL hR hE hY hs (incl m) m.2.2
  simp only [AddMonoidHom.comp_apply] at k0
  rw [show (Ideal.Quotient.mk (lvl J N) u • incl m : BM) = (Ideal.Quotient.mk (lvl J N) u) ^ 1 • incl m by rw [pow_one],
    tsm, pow_one] at k0
  simp only [y₂, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, sc,
    DistribSMul.toAddMonoidHom_apply, smul_smul] at k0
  show (y g) (u ^ 3 • m) = ρ' g (-(Z₁.comp (sc u))) m - (-(Z₁.comp (sc u))) m
  rw [map_neg, AddMonoidHom.neg_apply, comm, AddMonoidHom.neg_apply]
  show (y g) (u ^ 3 • m) = -(ρ' g Z₁ (u • m)) - -(Z₁ (u • m))
  rw [show u ^ 3 = u ^ 2 * u by ring]
  linear_combination k0

omit [Fact p.Prime] in
theorem exists_poly_mem {Q : Type} [CommRing Q] (I : Ideal Q) {l s : Q} (hl : l ∈ I) (hs : s ∈ I) (y : Mat n Q) :
    ∃ η : Fin (n + 1) → Q, (∀ a, η a ∈ I) ∧ l • y + s • (1 : Mat n Q) = ∑ a, η a • (y - 1) ^ a.1 := by
  cases n with
  | zero =>
    refine ⟨fun _ => l * y 0 0 + s, fun _ => add_mem (I.mul_mem_right _ hl) hs, ?_⟩
    ext i j; fin_cases i; fin_cases j; simp
  | succ n =>
    refine ⟨Matrix.vecCons (l + s) (Matrix.vecCons l 0), fun a => ?_, ?_⟩
    · refine Fin.cases (add_mem hl hs) (fun b => Fin.cases hl (fun c => by simp) b) a
    · simp [Fin.sum_univ_succ, smul_sub, add_smul]; abel

theorem kill_N [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)] (hN : ¬ p ∣ n + 1) (hp : ¬ IsUnit (p : R)) {u : R}
    {I₁ 𝔟 J : Ideal R} {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) (hI : I₁ ≤ J) (hJ : J ≤ 𝔟) (cont : IsCont R ρ)
    {S T : A.Level} (unr : ∀ g ∈ inertiaOff D.K.G S.1.set, MatrixCongruent I₁ (ρ g) 1) (hST : S ≤ T)
    (fresh : ∀ w ∈ T.1.primes \ S.1.primes, Fresh w S.1)
    (hΓ : ∀ m : Mat n R, u • m ∈ Submodule.span R (ρ '' {g | (g : 𝔾 p) ∈ D.Γ}))
    (uni : ∀ (N a : ℕ) (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))),
        Dual.IsDual (adB hρ N) ρ' AddMonoidHom.eval → ∀ y ∈ Dual.Z1S ρ' S.1.set,
        (∀ w ∈ T.1.primes \ S.1.primes, ∀ m : slB n 𝔟 (lvl J N),
          Mult 𝔟 _ (ρ (frob w)) (m : Mat n (R ⧸ lvl J N)) → y (frob w) m = 0) →
        ∀ g : D.K.G, (g : 𝔾 p) ∈ D.Γ → ∀ m : slB n 𝔟 (lvl J N),
          Mult 𝔟 _ (ρ g) (m : Mat n (R ⧸ lvl J N)) → y g m = 0)
    (N : ℕ) {f : D.K.G → D.K.G → Mat n R} {uu : S.1.primes → D.K.G → Mat n R}
    {e : ↥(T.1.primes \ S.1.primes) → Mat n R} (o : IsObstructionModIdeal S.1 T.1 𝔟 J ρ f uu e) :
    ∃ d : KillingDataAtLevel (n := n) S T J N, d.Good 𝔟 ρ (u ^ 3) f uu e := by
  classical
  let r := reducedRepAtLevel hρ hI N
  have rapp : ∀ g, r g = red (lvl J N) (ρ g) := fun g => rfl
  have rinv : ∀ g, r g⁻¹ * r g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  have rinv' : ∀ g, r g * r g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  have fin := isFin_adB hp hρ hI cont unr N
  obtain ⟨a, ha⟩ := fin.torsion
  obtain ⟨ρ', hB⟩ := Dual.exists_dual (K := D.K.K) fin ha
  have sS : IsLocallyConstantOfLevel S.1.set r := sm_rbar_of_cont_of_inertia hρ hI cont unr N
  have sT : IsLocallyConstantOfLevel T.1.set r := sS.mono hST
  have hJl : J ≤ lvl J N := le_lvl J N
  have mc : ∀ {x y : Mat n R}, MatrixCongruent J x y → red (lvl J N) x = red (lvl J N) y := fun h => reduction_eq_of_matrixCongruent hJl h
  have redB : ∀ x : Mat n R, MIn 𝔟 x → EntriesInIdealImage 𝔟 (red (lvl J N) x) := fun x hx i k => Ideal.mem_map_of_mem _ (hx i k)
  have trred : ∀ x : Mat n R, (red (lvl J N) x).trace = Ideal.Quotient.mk (lvl J N) x.trace := fun x => by
    simp [red, Matrix.trace, map_sum]
  have cmem : ∀ g h, red (lvl J N) (f g h) * r (g * h)⁻¹ ∈ slB n 𝔟 (lvl J N) := fun g h =>
    ⟨(redB _ (o.entriesMemIdeal₅ g h)).mul_right _, by
      rw [rapp, ← red_mul, trred, Ideal.Quotient.eq_zero_iff_mem]; exact hJl (o.traceMemIdeal g h)⟩
  let c : D.K.G → D.K.G → slB n 𝔟 (lvl J N) := fun g h => ⟨_, cmem g h⟩
  have cv : ∀ g h, ((c g h : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) = red (lvl J N) (f g h) * r (g * h)⁻¹ :=
    fun g h => rfl
  have csm : Sm₂ T.1.set c := by
    have h0 : Sm₂ T.1.set fun g h => red (lvl J N) (f g h) := o.sm N
    have h1 : Sm₂ T.1.set fun g h => red (lvl J N) (f g h) * r (g * h)⁻¹ :=
      h0.comp₂ ((sT.inv).mul T.1.isLevel.stable) (· * ·)
    obtain ⟨⟨U, hU⟩, ⟨U', hU'⟩⟩ := h1
    exact ⟨⟨U, fun x hx g => funext fun h => Subtype.ext (congrFun (hU x hx g) h)⟩,
      ⟨U', fun x hx g => funext fun h => Subtype.ext (congrFun (hU' x hx g) h)⟩⟩
  have hc : c ∈ DiscreteCohomology.Z2 (adB hρ N) ⊤ := by
    refine ⟨csm.smoothOn ⊤, fun g h l _ _ _ => Subtype.ext ?_⟩
    have X := mc (o.mul g h l)
    rw [red_add, red_add, red_mul, red_mul, ← rapp, ← rapp] at X
    simp only [Submodule.coe_add, cv, adjointAction_apply, ← rapp]
    have e1 : red (lvl J N) (f g h) * r (g * h)⁻¹ = red (lvl J N) (f g h) * r l * r (g * h * l)⁻¹ := by
      rw [mul_assoc (red (lvl J N) (f g h)) (r l), show r l * r (g * h * l)⁻¹ = r (g * h)⁻¹ by
        rw [mul_inv_rev, map_mul, ← mul_assoc, rinv', one_mul]]
    have e2 : r g * (red (lvl J N) (f h l) * r (h * l)⁻¹) * r g⁻¹ = r g * red (lvl J N) (f h l) * r (g * h * l)⁻¹ := by
      rw [mul_assoc g h l, mul_inv_rev g (h * l), map_mul]; simp only [mul_assoc]
    have e3 : red (lvl J N) (f g (h * l)) * r (g * (h * l))⁻¹ = red (lvl J N) (f g (h * l)) * r (g * h * l)⁻¹ := by
      rw [mul_assoc]
    rw [e1, e2, e3, ← add_mul, ← add_mul, X]
  have hl : ∀ w ∉ T.1.set, Dual.Unram2 ⊤ w c := fun w hw g h j _ _ hj =>
    ⟨congrFun (csm.1.unr ⟨w, hw, hj⟩ g) h, congrFun (csm.2.unr ⟨w, hw, hj⟩ h) g⟩
  have outS : ∀ w ∈ T.1.primes \ S.1.primes, w.place ∉ S.1.set := fun w hw =>
    mt S.1.mem_primes.2 (Finset.mem_sdiff.1 hw).2
  have htrivialInertiaOff : ∀ g ∈ inertiaOff D.K.G S.1.set, r g = 1 := fun g hg => by
    rw [rapp, reduction_eq_of_matrixCongruent (hI.trans hJl) (unr g hg), red_one]
  have invoff : ∀ g ∈ inertiaOff D.K.G S.1.set, g⁻¹ ∈ inertiaOff D.K.G S.1.set := fun g ⟨x, hx, hg⟩ =>
    ⟨x, hx, by simpa using x.I.inv_mem hg⟩
  have trivI : ∀ x ∉ S.1.set, DiscreteCohomology.TrivialOn (adB hρ N) x.I := fun x hx g hg m => by
    apply Subtype.ext
    rw [adjointAction_apply, ← rapp, ← rapp, htrivialInertiaOff g ⟨x, hx, hg⟩, htrivialInertiaOff _ (invoff g ⟨x, hx, hg⟩), one_mul, mul_one]
  have rτ : ∀ w ∈ T.1.primes \ S.1.primes, r (tau w) = 1 ∧ r (tau w)⁻¹ = 1 := fun w hw => by
    have h : tau w ∈ inertiaOff D.K.G S.1.set := ⟨_, outS w hw, Framed.tau_mem_I (fresh w hw).deep⟩
    exact ⟨htrivialInertiaOff _ h, htrivialInertiaOff _ (invoff _ h)⟩
  obtain ⟨ν, hν⟩ : ∃ ν : R ⧸ lvl J N, ((n + 1 : ℕ) : R ⧸ lvl J N) * ν = 1 := by
    obtain ⟨w, hw⟩ := unit_succ (Fact.out : p.Prime) hN hp (R := R) (n := n)
    refine ⟨Ideal.Quotient.mk _ ↑w⁻¹, ?_⟩
    rw [← map_natCast (Ideal.Quotient.mk (lvl J N)), ← hw, ← map_mul, Units.mul_inv, map_one]
  let tv : Mat n (R ⧸ lvl J N) → Mat n (R ⧸ lvl J N) := fun x => x - (ν * x.trace) • (1 : Mat n (R ⧸ lvl J N))
  have tv_mem : ∀ x, EntriesInIdealImage 𝔟 x → tv x ∈ slB n 𝔟 (lvl J N) := fun x hx => by
    have htr : x.trace ∈ 𝔟.map (Ideal.Quotient.mk (lvl J N)) := Ideal.sum_mem _ fun i _ => hx i i
    refine ⟨fun i k => sub_mem (hx i k) ?_, ?_⟩
    · rw [Matrix.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ ν htr)
    · show (x - (ν * x.trace) • (1 : Mat n (R ⧸ lvl J N))).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      linear_combination (-(x.trace)) * hν
  let e' : ↥(T.1.primes \ S.1.primes) → slB n 𝔟 (lvl J N) := fun w => ⟨tv (red _ (e w)), tv_mem _ (redB _ (o.e_mem_ideal w))⟩
  have chart : ∀ w : ↥(T.1.primes \ S.1.primes), c (tau w.1) (frob w.1) - c (frob w.1) (tau w.1) =
      e' w - adB hρ N (frob w.1) (e' w) := fun w => by
    apply Subtype.ext
    have X := mc (o.chart w)
    rw [red_sub, red_sub, red_mul, red_mul, ← rapp] at X
    obtain ⟨h1, h2⟩ := rτ w.1 w.2
    simp only [Submodule.coe_sub, cv, adjointAction_apply, e', tv, mul_inv_rev, map_mul, h2, mul_one, one_mul]
    rw [← sub_mul, X, sub_mul, mul_assoc, rinv', mul_one]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, ← rapp, rinv']
    abel
  have triv := fun w : ↥(T.1.primes \ S.1.primes) => Framed.exists_triv fin (fresh w.1 w.2) (trivI _ (outS w.1 w.2))
    (DiscreteCohomology.Z2_anti le_top hc) (chart w)
  choose Un hUs hUτ hUc using triv
  have hD : ∀ (v : S.1.primes) (g : D.K.G), (g : 𝔾 p) ∈ v.1.place.D →
      red (lvl J N) (uu v g) * r g⁻¹ ∈ slB n 𝔟 (lvl J N) := fun v g hg =>
    ⟨(redB _ (o.entries_mem_ideal v g)).mul_right _, by
      rw [rapp, ← red_mul, trred, Ideal.Quotient.eq_zero_iff_mem]
      exact hJl (o.tru v g (Subgroup.mem_subgroupOf.2 hg))⟩
  let Uo : S.1.primes → D.K.G → slB n 𝔟 (lvl J N) := fun v g =>
    if h : red (lvl J N) (uu v g) * r g⁻¹ ∈ slB n 𝔟 (lvl J N) then ⟨_, h⟩ else 0
  have Uov : ∀ (v : S.1.primes) (g : D.K.G), (g : 𝔾 p) ∈ v.1.place.D →
      ((Uo v g : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) = red (lvl J N) (uu v g) * r g⁻¹ := fun v g hg => by
    simp only [Uo, dif_pos (hD v g hg)]
  have Uos : ∀ v, DiscreteCohomology.SmoothOn v.1.place.D (Uo v) := fun v => by
    have h1 : DiscreteCohomology.SmoothOn v.1.place.D fun g => red (lvl J N) (uu v g) := o.auxiliary_property₂ v N
    obtain ⟨U₁, hU₁⟩ := h1
    obtain ⟨U₂, hU₂⟩ := (sS.inv).smoothOn v.1.place.D
    refine ⟨U₁ ⊓ U₂, fun g x hg hx hxU => Subtype.ext ?_⟩
    have hxU' : (x : 𝔾 p) ∈ U₁ ∧ (x : 𝔾 p) ∈ U₂ :=
      ⟨(inf_le_left : U₁ ⊓ U₂ ≤ U₁) hxU, (inf_le_right : U₁ ⊓ U₂ ≤ U₂) hxU⟩
    have e1 := hU₁ g x hg hx hxU'.1
    have e2 := hU₂ g x hg hx hxU'.2
    simp only at e1 e2
    rw [Uov v _ (v.1.place.D.mul_mem hg hx), Uov v g hg, e1, e2]
  have Uoc : ∀ (v : S.1.primes) (g h : D.K.G), (g : 𝔾 p) ∈ v.1.place.D → (h : 𝔾 p) ∈ v.1.place.D →
      c g h = adB hρ N g (Uo v h) - Uo v (g * h) + Uo v g := fun v g h hg hh => by
    apply Subtype.ext
    have X := mc (o.frame v g (Subgroup.mem_subgroupOf.2 hg) h (Subgroup.mem_subgroupOf.2 hh))
    rw [red_add, red_sub, red_mul, red_mul, ← rapp, ← rapp] at X
    have hgh : ((g * h : D.K.G) : 𝔾 p) ∈ v.1.place.D := by
      rw [Subgroup.coe_mul]; exact v.1.place.D.mul_mem hg hh
    simp only [Submodule.coe_add, Submodule.coe_sub, cv, adjointAction_apply, ← rapp, Uov v _ hg, Uov v _ hh, Uov v _ hgh]
    rw [X, mul_inv_rev, map_mul]
    simp only [add_mul, sub_mul, mul_assoc]
    rw [← mul_assoc (r h) (r h⁻¹), rinv', one_mul]
  let Nw : D.K.Prime → Submodule R (slB n 𝔟 (lvl J N)) := fun w =>
    { carrier := {m | Mult 𝔟 (lvl J N) (ρ (frob w)) (m : Mat n (R ⧸ lvl J N))}
      add_mem' := fun {m m'} ⟨l, hl, s, hs⟩ ⟨l', hl', s', hs'⟩ => ⟨l + l', add_mem hl hl', s + s', by
        rw [Submodule.coe_add, hs, hs', add_smul, red_add, add_smul]; abel⟩
      zero_mem' := ⟨0, zero_mem _, 0, by simp [red]⟩
      smul_mem' := fun x {m} ⟨l, hl, s, hs⟩ => ⟨x * l, Ideal.mul_mem_left _ x hl, x • s, by
        rw [Submodule.coe_smul_of_tower, hs, smul_add, mul_smul, red_smul, smul_assoc, red_smul, red_smul]⟩ }
  have Nfix : ∀ (w : D.K.Prime) (m : slB n 𝔟 (lvl J N)), m ∈ Nw w → adB hρ N (frob w) m = m := fun w m ⟨l, hl, s, hs⟩ => by
    apply Subtype.ext
    rw [adjointAction_apply, ← rapp, ← rapp, hs, red_smul, ← rapp]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, rinv', mul_assoc]
  let t : T.1.primes → D.K.G → slB n 𝔟 (lvl J N) := fun i =>
    if h : i.1 ∈ S.1.primes then Uo ⟨i.1, h⟩ else Un ⟨i.1, Finset.mem_sdiff.2 ⟨i.2, h⟩⟩
  let L : T.1.primes → Submodule R (D.K.G → slB n 𝔟 (lvl J N)) := fun i =>
    if i.1 ∈ S.1.primes then DiscreteCohomology.B1 (adB hρ N) i.1.place.D
    else DiscreteCohomology.Z1 (adB hρ N) i.1.place.D ⊓ (Nw i.1).comap (LinearMap.proj (tau i.1))
  have hL : ∀ i, DiscreteCohomology.B1 (adB hρ N) i.1.place.D ≤ L i ∧ L i ≤ DiscreteCohomology.Z1 (adB hρ N) i.1.place.D := fun i => by
    by_cases h : i.1 ∈ S.1.primes
    · simp only [L, if_pos h]; exact ⟨le_rfl, DiscreteCohomology.B1_le_Z1 hB.left.smooth⟩
    · simp only [L, if_neg h]
      have hw : i.1 ∈ T.1.primes \ S.1.primes := Finset.mem_sdiff.2 ⟨i.2, h⟩
      refine ⟨le_inf (DiscreteCohomology.B1_le_Z1 hB.left.smooth) fun k ⟨m, hm⟩ => ?_, inf_le_left⟩
      have hτD : ((tau i.1 : D.K.G) : 𝔾 p) ∈ i.1.place.D :=
        Subgroup.mem_subgroupOf.1 (tau_mem (fresh _ hw).deep.not_wild)
      show k (tau i.1) ∈ Nw i.1
      rw [hm _ hτD]
      have : adB hρ N (tau i.1) m = m := Subtype.ext (by
        rw [adjointAction_apply, ← rapp, ← rapp, (rτ _ hw).1, (rτ _ hw).2, one_mul, mul_one])
      rw [this, sub_self]; exact zero_mem _
  let α : slB n 𝔟 (lvl J N) →ₗ[R] slB n 𝔟 (lvl J N) := (u ^ 3) • LinearMap.id
  let α' : (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a)) →+ (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a)) :=
    AddMonoidHom.mk' (fun Z => Z.comp (DistribSMul.toAddMonoidHom _ (u ^ 3))) fun Z Z' => AddMonoidHom.add_comp _ _ _
  have dual : ∀ (g : D.K.G) (Z : slB n 𝔟 (lvl J N) →+ ZMod (p ^ a)) m,
      ρ' g Z m = pmul (p := p) ↑((eps p) ↑g) (Z (adB hρ N g⁻¹ m)) := fun g Z m =>
    ArtinSoluble.R.ModelComparison₂.dual_apply (K := D.K.K) hB g Z m
  have hα : ∀ g m, α (adB hρ N g m) = adB hρ N g (α m) := fun g m => by
    simp only [α, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  have hα' : ∀ g Z, α' (ρ' g Z) = ρ' g (α' Z) := fun g Z => by
    ext m
    simp only [α', AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
    rw [dual, dual, map_smul]; rfl
  have hB' : ∀ m m', (AddMonoidHom.eval (α m)) m' = (AddMonoidHom.eval m) (α' m') := fun m m' => rfl
  have hLα : ∀ i, ∀ x ∈ L i, (fun g => α (x g)) ∈ L i := fun i x hx => (L i).smul_mem (u ^ 3) hx
  have hk : ∀ y ∈ Dual.Z1S ρ' T.1.set, (∀ i : T.1.primes, ∀ x ∈ L i, Dual.pair i.1.place AddMonoidHom.eval x y = 0) →
      (fun g => α' (y g)) ∈ DiscreteCohomology.B1 ρ' ⊤ := fun y hy horth => by
    have orth := fun (w : D.K.Prime) (hw : w ∈ T.1.primes \ S.1.primes) =>
      Framed.of_orth fin (fresh w hw) (trivI _ (outS w hw)) hB (DiscreteCohomology.Z1_anti le_top hy.1) (Nw w)
        fun h h1 h2 => horth ⟨w, (Finset.mem_sdiff.1 hw).1⟩ h (by
          show h ∈ L ⟨w, (Finset.mem_sdiff.1 hw).1⟩
          simp only [L, if_neg (Finset.mem_sdiff.1 hw).2]; exact ⟨h1, h2⟩)
    have hyS : y ∈ Dual.Z1S ρ' S.1.set := Framed.mem_cocycles_of_tau_eq_zero
      (fun w hw => ArtinSoluble.R.ModelComparison₂.dual_unram hB (fun h => hw (S.1.isLevel.pPlaces_subset h)) (trivI w hw)) hy
      fun w hw => ⟨(fresh w hw).deep, (orth w hw).1⟩
    have h0 := uni N a ρ' hB y hyS fun w hw m hm => (orth w hw).2 m hm (Nfix w m hm)
    exact kill_C hN hp hρ hI hΓ N a ρ' hB y hyS.1 h0
  have hts : ∀ i : T.1.primes, DiscreteCohomology.SmoothOn i.1.place.D (t i) := fun i => by
    by_cases h : i.1 ∈ S.1.primes
    · simp only [t, dif_pos h]; exact Uos ⟨i.1, h⟩
    · simp only [t, dif_neg h]; exact hUs ⟨i.1, Finset.mem_sdiff.2 ⟨i.2, h⟩⟩
  have htc : ∀ (i : T.1.primes) (g h : D.K.G), (g : 𝔾 p) ∈ i.1.place.D → (h : 𝔾 p) ∈ i.1.place.D →
      c g h = adB hρ N g (t i h) - t i (g * h) + t i g := fun i g h hg hh => by
    by_cases hi : i.1 ∈ S.1.primes
    · simp only [t, dif_pos hi]; exact Uoc ⟨i.1, hi⟩ g h hg hh
    · simp only [t, dif_neg hi]; exact hUc ⟨i.1, Finset.mem_sdiff.2 ⟨i.2, hi⟩⟩ g h hg hh
  obtain ⟨z, hs', hunr', hco', hL'⟩ := smul_obstruction_end (K := D.K.K) (D.E.complex.mono D.K.le) T.1.isLevel
    (isReps T.1) hB (fun x hx => trivI x fun h => hx (hST h)) L hL α α' hα hα' hB' hLα hk hc hl t hts htc
  have sz : IsLocallyConstantOfLevel T.1.set z := Framed.IsLocallyConstantOfLevel.of hs' hunr'
  have hold : ∀ v : S.1.primes, ∃ m0 : slB n 𝔟 (lvl J N), ∀ g : D.K.G, (g : 𝔾 p) ∈ v.1.place.D →
      α (Uo v g) - z g = adB hρ N g m0 - m0 := fun v => by
    have hv : v.1 ∈ T.1.primes := primes_subset.2 hST v.2
    have h := hL' ⟨v.1, hv⟩
    simp only [L, if_pos v.2] at h
    obtain ⟨m0, hm0⟩ := h
    refine ⟨m0, fun g hg => ?_⟩
    have := hm0 g hg
    simpa [t, dif_pos v.2] using this
  choose m0 hm0 using hold
  have hnew : ∀ w : ↥(T.1.primes \ S.1.primes), ∃ η : Fin (n + 1) → R ⧸ lvl J N,
      (∀ a, η a ∈ 𝔟.map (Ideal.Quotient.mk (lvl J N))) ∧
      (u ^ 3) • red (lvl J N) (e w) = ((z (tau w.1) : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) * red (lvl J N) (ρ (tau w.1)) +
        ∑ a, η a • (red (lvl J N) (ρ (frob w.1)) - 1) ^ a.1 := fun w => by
    have hwT := (Finset.mem_sdiff.1 w.2).1
    have hwS := (Finset.mem_sdiff.1 w.2).2
    have h := hL' ⟨w.1, hwT⟩
    simp only [L, if_neg hwS] at h
    have h2 : ((fun g => α (t ⟨w.1, hwT⟩ g)) - z) (tau w.1) ∈ Nw w.1 := h.2
    obtain ⟨l, hl, s, hs⟩ := h2
    have ht : t ⟨w.1, hwT⟩ (tau w.1) = e' w := by simp only [t, dif_neg hwS]; exact hUτ w
    simp only [Pi.sub_apply, ht, Submodule.coe_sub] at hs
    set A : Mat n (R ⧸ lvl J N) := ((α (e' w) : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) with hA
    set cc : R ⧸ lvl J N := ν * (red (lvl J N) (e w)).trace with hcc
    have hA' : A = (u ^ 3) • (red (lvl J N) (e w) - cc • (1 : Mat n (R ⧸ lvl J N))) := rfl
    have hBm : EntriesInIdealImage 𝔟 (A - ((z (tau w.1) : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N))) := fun i k => by
      have h := (α (e' w) - z (tau w.1)).2.1 i k
      rwa [Submodule.coe_sub] at h
    have hs00 := congrFun (congrFun hs 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hs00
    have hlB : MIn 𝔟 (l • ρ (frob w.1)) := fun i k => by rw [Matrix.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hl
    have hsB : s ∈ 𝔟.map (Ideal.Quotient.mk (lvl J N)) := by
      have : s = (A - ((z (tau w.1) : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N))) 0 0 - red (lvl J N) (l • ρ (frob w.1)) 0 0 := by
        rw [hs00]; ring
      rw [this]; exact sub_mem (hBm 0 0) (redB _ hlB 0 0)
    have htrB : (red (lvl J N) (e w)).trace ∈ 𝔟.map (Ideal.Quotient.mk (lvl J N)) :=
      Ideal.sum_mem _ fun i _ => redB _ (o.e_mem_ideal w) i i
    have hs'' : s + (u ^ 3) • cc ∈ 𝔟.map (Ideal.Quotient.mk (lvl J N)) := by
      refine add_mem hsB ?_
      rw [Algebra.smul_def, hcc]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ htrB)
    obtain ⟨η, hη, hpoly⟩ := exists_poly_mem (𝔟.map (Ideal.Quotient.mk (lvl J N))) (Ideal.mem_map_of_mem _ hl) hs''
      (red (lvl J N) (ρ (frob w.1)))
    refine ⟨η, hη, ?_⟩
    rw [← hpoly, ← rapp (tau w.1), (rτ _ w.2).1, mul_one]
    have hml : (Ideal.Quotient.mk (lvl J N) l) • red (lvl J N) (ρ (frob w.1)) = l • red (lvl J N) (ρ (frob w.1)) := by
      rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
    rw [hml, red_smul] at *
    calc (u ^ 3) • red (lvl J N) (e w) = A + (u ^ 3) • (cc • (1 : Mat n (R ⧸ lvl J N))) := by
          rw [hA', ← smul_add, sub_add_cancel]
      _ = ((z (tau w.1) : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) + (l • red (lvl J N) (ρ (frob w.1)) + s • 1) +
          (u ^ 3) • (cc • (1 : Mat n (R ⧸ lvl J N))) := by rw [sub_eq_iff_eq_add'.1 hs]
      _ = _ := by rw [add_smul, smul_assoc]; abel
  choose η hη hηe using hnew
  refine ⟨⟨fun g => ((z g : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) * r g,
    fun v => ((m0 v : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)), η⟩, ?_, fun g => ?_, fun g => ?_, fun v => (m0 v).2.1,
    hη, fun g h => ?_, fun v g hg => ?_, fun w => hηe w⟩
  · exact sz.comp₂ sT fun x y => (x : Mat n (R ⧸ lvl J N)) * y
  · show ((z g : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) * r g * r g⁻¹ ∈ slB n 𝔟 (lvl J N)
    rw [mul_assoc, rinv', mul_one]; exact (z g).2
  · exact EntriesInIdealImage.mul_right (z g).2.1 _
  · show (u ^ 3) • red (lvl J N) (f g h) = r g * (((z h : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) * r h) -
      ((z (g * h) : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) * r (g * h) +
      ((z g : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) * r g * r h
    have H := congrArg (fun M : slB n 𝔟 (lvl J N) => (M : Mat n (R ⧸ lvl J N)) * r (g * h)) (hco' g h)
    simp only [Submodule.coe_add, Submodule.coe_sub, adjointAction_apply, ← rapp] at H
    have hα1 : ((α (c g h) : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) = (u ^ 3) • (red (lvl J N) (f g h) * r (g * h)⁻¹) := rfl
    rw [hα1, Matrix.smul_mul, mul_assoc, rinv, mul_one] at H
    rw [H, add_mul, sub_mul, map_mul r g h]
    simp only [mul_assoc]
    rw [← mul_assoc (r g⁻¹) (r g), rinv, one_mul]
  · have hg' : (g : 𝔾 p) ∈ v.1.place.D := Subgroup.mem_subgroupOf.1 hg
    have H := congrArg (fun M : slB n 𝔟 (lvl J N) => (M : Mat n (R ⧸ lvl J N)) * r g) (hm0 v g hg')
    simp only [Submodule.coe_sub, adjointAction_apply, ← rapp] at H
    have hα1 : ((α (Uo v g) : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) = (u ^ 3) • (red (lvl J N) (uu v g) * r g⁻¹) := by
      show (u ^ 3) • ((Uo v g : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) = _
      rw [Uov v g hg']
    rw [hα1, sub_mul, Matrix.smul_mul, mul_assoc, rinv, mul_one, sub_mul, mul_assoc, rinv, mul_one] at H
    show (u ^ 3) • red (lvl J N) (uu v g) = ((z g : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) * r g +
      (r g * ((m0 v : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) - ((m0 v : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) * r g)
    rw [← sub_eq_iff_eq_add', H]

end

end ArtinAllFieldsProofs.NewtonLifting
