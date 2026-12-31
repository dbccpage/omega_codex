import Mathlib
import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Hypotheses
import Gln.Functoriality.SmallRank.Statements.MaassForms.HypothesisBundles
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CentreMap
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
section

open scoped MatrixGroups Matrix

namespace LarsenPink
open Matrix.ProjGenLinGroup

noncomputable def ev {m : ℕ} {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    (g : Matrix (Fin m) (Fin m) R) (P : MvPolynomial (Fin m × Fin m) A) : R :=
  MvPolynomial.aeval (fun ij => g ij.1 ij.2) P

section
variable (m : ℕ) (k : Type) [Field k]

def Reg : Set (PGL(Fin m, k) → k) :=
  {a | ∃ (P : MvPolynomial (Fin m × Fin m) k) (e : ℕ),
    ∀ g : GL (Fin m) k, a (mk g) * g.val.det ^ e = ev g.val P}

variable {m k}
structure IsIsogeny (F : PGL(Fin m, k) →* PGL(Fin m, k)) : Prop where
  reg : ∀ a ∈ Reg m k, a ∘ F ∈ Reg m k
  surj : Function.Surjective F
  fin : Finite F.ker

def IsStdFrob (F : PGL(Fin m, k) → PGL(Fin m, k)) : Prop :=
  ∃ (p r : ℕ) (A₀ : Set (PGL(Fin m, k) → k)), p.Prime ∧ CharP k p ∧ 0 < r ∧
    (Submodule.span k A₀ : Set (PGL(Fin m, k) → k)) = Reg m k ∧
    ∀ a ∈ A₀, ∀ g, a (F g) = a g ^ p ^ r

def IsFrobMap (F : PGL(Fin m, k) →* PGL(Fin m, k)) : Prop :=
  IsIsogeny F ∧ ∃ n : ℕ, 0 < n ∧ IsStdFrob (F^[n])

def fix {A : Type} [Group A] (F : A →* A) : Subgroup A := F.eqLocus (MonoidHom.id A)
end

structure IntegralPGLRepresentation (m N : ℕ) where
  P : Fin N → Fin N → MvPolynomial (Fin m × Fin m) ℤ
  e : ℕ
  ρ : ∀ (R : Type) [CommRing R], PGL(Fin m, R) →* GL (Fin N) R
  spec : ∀ (R : Type) [CommRing R] (g : GL (Fin m) R) (a b : Fin N),
    (ρ R (mk g)).val a b * g.val.det ^ e = ev g.val (P a b)

def LarsenPinkRecognition : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ (N : ℕ) (r : IntegralPGLRepresentation m N), ∀ (k : Type) [Field k] [IsAlgClosed k]
    (Γ : Subgroup PGL(Fin m, k)), Finite Γ →
    (∀ W : Submodule k (Fin N → k), (∀ g ∈ Γ, ∀ w ∈ W, (r.ρ k g).val *ᵥ w ∈ W) →
      ∀ g, ∀ w ∈ W, (r.ρ k g).val *ᵥ w ∈ W) →
    ringChar k ≠ 0 ∧ ∃ F : PGL(Fin m, k) →* PGL(Fin m, k), IsFrobMap F ∧
      IsSimpleGroup ↥⁅fix F, fix F⁆ ∧ ⁅fix F, fix F⁆ ≤ Γ ∧ Γ ≤ fix F

end LarsenPink
end
section

open scoped MatrixGroups Matrix NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace LarsenPink
open Matrix.ProjGenLinGroup

section
variable {m : ℕ} {k : Type} [Field k]
def CutBy (A : Subgroup (GL (Fin m) k)) (S : Set (MvPolynomial (Fin m × Fin m) k)) : Prop :=
  ∀ g, g ∈ A ↔ ∀ P ∈ S, ev g.val P = 0
def Mono (g : GL (Fin m) k) (σ : Equiv.Perm (Fin m)) : Prop := ∀ i j, i ≠ σ j → g.val i j = 0
def Kind (q : ℕ) (F' : GL (Fin m) k →* GL (Fin m) k) : Prop :=
  (∀ g, (F' g).val = g.val.map (· ^ q)) ∨ ∀ g, (F' g).val = (g⁻¹.val.map (· ^ q))ᵀ
def Concl (l t : ℕ) (Γ : Subgroup (GL (Fin m) k)) : Prop :=
  ∃ (f : ℕ) (F' : GL (Fin m) k →* GL (Fin m) k) (N₀ : Subgroup (GL (Fin m) k)) (X : GL (Fin m) k),
    23 ≤ l ^ f ∧ Kind (l ^ f) F' ∧ N₀ = fix F' ⊓ Matrix.GeneralLinearGroup.det.ker ∧
    N₀ ≤ Γ.map (MulAut.conj X).toMonoidHom ⊔ Subgroup.center _ ∧
    Γ.map (MulAut.conj X).toMonoidHom ≤ fix F' ⊔ Subgroup.center _ ∧ ⁅N₀, N₀⁆ = N₀ ∧
    ⁅fix F', fix F'⁆ = N₀ ∧ IsSimpleGroup (N₀ ⧸ Subgroup.center N₀) ∧
    t ∣ Nat.card (N₀ ⧸ Subgroup.center N₀)
end

def TorusFull : Prop :=
  ∀ m d : ℕ, m.Prime → ∃ J : ℕ, ∀ (k : Type) [Field k] (A : Subgroup (GL (Fin m) k)) S (t q : ℕ)
    (ζ : k) (x : GL (Fin m) k), CutBy A S → (∀ P ∈ S, P.totalDegree ≤ d) →
    Subgroup.center _ ≤ A → Infinite k → t.Prime → J < t → orderOf (q : ZMod t) = m →
    IsPrimitiveRoot ζ t → x.val = Matrix.diagonal (fun j => ζ ^ q ^ j.val) → x ∈ A →
    ∀ g, Mono g 1 → g ∈ A

def RootFull : Prop :=
  ∀ (m : ℕ) (k : Type) [Field k] (A : Subgroup (GL (Fin m) k)) S (φ : GL (Fin m) k)
    (σ : Equiv.Perm (Fin m)), m.Prime → Infinite k → CutBy A S → (∀ g, Mono g 1 → g ∈ A) → φ ∈ A →
    Mono φ σ → (∀ i j, σ.SameCycle i j) → (∃ g ∈ A, ¬ ∃ τ, Mono g τ) → A = ⊤

def TorusPreservingAutomorphisms : Prop :=
  ∀ (m l : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k l] (F : PGL(Fin m, k) ≃* PGL(Fin m, k)),
    3 ≤ m → l.Prime →
    (∀ g : GL (Fin m) k, Mono g 1 → ∃ h, Mono h 1 ∧ F (mk g) = mk h) →
    (∀ h : GL (Fin m) k, Mono h 1 → ∃ g, Mono g 1 ∧ F (mk g) = mk h) →
    ∃ (X : GL (Fin m) k) (σ : k ≃+* k),
      (∀ g h : GL (Fin m) k, h.val = g.val.map σ → F (mk g) = mk (X * h * X⁻¹)) ∨
      ∀ g h : GL (Fin m) k, h.val = (g⁻¹.val.map σ)ᵀ → F (mk g) = mk (X * h * X⁻¹)

def Lang : Prop :=
  ∀ (m l f : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k l]
    (F' : GL (Fin m) k →* GL (Fin m) k), l.Prime → 0 < f → (∀ c : kˣ, IsOfFinOrder c) →
    Kind (l ^ f) F' → ∀ X : GL (Fin m) k, ∃ Y, X = Y * (F' Y)⁻¹

def FrobCl : Prop :=
  ∀ (m l : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k l] (F : PGL(Fin m, k) →* PGL(Fin m, k))
    (x : GL (Fin m) k) (t : ℕ), 3 ≤ m → l.Prime → (∀ c : kˣ, IsOfFinOrder c) → IsFrobMap F →
    t.Prime → m < t → x ^ t = 1 → Mono x 1 → (Function.Injective fun i => x.val i i) →
    F (mk x) = mk x →
    ∃ (f : ℕ) (F' : GL (Fin m) k →* GL (Fin m) k) (Y : GL (Fin m) k), 0 < f ∧ Kind (l ^ f) F' ∧
      ∀ g, F (mk (Y * g * Y⁻¹)) = mk (Y * F' g * Y⁻¹)

def Der : Prop :=
  ∀ (m l f : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k l]
    (F' : GL (Fin m) k →* GL (Fin m) k), 3 ≤ m → l.Prime → 23 ≤ l ^ f → Kind (l ^ f) F' →
    ⁅fix F', fix F'⁆ = fix F' ⊓ Matrix.GeneralLinearGroup.det.ker

def Fin7 : Prop :=
  ∀ (m l f t : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k l]
    (F : PGL(Fin m, k) →* PGL(Fin m, k)) (F' : GL (Fin m) k →* GL (Fin m) k)
    (Γ : Subgroup (GL (Fin m) k)) (x Y : GL (Fin m) k), 3 ≤ m → Odd m → l.Prime → 0 < f →
    Kind (l ^ f) F' → (∀ g, F (mk (Y * g * Y⁻¹)) = mk (Y * F' g * Y⁻¹)) →
    t.Prime → 23 ^ m ^ 2 < t → x ∈ Γ → x ^ t = 1 → Mono x 1 →
    (Function.Injective fun i => x.val i i) → IsSimpleGroup ↥⁅fix F, fix F⁆ →
    ⁅fix F, fix F⁆ ≤ Γ.map mk → Γ.map mk ≤ fix F → Concl l t Γ

def GroupMain (m J : ℕ) : Prop :=
  ∀ (l t q : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k l] (Γ : Subgroup (GL (Fin m) k))
    (x φ : GL (Fin m) k) (ζ : k), l.Prime → (∀ c : kˣ, IsOfFinOrder c) → Finite Γ → t.Prime →
    J < t → 23 ^ m ^ 2 < t → orderOf (q : ZMod t) = m → IsPrimitiveRoot ζ t →
    x.val = Matrix.diagonal (fun j => ζ ^ q ^ j.val) → x ∈ Γ → φ ∈ Γ → φ * x * φ⁻¹ = x ^ q →
    (∃ g ∈ Γ, ¬ ∃ τ, Mono g τ) → Concl l t Γ

def Gen (P : Ideal Zb) (p : ℕ) (s : G) : Prop :=
  s ∈ Ine P ∧ ∀ n : ℕ, n.Coprime p → ∀ y : Qb, y ^ n = p → IsPrimitiveRoot (s y / y) n

def TameStruct : Prop :=
  ∀ (P : Ideal Zb) (p : ℕ), P.IsMaximal → p.Prime → (p : Zb) ∈ P → (∃ s, Gen P p s) ∧
    ∀ (A : Type) [Group A] (n : ℕ) (σ : G → A) (N : Fld), n.Coprime p → IsHom (Ine P) σ →
      (∀ g ∈ Ine P, σ g ^ n = 1) → FiniteDimensional ℚ N → (∀ g ∈ Ine P ⊓ Gal N, σ g = 1) →
      (∀ s, Gen P p s → ∀ g ∈ Ine P, σ g ∈ Subgroup.zpowers (σ s)) ∧
      ∀ φ, IsFrob ⊥ P φ → ∀ g ∈ Ine P, σ (φ * g * φ⁻¹) = σ g ^ p

def TameRatio (m : ℕ) (cris eta : LocPred m) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep m (Ol l)) (e : ℕ) (s : G),
    FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∈ P → IsRep (loc k P) ρ → cris l k P ρ →
    eta l k P ρ → e = (Gal k).relIndex (Ine P) → m * (e * (m - 1)) + 1 < l → Gen P l s →
    s ^ e ∈ Gal k → ∀ μ μ' : kl l, (red ρ (s ^ e)).val.charpoly.IsRoot μ →
      (red ρ (s ^ e)).val.charpoly.IsRoot μ' → ∀ c : ℕ, 0 < c → c ≤ m → μ ^ c = μ' ^ c → μ = μ'

def PotCrystallineBecomesCrystalline {m : ℕ} (W : World m) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ : Rep m (Ol l)) (q t : ℕ) (θ : G → (Ql l)ˣ),
    FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∈ P → IsRep (loc k P) ρ → Dec P ≤ Gal k →
    Tame P t θ → W.pct l k P ρ q θ → ∃ k' : Fld, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      (∀ g ∈ Ine P, g ∈ Gal k' ↔ θ g = 1) ∧ W.cris l k' P ρ

def GalPart : Prop :=
  ∀ (m : ℕ) (W : World m), m.Prime → m ≠ 2 → W.GaloisRepCompatibility → World.Stable W.eta →
    TameRatio m W.cris W.eta → PotCrystallineBecomesCrystalline W → ∀ D : Data, TensorProductLifting.Ok m D → (∀ i, 23 ^ m ^ 2 < D.t i) →
    ∀ π, TensorProductLifting.IsSteinbergOfGivenTypes W D π → ∀ (l : ℕ) [Fact l.Prime] ι, ∃ (i : Fin 2) (X : GL (Fin m) (kl l))
      (g φ : G) (ζ : kl l), g ∈ Gal (D.F ⊔ D.E₀) ∧ φ ∈ Gal (D.F ⊔ D.E₀) ∧ IsPrimitiveRoot ζ (D.t i) ∧
      (X * red (W.r π l ι) g * X⁻¹).val = Matrix.diagonal (fun j => ζ ^ D.q i ^ j.val) ∧
      red (W.r π l ι) (φ * g * φ⁻¹) = red (W.r π l ι) g ^ D.q i ∧
      ∃ h ∈ Gal (D.F ⊔ D.E₀), ¬ ∃ τ, Mono (X * red (W.r π l ι) h * X⁻¹) τ

end LarsenPink
end
section

open scoped NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

namespace LarsenPink

lemma resolv_sum {K V : Type} [Field K] [AddCommGroup V] [Module K V] (u : ℕ → V) {c : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω c) (hc : 0 < c) :
    ∑ j ∈ Finset.range c, ∑ i ∈ Finset.range c, (ω ^ j) ^ i • u i = (c : K) • u 0 := by
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · simp [Nat.cast_smul_eq_nsmul]
  · intro i hi h0
    rw [← Finset.sum_smul]
    have h1 : ω ^ i ≠ 1 := hω.pow_ne_one_of_pos_of_lt h0 (Finset.mem_range.1 hi)
    have h2 := mul_geom_sum (ω ^ i) c
    rw [pow_right_comm, hω.pow_eq_one, one_pow, sub_self, mul_eq_zero,
      or_iff_right (sub_ne_zero.2 h1)] at h2
    simp only [pow_right_comm ω _ i, h2, zero_smul]
  · intro h; exact absurd (Finset.mem_range.2 hc) h

lemma resolv_eig {K V : Type} [Field K] [AddCommGroup V] [Module K V] (u : ℕ → V) {c : ℕ} {ζ : K}
    (f : V →+ V) (hζ : ζ ^ c = 1) (hu : u c = u 0) (hf : ∀ i, f (ζ ^ i • u i) = ζ ^ i • u (i + 1)) :
    ζ • f (∑ i ∈ Finset.range c, ζ ^ i • u i) = ∑ i ∈ Finset.range c, ζ ^ i • u i := by
  rw [map_sum, Finset.smul_sum]
  simp only [hf, smul_smul, ← pow_succ']
  have h1 := Finset.sum_range_succ' (fun i => ζ ^ i • u i) c
  rw [Finset.sum_range_succ, hζ, hu, pow_zero] at h1
  exact (add_right_cancel h1).symm

variable {P : Ideal Zb} {p : ℕ}

lemma not_mem_cop (hP : P.IsMaximal) (h : (p : Zb) ∈ P) {n : ℕ} (hn : n.Coprime p) :
    (n : Zb) ∉ P := ImprimitiveImage.notMem_of_coprime hP.ne_top h hn.symm

lemma cop_pos (hp : p.Prime) {n : ℕ} (hn : n.Coprime p) : 0 < n :=
  Nat.pos_of_ne_zero (by rintro rfl; exact hp.ne_one (by simpa using hn))

lemma root_int {z : Qb} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) : ∃ y : Zb, (y : Qb) = z ∧ y ^ n = 1 :=
  ⟨⟨z, IsIntegral.of_pow hn (hz ▸ isIntegral_one)⟩, rfl, NumberField.RingOfIntegers.ext hz⟩

lemma inertia_fixes_root_of_unity (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) {n : ℕ} (hn : n.Coprime p)
    {z : Qb} (hz : z ^ n = 1) {g : G} (hg : g ∈ Ine P) : g z = z := by
  obtain ⟨y, rfl, hy⟩ := root_int (cop_pos hp hn) hz
  have := hP.isPrime
  exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (not_mem_cop hP h hn) hy hg)

lemma frob_fix (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) {n : ℕ} (hn : n.Coprime p)
    {z : Qb} (hz : z ^ n = 1) {φ : G} (hφ : IsFrob ⊥ P φ) : φ z = z ^ p := by
  obtain ⟨y, rfl, hy⟩ := root_int (cop_pos hp hn) hz
  have h2 := hφ.2 y
  rw [card_bot hp hP h] at h2
  have := kummer_eq (not_mem_cop hP h hn) (y := y ^ p) (y' := φ • y)
    (fun a => hP.ne_top (by
      rw [Ideal.eq_top_iff_one, ← hy]
      exact P.pow_mem_of_mem (hP.isPrime.mem_of_pow_mem _ a) _ (cop_pos hp hn)))
    (by rw [← smul_pow', pow_right_comm, hy, smul_one, one_pow]) h2
  exact congrArg (fun x : Zb => (x : Qb)) this

lemma unit_form (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) (N : Fld)
    [FiniteDimensional ℚ N] : ∃ e : ℕ, e ≠ 0 ∧ ∀ y ∈ N, y ≠ 0 → ∃ (k : ℤ) (A B : Zb), A ∉ P ∧ B ∉ P ∧
      y ^ e / (p : Qb) ^ k * B = A := by
  have := nf N
  set v := placeUnderMaximalIdeal₃ N P
  have p0 : (p : N) ≠ 0 := by exact_mod_cast hp.ne_zero
  have vp : v.valuation N (p : N) ≠ 0 := by simpa using p0
  have lt : v.valuation N (p : N) < 1 := by
    have := (v.valuation_lt_one_iff_mem (K := N) (p : 𝓞 N)).2 ((nat_mem_under N P p).2 h)
    simpa using this
  have lt' : WithZero.log (v.valuation N (p : N)) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log vp]; simpa using lt
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 lt'.le)
  refine ⟨e, by omega, fun y hy y0 => ?_⟩
  let y' : N := ⟨y, hy⟩
  have vy : v.valuation N y' ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact fun a => y0 (congrArg Subtype.val a)
  set k := -WithZero.log (v.valuation N y') with hk
  have h1 : v.valuation N (y' ^ e / (p : N) ^ k) = 1 := by
    rw [map_div₀, map_pow, map_zpow₀, ← WithZero.exp_log vy, ← WithZero.exp_log vp,
      ← WithZero.exp_nsmul, ← WithZero.exp_zsmul, ← WithZero.exp_sub, ← WithZero.exp_zero]
    congr 1
    simp only [nsmul_eq_mul, smul_eq_mul, ← he, hk]; ring
  obtain ⟨a, b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer (K := N) _ h1.le
  have hb : (b : 𝓞 N) ∉ v.asIdeal := b.2
  have ha : a ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := N), ← hab, map_mul, h1,
      (v.valuation_eq_one_iff_notMem (K := N)).2 hb, mul_one]
  refine ⟨k, algebraMap _ Zb a, algebraMap _ Zb (b : 𝓞 N), ha, hb, ?_⟩
  have := congrArg (fun x : N => (x : Qb)) hab
  push_cast at this
  exact this

lemma no_eig (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) (N : Fld)
    [FiniteDimensional ℚ N] : ∃ e : ℕ, e.Coprime p ∧ ∀ z : Qb, z ^ e = p → ∀ g ∈ Ine P, g z = z →
      ∀ y ∈ N, y ≠ 0 → ∀ (ζ : Qb) (r : ℕ), r.Coprime p → ζ ^ r = 1 → ζ * g y = y → ζ = 1 := by
  obtain ⟨e, e0, he⟩ := unit_form hP hp h N
  obtain ⟨a, e', hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd e0 p hp.ne_one
  have hc' : e'.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hc).symm
  refine ⟨e', hc', fun z hz g hg gz y hy y0 ζ r hr hζ hgy => ?_⟩
  obtain ⟨k, A, B, hA, hB, e1⟩ := he y hy y0
  have ep := cop_pos hp hc'
  set x := y ^ p ^ a / z ^ k with hx
  have e2 : (x * B) ^ e' = ((A * B ^ (e' - 1) : Zb) : Qb) := by
    have : x ^ e' = y ^ (p ^ a * e') / (p : Qb) ^ k := by
      rw [hx, div_pow, ← pow_mul, ← hz, ← zpow_natCast z, ← zpow_natCast (z ^ k), ← zpow_mul,
        ← zpow_mul, mul_comm k]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
    change _ = (A : Qb) * (B : Qb) ^ (s.succ - 1)
    rw [mul_pow, this, ← e1]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  let C : Zb := ⟨x * B, IsIntegral.of_pow ep (e2 ▸ (A * B ^ (e' - 1)).2)⟩
  have e3 : C ^ e' = A * B ^ (e' - 1) := NumberField.RingOfIntegers.ext e2
  have hC : C ∉ P := fun c => by
    have := P.pow_mem_of_mem c _ ep
    rw [e3] at this
    exact (hP.isPrime.mem_or_mem this).elim hA fun b => hB (hP.isPrime.mem_of_pow_mem _ b)
  obtain ⟨ξ, rfl, hξ⟩ := root_int (cop_pos hp hr) hζ
  have gx : (ξ : Qb) ^ p ^ a * g x = x := by
    rw [hx, map_div₀, map_zpow₀, gz, map_pow, ← mul_div_assoc, ← mul_pow, hgy]
  have e4 : ξ ^ p ^ a * g • C * B = C * g • B := NumberField.RingOfIntegers.ext (by
    change (ξ : Qb) ^ p ^ a * g (x * B) * B = x * B * g B
    rw [map_mul, ← mul_assoc, gx]; ring)
  have e5 : (ξ ^ p ^ a - 1) * (C * B) ∈ P := by
    have := P.sub_mem (P.mul_mem_left C (hg B)) (P.mul_mem_left (ξ ^ p ^ a * B) (hg C))
    convert this using 1
    linear_combination e4
  have e6 : ξ ^ p ^ a - 1 ∈ P := (hP.isPrime.mem_or_mem e5).resolve_right fun c =>
    (hP.isPrime.mem_or_mem c).elim hC hB
  have e7 := kummer_eq (not_mem_cop hP h hr) (y := 1) (y' := ξ ^ p ^ a)
    ((Ideal.ne_top_iff_one P).1 hP.ne_top) (by rw [pow_right_comm, hξ, one_pow, one_pow]) e6
  have : ξ = 1 := (pow_eq_one_iff_of_coprime (hr.pow_right a)).1 ⟨hξ, e7⟩
  rw [this]; rfl

lemma wild (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) (N : Fld)
    [FiniteDimensional ℚ N] : ∃ e : ℕ, e.Coprime p ∧ ∀ z : Qb, z ^ e = p → ∀ w ∈ Ine P, w z = z →
      ∃ b : ℕ, w ^ p ^ b ∈ Gal N := by
  obtain ⟨N', fd, le, nm⟩ := exists_normal N
  have : (Gal N').Normal := ⟨fun n hn g => nm g n hn⟩
  have D0 : (Gal N').index ≠ 0 := by
    rw [Gal, ← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'
  obtain ⟨b, M, hc, hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd D0 p hp.ne_one
  have hc' : M.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hc).symm
  have M0 := cop_pos hp hc'
  have := fd_cyc M0
  obtain ⟨e, he, H⟩ := no_eig hP hp h (N' ⊔ AutomorphyLiftingStatement.cyc M)
  refine ⟨e, he, fun z hz w hw wz => ⟨b, mem_Gal.2 fun y hy => ?_⟩⟩
  set g := w ^ p ^ b with hg
  have gI : g ∈ Ine P := pow_mem hw _
  have gz : g z = z := mem_Gal_adjoin.1 (pow_mem (mem_Gal_adjoin.2 wz) _)
  have gM : g ^ M ∈ Gal N' := by rw [hg, ← pow_mul, ← hD]; exact (Gal N').pow_index_mem w
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb M
  let u : ℕ → Qb := fun i => (g ^ i) y
  have uN : ∀ i, u i ∈ N' := fun i => mem_of_fixed fun n hn => by
    have := mem_Gal.1 (nm (g ^ i)⁻¹ n hn) y (le hy)
    rw [inv_inv] at this
    change (n * g ^ i) y = (g ^ i) y
    rw [show n * g ^ i = g ^ i * ((g ^ i)⁻¹ * n * g ^ i) by group, AlgEquiv.mul_apply, this]
  have key : ∀ j : ℕ, g (∑ i ∈ Finset.range M, (ω ^ j) ^ i • u i) =
      ∑ i ∈ Finset.range M, (ω ^ j) ^ i • u i := fun j => by
    have hj : (ω ^ j) ^ M = 1 := by rw [pow_right_comm, hω.pow_eq_one, one_pow]
    have e1 := resolv_eig u (g : Qb →+* Qb).toAddMonoidHom hj
      (by simpa [u] using mem_Gal.1 gM y (le hy)) (fun i => by
        change g ((ω ^ j) ^ i * (g ^ i) y) = (ω ^ j) ^ i * (g ^ (i + 1)) y
        rw [map_mul, map_pow, inertia_fixes_root_of_unity hP hp h hc' hj gI, pow_succ' g, AlgEquiv.mul_apply])
    by_cases h0 : ∑ i ∈ Finset.range M, (ω ^ j) ^ i • u i = 0
    · rw [h0, map_zero]
    · have e2 := H z hz g gI gz _ (sum_mem fun i _ => mul_mem (pow_mem
        ((le_sup_right : AutomorphyLiftingStatement.cyc M ≤ _) (IntermediateField.subset_adjoin ℚ _ hj)) i)
        ((le_sup_left : N' ≤ _) (uN i))) h0 _ M hc' hj e1
      rw [e2, one_smul] at e1
      rw [e2]; exact e1
  have e3 : g ((M : Qb) • u 0) = (M : Qb) • u 0 := by
    rw [← resolv_sum u hω M0, map_sum]; exact Finset.sum_congr rfl fun j _ => key j
  simpa [u, M0.ne'] using e3

lemma pow_apply_root {g : G} {z c : Qb} (h : g z = c * z) (hc : g c = c) (k : ℕ) :
    (g ^ k) z = c ^ k * z := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hc, h]; ring

lemma ratio_pow {g : G} {z : Qb} {e : ℕ} (hp : p.Prime) (hz : z ^ e = p) : (g z / z) ^ e = 1 := by
  rw [div_pow, ← map_pow, hz, map_natCast, div_self (by exact_mod_cast hp.ne_zero)]

lemma root_ne {z : Qb} {e : ℕ} (hp : p.Prime) (he : 0 < e) (hz : z ^ e = p) : z ≠ 0 := by
  rintro rfl; rw [zero_pow he.ne'] at hz; exact hp.ne_zero (by exact_mod_cast hz.symm)

lemma tame_quot (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) (A : Type) [Group A] (n : ℕ)
    (σ : G → A) (N : Fld) (hn : n.Coprime p) (hσ : IsHom (Ine P) σ) (h1 : ∀ g ∈ Ine P, σ g ^ n = 1)
    (fd : FiniteDimensional ℚ N) (hN : ∀ g ∈ Ine P ⊓ Gal N, σ g = 1) :
    (∀ s, Gen P p s → ∀ g ∈ Ine P, σ g ∈ Subgroup.zpowers (σ s)) ∧
      ∀ φ, IsFrob ⊥ P φ → ∀ g ∈ Ine P, σ (φ * g * φ⁻¹) = σ g ^ p := by
  obtain ⟨e, he, H⟩ := wild hP hp h N
  have e0 := cop_pos hp he
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb) e0
  have z0 := root_ne hp e0 hz
  have key : ∀ a ∈ Ine P, ∀ b ∈ Ine P, a z = b z → σ a = σ b := fun a ha b hb hab => by
    have hw := mul_mem (inv_mem hb) ha
    obtain ⟨c, hc⟩ := H z hz _ hw (by rw [AlgEquiv.mul_apply, hab]; exact b.symm_apply_apply z)
    have e1 := hN _ ⟨pow_mem hw _, hc⟩
    rw [hσ.pow hw] at e1
    have e2 := (pow_eq_one_iff_of_coprime (hn.pow_right c)).1 ⟨h1 _ hw, e1⟩
    rw [hσ _ (inv_mem hb) _ ha, hσ.inv hb, inv_mul_eq_one] at e2
    exact e2.symm
  have pw : ∀ g ∈ Ine P, ∀ k, (g ^ k) z = (g z / z) ^ k * z := fun g hg =>
    pow_apply_root (by field_simp) (inertia_fixes_root_of_unity hP hp h he (ratio_pow hp hz) hg)
  refine ⟨fun s hs g hg => ?_, fun φ hφ g hg => ?_⟩
  · have : NeZero e := ⟨e0.ne'⟩
    obtain ⟨k, -, hk⟩ := (hs.2 e he z hz).eq_pow_of_pow_eq_one (ratio_pow (g := g) hp hz)
    rw [key g hg (s ^ k) (pow_mem hs.1 _) (by rw [pw s hs.1, hk]; field_simp), hσ.pow hs.1]
    exact pow_mem (Subgroup.mem_zpowers _) _
  · have := nf ⊥
    have hc : φ * g * φ⁻¹ ∈ Ine P := by
      have := mem_Ine_smul (P := P) (g := φ) (x := φ * g * φ⁻¹)
      rw [mem_Dec.1 (frob_Dec hφ)] at this
      exact this.2 (by simpa [mul_assoc] using hg)
    rw [← hσ.pow hg]
    refine key _ hc _ (pow_mem hg _) ?_
    have e1 : φ⁻¹ z = φ⁻¹ z / z * z := by field_simp
    have e2 : g (φ⁻¹ z) = g z / z * φ⁻¹ z := by
      rw [e1, map_mul, inertia_fixes_root_of_unity hP hp h he (ratio_pow hp hz) hg]; field_simp
    rw [pw g hg, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e2, map_mul,
      frob_fix hP hp h he (ratio_pow hp hz) hφ]
    congr 1
    exact φ.apply_symm_apply z

end LarsenPink
end
section

open scoped MatrixGroups Matrix
open MvPolynomial

namespace LarsenPink

theorem res_bound {m : ℕ} (hm : m.Prime) (n : Fin m → ℤ) (hs : ∑ i, n i = 0) (hn : n ≠ 0) :
    ∃ R : ℕ, R ≠ 0 ∧ ∀ t q : ℕ, t.Prime → orderOf (q : ZMod t) = m →
      ∑ i, (n i : ZMod t) * (q : ZMod t) ^ i.val = 0 → t ∣ R := by
  have : Fact m.Prime := ⟨hm⟩
  set Φ := Polynomial.cyclotomic m ℤ with hΦ
  set N : Polynomial ℤ := ∑ i : Fin m, Polynomial.monomial i.val (n i) with hN
  have hc : ∀ i : Fin m, N.coeff i.val = n i := fun i => by
    rw [hN, Polynomial.finsetSum_coeff, Finset.sum_eq_single i] <;>
      simp +contextual [Polynomial.coeff_monomial, Fin.ext_iff]
  have hN0 : N ≠ 0 := fun h => hn (funext fun i => by rw [← hc, h]; simp)
  have hd : N.natDegree ≤ m - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_monomial_le _).trans (by have := i.2; omega)
  have hp : Prime Φ := (Polynomial.cyclotomic.irreducible hm.pos).prime
  have hdΦ : Φ.natDegree = m - 1 := by rw [hΦ, Polynomial.natDegree_cyclotomic, Nat.totient_prime hm]
  have hnd : ¬ Φ ∣ N := by
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp [hc] at hN0
    have h1 : c.natDegree = 0 := by
      rw [hc, Polynomial.natDegree_mul hp.ne_zero hc0] at hd; omega
    obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.1 h1
    have h2 : N.eval 1 = 0 := by simp [hN, Polynomial.eval_finsetSum, hs]
    rw [hc, Polynomial.eval_mul, hΦ, Polynomial.eval_one_cyclotomic_prime] at h2
    simp [hm.ne_zero] at h2
    simp [h2] at hc0
  have := AdjoinRoot.isDomain_of_prime hp
  have : Module.Finite ℤ (AdjoinRoot Φ) := (Polynomial.cyclotomic.monic m ℤ).finite_adjoinRoot
  have hx : AdjoinRoot.mk Φ N ≠ 0 := fun h => hnd (AdjoinRoot.mk_eq_zero.1 h)
  obtain ⟨r, hr, y, hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ)
    (AdjoinRoot.mk Φ N)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hx)
  refine ⟨r.natAbs, by simpa using hr, fun t q ht ho h => ?_⟩
  have : Fact t.Prime := ⟨ht⟩
  have hq : Φ.eval₂ (Int.castRingHom (ZMod t)) (q : ZMod t) = 0 := by
    have h1 : (q : ZMod t) ≠ 1 := fun e => by rw [e, orderOf_one] at ho; exact hm.ne_one ho.symm
    have h2 := mul_geom_sum (q : ZMod t) m
    rw [← ho, pow_orderOf_eq_one, sub_self, ho] at h2
    rw [hΦ, Polynomial.cyclotomic_prime, Polynomial.eval₂_finsetSum]
    simpa [sub_eq_zero, h1] using h2
  have e := congrArg (AdjoinRoot.lift _ _ hq) hy
  rw [map_mul, AdjoinRoot.lift_mk, hN, Polynomial.eval₂_finsetSum] at e
  simp only [Polynomial.eval₂_monomial, eq_intCast, h, zero_mul, map_intCast] at e
  exact Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

variable {m : ℕ} {k : Type} [Field k]

noncomputable def dgp (P : MvPolynomial (Fin m × Fin m) k) : MvPolynomial (Fin m) k :=
  aeval (fun ij : Fin m × Fin m => if ij.1 = ij.2 then X ij.1 else 0) P

theorem ev_diag (a : Fin m → k) (P : MvPolynomial (Fin m × Fin m) k) :
    ev (Matrix.diagonal a) P = eval a (dgp P) := by
  unfold ev dgp
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ij hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X, Matrix.diagonal_apply]; split_ifs <;> simp

theorem totalDegree_dgp_le (P : MvPolynomial (Fin m × Fin m) k) : (dgp P).totalDegree ≤ P.totalDegree := by
  unfold dgp
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun u hu => (totalDegree_mul _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hu)
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun ij _ => (totalDegree_pow _ _).trans ?_)
  split_ifs <;> simp

noncomputable def dU : (Fin m → kˣ) →* GL (Fin m) k where
  toFun a := ⟨Matrix.diagonal fun i => (a i : k), Matrix.diagonal fun i => ((a i)⁻¹ : kˣ),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp [Matrix.diagonal_mul_diagonal])

theorem diagUnit_val₂ (a : Fin m → kˣ) : (dU a).val = Matrix.diagonal fun i => (a i : k) := rfl

theorem Mono.eq_diagonal_of_monomial_one {g : GL (Fin m) k} (h : Mono g 1) : g.val = Matrix.diagonal fun i => g.val i i := by
  ext i j; by_cases e : i = j
  · subst e; simp
  · rw [Matrix.diagonal_apply_ne _ e]; exact h i j e

theorem Mono.exists_eq_diagUnit {g : GL (Fin m) k} (h : Mono g 1) : ∃ a, g = dU a := by
  have hd : ∏ i, g.val i i ≠ 0 := by
    rw [← Matrix.det_diagonal, ← h.eq_diagonal_of_monomial_one]; exact g.det_ne_zero
  exact ⟨fun i => Units.mk0 _ (Finset.prod_ne_zero_iff.1 hd i (Finset.mem_univ _)), Units.ext h.eq_diagonal_of_monomial_one⟩

theorem monomial_diagUnit (a : Fin m → kˣ) : Mono (dU a) 1 := fun _ _ h => Matrix.diagonal_apply_ne _ h

theorem torusFull : TorusFull := by
  intro m d hm
  classical
  choose! R hR0 hR using res_bound hm
  let B : Finset (Fin m → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(d : ℤ)) d
  refine ⟨B.sup R, fun k _ A S t q ζ x hA hS hZ hk ht hJ ho hζ hx hxA g hg => ?_⟩
  obtain ⟨a, rfl⟩ := hg.exists_eq_diagUnit
  refine (hA _).2 fun P hP => ?_
  let T := A.comap (dU (m := m) (k := k))
  let χ : (Fin m →₀ ℕ) → T →* k := fun u =>
    { toFun := fun b => ∏ i, (b.1 i : k) ^ u i
      map_one' := by simp
      map_mul' := fun b c => by simp [mul_pow, Finset.prod_mul_distrib] }
  have hinj : Set.InjOn χ (dgp P).support := by
    intro u hu v hv e
    by_contra hne
    let n : Fin m → ℤ := fun i => (u i : ℤ) - v i
    have bd : ∀ w ∈ (dgp P).support, ∀ i, w i ≤ d := fun w hw i =>
      ((monomial_le_degreeOf i hw).trans (degreeOf_le_totalDegree _ _)).trans ((totalDegree_dgp_le P).trans (hS P hP))
    have hB : n ∈ B := Fintype.mem_piFinset.2 fun i => by
      have := bd u hu i; have := bd v hv i; simp only [Finset.mem_Icc, n]; omega
    have hn : n ≠ 0 := fun h => hne (Finsupp.ext fun i => by
      have := congrFun h i; simp only [n, Pi.zero_apply] at this; omega)
    have hs : ∑ i, n i = 0 := by
      have h1 : ∀ c : kˣ, (c : k) ^ ∑ i, u i = (c : k) ^ ∑ i, v i := fun c => by
        have hc : (fun _ => c) ∈ T := hZ (by
          rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨c, Units.ext rfl⟩)
        simpa [χ, Finset.prod_pow_eq_pow_sum] using DFunLike.congr_fun e ⟨_, hc⟩
      have h2 : (Polynomial.X ^ (∑ i, u i) - Polynomial.X ^ ∑ i, v i : Polynomial k) = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _
          ((Set.finite_singleton (0 : k)).infinite_compl.mono fun c hc => ?_)
        have : c ^ _ = c ^ _ := h1 (Units.mk0 c hc)
        simp [this]
      have h3 := congrArg Polynomial.natDegree (sub_eq_zero.1 h2)
      simp only [Polynomial.natDegree_X_pow] at h3
      simp only [n, Finset.sum_sub_distrib, sub_eq_zero]; exact_mod_cast h3
    have hz : ζ ≠ 0 := hζ.ne_zero ht.ne_zero
    have hc : (fun j : Fin m => Units.mk0 ζ hz ^ q ^ j.val) ∈ T := by
      have : dU (fun j : Fin m => Units.mk0 ζ hz ^ q ^ j.val) = x := Units.ext (by simp [diagUnit_val₂, hx])
      change dU _ ∈ A; rwa [this]
    have h4 : ζ ^ ∑ i : Fin m, q ^ i.val * u i = ζ ^ ∑ i : Fin m, q ^ i.val * v i := by
      simpa [χ, ← pow_mul, Finset.prod_pow_eq_pow_sum] using DFunLike.congr_fun e ⟨_, hc⟩
    have h5 : ((∑ i : Fin m, q ^ i.val * u i : ℕ) : ZMod t) = (∑ i : Fin m, q ^ i.val * v i : ℕ) := by
      rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
      exact (hζ.isOfFinOrder ht.ne_zero).pow_eq_pow_iff_modEq.1 h4
    have h6 := hR n hs hn t q ht ho (by
      push_cast at h5
      simp only [n, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      simpa [mul_comm] using h5)
    have := (Nat.le_of_dvd (Nat.pos_of_ne_zero (hR0 n hs hn)) h6).trans (Finset.le_sup (f := R) hB)
    omega
  have li := ((linearIndependent_monoidHom T k).comp (fun u : (dgp P).support => χ u)
    fun u v e => Subtype.ext (hinj u.2 v.2 e))
  have h0 : dgp P = 0 := by
    have := Fintype.linearIndependent_iff.1 li (fun u => (dgp P).coeff u) (funext fun b => by
      have := (hA _).1 b.2 P hP
      rw [diagUnit_val₂, ev_diag, eval_eq', ← Finset.sum_coe_sort] at this
      simpa [χ] using this)
    ext u
    by_contra h
    exact h (this ⟨u, mem_support_iff.2 h⟩)
  rw [diagUnit_val₂, ev_diag, h0, map_zero]

end LarsenPink
end
section

open scoped MatrixGroups Matrix
open Polynomial

namespace LarsenPink
variable {m : ℕ} {k : Type} [Field k]

theorem ev_map (M : Matrix (Fin m) (Fin m) k[X]) (s : k) (P : MvPolynomial (Fin m × Fin m) k) :
    ev (M.map (eval s)) P = (ev M P).eval s := by
  unfold ev
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, eval_add]
  | mul_X p ij hp => rw [map_mul, map_mul, hp]; simp

theorem limit_mem [Infinite k] {A : Subgroup (GL (Fin m) k)} {S} (hA : CutBy A S)
    (M : Matrix (Fin m) (Fin m) k[X]) (B : Set k) (hB : B.Finite)
    (h : ∀ s ∉ B, ∃ g ∈ A, g.val = M.map (eval s)) (g : GL (Fin m) k) (hg : g.val = M.map (eval 0)) :
    g ∈ A := by
  refine (hA g).2 fun P hP => ?_
  rw [hg, ev_map, eq_zero_of_infinite_isRoot (ev M P) (hB.infinite_compl.mono fun s hs => ?_), eval_zero]
  obtain ⟨g, hg, e⟩ := h s hs
  rw [Set.mem_ofPred_eq, IsRoot, ← ev_map, ← e]
  exact (hA g).1 hg P hP

noncomputable def tv0 (i j : Fin m) (h : i ≠ j) (c : k) : GL (Fin m) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection i j c)
    (by rw [Matrix.det_transvection_of_ne i j h]; exact one_ne_zero)

theorem elemTransvection_val (i j : Fin m) (h : i ≠ j) (c : k) : (tv0 i j h c).val = 1 + Matrix.single i j c := rfl

theorem exists_root [Infinite k] {A : Subgroup (GL (Fin m) k)} {S} (hA : CutBy A S)
    (hD : ∀ g, Mono g 1 → g ∈ A) {g : GL (Fin m) k} (hg : g ∈ A) {i j p : Fin m} (hij : i ≠ j)
    (hi : g.val i p ≠ 0) (hj : g⁻¹.val p j ≠ 0) (c : k) : tv0 i j hij c ∈ A := by
  classical
  set c' := c / (g.val i p * g⁻¹.val p j) with hc'
  let a : Fin m → ℕ := fun x => if x = i then 0 else if x = j then 2 else 1
  have ha : ∀ x, a x ≤ 2 := fun x => by simp only [a]; split_ifs <;> omega
  let M : Matrix (Fin m) (Fin m) k[X] := 1 + Matrix.of fun x y =>
    C (c' * g.val x p * g⁻¹.val p y) * X ^ (2 + a x - a y)
  have hQ : (1 + C c' * X ^ 2 : k[X]) * X ≠ 0 := mul_ne_zero (fun h => by
    simpa using congrArg (eval 0) h) X_ne_zero
  refine limit_mem hA M _ (finite_setOfPred_isRoot hQ) (fun s hs => ?_) _ ?_
  · simp only [Set.mem_ofPred_eq, IsRoot, eval_mul, eval_add, eval_one, eval_C, eval_pow, eval_X,
      mul_eq_zero, not_or] at hs
    let u := Units.mk0 s hs.2
    refine ⟨dU (fun x => u ^ a x) * (g * dU (fun x => if x = p then Units.mk0 _ hs.1 else 1) * g⁻¹) *
      dU (fun x => (u ^ a x)⁻¹), mul_mem (mul_mem (hD _ (monomial_diagUnit _)) (mul_mem (mul_mem hg
        (hD _ (monomial_diagUnit _))) (inv_mem hg))) (hD _ (monomial_diagUnit _)), ?_⟩
    have e1 : (dU (fun x => if x = p then Units.mk0 _ hs.1 else 1)).val =
        1 + Matrix.single p p (c' * s ^ 2) := by
      ext x y
      simp only [diagUnit_val₂, Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      by_cases h1 : x = y <;> by_cases h2 : x = p <;> simp_all [eq_comm]
    have e2 : g.val * (1 + Matrix.single p p (c' * s ^ 2)) * g⁻¹.val =
        1 + Matrix.of fun x y => c' * s ^ 2 * g.val x p * g⁻¹.val p y := by
      rw [mul_add, add_mul, mul_one, g.mul_inv]
      congr 1; ext x y
      rw [Matrix.mul_apply, Finset.sum_eq_single p] <;> simp +contextual [mul_comm]
    ext x y
    simp only [Units.val_mul, e1, e2, diagUnit_val₂, Matrix.mul_diagonal, Matrix.diagonal_mul, M,
      Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, u, Units.val_mk0, Matrix.one_apply]
    have := hs.2
    rw [pow_sub₀ _ hs.2 ((ha y).trans (by omega))]
    split_ifs with h
    · subst h; simp only [eval_one]; field_simp; ring
    · simp only [eval_zero]; field_simp; ring
  · ext x y
    simp only [elemTransvection_val, M, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, eval_add, eval_mul,
      eval_C, eval_pow, eval_X, Matrix.one_apply, Matrix.single_apply, apply_ite (eval (0 : k)),
      eval_one, eval_zero]
    congr 1
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      simp only [a, hij.symm, if_true, if_false, hc']; field_simp; simp
    · rw [zero_pow, mul_zero]
      simp only [a]; split_ifs <;> simp_all

theorem exists_col {g : GL (Fin m) k} (h : ¬ ∃ τ, Mono g τ) :
    ∃ i i' p, i ≠ i' ∧ g.val i p ≠ 0 ∧ g.val i' p ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (Matrix.det_apply g.val ▸ g.det_ne_zero)
  have := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_smul hτ)
  exact h ⟨τ, fun i j e => hc _ _ _ e.symm (this j (Finset.mem_univ _))⟩

theorem Mono.ne0 {g : GL (Fin m) k} {σ} (h : Mono g σ) (j : Fin m) : g.val (σ j) j ≠ 0 := fun e =>
  g.det_ne_zero (Matrix.det_eq_zero_of_column_eq_zero j fun i => by
    by_cases x : i = σ j
    · exact x ▸ e
    · exact h i j x)

theorem Mono.inv_ne0 {g : GL (Fin m) k} {σ} (h : Mono g σ) (j : Fin m) : g⁻¹.val j (σ j) ≠ 0 := fun e => by
  have := congrFun (congrFun g.inv_mul j) j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j) (fun b _ hb => by rw [h b j hb, mul_zero])
    (by simp), e] at this
  simp at this

theorem Mono.inv_apply_eq_zero_of_monomial {g : GL (Fin m) k} {σ} (h : Mono g σ) {i j : Fin m} (e : i ≠ j) :
    g⁻¹.val i (σ j) = 0 := by
  have := congrFun (congrFun g.inv_mul i) j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j) (fun b _ hb => by rw [h b j hb, mul_zero])
    (by simp), Matrix.one_apply_ne e] at this
  exact (mul_eq_zero.1 this).resolve_right (h.ne0 j)

theorem Mono.monomial_conj_elemTransvection {g : GL (Fin m) k} {σ} (h : Mono g σ) {i j : Fin m} (e : i ≠ j) (c : k) :
    g * tv0 i j e c * g⁻¹ =
      tv0 (σ i) (σ j) (σ.injective.ne e) (g.val (σ i) i * c * g⁻¹.val j (σ j)) := by
  refine Units.ext ?_
  simp only [Units.val_mul, elemTransvection_val, mul_add, add_mul, mul_one, g.mul_inv]
  congr 1; ext x y
  obtain ⟨y, rfl⟩ := σ.surjective y
  rw [Matrix.mul_apply, Finset.sum_eq_single j (by simp +contextual) (by simp), Matrix.mul_single_apply_same,
    Matrix.single_apply]
  split_ifs with w
  · obtain ⟨rfl, w⟩ := w; rw [w]
  · by_cases x1 : x = σ i
    · rw [h.inv_apply_eq_zero_of_monomial (i := j) (j := y) (fun e => w ⟨x1.symm, by rw [e]⟩), mul_zero]
    · rw [h _ _ x1]; simp

theorem elemTransvection_eq_commutator {i j l : Fin m} (a : i ≠ j) (b : j ≠ l) (c : i ≠ l) (x : k) :
    tv0 i l c x = tv0 i j a x * tv0 j l b 1 * (tv0 i j a x)⁻¹ * (tv0 j l b 1)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  refine Units.ext ?_
  simp [elemTransvection_val, mul_add, add_mul, Matrix.single_mul_single_of_ne, b.symm, c.symm]
  abel

theorem rootFull : RootFull := by
  intro m k _ A S φ σ hm hk hA hD hφ hM hσ ⟨g, hg, hn⟩
  classical
  let R : Fin m → Fin m → Prop := fun i j => ∀ (h : i ≠ j) (c : k), tv0 i j h c ∈ A
  obtain ⟨i, j, hij, h0⟩ : ∃ i j, i ≠ j ∧ R i j := by
    obtain ⟨i, i', p, hi, h1, h2⟩ := exists_col hn
    obtain ⟨j, hj⟩ : ∃ j, g⁻¹.val p j ≠ 0 := by
      by_contra h; push Not at h
      exact g⁻¹.det_ne_zero (Matrix.det_eq_zero_of_row_eq_zero p h)
    by_cases e : i = j
    · exact ⟨i', j, e ▸ hi.symm, fun h => exists_root hA hD hg h h2 hj⟩
    · exact ⟨i, j, e, fun h => exists_root hA hD hg h h1 hj⟩
  have h1 : ∀ x y, R x y → R (σ x) (σ y) := fun x y h e c => by
    have e' : x ≠ y := fun w => e (w ▸ rfl)
    have := mul_mem (mul_mem hφ (h e' (c / (φ.val (σ x) x * φ⁻¹.val y (σ y))))) (inv_mem hφ)
    rw [hM.monomial_conj_elemTransvection] at this
    convert this using 2
    have := hM.ne0 x; have := hM.inv_ne0 y
    field_simp
  have h2 : ∀ (n : ℕ) x y, R x y → R ((σ ^ n) x) ((σ ^ n) y) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro x y h; rw [pow_succ']; exact h1 _ _ (ih _ _ h)
  have h3 : ∀ x y z, R x y → R y z → R x z := fun x y z a b e c => by
    by_cases u : x = y
    · subst u; exact b e c
    by_cases v : y = z
    · subst v; exact a e c
    rw [elemTransvection_eq_commutator u v e]
    exact mul_mem (mul_mem (mul_mem (a _ _) (b _ _)) (inv_mem (a _ _))) (inv_mem (b _ _))
  have nf : ∀ x, σ x ≠ x := fun x e => by
    have := fun y => (hσ x y).eq_of_left e
    exact hij ((this i).symm.trans (this j))
  have hc : σ.IsCycle := ⟨i, nf i, fun y _ => hσ i y⟩
  have hs : σ.support = Finset.univ := Finset.eq_univ_of_forall fun x => by simpa using nf x
  have ho : orderOf σ = m := by rw [hc.orderOf, hs]; simp
  obtain ⟨a, ha⟩ := (hσ i j).exists_pow_eq'
  have hco : a.Coprime (orderOf σ) := by
    refine ((Nat.Prime.coprime_iff_not_dvd (by rw [ho]; exact hm)).2 fun h => hij ?_).symm
    rw [← ha.2, orderOf_dvd_iff_pow_eq_one.1 h]; rfl
  have h4 : ∀ x, R x ((σ ^ a) x) := fun x => by
    obtain ⟨n, -, rfl⟩ := (hσ i x).exists_pow_eq'
    have := h2 n _ _ h0
    rwa [← ha.2, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply] at this
  have h5 : ∀ (n : ℕ) x, R x (((σ ^ a) ^ n) x) := fun n => by
    induction n with
    | zero => intro x h; simp at h
    | succ n ih => intro x; rw [pow_succ']; exact h3 _ _ _ (ih x) (h4 _)
  have h6 : ∀ x y, R x y := fun x y => by
    obtain ⟨n, -, rfl⟩ := (hσ x y).exists_pow_eq'
    obtain ⟨b, hb⟩ := exists_pow_eq_self_of_coprime hco
    have := h5 (b * n) x
    rwa [pow_mul, hb] at this
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨z, hz, e⟩ := Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∃ z ∈ A, z.val = M) y.val y.det_ne_zero
    (fun D hD' => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hD',
      hD _ fun _ _ h => Matrix.diagonal_apply_ne _ h, rfl⟩)
    (fun t => ⟨_, h6 _ _ t.hij t.c, rfl⟩)
    (fun _ _ _ _ ⟨a, ha, e⟩ ⟨b, hb, e'⟩ => ⟨a * b, mul_mem ha hb, by rw [← e, ← e']; rfl⟩)
  rwa [← Units.ext e]

end LarsenPink
end
section

open scoped MatrixGroups Matrix NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace LarsenPink
open Matrix.ProjGenLinGroup
variable {m N : ℕ} {k : Type} [Field k]

def stab (r : IntegralPGLRepresentation m N) (W : Submodule k (Fin N → k)) : Subgroup (GL (Fin m) k) where
  carrier := {g | ∀ w ∈ W, (r.ρ k (mk g)).val *ᵥ w ∈ W}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb w hw => by
    rw [map_mul, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]; exact ha _ (hb w hw)
  inv_mem' := fun {a} ha w hw => by
    let f : W →ₗ[k] W := (Matrix.mulVecLin (r.ρ k (mk a)).val).restrict ha
    have c : ∀ v, (r.ρ k (mk a⁻¹)).val *ᵥ ((r.ρ k (mk a)).val *ᵥ v) = v := fun v => by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, ← map_mul]; simp
    have hf : Function.Injective f := fun x y e => Subtype.ext (by
      rw [← c x, ← c y]; exact congrArg _ (congrArg Subtype.val e))
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hf ⟨w, hw⟩
    have : w = (r.ρ k (mk a)).val *ᵥ v := (congrArg Subtype.val hv).symm
    rw [this, c]; exact v.2

theorem stab_cut (r : IntegralPGLRepresentation m N) (W : Submodule k (Fin N → k)) :
    ∃ S, CutBy (stab r W) S ∧ ∀ P ∈ S, P.totalDegree ≤
      Finset.univ.sup fun ab : Fin N × Fin N => (r.P ab.1 ab.2).totalDegree := by
  classical
  let Q : Module.Dual k (Fin N → k) → (Fin N → k) → MvPolynomial (Fin m × Fin m) k := fun φ w =>
    ∑ a, ∑ b, MvPolynomial.C (φ (Pi.single a 1) * w b) * (r.P a b).map (Int.castRingHom k)
  have hQ : ∀ φ w (g : GL (Fin m) k),
      ev g.val (Q φ w) = φ ((r.ρ k (mk g)).val *ᵥ w) * g.val.det ^ r.e := fun φ w g => by
    have : ∀ a b, MvPolynomial.aeval (fun ij : Fin m × Fin m => g.val ij.1 ij.2)
        ((r.P a b).map (Int.castRingHom k)) = (r.ρ k (mk g)).val a b * g.val.det ^ r.e := fun a b => by
      rw [r.spec]; exact MvPolynomial.aeval_map_algebraMap k _ _
    rw [LinearMap.pi_apply_eq_sum_univ φ]
    simp only [ev, Q, map_sum, map_mul, this, MvPolynomial.aeval_C, Matrix.mulVec, dotProduct,
      Finset.sum_mul, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show (fun j => if a = j then (1 : k) else 0) = Pi.single a 1 from
      funext fun j => by simp [Pi.single_apply, eq_comm]]
    ring
  refine ⟨{P | ∃ φ ∈ W.dualAnnihilator, ∃ w ∈ W, P = Q φ w}, fun g => ⟨?_, fun h w hw => ?_⟩, ?_⟩
  · rintro h _ ⟨φ, hφ, w, hw, rfl⟩
    rw [hQ, (Submodule.mem_dualAnnihilator φ).1 hφ _ (h w hw), zero_mul]
  · refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun φ hφ => ?_
    have := h _ ⟨φ, hφ, w, hw, rfl⟩
    rw [hQ] at this
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ g.det_ne_zero)
  · rintro _ ⟨φ, -, w, -, rfl⟩
    refine MvPolynomial.totalDegree_finsetSum_le fun a _ =>
      MvPolynomial.totalDegree_finsetSum_le fun b _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _)) ?_
    exact Finset.le_sup (f := fun ab : Fin N × Fin N => (r.P ab.1 ab.2).totalDegree)
      (Finset.mem_univ (a, b))

theorem cyc_of {t q : ℕ} {ζ : k} {x φ : GL (Fin m) k} [NeZero m] (ht : t.Prime)
    (ho : orderOf (q : ZMod t) = m) (hζ : IsPrimitiveRoot ζ t)
    (hx : x.val = Matrix.diagonal fun j => ζ ^ q ^ j.val) (h : φ * x * φ⁻¹ = x ^ q) :
    (Function.Injective fun i : Fin m => ζ ^ q ^ i.val) ∧
      Mono φ (Equiv.addRight (1 : Fin m))⁻¹ := by
  have fo : IsOfFinOrder (q : ZMod t) := orderOf_pos_iff.1 (ho ▸ NeZero.pos m)
  have key : ∀ a b : ℕ, ζ ^ q ^ a = ζ ^ q ^ b ↔ a ≡ b [MOD m] := fun a b => by
    rw [(hζ.isOfFinOrder ht.ne_zero).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf,
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, fo.pow_eq_pow_iff_modEq, ho]
  refine ⟨fun i j e => Fin.ext (((key _ _).1 e).eq_of_lt_of_lt i.2 j.2), fun i j hij => ?_⟩
  have e0 : φ * x = x ^ q * φ := by rw [← h]; group
  have e : (φ.val * x.val) i j = ((x ^ q).val * φ.val) i j := by rw [← Units.val_mul, e0]; rfl
  rw [Units.val_pow_eq_pow_val, hx, Matrix.diagonal_pow,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.pow_apply, ← pow_mul, ← pow_succ, mul_comm] at e
  by_contra h0
  have := (key _ _).1 (mul_right_cancel₀ h0 e)
  refine hij ((Equiv.eq_symm_apply _).2 (Fin.ext ?_))
  rw [Equiv.coe_addRight, Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← this, Nat.mod_eq_of_lt j.2]

theorem sameCycle_add [NeZero m] (i j : Fin m) : Equiv.Perm.SameCycle (Equiv.addRight (1 : Fin m))⁻¹ i j := by
  refine Equiv.Perm.sameCycle_inv.2 ⟨((j - i).val : ℕ), ?_⟩
  have : ∀ n : ℕ, (Equiv.addRight (1 : Fin m) ^ n) i = i + Fin.ofNat m n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; change i + Fin.ofNat m n + 1 = _; rw [add_assoc]; congr 1; ext; simp [Fin.val_add]
  rw [zpow_natCast, this]
  simp

theorem groupMain (h : LarsenPinkRecognition) (h5 : FrobCl) (h7 : Fin7) (hm : m.Prime) (h2 : m ≠ 2) :
    ∃ J, GroupMain m J := by
  obtain ⟨N, r, hr⟩ := h m hm.two_le
  obtain ⟨J, hJ⟩ := torusFull m _ hm
  refine ⟨J, fun l t q k _ _ _ Γ x φ ζ hl hfin hΓ ht h1 h23 ho hζ hx hxΓ hφ hc hn => ?_⟩
  have : NeZero m := ⟨hm.ne_zero⟩
  have h3 : 3 ≤ m := by have := hm.two_le; omega
  obtain ⟨inj, mo⟩ := cyc_of ht ho hζ hx hc
  have hxm : Mono x 1 := fun i j e => by rw [hx]; exact Matrix.diagonal_apply_ne _ e
  have hxi : Function.Injective fun i => x.val i i := by simpa [hx] using inj
  have hxt : x ^ t = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hx, Matrix.diagonal_pow, Units.val_one, ← Matrix.diagonal_one]
    congr 1; funext j; rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  have hmt : m < t := lt_trans ((Nat.lt_pow_self (by norm_num)).trans_le
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow two_ne_zero m))) h23
  obtain ⟨-, F, hF, hs, l1, l2⟩ := hr k (Γ.map mk)
    (Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)) fun W hW g => by
      obtain ⟨S, hS, hd⟩ := stab_cut r W
      have le : Γ ≤ stab r W := fun g hg => hW _ ⟨g, hg, rfl⟩
      have z : Subgroup.center _ ≤ stab r W := fun g hg w hw => by simpa [mk_eq_one.2 hg] using hw
      have := rootFull m k _ S φ _ hm inferInstance hS
        (hJ k _ S t q ζ x hS hd z inferInstance ht h1 ho hζ hx (le hxΓ)) (le hφ) mo sameCycle_add
        (hn.imp fun g hg => ⟨le hg.1, hg.2⟩)
      obtain ⟨g, rfl⟩ := mk_surjective g
      exact (this ▸ Subgroup.mem_top g : g ∈ stab r W)
  obtain ⟨f, F', Y, hf, hK, hY⟩ := h5 m l k F x t h3 hl hfin hF ht hmt hxt hxm hxi (l2 ⟨x, hxΓ, rfl⟩)
  exact h7 m l f t k F F' Γ x Y h3 (hm.odd_of_ne_two h2) hl hf hK hY ht h23 hxΓ hxt hxm hxi hs l1 l2

theorem prop92_of {J : ℕ} (hG : GroupMain m J) (hA : GalPart) (hm : m.Prime) (h2 : m ≠ 2)
    (W : World m) (C : W.GaloisRepCompatibility) (he : World.Stable W.eta) (h1 : TameRatio m W.cris W.eta)
    (hp : PotCrystallineBecomesCrystalline W) : TensorProductLifting.ResidualImageStructure W J := by
  intro D ok b π hπ l _ ι
  obtain ⟨i, X, g, φ, ζ, hg, hφ, hζ, hx, hc, hn⟩ :=
    hA m W hm h2 C he h1 hp D ok (fun i => (b i).2) π hπ l ι
  have hr := C.isRep hπ.1 ι (l := l)
  let ρ : Gal (D.F ⊔ D.E₀) →* GL (Fin m) (kl l) :=
    MonoidHom.mk' (fun g => red (W.r π l ι) g) fun a b => hr.1.red a a.2 b b.2
  have hΓ : (ρ.range : Set _) = red (W.r π l ι) '' Gal (D.F ⊔ D.E₀) := (Set.image_eq_range (red (W.r π l ι)) (Gal (D.F ⊔ D.E₀))).symm
  have fΓ := GaloisComparison.fin_im hπ.1.fd hr hΓ
  have mem : ∀ a ∈ Gal (D.F ⊔ D.E₀), X * red (W.r π l ι) a * X⁻¹ ∈
      ρ.range.map (MulAut.conj X).toMonoidHom := fun a ha => ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  obtain ⟨f, F', N₀, Y, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    hG l (D.t i) (D.q i) (kl l) (ρ.range.map (MulAut.conj X).toMonoidHom) _ _ ζ Fact.out
      (fun c => by
        obtain ⟨n, hn, e⟩ := GaloisComparison.fin_order_kl c
        exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero (by
          rintro rfl; exact (Fact.out : l.Prime).ne_one (by simpa using hn)), e⟩)
      (Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)) (ok.tp i) (b i).1 (b i).2
      (ok.ord i) hζ hx (mem g hg) (mem φ hφ) (by
        rw [conj_pow, ← hc, hr.1.red _ (mul_mem hφ hg) _ (inv_mem hφ), hr.1.red _ hφ _ hg,
          hr.1.red.inv hφ]
        group) (by obtain ⟨h, hh, hn⟩ := hn; exact ⟨_, mem h hh, hn⟩)
  have e : (ρ.range.map (MulAut.conj X).toMonoidHom).map (MulAut.conj Y).toMonoidHom =
      ρ.range.map (MulAut.conj (Y * X)).toMonoidHom := by
    rw [Subgroup.map_map]; congr 1; ext1 a; simp [mul_assoc]
  rw [e] at a4 a5
  exact ⟨f, F', N₀, ρ.range, _, _, Y * X, a1, a2, a3, hΓ, rfl, le_rfl,
    fun _ a _ b => mul_mem (mul_mem a b) (inv_mem a), a4, a5, a6, a7, a8, i, a9⟩

end LarsenPink
end
section

open scoped MatrixGroups Matrix
open Polynomial

namespace LarsenPink
variable {m l : ℕ} {k : Type} [Field k]

theorem iter_period {α : Type} (T : α → α) (hT : Function.Injective T) (S : Set α) (hS : S.Finite)
    (x : α) (h : ∀ n, T^[n] x ∈ S) : ∃ N, 0 < N ∧ T^[N] x = x := by
  obtain ⟨a, b, hab, e⟩ := hS.exists_lt_map_eq_of_forall_mem h
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
  refine ⟨c + 1, by omega, (hT.iterate a) ?_⟩
  rw [← Function.iterate_add_apply, ← add_assoc, ← e]

theorem fin_roots (Q : ℕ) (hQ : 1 < Q) : {x : k | x ^ Q = x}.Finite := by
  have h : (X ^ Q - X : k[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k hQ
  refine (Set.toFinite ((X ^ Q - X : k[X]).rootSet k)).subset fun x hx => ?_
  rw [mem_rootSet_of_ne h]
  simpa [sub_eq_zero] using hx

theorem pow_iter (x : k) (Q s : ℕ) (h : x ^ Q = x) : x ^ Q ^ s = x := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ, pow_mul, ih, h]

theorem ex_deg [CharP k l] (hl : l.Prime) (ho : ∀ c : kˣ, IsOfFinOrder c) (x : k) :
    ∃ r, 0 < r ∧ x ^ l ^ r = x := by
  haveI := Fact.mk hl
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, one_pos, by simp [hl.ne_zero]⟩
  have hf : (Set.range fun n : ℕ => x ^ n).Finite := by
    have := ((ho (Units.mk0 x hx)).finite_powers).image Units.val
    refine this.subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, by simp⟩
  obtain ⟨N, h0, h⟩ := iter_period (frobenius k l) (frobenius k l).injective _ hf x
    (fun n => ⟨l ^ n, by rw [iterate_frobenius]⟩)
  exact ⟨N, h0, by rw [← iterate_frobenius]; exact h⟩

theorem ex_fin [CharP k l] (hl : l.Prime) (ho : ∀ c : kˣ, IsOfFinOrder c)
    (A : Matrix (Fin m) (Fin m) k) :
    ∃ L : Subring k, {M : Matrix (Fin m) (Fin m) k | ∀ i j, M i j ∈ L}.Finite ∧
      ∀ i j, A i j ∈ L := by
  haveI := Fact.mk hl
  choose r h0 hr using ex_deg hl ho
  set R := ∏ p : Fin m × Fin m, r (A p.1 p.2)
  have hR : 0 < R := Finset.prod_pos fun p _ => h0 _
  refine ⟨(iterateFrobenius k l R).eqLocus (RingHom.id k), ?_, fun i j => ?_⟩
  · have := fin_roots (k := k) (l ^ R) (Nat.one_lt_pow hR.ne' hl.one_lt)
    exact Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => this
  · obtain ⟨s, hs⟩ : r (A i j) ∣ R := Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))
    show A i j ^ l ^ R = A i j
    rw [hs, pow_mul]
    exact pow_iter _ _ _ (hr _)

theorem mul_mem_mat (L : Subring k) {A B : Matrix (Fin m) (Fin m) k} (hA : ∀ i j, A i j ∈ L)
    (hB : ∀ i j, B i j ∈ L) (i j) : (A * B) i j ∈ L := by
  rw [Matrix.mul_apply]
  exact L.sum_mem fun c _ => L.mul_mem (hA _ _) (hB _ _)

theorem one_mem_mat (L : Subring k) (i j) : (1 : Matrix (Fin m) (Fin m) k) i j ∈ L := by
  rw [Matrix.one_apply]
  split_ifs
  exacts [L.one_mem, L.zero_mem]

theorem gl_fin_order [CharP k l] (hl : l.Prime) (ho : ∀ c : kˣ, IsOfFinOrder c)
    (Z : GL (Fin m) k) : ∃ s, 0 < s ∧ Z ^ s = 1 := by
  obtain ⟨L, hL, hZ⟩ := ex_fin hl ho Z.val
  obtain ⟨N, h0, h⟩ := iter_period (fun g : GL (Fin m) k => Z * g) (mul_right_injective Z)
    (Units.val ⁻¹' _) (hL.preimage Units.val_injective.injOn) 1 (fun n => by
      induction n with
      | zero => exact one_mem_mat L
      | succ n ih => rw [Function.iterate_succ_apply']; exact mul_mem_mat L hZ ih)
  exact ⟨N, h0, by simpa using h⟩

theorem add_poly [IsAlgClosed k] [CharP k l] (hl : l.Prime) (f N : ℕ) (hf : 0 < f) (hN : 0 < N)
    (a : ℕ → k) (h : ∀ c : k, c ^ (l ^ f) ^ N = c →
      ∑ i ∈ Finset.range N, a i * c ^ (l ^ f) ^ i = 0) : a 0 = 0 := by
  haveI := Fact.mk hl
  have hq : 1 < l ^ f := Nat.one_lt_pow hf.ne' hl.one_lt
  have hQ : 1 < (l ^ f) ^ N := Nat.one_lt_pow hN.ne' hq
  set p : k[X] := ∑ i ∈ Finset.range N, C (a i) * X ^ (l ^ f) ^ i with hp
  have hd : p.natDegree < (l ^ f) ^ N := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := (l ^ f) ^ (N - 1))
      fun i hi => (natDegree_C_mul_X_pow_le _ _).trans ?_) (Nat.pow_lt_pow_right hq (by omega))
    exact Nat.pow_le_pow_right hq.le (by have := Finset.mem_range.1 hi; omega)
  have h0 : (X ^ (l ^ f) ^ N - X : k[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k hQ
  have hs : (X ^ (l ^ f) ^ N - X : k[X]).Separable :=
    galois_poly_separable l _ (dvd_pow (dvd_pow_self l hf.ne') hN.ne')
  have hc := card_rootSet_eq_natDegree (K := k) hs (IsAlgClosed.splits _)
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq k hQ] at hc
  have hz : p = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
      (f := fun x : (X ^ (l ^ f) ^ N - X : k[X]).rootSet k => (x : k)) Subtype.val_injective
      (fun x => ?_) (by rw [hc]; exact hd)
    have := (mem_rootSet_of_ne h0).1 x.2
    simpa [hp, eval_finset_sum] using h x (by simpa [sub_eq_zero] using this)
  have := congrArg (coeff · 1) hz
  simp only [hp, finset_sum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single 0] at this
  · simpa using this
  · intro b _ hb
    rw [if_neg (Nat.one_lt_pow hb hq).ne, mul_zero]
  · simp [hN.ne']

theorem basis_mat (S : Set (Fin m → k)) (h : Submodule.span k S = ⊤) :
    ∃ Y : GL (Fin m) k, ∀ j, (fun i => Y.val i j) ∈ S := by
  obtain ⟨b, hb, hs, hi⟩ := exists_linearIndependent k S
  let B : Module.Basis b k (Fin m → k) := Module.Basis.mk hi (by simp [hs, h])
  let B' := B.reindex (B.indexEquiv (Pi.basisFun k (Fin m)))
  haveI := (Pi.basisFun k (Fin m)).invertibleToMatrix B'
  refine ⟨unitOfInvertible ((Pi.basisFun k (Fin m)).toMatrix B'), fun j => hb ?_⟩
  have : (fun i => (Pi.basisFun k (Fin m)).toMatrix B' i j) = B' j := by
    ext i; simp [Module.Basis.toMatrix_apply]
  show (fun i => (Pi.basisFun k (Fin m)).toMatrix B' i j) ∈ b
  rw [this]
  simp [B', B]

end LarsenPink
end
section

open scoped MatrixGroups Matrix
open Module

namespace LarsenPink
variable {m l : ℕ} {k : Type} [Field k]

theorem lang_lin [IsAlgClosed k] [CharP k l] (hl : l.Prime) (ho : ∀ c : kˣ, IsOfFinOrder c)
    (f : ℕ) (hf : 0 < f) (X : GL (Fin m) k) :
    ∃ Y : GL (Fin m) k, X.val * Y.val.map (· ^ l ^ f) = Y.val := by
  have := Fact.mk hl
  let φ := iterateFrobenius k l f
  let T : Matrix (Fin m) (Fin m) k → Matrix (Fin m) (Fin m) k := fun Y => X.val * Y.map φ
  have hT : Function.Injective T := fun A B h =>
    Matrix.map_injective φ.injective (X.isUnit.mul_left_cancel h)
  obtain ⟨L, hL, hX⟩ := ex_fin hl ho X.val
  obtain ⟨N, h0, hN⟩ := iter_period T hT _ hL 1 (fun n => by
    induction n with
    | zero => exact one_mem_mat L
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mul_mem_mat L hX fun i j => L.pow_mem (ih i j) _)
  let S : Set (Fin m → k) := {v | X.val *ᵥ (φ ∘ v) = v}
  have hM : ∀ c : k, c ^ (l ^ f) ^ N = c → ∀ j,
      (∑ i ∈ Finset.range N, c ^ (l ^ f) ^ i • fun a => T^[i] 1 a j) ∈ S := by
    intro c hc j
    have e : ∀ i, X.val *ᵥ (φ ∘ (c ^ (l ^ f) ^ i • fun a => T^[i] 1 a j)) =
        c ^ (l ^ f) ^ (i + 1) • fun a => T^[i + 1] 1 a j := by
      intro i
      ext a
      rw [Function.iterate_succ_apply', pow_succ, pow_mul]
      simp [T, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, φ,
        iterateFrobenius_def, mul_pow, mul_left_comm]
    have e2 : φ ∘ (∑ i ∈ Finset.range N, c ^ (l ^ f) ^ i • fun a => T^[i] 1 a j) =
        ∑ i ∈ Finset.range N, φ ∘ (c ^ (l ^ f) ^ i • fun a => T^[i] 1 a j) := by
      ext a
      simp [map_sum, Finset.sum_apply]
    show X.val *ᵥ _ = _
    rw [e2, Matrix.mulVec_sum]
    simp only [e]
    have e3 := Finset.sum_range_succ' (fun i => c ^ (l ^ f) ^ i • fun a => T^[i] 1 a j) N
    rw [Finset.sum_range_succ, hN, hc] at e3
    simp only [pow_zero, pow_one, Function.iterate_zero, id] at e3
    exact (add_right_cancel e3).symm
  have hS : Submodule.span k S = ⊤ := by
    by_contra h
    obtain ⟨u, hu, hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    refine hu ((Pi.basisFun k (Fin m)).ext fun j => ?_)
    have := add_poly hl f N hf h0 (fun i => u fun a => T^[i] 1 a j) fun c hc => by
      have := hk (Submodule.subset_span (hM c hc j))
      simpa [map_sum, mul_comm] using this
    rw [LinearMap.zero_apply, ← this]
    congr 1
    ext a
    simp [Matrix.one_apply, Pi.single_apply]
  obtain ⟨Y, hY⟩ := basis_mat S hS
  refine ⟨Y, ?_⟩
  ext a j
  exact congrFun (hY j) a

theorem herm_basis {K : Type} [Field K] (c : K →+* K) (z : K) (hz : c z ≠ z) (d : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (B : V → V →ₗ[K] K),
      (∀ x y, B y x = c (B x y)) → finrank K V = d →
      ∃ v : Basis (Fin d) K V, ∀ i j, i ≠ j → B (v i) (v j) = 0 := by
  induction d with
  | zero => exact fun V _ _ _ B _ hd => ⟨basisOfFinrankZero hd, fun i => i.elim0⟩
  | succ d ih =>
    intro V _ _ _ B hB hd
    by_cases hx : ∀ x, B x x = 0
    · have h1 : ∀ x y, B x y + B y x = 0 := fun x y => by
        have := hx (x + y)
        rw [map_add, hB x (x + y), hB y (x + y), map_add (B x), map_add (B y), hx, hx, zero_add,
          add_zero, ← hB, ← hB, add_comm] at this
        exact this
      refine ⟨finBasisOfFinrankEq K V hd, fun i j _ => ?_⟩
      generalize finBasisOfFinrankEq K V hd i = x
      generalize finBasisOfFinrankEq K V hd j = y
      have h2 := h1 x (z • y)
      rw [hB x (z • y), map_smul, smul_eq_mul, map_mul, ← hB] at h2
      have h3 : (c z - z) * B x y = 0 := by linear_combination c z * h1 x y - h2
      exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hz)
    push Not at hx
    obtain ⟨x, hx⟩ := hx
    have h0 : B x ≠ 0 := fun h => hx (by simp [h])
    have hk := Module.Dual.finrank_ker_add_one_of_ne_zero h0
    obtain ⟨v, hv⟩ := ih (LinearMap.ker (B x)) (fun y => (B y).domRestrict _)
      (fun _ _ => hB _ _) (by omega)
    let b := Basis.mkFinCons x v
      (fun a y hy e => by
        have := congrArg (B x) e
        rw [map_add, map_smul, LinearMap.mem_ker.1 hy, add_zero, map_zero] at this
        exact (smul_eq_zero.1 this).resolve_right hx)
      (fun y => ⟨-B x y / B x x, by simp [hx]⟩)
    refine ⟨b, fun i j => ?_⟩
    rw [Basis.coe_mkFinCons]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij <;>
      simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
    · exact (hij rfl).elim
    · exact (v j).2
    · rw [hB, show B x _ = 0 from (v i).2, map_zero]
    · exact hv i j fun h => hij (by rw [h])

theorem herm_mat {K : Type} [Field K] (c : K →+* K) (hc : ∀ x, c (c x) = x) (z : K) (hz : c z ≠ z)
    (A : Matrix (Fin m) (Fin m) K) (hA : ∀ i j, A j i = c (A i j)) :
    ∃ P : GL (Fin m) K, ∀ i j, i ≠ j → ((P.val.map c)ᵀ * A * P.val) i j = 0 := by
  obtain ⟨v, hv⟩ := herm_basis c z hz m (Fin m → K)
    (fun x => ∑ i, ∑ j, (c (x i) * A i j) • LinearMap.proj j) (fun x y => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
        map_sum, map_mul, hc, ← hA]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring) (by simp)
  have := (Pi.basisFun K (Fin m)).invertibleToMatrix v
  refine ⟨unitOfInvertible ((Pi.basisFun K (Fin m)).toMatrix v), fun i j h => ?_⟩
  rw [← hv i j h]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp [Matrix.mul_apply, Basis.toMatrix_apply, Finset.sum_mul]

end LarsenPink
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace LarsenPink
variable {m : ℕ} {k : Type} [Field k]

lemma gal_mono_col {g : GL (Fin m) k} {τ : Equiv.Perm (Fin m)} (h : Mono g τ) (j : Fin m) :
    g.val (τ j) j ≠ 0 := fun h0 =>
  (Matrix.isUnits_det_units g).ne_zero (Matrix.det_eq_zero_of_column_eq_zero j fun i => by
    by_cases e : i = τ j
    · rw [e, h0]
    · exact h i j e)

lemma gal_mono_uniq {g : GL (Fin m) k} {τ τ' : Equiv.Perm (Fin m)} (h : Mono g τ) (h' : Mono g τ') :
    τ = τ' := Equiv.ext fun j => by_contra fun e => gal_mono_col h j (h' _ j e)

lemma gal_mono_one : Mono (1 : GL (Fin m) k) 1 := fun _ _ e => Matrix.one_apply_ne e

lemma gal_mono_mul {g g' : GL (Fin m) k} {τ τ' : Equiv.Perm (Fin m)} (h : Mono g τ)
    (h' : Mono g' τ') : Mono (g * g') (τ * τ') := fun i j e => by
  rw [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a = τ' j
  · rw [h i a (by rwa [ha]), zero_mul]
  · rw [h' a j ha, mul_zero]

lemma gal_mono_pow {g : GL (Fin m) k} {τ : Equiv.Perm (Fin m)} (h : Mono g τ) (n : ℕ) :
    Mono (g ^ n) (τ ^ n) := by
  induction n with
  | zero => simpa using gal_mono_one
  | succ n ih => rw [pow_succ, pow_succ]; exact gal_mono_mul ih h

lemma gal_mono_vec {g : GL (Fin m) k} {τ : Equiv.Perm (Fin m)} (h : Mono g τ) (j : Fin m) :
    g.val *ᵥ Pi.single j 1 = g.val (τ j) j • Pi.single (τ j) 1 := by
  ext i
  by_cases e : i = τ j
  · simp [e]
  · simp [e, h i j e]

lemma gal_diag_comm {g g' : GL (Fin m) k} (h : Mono g 1) (h' : Mono g' 1) : g * g' = g' * g := by
  have d : ∀ x : GL (Fin m) k, Mono x 1 → x.val = Matrix.diagonal fun i => x.val i i := fun x hx => by
    ext i j
    by_cases e : i = j
    · simp [e]
    · simp [e, hx i j e]
  ext1
  rw [Units.val_mul, Units.val_mul, d g h, d g' h', Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  simp only [mul_comm]

lemma gal_root_of_vec {A : Matrix (Fin m) (Fin m) k} {v : Fin m → k} {μ : k} (hv : v ≠ 0)
    (h : A *ᵥ v = μ • v) : A.charpoly.IsRoot μ := by
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (by simpa using h), hv⟩

lemma galois_exists_conj_diagonal_of_distinct_roots (hm : 1 ≤ m) (g : GL (Fin m) k) (μ : Fin m → k) (hμ : Function.Injective μ)
    (h : ∀ j, g.val.charpoly.IsRoot (μ j)) :
    ∃ X : GL (Fin m) k, (X * g * X⁻¹).val = Matrix.diagonal μ := by
  obtain ⟨u, hu⟩ := ImprimitiveImage.eigenbasis (Matrix.toLin' g.val) μ hm (by simp) hμ fun j => by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']; exact h j
  let b := Pi.basisFun k (Fin m)
  let Y : GL (Fin m) k := ⟨b.toMatrix u, u.toMatrix b, b.toMatrix_mul_toMatrix_flip u,
    u.toMatrix_mul_toMatrix_flip b⟩
  have e : g.val * Y.val = Y.val * Matrix.diagonal μ := by
    ext i j
    have := congrFun (hu j) i
    simp only [Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_diagonal, mul_comm]
    simpa [Y, b, Module.Basis.toMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  refine ⟨Y⁻¹, ?_⟩
  rw [inv_inv, Units.val_mul, Units.val_mul, mul_assoc, e, ← mul_assoc, Units.inv_mul, one_mul]

lemma gal_mono_ratio [IsAlgClosed k] {l : ℕ} [CharP k l] (hl : m < l) {g : GL (Fin m) k}
    {τ : Equiv.Perm (Fin m)} (h : Mono g τ)
    (H : ∀ μ μ' : k, g.val.charpoly.IsRoot μ → g.val.charpoly.IsRoot μ' → ∀ c : ℕ, 0 < c → c ≤ m →
      μ ^ c = μ' ^ c → μ = μ') : τ = 1 := by
  ext1 j
  set c := Function.minimalPeriod τ j with hc
  have c0 : 0 < c := Function.minimalPeriod_pos_of_mem_periodicPts
    (τ.injective.mem_periodicPts j)
  have cm : c ≤ m := by simpa using Function.minimalPeriod_le_card (f := τ) (x := j)
  have cj : (τ ^ c) j = j := by
    rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have ck : (c : k) ≠ 0 := fun e =>
    absurd (Nat.le_of_dvd c0 ((CharP.cast_eq_zero_iff k l c).1 e)) (by omega)
  have : NeZero (c : k) := ⟨ck⟩
  have : NeZero c := ⟨c0.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k c
  have e1 := gal_mono_vec (gal_mono_pow h c) j
  have a0 := gal_mono_col (gal_mono_pow h c) j
  rw [cj] at e1 a0
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq ((g ^ c).val j j) c0
  have β0 : β ≠ 0 := by rintro rfl; exact a0 (by rw [← hβ, zero_pow c0.ne'])
  let u : ℕ → Fin m → k := fun i => β⁻¹ ^ i • ((g ^ i).val *ᵥ Pi.single j 1)
  have u0 : u 0 = Pi.single j 1 := by
    simp only [u, pow_zero, one_smul, Units.val_one, Matrix.one_mulVec]
  let R : ℕ → Fin m → k := fun n => ∑ i ∈ Finset.range c, (ω ^ n) ^ i • u i
  have hn : ∀ n, (ω ^ n) ^ c = 1 := fun n => by rw [pow_right_comm, hω.pow_eq_one, one_pow]
  have eig : ∀ n, g.val *ᵥ R n = (β / ω ^ n) • R n := fun n => by
    have e2 := resolv_eig u (β⁻¹ • Matrix.toLin' g.val).toAddMonoidHom (hn n)
      (by rw [u0]; simp only [u, e1, smul_smul, ← hβ, ← mul_pow, inv_mul_cancel₀ β0]; simp)
      (fun i => by
        simp only [u, LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply, map_smul,
          Matrix.toLin'_apply, Matrix.mulVec_mulVec, pow_succ', Units.val_mul, smul_smul]
        congr 1; ring)
    have w0 : ω ^ n ≠ 0 := pow_ne_zero _ (hω.ne_zero c0.ne')
    change ω ^ n • β⁻¹ • (g.val *ᵥ R n) = R n at e2
    rw [← congrArg ((β / ω ^ n) • ·) e2]
    simp only [smul_smul]
    rw [show β / ω ^ n * (ω ^ n * β⁻¹) = 1 by field_simp, one_smul]
  have sum : ∑ n ∈ Finset.range c, R n = (c : k) • u 0 := resolv_sum u hω c0
  have ex : ∃ μ : k, ∀ n, g.val *ᵥ R n = μ • R n := by
    by_cases z : ∀ n, R n = 0
    · exact ⟨0, fun n => by simp [z n]⟩
    · push Not at z
      obtain ⟨n₀, z⟩ := z
      refine ⟨β / ω ^ n₀, fun n => ?_⟩
      by_cases z' : R n = 0
      · simp [z']
      · rw [eig n, H _ _ (gal_root_of_vec z' (eig n)) (gal_root_of_vec z (eig n₀)) c c0 cm
          (by rw [div_pow, div_pow, hn, hn])]
  obtain ⟨μ, hμ⟩ := ex
  have e3 : g.val *ᵥ ((c : k) • u 0) = μ • ((c : k) • u 0) := by
    rw [← sum, Matrix.mulVec_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun n _ => hμ n
  by_contra ne
  rw [u0, Matrix.mulVec_smul, gal_mono_vec h] at e3
  have e4 := congrFun e3 (τ j)
  have ne' : τ j ≠ j := ne
  simp [ne', ck, gal_mono_col h j] at e4

end LarsenPink
end
section

open scoped NumberField Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace LarsenPink
variable {m l : ℕ} [Fact l.Prime] {P : Ideal Zb}

noncomputable def galHom {M : Type} [Group M] {H : Subgroup G} {r : G → M} (h : IsHom H r) : H →* M :=
  MonoidHom.mk' (fun g => r g) fun a b => h a a.2 b b.2

lemma gal_cut {k N : Fld} (fd : FiniteDimensional ℚ N) {A : Type} [Group A] [Finite A] {σ : G → A}
    (h : IsHom (Gal k) σ) (hN : ∀ g ∈ Gal N, g ∈ Gal k ∧ σ g = 1) :
    ∃ Ω : Fld, FiniteDimensional ℚ Ω ∧ k ≤ Ω ∧ k.relfinrank Ω ≤ Nat.card A ∧
      ∀ g ∈ Gal k, g ∈ Gal Ω ↔ σ g = 1 := by
  let ξ := galHom h
  let H : Subgroup G := ξ.ker.map (Gal k).subtype
  have hH : IsOpen (H : Set G) := Subgroup.isOpen_mono (H₁ := Gal N)
    (fun g hg => ⟨⟨g, (hN g hg).1⟩, (hN g hg).2, rfl⟩) (isOpen_Gal N)
  let k' : Fld := IntermediateField.fixedField H
  have e : Gal k' = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  have hm : ∀ g : Gal k, (g : G) ∈ Gal k' ↔ ξ g = 1 := fun g => by
    rw [e]; simp [H]
  have hs : (Gal k').subgroupOf (Gal k) = ξ.ker := by
    ext g; exact hm g
  have hle : k ≤ k' := fun x hx => by
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨g, -, rfl⟩; exact mem_Gal.1 g.2 x hx
  have fd' : FiniteDimensional ℚ k' :=
    (InfiniteGalois.isOpen_iff_finite k').1 (by change IsOpen (Gal k' : Set G); rwa [e])
  refine ⟨k', fd', hle, ?_, fun g hg => hm ⟨g, hg⟩⟩
  rw [(relfinrank_eq hle).1, Subgroup.relIndex, hs, Subgroup.index_ker]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

lemma gal_index (h : TameStruct) {p t : ℕ} (hP : P.IsMaximal) (hp : p.Prime) (hpP : (p : Zb) ∈ P)
    (ht : t.Coprime p) {A : Type} [CommRing A] {θ : G → Aˣ} (T : Tame P t θ) {k : Fld}
    (hk : ∀ g ∈ Ine P, g ∈ Gal k ↔ θ g = 1) {s : G} (hs : Gen P p s) :
    (Gal k).relIndex (Ine P) ∣ t ∧ s ^ (Gal k).relIndex (Ine P) ∈ Gal k := by
  obtain ⟨a, b, -, N, fd, hN⟩ := T
  have z := ((h P p hP hp hpP).2 _ t θ N ht a (fun g _ => b g) fd hN).1 s hs
  have e1 : (Gal k).subgroupOf (Ine P) = (galHom a).ker := by
    ext g; exact hk g g.2
  have e2 : (galHom a).range = Subgroup.zpowers (θ s) := le_antisymm
    (by rintro _ ⟨g, rfl⟩; exact z g g.2) (Subgroup.zpowers_le.2 ⟨⟨s, hs.1⟩, rfl⟩)
  rw [Subgroup.relIndex, e1, Subgroup.index_ker, e2, Nat.card_zpowers]
  exact ⟨orderOf_dvd_of_pow_eq_one (b s),
    (hk _ (pow_mem hs.1 _)).2 (by rw [a.pow hs.1, pow_orderOf_eq_one])⟩

lemma gal_red_pow {ρ : Rep m (Ol l)} {a b : G} {n : ℕ} (e : gen ρ a = gen ρ b ^ n) :
    red ρ a = red ρ b ^ n := by
  have : ρ a = ρ b ^ n := gen_inj (by rw [map_pow]; exact e)
  simp only [red, this, map_pow]

lemma galois_red_eq_pow_of_typeAt {k : Fld} {ρ : Rep m (Ol l)} {q n : ℕ} {θ : G → (Ql l)ˣ} (T : TypeAt k P ρ q θ)
    {a b : G} (ha : a ∈ Ine P ⊓ Gal k) (hb : b ∈ Ine P ⊓ Gal k) (e : θ a = θ b ^ n) :
    red ρ a = red ρ b ^ n := by
  obtain ⟨X, T⟩ := T
  have : X * gen ρ a * X⁻¹ = (X * gen ρ b * X⁻¹) ^ n := Units.ext (by
    rw [Units.val_pow_eq_pow_val, T a ha, T b hb, Matrix.diagonal_pow, e]
    congr 1; ext j; simp only [Pi.pow_apply, Units.val_pow_eq_pow_val]; rw [pow_right_comm])
  rw [conj_pow] at this
  exact gal_red_pow (by simpa using this)

lemma gal_pow_inj {K : Type} [Field K] {ζ : K} {t q : ℕ} (hζ : IsPrimitiveRoot ζ t)
    (ho : orderOf (q : ZMod t) = m) {i j : ℕ} (hi : i < m) (hj : j < m)
    (e : ζ ^ q ^ i = ζ ^ q ^ j) (ht : t ≠ 0) : i = j := by
  have fo : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨t, Nat.pos_of_ne_zero ht, hζ.pow_eq_one⟩
  rw [fo.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,
    Nat.cast_pow] at e
  exact pow_injOn_Iio_orderOf (by simpa [ho] using hi) (by simpa [ho] using hj) e

lemma galois_red_conj_diagonal_of_typeAt {k : Fld} {ρ : Rep m (Ol l)} {q t : ℕ} {θ : G → (Ql l)ˣ} (T : TypeAt k P ρ q θ)
    (hm : 1 ≤ m) (ht : t.Prime) (hl : l ≠ t) (ho : orderOf (q : ZMod t) = m) {g : G}
    (hg : g ∈ Ine P ⊓ Gal k) (h1 : θ g ^ t = 1) (h2 : θ g ≠ 1) :
    ∃ (X : GL (Fin m) (kl l)) (ζ : kl l), IsPrimitiveRoot ζ t ∧
      (X * red ρ g * X⁻¹).val = Matrix.diagonal fun j => ζ ^ q ^ j.val := by
  obtain ⟨X, h⟩ := T
  have inj : Function.Injective (algebraMap (Ol l) (Ql l)) := Subtype.val_injective
  have cp : (ρ g).val.charpoly.map (algebraMap (Ol l) (Ql l)) = (gen ρ g).val.charpoly :=
    (Matrix.charpoly_map _ _).symm
  have cr : (ρ g).val.charpoly.map (IsLocalRing.residue (Ol l)) = (red ρ g).val.charpoly :=
    (Matrix.charpoly_map _ _).symm
  have h1' : (θ g : Ql l) ^ t = 1 := by simpa using congrArg Units.val h1
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := Ol l) (K := Ql l)
    (IsIntegral.of_pow ht.pos (h1' ▸ isIntegral_one))
  have at1 : a ^ t = 1 := inj (by rw [map_pow, ha, h1', map_one])
  have rt : ∀ j : Fin m, (red ρ g).val.charpoly.IsRoot (IsLocalRing.residue _ a ^ q ^ j.val) :=
    fun j => by
    have h3 : (gen ρ g).val.charpoly.IsRoot (algebraMap (Ol l) (Ql l) (a ^ q ^ j.val)) := by
      rw [← Matrix.charpoly_units_conj X, ← Matrix.coe_units_inv, ← Units.val_mul, ← Units.val_mul,
        h g hg, Matrix.charpoly_diagonal, Polynomial.isRoot_prod]
      exact ⟨j, Finset.mem_univ _, by rw [map_pow, ha]; simp⟩
    rw [← cp, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      map_eq_zero_iff _ inj] at h3
    rw [← map_pow, ← cr, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply, h3,
      map_zero]
  have := Fact.mk ht
  have pr : IsPrimitiveRoot (IsLocalRing.residue _ a) t := by
    rw [IsPrimitiveRoot.iff_orderOf]
    refine orderOf_eq_prime (by rw [← map_pow, at1, map_one]) fun e => ?_
    have g1 := mul_geom_sum a t
    have a1 : a - 1 ≠ 0 := fun z => h2 (Units.ext (by rw [← ha, sub_eq_zero.1 z]; simp))
    rw [at1, sub_self, mul_eq_zero, or_iff_right a1] at g1
    have g2 := congrArg (IsLocalRing.residue (Ol l)) g1
    simp only [map_sum, map_pow, e, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, map_zero] at g2
    exact hl ((Nat.prime_dvd_prime_iff_eq Fact.out ht).1 ((CharP.cast_eq_zero_iff _ l t).1 g2))
  obtain ⟨Y, hY⟩ := galois_exists_conj_diagonal_of_distinct_roots hm (red ρ g) _
    (fun i j e => Fin.ext (gal_pow_inj pr ho i.2 j.2 e ht.ne_zero)) rt
  exact ⟨Y, _, pr, hY⟩

lemma gal_same {W : World m} (C : W.GaloisRepCompatibility) {D : Data} (ok : TensorProductLifting.Ok m D) {π : W.Cusp}
    (a : TensorProductLifting.IsSteinbergOfGivenTypes W D π) {j : Fin 2} (h : Same D.F (D.w j) P) :
    ∃ θ, Tame P (D.t j) θ ∧ W.typ π P (D.q j) θ := by
  obtain ⟨g, hg, rfl⟩ := h
  by_cases h0 : g ∈ Gal D.E₀
  · exact ⟨_, (ok.tame j).conj g, (C.typeConjugate₂ _ _ _ _ _ _ g a.1 hg (a.2.2.2.1 j)).1 h0⟩
  · exact ⟨_, by simpa using ((ok.tame j).conj g).zpow (-1),
      (C.typeConjugate₂ _ _ _ _ _ _ g a.1 hg (a.2.2.2.1 j)).2 h0⟩

end LarsenPink
end
section

open scoped NumberField Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World

namespace LarsenPink
variable {m l : ℕ} [Fact l.Prime] {P : Ideal Zb}

lemma gal_fact_cop {t : ℕ} (ht : t.Prime) (h : m < t) : t.Coprime m.factorial :=
  (Nat.Prime.coprime_iff_not_dvd ht).2 fun d => absurd (ht.dvd_factorial.1 d) (by omega)

lemma gal_at_l (h : TameStruct) {cris eta : LocPred m} (tr : TameRatio m cris eta) {E k N : Fld}
    {ρ : Rep m (Ol l)} (hρ : IsRep (Gal E) ρ) {X : GL (Fin m) (kl l)} {τ : G → Equiv.Perm (Fin m)}
    (hτ : ∀ g ∈ Gal E, Mono (X * red ρ g * X⁻¹) (τ g)) (hom : IsHom (Gal E) τ)
    (fN : FiniteDimensional ℚ N) (hN : ∀ g ∈ Gal N, τ g = 1) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    (hI : Ine P ≤ Gal E) (ml : m < l) (fk : FiniteDimensional ℚ k) (le : E ≤ k)
    (cr : cris l k P ρ) (et : eta l k P ρ) {s : G} (hs : Gen P l s) {e : ℕ}
    (he : e = (Gal k).relIndex (Ine P)) (hb : m * (e * (m - 1)) + 1 < l) (hk : s ^ e ∈ Gal k)
    (hc : e.Coprime m.factorial) : ∀ g ∈ Ine P, τ g = 1 := by
  have lp : l.Prime := Fact.out
  have z := ((h P l hP lp hl).2 _ m.factorial τ N (gal_fact_cop lp ml).symm (hom.mono hI)
    (fun g _ => by
      have := pow_card_eq_one (x := τ g)
      rwa [Fintype.card_perm, Fintype.card_fin] at this) fN fun g hg => hN g hg.2).1 s hs
  have r := tr l k P ρ e s fk hP hl (hρ.mono (loc_le.trans (Gal_anti le))) cr et he hb hs hk
  have e1 : τ (s ^ e) = 1 := gal_mono_ratio ml (hτ _ (Gal_anti le hk)) (by
    rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]; exact r)
  rw [hom.pow (hI hs.1)] at e1
  intro g hg
  have := z g hg
  rwa [ImprimitiveImage.perm_eq_one _ e1 hc, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at this

lemma gal_unram (h : TameStruct) {W : World m} (hm : m.Prime) (C : W.GaloisRepCompatibility) (st : Stable W.eta)
    (tr : TameRatio m W.cris W.eta) (pc : PotCrystallineBecomesCrystalline W) {D : Data} (ok : TensorProductLifting.Ok m D)
    (big : ∀ i, 23 ^ m ^ 2 < D.t i) {π : W.Cusp} (a : TensorProductLifting.IsSteinbergOfGivenTypes W D π) (ι : Ql l ≃+* ℂ)
    {X : GL (Fin m) (kl l)} {τ : G → Equiv.Perm (Fin m)}
    (hτ : ∀ g ∈ Gal (D.F ⊔ D.E₀), Mono (X * red (W.r π l ι) g * X⁻¹) (τ g))
    (hom : IsHom (Gal (D.F ⊔ D.E₀)) τ) {N : Fld}
    (fN : FiniteDimensional ℚ N) (hN : ∀ g ∈ Gal N, τ g = 1) (hP : P.IsMaximal) (off : Off D.S₁ P) :
    ∀ g ∈ Ine P ⊓ Gal (D.F ⊔ D.E₀), τ g = 1 := by
  have lp : l.Prime := Fact.out
  have hρ := C.isRep a.1 ι
  have m2 := hm.two_le
  have mt : ∀ j, m < D.t j := fun j => by
    have h1 : m ^ 2 < 23 ^ m ^ 2 := Nat.lt_pow_self (by norm_num)
    have := big j
    nlinarith
  have mP : (m : Zb) ∉ P := off m (ok.base.small m hm (by nlinarith)) hm
  have pw : ∀ g ∈ Gal (D.F ⊔ D.E₀), ∀ n, red (W.r π l ι) g ^ n = 1 → τ g ^ n = 1 := fun g hg n e => by
    have := gal_mono_pow (hτ g hg) n
    rw [conj_pow, e, mul_one, mul_inv_cancel] at this
    exact gal_mono_uniq this gal_mono_one
  by_cases hl : (l : Zb) ∈ P
  · have lS : l ∉ D.S₁ := fun b => off l b lp hl
    have lb : m ^ 2 + 1 < l := lt_of_not_ge fun b => lS (ok.base.small l lp b)
    have hI : Ine P ≤ Gal (D.F ⊔ D.E₀) := (by_contra fun b => lS (ok.base.ram l lp b) :
      UnramIn l (D.F ⊔ D.E₀)) P hP hl
    obtain ⟨s, hs⟩ := (h P l hP lp hl).1
    have et := (C.w0 a.1 ι).1 a.2.1 P hP hl
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    intro g hg
    by_cases sm : ∃ j, Same D.F (D.w j) P
    · obtain ⟨j, sm⟩ := sm
      obtain ⟨θ, T, ty⟩ := gal_same C ok a sm
      have lq : l = D.q j := prime_unique hP.ne_top lp (ok.qp j) hl (sm.nat (ok.qw j))
      obtain ⟨u, hu⟩ := C.typeAtL l
      have p1 := hu π a.1.pol ι P _ θ hP hl a.2.1 ty
      rw [a.1.fld] at p1
      have T' := (T.pull ι).zpow u
      obtain ⟨k, fk, le, hk, cr⟩ := pc l _ P _ _ _ _ a.1.fd hP hl (hρ.mono loc_le)
        (sm.dec ok.base.imaginaryQuadratic₂ (ok.deg j)) T' p1
      obtain ⟨d, sk⟩ := gal_index h hP lp hl
        ((Nat.coprime_primes (ok.tp j) lp).2 (lq ▸ ok.tq j j)) T' hk hs
      refine gal_at_l h tr hρ hτ hom fN hN hP hl hI (by nlinarith) fk le cr
        (st l _ k P _ _ le fk (Iso.refl _ _) et) hs rfl ?_ sk
        (Nat.Coprime.coprime_dvd_left d (gal_fact_cop (ok.tp j) (mt j))) g hg.1
      have b1 := Nat.le_of_dvd (ok.tp j).pos d
      have b2 := ok.big j
      have b3 := mt j
      rw [← lq] at b2
      rw [Nat.add_sub_cancel]
      have b4 := Nat.mul_le_mul_left (n + 1) (Nat.mul_le_mul_right n b1)
      nlinarith
    · have un := a.2.2.2.2 P hP mP fun j b => sm ⟨j, b⟩
      exact gal_at_l h tr hρ hτ hom fN hN hP hl hI (by nlinarith) a.1.fd le_rfl
        ((C.ueq a.1 ι hP hl).1 un) et hs (e := 1) (Subgroup.relIndex_eq_one.2 hI).symm
        (by rw [Nat.add_sub_cancel]; nlinarith) (by simpa using hI hs.1) (by simp) g hg.1
  · intro g hg
    by_cases sm : ∃ j, Same D.F (D.w j) P
    · obtain ⟨j, sm⟩ := sm
      obtain ⟨θ, T, ty⟩ := gal_same C ok a sm
      have p1 := (C.typeAwayFromL π a.1.pol l ι P _ _ θ hP hl (ok.tp j) (ok.ord j) T
        (a.1.fld ▸ sm.dec ok.base.imaginaryQuadratic₂ (ok.deg j))).1 ty
      rw [a.1.fld] at p1
      have T' := T.pull ι
      have e := galois_red_eq_pow_of_typeAt p1 (a := 1) (one_mem _) hg (n := D.t j) (by rw [T'.1.one, T'.2.1])
      rw [hρ.1.red.one] at e
      exact ImprimitiveImage.perm_eq_one _ (pw g hg.2 _ e.symm) (gal_fact_cop (ok.tp j) (mt j))
    · have un := a.2.2.2.2 P hP mP fun j b => sm ⟨j, b⟩
      simpa using pw g hg.2 1 (by simpa using ((C.unramified_iff_galoisRep_unramified a.1 ι hP hl).1 un).red g hg)

theorem galPart (h : TameStruct) : GalPart := by
  intro m W hm _ C st tr pc D ok big π a l _ ι
  have lp : l.Prime := Fact.out
  obtain ⟨i, lq, lt⟩ : ∃ i, l ≠ D.q i ∧ l ≠ D.t i := by
    by_cases h0 : l = D.q 0
    · exact ⟨1, h0 ▸ ok.qne, h0 ▸ (ok.tq 1 0).symm⟩
    · by_cases h1 : l = D.t 0
      · exact ⟨1, h1 ▸ ok.tq 0 1, h1 ▸ ok.tne⟩
      · exact ⟨0, h0, h1⟩
  have hP := ok.wmax i
  have hρ := C.isRep a.1 ι
  have hl : (l : Zb) ∉ D.w i := fun b => lq (prime_unique hP.ne_top lp (ok.qp i) b (ok.qw i))
  have p1 := (C.typeAwayFromL π a.1.pol l ι _ _ _ _ hP hl (ok.tp i) (ok.ord i) (ok.tame i)
    (a.1.fld ▸ ok.deg i)).1 (a.2.2.2.1 i)
  rw [a.1.fld] at p1
  have T := (ok.tame i).pull ι
  obtain ⟨t1, t2, ⟨g, hg, g1⟩, N₀, f₀, t3⟩ := T
  have gE := ok.deg i (Ine_le_Dec _ hg)
  obtain ⟨X, ζ, hζ, hX⟩ := galois_red_conj_diagonal_of_typeAt p1 hm.pos (ok.tp i) lt (ok.ord i) ⟨hg, gE⟩ (t2 g) g1
  have := nf ⊥
  obtain ⟨φ, hφ⟩ := exists_frob ⊥ (D.w i)
  have φE := ok.deg i (frob_Dec hφ)
  have hc : φ * g * φ⁻¹ ∈ Ine (D.w i) := by
    have := mem_Ine_smul (P := D.w i) (g := φ) (x := φ * g * φ⁻¹)
    rw [mem_Dec.1 (frob_Dec hφ)] at this
    exact this.2 (by simpa [mul_assoc] using hg)
  have fr := galois_red_eq_pow_of_typeAt p1 ⟨hc, ok.deg i (Ine_le_Dec _ hc)⟩ ⟨hg, gE⟩
    (((h _ _ hP (ok.qp i) (ok.qw i)).2 _ _ _ N₀
      ((Nat.coprime_primes (ok.tp i) (ok.qp i)).2 (ok.tq i i)) t1 (fun g _ => t2 g) f₀ t3).2 φ hφ g hg)
  refine ⟨i, X, g, φ, ζ, gE, φE, hζ, hX, fr, ?_⟩
  by_contra! H
  have H' : ∀ g, ∃ τ, g ∈ Gal (D.F ⊔ D.E₀) → Mono (X * red (W.r π l ι) g * X⁻¹) τ := fun g => by
    by_cases b : g ∈ Gal (D.F ⊔ D.E₀)
    · exact (H g b).imp fun _ c _ => c
    · exact ⟨1, fun c => absurd c b⟩
  choose τ hτ using H'
  have rm : IsHom (Gal (D.F ⊔ D.E₀)) fun g => X * red (W.r π l ι) g * X⁻¹ := fun b hb c hc => by
    simp only [hρ.1.red b hb c hc]; group
  have hom : IsHom (Gal (D.F ⊔ D.E₀)) τ := fun b hb c hc =>
    gal_mono_uniq (hτ _ (mul_mem hb hc)) 
      ((congrArg (Mono · _) (rm b hb c hc)).mpr (gal_mono_mul (hτ b hb) (hτ c hc)))
  obtain ⟨N, fN, hN⟩ := exists_ker a.1.fd hρ
  have hN' : ∀ g ∈ Gal N, τ g = 1 := fun g hg => by
    have := hτ g (hN g hg).1
    rw [(hN g hg).2, mul_one, mul_inv_cancel] at this
    exact gal_mono_uniq this gal_mono_one
  obtain ⟨Ω, fΩ, le, rk, hΩ⟩ := gal_cut fN hom fun g hg => ⟨(hN g hg).1, hN' g hg⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at rk
  have dec := ok.omega i Ω fΩ le rk fun P hP off _ g hg =>
    (hΩ g hg.2).2 (gal_unram h hm C st tr pc ok big a ι hτ hom fN hN' hP off g hg)
  have m1 := hτ φ φE
  rw [(hΩ φ φE).1 (dec (frob_Dec hφ))] at m1
  have m2 : Mono (X * red (W.r π l ι) g * X⁻¹) 1 := fun b c e => by
    rw [hX]; exact Matrix.diagonal_apply_ne _ e
  have cm := gal_diag_comm m1 m2
  have e1 : (X * red (W.r π l ι) g * X⁻¹) ^ D.q i = X * red (W.r π l ι) g * X⁻¹ := by
    rw [conj_pow, ← fr, hρ.1.red _ (mul_mem φE gE) _ (inv_mem φE), hρ.1.red _ φE _ gE,
      hρ.1.red.inv φE]
    calc _ = X * red (W.r π l ι) φ * X⁻¹ * (X * red (W.r π l ι) g * X⁻¹) *
        (X * red (W.r π l ι) φ * X⁻¹)⁻¹ := by group
      _ = _ := by rw [cm]; group
  have e2 := congrArg Units.val e1
  rw [Units.val_pow_eq_pow_val, hX, Matrix.diagonal_pow] at e2
  replace e2 := congrFun (Matrix.diagonal_injective e2) ⟨0, hm.pos⟩
  simp only [Pi.pow_apply, pow_zero, pow_one] at e2
  exact one_ne_zero (gal_pow_inj hζ (ok.ord i) hm.one_lt hm.pos (by simpa using e2) (ok.tp i).ne_zero)

end LarsenPink
end
