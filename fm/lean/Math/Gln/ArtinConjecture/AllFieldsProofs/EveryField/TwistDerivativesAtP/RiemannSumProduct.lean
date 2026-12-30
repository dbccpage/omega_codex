import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.DiracIntegral
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA Filter IsLocalRing
open scoped TensorProduct

section Tt
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ}

def TensorCoefficients : R ⊗[E.Λ] MC.𝕆 E.Λ →ₗ[E.Λ] (ℤ → R) :=
  TensorProduct.lift (LinearMap.mk₂ E.Λ (fun (r : R) (a : MC.𝕆 E.Λ) (k : ℤ) => r * algebraMap E.Λ R (MC.𝕆.coeff k a))
    (fun r r' a => by funext k; simp [add_mul])
    (fun c r a => by funext k; simp [Algebra.smul_def, mul_assoc])
    (fun r a a' => by funext k; simp [coeff_add', mul_add])
    (fun c r a => by
      funext k
      show r * algebraMap E.Λ R (MC.𝕆.coeff k (c • a)) = c • (r * algebraMap E.Λ R (MC.𝕆.coeff k a))
      rw [coeff_smul', map_mul, Algebra.smul_def]; ring))

theorem Co_tmul (r : R) (a : MC.𝕆 E.Λ) (k : ℤ) : TensorCoefficients (r ⊗ₜ a) k = r * algebraMap E.Λ R (MC.𝕆.coeff k a) := rfl

def ιt : R ⊗[E.Λ] MC.𝕆 E.Λ →ₗ[E.Λ] R ⊗[E.κ] E.W :=
  TensorProduct.lift (LinearMap.mk₂ E.Λ
    (fun (r : R) (a : MC.𝕆 E.Λ) => (r ⊗ₜ[E.κ] ((1 : E.κ) ⊗ₜ[E.Λ] algebraMap (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ)) a) : R ⊗[E.κ] E.W))
    (fun r r' a => TensorProduct.add_tmul _ _ _)
    (fun c r a => (TensorProduct.smul_tmul' c r _).symm)
    (fun r a a' => by rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add])
    (fun c r a => by rw [TensorProduct.smul_tmul', tmul_smul_eq]))

theorem ιt_tmul (r : R) (a : MC.𝕆 E.Λ) :
    ιt (r ⊗ₜ a) = (r ⊗ₜ[E.κ] ((1 : E.κ) ⊗ₜ[E.Λ] algebraMap (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ)) a) : R ⊗[E.κ] E.W) := rfl

theorem hasCoeff_ιt (t : R ⊗[E.Λ] MC.𝕆 E.Λ) : HasCoeff (ιt t) (TensorCoefficients t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact hasCoeff_zero'
  | tmul r a =>
    have e1 : ιt (r ⊗ₜ a) = r • ((1 : R) ⊗ₜ[E.κ] ((1 : E.κ) ⊗ₜ[E.Λ] algebraMap (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ)) a) : R ⊗[E.κ] E.W) := by
      rw [ιt_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have e2 : TensorCoefficients (r ⊗ₜ a) = r • fun k => algebraMap E.Λ R (MC.𝕆.coeff k a) := rfl
    rw [e1, e2]
    exact hasCoeff_smul r (Submodule.subset_span ⟨a, rfl⟩)
  | add x y hx hy => rw [map_add, map_add]; exact hasCoeff_add hx hy

theorem ιt_mul (t t' : R ⊗[E.Λ] MC.𝕆 E.Λ) : ιt (t * t') = ιt t * ιt t' := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]
  | tmul r a =>
    induction t' using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add]
    | tmul r' a' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, ιt_tmul, ιt_tmul, ιt_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, map_mul, mul_one]

theorem Co_mul_left (r : R) (t : R ⊗[E.Λ] MC.𝕆 E.Λ) (k : ℤ) : TensorCoefficients ((r ⊗ₜ (1 : MC.𝕆 E.Λ)) * t) k = r * TensorCoefficients t k := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply, mul_add]
  | tmul r' a => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Co_tmul, Co_tmul, mul_assoc]

def Small (e : ℕ) (L : Submodule E.Λ R) : Submodule E.Λ (R ⊗[E.Λ] MC.𝕆 E.Λ) :=
  Submodule.span E.Λ {t | ∃ r ∈ L, ∃ w ∈ (maximalIdeal E.Λ ^ e).map (algebraMap E.Λ (MC.𝕆 E.Λ)), t = r ⊗ₜ w}

def PureTensorSpan₃ (L : Submodule E.Λ R) : Submodule E.Λ (R ⊗[E.Λ] MC.𝕆 E.Λ) :=
  Submodule.span E.Λ {t | ∃ r ∈ L, ∃ a : MC.𝕆 E.Λ, t = r ⊗ₜ a}

theorem Co_small {e : ℕ} {L : Submodule E.Λ R} {t : R ⊗[E.Λ] MC.𝕆 E.Λ} (h : t ∈ Small e L) (k : ℤ) :
    TensorCoefficients t k ∈ maximalIdeal E.Λ ^ e • L := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, w, hw, rfl⟩ := hx
    rw [Co_tmul, mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul (MC.𝕆.mem_map_iff.1 hw k) hr
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Pi.add_apply]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul, Pi.smul_apply]; exact Submodule.smul_mem _ c hx

theorem mul_mem_small_of_small_of_bnd {e : ℕ} {L L' : Submodule E.Λ R} {t t' : R ⊗[E.Λ] MC.𝕆 E.Λ} (h : t ∈ Small e L) (h' : t' ∈ PureTensorSpan₃ L') :
    t * t' ∈ Small e (L * L') := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, w, hw, rfl⟩ := hx
    induction h' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r', hr', a, rfl⟩ := hy
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact Submodule.subset_span ⟨r * r', Submodule.mul_mem_mul hr hr', w * a, Ideal.mul_mem_right _ _ hw, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
end Tt

section Coords
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ} {B : Type} [CommRing B] [IsCNL B]

structure Coords (φ : B →+* R) where
  ι : Type
  fin : Fintype ι
  r : ι → R
  ψ : ι → B →+ E.Λ
  hψ : ∀ j, IsAdicContinuousAdd (ψ j)
  eq : ∀ b, φ b = ∑ j, r j * algebraMap E.Λ R (ψ j b)
  M : Submodule E.Λ R
  fg : M.FG
  mem : ∀ b, φ b ∈ M
  cts : ∀ e : ℕ, ∃ N : ℕ, ∀ b ∈ maximalIdeal B ^ N, φ b ∈ maximalIdeal E.Λ ^ e • M

attribute [local instance] Coords.fin

theorem Good.coords {φ : B →+* R} (hφ : Good φ) : Nonempty (Coords φ) := by
  obtain ⟨M, hM, hmem, hc⟩ := hφ
  obtain ⟨ι, _, l, r, hr⟩ := coord (κ := E.κ) M hM
  let φM : B →+ M := { toFun b := ⟨φ b, hmem b⟩, map_zero' := Subtype.ext (map_zero φ), map_add' x y := Subtype.ext (map_add φ x y) }
  refine ⟨⟨ι, inferInstance, r, fun j => (l j).toAddMonoidHom.comp φM, fun j e => ?_, fun b => ?_, M, hM, hmem, hc⟩⟩
  · obtain ⟨N, hN⟩ := hc e
    exact ⟨N, fun b hb => linear_mem_of (l j) (x := φM b) (hN b hb)⟩
  · rw [show φ b = ((φM b : M) : R) from rfl, hr]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl

variable {φ : B →+* R} (C : Coords φ)

def Coords.T (x : MC.𝕆 B) : R ⊗[E.Λ] MC.𝕆 E.Λ := ∑ j, C.r j ⊗ₜ oMap (C.ψ j) (C.hψ j) x

theorem Coords.Co_T (x : MC.𝕆 B) (k : ℤ) : TensorCoefficients (C.T x) k = φ (MC.𝕆.coeff k x) := by
  rw [Coords.T, map_sum, Finset.sum_apply, C.eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Co_tmul, coeff_oMap]

theorem Coords.T_add (x y : MC.𝕆 B) : C.T (x + y) = C.T x + C.T y := by
  simp only [Coords.T, map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]

theorem Coords.T_zero : C.T 0 = 0 := by simp [Coords.T]

theorem Coords.T_mem (x : MC.𝕆 B) : C.T x ∈ PureTensorSpan₃ (Submodule.span E.Λ (Set.range C.r)) :=
  Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨C.r j, Submodule.subset_span ⟨j, rfl⟩, _, rfl⟩

theorem exists_trunc {A : Type} [CommRing A] [IsCNL A] (x : MC.𝕆 A) (N : ℕ) : ∃ a : ℤ, ∀ i < a, MC.𝕆.coeff i x ∈ maximalIdeal A ^ N := by
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 (MC.𝕆.exists_iff.1 ⟨x, fun _ => rfl⟩ N)
  exact ⟨a, fun i hi => ha i hi.le⟩

theorem Coords.Co_T_mul (x y : MC.𝕆 B) (k : ℤ) : TensorCoefficients (C.T x * C.T y) k = φ (MC.𝕆.coeff k (x * y)) := by
  classical
  let L : Submodule E.Λ R := C.M ⊔ Submodule.span E.Λ (Set.range fun jl : C.ι × C.ι => C.r jl.1 * C.r jl.2)
  have hL : L.FG := C.fg.sup (Submodule.fg_span (Set.finite_range _))
  refine sub_eq_zero.1 (mem_iInf_smul hL fun e => ?_)
  obtain ⟨N, hN⟩ := C.cts e
  choose Nj hNj using fun j => C.hψ j e
  let N0 := N + ∑ j, Nj j
  have hle : ∀ {b : B} {n : ℕ}, n ≤ N0 → b ∈ maximalIdeal B ^ N0 → b ∈ maximalIdeal B ^ n :=
    fun hn hb => Ideal.pow_le_pow_right hn hb
  have hNjle : ∀ j, Nj j ≤ N0 := fun j =>
    (Finset.single_le_sum (f := Nj) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Nat.le_add_left _ _)
  obtain ⟨a, ha⟩ := exists_trunc x N0
  obtain ⟨b, hb⟩ := exists_trunc y N0
  set I := Finset.Icc a (k - b)
  have hd : ∀ j l, MC.𝕆.coeff k (oMap (C.ψ j) (C.hψ j) x * oMap (C.ψ l) (C.hψ l) y) -
      ∑ i ∈ I, C.ψ j (MC.𝕆.coeff i x) * C.ψ l (MC.𝕆.coeff (k - i) y) ∈ maximalIdeal E.Λ ^ e := by
    intro j l
    have := MC.𝕆.coeff_mul (J := maximalIdeal E.Λ ^ e) (x := oMap (C.ψ j) (C.hψ j) x) (y := oMap (C.ψ l) (C.hψ l) y)
      (a := a) (b := b) (fun i hi => by rw [coeff_oMap]; exact hNj j _ (hle (hNjle j) (ha i hi)))
      (fun i hi => by rw [coeff_oMap]; exact hNj l _ (hle (hNjle l) (hb i hi))) k
    simpa only [coeff_oMap] using this
  have hdB := MC.𝕆.coeff_mul (J := maximalIdeal B ^ N0) (x := x) (y := y) (a := a) (b := b) ha hb k
  have hφd : φ (MC.𝕆.coeff k (x * y) - ∑ i ∈ I, MC.𝕆.coeff i x * MC.𝕆.coeff (k - i) y) ∈ maximalIdeal E.Λ ^ e • C.M :=
    hN _ (hle (Nat.le_add_right _ _) hdB)
  have hTT : C.T x * C.T y = ∑ j, ∑ l, (C.r j * C.r l) ⊗ₜ (oMap (C.ψ j) (C.hψ j) x * oMap (C.ψ l) (C.hψ l) y) := by
    simp only [Coords.T, Finset.sum_mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
  have hS : ∑ j, ∑ l, C.r j * C.r l * algebraMap E.Λ R (∑ i ∈ I, C.ψ j (MC.𝕆.coeff i x) * C.ψ l (MC.𝕆.coeff (k - i) y)) =
      φ (∑ i ∈ I, MC.𝕆.coeff i x * MC.𝕆.coeff (k - i) y) := by
    have e1 : ∀ i, φ (MC.𝕆.coeff i x * MC.𝕆.coeff (k - i) y) = ∑ j, ∑ l, C.r j * C.r l *
        (algebraMap E.Λ R (C.ψ j (MC.𝕆.coeff i x)) * algebraMap E.Λ R (C.ψ l (MC.𝕆.coeff (k - i) y))) := by
      intro i
      rw [map_mul, C.eq, C.eq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    symm
    rw [map_sum, Finset.sum_congr rfl fun i _ => e1 i]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
  have : TensorCoefficients (C.T x * C.T y) k - φ (MC.𝕆.coeff k (x * y)) =
      ∑ j, ∑ l, C.r j * C.r l * algebraMap E.Λ R (MC.𝕆.coeff k (oMap (C.ψ j) (C.hψ j) x * oMap (C.ψ l) (C.hψ l) y) -
        ∑ i ∈ I, C.ψ j (MC.𝕆.coeff i x) * C.ψ l (MC.𝕆.coeff (k - i) y)) -
      φ (MC.𝕆.coeff k (x * y) - ∑ i ∈ I, MC.𝕆.coeff i x * MC.𝕆.coeff (k - i) y) := by
    have hCo : TensorCoefficients (C.T x * C.T y) k = ∑ j, ∑ l, C.r j * C.r l *
        algebraMap E.Λ R (MC.𝕆.coeff k (oMap (C.ψ j) (C.hψ j) x * oMap (C.ψ l) (C.hψ l) y)) := by
      rw [hTT]; simp only [map_sum, Finset.sum_apply, Co_tmul]
    rw [hCo]
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [hS]
    ring
  rw [this]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l _ => ?_) (smul_sup_left' hφd)
  rw [mul_comm, ← Algebra.smul_def]
  exact smul_sup_right' (Submodule.smul_mem_smul (hd j l) (Submodule.subset_span ⟨(j, l), rfl⟩))
end Coords

section S
attribute [local instance] Coords.fin
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ} {B : Type} [CommRing B] [IsCNL B]
variable {φ : B →+* R} (C : Coords φ) {Q : Type}

def Coords.S (Fq : Q → R) (z : MonoidAlgebra (MC.𝕆 B) Q) : R ⊗[E.Λ] MC.𝕆 E.Λ :=
  z.coeff.sum fun q r => (Fq q ⊗ₜ (1 : MC.𝕆 E.Λ)) * C.T r

theorem Coords.S_add (Fq : Q → R) (z z' : MonoidAlgebra (MC.𝕆 B) Q) : C.S Fq (z + z') = C.S Fq z + C.S Fq z' := by
  unfold Coords.S
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun q => by rw [C.T_zero, mul_zero]) (fun q r s => by rw [C.T_add, mul_add])

theorem Coords.S_zero (Fq : Q → R) : C.S Fq 0 = 0 := by
  unfold Coords.S; simp

theorem Coords.S_single (Fq : Q → R) (q : Q) (r : MC.𝕆 B) :
    C.S Fq (MonoidAlgebra.single q r) = (Fq q ⊗ₜ (1 : MC.𝕆 E.Λ)) * C.T r := by
  unfold Coords.S
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by rw [C.T_zero, mul_zero])]

theorem Coords.Co_S (Fq : Q → R) (z : MonoidAlgebra (MC.𝕆 B) Q) (k : ℤ) : TensorCoefficients (C.S Fq z) k = L' φ Fq k z := by
  unfold Coords.S L'
  rw [Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Co_mul_left, C.Co_T]

theorem Coords.Co_S_mul [CommGroup Q] (Fq : Q → R) {I : Ideal E.Λ} {N : Submodule E.Λ R}
    (h : ∀ q q', Fq (q * q') - Fq q * Fq q' ∈ I • N) (z z' : MonoidAlgebra (MC.𝕆 B) Q) (k : ℤ) :
    TensorCoefficients (C.S Fq (z * z')) k - TensorCoefficients (C.S Fq z * C.S Fq z') k ∈ I • (N * C.M) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp [C.S_zero]
  | add x y hx hy =>
    rw [add_mul, C.S_add, C.S_add, add_mul, map_add, map_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | single q r =>
    induction z' using MonoidAlgebra.induction_linear with
    | zero => simp [C.S_zero]
    | add x y hx hy =>
      rw [mul_add, C.S_add, C.S_add, mul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | single q' r' =>
      rw [MonoidAlgebra.single_mul_single, C.S_single, C.S_single, C.S_single]
      have e : (Fq q ⊗ₜ (1 : MC.𝕆 E.Λ)) * C.T r * ((Fq q' ⊗ₜ (1 : MC.𝕆 E.Λ)) * C.T r') =
          ((Fq q * Fq q') ⊗ₜ (1 : MC.𝕆 E.Λ)) * (C.T r * C.T r') := by
        rw [show ((Fq q * Fq q') ⊗ₜ[E.Λ] (1 : MC.𝕆 E.Λ)) = (Fq q ⊗ₜ[E.Λ] (1 : MC.𝕆 E.Λ)) * (Fq q' ⊗ₜ[E.Λ] (1 : MC.𝕆 E.Λ)) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
        ring
      rw [e, Co_mul_left, Co_mul_left, C.Co_T_mul, ← C.Co_T, ← sub_mul]
      have hm := C.mem (MC.𝕆.coeff k (r * r'))
      rw [← C.Co_T] at hm
      have hx := h q q'
      generalize Fq (q * q') - Fq q * Fq q' = x at hx
      generalize TensorCoefficients (C.T (r * r')) k = m at hm
      exact Submodule.smul_induction_on (p := fun z => z * m ∈ I • (N * C.M)) hx
        (fun a ha n hn => by rw [smul_mul_assoc]; exact Submodule.smul_mem_smul ha (Submodule.mul_mem_mul hn hm))
        (fun z z' hz hz' => by rw [add_mul]; exact Submodule.add_mem _ hz hz')
end S

section Lim
attribute [local instance] Coords.fin
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ} {B : Type} [CommRing B] [IsCNL B]
variable {φ : B →+* R} (C : Coords φ) {G : Type} [CommGroup G] [TopologicalSpace G]

theorem Coords.S_mem {Q : Type} (Fq : Q → R) {N : Submodule E.Λ R} (hF : ∀ q, Fq q ∈ N) (z : MonoidAlgebra (MC.𝕆 B) Q) :
    C.S Fq z ∈ PureTensorSpan₃ (N * Submodule.span E.Λ (Set.range C.r)) := by
  unfold Coords.S
  refine Submodule.sum_mem _ fun q _ => ?_
  unfold Coords.T
  beta_reduce
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  exact Submodule.subset_span ⟨_, Submodule.mul_mem_mul (hF q) (Submodule.subset_span ⟨j, rfl⟩), _, rfl⟩

theorem riemannSum_aMap_eq_sum (h : G → E.Λ) (ψ : B →+ E.Λ) (hψ : IsAdicContinuousAdd ψ) (θ : MC.𝔸 B G) (U : OpenSubgroup G) :
    rs h (aMap (oMap ψ hψ) θ) U = (Iwasawa.proj U θ).coeff.sum fun q x => h q.out • oMap ψ hψ x := by
  unfold rs aMap
  rw [Iwasawa.proj_mk]
  unfold lvlMap
  rw [MonoidAlgebra.coeff_ofCoeff, Finsupp.sum_mapRange_index (fun q => smul_zero _)]

theorem Coords.exists_lim {p : ℕ} [IsFiniteZpModule p G] (θ : MC.𝔸 B G) {ψ : G → R} (hψ : IsCont E.Λ ψ) :
    ∃ (t : R ⊗[E.Λ] MC.𝕆 E.Λ) (L : Submodule E.Λ R), L.FG ∧ t ∈ PureTensorSpan₃ L ∧ ∀ e : ℕ, ∃ U₁ : OpenSubgroup G, ∀ U ≤ U₁,
      C.S (fun q : G ⧸ U.toSubgroup => ψ q.out) (Iwasawa.proj U θ) - t ∈ Small e L := by
  classical
  obtain ⟨N, hN, hmem, hloc⟩ := hψ
  obtain ⟨ιN, _, μ, s, hr⟩ := coord (κ := E.κ) N hN
  let h : ιN → G → E.Λ := fun m x => μ m ⟨ψ x, hmem x⟩
  have hh : ∀ m (n : ℕ) (t : G), ∀ᶠ t' in nhds t, h m t' - h m t ∈ maximalIdeal E.Λ ^ n := by
    intro m n t
    refine (hloc n t).mono fun t' ht' => ?_
    have : h m t' - h m t = μ m (⟨ψ t' - ψ t, N.sub_mem (hmem t') (hmem t)⟩ : N) := by
      rw [← map_sub]; rfl
    rw [this]
    exact Ideal.pow_right_mono (Ring.jacobson_le_of_isMaximal (maximalIdeal E.Λ)) n (linear_mem_of (μ m) ht')
  choose W hW using fun mj : ιN × C.ι =>
    exists_riemannSum_limit (p := p) (aMap (oMap (C.ψ mj.2) (C.hψ mj.2)) θ) (h mj.1) (hh mj.1)
  let L : Submodule E.Λ R := Submodule.span E.Λ (Set.range fun mj : ιN × C.ι => s mj.1 * C.r mj.2)
  have hgen : ∀ mj : ιN × C.ι, s mj.1 * C.r mj.2 ∈ L := fun mj => Submodule.subset_span ⟨mj, rfl⟩
  refine ⟨∑ mj : ιN × C.ι, (s mj.1 * C.r mj.2) ⊗ₜ W mj, L, Submodule.fg_span (Set.finite_range _),
    Submodule.sum_mem _ fun mj _ => Submodule.subset_span ⟨_, hgen mj, _, rfl⟩, fun e => ?_⟩
  choose U₁ hU₁ using fun mj : ιN × C.ι => hW mj e
  refine ⟨Finset.univ.inf U₁, fun U hU => ?_⟩
  have key : C.S (fun q : G ⧸ U.toSubgroup => ψ q.out) (Iwasawa.proj U θ) =
      ∑ mj : ιN × C.ι, (s mj.1 * C.r mj.2) ⊗ₜ rs (h mj.1) (aMap (oMap (C.ψ mj.2) (C.hψ mj.2)) θ) U := by
    simp only [riemannSum_aMap_eq_sum, Finsupp.sum, TensorProduct.tmul_sum]
    rw [Finset.sum_comm]
    unfold Coords.S Coords.T
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    beta_reduce
    conv_lhs => rw [show ψ q.out = ((⟨ψ q.out, hmem _⟩ : N) : R) from rfl, hr, Finset.sum_mul, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_mul_assoc, TensorProduct.smul_tmul]
  rw [key, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun mj _ => ?_
  rw [← TensorProduct.tmul_sub]
  exact Submodule.subset_span ⟨_, hgen mj, _, hU₁ mj U (hU.trans (Finset.inf_le (Finset.mem_univ mj))), rfl⟩

theorem Coords.isConvergentIntegral_of_sub_mem_small {p : ℕ} [IsFiniteZpModule p G] (θ : MC.𝔸 B G) (ψ : G → R) {t : R ⊗[E.Λ] MC.𝕆 E.Λ}
    {L : Submodule E.Λ R} (hL : L.FG) (hlim : ∀ e : ℕ, ∃ U₁ : OpenSubgroup G, ∀ U ≤ U₁,
      C.S (fun q : G ⧸ U.toSubgroup => ψ q.out) (Iwasawa.proj U θ) - t ∈ Small e L) :
    IsConvergentIntegral (φ ∘ meas θ) ψ (ιt t) := by
  refine ⟨TensorCoefficients t, hasCoeff_ιt t, L, hL, fun e k => ?_⟩
  obtain ⟨U₁, hU₁⟩ := hlim e
  rw [Filter.eventually_atBot]
  refine ⟨U₁, fun U hU => ?_⟩
  rw [finsum_eq_L' (p := p) φ ψ, ← C.Co_S, ← Pi.sub_apply, ← map_sub]
  exact Co_small (hU₁ U hU) k
end Lim

section Prod
attribute [local instance] Coords.fin
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ} {B : Type} [CommRing B] [IsCNL B]
variable {φ : B →+* R} (C : Coords φ) {G : Type} [CommGroup G] [TopologicalSpace G]

theorem small_submodule_le_bnd (e : ℕ) (L : Submodule E.Λ R) : Small e L ≤ PureTensorSpan₃ L :=
  Submodule.span_le.2 (by rintro _ ⟨r, hr, w, _, h⟩; exact Submodule.subset_span ⟨r, hr, w, h⟩)

theorem Coords.coeff_riemannSum_mul_sub_mem {Q : Type} [CommGroup Q] (F3 F1 F2 F1' F2' : Q → R) {I : Ideal E.Λ} {N : Submodule E.Λ R}
    (h : ∀ q q', F3 (q * q') - (F1 q * F2 q' + F1' q * F2' q') ∈ I • N) (z z' : MonoidAlgebra (MC.𝕆 B) Q) (k : ℤ) :
    TensorCoefficients (C.S F3 (z * z')) k - (TensorCoefficients (C.S F1 z * C.S F2 z') k + TensorCoefficients (C.S F1' z * C.S F2' z') k) ∈ I • (N * C.M) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp [C.S_zero]
  | add x y hx hy =>
    have := Submodule.add_mem _ hx hy
    convert this using 1
    simp only [add_mul, C.S_add, map_add, Pi.add_apply]
    ring
  | single q r =>
    induction z' using MonoidAlgebra.induction_linear with
    | zero => simp [C.S_zero]
    | add x y hx hy =>
      have := Submodule.add_mem _ hx hy
      convert this using 1
      simp only [mul_add, C.S_add, map_add, Pi.add_apply]
      ring
    | single q' r' =>
      rw [MonoidAlgebra.single_mul_single, C.S_single, C.S_single, C.S_single, C.S_single, C.S_single]
      have e : ∀ a b : R, (a ⊗ₜ (1 : MC.𝕆 E.Λ)) * C.T r * ((b ⊗ₜ (1 : MC.𝕆 E.Λ)) * C.T r') =
          ((a * b) ⊗ₜ (1 : MC.𝕆 E.Λ)) * (C.T r * C.T r') := by
        intro a b
        rw [show ((a * b) ⊗ₜ[E.Λ] (1 : MC.𝕆 E.Λ)) = (a ⊗ₜ[E.Λ] (1 : MC.𝕆 E.Λ)) * (b ⊗ₜ[E.Λ] (1 : MC.𝕆 E.Λ)) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
        ring
      rw [e, e, Co_mul_left, Co_mul_left, Co_mul_left, C.Co_T_mul, ← C.Co_T]
      have hm := C.mem (MC.𝕆.coeff k (r * r'))
      rw [← C.Co_T] at hm
      have hx := h q q'
      generalize TensorCoefficients (C.T (r * r')) k = m at hm ⊢
      have : F3 (q * q') * m - (F1 q * F2 q' * m + F1' q * F2' q' * m) = (F3 (q * q') - (F1 q * F2 q' + F1' q * F2' q')) * m := by
        ring
      rw [this]
      generalize F3 (q * q') - (F1 q * F2 q' + F1' q * F2' q') = x at hx
      exact Submodule.smul_induction_on (p := fun z => z * m ∈ I • (N * C.M)) hx
        (fun a ha n hn => by rw [smul_mul_assoc]; exact Submodule.smul_mem_smul ha (Submodule.mul_mem_mul hn hm))
        (fun z z' hz hz' => by rw [add_mul]; exact Submodule.add_mem _ hz hz')

def Coords.Lim (θ : MC.𝔸 B G) (F : G → R) (t : R ⊗[E.Λ] MC.𝕆 E.Λ) (L : Submodule E.Λ R) : Prop :=
  L.FG ∧ t ∈ PureTensorSpan₃ L ∧ ∀ e : ℕ, ∃ U₁ : OpenSubgroup G, ∀ U ≤ U₁,
    C.S (fun q : G ⧸ U.toSubgroup => F q.out) (Iwasawa.proj U θ) - t ∈ Small e L

theorem Coords.exists_Lim {p : ℕ} [IsFiniteZpModule p G] (θ : MC.𝔸 B G) {F : G → R} (hF : IsCont E.Λ F) :
    ∃ t L, C.Lim θ F t L := by
  obtain ⟨t, L, hL, ht, h⟩ := C.exists_lim θ hF
  exact ⟨t, L, hL, ht, h⟩

theorem Coords.Lim.isConvergentIntegral_of_lim {p : ℕ} [IsFiniteZpModule p G] {θ : MC.𝔸 B G} {F : G → R} {t L} (h : C.Lim θ F t L) :
    IsConvergentIntegral (φ ∘ meas θ) F (ιt t) :=
  C.isConvergentIntegral_of_sub_mem_small (p := p) θ F h.1 h.2.2

theorem Coords.prod_small {e : ℕ} {S1 S2 t1 t2 : R ⊗[E.Λ] MC.𝕆 E.Λ} {L1 L2 : Submodule E.Λ R}
    (h1 : S1 - t1 ∈ Small e L1) (ht1 : t1 ∈ PureTensorSpan₃ L1) (h2 : S2 - t2 ∈ Small e L2) (ht2 : t2 ∈ PureTensorSpan₃ L2) :
    S1 * S2 - t1 * t2 ∈ Small e (L1 * L2 ⊔ L2 * L1) := by
  have hS2 : S2 ∈ PureTensorSpan₃ L2 := by
    have := Submodule.add_mem _ (small_submodule_le_bnd e L2 h2) ht2
    rwa [sub_add_cancel] at this
  have e1 : S1 * S2 - t1 * t2 = (S1 - t1) * S2 + (S2 - t2) * t1 := by ring
  rw [e1]
  exact Submodule.add_mem _ (Submodule.span_mono (by rintro x ⟨r, hr, w, hw, hx⟩; exact ⟨r, Submodule.mem_sup_left hr, w, hw, hx⟩)
      (mul_mem_small_of_small_of_bnd h1 hS2))
    (Submodule.span_mono (by rintro x ⟨r, hr, w, hw, hx⟩; exact ⟨r, Submodule.mem_sup_right hr, w, hw, hx⟩) (mul_mem_small_of_small_of_bnd h2 ht1))

theorem Coords.isConvergentIntegral_mul_leibniz {p : ℕ} [IsFiniteZpModule p G] {θ θ' : MC.𝔸 B G} {F3 F1 F2 F1' F2' : G → R}
    {t1 t2 t1' t2' : R ⊗[E.Λ] MC.𝕆 E.Λ} {L1 L2 L1' L2' : Submodule E.Λ R}
    (h1 : C.Lim θ F1 t1 L1) (h2 : C.Lim θ' F2 t2 L2) (h1' : C.Lim θ F1' t1' L1') (h2' : C.Lim θ' F2' t2' L2')
    {N : Submodule E.Λ R} (hN : N.FG) (hunif : ∀ e : ℕ, ∃ U₀ : OpenSubgroup G, ∀ U ≤ U₀, ∀ q q' : G ⧸ U.toSubgroup,
      F3 (q * q').out - (F1 q.out * F2 q'.out + F1' q.out * F2' q'.out) ∈ maximalIdeal E.Λ ^ e • N) :
    IsConvergentIntegral (φ ∘ meas (θ * θ')) F3 (ιt (t1 * t2 + t1' * t2')) := by
  refine ⟨TensorCoefficients (t1 * t2 + t1' * t2'), hasCoeff_ιt _, N * C.M ⊔ (L1 * L2 ⊔ L2 * L1) ⊔ (L1' * L2' ⊔ L2' * L1'),
    ((hN.mul C.fg).sup ((h1.1.mul h2.1).sup (h2.1.mul h1.1))).sup ((h1'.1.mul h2'.1).sup (h2'.1.mul h1'.1)),
    fun e k => ?_⟩
  obtain ⟨U₀, hU₀⟩ := hunif e
  obtain ⟨V1, hV1⟩ := h1.2.2 e
  obtain ⟨V2, hV2⟩ := h2.2.2 e
  obtain ⟨V1', hV1'⟩ := h1'.2.2 e
  obtain ⟨V2', hV2'⟩ := h2'.2.2 e
  rw [Filter.eventually_atBot]
  refine ⟨U₀ ⊓ V1 ⊓ V2 ⊓ V1' ⊓ V2', fun U hU => ?_⟩
  have hU0 : U ≤ U₀ := hU.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  have hU1 : U ≤ V1 := hU.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  have hU2 : U ≤ V2 := hU.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hU1' : U ≤ V1' := hU.trans (inf_le_left.trans inf_le_right)
  have hU2' : U ≤ V2' := hU.trans inf_le_right
  rw [finsum_eq_L' (p := p) φ F3, map_mul, ← C.Co_S]
  have hA := C.coeff_riemannSum_mul_sub_mem (fun q : G ⧸ U.toSubgroup => F3 q.out) (fun q => F1 q.out) (fun q => F2 q.out)
    (fun q => F1' q.out) (fun q => F2' q.out) (hU₀ U hU0) (Iwasawa.proj U θ) (Iwasawa.proj U θ') k
  have hB := Co_small (Coords.prod_small (hV1 U hU1) h1.2.1 (hV2 U hU2) h2.2.1) k
  have hB' := Co_small (Coords.prod_small (hV1' U hU1') h1'.2.1 (hV2' U hU2') h2'.2.1) k
  have := Submodule.add_mem _ (Submodule.add_mem _ (smul_sup_left' (smul_sup_left' hA))
    (smul_sup_left' (smul_sup_right' hB))) (smul_sup_right' hB')
  convert this using 1
  simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply]
  ring
end Prod
end ArtinAllFieldsProofs.KuranishiAtP
