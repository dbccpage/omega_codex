import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre

set_option autoImplicit false

open PadicHodge Filter Topology
open scoped TensorProduct Matrix

noncomputable section
namespace ArtinAllFieldsProofs.FilteredTensorBasis

variable {p : ℕ} [Fact p.Prime] {K : ArtinSoluble.L.PField p}

def HasCoefficientsInField (K : ArtinSoluble.L.PField p) (x : ArtinSoluble.P.BdRScalarExtension p) : Prop :=
  x ∈ Submodule.span ℤ_[p] {y : ArtinSoluble.P.BdRScalarExtension p | ∃ (a : Qp p) (b : BdR p), a ∈ K ∧ y = a ⊗ₜ b}

open ArtinSoluble.P.DeRhamPeriods₂ in
theorem hasCoefficientsInField_tmul {a : Qp p} (ha : a ∈ K) (b : BdR p) : HasCoefficientsInField K (a ⊗ₜ b : ArtinSoluble.P.BdRScalarExtension p) :=
  Submodule.subset_span ⟨a, b, ha, rfl⟩

theorem hasCoefficientsInField_zero : HasCoefficientsInField K (0 : ArtinSoluble.P.BdRScalarExtension p) := Submodule.zero_mem _
theorem HasCoefficientsInField.add {x y : ArtinSoluble.P.BdRScalarExtension p} (hx : HasCoefficientsInField K x) (hy : HasCoefficientsInField K y) : HasCoefficientsInField K (x + y) := Submodule.add_mem _ hx hy
theorem HasCoefficientsInField.sub {x y : ArtinSoluble.P.BdRScalarExtension p} (hx : HasCoefficientsInField K x) (hy : HasCoefficientsInField K y) : HasCoefficientsInField K (x - y) := Submodule.sub_mem _ hx hy
theorem HasCoefficientsInField.neg {x : ArtinSoluble.P.BdRScalarExtension p} (hx : HasCoefficientsInField K x) : HasCoefficientsInField K (-x) := Submodule.neg_mem _ hx

theorem HasCoefficientsInField.mul {x y : ArtinSoluble.P.BdRScalarExtension p} (hx : HasCoefficientsInField K x) (hy : HasCoefficientsInField K y) : HasCoefficientsInField K (x * y) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, b, ha, rfl⟩ := h
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨c, d, hc, rfl⟩ := h
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact hasCoefficientsInField_tmul (K.mul_mem ha hc) _
    | zero => rw [mul_zero]; exact hasCoefficientsInField_zero
    | add u v _ _ hu hv => rw [mul_add]; exact hu.add hv
    | smul r u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
  | zero => rw [zero_mul]; exact hasCoefficientsInField_zero
  | add u v _ _ hu hv => rw [add_mul]; exact hu.add hv
  | smul r u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

theorem hasCoefficientsInField_one : HasCoefficientsInField K (1 : ArtinSoluble.P.BdRScalarExtension p) := hasCoefficientsInField_tmul K.one_mem 1

theorem HasCoefficientsInField.pow {x : ArtinSoluble.P.BdRScalarExtension p} (hx : HasCoefficientsInField K x) : ∀ n : ℕ, HasCoefficientsInField K (x ^ n)
  | 0 => by rw [pow_zero]; exact hasCoefficientsInField_one
  | n + 1 => by rw [pow_succ]; exact (hx.pow n).mul hx

theorem HasCoefficientsInField.hasCoefficientsInField_smul {x : ArtinSoluble.P.BdRScalarExtension p} {a : Qp p} (ha : a ∈ K) (hx : HasCoefficientsInField K x) : HasCoefficientsInField K (a • x) := by
  rw [← smul_one_mul a x]
  refine HasCoefficientsInField.mul ?_ hx
  rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact hasCoefficientsInField_tmul ha 1

open ArtinSoluble.P.DeRhamPeriods₂

theorem component_eq_galois_component_one {s : Γ p} (hs : s ∈ K.fixingSubgroup) {x : ArtinSoluble.P.BdRScalarExtension p} (hx : HasCoefficientsInField K x) : cp s x = σD s (cp 1 x) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, b, ha, rfl⟩ := h
    rw [component_tmul, component_tmul, σD_one, map_mul, galois_al, (K.mem_fixingSubgroup_iff s).1 hs a ha]
  | zero => simp only [map_zero]
  | add u v _ _ hu hv => simp only [map_add, hu, hv]
  | smul r u _ hu =>
    rw [← IsScalarTower.algebraMap_smul (Qp p) r u, component_smul, component_smul, map_mul, galois_al, hu,
      IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), s.commutes]

theorem fundamentalExactSequence_surjective_coefficients {x : ArtinSoluble.P.BdRScalarExtension p} (hx : HasCoefficientsInField K x) :
    ∃ b ∈ ee p, HasCoefficientsInField K b ∧ ∀ s, cp s b - cp s x ∈ Fil p 0 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, b, ha, rfl⟩ := h
    obtain ⟨d, hd, f⟩ := exists_mem_Be_sub_mem_Fil_zero b
    exact ⟨_, tmul_mem_ee a hd, hasCoefficientsInField_tmul ha d, fun s => by simpa [mul_sub] using fil_smul a (fil_σ s f)⟩
  | zero => exact ⟨0, zero_mem _, hasCoefficientsInField_zero, fun s => by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha, ka, fa⟩ := hu
    obtain ⟨b, hb, kb, fb⟩ := hv
    exact ⟨_, add_mem ha hb, ka.add kb, fun s => by simpa only [map_add, add_sub_add_comm] using add_mem (fa s) (fb s)⟩
  | smul r u _ hu =>
    obtain ⟨a, ha, ka, fa⟩ := hu
    refine ⟨r • a, ?_, Submodule.smul_mem _ r ka, fun s => ?_⟩
    · rw [← IsScalarTower.algebraMap_smul (Qp p) r a]; exact Subalgebra.smul_mem _ ha _
    · rw [← IsScalarTower.algebraMap_smul (Qp p) r a, ← IsScalarTower.algebraMap_smul (Qp p) r u, component_smul, component_smul, ← mul_sub]
      exact fil_smul _ (fa s)

theorem hasCoefficientsInField_idempotent (hroot : ∀ x : Qp p, x ^ (p ^ 2 - 1) = 1 → x ∈ K) : HasCoefficientsInField K (ArtinSoluble.P.idem p 2 0) := by
  unfold ArtinSoluble.P.idem
  refine HasCoefficientsInField.hasCoefficientsInField_smul ?_ ?_
  · exact K.inv_mem (K.sub_mem (pow_mem (natCast_mem K p) 2) K.one_mem)
  refine finsum_mem_induction (fun x => HasCoefficientsInField K x) hasCoefficientsInField_zero (fun _ _ => HasCoefficientsInField.add) fun z hz => ?_
  refine hasCoefficientsInField_tmul ?_ _
  refine K.inv_mem (pow_mem (hroot _ (coe_inj ?_)) _)
  obtain ⟨h1, h2⟩ := hz
  have e := congrArg (fun w : Fl p => (w.untilt : ℂ_[p])) h1
  simp only [map_pow, map_one] at e
  have e' : (z.1 : ℂ_[p]) ^ (p ^ 2 - 1) = 1 := by
    refine Eq.trans ?_ (e.trans ?_)
    · exact congrArg (· ^ (p ^ 2 - 1)) h2.symm
    · simp
  exact (map_pow UniformSpace.Completion.coeRingHom z.1 _).trans (e'.trans (map_one UniformSpace.Completion.coeRingHom).symm)

theorem exists_polar (hroot : ∀ x : Qp p, x ^ (p ^ 2 - 1) = 1 → x ∈ K)
    (hfix : ∀ s : Γ p, (∀ x : Qp p, x ^ p ^ 2 = x → s x = x) → s ∈ K.fixingSubgroup)
    (hfix' : ∀ s ∈ K.fixingSubgroup, ∀ x : Qp p, x ^ p ^ 2 = x → s x = x) (X : BdR p) :
    ∃ z ∈ ee p, HasCoefficientsInField K z ∧ (∀ s ∈ K.fixingSubgroup, cp s z - σD s X ∈ Fil p 0) ∧
      ∀ s ∉ K.fixingSubgroup, cp s z ∈ Fil p 0 := by
  obtain ⟨z, hz, kz, f⟩ := fundamentalExactSequence_surjective_coefficients ((hasCoefficientsInField_idempotent hroot).mul (hasCoefficientsInField_tmul K.one_mem X))
  have ov : ∀ s : Γ p, ArtinSoluble.P.Over 2 s (0 : ZMod 2) ↔ s ∈ K.fixingSubgroup := fun s => by
    constructor
    · intro o
      exact hfix s fun x hx => by simpa using o x hx
    · intro hs x hx
      simpa using hfix' s hs x hx
  refine ⟨z, hz, kz, fun s hs => ?_, fun s hs => ?_⟩
  · simpa [component_idempotent, (ov s).2 hs] using f s
  · simpa [component_idempotent, mt (ov s).1 hs] using f s

theorem leadingTerm_pow₂ {n : ℤ} {x : BdR p} {Ω : ℂ_[p]} (h : HasLeadingTerm₂ n x Ω) : ∀ k : ℕ, HasLeadingTerm₂ (n * k) (x ^ k) (Ω ^ k)
  | 0 => by simpa using leadingTerm_tt_one (p := p) 0
  | k + 1 => by
    have := (leadingTerm_pow₂ h k).mul h
    rw [pow_succ, pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact this

theorem mul_mem_filtration_of_le {n m l : ℤ} {x y : BdR p} (hx : x ∈ Fil p n) (hy : y ∈ Fil p m) (h : l ≤ n + m) : x * y ∈ Fil p l :=
  fil_le (fil_mul hx hy) h

theorem fil_tt (n : ℤ) : tt p n ∈ Fil p n := (leadingTerm_tt_one n).mem

theorem pow_orders {τ τ' : ArtinSoluble.P.BdRScalarExtension p} (hττ : τ * τ' = 1) {s : Γ p} {n : ℤ} {Ω : ℂ_[p]} (h0 : Ω ≠ 0)
    (l : HasLeadingTerm₂ n (cp s τ) Ω) (k : ℕ) : cp s (τ ^ k) ∈ Fil p (n * k) ∧ cp s (τ' ^ k) ∈ Fil p (-n * k) := by
  refine ⟨(map_pow (cp s) τ k).symm ▸ (leadingTerm_pow₂ l k).mem, ?_⟩
  obtain ⟨y, hy, ly⟩ := l.inv h0
  have : cp s τ' = y := by
    have e : cp s τ * cp s τ' = 1 := by rw [← map_mul, hττ, map_one]
    linear_combination -(cp s τ') * hy + y * e
  rw [map_pow, this]
  exact (leadingTerm_pow₂ ly k).mem

theorem exists_z (hroot : ∀ x : Qp p, x ^ (p ^ 2 - 1) = 1 → x ∈ K)
    (hfix : ∀ s : Γ p, (∀ x : Qp p, x ^ p ^ 2 = x → s x = x) → s ∈ K.fixingSubgroup)
    (hfix' : ∀ s ∈ K.fixingSubgroup, ∀ x : Qp p, x ^ p ^ 2 = x → s x = x)
    {μ η : Γ p → (Qp p)ˣ} {τ : ArtinSoluble.P.BdRScalarExtension p} (kτ : HasCoefficientsInField K τ)
    (hga : ∀ g ∈ K.fixingSubgroup, ga g τ = ((μ g : (Qp p)ˣ) : Qp p) • τ)
    {Ω₀ : ℂ_[p]} (h0 : Ω₀ ≠ 0) (l₀ : HasLeadingTerm₂ 1 (cp 1 τ) Ω₀)
    {k : ℕ} {b : ArtinSoluble.P.BdRScalarExtension p} (kb : HasCoefficientsInField K b) {c : Γ p → Qp p} {Ω : ℂ_[p]}
    (P : Pole K.fixingSubgroup η 1 (-(k : ℤ)) b c Ω) :
    ∃ z ∈ ee p, HasCoefficientsInField K z ∧ (∀ s ∉ K.fixingSubgroup, cp s z ∈ Fil p 0) ∧ cp 1 z ∈ Fil p (-(k : ℤ)) ∧
      cp 1 z * cp 1 (τ ^ k * (τ ^ k * b)) - 1 ∈ Fil p k ∧
      ∀ g ∈ K.fixingSubgroup, ∃ a : Qp p,
        (μ g : Qp p) ^ k • ga g z - ((η g : Qp p) * ((μ g : Qp p) ^ k)⁻¹) • z = a • 1 := by
  have lT : HasLeadingTerm₂ (1 * (k : ℤ)) (cp 1 (τ ^ k)) (Ω₀ ^ k) := by rw [map_pow]; exact leadingTerm_pow₂ l₀ k
  have lA := lT.mul (lT.mul P.ld)
  rw [← map_mul, ← map_mul] at lA
  obtain ⟨X, hX, lX⟩ := lA.inv (mul_ne_zero (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) P.ne))
  have fX : X ∈ Fil p (-(k : ℤ)) := fil_le lX.mem (by omega)
  have kA : HasCoefficientsInField K (τ ^ k * (τ ^ k * b)) := (kτ.pow k).mul ((kτ.pow k).mul kb)
  obtain ⟨z, hz, kz, z1, z0⟩ := exists_polar hroot hfix hfix' X
  have one1 : cp 1 z - X ∈ Fil p 0 := by simpa using z1 1 (one_mem _)
  refine ⟨z, hz, kz, z0, ?_, ?_, fun g hg => ?_⟩
  · simpa using add_mem fX (fil_le one1 (by omega : -(k : ℤ) ≤ 0))
  · exact mem_of_eq (mul_mem_filtration_of_le (l := (k : ℤ)) one1 lA.mem (by omega)) (by linear_combination hX)
  set m : Qp p := (μ g : Qp p) ^ k with hm
  have m0 : m ≠ 0 := pow_ne_zero _ (μ g).ne_zero
  refine exists_eq_smul_one_of_mem_ee (sub_mem (Subalgebra.smul_mem _ (ga_mem_ee g hz) _) (Subalgebra.smul_mem _ hz _)) fun s => ?_
  rw [map_sub, component_smul, component_smul, component_galoisAction]
  by_cases hs : s ∈ K.fixingSubgroup
  swap
  · exact sub_mem (fil_smul _ (z0 _ (by rwa [K.fixingSubgroup.mul_mem_cancel_right hg]))) (fil_smul _ (z0 _ hs))
  have hsg := mul_mem hs hg
  have e1 : cp (s * g) (τ ^ k) = al m * cp s (τ ^ k) := by
    rw [← component_galoisAction, map_pow, hga g hg, smul_pow, component_smul]
  have e2 : al (η g : Qp p) * cp (s * g) b = cp s b + al (c g) := by linear_combination P.ex.eq g hg s
  have hA : cp s (τ ^ k * (τ ^ k * b)) * σD s X = 1 := by
    rw [component_eq_galois_component_one hs kA, ← map_mul, mul_comm, hX, map_one]
  have hA' : cp (s * g) (τ ^ k * (τ ^ k * b)) * σD (s * g) X = 1 := by
    rw [component_eq_galois_component_one hsg kA, ← map_mul, mul_comm, hX, map_one]
  have h3 : al (η g : Qp p) * cp (s * g) (τ ^ k * (τ ^ k * b)) =
      al m * al m * (cp s (τ ^ k * (τ ^ k * b)) + al (c g) * (cp s (τ ^ k) * cp s (τ ^ k))) := by
    simp only [map_mul, e1]
    linear_combination al m * al m * cp s (τ ^ k) * cp s (τ ^ k) * e2
  have hmi : al m * al m⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ m0, map_one]
  have key : al m * σD (s * g) X - al ((η g : Qp p) * m⁻¹) * σD s X ∈ Fil p 0 := by
    have fT : cp s (τ ^ k) ∈ Fil p k := by
      rw [component_eq_galois_component_one hs (kτ.pow k)]; exact fil_σ s (fil_le lT.mem (by omega))
    refine mem_of_eq (fil_smul (-(m * c g)) (mul_mem_filtration_of_le (l := 0) (mul_mem_filtration_of_le (l := -2 * (k : ℤ)) (fil_σ s fX) (fil_σ (s * g) fX) (by omega))
      (mul_mem_filtration_of_le (l := 2 * (k : ℤ)) fT fT (by omega)) (by omega))) ?_
    simp only [map_neg, map_mul al]
    linear_combination (-(al m * σD (s * g) X)) * hA + al (η g : Qp p) * al m⁻¹ * σD s X * hA'
      - σD s X * σD (s * g) X * al m⁻¹ * h3
      - σD s X * σD (s * g) X * al m * (cp s (τ ^ k * (τ ^ k * b)) + al (c g) * (cp s (τ ^ k) * cp s (τ ^ k))) * hmi
  exact mem_of_eq (add_mem (sub_mem (fil_smul m (z1 _ hsg)) (fil_smul ((η g : Qp p) * m⁻¹) (z1 s hs))) key) (by ring)

theorem exists_basis (hroot : ∀ x : Qp p, x ^ (p ^ 2 - 1) = 1 → x ∈ K)
    (hfix : ∀ s : Γ p, (∀ x : Qp p, x ^ p ^ 2 = x → s x = x) → s ∈ K.fixingSubgroup)
    (hfix' : ∀ s ∈ K.fixingSubgroup, ∀ x : Qp p, x ^ p ^ 2 = x → s x = x)
    {μ η : Γ p → (Qp p)ˣ} {s₁ : Γ p} (hs₁ : s₁ ∉ K.fixingSubgroup)
    {τ τ' : ArtinSoluble.P.BdRScalarExtension p} (eτ : τ ∈ ee p) (eτ' : τ' ∈ ee p) (hττ : τ * τ' = 1) (kτ : HasCoefficientsInField K τ) (kτ' : HasCoefficientsInField K τ')
    (hga : ∀ g ∈ K.fixingSubgroup, ga g τ = ((μ g : (Qp p)ˣ) : Qp p) • τ)
    {Ω₀ : ℂ_[p]} (h0 : Ω₀ ≠ 0) (l₀ : HasLeadingTerm₂ 1 (cp 1 τ) Ω₀)
    {Ω₁ : ℂ_[p]} (h1 : Ω₁ ≠ 0) (l₁ : HasLeadingTerm₂ (-1) (cp s₁ τ) Ω₁)
    {k : ℕ} {b : ArtinSoluble.P.BdRScalarExtension p} (kb : HasCoefficientsInField K b) {c : Γ p → Qp p} {Ω : ℂ_[p]}
    (P : Pole K.fixingSubgroup η 1 (-(k : ℤ)) b c Ω)
    {y : BdR p} (_hy : y ∈ Fil p 0) (near : cp s₁ b - y ∈ Fil p (3 * (k : ℤ))) :
    ∃ (B : Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p)) (R : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)),
      ((∀ i j, B i j ∈ ee p) ∧ ∃ B' : Matrix (Fin 2) (Fin 2) (ArtinSoluble.P.BdRScalarExtension p), (∀ i j, B' i j ∈ ee p) ∧ B * B' = 1) ∧
      (∀ i j, HasCoefficientsInField K (B i j)) ∧
      (((∀ i j, (B.map (cp 1)) i j ∈ Fil p 0) ∧
          ∃ M' : Matrix (Fin 2) (Fin 2) (BdR p), (∀ i j, M' i j ∈ Fil p 0) ∧ B.map (cp 1) * M' = 1) ∧
        ∃ U : Matrix (Fin 2) (Fin 2) (BdR p),
          ((∀ i j, U i j ∈ Fil p 0) ∧ ∃ M' : Matrix (Fin 2) (Fin 2) (BdR p), (∀ i j, M' i j ∈ Fil p 0) ∧ U * M' = 1) ∧
          B.map (cp s₁) = !![tt p k, -(tt p (-(k : ℤ)) * y); 0, tt p (-(k : ℤ))] * U) ∧
      (∀ g ∈ K.fixingSubgroup, (!![(η g : Qp p), c g; 0, 1]).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) * B.map (ga g) =
        B * (R g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p))) ∧
      ∀ g ∈ K.fixingSubgroup, R g 1 0 = 0 ∧ R g 0 0 = ((μ g ^ (k : ℤ) : (Qp p)ˣ) : Qp p) ∧
        R g 1 1 = ((η g * (μ g ^ (k : ℤ))⁻¹ : (Qp p)ˣ) : Qp p) := by
  obtain ⟨z, hz, kz, z0, z1, za, zc⟩ := exists_z hroot hfix hfix' kτ hga h0 l₀ kb P
  choose! a ha using zc
  have eT := pow_mem eτ k
  have eT' := pow_mem eτ' k
  have hTT : τ ^ k * τ' ^ k = 1 := by rw [← mul_pow, hττ, one_pow]
  set T := τ ^ k with hT
  set T' := τ' ^ k with hT'
  have kT : HasCoefficientsInField K T := kτ.pow k
  have kT' : HasCoefficientsInField K T' := kτ'.pow k
  obtain ⟨fT0, fT0'⟩ : cp 1 T ∈ Fil p k ∧ cp 1 T' ∈ Fil p (-(k : ℤ)) := by
    simpa [hT, hT'] using pow_orders hττ h0 l₀ k
  obtain ⟨fT1, fT1'⟩ : cp s₁ T ∈ Fil p (-(k : ℤ)) ∧ cp s₁ T' ∈ Fil p k := by
    simpa [hT, hT'] using pow_orders hττ h1 l₁ k
  have fb0 : cp 1 b ∈ Fil p (-(k : ℤ)) := P.ld.mem
  have fz1 : cp s₁ z ∈ Fil p 0 := z0 _ hs₁
  have fTb : cp 1 (T * b) ∈ Fil p 0 := by rw [map_mul]; exact mul_mem_filtration_of_le fT0 fb0 (by omega)
  have fzT : cp 1 (z * T) ∈ Fil p 0 := by rw [map_mul]; exact mul_mem_filtration_of_le z1 fT0 (by omega)
  have fT00 : cp 1 T ∈ Fil p 0 := fil_le fT0 (by omega)
  have fV : cp 1 (T' - z * (T * b)) ∈ Fil p 0 := by
    refine mem_of_eq (neg_mem (mul_mem_filtration_of_le (l := 0) fT0' za (by omega))) ?_
    have e : cp 1 T * cp 1 T' = 1 := by rw [← map_mul, hTT, map_one]
    simp only [map_sub, map_mul]
    linear_combination (cp 1 z * cp 1 T * cp 1 b) * e
  refine ⟨!![-(T * b), T' - z * (T * b); T, z * T],
    fun g => !![(μ g : Qp p) ^ k, a g; 0, (η g : Qp p) * ((μ g : Qp p) ^ k)⁻¹], ?_, ?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, !![-(z * T), T' - z * (T * b); T, T * b], ?_, ?_⟩
    · intro i j
      have := P.ex.mem
      fin_cases i <;> fin_cases j
      exacts [neg_mem (mul_mem eT this), sub_mem eT' (mul_mem hz (mul_mem eT this)), eT, mul_mem hz eT]
    · intro i j
      have := P.ex.mem
      fin_cases i <;> fin_cases j
      exacts [neg_mem (mul_mem hz eT), sub_mem eT' (mul_mem hz (mul_mem eT this)), eT, mul_mem eT this]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination hTT
  · intro i j
    fin_cases i <;> fin_cases j
    exacts [(kT.mul kb).neg, kT'.sub (kz.mul (kT.mul kb)), kT, kz.mul kT]
  · intro i j
    fin_cases i <;> fin_cases j
    exacts [mem_of_eq (neg_mem fTb) (map_neg (cp 1) (T * b)), fV, fT00, fzT]
  · refine ⟨(!![-(z * T), T' - z * (T * b); T, T * b]).map (cp 1), ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      exacts [mem_of_eq (neg_mem fzT) (map_neg (cp 1) (z * T)), fV, fT00, fTb]
    · ext i j
      have e : cp 1 T * cp 1 T' = 1 := by rw [← map_mul, hTT, map_one]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination e
  · have e : cp s₁ T * cp s₁ T' = 1 := by rw [← map_mul, hTT, map_one]
    have et : tt p (k : ℤ) * tt p (-(k : ℤ)) = 1 := by rw [mul_comm, tt_neg]
    have f1 : tt p (k : ℤ) * cp s₁ T ∈ Fil p 0 := mul_mem_filtration_of_le (fil_tt _) fT1 (by omega)
    have f2 : tt p (-(k : ℤ)) * cp s₁ T * (cp s₁ b - y) ∈ Fil p 0 :=
      mul_mem_filtration_of_le (mul_mem_filtration_of_le (l := -2 * (k : ℤ)) (fil_tt _) fT1 (by omega)) near (by omega)
    have f3 : tt p (-(k : ℤ)) * cp s₁ T' ∈ Fil p 0 := mul_mem_filtration_of_le (fil_tt _) fT1' (by omega)
    refine ⟨!![-(tt p (-(k : ℤ)) * cp s₁ T * (cp s₁ b - y)),
        tt p (-(k : ℤ)) * cp s₁ T' - cp s₁ z * (tt p (-(k : ℤ)) * cp s₁ T * (cp s₁ b - y));
        tt p (k : ℤ) * cp s₁ T, cp s₁ z * (tt p (k : ℤ) * cp s₁ T)], ⟨?_,
      !![-(cp s₁ z * (tt p (k : ℤ) * cp s₁ T)),
        tt p (-(k : ℤ)) * cp s₁ T' - cp s₁ z * (tt p (-(k : ℤ)) * cp s₁ T * (cp s₁ b - y));
        tt p (k : ℤ) * cp s₁ T, tt p (-(k : ℤ)) * cp s₁ T * (cp s₁ b - y)], ?_, ?_⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      exacts [neg_mem f2, sub_mem f3 (mul_mem_filtration_of_le fz1 f2 (by omega)), f1, mul_mem_filtration_of_le fz1 f1 (by omega)]
    · intro i j
      fin_cases i <;> fin_cases j
      exacts [neg_mem (mul_mem_filtration_of_le fz1 f1 (by omega)), sub_mem f3 (mul_mem_filtration_of_le fz1 f2 (by omega)), f1, f2]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination cp s₁ T * cp s₁ T' * et + e
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (cp s₁ T * cp s₁ b) * et
      · linear_combination (cp s₁ z * cp s₁ T * cp s₁ b - cp s₁ T') * et
      · linear_combination (-cp s₁ T) * et
      · linear_combination (-(cp s₁ z * cp s₁ T)) * et
  · intro g hg
    have em : algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) ((μ g : Qp p) ^ k) * algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) (((μ g : Qp p) ^ k)⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ (μ g).ne_zero), map_one]
    have gT : ga g T = algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) ((μ g : Qp p) ^ k) * T := by
      rw [hT, map_pow, hga g hg, smul_pow, Algebra.smul_def]
    have gT' : ga g T' = algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) (((μ g : Qp p) ^ k)⁻¹) * T' := by
      have e : ga g T * ga g T' = 1 := by rw [← map_mul, hTT, map_one]
      rw [gT] at e
      linear_combination algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) (((μ g : Qp p) ^ k)⁻¹) * T' * e - ga g T' * T * T' * em - ga g T' * hTT
    have gb : algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) (η g : Qp p) * ga g b = b + algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) (c g) := by
      have := (ex_iff.1 P.ex).2 g hg
      rw [cob_apply, Algebra.smul_def, Algebra.smul_def, mul_one] at this
      linear_combination -this
    have gz := ha g hg
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul] at gz
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, map_sub, map_mul, gT, gT', -map_pow, -map_inv₀, -Algebra.TensorProduct.algebraMap_apply]
    · linear_combination (-(algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) ((μ g : Qp p) ^ k) * T)) * gb
    · linear_combination (-(ga g z * algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) ((μ g : Qp p) ^ k) * T)) * gb - T * b * gz
    · ring
    · linear_combination T * gz
  · intro g _
    refine ⟨rfl, ?_, ?_⟩ <;> simp

end ArtinAllFieldsProofs.FilteredTensorBasis
