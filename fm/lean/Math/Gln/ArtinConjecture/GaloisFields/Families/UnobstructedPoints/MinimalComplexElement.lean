import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ChainMapImages
open ArtinGalois.Fam

variable {K : Type} [Field K] {q : ℕ → ℕ}

def Bd (d : ∀ i, Matrix (Fin (q (i + 1))) (Fin (q i)) K) : ∀ i : ℕ, Submodule K (Fin (q i) → K)
  | 0 => ⊥
  | j + 1 => LinearMap.range (d j).mulVecLin

def GenEigenCyclesModBoundaries {T : Type} (d : ∀ i, Matrix (Fin (q (i + 1))) (Fin (q i)) K) (t : T → ∀ i, Matrix (Fin (q i)) (Fin (q i)) K)
    (y : T → K) (i : ℕ) : Set (Fin (q i) → K) :=
  {x | d i *ᵥ x = 0 ∧ ∀ s, ∃ k : ℕ, (t s i - y s • (1 : Matrix (Fin (q i)) (Fin (q i)) K)) ^ k *ᵥ x ∈ Bd d i}

def U {T X : Type} (q : ℕ → ℕ) (d : ∀ i, Matrix (Fin (q (i + 1))) (Fin (q i)) K) (t : T → ∀ i, Matrix (Fin (q i)) (Fin (q i)) K)
    (o : X → ∀ i, Matrix (Fin (q i)) (Fin (q i)) K) (y : T → K) (β : ℕ) : Prop :=
  ∃ P : FreeAlgebra K X,
    (∀ x ∈ GenEigenCyclesModBoundaries d t y β, x ∉ Bd d β → FreeAlgebra.lift K (fun z => o z β) P *ᵥ x ∉ Bd d β) ∧
    ∀ x ∈ GenEigenCyclesModBoundaries d t y (β + 1), FreeAlgebra.lift K (fun z => o z (β + 1)) P *ᵥ x ∈ Bd d (β + 1)

theorem U_cast {T X : Type} (q r : ℕ → ℕ) (h : ∀ i, q i = r i)
    (d : ∀ i, Matrix (Fin (q (i + 1))) (Fin (q i)) K) (d' : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) K)
    (hd : ∀ i, d i = (d' i).submatrix (finCongr (h (i + 1))) (finCongr (h i)))
    (t : T → ∀ i, Matrix (Fin (q i)) (Fin (q i)) K) (t' : T → ∀ i, Matrix (Fin (r i)) (Fin (r i)) K)
    (ht : ∀ s i, t s i = (t' s i).submatrix (finCongr (h i)) (finCongr (h i)))
    (o : X → ∀ i, Matrix (Fin (q i)) (Fin (q i)) K) (o' : X → ∀ i, Matrix (Fin (r i)) (Fin (r i)) K)
    (ho : ∀ s i, o s i = (o' s i).submatrix (finCongr (h i)) (finCongr (h i)))
    (y : T → K) (β : ℕ) (hU : U q d t o y β) : U r d' t' o' y β := by
  obtain rfl : q = r := funext h
  have e1 : d = d' := funext fun i => by rw [hd i]; rfl
  have e2 : t = t' := funext fun s => funext fun i => by rw [ht s i]; rfl
  have e3 : o = o' := funext fun s => funext fun i => by rw [ho s i]; rfl
  subst e1 e2 e3
  exact hU

variable {d : ∀ i, Matrix (Fin (q (i + 1))) (Fin (q i)) K}

theorem cyc_mem {a : ∀ i, Matrix (Fin (q i)) (Fin (q i)) K} (ha : IsChain d a) {i : ℕ} {x : Fin (q i) → K}
    (hx : d i *ᵥ x = 0) : d i *ᵥ (a i *ᵥ x) = 0 := by
  rw [mulVec_mulVec, ha i, ← mulVec_mulVec, hx, mulVec_zero]

theorem bd_mem {a : ∀ i, Matrix (Fin (q i)) (Fin (q i)) K} (ha : IsChain d a) : ∀ {i : ℕ} {x : Fin (q i) → K},
    x ∈ Bd d i → a i *ᵥ x ∈ Bd d i
  | 0, x, hx => by
    obtain rfl : x = 0 := (Submodule.mem_bot K).1 hx
    rw [mulVec_zero]; exact zero_mem _
  | j + 1, x, hx => by
    obtain ⟨z, rfl⟩ := hx
    refine ⟨a j *ᵥ z, ?_⟩
    show d j *ᵥ (a j *ᵥ z) = a (j + 1) *ᵥ (d j *ᵥ z)
    rw [mulVec_mulVec, ha j, mulVec_mulVec]

theorem bd_cyc (dd : ∀ i, d (i + 1) * d i = 0) : ∀ {i : ℕ} {x : Fin (q i) → K}, x ∈ Bd d i → d i *ᵥ x = 0
  | 0, x, hx => by
    obtain rfl : x = 0 := (Submodule.mem_bot K).1 hx
    rw [mulVec_zero]
  | j + 1, x, hx => by
    obtain ⟨z, rfl⟩ := hx
    show d (j + 1) *ᵥ (d j *ᵥ z) = 0
    rw [mulVec_mulVec, dd j, zero_mulVec]

theorem sub_mulVec_mem_boundary_of_chainHomotopic {t t' : ∀ i, Matrix (Fin (q i)) (Fin (q i)) K} (h : ChainHomotopic d t t') : ∀ {i : ℕ} {x : Fin (q i) → K},
    d i *ᵥ x = 0 → (t i - t' i) *ᵥ x ∈ Bd d i := by
  obtain ⟨k, k0, ks⟩ := h
  intro i x hx
  rcases i with _ | j
  · rw [k0, ← mulVec_mulVec, hx, mulVec_zero]; exact zero_mem _
  · rw [ks j, add_mulVec, ← mulVec_mulVec x (k (j + 1)), hx, mulVec_zero, add_zero]
    exact ⟨k j *ᵥ x, by show d j *ᵥ _ = _; rw [mulVec_mulVec]⟩

def Comm (d : ∀ i, Matrix (Fin (q (i + 1))) (Fin (q i)) K) (E a : ∀ i, Matrix (Fin (q i)) (Fin (q i)) K) : Prop :=
  IsChain d a ∧ ∀ i x, d i *ᵥ x = 0 → (E i * a i - a i * E i) *ᵥ x ∈ Bd d i

variable {E : ∀ i, Matrix (Fin (q i)) (Fin (q i)) K}

theorem comm_scalar (k : K) : Comm d E (fun i => k • 1) := by
  refine ⟨fun i => ?_, fun i x _ => ?_⟩
  · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, sub_self, zero_mulVec]
    exact zero_mem _

theorem comm_add {a b : ∀ i, Matrix (Fin (q i)) (Fin (q i)) K} (ha : Comm d E a) (hb : Comm d E b) :
    Comm d E (fun i => a i + b i) := by
  refine ⟨fun i => ?_, fun i x hx => ?_⟩
  · simp only [Matrix.mul_add, Matrix.add_mul]; rw [ha.1 i, hb.1 i]
  · simp only [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm, add_mulVec]
    exact add_mem (ha.2 i x hx) (hb.2 i x hx)

theorem comm_mul {a b : ∀ i, Matrix (Fin (q i)) (Fin (q i)) K} (ha : Comm d E a) (hb : Comm d E b) :
    Comm d E (fun i => a i * b i) := by
  refine ⟨fun i => ?_, fun i x hx => ?_⟩
  · simp only; rw [← Matrix.mul_assoc, ha.1 i, Matrix.mul_assoc, hb.1 i, Matrix.mul_assoc]
  · have e : E i * (a i * b i) - a i * b i * E i =
        (E i * a i - a i * E i) * b i + a i * (E i * b i - b i * E i) := by noncomm_ring
    simp only
    rw [e, add_mulVec, ← mulVec_mulVec x _ (b i), ← mulVec_mulVec x (a i)]
    exact add_mem (ha.2 i _ (cyc_mem hb.1 hx)) (bd_mem ha.1 (hb.2 i x hx))

theorem ge_add {T : Type} {t : T → ∀ i, Matrix (Fin (q i)) (Fin (q i)) K} (ht : ∀ s, IsChain d (t s)) {y : T → K}
    (dd : ∀ i, d (i + 1) * d i = 0) {i : ℕ} {x b : Fin (q i) → K} (hx : x ∈ GenEigenCyclesModBoundaries d t y i) (hb : b ∈ Bd d i) :
    x + b ∈ GenEigenCyclesModBoundaries d t y i := by
  refine ⟨by rw [mulVec_add, hx.1, bd_cyc dd hb, add_zero], fun s => ?_⟩
  obtain ⟨k, hk⟩ := hx.2 s
  refine ⟨k, ?_⟩
  rw [mulVec_add]
  refine add_mem hk ?_
  clear hk
  induction k with
  | zero => rwa [pow_zero, one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
    exact sub_mem (bd_mem (ht s) ih) (Submodule.smul_mem _ _ ih)

theorem key {T X : Type} {t : T → ∀ i, Matrix (Fin (q i)) (Fin (q i)) K} (ht : ∀ s, IsChain d (t s))
    {o : X → ∀ i, Matrix (Fin (q i)) (Fin (q i)) K} {y : T → K} {β : ℕ} (hU : U q d t o y β)
    (dd : ∀ i, d (i + 1) * d i = 0) (hEc : IsChain d E) (ho : ∀ z, Comm d E (o z))
    (hE : ∀ i x, d i *ᵥ x = 0 → E i *ᵥ x ∈ GenEigenCyclesModBoundaries d t y i)
    {p : ℕ → ℕ} (F : ∀ i, Matrix (Fin (q i)) (Fin (p i)) K) (G : ∀ i, Matrix (Fin (p i)) (Fin (q i)) K)
    (hF : ∀ i, d i * F i = 0) (hG : ∀ i, G (i + 1) * d i = 0) (hGF : ∀ i, G i * F i = 1)
    (hFG : ChainHomotopic d (fun i => F i * G i) E)
    (W : Submodule K (∀ i, Matrix (Fin (q i)) (Fin (q i)) K))
    (hW : ∀ z, o z ∈ W) (hW1 : (fun i => 1) ∈ W) (hWm : ∀ a ∈ W, ∀ b ∈ W, (fun i => a i * b i) ∈ W) :
    ∃ e ∈ W, (G β * e β * F β).det ≠ 0 ∧ G (β + 1) * e (β + 1) * F (β + 1) = 0 := by
  obtain ⟨P, h1, h2⟩ := hU
  set e : ∀ i, Matrix (Fin (q i)) (Fin (q i)) K := fun i => FreeAlgebra.lift K (fun z => o z i) P with he
  have hP : Comm d E e ∧ e ∈ W := by
    rw [he]; clear h1 h2 he e
    induction P using FreeAlgebra.induction with
    | grade0 r =>
      have : (fun i => FreeAlgebra.lift K (fun z => o z i) (algebraMap K (FreeAlgebra K X) r)) =
          fun i => r • (1 : Matrix (Fin (q i)) (Fin (q i)) K) :=
        funext fun i => by rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      rw [this]
      exact ⟨comm_scalar r, W.smul_mem r hW1⟩
    | grade1 z => simpa only [FreeAlgebra.lift_ι_apply] using And.intro (ho z) (hW z)
    | add a b ha hb =>
      simp only [map_add]
      exact ⟨comm_add ha.1 hb.1, W.add_mem ha.2 hb.2⟩
    | mul a b ha hb =>
      simp only [map_mul]
      exact ⟨comm_mul ha.1 hb.1, hWm _ ha.2 _ hb.2⟩
  have hFc : ∀ i v, d i *ᵥ (F i *ᵥ v) = 0 := fun i v => by rw [mulVec_mulVec, hF i, zero_mulVec]
  have hGB : ∀ {i x}, x ∈ Bd d i → G i *ᵥ x = 0 := by
    intro i x hx
    rcases i with _ | j
    · obtain rfl : x = 0 := (Submodule.mem_bot K).1 hx
      rw [mulVec_zero]
    · obtain ⟨z, rfl⟩ := hx
      show G (j + 1) *ᵥ (d j *ᵥ z) = 0
      rw [mulVec_mulVec, hG j, zero_mulVec]
  have hEF : ∀ i v, F i *ᵥ v - E i *ᵥ (F i *ᵥ v) ∈ Bd d i := fun i v => by
    have := sub_mulVec_mem_boundary_of_chainHomotopic hFG (hFc i v)
    rwa [sub_mulVec, ← mulVec_mulVec _ (F i) (G i), mulVec_mulVec v (G i) (F i), hGF i, one_mulVec] at this
  have hGE : ∀ i v, F i *ᵥ v ∈ GenEigenCyclesModBoundaries d t y i := fun i v => by
    have := ge_add ht dd (hE i _ (hFc i v)) (hEF i v)
    rwa [add_sub_cancel] at this
  refine ⟨e, hP.2, fun hdet => ?_, ?_⟩
  · obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec] at hv0
    have hn : F β *ᵥ v ∉ Bd d β := fun hb => hv <| by
      rw [← one_mulVec v, ← hGF β, ← mulVec_mulVec, hGB hb]
    apply h1 _ (hGE β v) hn
    have hc : d β *ᵥ (e β *ᵥ (F β *ᵥ v)) = 0 := cyc_mem hP.1.1 (hFc β v)
    have a1 : E β *ᵥ (e β *ᵥ (F β *ᵥ v)) ∈ Bd d β := by
      have := sub_mulVec_mem_boundary_of_chainHomotopic hFG hc
      rwa [sub_mulVec, ← mulVec_mulVec _ (F β) (G β), hv0, mulVec_zero, zero_sub, Submodule.neg_mem_iff] at this
    have a2 := hP.1.2 β _ (hFc β v)
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at a2
    have a3 : e β *ᵥ (E β *ᵥ (F β *ᵥ v)) ∈ Bd d β := by
      have := sub_mem a1 a2
      rwa [sub_sub_cancel] at this
    have a4 := bd_mem hP.1.1 (hEF β v)
    rw [mulVec_sub] at a4
    have := add_mem a4 a3
    rwa [sub_add_cancel] at this
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [zero_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    exact hGB (h2 _ (hGE (β + 1) _))

end ArtinGaloisProofs.ChainMapImages
