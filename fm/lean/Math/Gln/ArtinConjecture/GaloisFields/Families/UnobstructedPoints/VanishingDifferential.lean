import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.MinimalComplex
import Gln.ArtinConjecture.GaloisFields.Families.UnobstructedPoints.FamilyEntries
import Gln.ArtinConjecture.GaloisFields.Families.UnobstructedPoints.MinimalComplexElement
import Gln.ArtinConjecture.GaloisFields.Families.UnobstructedPoints.OperatorsOverBase
import Gln.ArtinConjecture.GaloisFields.Families.UnobstructedPoints.CayleyHamilton
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ChainMapImages
open ArtinGalois.Fam

variable {R K : Type} [CommRing R] [Field K] (ρ : R →+* K) {q p : ℕ → ℕ}

def chainMapImages₂ (d : ∀ i, Matrix (Fin (q (i + 1))) (Fin (q i)) R) : Set (∀ i, Matrix (Fin (q i)) (Fin (q i)) K) :=
  {x | ∃ t, IsChain d t ∧ x = fun i => (t i).map ρ}

variable {d : ∀ i, Matrix (Fin (q (i + 1))) (Fin (q i)) R}

theorem one_mem_imgs : (1 : ∀ i, Matrix (Fin (q i)) (Fin (q i)) K) ∈ chainMapImages₂ ρ d :=
  ⟨1, fun i => by simp, funext fun i => (Matrix.map_one ρ (map_zero ρ) (map_one ρ)).symm⟩

theorem mul_mem_imgs {a b : ∀ i, Matrix (Fin (q i)) (Fin (q i)) K} (ha : a ∈ chainMapImages₂ ρ d) (hb : b ∈ chainMapImages₂ ρ d) :
    a * b ∈ chainMapImages₂ ρ d := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  exact ⟨s * t, fun i => by simp only [Pi.mul_apply]; rw [← Matrix.mul_assoc, hs i, Matrix.mul_assoc, ht i, Matrix.mul_assoc],
    funext fun i => Matrix.map_mul.symm⟩

def alg (d : ∀ i, Matrix (Fin (q (i + 1))) (Fin (q i)) R) : Subalgebra K (∀ i, Matrix (Fin (q i)) (Fin (q i)) K) :=
  (Submodule.span K (chainMapImages₂ ρ d)).toSubalgebra (Submodule.subset_span (one_mem_imgs ρ)) fun a b ha hb => by
    have h := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact mul_mem_imgs ρ hu hv

theorem move {dD : ∀ i, Matrix (Fin (p (i + 1))) (Fin (p i)) R}
    (F : ∀ i, Matrix (Fin (q i)) (Fin (p i)) R) (G : ∀ i, Matrix (Fin (p i)) (Fin (q i)) R)
    (hF : ∀ i, d i * F i = F (i + 1) * dD i) (hG : ∀ i, dD i * G i = G (i + 1) * d i)
    {x : ∀ i, Matrix (Fin (q i)) (Fin (q i)) K} (hx : x ∈ Submodule.span K (chainMapImages₂ ρ d)) :
    (fun i => (G i).map ρ * x i * (F i).map ρ) ∈ Submodule.span K (chainMapImages₂ ρ dD) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    refine Submodule.subset_span ⟨fun i => G i * t i * F i, fun i => ?_, funext fun i => ?_⟩
    · simp only
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hG i, Matrix.mul_assoc (G (i + 1)), ht i,
        ← Matrix.mul_assoc, Matrix.mul_assoc _ (d i), hF i, Matrix.mul_assoc _ (F (i + 1))]
    · simp only [Matrix.map_mul]
  | zero =>
    convert Submodule.zero_mem (Submodule.span K (chainMapImages₂ ρ dD)) using 1
    funext i; simp
  | add a b _ _ ha hb =>
    convert add_mem ha hb using 1
    funext i; simp [Matrix.mul_add, Matrix.add_mul]
  | smul k a _ ha =>
    convert Submodule.smul_mem _ k ha using 1
    funext i; simp

theorem get_a (dD : ∀ i, Matrix (Fin (p (i + 1))) (Fin (p i)) R) (β : ℕ) (A : ∀ i, Matrix (Fin (p i)) (Fin (p i)) K)
    (hA : A ∈ Submodule.span K (chainMapImages₂ ρ dD)) (h1 : (A β).det ≠ 0) (h2 : A (β + 1) = 0) :
    ∃ b, ρ b ≠ 0 ∧ ∃ a, IsChain dD a ∧ (a β).map ρ = ρ b • 1 ∧ (a (β + 1)).map ρ = 0 := by
  let pr : (∀ i, Matrix (Fin (p i)) (Fin (p i)) K) →ₐ[K]
      Matrix (Fin (p β)) (Fin (p β)) K × Matrix (Fin (p (β + 1))) (Fin (p (β + 1))) K :=
    (Pi.evalAlgHom K _ β).prod (Pi.evalAlgHom K _ (β + 1))
  have hW := pair_one ((alg ρ dD).map pr) (A β) h1 ⟨A, hA, Prod.ext rfl h2⟩
  obtain ⟨X, hX, hX'⟩ := hW
  let fl : (∀ i, Matrix (Fin (p i)) (Fin (p i)) K) →ₗ[K]
      ((Fin (p β) × Fin (p β)) ⊕ (Fin (p (β + 1)) × Fin (p (β + 1))) → K) :=
    LinearMap.pi (Sum.elim (fun u => { toFun := fun Z => Z β u.1 u.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
      (fun u => { toFun := fun Z => Z (β + 1) u.1 u.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }))
  let w : (Fin (p β) × Fin (p β)) ⊕ (Fin (p (β + 1)) × Fin (p (β + 1))) → R :=
    Sum.elim (fun u => (1 : Matrix (Fin (p β)) (Fin (p β)) R) u.1 u.2) (fun _ => 0)
  let P : ((Fin (p β) × Fin (p β)) ⊕ (Fin (p (β + 1)) × Fin (p (β + 1))) → R) → Prop := fun s =>
    ∃ a, IsChain dD a ∧ s = Sum.elim (fun u => a β u.1 u.2) (fun u => a (β + 1) u.1 u.2)
  have e : fl X = ρ ∘ w := by
    funext u
    rcases u with u | u
    · show X β u.1 u.2 = ρ _
      rw [show X β = 1 from congrArg Prod.fst hX']
      simp [w, Matrix.one_apply, apply_ite ρ]
    · show X (β + 1) u.1 u.2 = ρ _
      rw [show X (β + 1) = 0 from congrArg Prod.snd hX']
      simp [w]
  have hw : (ρ ∘ w) ∈ Submodule.span K {x | ∃ s, P s ∧ x = ρ ∘ s} := by
    rw [← e]
    have : fl X ∈ (Submodule.span K (chainMapImages₂ ρ dD)).map fl := Submodule.mem_map_of_mem hX
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, funext fun u => by rcases u with u | u <;> rfl⟩
  obtain ⟨b, hb, _, ⟨a, ha, rfl⟩, hs⟩ := descent ρ P
    ⟨0, fun i => by simp, funext fun u => by rcases u with u | u <;> rfl⟩
    (by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩
      exact ⟨a + a', fun i => by simp only [Pi.add_apply, Matrix.mul_add, Matrix.add_mul]; rw [ha i, ha' i],
        funext fun u => by rcases u with u | u <;> rfl⟩)
    (by
      rintro k _ ⟨a, ha, rfl⟩
      exact ⟨k • a, fun i => by simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]; rw [ha i],
        funext fun u => by rcases u with u | u <;> rfl⟩)
    w hw
  refine ⟨b, hb, a, ha, ?_, ?_⟩
  · ext i j
    have := hs (Sum.inl (i, j))
    simp only [w, Sum.elim_inl] at this
    rw [Matrix.map_apply, this]
    simp [Matrix.one_apply, apply_ite ρ]
  · ext i j
    have := hs (Sum.inr (i, j))
    simp only [w, Sum.elim_inr, map_zero, mul_zero] at this
    simpa using this

end ArtinGaloisProofs.ChainMapImages

open ArtinGaloisProofs.ChainMapImages ArtinGalois.Fam in
set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.unobstructedDifferentialVanishes_holds : ArtinGalois.Fam.UnobstructedDifferentialVanishes := by
  unfold ArtinGalois.Fam.UnobstructedDifferentialVanishes
  intro B D c H C _ R _ σ r K _ ρ y e Ep rD dD f g hE hD hU
  obtain ⟨hp, hy, -, hEc, -, -, -, hEh, hEg, hEGE⟩ := hE
  obtain ⟨-, -, hd0, hf, hg, hgf, hfg⟩ := hD
  have hd : ∀ i, (dD i).map ρ = 0 := fun i => Matrix.ext fun a b => hd0 i a b
  have hinv := hU.2.1
  have hgf1 : ∀ i, (g i).map ρ * (f i).map ρ = 1 := fun i => by
    obtain ⟨k, k0, ks⟩ := chainHomotopic_map₂ ρ hgf
    refine sub_eq_zero.1 ?_
    rw [← Matrix.map_mul, ← Matrix.map_one ρ (map_zero ρ) (map_one ρ)]
    rcases i with _ | j
    · exact k0.trans (by simp only [hd, Matrix.mul_zero])
    · exact (ks j).trans (by simp only [hd, Matrix.mul_zero, Matrix.zero_mul, add_zero])
  have hfg' : ChainHomotopic (fun i => (C.baseChangedDifferential σ r i).map ρ) (fun i => (f i).map ρ * (g i).map ρ) (fun i => (Ep i).map ρ) := by
    simpa only [Matrix.map_mul] using chainHomotopic_map₂ ρ hfg
  have hT : ∀ t : bT D c, IsChain (fun i => (C.baseChangedDifferential σ r i).map ρ) (fun i => (C.tR σ r t i).map ρ) := fun t =>
    chain_map ρ (d := C.baseChangedDifferential σ r) (t := C.tR σ r t) (chain_mat C σ hp (fun n => C.opT n (t.at n)) fun n => C.opT_isChain n (t.at n))
  have hUU := U_map_of_unobstructed ρ C σ hp y hy hU
  have hdd : ∀ i, (C.baseChangedDifferential σ r (i + 1)).map ρ * (C.baseChangedDifferential σ r i).map ρ = 0 := fun i => by
    rw [← Matrix.map_mul, baseChangedDifferential_comp_eq_zero C σ hp i, Matrix.map_zero ρ (map_zero ρ)]
  have ho : ∀ z, Comm (fun i => (C.baseChangedDifferential σ r i).map ρ) (fun i => (Ep i).map ρ) (fun i => (opR C σ r z i).map ρ) := fun z => by
    refine comm_map ρ (isChain_baseChangedOperator C σ hp z) ?_
    rcases z with h | ⟨γ, hγ⟩
    · exact hEh h
    · exact hEg hinv γ hγ
  obtain ⟨E, hEW, hdet, h0⟩ := key (K := K) (q := r) (d := fun i => (C.baseChangedDifferential σ r i).map ρ)
    (E := fun i => (Ep i).map ρ) (t := fun t i => (C.tR σ r t i).map ρ)
    (o := fun z i => (opR C σ r z i).map ρ) hT hUU hdd (chain_map ρ hEc) ho
    (fun i x hx => mem_genEigenCyclesModBoundaries_of_mem_overBase ρ C σ y i (hEGE i x hx))
    (fun i => (f i).map ρ) (fun i => (g i).map ρ)
    (fun i => by rw [← Matrix.map_mul, hf i, Matrix.map_mul, hd, Matrix.mul_zero])
    (fun i => by rw [← Matrix.map_mul, ← hg i, Matrix.map_mul, hd, Matrix.zero_mul])
    hgf1 hfg' (Subalgebra.toSubmodule (alg ρ (C.baseChangedDifferential σ r)))
    (fun z => Submodule.subset_span ⟨_, isChain_baseChangedOperator C σ hp z, rfl⟩) (alg ρ (C.baseChangedDifferential σ r)).one_mem
    (fun a ha b hb => (alg ρ (C.baseChangedDifferential σ r)).mul_mem ha hb)
  obtain ⟨b, hb, a, ha, ha1, ha2⟩ := get_a ρ dD D.β _ (move ρ f g hf hg hEW) hdet h0
  exact kill ρ (dD D.β) (a D.β) (a (D.β + 1)) (ha D.β) b hb ha1 ha2
