import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.RationalTensors
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.SemilinearGaloisMap
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientLatticeFiniteness
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.LatticeIntegralStability

def κ (n : ℕ) {m : ℕ} : Fin m ⊕ Unit → Type
  | .inl _ => Fin n
  | .inr _ => Unit

instance κfin (n : ℕ) {m : ℕ} : ∀ j : Fin m ⊕ Unit, Fintype (κ n j)
  | .inl _ => inferInstanceAs (Fintype (Fin n))
  | .inr _ => inferInstanceAs (Fintype Unit)

def bj (L : Type) [Field L] (n m : ℕ) : ∀ j : Fin m ⊕ Unit, Basis (κ n j) L (TensorModelFactor L n m j)
  | .inl _ => Pi.basisFun L (Fin n)
  | .inr _ => Basis.singleton Unit L

def bT (L : Type) [Field L] (n m : ℕ) : Basis (∀ j : Fin m ⊕ Unit, κ n j) L (TensorPowerDetModel L n m) :=
  Basis.piTensorProduct (bj L n m)

lemma bj_repr_mem_subring {L : Type} [Field L] {n m : ℕ} (O : Subring L) (f : ∀ j, TensorModelFactor L n m j)
    (h1 : ∀ (q : Fin m) (r : Fin n), (show Fin n → L from f (.inl q)) r ∈ O) (h2 : (show L from f (.inr ())) ∈ O)
    (j : Fin m ⊕ Unit) (k : κ n j) : (bj L n m j).repr (f j) k ∈ O := by
  rcases j with q | u
  · exact h1 q k
  · cases u
    show (Basis.singleton Unit L).repr (show L from f (.inr ())) (show Unit from k) ∈ O
    rw [Basis.singleton_repr]; exact h2

lemma bT_repr_mem_of_mem_tensorPowerLattice {L : Type} [Field L] {n m : ℕ} (O : Subring L) {x : TensorPowerDetModel L n m} (hx : x ∈ TensorPowerLattice L n m O)
    (k : ∀ j : Fin m ⊕ Unit, κ n j) : (bT L n m).repr x k ∈ O := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, h1, h2, rfl⟩ := hx
    rw [bT, Basis.piTensorProduct_repr_tprod_apply]
    exact prod_mem fun j _ => bj_repr_mem_subring O f h1 h2 j (k j)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Finsupp.add_apply]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [Subring.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_mem a.2 hx

variable {B : Base} {D : Datum B}

instance facFin : Finite (Fac D) := finite_Fac

def bV (W0 : BasicWeightData D) : Basis (Fac D → ∀ j : Fin W0.m ⊕ Unit, κ D.N j) (Ql B.p) (AmbientWeightTensorSpace (WFb W0)) :=
  Basis.piTensorProduct (fun _ : Fac D => bT (Ql B.p) D.N W0.m)

variable {c : Coef B} {W0 : BasicWeightData D}

lemma bV_repr_mem_Zbp_of_mem_Vlam {x : AmbientWeightTensorSpace (WFb W0)} (hx : x ∈ WeylModuleLattice (Zbp B) (WFb W0)) (K : Fac D → ∀ j : Fin W0.m ⊕ Unit, κ D.N j) :
    (bV W0).repr x K ∈ Zbp B := by
  haveI := Fintype.ofFinite (Fac D)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    let f' : Fac D → TensorPowerDetModel (Ql B.p) D.N W0.m := f
    show ((Basis.piTensorProduct (fun _ : Fac D => bT (Ql B.p) D.N W0.m)).repr (PiTensorProduct.tprod (Ql B.p) f')) K ∈ Zbp B
    rw [Basis.piTensorProduct_repr_tprod_apply]
    refine prod_mem fun i _ => bT_repr_mem_of_mem_tensorPowerLattice _ ?_ (K i)
    exact Submodule.span_le.2 (fun y hy => hy.2) (hf i)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Finsupp.add_apply]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [Subring.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_mem a.2 hx

lemma bV_repr_fixed_of_fixed {s : Ql B.p ≃ₐ[c.Ep] Ql B.p} (hs : ∀ x ∈ CoefficientGaloisClosure D c, s x = x) {f : AmbientWeightTensorSpace (WFb W0) →+ AmbientWeightTensorSpace (WFb W0)}
    (hf : IsGalV c W0 s f) {x : AmbientWeightTensorSpace (WFb W0)} (hx : f x = x) (K : Fac D → ∀ j : Fin W0.m ⊕ Unit, κ D.N j) :
    s ((bV W0).repr x K) = (bV W0).repr x K := by
  haveI := Fintype.ofFinite (Fac D)
  have hb : ∀ K : Fac D → ∀ j : Fin W0.m ⊕ Unit, κ D.N j, f (bV W0 K) = bV W0 K := by
    intro K
    let m : ∀ i : Fac D, ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j := fun i j => bj (Ql B.p) D.N W0.m j (K i j)
    have e : bV W0 K = (PiTensorProduct.tprod (Ql B.p) (fun i => PiTensorProduct.tprod (Ql B.p) (m i)) : AmbientWeightTensorSpace (WFb W0)) := by
      show (Basis.piTensorProduct (fun _ : Fac D => bT (Ql B.p) D.N W0.m)) K = _
      rw [Basis.piTensorProduct_apply]
      congr 1
      funext i
      rw [bT, Basis.piTensorProduct_apply]
      rfl
    have h1 : ∀ i (q : Fin W0.m) (r : Fin D.N),
        (show Fin D.N → Ql B.p from m i (.inl q)) r ∈ (algebraMap ℚ (Ql B.p)).range := by
      intro i q r
      have hk : ∀ k' : Fin D.N, (Pi.basisFun (Ql B.p) (Fin D.N) k' : Fin D.N → Ql B.p) r ∈
          (algebraMap ℚ (Ql B.p)).range := by
        intro k'
        rw [Pi.basisFun_apply, Pi.single_apply]
        split_ifs
        · exact ⟨1, map_one _⟩
        · exact ⟨0, map_zero _⟩
      exact hk (K i (.inl q))
    have h2 : ∀ i, (show Ql B.p from m i (.inr ())) ∈ (algebraMap ℚ (Ql B.p)).range := by
      intro i
      have hk : ∀ u : Unit, (Basis.singleton Unit (Ql B.p) u : Ql B.p) ∈ (algebraMap ℚ (Ql B.p)).range := by
        intro u
        rw [Basis.singleton_apply]
        exact ⟨1, map_one _⟩
      exact hk (K i (.inr ()))
    rw [e, gal_gen hf m h1 h2]
    congr 1
    funext i
    rw [act_fix c hs i]
    rfl
  have e : f x = ∑ K, s ((bV W0).repr x K) • bV W0 K := by
    conv_lhs => rw [← (bV W0).sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [hf.1, hb K]
  have := congrArg (fun v => (bV W0).repr v K) e
  rw [hx, Basis.repr_sum_self] at this
  exact this.symm

lemma coord_mem {x : AmbientWeightTensorSpace (WFb W0)} (hinv : ∀ s f, IsGalV c W0 s f → f x = x)
    (K : Fac D → ∀ j : Fin W0.m ⊕ Unit, κ D.N j) : (bV W0).repr x K ∈ CoefficientGaloisClosure D c := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (CoefficientGaloisClosure D c), IntermediateField.mem_fixedField_iff]
  intro s hs
  obtain ⟨f, hf⟩ := basicWeightGaloisActionExists_holds D c W0 s
  exact bV_repr_fixed_of_fixed (fun y hy => (mem_fixingSubgroup_iff _).1 hs y hy) hf (hinv s f hf) K

end ArtinGaloisProofs.CoefficientLatticeFiniteness
