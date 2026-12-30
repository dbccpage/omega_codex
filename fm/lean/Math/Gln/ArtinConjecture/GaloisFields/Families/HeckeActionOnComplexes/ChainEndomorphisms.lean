import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.LimitAndHecke
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeHomotopyLift
open ArtinGalois.Fam

section generic
variable {rk : ℕ → ℕ} {R : Type} [CommRing R] {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}

theorem chainHomotopic_refl₃ (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) : ChainHomotopic d t t :=
  ⟨fun _ => 0, by simp, fun i => by simp⟩

theorem chainHomotopic_symm₄ {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h : ChainHomotopic d t t') : ChainHomotopic d t' t := by
  obtain ⟨k, h0, hs⟩ := h
  refine ⟨fun i => -k i, ?_, fun i => ?_⟩
  · simp only [Matrix.neg_mul]; rw [← h0]; abel
  · simp only [Matrix.neg_mul, Matrix.mul_neg]
    rw [show -(d i * k i) + -(k (i + 1) * d (i + 1)) = -(d i * k i + k (i + 1) * d (i + 1)) by abel, ← hs i]
    abel

theorem chainHomotopic_trans₄ {a b e : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h1 : ChainHomotopic d a b) (h2 : ChainHomotopic d b e) :
    ChainHomotopic d a e := by
  obtain ⟨k, h0, hs⟩ := h1
  obtain ⟨k', h0', hs'⟩ := h2
  refine ⟨fun i => k i + k' i, ?_, fun i => ?_⟩
  · simp only [Matrix.add_mul]; rw [← h0, ← h0']; abel
  · simp only [Matrix.add_mul, Matrix.mul_add]
    calc a (i + 1) - e (i + 1) = (a (i + 1) - b (i + 1)) + (b (i + 1) - e (i + 1)) := by abel
      _ = _ := by rw [hs i, hs' i]; abel

theorem chainHomotopic_add₂ {a a' b b' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h1 : ChainHomotopic d a a') (h2 : ChainHomotopic d b b') :
    ChainHomotopic d (a + b) (a' + b') := by
  obtain ⟨k, h0, hs⟩ := h1
  obtain ⟨k', h0', hs'⟩ := h2
  refine ⟨fun i => k i + k' i, ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Matrix.add_mul]; rw [← h0, ← h0']; abel
  · simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
    calc a (i + 1) + b (i + 1) - (a' (i + 1) + b' (i + 1))
        = (a (i + 1) - a' (i + 1)) + (b (i + 1) - b' (i + 1)) := by abel
      _ = _ := by rw [hs i, hs' i]; abel

theorem chainHomotopic_mul₂ {a a' b b' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (ha' : IsChain d a') (hb : IsChain d b)
    (h1 : ChainHomotopic d a a') (h2 : ChainHomotopic d b b') : ChainHomotopic d (fun i => a i * b i) (fun i => a' i * b' i) := by
  obtain ⟨k, h0, hs⟩ := h1
  obtain ⟨k', h0', hs'⟩ := h2
  refine ⟨fun i => k i * b (i + 1) + a' i * k' i, ?_, fun i => ?_⟩
  · show a 0 * b 0 - a' 0 * b' 0 = (k 0 * b (0 + 1) + a' 0 * k' 0) * d 0
    have e : a 0 * b 0 - a' 0 * b' 0 = (a 0 - a' 0) * b 0 + a' 0 * (b 0 - b' 0) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e, h0, h0', Matrix.add_mul, Matrix.mul_assoc (k 0), Matrix.mul_assoc (k 0), hb 0, Matrix.mul_assoc]
  · show a (i + 1) * b (i + 1) - a' (i + 1) * b' (i + 1) =
      d i * (k i * b (i + 1) + a' i * k' i) + (k (i + 1) * b (i + 1 + 1) + a' (i + 1) * k' (i + 1)) * d (i + 1)
    have e : a (i + 1) * b (i + 1) - a' (i + 1) * b' (i + 1) =
        (a (i + 1) - a' (i + 1)) * b (i + 1) + a' (i + 1) * (b (i + 1) - b' (i + 1)) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e, hs i, hs' i]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [hb (i + 1), ← Matrix.mul_assoc (a' (i + 1)) (d i), ← ha' i]
    simp only [Matrix.mul_assoc]
    abel

variable (d) in
def ch : Subalgebra R (∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) where
  carrier := {u | IsChain d u}
  mul_mem' {u v} hu hv i := by
    simp only [Pi.mul_apply]
    rw [← Matrix.mul_assoc, hu i, Matrix.mul_assoc, hv i, Matrix.mul_assoc]
  add_mem' {u v} hu hv i := by
    simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
    rw [hu i, hv i]
  algebraMap_mem' s i := by
    simp [Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one]

variable (d) in
def hcon : RingCon (ch d) where
  r u v := ChainHomotopic d u.1 v.1
  iseqv := ⟨fun _ => chainHomotopic_refl₃ _, chainHomotopic_symm₄, chainHomotopic_trans₄⟩
  mul' {w x y z} h1 h2 := chainHomotopic_mul₂ x.2 y.2 h1 h2
  add' h1 h2 := chainHomotopic_add₂ h1 h2

variable (d) in
abbrev HomotopyClassRing : Type := (hcon d).Quotient

def cl (u : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) (hu : IsChain d u) : HomotopyClassRing d := (hcon d).mk' ⟨u, hu⟩

theorem cl_eq {u v : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} {hu : IsChain d u} {hv : IsChain d v} :
    cl u hu = cl v hv ↔ ChainHomotopic d u v := (hcon d).eq

theorem cl_mul {u v : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hu : IsChain d u) (hv : IsChain d v) :
    cl u hu * cl v hv = cl (fun i => u i * v i) ((ch d).mul_mem hu hv) := rfl

theorem cl_add {u v : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (hu : IsChain d u) (hv : IsChain d v) :
    cl u hu + cl v hv = cl (fun i => u i + v i) ((ch d).add_mem hu hv) := rfl

theorem cl_one : cl (d := d) 1 (ch d).one_mem = 1 := rfl

theorem lift_ex {A Q σ ι : Type*} [CommRing A] [Ring Q] [Algebra A Q] (F : σ → Q)
    (hc : ∀ x y, F x * F y = F y * F x) (a b : ι → σ) (hab : ∀ w, F (a w) * F (b w) = 1) :
    ∃ ψ : MvPolynomial σ A ⧸ Ideal.span (Set.range fun w => (MvPolynomial.X (a w) * MvPolynomial.X (b w) - 1 :
        MvPolynomial σ A)) →+* Q,
      (∀ x, ψ (Ideal.Quotient.mk _ (MvPolynomial.X x)) = F x) ∧ (∀ s : A, ψ (algebraMap _ _ s) = algebraMap A Q s) ∧
      ∀ g : Q, (∀ x, Commute g (F x)) → ∀ t, Commute g (ψ t) := by
  have := CompatibilityTheory.Algebra.isMulCommutative_adjoin A (s := Set.range F) (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact hc x y)
  letI : CommRing (Algebra.adjoin A (Set.range F)) :=
    { (inferInstance : Ring (Algebra.adjoin A (Set.range F))) with mul_comm := fun u v => mul_comm' u v }
  let φ : MvPolynomial σ A →ₐ[A] Q := (Algebra.adjoin A (Set.range F)).val.comp
    (MvPolynomial.aeval fun x => (⟨F x, Algebra.subset_adjoin ⟨x, rfl⟩⟩ : Algebra.adjoin A (Set.range F)))
  have φX : ∀ x, φ (MvPolynomial.X x) = F x := fun x => by simp [φ]
  refine ⟨Ideal.Quotient.lift _ φ.toRingHom (fun p hp => ?_), φX, fun s => φ.commutes s, fun g hg t => ?_⟩
  · refine (Ideal.span_le (I := RingHom.ker φ.toRingHom)).2 ?_ hp
    rintro _ ⟨w, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_one, sub_eq_zero]
    show φ (MvPolynomial.X (a w)) * φ (MvPolynomial.X (b w)) = 1
    rw [φX, φX, hab]
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
    show Commute g (φ p)
    induction p using MvPolynomial.induction_on with
    | C s =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact (Algebra.commutes s _).symm
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
    | mul_X p x hp =>
      rw [map_mul, φX]
      exact hp.mul_right (hg x)

theorem main {σ ι κ : Type*} (f : σ → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) (hf : ∀ x, IsChain d (f x))
    (fc : ∀ x y, ChainHomotopic d (fun i => f x i * f y i) (fun i => f y i * f x i)) (a b : ι → σ)
    (hab : ∀ w, ChainHomotopic d (fun i => f (a w) i * f (b w) i) 1)
    (g : κ → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) (hg : ∀ h, IsChain d (g h))
    (gc : ∀ h x, ChainHomotopic d (fun i => g h i * f x i) (fun i => f x i * g h i)) :
    ∃ op : MvPolynomial σ R ⧸ Ideal.span (Set.range fun w => (MvPolynomial.X (a w) * MvPolynomial.X (b w) - 1 :
        MvPolynomial σ R)) → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R,
      (∀ t, IsChain d (op t)) ∧ (∀ s t, ChainHomotopic d (op (s * t)) (fun i => op s i * op t i)) ∧
      (∀ s t, ChainHomotopic d (op (s + t)) (fun i => op s i + op t i)) ∧ ChainHomotopic d (op 1) 1 ∧
      (∀ s : R, ChainHomotopic d (op (algebraMap _ _ s)) (fun i => s • 1)) ∧
      (∀ h t, ChainHomotopic d (fun i => g h i * op t i) (fun i => op t i * g h i)) ∧
      ∀ x, ChainHomotopic d (op (Ideal.Quotient.mk _ (MvPolynomial.X x))) (f x) := by
  obtain ⟨ψ, hX, hC, hcm⟩ := lift_ex (A := R) (fun x => cl (f x) (hf x)) (fun x y => cl_eq.2 (fc x y)) a b
    (fun w => cl_eq.2 (hab w))
  have hs : ∀ q : HomotopyClassRing d, ∃ u : ch d, (hcon d).mk' u = q := fun q => (hcon d).mk'_surjective q
  choose r hr using hs
  have hcl : ∀ t, cl (r (ψ t)).1 (r (ψ t)).2 = ψ t := fun t => hr (ψ t)
  refine ⟨fun t => (r (ψ t)).1, fun t => (r (ψ t)).2, fun s t => ?_, fun s t => ?_, ?_, fun s => ?_, fun h t => ?_,
    fun x => ?_⟩
  · refine (cl_eq (hu := (r _).2) (hv := (ch d).mul_mem (r _).2 (r _).2)).1 ?_
    exact (hcl _).trans ((map_mul ψ s t).trans ((congrArg₂ (· * ·) (hcl s) (hcl t)).symm.trans (cl_mul _ _)))
  · refine (cl_eq (hu := (r _).2) (hv := (ch d).add_mem (r _).2 (r _).2)).1 ?_
    exact (hcl _).trans ((map_add ψ s t).trans ((congrArg₂ (· + ·) (hcl s) (hcl t)).symm.trans (cl_add _ _)))
  · refine (cl_eq (hu := (r _).2) (hv := (ch d).one_mem)).1 ?_
    rw [hcl, cl_one, map_one]
  · have e : (fun i => s • (1 : Matrix (Fin (rk i)) (Fin (rk i)) R)) = algebraMap R _ s := by
      funext i; simp [Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one]
    rw [e]
    refine (cl_eq (hu := (r _).2) (hv := (ch d).algebraMap_mem s)).1 ?_
    rw [hcl]
    rw [hC]
    rfl
  · have key : Commute (cl (g h) (hg h)) (ψ t) := hcm _ (fun x => (cl_mul _ _).trans ((cl_eq.2 (gc h x)).trans (cl_mul _ _).symm)) t
    refine (cl_eq (hu := (ch d).mul_mem (hg h) (r _).2) (hv := (ch d).mul_mem (r _).2 (hg h))).1 ?_
    exact (cl_mul (hg h) (r (ψ t)).2).symm.trans ((congrArg (cl (g h) (hg h) * ·) (hcl t)).trans
      (key.eq.trans ((congrArg (· * cl (g h) (hg h)) (hcl t)).symm.trans (cl_mul (r (ψ t)).2 (hg h)))))
  · refine (cl_eq (hu := (r _).2) (hv := hf x)).1 ?_
    rw [hcl]
    exact hX x

end generic
end ArtinGaloisProofs.HeckeHomotopyLift

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.heckeX_holds : ArtinGalois.Fam.HeckeX := by
  unfold ArtinGalois.Fam.HeckeX
  intro B D c W0 n rk d τ _ hch hrel
  obtain ⟨hcomm, hinv, hH⟩ := hrel
  obtain ⟨op, h1, h2, h3, h4, h5, h6, h7⟩ := ArtinGaloisProofs.HeckeHomotopyLift.main (d := d) (fun x : Gen D n => τ (gω x))
    (fun x => hch _) hcomm (fun w : PlaceOutsideLevel D n => Sum.inl (w, lastIndex₂ D)) (fun w => Sum.inr w) hinv
    (fun h : RamifiedHeckeFunction D c W0 => τ (Sum.inr (Sum.inr (Sum.inl h)))) (fun h => hch _) hH
  refine ⟨op, h1, h2, h3, h4, h5, h6, fun w j => ?_, fun w => ?_⟩
  · have e : T D c n w (j.val + 1) = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j))) := by
      unfold T
      rw [dif_pos ⟨Nat.succ_pos _, j.isLt⟩]
      rfl
    rw [e]
    exact h7 (Sum.inl (w, j))
  · exact h7 (Sum.inr w)
end
