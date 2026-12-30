import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.cmpin
open Module
section alg
variable {R L V : Type} [CommRing R] [Field L] [AddCommGroup V] [Module L V]
  (Θ : R →+* Module.End L V) (lam : R →+* L) (E : Submodule L V) (hE : ∀ t, ∀ v ∈ E, Θ t v ∈ E)

def ThE : R →+* Module.End L E where
  toFun t := (Θ t).restrict (hE t)
  map_one' := LinearMap.ext fun v => Subtype.ext (by simp [LinearMap.restrict_apply])
  map_mul' s t := LinearMap.ext fun v => Subtype.ext (by simp [LinearMap.restrict_apply, Module.End.mul_apply])
  map_zero' := LinearMap.ext fun v => Subtype.ext (by simp [LinearMap.restrict_apply])
  map_add' s t := LinearMap.ext fun v => Subtype.ext (by simp [LinearMap.restrict_apply])

theorem restrictedAction_coe_apply (t : R) (v : E) : ((ThE Θ E hE t v : E) : V) = Θ t v := rfl

def Good (t : R) : Prop := IsNilpotent (ThE Θ E hE t - algebraMap L (Module.End L E) (lam t))

variable {Θ lam E hE}

theorem cT (s t : R) : Commute (ThE Θ E hE s) (ThE Θ E hE t) := by
  show _ * _ = _ * _
  rw [← map_mul, mul_comm, map_mul]

theorem cA (a : L) (x : Module.End L E) : Commute (algebraMap L (Module.End L E) a) x := Algebra.commutes a x

theorem good_add {s t : R} (hs : Good Θ lam E hE s) (ht : Good Θ lam E hE t) : Good Θ lam E hE (s + t) := by
  unfold Good at *
  have e : ThE Θ E hE (s + t) - algebraMap L (Module.End L E) (lam (s + t)) =
      (ThE Θ E hE s - algebraMap L _ (lam s)) + (ThE Θ E hE t - algebraMap L _ (lam t)) := by
    rw [map_add, map_add, map_add]; abel
  rw [e]
  exact Commute.isNilpotent_add (((cT s t).sub_right (cA _ _).symm).sub_left
    ((cA _ _).sub_right (cA _ _))) hs ht

theorem good_mul {s t : R} (hs : Good Θ lam E hE s) (ht : Good Θ lam E hE t) : Good Θ lam E hE (s * t) := by
  unfold Good at *
  set P := ThE Θ E hE s - algebraMap L (Module.End L E) (lam s)
  set Q := ThE Θ E hE t
  set A := algebraMap L (Module.End L E) (lam s)
  set Bq := ThE Θ E hE t - algebraMap L (Module.End L E) (lam t)
  have e : ThE Θ E hE (s * t) - algebraMap L (Module.End L E) (lam (s * t)) = P * Q + A * Bq := by
    simp only [P, Q, A, Bq, map_mul, sub_mul, mul_sub]; abel
  have hPQ : Commute P Q := (cT s t).sub_left (cA _ _)
  have hPA : Commute P A := (cA _ P).symm
  have hPB : Commute P Bq := Commute.sub_right ((cT s t).sub_left (cA _ _)) (cA _ P).symm
  have hQA : Commute Q A := (cA _ Q).symm
  have hQB : Commute Q Bq := Commute.sub_right (Commute.refl Q) (cA _ Q).symm
  have hAB : Commute A Bq := cA _ _
  rw [e]
  exact Commute.isNilpotent_add (Commute.mul_left (Commute.mul_right hPA hPB) (Commute.mul_right hQA hQB))
    (Commute.isNilpotent_mul_right hPQ hs) (Commute.isNilpotent_mul_left hAB ht)

theorem good_inv {a b : R} (hab : a * b = 1) (ha : Good Θ lam E hE a) : Good Θ lam E hE b := by
  unfold Good at *
  set Ta := ThE Θ E hE a
  set Tb := ThE Θ E hE b
  set Aa := algebraMap L (Module.End L E) (lam a)
  set Ab := algebraMap L (Module.End L E) (lam b)
  have h1 : Tb * Ta = 1 := by simp only [Ta, Tb]; rw [← map_mul, mul_comm, hab, map_one]
  have h2 : Ab * Aa = 1 := by simp only [Aa, Ab]; rw [← map_mul, ← map_mul, mul_comm, hab, map_one, map_one]
  have e : Tb - Ab = (Tb * Ab) * (Aa - Ta) := by
    rw [mul_sub, mul_assoc, h2, mul_one, (cA (lam b) Tb).eq.symm, mul_assoc, h1, mul_one]
  rw [e]
  have hn : IsNilpotent (Aa - Ta) := by
    have := ha.neg; rwa [neg_sub] at this
  exact Commute.isNilpotent_mul_left (Commute.mul_left (Commute.sub_right (cA _ Tb).symm (cT b a))
    (Commute.sub_right (cA _ _) (cA _ _))) hn

theorem good_of_eq {t : R} (h : Θ t = lam t • 1) : Good Θ lam E hE t := by
  unfold Good
  have : ThE Θ E hE t = algebraMap L (Module.End L E) (lam t) :=
    LinearMap.ext fun v => Subtype.ext (by
      rw [restrictedAction_coe_apply, h, Module.algebraMap_end_apply]; rfl)
  rw [this, sub_self]; exact IsNilpotent.zero

theorem pow_coe (t : R) (k : ℕ) (w : E) :
    ((((ThE Θ E hE t - algebraMap L (Module.End L E) (lam t)) ^ k) w : E) : V) = ((Θ t - lam t • 1) ^ k) (w : V) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    simp [restrictedAction_coe_apply, Module.algebraMap_end_apply]

theorem mem_of_good {t : R} (h : Good Θ lam E hE t) {v : V} (hv : v ∈ E) :
    v ∈ (Θ t).maxGenEigenspace (lam t) := by
  obtain ⟨k, hk⟩ := h
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨k, ?_⟩
  have := congrArg (fun F : Module.End L E => ((F ⟨v, hv⟩ : E) : V)) hk
  simpa [pow_coe] using this

theorem good_of_le [FiniteDimensional L V] {t : R} (h : E ≤ (Θ t).maxGenEigenspace (lam t)) : Good Θ lam E hE t := by
  unfold Good
  have hN := Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (Θ t) (lam t)
  have hE2 : Set.MapsTo (Θ t - algebraMap L (Module.End L V) (lam t)) E E := fun v hv => by
    simp only [SetLike.mem_coe, LinearMap.sub_apply, Module.algebraMap_end_apply]
    exact E.sub_mem (hE t v hv) (E.smul_mem _ hv)
  have := Module.End.isNilpotent_restrict_of_le (hp := hE2) h hN
  convert this using 1
  exact LinearMap.ext fun v => Subtype.ext (by
    show Θ t v - algebraMap L (Module.End L E) (lam t) v = (Θ t - algebraMap L (Module.End L V) (lam t)) v
    simp [Module.algebraMap_end_apply])
end alg
end ArtinGaloisProofs.cmpin
