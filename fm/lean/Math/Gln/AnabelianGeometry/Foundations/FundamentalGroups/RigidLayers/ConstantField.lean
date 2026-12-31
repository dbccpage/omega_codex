import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.FrobeniusPeriodicSubfield

noncomputable section

namespace PadicSections
namespace G
namespace LR

open HR

variable {p : ℕ} {K : Type} [Field K]

theorem galois_apply_mem_constantField (g : HE.GK K) {x : HE.Cl K} (hx : x ∈ kF (K := K) p) : g x ∈ kF (K := K) p := by
  have h : kF (K := K) p ≤ (kF (K := K) p).comap (g : HE.Cl K →+* HE.Cl K) := by
    rw [kF, Subfield.closure_le]
    rintro y ⟨n, hn, hy⟩
    show g y ∈ Subfield.closure (HE.kSet (K := K) p)
    exact Subfield.subset_closure ⟨n, hn, by rw [← map_pow, hy]⟩
  exact h hx

def constantFieldRestriction (g : HE.GK K) : kF (K := K) p ≃+* kF (K := K) p where
  toFun x := ⟨g x, galois_apply_mem_constantField g x.2⟩
  invFun x := ⟨g.symm x, galois_apply_mem_constantField g.symm x.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.1)
  right_inv x := Subtype.ext (g.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul g x.1 y.1)
  map_add' x y := Subtype.ext (map_add g x.1 y.1)

theorem constantFieldRestriction_val (g : HE.GK K) (x : kF (K := K) p) :
    ((constantFieldRestriction g x : kF (K := K) p) : HE.Cl K) = g x := rfl

theorem charP_cl_of_algebra (ka : Type) [Field ka] [CharP ka p] [Algebra ka K] : CharP (HE.Cl K) p :=
  charP_of_injective_ringHom ((algebraMap K (HE.Cl K)).comp (algebraMap ka K)).injective p

theorem constantField_eq_of_charP [Fact p.Prime] [CharP (HE.Cl K) p] :
    kF (K := K) p = FrobeniusPeriodicSubfield.sub (F := HE.Cl K) p := by
  have h : HE.kSet (K := K) p = (FrobeniusPeriodicSubfield.sub (F := HE.Cl K) p : Set (HE.Cl K)) := by
    ext x; exact Iff.rfl
  rw [kF, h, Subfield.closure_eq]

theorem isAlgClosed_constantField₂ [Fact p.Prime] [CharP (HE.Cl K) p] : IsAlgClosed (kF (K := K) p) := by
  apply IsAlgClosed.of_exists_root
  intro P hm _
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (P.map (kF (K := K) p).subtype) (by
    rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible ‹_›).ne')
  have hP0 : P.map (kF (K := K) p).subtype ≠ 0 := Polynomial.map_ne_zero hm.ne_zero
  have hmem := FrobeniusPeriodicSubfield.mem_of_root (F := HE.Cl K) p hP0 (fun n => by
    rw [Polynomial.coeff_map, ← constantField_eq_of_charP]; exact (P.coeff n).2) hy
  rw [← constantField_eq_of_charP] at hmem
  refine ⟨⟨y, hmem⟩, ?_⟩
  apply (kF (K := K) p).subtype_injective
  rw [map_zero, ← hy, Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (p := P) (kF (K := K) p).subtype ⟨y, hmem⟩).symm

theorem natCast_ne_zero_constantField (l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP (HE.Cl K) p] :
    ((l : kF (K := K) p)) ≠ 0 := by
  intro h
  have h2 : ((l : HE.Cl K)) = 0 := by
    have := congrArg (kF (K := K) p).subtype h
    rwa [map_natCast, map_zero] at this
  rw [CharP.cast_eq_zero_iff (HE.Cl K) p] at h2
  exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h2)

end LR
end G
end PadicSections
