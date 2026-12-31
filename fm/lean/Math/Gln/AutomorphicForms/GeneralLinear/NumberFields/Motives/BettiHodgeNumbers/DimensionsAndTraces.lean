import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.FormsOnCones
import Mathlib.Algebra.DirectSum.LinearMap

open ComplexConjugate Module

noncomputable section
namespace GeneralLinearForms.DeRham

def Dim.equiv {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module ℂ A] [Module ℂ B] [Module ℂ C] (f : A →ₗ[ℂ] B) (g : A →ₗ[ℂ] C) (P : Submodule ℂ A)
    (h : ∀ a ∈ P, f a = 0 ↔ g a = 0) : P.map f ≃ₗ[ℂ] P.map g :=
  (LinearEquiv.ofEq _ _ (f.range_domRestrict P).symm).trans ((f.domRestrict P).quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq (f.domRestrict P).ker (g.domRestrict P).ker (Submodule.ext fun a => h a a.2)).trans ((g.domRestrict P).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (g.range_domRestrict P)))))

theorem Dim.exists_sep (n : ℕ) : ∃ z : ℂˣ, ∀ p ≤ n, ∀ q ≤ n, z.val ^ p * conj z.val ^ (n - p) = z.val ^ q * conj z.val ^ (n - q) → p = q := by
  have h := Complex.isPrimitiveRoot_exp (2 * n + 1) (by omega)
  set w := Complex.exp _
  have c : w * conj w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm'_eq_one (by omega)]; simp
  have e {p} (l : p ≤ n) : w ^ p * conj w ^ (n - p) * w ^ n = w ^ (2 * p) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_sub_cancel_left, ← mul_one (w ^ (2 * p)), ← one_pow q, ← c]; ring
  refine ⟨.mk0 w (left_ne_zero_of_mul_eq_one c), fun p l q l' k => ?_⟩
  have := h.pow_inj (by omega) (by omega) ((e l).symm.trans ((congrArg (· * w ^ n) k).trans (e l')))
  omega

theorem s_dim : St_dim := fun _ ι V _ _ _ _ Z n k U A h0 I => by
  let P (p : ℕ) := Submodule.span ℂ {α : ComplexDifferentialForm ι n | IsClosedOfBidegree Z p (n - p) α}
  let m := (Submodule.span ℂ {α : ComplexDifferentialForm ι n | Exact Z α}).mkQ
  have ker (a) (c : a ∈ closedS h0 n) : k a = 0 ↔ m a = 0 := (I.ker c).trans (by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, span_exact h0]; rfl)
  have le (p) : P p ≤ closedS h0 n := Submodule.span_le.2 fun _ h => h.2.1
  have co : cohomology Z n = (closedS h0 n).map m := Submodule.span_eq ((closedS h0 n).map m)
  have pc (p) : piece Z n p = (P p).map m := Submodule.span_image m
  have u1 : (closedS h0 n).map k ≤ U := by rintro _ ⟨a, c, rfl⟩; exact I.mem c
  have u2 : U ≤ ⨆ p ∈ Finset.range (n + 1), (P p).map k := I.span.trans (Submodule.span_le.2 (by
    rintro _ ⟨a, p, q, h, rfl⟩
    obtain rfl : q = n - p := by have := h.1; omega
    exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem (Finset.mem_range.2 (by have := h.1; omega)) ⟨a, Submodule.subset_span h, rfl⟩)))
  have u3 : ⨆ p ∈ Finset.range (n + 1), (P p).map k ≤ (closedS h0 n).map k := iSup₂_le fun p _ => Submodule.map_mono (le p)
  have act (z : ℂˣ) (p) : (P p).map k ≤ (A z).eigenspace (z.val ^ p * conj z.val ^ (n - p)) :=
    Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 fun a h => End.mem_eigenspace_iff.2 (I.act h z))
  obtain ⟨w, hw⟩ := Dim.exists_sep n
  have ind : iSupIndep fun p : Finset.range (n + 1) => (P p).map k :=
    ((A w).eigenspaces_iSupIndep.comp (f := fun p : Finset.range (n + 1) => w.val ^ p.1 * conj w.val ^ (n - p.1)) fun p q e =>
      Subtype.ext (hw _ (Nat.le_of_lt_succ (Finset.mem_range.1 p.2)) _ (Nat.le_of_lt_succ (Finset.mem_range.1 q.2)) e)).mono fun p => act w p
  have hd (p) : finrank ℂ ((P p).map k) = hodge Z n p := by rw [hodge, pc]; exact (Dim.equiv k m _ fun a h => ker a (le p h)).finrank_eq
  have f1 (p) : Module.Finite ℂ ((P p).map k) := FiniteDimensional.finiteDimensional_submodule _
  have f2 (p) : Module.Free ℂ ((P p).map k) := Module.Free.of_divisionRing ..
  have tr (f : End ℂ V) (c : ℕ → ℂ) (h : ∀ p, (P p).map k ≤ f.eigenspace (c p)) :
      ∃ h : ∀ y ∈ U, f y ∈ U, (f.restrict h).trace ℂ U = ∑ p ∈ Finset.range (n + 1), hodge Z n p * c p := by
    have mp (p) : Set.MapsTo f ((P p).map k) ((P p).map k) := fun y l => by rw [End.mem_eigenspace_iff.1 (h p l)]; exact Submodule.smul_mem _ _ l
    refine ⟨_, (LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup _ ind mp U (u2.antisymm (u3.trans u1))).trans (Finset.sum_congr rfl fun p _ => ?_)⟩
    rw [show f.restrict (mp p) = c p • .id from LinearMap.ext fun y => Subtype.ext (End.mem_eigenspace_iff.1 (h p y.2)), map_smul, LinearMap.trace_id, hd, smul_eq_mul, mul_comm]
  have e := Dim.equiv k m _ ker
  rw [u1.antisymm (u2.trans u3), ← co] at e
  have b : finrank ℂ U = betti Z n := e.finrank_eq
  refine ⟨⟨e.finiteDimensional, le_antisymm ?_ (iSup_le fun p => co ▸ pc p ▸ Submodule.map_mono (le p)), ?_⟩, b, fun z => tr _ _ (act z)⟩
  · simp only [co, pc, ← Submodule.map_iSup]
    rintro _ ⟨a, c, rfl⟩
    obtain ⟨β, l, r⟩ : k a ∈ (⨆ p, P p).map k := (iSup₂_le fun p _ => Submodule.map_mono (le_iSup P p) : _ ≤ _) (u2 (I.mem c))
    exact ⟨β, l, sub_eq_zero.1 ((map_sub ..).symm.trans ((ker _ (sub_mem (iSup_le le l) c)).1 (by rw [map_sub, r, sub_self])))⟩
  · obtain ⟨h, t⟩ := tr 1 (fun _ => 1) fun p y _ => End.mem_eigenspace_iff.2 (one_smul ..).symm
    rw [show LinearMap.restrict (1 : End ℂ V) h = .id from rfl, LinearMap.trace_id, b] at t
    simp only [mul_one] at t
    exact_mod_cast t

end GeneralLinearForms.DeRham
