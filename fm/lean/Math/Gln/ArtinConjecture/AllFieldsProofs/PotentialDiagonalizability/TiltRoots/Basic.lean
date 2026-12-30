import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TiltRoots₂
open ArtinSoluble ArtinSoluble.L Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem coe_inj : Function.Injective ((↑) : PadicAlgCl p → ℂ_[p]) :=
  UniformSpace.Completion.coe_injective _

theorem root_range (n : ℕ) (π : PadicAlgCl p) (u : ℂ_[p]) (hn : 0 < n) (hu : u ^ n = (π : ℂ_[p])) :
    ∃ a : PadicAlgCl p, (a : ℂ_[p]) = u := by
  set φ : PadicAlgCl p →+* ℂ_[p] := algebraMap (PadicAlgCl p) ℂ_[p] with hφ
  have hinj : Function.Injective φ := by
    intro a b h
    apply coe_inj
    rw [PadicComplex.coe_eq, PadicComplex.coe_eq]
    exact h
  set f : (PadicAlgCl p)[X] := X ^ n - C π with hf
  have hf0 : f ≠ 0 := X_pow_sub_C_ne_zero hn π
  have hroots := roots_map_of_injective_of_card_eq_natDegree hinj (IsAlgClosed.card_roots_eq_natDegree (p := f))
  have hmap : f.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hf0
  have hz : u ∈ (f.map φ).roots := by
    rw [mem_roots hmap, IsRoot, hf, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow,
      eval_X, eval_C, hu, PadicComplex.coe_eq, sub_self]
  rw [← hroots, Multiset.mem_map] at hz
  obtain ⟨a, -, ha⟩ := hz
  exact ⟨a, by rw [PadicComplex.coe_eq]; exact ha⟩

abbrev rt (x : PadicHodge.Fl p) (n : ℕ) : PadicHodge.Fl p := ((frobeniusEquiv (PadicHodge.Fl p) p).symm)^[n] x

theorem tiltRoot_zero₂ (x : PadicHodge.Fl p) : rt x 0 = x := rfl

theorem untilt_tiltRoot_succ_pow (x : PadicHodge.Fl p) (n : ℕ) :
    PreTilt.untilt (rt x (n + 1)) ^ p = PreTilt.untilt (rt x n) := by
  rw [← map_pow, rt, Function.iterate_succ_apply', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

theorem map_tiltRoot (σ : PadicHodge.Fl p →+* PadicHodge.Fl p) (x : PadicHodge.Fl p) (n : ℕ) : σ (rt x n) = rt (σ x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rt, Function.iterate_succ_apply'] at ih ⊢
    rw [← ih]
    exact RingHom.map_frobeniusEquiv_symm (p := p) σ _

theorem frobenius_iterate_tiltRoot (x : PadicHodge.Fl p) (n : ℕ) : (frobenius (PadicHodge.Fl p) p)^[n] (rt x n) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, rt, Function.iterate_succ_apply', frobenius_apply_frobeniusEquiv_symm]
    exact ih

theorem coeff_eq_coeff_zero_tiltRoot (x : PadicHodge.Fl p) (n : ℕ) :
    Perfection.coeff (ModP (PadicHodge.PadicComplexIntegers₃ p) p) p n x = Perfection.coeff (ModP (PadicHodge.PadicComplexIntegers₃ p) p) p 0 (rt x n) := by
  have h := Perfection.coeff_iterate_frobenius (rt x n) 0 n
  rw [zero_add] at h
  rw [← h]
  congr 1
  exact (frobenius_iterate_tiltRoot x n).symm

theorem ext_untilt (a b : PadicHodge.Fl p) (h : ∀ n, PreTilt.untilt (rt a n) = PreTilt.untilt (rt b n)) : a = b := by
  refine Perfection.ext fun n => ?_
  rw [coeff_eq_coeff_zero_tiltRoot a n, coeff_eq_coeff_zero_tiltRoot b n]
  have ha := PreTilt.mk_untilt_eq_coeff_zero (rt a n)
  have hb := PreTilt.mk_untilt_eq_coeff_zero (rt b n)
  rw [h n] at ha
  exact ha.symm.trans hb

end ArtinAllFieldsProofs.TiltRoots₂
