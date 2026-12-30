import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TrinomialRootField
open Polynomial PadicHodge
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

theorem exists_coe_of_pow {n : ℕ} (hn : 0 < n) (c : PadicAlgCl p) (z : ℂ_[p]) (h : z ^ n = (c : ℂ_[p])) :
    ∃ y : PadicAlgCl p, (y : ℂ_[p]) = z := by
  by_cases hc : c = 0
  · subst hc
    refine ⟨0, ?_⟩
    have : z ^ n = 0 := by rw [h]; simp
    rw [pow_eq_zero_iff hn.ne'] at this
    rw [this]; simp
  obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  have hy00 : y0 ≠ 0 := by rintro rfl; exact hc (by rw [← hy0, zero_pow hn.ne'])
  haveI : NeZero (n : PadicAlgCl p) := ⟨Nat.cast_ne_zero.2 hn.ne'⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : PadicAlgCl p, IsPrimitiveRoot ζ n := by
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic n (PadicAlgCl p))
      (degree_cyclotomic_pos n _ hn).ne'
    exact ⟨ζ, (isRoot_cyclotomic_iff).1 hζ⟩
  let f : PadicAlgCl p →+* ℂ_[p] := UniformSpace.Completion.coeRingHom
  have hf : Function.Injective f := UniformSpace.Completion.coe_injective _
  have hζ' : IsPrimitiveRoot (f ζ) n := hζ.map_of_injective hf
  have hy0' : (f y0) ≠ 0 := by rw [map_ne_zero_iff f hf]; exact hy00
  have hc' : (c : ℂ_[p]) ≠ 0 := by
    intro e; apply hc; apply hf; rw [map_zero]; exact e
  have hw : (z / f y0) ^ n = 1 := by
    rw [div_pow, ← map_pow, hy0, h]
    exact div_self hc'
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one hw
  refine ⟨ζ ^ i * y0, ?_⟩
  have : z = f ζ ^ i * f y0 := by rw [hi]; field_simp
  rw [this]
  show f (ζ ^ i * y0) = f ζ ^ i * f y0
  rw [map_mul, map_pow]

def xr (x : Fl p) (a : ℕ) : Fl p := (frobeniusEquiv (Fl p) p).symm^[a] x

def rho (x : Fl p) (a : ℕ) : PadicAlgCl p :=
  if h : ∃ y : PadicAlgCl p, (y : ℂ_[p]) = ((PreTilt.untilt (xr x a) : PadicComplexIntegers₃ p) : ℂ_[p]) then h.choose else 0

theorem untilt_tiltRoot_pow (x : Fl p) (a : ℕ) : (PreTilt.untilt (xr x a)) ^ p ^ a = PreTilt.untilt x :=
  PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x a

theorem rho_spec {x : Fl p} {π : PadicAlgCl p} (hx : ((PreTilt.untilt x : PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p])) (a : ℕ) :
    (rho x a : ℂ_[p]) = ((PreTilt.untilt (xr x a) : PadicComplexIntegers₃ p) : ℂ_[p]) := by
  have h : ∃ y : PadicAlgCl p, (y : ℂ_[p]) = ((PreTilt.untilt (xr x a) : PadicComplexIntegers₃ p) : ℂ_[p]) := by
    refine exists_coe_of_pow (n := p ^ a) (pow_pos (Fact.out : p.Prime).pos a) π _ ?_
    rw [← hx, ← untilt_tiltRoot_pow x a]; rfl
  rw [rho, dif_pos h]; exact h.choose_spec

theorem coe_injective' : Function.Injective ((↑) : PadicAlgCl p → ℂ_[p]) := UniformSpace.Completion.coe_injective _

theorem rho_zero {x : Fl p} {π : PadicAlgCl p} (hx : ((PreTilt.untilt x : PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p])) :
    rho x 0 = π :=
  coe_injective' (by rw [rho_spec hx]; exact hx)

theorem tiltRoot_succ_pow_p (x : Fl p) (a : ℕ) : xr x (a + 1) ^ p = xr x a := by
  simp only [xr, Function.iterate_succ_apply']
  rw [← frobenius_def, ← frobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem coe_pow' (a : PadicAlgCl p) (k : ℕ) : ((a ^ k : PadicAlgCl p) : ℂ_[p]) = (a : ℂ_[p]) ^ k :=
  map_pow (UniformSpace.Completion.coeRingHom (α := PadicAlgCl p)) a k

theorem rho_succ {x : Fl p} {π : PadicAlgCl p} (hx : ((PreTilt.untilt x : PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p])) (a : ℕ) :
    rho x (a + 1) ^ p = rho x a := by
  apply coe_injective'
  rw [coe_pow', rho_spec hx, rho_spec hx, ← tiltRoot_succ_pow_p x a, map_pow]
  norm_cast

theorem rho_pow_add {x : Fl p} {π : PadicAlgCl p} (hx : ((PreTilt.untilt x : PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p]))
    (a e : ℕ) : rho x (a + e) ^ p ^ e = rho x a := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ', pow_mul, ← add_assoc, rho_succ hx, ih]

theorem rho_pow {x : Fl p} {π : PadicAlgCl p} (hx : ((PreTilt.untilt x : PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p]))
    (a : ℕ) : rho x a ^ p ^ a = π := by
  have := rho_pow_add hx 0 a
  rwa [zero_add, rho_zero hx] at this

theorem σF_symm (g : Γ p) (y : Fl p) :
    σF g ((frobeniusEquiv (Fl p) p).symm y) = (frobeniusEquiv (Fl p) p).symm (σF g y) := by
  apply (frobeniusEquiv (Fl p) p).injective
  rw [RingEquiv.apply_symm_apply, frobeniusEquiv_apply, frobenius_def, ← map_pow, ← frobenius_def,
    ← frobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem galois_tiltRoot (g : Γ p) (x : Fl p) (a : ℕ) : σF g (xr x a) = xr (σF g x) a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [xr, xr, Function.iterate_succ_apply', Function.iterate_succ_apply', σF_symm, ← xr, ih, xr]

theorem coe_σO (g : Γ p) (z : PadicComplexIntegers₃ p) : ((σO g z : PadicComplexIntegers₃ p) : ℂ_[p]) = σC g (z : ℂ_[p]) := rfl

theorem σF_fix_iff {x : Fl p} {π : PadicAlgCl p} (hx : ((PreTilt.untilt x : PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p]))
    (g : Γ p) : σF g x = x ↔ ∀ a, g (rho x a) = rho x a := by
  constructor
  · intro h a
    apply coe_injective'
    rw [← σC_coe, rho_spec hx, ← coe_σO, ← untilt_σF, galois_tiltRoot, h]
  · intro h
    have hu : ∀ a, σO g (PreTilt.untilt (xr x a)) = PreTilt.untilt (xr x a) := fun a => by
      apply Subtype.ext
      rw [coe_σO, ← rho_spec hx, σC_coe, h a]
    refine Perfection.ext fun n => ?_
    have hc : Perfection.coeff (ModP (PadicComplexIntegers₃ p) p) p n x = Perfection.coeff (ModP (PadicComplexIntegers₃ p) p) p 0 (xr x n) := by
      have e1 := Perfection.coeff_iterate_frobenius (xr x n) 0 n
      rw [zero_add] at e1
      rw [← e1]
      congr 1
      have : ∀ m (z : Fl p), (frobenius (Fl p) p)^[m] ((frobeniusEquiv (Fl p) p).symm^[m] z) = z := by
        intro m
        induction m with
        | zero => intro z; rfl
        | succ m ih => intro z; rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
            ← frobeniusEquiv_apply, RingEquiv.apply_symm_apply, ih]
      exact (this n x).symm
    show σP g (Perfection.coeff (ModP (PadicComplexIntegers₃ p) p) p n x) = Perfection.coeff (ModP (PadicComplexIntegers₃ p) p) p n x
    have e1 : Perfection.coeff (ModP (PadicComplexIntegers₃ p) p) p 0 (xr x n) =
        Ideal.Quotient.mk _ (PreTilt.untilt (xr x n)) := (PreTilt.mk_untilt_eq_coeff_zero (xr x n)).symm
    rw [hc, e1]
    show Ideal.quotientMap _ (σO g) _ (Ideal.Quotient.mk _ _) = _
    rw [Ideal.quotientMap_mk, hu n]

end ArtinAllFieldsProofs.TrinomialRootField
