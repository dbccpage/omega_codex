import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.FilteredComplement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
section

open MvPolynomial IsLocalRing

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FiniteRingSubquotient
variable {O B I : Type} [CommRing O] [CommRing B] [Algebra O B]

theorem near [IsLocalRing O] (x : I → O) (hx : ∀ i, x i ∈ maximalIdeal O) (P : MvPolynomial I O) :
    eval x P - eval 0 P ∈ maximalIdeal O := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa [add_sub_add_comm] using add_mem hp hq
  | mul_X p i hp => simpa using Ideal.mul_mem_left _ _ (hx i)

theorem vanish [IsDomain O] [IsLocalRing B] [Finite I] {N : ℕ} {c : Fin (N + 1) → O} (hc : Function.Injective c)
    (cm : ∀ a, algebraMap O B (c a) ∈ maximalIdeal B) (hN : maximalIdeal B ^ N = ⊥)
    (b : I → B) (hb : ∀ i, b i ∈ maximalIdeal B) (P : MvPolynomial I O)
    (h : ∀ σ : I → Fin (N + 1), eval (fun i => c (σ i)) P = 0) : aeval b P = 0 := by
  classical
  set T : Finset O := Finset.univ.image c
  have Tc : T.card = N + 1 := by
    rw [Finset.card_image_of_injective _ hc]; simp
  have Tne : T.Nonempty := by rw [← Finset.card_pos, Tc]; omega
  obtain ⟨hh, -, e⟩ := combinatorial_nullstellensatz_exists_linearCombination (fun _ : I => T) (fun _ => Tne) P
    (fun x hx => by
      choose σ hσ using fun i => Finset.mem_image.1 (hx i)
      have := h fun i => σ i
      simpa [hσ] using this)
  have key : ∀ i, aeval b (∏ r ∈ T, (X i - MvPolynomial.C r)) = 0 := fun i => by
    rw [map_prod]
    have m : ∏ r ∈ T, aeval b (X i - MvPolynomial.C r : MvPolynomial I O) ∈ maximalIdeal B ^ (N + 1) := by
      rw [← Tc, ← Finset.prod_const]
      refine Ideal.prod_mem_prod fun r hr => ?_
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr
      rw [map_sub, aeval_X, aeval_C]
      exact sub_mem (hb i) (cm a)
    have := Ideal.pow_le_pow_right (Nat.le_succ N) m
    rw [hN] at this
    exact this
  rw [e, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_eq_mul, map_mul, key, mul_zero]

theorem grid_core [IsDomain O] [IsLocalRing O] [IsLocalRing B] [Finite B] {N : ℕ} {c : Fin (N + 1) → O}
    (hc : Function.Injective c) (c0 : ∀ a, c a ∈ maximalIdeal O)
    (cm : ∀ a, algebraMap O B (c a) ∈ maximalIdeal B) (hN : maximalIdeal B ^ N = ⊥)
    (hres : ∀ b : B, ∃ o : O, ¬ IsUnit (b - algebraMap O B o)) :
    ∃ (S : Type) (_ : Finite S) (C : Subalgebra O (S → O)) (f : C →ₐ[O] B), Nonempty S ∧
      Function.Surjective f ∧ IsLocalRing C ∧ ∀ d : C, ∃ o : O, ∀ s, d.1 s - o ∈ maximalIdeal O := by
  classical
  let J := ↥(maximalIdeal B)
  let S := J → Fin (N + 1)
  have : Fintype S := Fintype.ofFinite S
  let ev : MvPolynomial J O →ₐ[O] (S → O) := AlgHom.pi fun σ => aeval fun i => c (σ i)
  have ev_a : ∀ P σ, ev P σ = eval (fun i => c (σ i)) P := fun P σ => by
    simp [ev, AlgHom.pi, eval, eval₂Hom, eval₂_eq]
  let C := ev.range
  let ev' : MvPolynomial J O →ₐ[O] C := ev.rangeRestrict
  have hs : Function.Surjective ev' := ev.rangeRestrict_surjective
  let g : MvPolynomial J O →ₐ[O] B := aeval fun i => i.1
  have hk : ∀ P ∈ RingHom.ker ev', g P = 0 := fun P hP => by
    refine vanish hc cm hN _ (fun i => i.2) P fun σ => ?_
    have := congrArg (fun d : C => d.1 σ) (RingHom.mem_ker.1 hP)
    rw [← ev_a]
    exact this
  have gs : Function.Surjective g := fun b => by
    obtain ⟨o, ho⟩ := hres b
    have hm : b - algebraMap O B o ∈ maximalIdeal B := (mem_maximalIdeal _).2 ho
    refine ⟨X ⟨_, hm⟩ + MvPolynomial.C o, ?_⟩
    simp [g]
  let e := Ideal.quotientKerAlgEquivOfSurjective hs
  let f : C →ₐ[O] B := (Ideal.Quotient.liftₐ (RingHom.ker ev') g hk).comp e.symm.toAlgHom
  have fe : ∀ P, f (ev' P) = g P := fun P => by
    have : e.symm (ev' P) = Ideal.Quotient.mk _ P := (AlgEquiv.symm_apply_eq _).2 rfl
    change Ideal.Quotient.liftₐ (RingHom.ker ev') g hk (e.symm (ev' P)) = g P
    rw [this]
    rfl
  have cl : ∀ d : C, ∃ o : O, ∀ s, d.1 s - o ∈ maximalIdeal O := fun d => by
    obtain ⟨P, rfl⟩ := hs d
    refine ⟨eval 0 P, fun σ => ?_⟩
    have := near (fun i => c (σ i)) (fun i => c0 _) P
    rw [← ev_a] at this
    exact this
  let s0 : S := fun _ => 0
  let ch : C →+* ResidueField O := (residue O).comp ((Pi.evalRingHom (fun _ => O) s0).comp C.val.toRingHom)
  have jint : (C.val.toRingHom : C →+* (S → O)).IsIntegral :=
    RingHom.IsIntegral.tower_top (algebraMap O C) _ (by
      have : (C.val.toRingHom).comp (algebraMap O C) = algebraMap O (S → O) := C.val.comp_algebraMap
      rw [this]; exact Algebra.IsIntegral.isIntegral)
  have jl := RingHom.IsIntegral.isLocalHom jint Subtype.val_injective
  have lh : IsLocalHom ch := ⟨fun d hd => by
    have u0 : IsUnit (d.1 s0) := isUnit_of_map_unit (residue O) _ hd
    refine jl.map_nonunit d (Pi.isUnit_iff.2 fun s => ?_)
    by_contra hn
    obtain ⟨o, ho⟩ := cl d
    have h1 : d.1 s ∈ maximalIdeal O := (mem_maximalIdeal _).2 hn
    have h2 : d.1 s0 ∈ maximalIdeal O := by
      have := add_mem (sub_mem (ho s0) (ho s)) h1
      simpa using this
    exact (mem_maximalIdeal _).1 h2 u0⟩
  refine ⟨S, inferInstance, C, f, ⟨s0⟩, fun b => ?_, ch.domain_isLocalRing, cl⟩
  obtain ⟨P, rfl⟩ := gs b
  exact ⟨_, fe P⟩
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FiniteRingSubquotient
end
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.FontaineLaffailleLifts IsLocalRing Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FiniteRingSubquotient
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem unit_lift {A K : Type} [CommRing A] [IsLocalRing A] [Field K] (f : A →+* K)
    (hf : Function.Surjective f) (M : Matrix (Fin n) (Fin n) A) (h : IsUnit (M.map f)) : IsUnit M := by
  have := IsLocalHom.of_surjective f hf
  rw [isUnit_iff_isUnit_det] at h ⊢
  have e : f M.det = (M.map f).det := RingHom.map_det f M
  rw [← e] at h
  exact IsLocalHom.map_nonunit _ h

theorem map_periodAlgebraMap_map {A K : Type} [CommRing A] [CommRing K] [Algebra ℤ_[p] A] [Algebra ℤ_[p] K] (f : A →ₐ[ℤ_[p]] K)
    (M : Matrix (Fin n) (Fin n) A) : (M.map (aR p _)).map (mx f).R = (M.map f).map (aR p K) :=
  Matrix.ext fun _ _ => Mor.morphism_map_coeff _ _

theorem frobeniusMatrix_map {A K : Type} [CommRing A] [CommRing K] [Algebra ℤ_[p] A] [Algebra ℤ_[p] K] (f : A →ₐ[ℤ_[p]] K)
    (μ : Fin n → ℕ) (U : Matrix (Fin n) (Fin n) A) : (weightScaledMatrix p μ μ U).map f = weightScaledMatrix p μ μ (U.map f) := by
  ext i j; simp [weightScaledMatrix]

theorem rebase_core {h : ℕ} {A K : Type} [CommRing A] [Algebra ℤ_[p] A] [Field K] [Algebra ℤ_[p] K]
    (f : A →ₐ[ℤ_[p]] K) {ρ : Γ p → GL (Fin n) A} {X₀ : GL (Fin n) K} {μ : Fin n → ℕ}
    {Y₀ : Matrix (Fin n) (Fin n) (AinfWithCoefficients p K)} {X'' : GL (Fin n) A} {Y'' : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)}
    (hA : IsFiniteLocalPadicAlgebra p A) (hK : Finite K) (hp : 4 * h + 7 ≤ p) (hf : Function.Surjective f)
    (F'' : IsFontaineLaffaille (p := p) h X'' μ ρ Y'') (F0 : IsFontaineLaffaille (p := p) h X₀ μ (BreuilKisin.psh f.toRingHom ρ) Y₀) :
    ∃ X Y, IsFontaineLaffaille (p := p) h X μ ρ Y ∧ GeneralLinearGroup.map f.toRingHom X = X₀ ∧ Y.map (mx f).R = Y₀ := by
  classical
  have := hA.1
  have := hA.2
  have : Module.Finite ℤ_[p] K := Module.Finite.of_finite
  have h0 : (p : K) = 0 := FB.p_zero
  have F2 := AinfFrobeniusEquations.IsFontaineLaffaille.map f F''
  obtain ⟨U0, U0', f0, -, h1, -, r0, W0, e0⟩ := isFontaineLaffaille_iso h0 hp F0 F2
  choose s hs using fun x : K => hf x
  let U : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => if μ i < μ j then 0 else s (U0 i j)
  have fU : Fil μ μ U := fun i j hij => by simp [U, hij]
  have mU : U.map f = U0 := Matrix.ext fun i j => by
    by_cases hij : μ i < μ j
    · simp [U, hij, f0 i j hij]
    · simp only [Matrix.map_apply, U, Matrix.of_apply, if_neg hij]; exact hs _
  have uU0 : IsUnit U0 := IsUnit.of_mul_eq_one U0' h1
  have uU : IsUnit U := unit_lift f.toRingHom hf U (by change IsUnit (U.map f); rw [mU]; exact uU0)
  have up0 : IsUnit (weightScaledMatrix p μ μ U0) := by
    have e : weightScaledMatrix p μ μ U0 = (X₀⁻¹).val * (U0 * (GeneralLinearGroup.map f.toRingHom X'').val) := by
      rw [r0, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [e]
    exact (Units.isUnit _).mul (uU0.mul (Units.isUnit _))
  have uP : IsUnit (weightScaledMatrix p μ μ U) := unit_lift f.toRingHom hf _ (by
    change IsUnit ((weightScaledMatrix p μ μ U).map f); rw [frobeniusMatrix_map, mU]; exact up0)
  let Ug : GL (Fin n) A := uU.unit
  let Pg : GL (Fin n) A := uP.unit
  let X : GL (Fin n) A := Ug * X'' * Pg⁻¹
  have hXU : U * X''.val = X.val * weightScaledMatrix p μ μ U := by
    change U * X''.val = (Ug * X'' * Pg⁻¹).val * Pg.val
    rw [Units.val_mul, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
      Units.val_mul]; rfl
  have hX0 : GeneralLinearGroup.map f.toRingHom X = X₀ := Units.ext <| by
    have e1 := congrArg (Matrix.map · f) hXU
    simp only [Matrix.map_mul, frobeniusMatrix_map f, mU] at e1
    exact (up0.mul_left_inj).1 (e1.symm.trans r0)
  obtain ⟨-, -, lift⟩ := fLex p n h A X μ hA (by omega) F0.le
  obtain ⟨-, l2⟩ := lift K f
  obtain ⟨ρs, Ys, Fs, -, ys⟩ := l2 hf inferInstance (BreuilKisin.psh f.toRingHom ρ) Y₀ (hX0 ▸ F0)
  obtain ⟨c, W, e1, e2⟩ := fLmor p n n h A X X'' μ μ ρs ρ Ys Y'' U hA (by omega) Fs F'' fU hXU
  obtain ⟨Q, hQ⟩ := F2.inv
  have Kp := pkF h0
  have e3 := congrArg (Matrix.map · (mx f).R) e1
  have hm : (mx f).f (mu p) = mu p := rfl
  simp only [Matrix.map_mul, Matrix.map_add _ (map_add _), FB.map_smul_ringHom, map_pow, Mor.morphism_map_ainf, hm, map_periodAlgebraMap_map, mU, ys] at e3
  have key : ((c.map f) - 1).map (aR p K) * Y''.map (mx f).R =
      iR p K (mu p) ^ (h + 1) •
      (iR p K (mu p) ^ (p - 1 - (h + 1)) • (Y₀ * (W.map (mx f).R - W0))) := by
    rw [map_sub_one_mul, smul_smul, ← pow_add, show h + 1 + (p - 1 - (h + 1)) = p - 1 by omega, e3]
    conv_lhs => rw [e0]
    rw [← Matrix.mul_sub, add_sub_add_left_eq_sub, ← smul_sub, Matrix.mul_smul]
  have c1 : c.map f = 1 := sub_eq_zero.1 (zero_of_dvd' Kp.nzd Kp.am hQ key)
  have uc : IsUnit c := unit_lift f.toRingHom hf c (by change IsUnit (c.map f); rw [c1]; exact isUnit_one)
  let cg : GL (Fin n) A := uc.unit
  have F3 := AinfFrobeniusEquations.IsFontaineLaffaille.conj Fs cg⁻¹
  have hρ : (fun g => cg⁻¹ * ρs g * cg⁻¹⁻¹) = ρ := funext fun g => by
    have : ρs g * cg = cg * ρ g := Units.ext (e2 g)
    rw [inv_inv, mul_assoc, this, inv_mul_cancel_left]
  rw [hρ] at F3
  refine ⟨X, _, F3, hX0, ?_⟩
  have mc : (cg⁻¹).val.map f = 1 := by
    have e : cg.val * (cg⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have e' := congrArg (Matrix.map · f) e
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero f) (map_one f)] at e'
    rwa [show cg.val.map f = 1 from c1, Matrix.one_mul] at e'
  rw [Matrix.map_mul, map_periodAlgebraMap_map, mc, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, ys]

theorem rebase : Rebase p := by
  intro h n A K _ _ _ _ f ρ X₀ μ Y₀ hA hK hp hf ⟨X1, μ1, Y1, F1⟩ F0
  have : Module.Finite ℤ_[p] K := Module.Finite.of_finite
  have h0 : (p : K) = 0 := FB.p_zero
  have F1K := AinfFrobeniusEquations.IsFontaineLaffaille.map f F1
  obtain ⟨π, hπ⟩ := ex_perm (wt_eq h0 (by omega) F1K F0)
  have F2 := TameTaylorWilesSystems.FontaineLaffailleLifts.IsFontaineLaffaille.perm F1 π
  rw [← hπ] at F2
  exact rebase_core f hA hK hp hf F2 F0
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FiniteRingSubquotient
end
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.FontaineLaffailleLifts IsLocalRing Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FiniteRingSubquotient
variable {p : ℕ} [Fact p.Prime]

theorem max_map {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra (OE E) B] [IsLocalRing B]
    (hres : ∀ b : B, ∃ o : OE E, ¬ IsUnit (b - algebraMap _ B o)) {o : OE E} (ho : o ∈ maximalIdeal (OE E)) :
    algebraMap (OE E) B o ∈ maximalIdeal B := by
  rw [mem_maximalIdeal]
  rintro ⟨u, hu⟩
  obtain ⟨o', h'⟩ := hres (u⁻¹ : Bˣ).val
  have e : u.val * ((u⁻¹ : Bˣ).val - algebraMap _ B o') = algebraMap _ B (1 - o * o') := by
    rw [mul_sub, Units.mul_inv, hu, map_sub, map_one, map_mul]
  have u1 : IsUnit (1 - o * o') := by
    by_contra hn
    have h1 : 1 - o * o' ∈ maximalIdeal (OE E) := (mem_maximalIdeal _).2 hn
    have h2 := add_mem h1 (Ideal.mul_mem_right o' _ ho)
    rw [sub_add_cancel] at h2
    exact (mem_maximalIdeal _).1 h2 isUnit_one
  have u2 := u1.map (algebraMap (OE E) B)
  rw [← e] at u2
  exact h' (isUnit_of_mul_isUnit_right u2)
theorem grid (p : ℕ) [Fact p.Prime] : Grid p := by
  intro E B _ _ _ ⟨hB, hL, hres⟩
  obtain ⟨N, hN⟩ := (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal B) bot_ne_top) ▸
    IsArtinianRing.isNilpotent_jacobson_bot (R := B)
  let c : Fin (N + 1) → OE E := fun a => (p : OE E) * (a.val : OE E)
  have c0 : ∀ a, c a ∈ maximalIdeal (OE E) := fun a => Ideal.mul_mem_right _ _ prime_mem_maximalIdeal_integers
  have hc : Function.Injective c := fun a b e => by
    have h1 := congrArg (fun x : OE E => (x : Qp p)) e
    have h2 : ((p : Qp p)) ≠ 0 := by simpa using LocalLiftingRing.l_ne (l := p)
    simp only [c] at h1
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ h2 h1))
  obtain ⟨S, hS, C, f, h1, h2, h3, h4⟩ := grid_core hc c0 (fun a => max_map hres (c0 a)) hN hres
  refine ⟨S, hS, C, f, h1, h2, h3, fun d => ?_⟩
  obtain ⟨o, ho⟩ := h4 d
  exact ⟨o, fun s => by simpa using mem_maximalIdeal_iff_norm_lt_one₂.1 (ho s)⟩
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FiniteRingSubquotient
end
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.FontaineLaffailleLifts IsLocalRing Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FiniteRingSubquotient
variable {p : ℕ} [Fact p.Prime]

theorem sq_up (h1 : SubquotientClosure p) {h n : ℕ} {E : PadicCoeffField p} {S D : Type} [Finite S] [CommRing D] [Algebra (OE E) D]
    (e : S → D →ₐ[OE E] OE E) (he : ∀ a b, (∀ s, e s a = e s b) → a = b) (ρt : Γ p → GL (Fin n) D)
    (H : ∀ s, IsFontaineLaffailleRep h (BreuilKisin.psh (e s).toRingHom ρt)) : IsFontaineLaffailleSubquotient h E (Fin n → D) (colAct ρt) := by
  obtain ⟨c1, c2, c3⟩ := h1 h E
  have P := c3 S (fun _ => Fin n → OE E) (fun s => colAct (BreuilKisin.psh (e s).toRingHom ρt))
    (fun s => c1 n _ (H s))
  let i : (Fin n → D) →ₗ[OE E] (∀ _ : S, Fin n → OE E) :=
    { toFun := fun v s j => e s (v j)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hi : ∀ g v, i (colAct ρt g v) = fun s => colAct (BreuilKisin.psh (e s).toRingHom ρt) g (i v s) :=
    fun g v => funext fun s => funext fun a => RingHom.map_mulVec (e s).toRingHom (ρt g).val v a
  have ii : Function.Injective i := fun v w q =>
    funext fun a => he _ _ fun s => congrFun (congrFun q s) a
  exact (c2 _ (Fin n → D) _ (colAct ρt) i hi).1 ii P

theorem sq_down (h1 : SubquotientClosure p) {h n : ℕ} {E : PadicCoeffField p} {B D : Type} [CommRing B] [CommRing D] [Algebra (OE E) B]
    [Algebra (OE E) D] (f : D →ₐ[OE E] B) (hf : Function.Surjective f) {ρt : Γ p → GL (Fin n) D}
    {ρ : Γ p → GL (Fin n) B} (hρ : BreuilKisin.psh f.toRingHom ρt = ρ) (Q : IsFontaineLaffailleSubquotient h E (Fin n → D) (colAct ρt)) :
    IsFontaineLaffailleSubquotient h E (Fin n → B) (colAct ρ) := by
  obtain ⟨-, c2, -⟩ := h1 h E
  let j : (Fin n → D) →ₗ[OE E] (Fin n → B) := f.toLinearMap.compLeft (Fin n)
  have hj : ∀ g v, j (colAct ρt g v) = colAct ρ g (j v) := fun g v => funext fun a => by
    rw [← hρ]
    exact RingHom.map_mulVec f.toRingHom (ρt g).val v a
  have js : Function.Surjective j := fun v => by
    choose w hw using fun a => hf (v a)
    exact ⟨w, funext hw⟩
  exact (c2 (Fin n → B) (Fin n → D) (colAct ρ) (colAct ρt) j hj).2 js Q

theorem finiteFontaineLaffailleIsSubquotient_of_closure (h1 : SubquotientClosure p) : FiniteFontaineLaffailleIsSubquotient p := by
  intro h n E B _ _ _ _ ρ fd hp hB ⟨X, μ, Y, F⟩
  obtain ⟨S, hS, C, f, -, hf, hC, -⟩ := grid p E B fd hB
  obtain ⟨-, hBl, -⟩ := hB
  have := fd
  let fz : C →ₐ[ℤ_[p]] B := f.restrictScalars ℤ_[p]
  have fin : Module.Finite ℤ_[p] C :=
    Module.Finite.of_injective (C.val.restrictScalars ℤ_[p]).toLinearMap Subtype.val_injective
  have hA : IsFiniteLocalPadicAlgebra p C := ⟨fin, hC⟩
  obtain ⟨Xt, hX⟩ := AinfFrobeniusEquations.lift_GL fz.toRingHom hf X
  obtain ⟨-, -, L⟩ := fLex p n h C Xt μ hA (by omega) F.le
  obtain ⟨-, L2⟩ := L B fz
  obtain ⟨ρt, Yt, Ft, hρ, -⟩ := L2 hf inferInstance ρ Y (hX ▸ F)
  let e : S → (C →ₐ[OE E] OE E) := fun s => (Pi.evalAlgHom (OE E) (fun _ : S => OE E) s).comp C.val
  exact sq_down h1 f hf hρ (sq_up h1 e (fun a b q => Subtype.ext (funext q)) ρt
    fun s => ⟨_, μ, _, AinfFrobeniusEquations.IsFontaineLaffaille.map ((e s).restrictScalars ℤ_[p]) Ft⟩)
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FiniteRingSubquotient
end
end
section

namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂
theorem rebase_holds (p : ℕ) [Fact p.Prime] : Rebase p := FiniteRingSubquotient.rebase
theorem grid_property_holds (p : ℕ) [Fact p.Prime] : Grid p := FiniteRingSubquotient.grid p
theorem finiteFontaineLaffailleIsSubquotient_of_closure₂ (p : ℕ) [Fact p.Prime] (h1 : SubquotientClosure p) : FiniteFontaineLaffailleIsSubquotient p := FiniteRingSubquotient.finiteFontaineLaffailleIsSubquotient_of_closure h1
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂
end
