import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.AdditionLaw.AtOneLevel
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.ShearsAndPermutations
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.ExpansionPolynomial

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical Multiplicative
open MumfordTateTateForms.N (mx Tri)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S JetModuleSystems.Vl MumfordTateTateForms MumfordTateTateForms.LU MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
section
variable {g δ J : ℕ} [NeZero J] {S S' C : Type} [CommRing S] [CommRing S'] {m m' : SignedMove} {B : Mx g ℤ} {p p' : (Fin (g + g) → S) × (Fin (g + g) → S)}
variable (m m' B p) in
def sh₂ : Aff (LtJ g δ J) C S := .lin (1 + (m.nil B p.1 + m'.nil B p.2))
theorem sh₂_zero : (sh₂ m m' B 0 : Aff (LtJ g δ J) C S) = 1 := by simp [sh₂, nil_zero]
theorem sh₂_map (f : S →+* S') : Aff.map f (sh₂ m m' B p : Aff (LtJ g δ J) C S) = sh₂ m m' B (f ∘ p.1, f ∘ p.2) := Aff.ext (by
  change f.mapMatrix (1 + (_ + _)) = 1 + (_ + _)
  rw [map_add, map_add, map_one, ← nil_map, ← nil_map]; rfl) (Matrix.map_zero _ f.map_zero)
variable (i : m.LettersInRange δ J) (i' : m'.LettersInRange δ J) (h : ∀ x ∈ m ++ m', ∀ x' ∈ m ++ m', x.2.2 ≠ x'.2.1)
include i i'
theorem sh₂_free (o : m.IsAdmissibleMove δ) (o' : m'.IsAdmissibleMove δ) (u : IsUnit B) (n : ∃ x ∈ m', ∀ x' ∈ m, x.2 ≠ x'.2) (e : (sh₂ m m' B p : Aff (LtJ g δ J) C S) = 1) : p = 0 := by
  obtain ⟨x, a, n⟩ := n
  have e : (m.nil B p.1 + m'.nil B p.2 : Matrix (LtJ g δ J) _ S) = 0 := add_eq_left.1 (congrArg Aff.a e)
  have k : p.2 = 0 := nil_read o' i' u a fun r' r b c d f => by
    have : m.nil B p.1 r' r = 0 := by_contra fun z => let ⟨y, q, b', c', d', f'⟩ := nil_ne z
      n y q (Prod.ext (Lt.eq_of (i' x a).1 (i y q).1 (i' x a).2.2.1 (i y q).2.2.1 c c' (f.symm.trans f'))
        (Lt.eq_of (i' x a).2.1 (i y q).2.1 (i' x a).2.2.2 (i y q).2.2.2 b b' (d.symm.trans d')))
    simpa [this] using congrFun₂ e r' r
  rw [k, nil_zero, add_zero] at e
  exact Prod.ext (sh_inj (C := C) o i u (by rw [SignedMove.sh, e, add_zero, map_one])) k
include h
theorem sh₂_add : (sh₂ m m' B (p + p') : Aff (LtJ g δ J) C S) = sh₂ m m' B p * sh₂ m m' B p' := by
  rw [sh₂, sh₂, sh₂, ← map_mul]; congr 1
  simp only [add_mul, mul_add, one_mul, mul_one, Prod.fst_add, Prod.snd_add, nil_add, nil_mul i i fun x a y b => h x (by simp [a]) y (by simp [b]),
    nil_mul i i' fun x a y b => h x (by simp [a]) y (by simp [b]), nil_mul i' i fun x a y b => h x (by simp [a]) y (by simp [b]),
    nil_mul i' i' fun x a y b => h x (by simp [a]) y (by simp [b])]
  abel
theorem sh₂_unit : IsUnit (sh₂ m m' B p : Aff (LtJ g δ J) C S) :=
  ⟨⟨sh₂ m m' B p, sh₂ m m' B (-p), by rw [← sh₂_add i i' h, add_neg_cancel, sh₂_zero], by rw [← sh₂_add i i' h, neg_add_cancel, sh₂_zero]⟩, rfl⟩
omit i i' h
def tri3 (m m' m'' : SignedMove) (t : Option Bool) : SignedMove := t.elim m'' (cond · m' m)
theorem sh_dir {m'' : SignedMove} {ε : ℤˣ} (e : ∀ μ, (m''.nil B μ : Matrix (LtJ g δ J) _ ℤ) = m.nil B μ + ε • m'.nil B μ) (t) (μ : Fin (g + g) → S) :
    ((tri3 m m' m'' t).sh B μ : Aff (LtJ g δ J) C S) = sh₂ m m' B ((dir ε t).1 • μ, (dir ε t).2 • μ) := by
  rcases t with _ | _ | _ <;> simp only [tri3, dir, sh₂, SignedMove.sh, Option.elim, cond, one_smul, zero_smul, nil_zero, add_zero, zero_add]
  rw [nil_sum, nil_sum (m := m), nil_sum (m := m'), ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  ext y x
  simp only [e, Units.smul_def, Matrix.smul_apply, Matrix.add_apply, map_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
  rw [zsmul_eq_mul]; ring
def xiD (z : Fin (g + g) → S) : Fin (g + g) → S := -((StandardIntegerMatrix g).map (↑) *ᵥ z)
theorem xi_map (f : S →+* S') (z : Fin (g + g) → S) : f ∘ xiD z = xiD (f ∘ z) := by ext; simp [xiD, mulVec, dotProduct]
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} (v : Win c.F)
namespace Cx
def nf (W : ℕ) (a : Fin c.gens.κ → ℕ) (j : ℕ) (m : Fin (g + g) → c.Zn j) (d : Fin (g + g) →₀ ℕ) : BaseFunction Φ := fun τ =>
  Φ.Y (l ^ c.ν j) (fun i => (m i).val) Φ.o τ ^ W * (∏ i, (d i).factorial : ℕ) *
    MvPowerSeries.coeff d (hat Φ (fun x τ => ∏ s, c.gens.fn s x τ ^ a s) (l ^ c.ν j) (fun i => (m i).val) τ)
abbrev tM (m : SignedMove) (j : ℕ) := tq v j (R := MvPolynomial (Fin (g + g)) ℤ) (m.sh (StandardIntegerMatrix g) (xiD MvPolynomial.X))
def moveMonomialMatrixOver {R : Type} [CommRing R] (η : BaseFunction Φ → R) (m : SignedMove) (W : ℕ) (a : Fin c.gens.κ → ℕ) (j : ℕ) : Matrix ((FrameProductIndex v).ι j) ((FrameProductIndex v).ι j) R := ∑ x : Fin (g + g) → c.Zn j,
  (∑ μ : Fin (g + g) → c.Zn j, η (fun _ => MumfordTateTateForms.ee (1 / (l ^ c.ν j : ℕ)) ^ (-8 * (x ⬝ᵥ Φ.E.map (↑) *ᵥ μ)).val) • c.pm R (m.sh Φ.E μ)) ⊗ₖ
    (tM v m j).map fun P => ∑ d ∈ P.support, P.coeff d • η (nf W a j x d)
theorem moveMonomialMatrixOver_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (η m W a j) : (moveMonomialMatrixOver v η m W a j).map f = moveMonomialMatrixOver v (f ∘ η) m W a j := by
  ext; simp [moveMonomialMatrixOver, Matrix.sum_apply, ← permutationMatrix_map f, -zsmul_eq_mul]
def NumeratorsOnCover (m : SignedMove) (W D j : ℕ) : Prop := ∀ a : Fin c.gens.κ → ℕ, (∀ s, a s ≤ D) → ∀ x y y', ∀ d ∈ (tM v m j y y').support, nf W a j x d ∈ TowerFunctionSubring (c.X j)
def em₀ (j : ℕ) (f : BaseFunction Φ) : TowerFunctionSubring (c.X j) := if h : f ∈ TowerFunctionSubring (c.X j) then ⟨f, h⟩ else 0
def evS (τ : Φ.T) (j : ℕ) : TowerFunctionSubring (c.X j) →+* ℂ := (Pi.evalRingHom _ τ).comp (TowerFunctionSubring (c.X j)).subtype
variable {v} {m m' m'' : SignedMove} {ε : ℤˣ}
theorem levD {j W D : ℕ} (τ : Φ.T) {R} (hR : AdL c.gens τ ε R) (hF : ∀ y d, (R y).coeff d ∈ (at' Φ K τ).range) (o : m.IsAdmissibleMove δ) (o' : m'.IsAdmissibleMove δ)
    (h : ∀ x ∈ m ++ m', ∀ x' ∈ m ++ m', x.2.2 ≠ x'.2.1) (fr : ∃ x ∈ m', ∀ x' ∈ m, x.2 ≠ x'.2) (i : m.LettersInRange δ (c.J j)) (i' : m'.LettersInRange δ (c.J j))
    (e : ∀ B μ, (m''.nil B μ : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ) = m.nil B μ + ε • m'.nil B μ) (D0 : 1 ≤ D) (nm : ∀ t, NumeratorsOnCover v (tri3 m m' m'' t) W D j) :
    ∃ S : Set ℂ, S.Finite ∧ S ⊆ Subfield.closure (Set.range (evS (c := c) τ j)) ∧ ∀ (B : Subring ℂ) (ν k : Type) [Fintype ν] [DecidableEq ν] [Field k] [CharZero k]
      (Λ : B →+* Matrix ν ν k) (H' : Option Bool → (Fin c.gens.κ → ℕ) → Matrix ((FrameProductIndex v).ι j) ((FrameProductIndex v).ι j) B), S ⊆ B →
      (∀ t a, (H' t a).map (↑) = (moveMonomialMatrixOver v (em₀ (c := c) j) (tri3 m m' m'' t) W a j).map (evS τ j)) →
      ∃ (u : Multiplicative (_ ⊕ (Σ y, (R y).support) → ℤ) →* _) (t : _), AdditionLawLevelData (R := k) (fun i a => via Λ (H' i a)) ((fun t => (1 : Matrix ((FrameProductIndex v).ι j) _ k) ⊗ₖ Λ t) '' {t | t.1 ∈ (evS (c := c) τ j).range})
        (card (Fin c.gens.κ) * (∑ y, (R y).totalDegree + 1)) D u t ∧
        (1 - t).rank * card (Fin (g + g) → c.Zn j) ≤ 4 * Set.ncard {x : Fin (g + g) → c.Zn j | ¬Gd c.gens τ (tpt x)} * card ((FrameProductIndex v).ι j × ν) := by
  have F : ∀ f ∈ (c.X j).S, f τ ∈ Subfield.closure (Set.range (evS (c := c) τ j)) := fun f a => Subfield.subset_closure ⟨⟨f, Subring.subset_closure (.inl a)⟩, rfl⟩
  have ev : ∀ f ∈ TowerFunctionSubring (c.X j), evS (c := c) τ j (em₀ (c := c) j f) = f τ := fun f a => congrArg (evS (c := c) τ j) (dif_pos a)
  have cA : (card (Fin (g + g) → c.Zn j) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
  obtain ⟨a₁, a₂⟩ := idem (R := Matrix (c.Fx.ι j) (c.Fx.ι j) ℂ) c.std.2.1.b_dvd.1.pow (isPrimitiveRoot_exp_one_div (NeZero.ne (l ^ c.ν j))) (Φ.E.map (↑))
    (c.E_unit.map (Int.castRingHom _).mapMatrix) _ (fun _ _ => rfl) (fun μ => c.pm ℂ (sh₂ m m' Φ.E μ)) (by rw [sh₂_zero, pm_one])
    (fun μ μ' => by rw [add_comm μ, sh₂_add i i' h, permutationMatrix_mul_of_isUnit (sh₂_unit i i' h) (sh₂_unit i i' h)]) _ fun _ => rfl
  let T := fun {S : Type} [CommRing S] (z z' : Fin (g + g) → S) => tq v j (sh₂ m m' (StandardIntegerMatrix g) (xiD z, xiD z'))
  have Tm : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') z z', (T z z').map f = T (f ∘ z) (f ∘ z') := fun f z z' =>
    (affineActionMatrix_map f _).trans (congrArg _ ((sh₂_map f).trans (congrArg _ (Prod.ext (xi_map f z) (xi_map f z')))))
  have Ta := fun {S : Type} [CommRing S] (f : MvPolynomial (Fin (g + g) ⊕ Fin (g + g)) ℤ →ₐ[ℤ] S) => Tm f.toRingHom (.X ∘ .inl) (.X ∘ .inr)
  refine add_lev c.std.2.1 hR _ (fun y d => let ⟨f, a⟩ := hF y d; a ▸ F _ ((c.X j).le f.2))
    (E := (evS (c := c) τ j).range) (fun y d => let ⟨f, a⟩ := hF y d; ⟨⟨f, Subring.subset_closure (.inl ((c.X j).le f.2))⟩, a⟩) _ a₁ (fun p y x => ?_) (fun p y => ?_) (T (.X ∘ .inl) (.X ∘ .inr)) ?_ ?_
    ((2 * Real.pi * Complex.I : ℂ) • Φ.per τ)⁻¹ (fun x => card (Fin (g + g) → c.Zn j) * Φ.Ψ Φ.o (tpt x) τ 0 ^ W)
    (fun x => ⟨mul_mem (natCast_mem _ _) (pow_mem ?_ _), fun a => mul_ne_zero cA (pow_ne_zero _ a.1)⟩) D0 _
    (fun _ _ _ _ => Subfield.subset_closure ⟨_, rfl⟩) fun t a b => ?_
  · have z := F _ (c.X j).rootOfUnity_mem₃
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, pm, mx]
    exact mul_mem (inv_mem (pow_mem (natCast_mem _ _) _)) (sum_mem fun μ _ => mul_mem (mul_mem (pow_mem z _) (pow_mem z _)) (by split_ifs <;> simp))
  · rw [Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ cA), Matrix.sum_apply, Finset.sum_eq_single 0 (fun μ _ z => ?_) (by simp), sh₂_zero, pm_one]
    · simp
    · refine mul_eq_zero_of_right _ (if_neg fun q => z (sh₂_free (C := Bool × Fin (c.J j)) i i' o o' c.E_unit fr ?_))
      rw [← coe_toUnit_of_isUnit (sh₂_unit i i' h), left_eq_mul.1 ((c.eF j).eq_symm_apply.1 q)]; rfl
  · rw [Tm, ← affineActionMatrix_one (v := v), ← sh₂_zero (m := m) (m' := m') (B := StandardIntegerMatrix g)]
    simp only [T, Function.comp_def, MvPolynomial.constantCoeff_X, xiD, ← Pi.zero_def, mulVec_zero, neg_zero]; rfl
  · refine (Ta _).trans (Eq.trans ?_ (congrArg₂ (· * ·) (Ta _) (Ta _)).symm)
    rw [← affineActionMatrix_mul, ← sh₂_add i i' h]
    refine congrArg (fun p => tq v j (sh₂ m m' (StandardIntegerMatrix g) p)) (Prod.ext ?_ ?_) <;> ext1 <;> simp [xiD, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  · exact (thetaJet_zero_eq_twistedTheta _ _ _ τ).symm.trans rfl ▸ F _ ((c.X j).fibreDerivative_mem _ Φ.o 0)
  · have q : (T (.X ∘ .inl) (.X ∘ .inr)).map (MvPolynomial.aeval (R := ℤ) fun r => ∑ r', dL _ (dir ε t) r' r • (.X r' : MvPolynomial _ ℤ)) = tM v (tri3 m m' m'' t) j := by
      refine (Ta _).trans ?_
      rw [tM, sh_dir (e _)]
      refine congrArg (fun p => tq v j (sh₂ m m' (StandardIntegerMatrix g) p)) (Prod.ext ?_ ?_) <;> ext1 <;>
        simp [xiD, dL, mulVec, dotProduct, Matrix.intCast_apply, apply_ite (Int.cast (R := MvPolynomial (Fin (g + g)) ℤ)), Finset.mul_sum, mul_left_comm]
    rw [moveMonomialMatrixOver_map, moveMonomialMatrixOver, ← Finset.sum_fiberwise _ (cb (dir ε t))]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine (congrArg₂ (· ⊗ₖ ·) ((Finset.sum_congr rfl fun μ _ => congrArg₂ (· • ·) (ev _ (pow_mem (Subring.subset_closure (.inl (c.X j).rootOfUnity_mem₃)) _))
      (congrArg _ (sh_dir (e _) t μ))).trans (a₂ (dir ε t).1 (dir ε t).2 x)) rfl).trans (Matrix.ext fun y y' => ?_)
    rw [Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p w => ?_
    rw [(Finset.mem_filter.1 w).2, kroneckerMap_apply, Matrix.smul_apply _ (Matrix.map _ _), map_apply, map_apply, show MvPolynomial.aeval _ _ = _ from congrFun₂ q y.2 y'.2,
      mul_right_comm, mul_comm, smul_eq_mul, mul_assoc, differentialPairing, Finset.mul_sum _ _ (_ ^ W)]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun d u => ?_))
    rw [Function.comp, ev _ (nm t a b x _ _ d u), mul_smul_comm, ← mul_assoc]; rfl
theorem tendsto_level_pow_atTop (c : Cx A Φ K l k δ Ax) : Tendsto (fun j => l ^ c.ν j) c.UU atTop := tendsto_atTop_mono' _ ((c.ν_eq.and (c.Q_top.eventually_gt_atTop 0)).mono fun j a =>
  (Nat.pow_le_pow_iff_left two_ne_zero).1 (by
    rw [← pow_mul']; exact (Nat.pow_le_pow_right a.2 (by have := c.toRc.lam_ge; omega)).trans a.1.1)) c.Q_top
end Cx

end TranscendenceDegreeOne.E
