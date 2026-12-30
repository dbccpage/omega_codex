import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.TypeDimension
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.IrreduciblePullback
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ} {k k' : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)}
  {X : GL (Fin n) (kl l)} {ψ : Fin n → G → (kl l)ˣ}

lemma qv_ne_one_of_isMaximal (k : Fld) [P.IsMaximal] : residueFieldCard₃ k P ≠ 1 := by
  intro h
  have : (P.under (NumberField.RingOfIntegers k)).IsPrime := Ideal.IsPrime.under _ _
  have nt := Ideal.Quotient.nontrivial_iff.2 this.ne_top
  rw [residueFieldCard₃, Nat.card_eq_one_iff_unique] at h
  exact not_subsingleton _ h.1

noncomputable def PrimePartPred (l q : ℕ) : ℕ := l ^ (q - 1).factorization l

lemma zeta_iff (A : CompleteNoetherianLocalAlgebra E) {q : ℕ} (hq : q ≠ 1) {ζ : A.R} (hζ : ζ - 1 ∈ maximalIdeal A.R) :
    ζ ^ q = ζ ↔ ζ ^ PrimePartPred l q = 1 := by
  rcases Nat.eq_zero_or_pos q with h0 | hpos
  · subst h0; simp only [PrimePartPred, zero_tsub, Nat.factorization_zero, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
      pow_one]; exact eq_comm
  have q2 : 2 ≤ q := by omega
  have u : IsUnit ζ := by
    refine (IsLocalRing.isUnit_or_isUnit_of_add_one (a := ζ) (b := 1 - ζ) (by ring)).resolve_right fun h => ?_
    exact (maximalIdeal.isMaximal A.R).ne_top (Ideal.eq_top_of_isUnit_mem _ (by
      rw [← neg_sub]; exact neg_mem hζ) h)
  have e1 : ζ ^ q = ζ ↔ ζ ^ (q - 1) = 1 := by
    constructor
    · intro h; refine u.mul_left_cancel ?_; rw [← pow_succ', Nat.sub_add_cancel (by omega), h, mul_one]
    · intro h; rw [← Nat.sub_add_cancel (by omega : 1 ≤ q), pow_succ, h, one_mul]
  rw [e1]
  have fac := Nat.ordProj_mul_ordCompl_eq_self (q - 1) l
  have nd : ¬ l ∣ ordCompl[l] (q - 1) := Nat.not_dvd_ordCompl (Fact.out : l.Prime) (by omega)
  constructor
  · intro h
    have hL : (ζ ^ PrimePartPred l q) ^ ordCompl[l] (q - 1) = 1 := by rw [← pow_mul, PrimePartPred, fac, h]
    refine one_of_pow A ?_ hL nd
    have := Ideal.Quotient.eq.2 hζ
    rw [← Ideal.Quotient.eq]; simp [map_pow, this]
  · intro h
    rw [← fac, pow_mul]; unfold PrimePartPred at h; rw [h, one_pow]

variable {D : InducedCharacterData E k k' P ρb X ψ} (F : InducedCharacterChoices D)

lemma rel_congr {A : CompleteNoetherianLocalAlgebra E} {T : Matrix (Fin n) (Fin n) A.R} {ζ : A.R} {ρ ρ' : Rep n A.R}
    (h : Rel F A T ζ ρ) (e : ∀ g ∈ loc k P, ρ g = ρ' g) : Rel F A T ζ ρ' := by
  obtain ⟨hT, χ, a, b, c, d⟩ := h
  exact ⟨hT, χ, a, b, c, fun g hg => by
    rw [show cj (X0A F A) ρ' g = cj (X0A F A) ρ g by simp [cj, e g hg]]; exact d g hg⟩

def eqn (n : ℕ) : Fin (n ^ 2) ≃ Fin n × Fin n := (finCongr (sq n)).trans finProdFinEquiv.symm

theorem cop {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} (U : IsUniv E (loc k P) ρb R ρ) {T : CompleteNoetherianLocalAlgebra E} {y : T.R}
    (hT : TameLiftingRingPresentation.IsRootOfUnityRing ((residueFieldCard₃ k' P - 1).factorization l) T y) :
    ∃ (fT : T.R →ₐ[OE E] R.R) (x : Fin (n ^ 2) → R.R) (TR : Matrix (Fin n) (Fin n) R.R) (ζR : R.R),
      PolarisedDeformation.IsCop (fun _ : Unit => T) (n ^ 2) R (fun _ => fT) x ∧ Rel F R TR ζR ρ ∧ fT y = ζR - 1 ∧
      ζR ^ l ^ (residueFieldCard₃ k' P - 1).factorization l = 1 := by
  have := D.K.2.1
  have hqn : residueFieldCard₃ k' P ≠ 1 := qv_ne_one_of_isMaximal k'
  obtain ⟨TR, ζR, hrel, hz1, hzq⟩ := P2 F R U.1
  have hzL : ζR ^ l ^ (residueFieldCard₃ k' P - 1).factorization l = 1 := (zeta_iff R hqn hz1).1 hzq
  obtain ⟨fT, hfT, -⟩ := hT.up R ζR hz1 hzL
  refine ⟨fT, fun j => TR (eqn n j).1 (eqn n j).2, TR, ζR, ⟨fun j => hrel.1 _ _, fun A fA a ha => ?_⟩,
    hrel, hfT, hzL⟩
  have hA1 : (1 + fA () y) - 1 ∈ maximalIdeal A.R := by simpa using map_max (fA ()) hT.mem
  have hAL : (1 + fA () y) ^ l ^ (residueFieldCard₃ k' P - 1).factorization l = 1 := by
    have := congrArg (fA ()) hT.rel; simpa using this
  have hAq := (zeta_iff A hqn hA1).2 hAL
  set TA : Matrix (Fin n) (Fin n) A.R := Matrix.of fun i j => a ((eqn n).symm (i, j))
  have hTA : ∀ i j, TA i j ∈ maximalIdeal A.R := fun i j => ha _
  obtain ⟨ρA, hρA, hrelA⟩ := P1 F A hTA hA1 hAq
  obtain ⟨φ, hφ, huq⟩ := U.2 A ρA hρA
  have r1 := rel_congr F (rel_map F hrel φ) hφ
  obtain ⟨eT, eζ⟩ := P4 F A r1 hrelA
  refine ⟨φ, ⟨fun _ => (hT.up A _ hA1 hAL).unique (y₁ := φ.comp fT) (y₂ := fA ())
      (by rw [AlgHom.comp_apply, hfT, map_sub, eζ, map_one]) (by ring), fun j => ?_⟩,
    fun ψ' ⟨h1, h2⟩ => huq ψ' ?_⟩
  · have := congrFun₂ eT (eqn n j).1 (eqn n j).2
    simp only [Matrix.map_apply] at this
    rw [this]; simp [TA]
  · have r2 := rel_map F hrel ψ'
    have e1 : TR.map ψ' = TA := by
      ext i j; have := h2 ((eqn n).symm (i, j)); simpa [TA] using this
    have e2 : ψ' ζR = 1 + fA () y := by
      have := congrArg (fun φ => φ y) (h1 ()); simp only [AlgHom.comp_apply, hfT, map_sub, map_one] at this
      rw [← this]; ring
    rw [e1, e2] at r2
    exact P3 F A r2 hrelA
end TameTaylorWilesSystems.TameRingComponents
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.TameRingComponents
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ} {k k' : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)}
  {X : GL (Fin n) (kl l)} {ψ : Fin n → G → (kl l)ˣ} {D : InducedCharacterData E k k' P ρb X ψ} (F : InducedCharacterChoices D)

lemma pt_zeta {R : CompleteNoetherianLocalAlgebra E} {TR : Matrix (Fin n) (Fin n) R.R} {ζR : R.R} {ρ : Rep n R.R} (hrel : Rel F R TR ζR ρ)
    {L : ℕ} (hL : ζR ^ l ^ L = 1) {e : ℕ} (he : ¬ l ∣ e) (z : PolarisedDeformation.Pt R)
    (hz : ((ρ F.τ' ^ e).val).map z = 1) : z ζR = 1 := by
  obtain ⟨hT, χ, hχ, -, c2, c3⟩ := hrel
  have hτ := mem_loc_of_mem_inertia F.hτ.1
  have hτH := D.sub hτ
  obtain ⟨W, hW, -⟩ := W_ex R hT
  set d : Fin n → R.R := fun i => av F R χ ((D.gr i)⁻¹ * F.τ' * D.gr i)
  have hM : inducedMatrix₂ F R (av F R χ) TR F.τ' = Matrix.diagonal d := by
    ext i j; rw [inducedMatrix_apply_of_mem F R _ hT hτ, Matrix.diagonal_apply]
  have e1 : (cj (X0A F R) ρ F.τ').val * W.val = W.val * Matrix.diagonal d := by rw [hW, c3 _ hτH, hM]
  have e2 : ∀ m : ℕ, ((cj (X0A F R) ρ F.τ') ^ m).val * W.val = W.val * Matrix.diagonal d ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Units.val_mul, Matrix.mul_assoc, e1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have e3 : (cj (X0A F R) ρ F.τ') ^ e = X0A F R * ρ F.τ' ^ e * (X0A F R)⁻¹ := by
    have := map_pow (MulAut.conj (X0A F R)) (ρ F.τ') e
    rw [MulAut.conj_apply, MulAut.conj_apply] at this
    rw [cj]; exact this.symm
  set zm := (z : R.R →+* Ql l).mapMatrix (m := Fin n)
  have h1 : zm ((cj (X0A F R) ρ F.τ') ^ e).val = 1 := by
    rw [e3, Units.val_mul, Units.val_mul, map_mul, map_mul]
    change _ * ((ρ F.τ' ^ e).val.map z) * _ = 1
    rw [hz, Matrix.mul_one, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have h2 := congrArg zm (e2 e)
  rw [map_mul, map_mul, h1, Matrix.one_mul] at h2
  have h3 : zm (Matrix.diagonal d ^ e) = 1 := by
    have := congrArg (zm (W⁻¹).val * ·) h2
    simp only [← Matrix.mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one,
      Matrix.one_mul] at this
    exact this.symm
  have h4 : (z (d D.i0)) ^ e = 1 := by
    have := congrFun₂ h3 D.i0 D.i0
    simpa [zm, Matrix.diagonal_pow, Matrix.map_apply] using this
  have hd0 : d D.i0 = algebraMap (OE E) R.R (F.T0 F.τ') * ζR := by
    simp only [d, D.gr0, inv_one, one_mul, mul_one, av, c2]
  obtain ⟨e1, he1, hT0⟩ := F.T0e
  have e10 : e1 ≠ 0 := fun h => he1 (h ▸ dvd_zero l)
  set u := z (algebraMap (OE E) R.R (F.T0 F.τ'))
  have hu : u ^ e1 = 1 := by rw [← map_pow, ← map_pow, hT0 _ hτ, map_one, map_one]
  have u0 : u ≠ 0 := fun h => by rw [h, zero_pow e10] at hu; exact zero_ne_one hu
  rw [hd0, map_mul] at h4
  have hv : (z ζR) ^ (e * e1) = 1 := by
    have a1 : (u * z ζR) ^ (e * e1) = 1 := by rw [pow_mul, h4, one_pow]
    have a2 : u ^ (e * e1) = 1 := by rw [mul_comm, pow_mul, hu, one_pow]
    rw [mul_pow, a2, one_mul] at a1; exact a1
  have hv2 : (z ζR) ^ (l ^ L) = 1 := by rw [← map_pow, hL, map_one]
  have cop : Nat.Coprime (e * e1) (l ^ L) := Nat.Coprime.pow_right _ (Nat.coprime_comm.1
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun h => ((Nat.Prime.dvd_mul Fact.out).1 h).elim he he1))
  exact (pow_eq_one_iff_of_coprime cop).1 ⟨hv, hv2⟩

omit F in
theorem _root_.TameTaylorWilesSystems.rw : T.InducedCharacterLiftingRing := by
  intro l n _ E k k' P ρb X ψ R ρ K fd le fd' n0 nrm idx Xr dgl dist tr U
  have D : InducedCharacterData E k k' P ρb X ψ := ⟨K, fd, le, fd', n0, nrm, idx, Xr, dgl, dist, tr, over_of U.1⟩
  obtain ⟨F⟩ := InducedCharacterChoices.ex D
  obtain ⟨T, y, hT⟩ := TameTaylorWilesSystems.TameLiftingRingPresentation.tEx l E ((residueFieldCard₃ k' P - 1).factorization l) fd
  obtain ⟨fT, x, TR, ζR, hcop, hrel, hfy, hzL⟩ := cop F U hT
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := TameTaylorWilesSystems.TameLiftingRingPresentation.clauses l E _ n T y R (fun _ => fT) x fd hT hcop
  refine ⟨c1, c2, c3, c4, fun hq => c5 ?_, fun e he z z' hzz => c6 z z' ?_ ?_⟩
  · rcases Nat.eq_zero_or_pos (residueFieldCard₃ k' P) with h0 | hpos
    · rw [h0]; simp
    · refine Nat.factorization_eq_zero_of_not_dvd fun h => hq ?_
      exact ((Nat.modEq_iff_dvd' hpos).2 h).symm
  · show z (fT y) = 0
    rw [hfy, map_sub, pt_zeta F hrel hzL he z (hzz _ F.hτ.1).1, map_one, sub_self]
  · show z' (fT y) = 0
    rw [hfy, map_sub, pt_zeta F hrel hzL he z' (hzz _ F.hτ.1).2, map_one, sub_self]
end TameTaylorWilesSystems.TameRingComponents
end
