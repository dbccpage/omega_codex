import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.NormPreservingExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.PolynomialOrthonormality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.FixedElements

open scoped BigOperators Topology

open Filter

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

def twistedRootSystem (ε : ℕ → CC) {g : ℕ} (r : Fin g → ℕ → CC) (a : Fin g → ℤ_[p]) : Fin g → ℕ → CC :=
  fun i n => ε n ^ (PadicInt.toZModPow n (a i)).val * r i n

theorem toZMod_succ (x : ℤ_[p]) (n : ℕ) :
    (PadicInt.toZModPow (n + 1) x).val % p ^ n = (PadicInt.toZModPow n x).val := by
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n) x, ZMod.cast_eq_val, ZMod.val_natCast]

theorem twistedRootSystem_root (S : gaussFieldSetting p CC) {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε)
    {r : Fin S.g → ℕ → CC} (hr : isGaussVariableRootSystem S r) (a : Fin S.g → ℤ_[p]) :
    isGaussVariableRootSystem S (twistedRootSystem ε r a) := by
  intro i
  refine ⟨?_, fun n => ?_⟩
  · show ε 0 ^ _ * r i 0 = S.y i
    rw [hε.1, one_pow, one_mul]
    exact (hr i).1
  · show (ε (n + 1) ^ (PadicInt.toZModPow (n + 1) (a i)).val * r i (n + 1)) ^ p =
      ε n ^ (PadicInt.toZModPow n (a i)).val * r i n
    rw [mul_pow, (hr i).2 n, ← pow_mul, mul_comm _ p, pow_mul, hε.2.2 n,
      ← pow_mod_eq_of_pow_eq_one₄ (isCompatibleRootsOfUnity_pow_eq_one hε n) (PadicInt.toZModPow (n + 1) (a i)).val,
      toZMod_succ]

theorem gauss_fam [IsUltrametricDist CC] (S : gaussFieldSetting p CC) (Q : MvPolynomial (Fin S.g × ℕ) S.C') :
    ∃ (M : ℕ) (Q' : MvPolynomial (Fin S.g) S.C'), ∀ r : Fin S.g → ℕ → CC, isGaussVariableRootSystem S r →
      MvPolynomial.eval₂ S.C'.subtype (fun q => r q.1 q.2) Q =
        MvPolynomial.eval₂ S.C'.subtype (fun i => r i M) Q' := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, M = Q.vars.sup Prod.snd := ⟨_, rfl⟩
  refine ⟨M, MvPolynomial.bind₁ (fun q : Fin S.g × ℕ =>
    (MvPolynomial.X q.1 : MvPolynomial (Fin S.g) S.C') ^ (p ^ (M - q.2))) Q, ?_⟩
  intro r hr
  have e := MvPolynomial.eval₂Hom_bind₁ S.C'.subtype (fun i => r i M)
    (fun q : Fin S.g × ℕ => (MvPolynomial.X q.1 : MvPolynomial (Fin S.g) S.C') ^ (p ^ (M - q.2))) Q
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom] at e
  rw [e]
  apply MvPolynomial.eval₂_congr
  intro q c hq hc
  have hv : q ∈ Q.vars :=
    (MvPolynomial.mem_vars_iff_mem_support q).2 ⟨c, MvPolynomial.mem_support_iff.2 hc, hq⟩
  have hle : q.2 ≤ M := by rw [hM]; exact Finset.le_sup (f := Prod.snd) hv
  simp only [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
  have h1 := gaussVariableRoot_add_pow S hr q.1 q.2 (M - q.2)
  rw [Nat.add_sub_cancel' hle] at h1
  exact h1.symm

theorem norm_fam [IsUltrametricDist CC] (S : gaussFieldSetting p CC) {r r' : Fin S.g → ℕ → CC}
    (hr : isGaussVariableRootSystem S r) (hr' : isGaussVariableRootSystem S r') (Q : MvPolynomial (Fin S.g × ℕ) S.C') :
    ‖MvPolynomial.eval₂ S.C'.subtype (fun q => r q.1 q.2) Q‖ =
      ‖MvPolynomial.eval₂ S.C'.subtype (fun q => r' q.1 q.2) Q‖ := by
  obtain ⟨M, Q', h⟩ := gauss_fam S Q
  rw [h r hr, h r' hr', gaussPropertyAllLevelsAt_thm S r hr M Q', gaussPropertyAllLevelsAt_thm S r' hr' M Q']

theorem fix_subfieldClosure_of_add_mul (L : Subfield CC) (f : CC → CC)
    (hadd : ∀ x ∈ L, ∀ y ∈ L, f (x + y) = f x + f y)
    (hmul : ∀ x ∈ L, ∀ y ∈ L, f (x * y) = f x * f y) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (T : Set CC) (hTL : T ⊆ L) (hT : ∀ t ∈ T, f t = t) : ∀ x ∈ Subfield.closure T, f x = x := by
  have hcl : Subfield.closure T ≤ L := Subfield.closure_le.2 hTL
  intro x hx
  induction hx using Subfield.closure_induction with
  | mem x hx => exact hT x hx
  | one => exact h1
  | add x y hx hy ihx ihy => rw [hadd x (hcl hx) y (hcl hy), ihx, ihy]
  | neg x hx ihx =>
    have e := hadd x (hcl hx) (-x) (hcl (neg_mem hx))
    rw [add_neg_cancel, h0, ihx] at e
    linear_combination -e
  | inv x hx ihx =>
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero, h0]
    · have e := hmul x (hcl hx) x⁻¹ (hcl (inv_mem hx))
      rw [mul_inv_cancel₀ hx0, h1, ihx] at e
      exact eq_inv_of_mul_eq_one_right e.symm
  | mul x y hx hy ihx ihy => rw [hmul x (hcl hx) y (hcl hy), ihx, ihy]

theorem T_at_thm [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC]
    (S : gaussFieldSetting p CC) : rootTwistingAutExistsAt S := by
  classical
  have hp := (Fact.out : p.Prime)
  intro ε r hε hr a
  have hr' := twistedRootSystem_root S hε hr a
  set r' := twistedRootSystem ε r a with hr'def
  set R : Fin S.g × ℕ → CC := fun q => r q.1 q.2 with hR
  set R' : Fin S.g × ℕ → CC := fun q => r' q.1 q.2 with hR'
  have hn : ∀ Q : MvPolynomial (Fin S.g × ℕ) S.C',
      ‖MvPolynomial.eval₂ S.C'.subtype R Q‖ = ‖MvPolynomial.eval₂ S.C'.subtype R' Q‖ :=
    fun Q => norm_fam S hr hr' Q
  obtain ⟨Φ, hΦL, hΦK, hΦam, hΦn, hΦC, hΦr, hΦseq⟩ := exists_norm_preserving_extension_closure S.C' R R' hn
  obtain ⟨Ψ, hΨL, hΨK, hΨam, hΨn, hΨC, hΨr, hΨseq⟩ :=
    exists_norm_preserving_extension_closure S.C' R' R (fun Q => (hn Q).symm)
  have hζ : ∀ i n, ε n ^ (PadicInt.toZModPow n (a i)).val ∈ S.C' :=
    fun i n => pow_mem (eps_mem_C' S hε n) _
  have hζ0 : ∀ i n, ε n ^ (PadicInt.toZModPow n (a i)).val ≠ 0 := fun i n => by
    apply pow_ne_zero
    intro h0
    have := isCompatibleRootsOfUnity_pow_eq_one hε n
    rw [h0, zero_pow (pow_ne_zero _ hp.ne_zero)] at this
    exact zero_ne_one this
  have hLL : subfieldAdjoinFamily S.C' R' = subfieldAdjoinFamily S.C' R := by
    apply le_antisymm
    · unfold subfieldAdjoinFamily
      rw [Subfield.closure_le]
      rintro x (hx | ⟨q, rfl⟩)
      · exact Subfield.subset_closure (Or.inl hx)
      · exact mul_mem (Subfield.subset_closure (Or.inl (hζ q.1 q.2)))
          (Subfield.subset_closure (Or.inr ⟨q, rfl⟩))
    · unfold subfieldAdjoinFamily
      rw [Subfield.closure_le]
      rintro x (hx | ⟨q, rfl⟩)
      · exact Subfield.subset_closure (Or.inl hx)
      · have e : R q = (ε q.2 ^ (PadicInt.toZModPow q.2 (a q.1)).val)⁻¹ * R' q := by
          show r q.1 q.2 = (ε q.2 ^ (PadicInt.toZModPow q.2 (a q.1)).val)⁻¹ *
            (ε q.2 ^ (PadicInt.toZModPow q.2 (a q.1)).val * r q.1 q.2)
          rw [inv_mul_cancel_left₀ (hζ0 _ _)]
        rw [e]
        exact mul_mem (Subfield.subset_closure (Or.inl (inv_mem (hζ q.1 q.2))))
          (Subfield.subset_closure (Or.inr ⟨q, rfl⟩))
  set L := subfieldAdjoinFamily S.C' R with hL
  have hKK : closure (subfieldAdjoinFamily S.C' R' : Set CC) = closure (L : Set CC) := by rw [hLL]
  have hΨΦL : ∀ x ∈ L, Ψ (Φ x) = x := by
    refine fix_subfieldClosure_of_add_mul L (fun x => Ψ (Φ x)) ?_ ?_ ?_ ?_ ((S.C' : Set CC) ∪ Set.range R)
      Subfield.subset_closure ?_
    · intro x hx y hy
      show Ψ (Φ (x + y)) = Ψ (Φ x) + Ψ (Φ y)
      rw [(hΦam x (subset_closure hx) y (subset_closure hy)).1,
        (hΨam (Φ x) (subset_closure (hΦL x hx)) (Φ y) (subset_closure (hΦL y hy))).1]
    · intro x hx y hy
      show Ψ (Φ (x * y)) = Ψ (Φ x) * Ψ (Φ y)
      rw [(hΦam x (subset_closure hx) y (subset_closure hy)).2,
        (hΨam (Φ x) (subset_closure (hΦL x hx)) (Φ y) (subset_closure (hΦL y hy))).2]
    · show Ψ (Φ 0) = 0
      rw [hΦC 0 (zero_mem _), hΨC 0 (zero_mem _)]
    · show Ψ (Φ 1) = 1
      rw [hΦC 1 (one_mem _), hΨC 1 (one_mem _)]
    · rintro t (ht | ⟨q, rfl⟩)
      · show Ψ (Φ t) = t
        rw [hΦC t ht, hΨC t ht]
      · show Ψ (Φ (R q)) = R q
        rw [hΦr q, hΨr q]
  have hΦΨL : ∀ x ∈ subfieldAdjoinFamily S.C' R', Φ (Ψ x) = x := by
    refine fix_subfieldClosure_of_add_mul (subfieldAdjoinFamily S.C' R') (fun x => Φ (Ψ x)) ?_ ?_ ?_ ?_
      ((S.C' : Set CC) ∪ Set.range R') Subfield.subset_closure ?_
    · intro x hx y hy
      show Φ (Ψ (x + y)) = Φ (Ψ x) + Φ (Ψ y)
      rw [(hΨam x (subset_closure hx) y (subset_closure hy)).1,
        (hΦam (Ψ x) (subset_closure (hΨL x hx)) (Ψ y) (subset_closure (hΨL y hy))).1]
    · intro x hx y hy
      show Φ (Ψ (x * y)) = Φ (Ψ x) * Φ (Ψ y)
      rw [(hΨam x (subset_closure hx) y (subset_closure hy)).2,
        (hΦam (Ψ x) (subset_closure (hΨL x hx)) (Ψ y) (subset_closure (hΨL y hy))).2]
    · show Φ (Ψ 0) = 0
      rw [hΨC 0 (zero_mem _), hΦC 0 (zero_mem _)]
    · show Φ (Ψ 1) = 1
      rw [hΨC 1 (one_mem _), hΦC 1 (one_mem _)]
    · rintro t (ht | ⟨q, rfl⟩)
      · show Φ (Ψ t) = t
        rw [hΨC t ht, hΦC t ht]
      · show Φ (Ψ (R' q)) = R' q
        rw [hΨr q, hΦr q]
  have hΨΦ : ∀ x ∈ closure (L : Set CC), Ψ (Φ x) = x := by
    intro x hx
    obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 hx
    have t1 := hΦseq x hx u hu hux
    have t2 := hΨseq (Φ x) (hΦK x hx) (fun n => Φ (u n)) (fun n => hΦL _ (hu n)) t1
    have e : (fun n => Ψ (Φ (u n))) = u := funext fun n => hΨΦL _ (hu n)
    rw [e] at t2
    exact tendsto_nhds_unique t2 hux
  have hΦΨ : ∀ x ∈ closure (subfieldAdjoinFamily S.C' R' : Set CC), Φ (Ψ x) = x := by
    intro x hx
    obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 hx
    have t1 := hΨseq x hx u hu hux
    have t2 := hΦseq (Ψ x) (hΨK x hx) (fun n => Ψ (u n)) (fun n => hΨL _ (hu n)) t1
    have e : (fun n => Φ (Ψ (u n))) = u := funext fun n => hΦΨL _ (hu n)
    rw [e] at t2
    exact tendsto_nhds_unique t2 hux
  set K := L.topologicalClosure with hK
  have hKc : ∀ b : K, (b : CC) ∈ closure (L : Set CC) := fun b => b.2
  have hΦK' : ∀ b : K, Φ b ∈ closure (L : Set CC) := fun b => hKK ▸ hΦK b (hKc b)
  have hKc' : ∀ b : K, (b : CC) ∈ closure (subfieldAdjoinFamily S.C' R' : Set CC) := fun b => hKK ▸ hKc b
  let τ : K ≃+* K :=
    { toFun := fun b => ⟨Φ b, hΦK' b⟩
      invFun := fun b => ⟨Ψ b, hΨK b (hKc' b)⟩
      left_inv := fun b => Subtype.ext (hΨΦ b (hKc b))
      right_inv := fun b => Subtype.ext (hΦΨ b (hKc' b))
      map_mul' := fun b c => Subtype.ext (hΦam b (hKc b) c (hKc c)).2
      map_add' := fun b c => Subtype.ext (hΦam b (hKc b) c (hKc c)).1 }
  have hT0 : ((S.C' : Set CC) ∪ Set.range S.y) ⊆ L := by
    rintro t (ht | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ht)
    · rw [← (hr i).1]
      exact Subfield.subset_closure (Or.inr ⟨(i, 0), rfl⟩)
  have hfix0 : ∀ x ∈ Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y), Φ x = x := by
    refine fix_subfieldClosure_of_add_mul L Φ (fun x hx y hy => (hΦam x (subset_closure hx) y (subset_closure hy)).1)
      (fun x hx y hy => (hΦam x (subset_closure hx) y (subset_closure hy)).2)
      (hΦC 0 (zero_mem _)) (hΦC 1 (one_mem _)) _ hT0 ?_
    rintro t (ht | ⟨i, rfl⟩)
    · exact hΦC t ht
    · rw [← (hr i).1]
      show Φ (R (i, 0)) = R (i, 0)
      rw [hΦr (i, 0)]
      show ε 0 ^ _ * r i 0 = r i 0
      rw [hε.1, one_pow, one_mul]
  have hFF0 : ∀ x ∈ S.FF0, x ∈ closure (Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y) :
      Set CC) := by
    intro x hx
    rw [← SetLike.mem_coe, S.FF0_eq] at hx
    exact hx
  refine ⟨K, L.isClosed_topologicalClosure, ?_, ?_, τ, ?_, ?_, ?_⟩
  · intro x hx
    exact closure_mono (SetLike.coe_mono (Subfield.closure_le.2 hT0)) (hFF0 x hx)
  · intro i n
    exact subset_closure (Subfield.subset_closure (Or.inr ⟨(i, n), rfl⟩))
  · intro b
    exact hΦn b (hKc b)
  · intro b hb
    show Φ b = b
    obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 (hFF0 b hb)
    have hu' : ∀ n, u n ∈ L := fun n => Subfield.closure_le.2 hT0 (hu n)
    have t1 := hΦseq b (hKc b) u hu' hux
    have e : (fun n => Φ (u n)) = u := funext fun n => hfix0 _ (hu n)
    rw [e] at t1
    exact tendsto_nhds_unique t1 hux
  · intro i n h
    exact hΦr (i, n)

theorem rootTwistingAutExists_holds : rootTwistingAutExists.{u} := by
  intro p _ CC _ _ _ _ _ S
  exact T_at_thm S

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
