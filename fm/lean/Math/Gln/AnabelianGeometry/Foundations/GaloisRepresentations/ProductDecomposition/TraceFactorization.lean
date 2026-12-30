import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ProductDecomposition.TwistedCharacters
noncomputable section
open Classical MvPolynomial Filter TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.ProductRationalFactors
open HE FrobeniusDegreeDensity FrobeniusElementExistence₄ ClosedSpanComparison RealPushforwardPurity ProductConstantExtension ProductIrreducibleLimit TwistedCharacters
variable {k : Type} [Field k] {kb : Type} [Field kb] [Algebra k kb] {τ : Type} {l : ℕ} [Fact l.Prime]
theorem zero (hp : Pts) (hb : Base k kb l) {B : Type} [CommRing B] [IsDomain B] [Algebra k B] [Algebra.IsAlgebraic k B] {a : B} (ha : Nice k B a) {T : LadicGaloisSystem l B}
    (h1 : T.IsNormalizedPureSystem k kb a) (h2 : T.IsGeometricallySimple) {z} (hz : z ∈ RationalPointsOfBasicOpen k kb a 1) : ∃ ze, ze ≠ 0 ∧ IsAlgebraic ℚ ze ∧ ∀ n, T.tr n z = ze ^ n := by
  have := hb.1
  have : Algebra.IsAlgebraic B (FractionFieldClosure B) := (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing B)).2 inferInstance
  have hb' : Base k (FractionFieldClosure B) l := ⟨hb.1, ⟨inferInstance, .trans k B _⟩, hb.2.2⟩
  have h3 : (⊤ : Submodule _ _) ≤ Submodule.span (PadicAlgCl l) {(1 : Matrix (Fin T.d) (Fin T.d) (PadicAlgCl l))} := h2.2.ge.trans (Submodule.span_mono (by
    rintro _ ⟨w, hw, rfl⟩
    obtain rfl : w = 1 := AlgEquiv.ext fun x => by
      obtain ⟨n, hn, hx⟩ := per hb' fun _ : Unit => x
      simpa using GeometricSubgroupClosure.act hn (deg_zero.2 hw) (hx ())
    simp))
  have hd := h2.1
  have : Nonempty (Fin T.d) := ⟨⟨0, hd⟩⟩
  have h4 := Submodule.finrank_mono h3
  rw [finrank_span_singleton one_ne_zero, finrank_top, Module.finrank_matrix] at h4
  have hd : T.d = 1 := by simp at h4; nlinarith
  obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb ha hz
  obtain ⟨ze, hze⟩ := Submodule.mem_span_singleton.1 (h3 (Submodule.mem_top (x := (T.ρ g⁻¹).val)))
  have h5 : ∀ n, T.tr n z = ze ^ n := fun n => by
    have := tr_eq hp hb ha h1.2.2.1 hz.1 (frobenius_pow₂ hg n)
    rw [one_mul, ← inv_pow, map_pow, Units.val_pow_eq_pow_val, ← hze] at this
    simp [this, smul_pow, hd]
  refine ⟨ze, fun e => (T.ρ g⁻¹).ne_zero (by rw [← hze, e, zero_smul]), ?_, h5⟩
  simpa [h5] using (RealPushforwardConjugate.trace_dual_trace_mem_conjugatePairs hp hb ha h1.2.2.1 h1.2.2.2 le_rfl hz).1
variable {Y : Set (τ → kb)} {s : ℕ} {h : IsFrobeniusStableSet k Y} [Finite τ] [Irr Y]
theorem all (hp : Pts) (hc : Cheb) (hk : Kep) (hb : Base k kb l) (hY : IsZariskiClosedOver k Y) {a : V k (CartesianPowerSet Y s)} (ha : Nice k _ a) {T : LadicGaloisSystem l (V k (CartesianPowerSet Y s))} (h1 : T.IsNormalizedPureSystem k kb a) (h2 : T.IsGeometricallySimple)
    {e : Fin s → ℕ} {N : ℕ} (hN : 1 ≤ N) (H : ∀ᶠ x in gen _, ∀ n, 1 ≤ n → N ∣ n → Rat n (pt k x) → T.tr n (pt k (fr h e x)) = T.tr n (pt k x)) :
    ∃ m, 1 ≤ m ∧ Kb h (fun n x => T.tr n (pt k x)) (m • e) := by
  have := hb.1
  have : NeZero N := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl l) N
  obtain ⟨F, hF⟩ := deg hb (hY.pw s).st
  obtain ⟨w, hw, h3⟩ := exists_geo_trace_ne_zero_of_gs h2 F
  obtain ⟨m, hm, H⟩ := exists_multiple_each_trace_of_twisted_sum (h := h) (e := e) hp hc hk hb hY ha (fun _ : Fin N => T) 1 (fun i => ζ ^ (i : ℕ)) (fun i => ⟨h1, one_ne_zero, pow_ne_zero _ (hζ.ne_zero (by omega))⟩)
    (fun i j hij => Fin.ext (hζ.pow_inj i.2 j.2 (by simpa using mul_right_cancel₀ h3 (hij _ _ (deg_mul hF (deg_zero.2 hw)))))) (by
      filter_upwards [H] with x hx n hn hr
      by_cases hd : N ∣ n
      · rw [hx n hn hd hr]
      · have : ∑ i : Fin N, (ζ ^ (i : ℕ)) ^ n = 0 := by
          simp only [pow_right_comm ζ _ n]
          rw [Fin.sum_univ_eq_sum_range fun i => (ζ ^ n) ^ i, geom_sum_eq fun e => hd ((hζ.pow_eq_one_iff_dvd n).1 e), pow_right_comm, hζ.pow_eq_one]
          simp
        simp only [Pi.one_apply, one_mul, ← Finset.sum_mul, this, zero_mul])
  exact ⟨m, hm, H 0⟩
omit [Finite τ] [Irr Y] in
theorem rational_iff_proj_zero_and_tail [Finite k] {n} {x : CartesianPowerSet Y (s + 1)} : Rat n (pt k x) ↔ Rat n (pt k (pr 0 x)) ∧ Rat n (pt k (tl x)) := by
  simp only [rat_pt, Prod.forall, Fin.forall_fin_succ]; rfl
theorem fac (hp : Pts) (hc : Cheb) (hk : Kep) (hr : Rig) (hb : Base k kb l) (hY : IsZariskiClosedOver k Y) {A : Type} [CommRing A] [IsDomain A] [Algebra k A] (ε : A ≃ₐ[k] V k Y)
    (hA : Algebra.trdeg k A = 1) (s : ℕ) : ∀ (T : LadicGaloisSystem l (V k (CartesianPowerSet Y s))) (a), Nice k _ a → T.IsNormalizedPureSystem k kb a → T.IsGeometricallySimple →
      (∀ i, ∃ b, 1 ≤ b ∧ Kb h (fun n x => T.tr n (pt k x)) (Pi.single i b)) → ∃ (ze : PadicAlgCl l) (S : Fin s → LadicGaloisSystem l A) (a₀ : A), ze ≠ 0 ∧ IsAlgebraic ℚ ze ∧ a₀ ≠ 0 ∧
        (∀ i, (S i).IsNormalizedPureSystem k kb a₀ ∧ (S i).IsGeometricallySimple) ∧ ∀ᶠ x in gen _, ∀ n, 1 ≤ n → Rat n (pt k x) → T.tr n (pt k x) = ze ^ n * ∏ i, (S i).tr n ((pt k (pr i x)).comp ε) := by
  have := hb.1
  induction s with
  | zero =>
    intro T a ha h1 h2 _
    have : Algebra.IsAlgebraic k (V k (CartesianPowerSet Y 0)) := ⟨fun y => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [eq_C_of_isEmpty y]; exact isAlgebraic_algebraMap (y.coeff 0)⟩
    obtain ⟨y, hy⟩ := not_forall.1 fun h => ha.1 (sep h)
    obtain ⟨ze, z1, z2, z3⟩ := zero hp hb ha h1 h2 ⟨hy, rat_pt.2 fun u => u.1.elim0⟩
    exact ⟨ze, Fin.elim0, 1, z1, z2, one_ne_zero, fun i => i.elim0, Eventually.of_forall fun x n _ _ => by simp [Subsingleton.elim x y, z3]⟩
  | succ s ih =>
    intro T a ha h1 h2 H
    obtain ⟨e, he⟩ := prod hb (hY.pw s).st
    let e' := (Algebra.TensorProduct.congr ε .refl).trans e
    have he' : ∀ x u v, pt k x (e' (u ⊗ₜ v)) = (pt k (pr 0 x)).comp ε u * pt k (tl x) v := fun x u v => he x (ε u) v
    obtain ⟨b, b1, H0⟩ := H 0
    obtain ⟨a', a0, H0⟩ := of_gen hb H0
    have d := dvd_mul_right a a'
    have hN := nice ha d (mul_ne_zero ha.1 a0)
    obtain ⟨aA, aB, S, S', n1, n2, s1, s2, g1, g2, hf⟩ := hr k kb l A _ _ e' _ T b hb (.equiv inferInstance ε.symm) inferInstance hN hA (deg hb (hY.pw _).st) (functionFieldLFunctionRoots_mono_of_dvd d h1) h2 b1
      fun n hn z hz z' hz' e1 e2 => by
        obtain ⟨x, rfl⟩ := (hY.pw _).sur z
        obtain ⟨x', rfl⟩ := (hY.pw _).sur z'
        obtain rfl : x' = fr h (Pi.single 0 b) x := Subtype.ext (funext fun ⟨i, u⟩ => by
          cases i using Fin.cases with
          | zero => simpa [he', pt_mk, pr, fr] using e1 (ε.symm (Ideal.Quotient.mk _ (X u)))
          | succ i => simpa [he', pt_mk, tl, fr] using e2 (Ideal.Quotient.mk _ (X (i, u))))
        exact H0 x (ne_of (dvd_mul_left a' a) hz.1) n hn hz.2
    have gA := (tendsto_proj_generic (0 : Fin (s + 1))).eventually (gen_ne (a := ε aA) (by simpa using n1.1))
    have G : ∀ᶠ x in gen (CartesianPowerSet Y (s + 1)), ∀ n, 1 ≤ n → Rat n (pt k x) → T.tr n (pt k x) = S.tr n ((pt k (pr 0 x)).comp ε) * S'.tr n (pt k (tl x)) := by
      filter_upwards [gen_ne hN.1, gA, tendsto_tail_generic.eventually (gen_ne n2.1)] with x x1 x2 x3 n hn hx
      exact hf n hn _ ⟨x1, hx⟩ _ ⟨x2, fun u => (rational_iff_proj_zero_and_tail.1 hx).1 _⟩ _ ⟨x3, (rational_iff_proj_zero_and_tail.1 hx).2⟩ (he' x)
    obtain ⟨ze, U, a₀, z1, z2, z3, z4, z5⟩ := ih S' aB n2 s2 g2 fun i => by
      obtain ⟨b, b1, H⟩ := H i.succ
      obtain ⟨y, hy⟩ := slice ((G.and ((tend_fr h hb (Pi.single i.succ b)).eventually G)).and (H.and gA))
      have hy0 : (pt k y).comp ε aA ≠ 0 := by
        obtain ⟨_, ⟨x, hx, h0⟩, h1⟩ := hy
        exact (h1 ⟨x, hx⟩ h0).2.2
      obtain ⟨n₀, hn₀, hr⟩ := ex_rat hb (pt k y)
      obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb n1 (n := n₀) ⟨hy0, fun u => hr _⟩
      obtain ⟨N, hN, hS⟩ := pow_ne S g1.1 g
      obtain ⟨m, hm, H⟩ := all (h := h) (e := Pi.single i b) hp hc hk hb hY n2 s2 g2 (Nat.mul_pos hn₀ hN) (by
        filter_upwards [hy] with x ⟨⟨x1, x2⟩, x3, _⟩ n hn ⟨j, hj⟩ hx
        have r1 : Rat n (pt k (cn y x)) := rational_iff_proj_zero_and_tail.2 ⟨by rw [hj, mul_assoc]; exact rat_mul hr _, hx⟩
        have e1 : fr h (Pi.single i.succ b) (cn y x) = cn y (fr h (Pi.single i b) x) := Subtype.ext (funext fun ⟨i, u⟩ => by
          cases i using Fin.cases <;> simp [fr, cn, Pi.single_apply, (Fin.succ_ne_zero _).symm])
        have := ((x2 n hn (rat_fr h _ r1)).symm.trans (x3 n hn r1)).trans (x1 n hn r1)
        rw [e1] at this
        refine mul_left_cancel₀ (a := S.tr n ((pt k y).comp ε)) ?_ this
        rw [hj, mul_assoc, tr_eq hp hb n1 s1.2.2.1 hy0 (frobenius_pow₂ hg _)]
        exact hS j)
      exact ⟨m * b, Nat.mul_pos hm b1, by rwa [← smul_eq_mul, Pi.single_smul']⟩
    refine ⟨ze, Fin.cons S U, aA * a₀, z1, z2, mul_ne_zero n1.1 z3,
      Fin.cases ⟨functionFieldLFunctionRoots_mono_of_dvd (dvd_mul_right _ _) s1, g1⟩ fun i => ⟨functionFieldLFunctionRoots_mono_of_dvd (dvd_mul_left _ _) (z4 i).1, (z4 i).2⟩, ?_⟩
    filter_upwards [G, tendsto_tail_generic.eventually z5] with x x1 x2 n hn hx
    rw [x1 n hn hx, x2 n hn (rational_iff_proj_zero_and_tail.1 hx).2, Fin.prod_univ_succ, mul_left_comm]; rfl
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.ProductRationalFactors
