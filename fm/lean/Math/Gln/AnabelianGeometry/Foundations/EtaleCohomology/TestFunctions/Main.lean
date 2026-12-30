import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TestFunctions.RankOneSystem
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TestFunctions.MonomialIndependence
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.ValuationAbove
noncomputable section
open Classical MvPolynomial Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open HE TestFunctionExceptionalSet IsCompactTestForm TestFunctionFixedPoints TestFunctionLocalConstancy TestFunctionIndependence TestFunctionOrthogonality WittVector
theorem exists_pow_sub_self_eq₂ {F : Type} [Field F] [IsAlgClosed F] {p : ℕ} (hp : 1 < p) (c : F) : ∃ a, a ^ p - a = c := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.X - Polynomial.C c) (by
    refine (Polynomial.natDegree_pos_iff_degree_pos.1 ?_).ne'
    rw [Polynomial.natDegree_sub_C, FiniteField.X_pow_card_sub_X_natDegree_eq F hp]; omega)
  exact ⟨a, by simpa [sub_eq_zero] using ha⟩

def TestFunctionsExplicitTrace : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : FunctionFieldLanglands.CoordinateChart K) [Fact C.p.Prime] (S : ValuationSubringSet K) (j : HR.Qb →+* PadicAlgCl l) (N b : ℕ) (R : Fin N → Sys C l S),
  IsAdmissibleCurveCoordinates C ka S → l ≠ C.p → ∃ (S' : ValuationSubringSet K) (D : ℕ) (u : Fin D → MvPolynomial (Fin C.m) ka) (v : MvPolynomial (Fin C.m) ka) (a₀ : MvPolynomial (Fin D) ka) (ta : Sys C l S') (tv : ℕ → (Fin 1 → ClosureCoordinateTuple C) → HR.Qb),
    (∃ (χ : AddChar (WittVector C.p (Cl K)) HR.Qb) (u₀ : MvPolynomial (Fin C.m) ka), (∀ w ∈ J C.p (Cl K), χ w = 1) ∧
      tv = fun n x => χ (∑ i ∈ Finset.range (C.f * n), teichmuller C.p ((aeval (x 0) u₀ / aeval (x 0) v) ^ C.p ^ i))) ∧ S ⊆ S' ∧ S'.Finite ∧ Cut C S' v ∧ a₀ ≠ 0 ∧ ta.c = 1 ∧ ta.d = 1 ∧ (∀ g, ta.ρ g ^ 4 = 1) ∧ IsFiniteSumOfTermsOnPoints C S' 1 1 tv ∧ (∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S' n, ta.tr n z = j (tv n fun _ => z) ∧ MvPolynomial.aeval z v ≠ 0) ∧
    (C.p = 2 → ∃ (s : ValuationSubring (Cl K)) (g : ConstantExtensionFixingSubgroup C ta.c), s ≠ ⊤ ∧ below s ∉ S ∧ InertAt g.1 s ∧ ta.ρ g ^ 2 ≠ 1) ∧
    (∀ n (x : Fin b → ClosureCoordinateTuple C), 1 ≤ n → Function.Injective x → (∀ k, x k ∈ RationalChartPoints C S' n) → LinearIndependent (Cl K) fun k i => MvPolynomial.aeval (x k) (u i)) ∧
    ∀ (g : Fin D → Cl K) (y : Cl K), (∀ i, g i ∈ kSet (K := K) C.p) → MvPolynomial.aeval g a₀ ≠ 0 →
      (y ^ C.p - y) * algebraMap K _ (MvPolynomial.aeval C.t v) = ∑ i, g i * algebraMap K _ (MvPolynomial.aeval C.t (u i)) →
      ∀ s, s ≠ ⊤ → below s ∈ S' → ∃ γ : GK K, InertAt γ s ∧ γ y ≠ y ∧ (∀ h, ta.ρ ⟨γ, h⟩ = 1) ∧ ∀ i h, (R i).ρ ⟨γ, h⟩ = 1
theorem testFunctionsExplicitTrace_holds : TestFunctionsExplicitTrace := by
  intro l _ ka K _ _ _ C _ S j N b R h hl
  have := h.2.2.1
  have := cK h
  have := cp (p := C.p) (K := K)
  have hK := h.2.2.2.1
  let e := (Fintype.equivFin (Fin b → Option (Fin C.m))).symm
  let m : Fin _ → MvPolynomial (Fin C.m) ka := fun i => ∏ k, (e i k).elim 1 X
  obtain ⟨S', v, u, f, hS, hS', ⟨V₀, hV₀, hV₁, hV₂⟩, hv0, hf, hv1, hv2⟩ := chart h fun i => aeval C.t (m i)
  let F : Fin (_ + 1) → K := Fin.cons f fun i => aeval C.t (m i)
  have hB : ∀ s : ValuationSubring (Cl K), s ≠ ⊤ → below s ∈ S' → Big C.p F (below s) := fun s hs hb => (hv2 _ hb (CapGL1AConvA.below_ne_top s hs)).2
  have hcut : Cut C S' v := by
    intro s z hz
    rw [Ne, ev_zero h hl hz]
    exact ⟨fun h1 h2 => h1 ((hv2 _ h2 (CapGL1AConvA.below_ne_top s hz.1)).1 (t_mem hz)), fun h1 h2 => h2.ne (hv1 _ h1)⟩
  have hvz : ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S' n, aeval z v ≠ 0 := fun n _ z ⟨⟨s, h1, h2⟩, _⟩ => (hcut s z h1).2 h2
  have hfs : ∀ s : ValuationSubring (Cl K), below s ∉ S' → algebraMap K (Cl K) f ∈ s := by
    intro s hs
    show f ∈ below s
    have := ((below s).valuation_le_one_iff _).2 (ev_mem C.t _ (h.2.2.2.2.2.1 _ fun h' => hs (hS h')).1 u)
    rwa [← hf, map_mul, hv1 _ hs, mul_one, ValuationSubring.valuation_le_one_iff] at this
  obtain ⟨a, h0⟩ := exists_pow_sub_self_eq₂ h.1.one_lt (algebraMap K (Cl K) f)
  obtain ⟨c, h1⟩ := exists_pow_sub_self_eq₂ h.1.one_lt (- cc C.p a (algebraMap K (Cl K) f))
  obtain ⟨χ, hχ, h4, h2⟩ : ∃ χ : AddChar (WittVector C.p (Cl K)) HR.Qb, (∀ w ∈ J C.p (Cl K), χ w = 1) ∧ (∀ w, χ w ^ 4 = 1) ∧ (C.p = 2 → χ C.p ≠ 1) := by
    by_cases e : C.p = 2
    · obtain ⟨χ, h1, h2⟩ := exists_char (p := C.p) (Cl K) HR.Qb
      exact ⟨χ, h1, fun w => by rw [← AddChar.map_nsmul_eq_pow, ← show C.p ^ 2 = 4 by rw [e]; rfl]; exact sq_smul h1 w, fun _ => h2⟩
    · exact ⟨1, fun _ _ => rfl, fun _ => by simp, fun e' => (e e').elim⟩
  let θ : GK K →* PadicAlgCl l := j.toMonoidHom.comp (TestFunctionLocalConstancy.th h hχ h0 h1)
  have hθ4 : ∀ g, θ g ^ 4 = 1 := fun g => by
    show j (χ _) ^ 4 = 1
    rw [← map_pow, h4, map_one]
  let ta : Sys C l S' := TestFunctionLocalConstancy.one S' θ ((th_lc h hχ h0 h1).comp j).continuous hθ4 (by
    intro s hs hb g hg
    obtain ⟨r, hr⟩ := res hl.symm hK s hs
    have := loc h hχ h0 h1 r hr (hfs s hb) (g := g) (N := 0) ⟨hg.1, by simpa using hg.2⟩
    rw [map_inv, Finset.sum_range_zero, AddChar.map_zero_eq_one, inv_eq_one] at this
    show j _ = 1
    rw [this, map_one])
  have hta : ∀ g : ConstantExtensionFixingSubgroup C 1, (ta.ρ g).val = Matrix.scalar (Fin 1) (θ g) := fun _ => rfl
  obtain ⟨Nn, _, _, hN⟩ := open_normal ((kill h ta).and (eventually_all.2 fun i => kill h (R i)))
  obtain ⟨a₀, ha₀, ha₁⟩ := bad_all hl.symm hK F Nn S' hS' hB
  refine ⟨S', _, Fin.cons u fun i => m i * v, v, a₀, ta, _, ⟨χ, u, hχ, rfl⟩, hS, hS', hcut, ha₀, rfl, rfl, fun g => Units.ext ?_, rp h S' u v hvz χ hχ,
    fun n hn z hz => ⟨?_, hvz n hn z hz⟩, fun e2 => ?_, fun n x hn hx hz => ?_, fun g y hg ha hy s hs hb => ?_⟩
  · exact (map_pow (Matrix.scalar (Fin 1)) (θ g) 4).symm.trans (by rw [hθ4]; exact map_one _)
  · have hex : ∃ g : ConstantExtensionFixingSubgroup C ta.c, ∃ s, ValuationLiesOverPoint C s z ∧ Fr C.p (g : GK K) s (C.f * n) := by
      obtain ⟨⟨s, hs, hb⟩, hx⟩ := hz
      obtain ⟨g, hg⟩ := frob h hl hs (fun h' => hb (hS h')) hn hx
      exact ⟨⟨g, gc_one h g⟩, s, hs, hg⟩
    rw [Sys.tr, Sys.ev, dif_pos hex, ← Matrix.trace_eq_sum_roots_charpoly]
    obtain ⟨s, hs, hg⟩ := hex.choose_spec
    obtain ⟨r, hr⟩ := res hl.symm hK s hs.1
    have hb := (hcut s z hs).1 (hvz n hn z hz)
    obtain ⟨u', u1, u2⟩ := r_ev h hs r hr u
    obtain ⟨v', v1, v2⟩ := r_ev h hs r hr v
    have e3 : r ⟨_, hfs s hb⟩ = aeval z u / aeval z v := by
      rw [eq_div_iff (hvz n hn z hz), ← u2, ← v2, ← map_mul]
      exact congrArg r (Subtype.ext (by rw [MulMemClass.coe_mul, u1, v1, ← map_mul, hf]))
    rw [← e3, ← loc h hχ h0 h1 r hr (hfs s hb) hg.2]
    exact (Matrix.trace_fin_one _).trans rfl
  · obtain ⟨s, hs, rfl⟩ := FunctionFieldLFunctionRoots₂.exists_valuationSubring_closure_above V₀ hV₂
    obtain ⟨γ, hγ, hm⟩ := ram hl.symm hK F s hs (hB s hs hV₀) (Pi.single 0 1) (fun i => by
      by_cases e : i = 0
      · subst e; exact ⟨1, le_rfl, by simp⟩
      · rw [Pi.single_eq_of_ne e]; exact k_zero) (by simp) a (by simp [Fin.sum_univ_succ, F, h0])
    refine ⟨s, ⟨γ, gc_one h γ⟩⁻¹, hs, hV₁, (absGaloisInertiaSubgroup s).inv_mem hγ, fun e => h2 e2 ?_⟩
    have e3 : θ γ⁻¹ ^ 2 = 1 := (Matrix.scalar_inj (n := Fin 1)).1 ((map_pow (Matrix.scalar (Fin 1)) _ 2).trans ((congrArg Units.val e).trans (map_one _).symm))
    have e4 : TestFunctionLocalConstancy.th h hχ h0 h1 γ⁻¹ ^ 2 = 1 := j.injective (by rw [map_pow, map_one]; exact e3)
    rw [th_inv, ← AddChar.map_nsmul_eq_pow, ← show C.p ^ 1 = 2 by rw [e2]; rfl, pow_one, nsmul_eq_mul] at e4
    rw [← e4, ← mul_one (C.p : WittVector C.p (Cl K)), mul_assoc, one_mul]
    refine congr_p hχ ?_
    have e5 := fix h h0 h1 γ 0 (by norm_num)
    rw [c0, Y0, Y0] at e5 ⊢
    rw [e2, pow_two] at e5
    rw [one_coeff_zero]
    exact (mul_left_cancel₀ (sub_ne_zero.2 hm) (e5.trans (mul_one _).symm)).symm
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    refine (mul_eq_zero.1 (indep x hx (fun k => g k * aeval (x k) v) (fun φ => ?_) k)).resolve_right (hvz n hn _ (hz k))
    have := congrFun hg (Fin.succ (e.symm φ))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ, map_mul, m, map_prod, Equiv.apply_symm_apply, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, mul_comm (aeval _ v)]
    congr 2
    exact Finset.prod_congr rfl fun i _ => by cases φ i <;> simp
  · have hy' : y ^ C.p - y = ∑ i, g i * algebraMap K _ (F i) := by
      refine mul_right_cancel₀ ((map_ne_zero (algebraMap K (Cl K))).2 hv0) ?_
      rw [hy, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← map_mul]
      cases i using Fin.cases <;> simp [F, hf]
    have : ¬ ∀ γ ∈ Nn, InertAt γ s → γ y = y := fun h' => ha (ha₁ g s hs hb ⟨g, y, rfl, hg, hy', h'⟩)
    push Not at this
    obtain ⟨γ, hγ, hi, hm⟩ := this
    have hI : ∀ c ∈ kSet (K := K) C.p, γ c = c :=
      ((((FermatCoverSystems.pc_holds₂ C.p l hl.symm ka K hK ⟨⊥, ∅⟩ s inferInstance hs).2.2.1 γ (by
        ext a; exact ((absGaloisInertiaSubgroup s).inv_mem hi).1 a)).1).2 hi).2
    obtain ⟨δ, d1, d2, d3⟩ := cluster h hl hi (by simp only [hy', map_sum, map_mul, hI _ (hg _), AlgEquiv.commutes]) hm
    exact ⟨δ, d2, d3, (hN hγ).1 δ d1, fun i => (hN hγ).2 i δ d1⟩

theorem equidistributionTestFunctions_holds : EquidistributionTestFunctions := by
  intro l _ ka K _ _ _ C _ S j N b R h hl
  obtain ⟨S', D, u, v, a₀, ta, tv, -, h3⟩ := testFunctionsExplicitTrace_holds l ka K C S j N b R h hl
  exact ⟨S', D, u, v, a₀, ta, tv, h3⟩

theorem wildTestFunctionsExist_holds : WildTestFunctionsExist := by
  intro l _ ka K _ _ _ C _ S j N b R h hl
  obtain ⟨S', D, u, v, a₀, ta, tv, h1, h2, -, h3⟩ := equidistributionTestFunctions_holds l ka K C S j N b R h hl
  exact ⟨S', D, u, v, a₀, ta, tv, h1, h2, h3⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
