import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionField.TwistOrder
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Purity.Part01
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues MultisetOfRthRoots LocalFactorRoots AugmentationRepresentation LFunctionPoleBound TwistOrder
theorem functionalEquation_of_langlands_of_weights : FunctionFieldLFunctionRoots.WeilDifferentialExists → CuspFormHypothesesConjunction → LC → K0 → W2 → BB → BoundedSeparatedVectorsPacking → FiniteClassesTameOverCover := by
  intro wd kf lc k0 w2 bb pk ka K _ _ _ _ l _ sq r hK hl hq p M S N hp p0 hM hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r3, -⟩ := kf
  obtain ⟨gen, K1, om, ψ, fr⟩ := exists_genusZeroFrobeniusCriterion wd hK l
  obtain ⟨hB, f, hr⟩ := bs hK hl hp p0
  rcases r.eq_zero_or_pos with rfl | r0
  · exact ⟨0, Fin.elim0, fun σ h => by simpa using h.1⟩
  have := FunctionFieldLFunctionRoots.infPl_holds ka K hK
  obtain ⟨io⟩ := nonempty_ringHom_padicAlgClosure_complex l
  obtain ⟨T, t1, t2⟩ : ∃ T : Finset (P ka K), T.Nonempty ∧ ∀ V ∉ T, V.1 ∉ S :=
    ⟨insert (Classical.arbitrary _) (finite_setOf_place_mem hS).toFinset, by simp, fun V k c => k (by simp [c])⟩
  obtain ⟨V₀, h0⟩ := Infinite.exists_notMem_finset T
  obtain ⟨b, hb⟩ := bb ka K l sq (r * r) hK hl hq p T N hp p0
  obtain ⟨-, l2, l3, -, l5⟩ := lc ka K l sq r hK hl hq
  let I := {σ : Gal K l r // σ.IsIrreducibleFiniteOrderDet ka ∧ σ.Ram ka ⊆ S ∧ (∀ g, (σ.ρ g).val.det ^ M = 1) ∧ ∀ g ∈ ProductFormulaTraceTheory.WildInertiaOver p S, g ∈ N → σ.ρ g = 1}
  choose A a1 a2 using fun σ : I => l2 σ.1 σ.2.1
  have un : ∀ (σ : I) (V : P ka K), V.1 ∉ S → σ.1.Unr V := fun σ V k => not_mem_ramified_iff_unramified.1 fun c => k (σ.2.2.1 c)
  have pu : ∀ σ : I, IsPureOffSet σ.1 T (A σ) io := fun σ => ⟨t1, fun V k => ⟨a2 σ V (un σ V (t2 V k)), fun x hx => by
    obtain ⟨E, -, e⟩ := (l5 _ σ.2.1).2.1
    exact ((e V _ (a2 σ V (un σ V (t2 V k)))).2 x hx).1 io⟩⟩
  have cu : ∀ σ : I, Cusp r sq (B2.sS T) (A σ) := fun σ => cuspidal_mono_places (a1 σ) fun V k c => t2 V (mt mS.2 k) (σ.2.2.1 c)
  have wi : ∀ σ : I, ∀ g ∈ ProductFormulaTraceTheory.WildInertiaOver p (B2.sS T), g ∈ N → σ.1.ρ g = 1 := fun σ g ⟨⟨s, s1, ⟨x, _, hx⟩, s2⟩, k⟩ hg => by
    by_cases m : below s ∈ S
    · exact σ.2.2.2.2 g ⟨⟨s, s1, m, s2⟩, k⟩ hg
    · exact un σ x (fun c => m (hx ▸ c)) s hx.symm g s2
  obtain ⟨R, R0, hR⟩ : ∃ R, 0 < R ∧ ∀ (σ τ : I) c, (∀ V : P ka K, V.1 ∉ B2.sS T → A σ V = (A τ).tw c V) → c ^ R = 1 :=
    ⟨_, Nat.mul_pos (Nat.mul_pos (d1 hB V₀) r0) hM, fun σ τ c h => ord hB ((pu σ).2 _ h0).1 ((pu τ).2 _ h0).1 σ.2.2.2.1 τ.2.2.2.1 (h _ (mt mS.1 h0))⟩
  obtain ⟨k, k0', k1, k2⟩ : ∃ k, 1 ≤ 2 * k ∧ R ∣ 2 * k ∧ (2 * b + 1 : ℝ) ≤ (Nat.card ka : ℝ) ^ k := ⟨R * (2 * b + 1), Nat.mul_pos two_pos (Nat.mul_pos R0 (by omega)),
    (dvd_mul_right _ _).mul_left _, by exact_mod_cast (Nat.le_mul_of_pos_left _ R0).trans (Nat.lt_pow_self Finite.one_lt_card).le⟩
  have pw : ∀ {c : ProductFormulaTraceTheory.PadicAlgClosure₃ l}, c ^ R = 1 → c ^ (2 * k) = 1 := fun h => by
    obtain ⟨m, e⟩ := k1
    rw [e, pow_mul, h, one_pow]
  have F := finite_places_deg_dvd₃ hB hr k0'
  obtain ⟨X, x1, x2⟩ : ∃ X : Finset (P ka K), (∀ x ∈ X, x.deg ∣ 2 * k ∧ x ∉ T) ∧ ∀ D : Sat ka K (ProductFormulaTraceTheory.PadicAlgClosure₃ l), D.sn (B2.sS T) (2 * k) = ∑ x ∈ X, x.deg * psm (D x) (2 * k / x.deg) :=
    ⟨_, fun x h => ((@Finset.mem_filter _ _ (_) _ _).1 h).imp F.mem_toFinset.1 (mt mS.2), fun D => snf F D _⟩
  have q0 : (0 : ℝ) < Nat.card ka := Nat.cast_pos.2 Nat.card_pos
  have s0 : sq ^ 2 ≠ 0 := hq ▸ Nat.cast_ne_zero.2 Nat.card_pos.ne'
  obtain ⟨f1, f2⟩ := pack pk (fun (σ : I) (x : X) => (√x.1.deg : ℝ) * io (psm (A σ x) (2 * k / x.1.deg)))
    (fun σ τ => ∃ c, ∀ V : P ka K, V.1 ∉ B2.sS T → A σ V = (A τ).tw c V) (C := ∑ x : X, (‖((√x.1.deg : ℝ) : ℂ)‖ * r) ^ 2) (Nat.cast_nonneg b) k2
    (fun σ => Finset.sum_le_sum fun x _ => by
      rw [norm_mul]
      have := pb hB (pu σ) (x1 x x.2).2 (2 * k / x.1.deg)
      gcongr)
    (fun σ => ⟨1, fun V _ => by simp [Sat.tw]⟩)
    (fun σ τ ⟨c, h⟩ => funext fun x => by
      rw [h x (mt mS.1 (x1 x x.2).2), Sat.tw, psm_map_mul₂, ← pow_mul, Nat.mul_div_cancel' (x1 x x.2).1, pw (hR σ τ c h), one_mul])
    fun σ τ => by
      obtain ⟨τ', hτ⟩ := (k0 ka K l sq r hK hl hq τ.1).1
      obtain ⟨π, hπ⟩ := (k0 ka K l sq r hK hl hq σ.1).2.1 r τ'
      have h := pmul (pu σ) (isPure_dual (pu τ) hτ) hπ
      obtain ⟨B, B', L, -, dj, po⟩ := r3 ka K _ gen K1 om ψ r fr sq T _ hq t1 (cu σ) r _ (cu τ)
      have c1 := hb π _ io h (fun g a c => Units.ext (by rw [hπ, hτ, map_inv, wi σ g a c, wi τ g a c]; simp)) B B' L fun x a c => dj x c a
      obtain ⟨Z, Z', z1, z2, z3⟩ := (w2 ka K l sq _ hK hl hq π T _ io h).1
      have c2 := le L.1 (fun x a c => dj x c a) z1.1 (zero_not_mem_of_norm_eq_pos q0 z3) fun n hn => (L.2 n hn).symm.trans (z1.2 n hn)
      have c3 : ∀ x ∈ B', ∀ V : P ka K, V.1 ∉ B2.sS T → A σ V = (A τ).tw (x / sq ^ 2) V := fun x hx => (po _).1 (by rwa [mul_div_cancel₀ _ s0])
      refine ⟨B'.card, ?_, Multiset.card_eq_zero.trans ⟨fun e ⟨c, h⟩ => by simpa [e] using (po c).2 h, fun e => Multiset.eq_zero_of_forall_notMem fun x hx => e ⟨_, c3 x hx⟩⟩⟩
      have e1 : psm B' (2 * k) = B'.card * (Nat.card ka : ProductFormulaTraceTheory.PadicAlgClosure₃ l) ^ (2 * k) := by
        rw [psm, Multiset.map_congr rfl (g := fun _ => (Nat.card ka : ProductFormulaTraceTheory.PadicAlgClosure₃ l) ^ (2 * k)) fun x hx => by
          rw [← mul_div_cancel₀ x s0, mul_pow, pw (hR σ τ _ (c3 x hx)), mul_one, hq]]
        simp
      have e2 := congrArg io (L.2 _ k0')
      rw [x2, e1, map_sum, ← Finset.sum_coe_sort, map_sub] at e2
      have e3 := bd (c := √(Nat.card ka)) (B.map io) (Multiset.forall_mem_map_iff.2 fun x hx => Real.le_sqrt_of_sq_le (z2 x (Multiset.mem_of_le c2 hx))) (2 * k)
      rw [← map_psm, pow_mul, Real.sq_sqrt q0.le, Multiset.card_map, ← norm_neg] at e3
      refine le_of_eq_of_le (congrArg norm ?_) (e3.trans (by gcongr))
      rw [sub_eq_iff_eq_add, neg_add_eq_sub]
      convert e2 using 2 with x
      · rw [map_mul, ip _ ((pu τ).2 _ (x1 x x.2).2).2, star_mul', Complex.star_def, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (Nat.cast_nonneg _)]
        simp
      · simp [pow_mul']
  obtain ⟨n, τ, hτ⟩ := reps _ f1
  choose j hj using hτ
  choose c hc using fun σ => f2 σ _ (hj σ)
  obtain ⟨m, υ, hυ⟩ := reps (fun σ => (j σ, c σ)) ((Set.finite_univ.prod (nthRoots R (1 : ProductFormulaTraceTheory.PadicAlgClosure₃ l)).finite_toSet).subset (by
    rintro _ ⟨σ, rfl⟩
    exact ⟨trivial, (mem_nthRoots R0).2 (hR _ _ _ (hc σ))⟩))
  refine ⟨m, fun i => (υ i).1, fun σ o1 o2 o3 o4 => ?_⟩
  obtain ⟨i, hi⟩ := hυ ⟨σ, o1, o2, o3, o4⟩
  have mt' : ∀ σ : I, MatchesAlmostEverywhere₃ σ.1 (A σ) := fun σ => mt_of_rt_outside_finite hS fun V k => a2 σ V (un σ V k)
  refine ⟨i, (l3 _ _ _ _ o1 (mt' ⟨σ, o1, o2, o3, o4⟩) (mt' _)).2 (T.finite_toSet.subset fun V k => by_contra fun a => k ?_)⟩
  rw [hc _ V (mt mS.1 a), hc (υ i) V (mt mS.1 a), (Prod.mk.inj hi).1, (Prod.mk.inj hi).2]
end PadicSections.G.PurityGeneralLinear
