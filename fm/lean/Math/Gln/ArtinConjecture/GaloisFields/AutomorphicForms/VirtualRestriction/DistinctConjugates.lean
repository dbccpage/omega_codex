import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.VirtualRestriction.ArchimedeanSeparation
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical Pointwise ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InvariantMultiplierVirtual
open ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGaloisProofs.HeckeCharacterOfForm

section test
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

def TargetEmbeddingVector (s : M →+* ℂ) (a : ℂ) (t : M →+* ℂ) : ℂ :=
  if t = s then a else if t = ComplexEmbedding.conjugate s then conj a else 1

theorem Tt_ne (s : M →+* ℂ) {a : ℂ} (h : a ≠ 0) (t : M →+* ℂ) : TargetEmbeddingVector s a t ≠ 0 := by
  unfold TargetEmbeddingVector; split_ifs <;> simp [h]

theorem Tt_conj (s : M →+* ℂ) {a : ℂ} (hs : ComplexEmbedding.conjugate s = s → conj a = a) (t : M →+* ℂ) :
    TargetEmbeddingVector s a (ComplexEmbedding.conjugate t) = conj (TargetEmbeddingVector s a t) := by
  have inv : ∀ u v : M →+* ℂ, ComplexEmbedding.conjugate u = v ↔ u = ComplexEmbedding.conjugate v := fun u v =>
    ⟨fun h => by rw [← h]; exact (star_star u).symm, fun h => by rw [h]; exact star_star v⟩
  have i2 : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate s) = s := star_star s
  simp only [TargetEmbeddingVector, inv, i2]
  by_cases h1 : t = s
  · by_cases h2 : t = ComplexEmbedding.conjugate s
    · rw [if_pos h2, if_pos h1]; exact (hs (h2.symm.trans h1)).symm
    · rw [if_neg h2, if_pos h1, if_pos h1]
  · by_cases h2 : t = ComplexEmbedding.conjugate s
    · rw [if_pos h2, if_neg h1, if_pos h2, Complex.conj_conj]
    · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2, map_one]

theorem prodAt_triv (s : M →+* ℂ) (a : ℂ) (w : InfinitePlace K)
    (h : w ≠ InfinitePlace.mk (s.comp (algebraMap K M))) : prodAt w.embedding (TargetEmbeddingVector s a) = 1 := by
  refine Finset.prod_eq_one fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  have h1 : t ≠ s := fun e => h (by rw [← e, ht, InfinitePlace.mk_embedding])
  have h2 : t ≠ ComplexEmbedding.conjugate s := fun e => h (by
    rw [← InfinitePlace.mk_embedding w, ← ht, e, ← InfinitePlace.mk_conjugate_eq (s.comp (algebraMap K M))]
    rfl)
  simp [TargetEmbeddingVector, h1, h2]

theorem Xi_single {V : InfinitePlace K → ℂ} (w : InfinitePlace K) (h : ∀ x, x ≠ w → V x = 1) :
    ArchimedeanTestValue V = exp ((wt w * Real.log ‖V w‖ : ℝ) * I) * phase w (V w) := by
  refine Finset.prod_eq_single (f := fun w => exp ((wt w * Real.log ‖V w‖ : ℝ) * I) * phase w (V w)) w
    (fun x _ hx => ?_) (fun e => absurd (Finset.mem_univ w) e)
  simp [h x hx, phase]

theorem real_val (s : M →+* ℂ) (e : ℝ) :
    ∃ c : ℕ, (c = 1 ∨ c = 2) ∧ ArchimedeanTestValue (fun w : InfinitePlace K => prodAt w.embedding (TargetEmbeddingVector s (Real.exp e : ℂ))) =
      exp ((wt (InfinitePlace.mk (s.comp (algebraMap K M))) * (c * e) : ℝ) * I) := by
  set w := InfinitePlace.mk (s.comp (algebraMap K M)) with hw
  set S := ({s, ComplexEmbedding.conjugate s} : Finset (M →+* ℂ)).filter (fun t => t.comp (algebraMap K M) = w.embedding)
  have hc : S.card = 1 ∨ S.card = 2 := by
    have hpos : 0 < S.card := by
      rcases InfinitePlace.embedding_mk_eq (s.comp (algebraMap K M)) with h | h
      · exact Finset.card_pos.2 ⟨s, by simp [S, hw, h]⟩
      · exact Finset.card_pos.2 ⟨ComplexEmbedding.conjugate s, by
          simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, or_true, true_and, hw, h]; rfl⟩
    have hle : S.card ≤ 2 := (Finset.card_filter_le _ _).trans Finset.card_le_two
    omega
  refine ⟨S.card, hc, ?_⟩
  have hv : prodAt w.embedding (TargetEmbeddingVector s (Real.exp e : ℂ)) = ((Real.exp (S.card * e) : ℝ) : ℂ) := by
    rw [Real.exp_nat_mul, ofReal_pow, prodAt, ← Finset.prod_subset (s₁ := S)]
    · rw [Finset.prod_congr rfl (g := fun _ => ((Real.exp e : ℝ) : ℂ)), Finset.prod_const]
      intro t ht
      simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht.1 with rfl | rfl <;> simp only [TargetEmbeddingVector, Complex.conj_ofReal] <;> split_ifs <;> rfl
    · intro t ht
      simp only [S, Finset.mem_filter] at ht
      simp [ht.2]
    · intro t ht hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, ht, and_true, not_or] at hn
      simp [TargetEmbeddingVector, hn.1, hn.2]
  rw [Xi_single w fun x hx => prodAt_triv s _ x hx, hv]
  have n : ‖((Real.exp (S.card * e) : ℝ) : ℂ)‖ = Real.exp (S.card * e) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [n, Real.log_exp, phase, n]
  split_ifs
  · rw [div_self (by exact_mod_cast (Real.exp_pos _).ne'), mul_one]
  · rw [mul_one]

theorem unit_val (s : M →+* ℂ) (a : ℂ) (ha : ‖a‖ = 1) (hc : (InfinitePlace.mk (s.comp (algebraMap K M))).IsComplex) :
    ArchimedeanTestValue (fun w : InfinitePlace K => prodAt w.embedding (TargetEmbeddingVector s a)) =
      if (InfinitePlace.mk (s.comp (algebraMap K M))).embedding = s.comp (algebraMap K M) then a else conj a := by
  set w := InfinitePlace.mk (s.comp (algebraMap K M)) with hw
  have nr : ComplexEmbedding.conjugate (s.comp (algebraMap K M)) ≠ s.comp (algebraMap K M) := fun e =>
    (InfinitePlace.not_isReal_iff_isComplex.2 hc) ⟨_, ComplexEmbedding.isReal_iff.2 e, rfl⟩
  have hv : prodAt w.embedding (TargetEmbeddingVector s a) = if w.embedding = s.comp (algebraMap K M) then a else conj a := by
    rw [prodAt]
    by_cases h : w.embedding = s.comp (algebraMap K M)
    · rw [if_pos h, Finset.prod_eq_single_of_mem s (by simp [h]) fun t ht hts => ?_]
      · simp [TargetEmbeddingVector]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have : t ≠ ComplexEmbedding.conjugate s := fun e => nr (by rw [e] at ht; exact ht.trans h)
        simp [TargetEmbeddingVector, hts, this]
    · have h' := (InfinitePlace.embedding_mk_eq (s.comp (algebraMap K M))).resolve_left h
      rw [if_neg h, Finset.prod_eq_single_of_mem (ComplexEmbedding.conjugate s)
        (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h'.symm) fun t ht hts => ?_]
      · have : ComplexEmbedding.conjugate s ≠ s := fun e => nr (congrArg (fun u => u.comp (algebraMap K M)) e)
        simp [TargetEmbeddingVector, this]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have : t ≠ s := fun e => h (by rw [e] at ht; exact ht.symm)
        simp [TargetEmbeddingVector, hts, this]
  have n : ‖prodAt w.embedding (TargetEmbeddingVector s a)‖ = 1 := by rw [hv]; split_ifs <;> simp [ha]
  rw [Xi_single w fun x hx => prodAt_triv s _ x hx, n, phase, if_pos hc, n, ← hv]
  simp

def nm : Mˣ →* Kˣ := Units.map (Algebra.norm K)

def gU (g : M ≃ₐ[ℚ] M) : Mˣ →* Mˣ := Units.map (g : M →* M)

theorem witness [IsGalois ℚ M] (g : M ≃ₐ[ℚ] M) (hg : ∃ x : K, g (algebraMap K M x) ≠ algebraMap K M x) :
    ∃ x : Mˣ, (∀ s : M →+* ℂ, ‖s x - 1‖ < 1 / 2) ∧
      XiU (atInf (nm (K := K) (gU g x))) ≠ XiU (atInf (nm (K := K) x)) := by
  obtain ⟨s⟩ : Nonempty (M →+* ℂ) := inferInstance
  obtain ⟨x0, hx0⟩ := hg
  set s2 := s.comp (g.symm : M →+* M) with hs2
  have hι : s2.comp (algebraMap K M) ≠ s.comp (algebraMap K M) := fun e => hx0 (by
    have := s.injective (RingHom.congr_fun e x0)
    conv_rhs => rw [← AlgEquiv.apply_symm_apply g (algebraMap K M x0)]
    exact congrArg g this.symm)
  have tw : ∀ a t, TargetEmbeddingVector s a (t.comp (g : M →+* M)) = TargetEmbeddingVector s2 a t := by
    intro a t
    have e : ∀ u : M →+* ℂ, t.comp (g : M →+* M) = u ↔ t = u.comp (g.symm : M →+* M) := fun u =>
      ⟨fun h => RingHom.ext fun y => by simp [← h], fun h => RingHom.ext fun y => by simp [h]⟩
    simp only [TargetEmbeddingVector, e]
    rfl
  suffices h : ∃ a : ℂ, a ≠ 0 ∧ ‖a - 1‖ < 1 / 2 ∧ (ComplexEmbedding.conjugate s = s → conj a = a) ∧
      ArchimedeanTestValue (fun w : InfinitePlace K => prodAt w.embedding (TargetEmbeddingVector s2 a)) ≠
        ArchimedeanTestValue (fun w : InfinitePlace K => prodAt w.embedding (TargetEmbeddingVector s a)) by
    obtain ⟨a, a0, a1, ar, hne⟩ := h
    let Φ : ((M →+* ℂ) → ℂ) → ℂ × ℂ := fun X =>
      (ArchimedeanTestValue fun w : InfinitePlace K => prodAt w.embedding fun t => X (t.comp (g : M →+* M)),
       ArchimedeanTestValue fun w : InfinitePlace K => prodAt w.embedding X)
    have t2 : (fun t => TargetEmbeddingVector s a (t.comp (g : M →+* M))) = TargetEmbeddingVector s2 a := funext (tw a)
    have hΦ : ContinuousAt Φ (TargetEmbeddingVector s a) := by
      refine ContinuousAt.prodMk ?_ ?_
      · exact (Xi_cont fun w => prodAt_ne _ fun t => Tt_ne s a0 _).comp
          (f := fun X : (M →+* ℂ) → ℂ => fun w : InfinitePlace K => prodAt w.embedding fun t => X (t.comp (g : M →+* M)))
          (continuous_pi fun w => (prodAt_cont _).comp (continuous_pi fun t => continuous_apply _)).continuousAt
      · exact (Xi_cont fun w => prodAt_ne _ (Tt_ne s a0)).comp
          (f := fun X : (M →+* ℂ) → ℂ => fun w : InfinitePlace K => prodAt w.embedding X)
          (continuous_pi fun w => prodAt_cont _).continuousAt
    have U1 : ∀ᶠ X in 𝓝 (TargetEmbeddingVector s a), (Φ X).1 ≠ (Φ X).2 :=
      hΦ.preimage_mem_nhds (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds (by
        show ArchimedeanTestValue _ ≠ ArchimedeanTestValue _
        simp only [t2]; exact hne))
    have U2 : ∀ᶠ X in 𝓝 (TargetEmbeddingVector s a), ∀ t, ‖X t - 1‖ < 1 / 2 := by
      refine eventually_all.2 fun t => ?_
      have : ‖TargetEmbeddingVector s a t - 1‖ < 1 / 2 := by
        unfold TargetEmbeddingVector; split_ifs
        · exact a1
        · rw [← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]; exact a1
        · simp
      exact ((continuous_apply t).sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const this
    obtain ⟨x, hx1, hx2⟩ := approx (Tt_conj s ar) (U1.and U2)
    have x0' : x ≠ 0 := fun e => by
      have := hx2 s
      simp [e] at this
      norm_num at this
    refine ⟨Units.mk0 x x0', hx2, fun h => hx1 ?_⟩
    have e1 : ∀ y : Mˣ, (XiU (atInf (nm (K := K) y)) : ℂ) = ArchimedeanTestValue fun w : InfinitePlace K => prodAt w.embedding fun t => t (y : M) := by
      intro y
      show ArchimedeanTestValue (emb (atInf (nm (K := K) y)).val) = _
      rw [emb_atInf]
      exact congrArg ArchimedeanTestValue (funext fun w => norm_emb _ _)
    have := congrArg (fun z : Circle => (z : ℂ)) h
    simp only [e1] at this
    exact this
  set w1 := InfinitePlace.mk (s.comp (algebraMap K M)) with hw1
  set w2 := InfinitePlace.mk (s2.comp (algebraMap K M)) with hw2
  by_cases hp : w1 = w2
  · have hcj : s2.comp (algebraMap K M) = ComplexEmbedding.conjugate (s.comp (algebraMap K M)) := by
      rcases InfinitePlace.mk_eq_iff.1 hp with h | h
      · exact absurd h.symm hι
      · exact h.symm
    have hc : w1.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 fun hr =>
      hι (hcj.trans (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 hr)))
    refine ⟨exp ((1 / 4 : ℝ) * I), exp_ne_zero _, ?_, fun hs => ?_, ?_⟩
    · refine lt_of_le_of_lt ?_ (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
      rw [mul_comm]
      exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (by norm_num)
    · refine absurd (InfinitePlace.isReal_mk_iff.2 ?_) (InfinitePlace.not_isReal_iff_isComplex.2 hc)
      exact ComplexEmbedding.isReal_iff.2 (congrArg (fun u => u.comp (algebraMap K M)) hs)
    · rw [unit_val s _ (norm_exp_ofReal_mul_I _) hc, unit_val s2 _ (norm_exp_ofReal_mul_I _) (by rw [← hw2, ← hp]; exact hc), ← hw1, ← hw2, ← hp]
      have ne : exp ((1 / 4 : ℝ) * I) ≠ conj (exp ((1 / 4 : ℝ) * I)) := fun e => by
        have := congrArg Complex.im e
        rw [Complex.conj_im, exp_ofReal_mul_I_im] at this
        linarith [Real.sin_pos_of_pos_of_lt_pi (show (0 : ℝ) < 1 / 4 by norm_num) (by linarith [Real.pi_gt_three])]
      rcases InfinitePlace.embedding_mk_eq (s.comp (algebraMap K M)) with h | h
      · rw [if_pos h, if_neg (by rw [h]; exact fun e => hι e.symm)]; exact ne.symm
      · rw [if_neg (fun e => hι (hcj.trans (h.symm.trans e))), if_pos (h.trans hcj.symm)]; exact ne
  · set e : ℝ := 1 / (8 * (2 * wt w1 + 2 * wt w2 + 1))
    have p1 : 0 < wt w1 := by unfold wt; positivity
    have p2 : 0 < wt w2 := by unfold wt; positivity
    have e0 : 0 < e := by positivity
    have e1 : e ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    refine ⟨(Real.exp e : ℂ), by exact_mod_cast (Real.exp_pos e).ne', ?_, fun _ => Complex.conj_ofReal _, ?_⟩
    · rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have := Real.abs_exp_sub_one_le (x := e) (by rw [abs_of_pos e0]; linarith)
      rw [abs_of_pos e0] at this
      linarith
    · obtain ⟨c, hc, hv⟩ := real_val (K := K) s e
      obtain ⟨c', hc', hv'⟩ := real_val (K := K) s2 e
      rw [hv, hv', ← hw1, ← hw2]
      intro h
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
      have hk' : wt w2 * (c' * e) = wt w1 * (c * e) + k * (2 * Real.pi) := by
        have := congrArg Complex.im hk
        simpa [mul_comm] using this
      have bc : (c : ℝ) ≤ 2 ∧ (c' : ℝ) ≤ 2 := by
        constructor <;> norm_cast <;> omega
      have small : |wt w2 * (c' * e) - wt w1 * (c * e)| < 1 := by
        have he : (8 * (2 * wt w1 + 2 * wt w2 + 1)) * e = 1 := mul_one_div_cancel (by positivity)
        have a1 : 0 ≤ wt w2 * (c' * e) := by positivity
        have a2 : 0 ≤ wt w1 * (c * e) := by positivity
        have b1 : wt w2 * (c' * e) ≤ wt w2 * (2 * e) := by gcongr; exact bc.2
        have b2 : wt w1 * (c * e) ≤ wt w1 * (2 * e) := by gcongr; exact bc.1
        rw [abs_lt]; constructor <;> nlinarith
      have k0 : k = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        rw [hk', add_sub_cancel_left, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at small
        nlinarith [Real.pi_gt_three]
      rw [k0, Int.cast_zero, zero_mul, add_zero] at hk'
      have h2 : wt w2 * c' = wt w1 * c := mul_right_cancel₀ e0.ne' (by linarith)
      unfold wt at h2
      have h3 : (2 * (Fintype.equivFin _ w2).val + 1) * c' = (2 * (Fintype.equivFin _ w1).val + 1) * c := by exact_mod_cast h2
      refine hp (Fintype.equivFin _ |>.injective (Fin.ext ?_))
      rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> omega

end test
end ArtinGaloisProofs.InvariantMultiplierVirtual
