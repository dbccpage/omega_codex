import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.InductiveStep
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.GaugeFixing

namespace ArtinSoluble.L.GaugeRigidity
open Matrix Charts G G.Can

variable {K K' Q Z H H' σ : Type} [Field K] [Field K'] [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z] [Fintype H] [DecidableEq H]
  [Group H] [Fintype H'] [DecidableEq H'] [Group H'] [Fintype σ] {g : Matrix Q Q K} {G : Matrix (Q × H) (Q × H) K}
  {φ : H' →* H} {a : Finset Q → K} {A : Finset (Q × H) → K} {A' : Finset (Q × H') → K} {b : σ → Finset (Q × H) → K}

variable [IsAlgClosed K] [CharZero K] [Uncountable K] [IsAlgClosed K'] [Uncountable K']

theorem Solved.start [Subsingleton H] (eight : 8 ≤ Fintype.card Q) (h2 : (2 : K') ≠ 0) (hg : ∃ g : Matrix Q Q K, pminor g = a)
    (h : ∀ N : Matrix Q Q K', IsSkew id N → Spec a (pminor N)) : Solved a (part (Prod.fst : Q × H → Q) a) := by
  let := uniqueOfSubsingleton (1 : H)
  obtain ⟨U, hU⟩ := exists_univ h2 (c := (id : Q → Q)) (fun _ => rfl) 0
  refine ⟨hg, fun k => funext fun J => congrArg a Finset.image_image, ?_⟩
  rintro g rfl
  have sep {G} : Can.Sep (K := K) (Q := Q) (H := H) G := fun _ _ _ _ _ _ => Subsingleton.elim _ _
  exact ⟨_, (part_pminor_eq_pminor_submatrix Prod.fst_injective g).symm, ⟨fun _ _ => Fintype.sum_unique _, fun _ _ => Fintype.sum_unique _⟩,
    (base_univ hU h2 true).of_spec (by omega) (h _ (hU.skew _)), by simpa [large], fun _ _ _ _ _ _ x hx y => Subsingleton.elim x y ▸ hx, sep, sep,
    fun _ _ _ _ _ _ _ _ _ _ _ => ⟨∅, by simp, fun _ _ x y => by rw [Subsingleton.elim x y]⟩⟩

theorem PassesThroughSplitInertPrimes.exists_good {a : Finset (Q ⊕ Z) → K} {A A'} (hub : PassesThroughSplitInertPrimes φ A A' b) (s : Solved a A)
    (h : Step φ (part .inl a) (part (Prod.map .inl id) A) (part .inl A') b) : ∃ g G', pminor G' = part .inl A' ∧ Good g G' := by
  obtain ⟨g, rfl⟩ := s.matrix
  obtain ⟨G, rfl, hG⟩ := s.good g rfl
  obtain ⟨M, rfl⟩ := hub.matrix
  have low : Good (g.submatrix .inl .inl) (G.submatrix (Prod.map .inl id) (Prod.map .inl id)) := hG.restrict .inl (le_trans (by
    have := Fintype.card_le_of_surjective _ h.surj
    unfold GaugeRigidity.large; gcongr <;> norm_num) h.large)
  have : Nonempty Q := Fintype.card_pos_iff.1 (by have := low.four; omega)
  have m0 : (Nat.card φ.ker : K) ≠ 0 := Nat.cast_ne_zero.2 h.prime.ne_zero
  have an := (hG.anchor hub.large).scale (inv_ne_zero m0) m0
  have inj (δ : φ.ker) : Function.Injective (Prod.map (id : Q → Q) (δ.1 * ·)) := Function.injective_id.prodMap (mul_right_injective _)
  obtain ⟨C, e, push⟩ := an.exists_normal (M := M) (π := Prod.map id φ) h.prime.ne_zero (fun ⟨q, x⟩ => by
      obtain ⟨x, rfl⟩ := h.surj x
      simpa using sum_fibre φ (fun _ => (1 : K)) q x) h.one (fun t u => by
      rw [hub.artin, ev_pminor, ev_pminor, det_one_add_mul_comm, det_one_add_mul_comm (diagonal _),
        ← det_submatrix_equiv_self (Equiv.sumProdDistrib Q Z H).symm]
      generalize (Nat.card φ.ker : K) = m at m0
      generalize Equiv.sumProdDistrib Q Z H = E
      congr 2; ext x (y | y) <;> simp [one_apply, mul_assoc, m0]) fun w x k => by
    obtain ⟨δ, hδ⟩ := exists_ker (congrArg Prod.snd k).symm
    exact ⟨_, inj δ, hub.inv δ, Prod.ext (congrArg Prod.fst k).symm hδ⟩
  have eC : part .inl (pminor M) = pminor C := by rw [← e, part_pminor_eq_pminor_submatrix Sum.inl_injective]; rfl
  rw [eC, part_pminor_eq_pminor_submatrix Sum.inl_injective, part_pminor_eq_pminor_submatrix (Sum.inl_injective.prodMap Function.injective_id)] at h
  have tr := hub.inv
  have same (δ : φ.ker) : Prod.map id φ ∘ Prod.map id (δ.1 * ·) = Prod.map (id : Q → Q) φ := by ext <;> simp [φ.mem_ker.1 δ.2]
  simp only [← e, ← pminor_keep (inj _), keep_border, same] at tr
  have inv (k q q') := hG.invariant (s.inv k) (.inl q) (.inl q')
  have inv' {q q'} (n : q ≠ q') (δ : φ.ker) (x y) : C (q, δ * x) (q', δ * y) = C (q, x) (q', y) :=
    an.off_fibre (tr δ) (w := (q, x)) (x := (q', y)) (by simp [n])
  obtain ⟨s1, s2⟩ := h.sep_and_sep_transpose inv ⟨h.surj, h.prime, fun δ q q' x y => if_ctx_congr .rfl (fun _ => rfl) fun n => inv' n .., fun q q' x y => by
    by_cases n : q = q'
    · simp [off, n]
    have := push (q, φ x) (q', φ y) (by simp [n])
    have k (δ : φ.ker) : ∑ ε : φ.ker, C (q, x) (q', ε * y) = ∑ ε : φ.ker, C (q, δ * x) (q', ε * y) :=
      Fintype.sum_equiv (.mulLeft δ) _ _ fun ε => by simp [mul_assoc, inv' n]
    simp only [sum_fibre, ← k, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul] at this
    simp only [off, of_apply, if_neg n, mul_left_cancel₀ m0 this]
    rw [mul_comm]; exact inv_mul_cancel_right₀ m0 _⟩ low
  have sep {C : Matrix (Q × H') _ K} (s : Can.Sep C) : LayerInduction.Sep (Prod.map id φ) C := fun ⟨q, x⟩ ⟨q₁, y⟩ k e => by
    obtain rfl : q = q₁ := congrArg Prod.fst k
    obtain ⟨q', n, -⟩ := low.new q q q
    rw [s q q' n.symm x y fun z => e _ (by simp [n])]
  obtain ⟨G', e, k, -⟩ := h.exists_good inv (fun δ q q' x y => congrFun₂ (an.unique (sep s1) (sep s2) (tr δ)) (q, x) (q', y)) low
  exact ⟨_, G', e.trans eC.symm, k⟩

theorem Step.solved [CharZero K'] (h : Step φ a A A' b) (s : Solved a A) {a₁ : Finset (Q ⊕ Z) → K'} {A₁ A₁'} {b₁ : σ → _}
    (s₁ : Solved a₁ A₁) (h₁ : Step φ (part .inl a₁) (part (Prod.map .inl id) A₁) (part .inl A₁') b₁) (hub : PassesThroughSplitInertPrimes φ A₁ A₁' b₁)
    (sp : Spec A' (part .inl A₁')) : Solved a A' := by
  obtain ⟨_, U, e, hU⟩ := hub.exists_good s₁ h₁
  rw [← e] at h₁ sp
  obtain ⟨M, rfl, hM⟩ : ∃ M, pminor M = A' ∧ IsInv φ M := by
    obtain ⟨M, rfl⟩ := h.matrix
    exact IsInv.of_spec h.surj h.prime (fun δ => hU.invariant (h₁.inv δ)) hU.rigid hU.not_symmetrizable_of_good sp h.inv
  refine ⟨s.matrix, h.inv, ?_⟩
  rintro g rfl
  obtain ⟨G, rfl, hG⟩ := s.good g rfl
  exact (h.exists_good (fun k => hG.invariant (s.inv k)) hM hG).imp fun _ k => ⟨k.1, k.2.1⟩

theorem Step.cover (h : Step φ a A A' b) (s : Solved a A) {G'} (eg : pminor g = a) (eG : pminor G = A) (eG' : pminor G' = A')
    (hG : Good g G) (hG' : Good g G') : Cover G G' φ := by
  subst eg eG eG'
  obtain ⟨M, e, k, cov⟩ := h.exists_good (fun k => hG.invariant (s.inv k)) (fun δ => hG'.invariant (h.inv δ)) hG
  rwa [hG'.unique e k.toSums] at cov

end ArtinSoluble.L.GaugeRigidity
