import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.TriangularIdempotent.EvenIdempotent
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Matrix
namespace ArtinAllFieldsProofs.IdempotentCompression

variable {p h : ℕ} [Fact p.Prime] {ι k : Type} [Field k]
  {v : ι → Matrix (Fin h) (Fin h) k} {θ : ι → k} {𝒯 : Set ι}

inductive Flag (p : ℕ) (v : ι → Matrix (Fin h) (Fin h) k) (θ : ι → k) (𝒯 : Set ι) (M : Matrix (Fin h) (Fin h) k) :
    Submodule k (Fin h → k) → Prop
  | bot : Flag p v θ 𝒯 M ⊥
  | kill {W W' : Submodule k (Fin h → k)} : Flag p v θ 𝒯 M W → Inv v 𝒯 W → Inv v 𝒯 W' → W ≤ W' →
      (∀ x ∈ W', M *ᵥ x ∈ W) → Flag p v θ 𝒯 M W'
  | scal {W W' : Submodule k (Fin h → k)} {ζ : k} {u : Fin h → k} : Flag p v θ 𝒯 M W → Inv v 𝒯 W → Inv v 𝒯 W' →
      u ∈ W' → u ∉ W → W' = W ⊔ Submodule.span k {u} → ζ ^ (p - 1) = 1 →
      (∀ ν ∈ 𝒯, ∀ x ∈ W', v ν *ᵥ x - (ζ * θ ν) • x ∈ W) → Flag p v θ 𝒯 M W'

theorem Flag.mono {M M' : Matrix (Fin h) (Fin h) k} {W : Submodule k (Fin h → k)} (hf : Flag p v θ 𝒯 M W)
    (H : ∀ W W' : Submodule k (Fin h → k), Inv v 𝒯 W → Inv v 𝒯 W' →
      (∀ x ∈ W', M *ᵥ x ∈ W) → ∀ x ∈ W', M' *ᵥ x ∈ W) : Flag p v θ 𝒯 M' W := by
  induction hf with
  | bot => exact .bot
  | kill _ a b l c ih => exact .kill ih a b l (H _ _ a b c)
  | scal _ a b c d e f g ih => exact .scal ih a b c d e f g

theorem exists_flag (ch : (p : k) = 0) (W : Submodule k (Fin h → k)) (hW : Inv v 𝒯 W) :
    ∃ P ∈ evenAlg v θ 𝒯 p, P.2 = 1 ∧ Flag p v θ 𝒯 P.1 W := by
  induction W using WellFoundedLT.induction with
  | ind W' ih =>
    by_cases h0 : W' = ⊥
    · exact ⟨1, one_mem _, rfl, h0 ▸ .bot⟩
    have hne : {W : Submodule k (Fin h → k) | Inv v 𝒯 W ∧ W < W'}.Nonempty :=
      ⟨⊥, fun ν _ x hx => by simp [(Submodule.mem_bot k).1 hx], bot_lt_iff_ne_bot.2 h0⟩
    obtain ⟨W₁, ⟨h1, hlt⟩, hmax⟩ := (wellFounded_gt (α := Submodule k (Fin h → k))).has_min _ hne
    have simple : ∀ N : Submodule k (Fin h → k), W₁ ≤ N → N ≤ W' → Inv v 𝒯 N → N = W₁ ∨ N = W' := by
      intro N a b c
      rcases eq_or_lt_of_le b with e | e
      · exact Or.inr e
      · rcases eq_or_lt_of_le a with e' | e'
        · exact Or.inl e'.symm
        · exact absurd e' (hmax N ⟨c, e⟩)
    obtain ⟨P, hP, hP1, hf⟩ := ih W₁ hlt h1
    rcases step_dichotomy v θ 𝒯 ch h1 hW hlt.le simple with ⟨ζ, hζ, hs⟩ | ⟨Q, hQ, hQ1, hk⟩
    · obtain ⟨u, hu, hu'⟩ := SetLike.exists_of_lt hlt
      have le : W₁ ⊔ Submodule.span k {u} ≤ W' := sup_le hlt.le (by simpa using hu)
      have hinv : Inv v 𝒯 (W₁ ⊔ Submodule.span k {u}) := by
        intro ν hν x hx
        have h2 : v ν *ᵥ x - (ζ * θ ν) • x ∈ W₁ ⊔ Submodule.span k {u} := Submodule.mem_sup_left (hs ν hν x (le hx))
        simpa using add_mem h2 (Submodule.smul_mem _ (ζ * θ ν) hx)
      rcases simple _ le_sup_left le hinv with e | e
      · exact absurd (e ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)) hu'
      · exact ⟨P, hP, hP1, .scal hf h1 hW hu hu' e.symm hζ hs⟩
    · refine ⟨P * Q, mul_mem hP hQ, by rw [Prod.snd_mul, hP1, hQ1, one_mul], .kill (hf.mono ?_) h1 hW hlt.le ?_⟩
      · intro A B _ hB hk' x hx
        rw [Prod.fst_mul, ← Matrix.mulVec_mulVec]
        exact hk' _ (hB.even hQ hx)
      · intro x hx
        rw [Prod.fst_mul, ← Matrix.mulVec_mulVec]
        exact h1.even hP (hk x hx)

theorem Flag.nilpotent {P : Matrix (Fin h) (Fin h) k × k} (hP : P ∈ evenAlg v θ 𝒯 p) (h2 : P.2 = 1)
    {W : Submodule k (Fin h → k)} (hf : Flag p v θ 𝒯 P.1 W) :
    ∃ N : ℕ, ∀ x ∈ W, ((P.1 * (P.1 - 1)) ^ N) *ᵥ x = 0 := by
  induction hf with
  | bot => exact ⟨0, fun x hx => by simpa using hx⟩
  | @kill A B _ hA hB le hk ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun x hx => ?_⟩
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    refine hN _ ?_
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact hk _ (B.sub_mem (hB.even hP hx) hx)
  | @scal A B ζ u _ hA hB _ _ _ hζ hs ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun x hx => ?_⟩
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    refine hN _ ?_
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    have := scalar_even hA hζ hs hP hx
    rw [h2, one_smul] at this
    exact hA.even hP this

theorem Flag.triangular {E : Matrix (Fin h) (Fin h) k × k} (hE : E ∈ evenAlg v θ 𝒯 p) (h2 : E.2 = 1)
    (idem : E.1 * E.1 = E.1) {W : Submodule k (Fin h → k)} (hf : Flag p v θ 𝒯 E.1 W) :
    ∃ (m : ℕ) (a : Fin m → Fin h → k) (ζ : Fin m → k), (∀ i, ζ i ^ (p - 1) = 1) ∧ LinearIndependent k a ∧
      (∀ i, a i ∈ W ∧ E.1 *ᵥ a i = a i) ∧ (∀ x ∈ W, E.1 *ᵥ x ∈ Submodule.span k (Set.range a)) ∧
      ∀ w : List ι, (∀ ν ∈ w, ν ∈ 𝒯) → ∀ j,
        E.1 *ᵥ ((w.map v).prod *ᵥ a j) - (ζ j ^ w.length * (w.map θ).prod) • a j ∈
          Submodule.span k (a '' Set.Iio j) := by
  induction hf with
  | bot =>
    exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, linearIndependent_empty_type, fun i => i.elim0,
      fun x hx => by simp [(Submodule.mem_bot k).1 hx], fun _ _ j => j.elim0⟩
  | @kill A B _ hA hB le hk ih =>
    obtain ⟨m, a, ζ, hζ, li, ha, hsp, ht⟩ := ih
    refine ⟨m, a, ζ, hζ, li, fun i => ⟨le (ha i).1, (ha i).2⟩, fun x hx => ?_, ht⟩
    · have := hsp _ (hk x hx)
      rwa [Matrix.mulVec_mulVec, idem] at this
  | @scal A B c u _ hA hB hu hu' hsup hc hs ih =>
    obtain ⟨m, a, ζ, hζ, li, ha, hsp, ht⟩ := ih
    have le : A ≤ B := hsup ▸ le_sup_left
    have hd : E.1 *ᵥ u - u ∈ A := by
      have := scalar_even hA hc hs hE hu
      rwa [h2, one_smul] at this
    have hn : E.1 *ᵥ u ∉ A := fun hc' => hu' (by simpa using A.sub_mem hc' hd)
    have hn' : E.1 *ᵥ u ∉ Submodule.span k (Set.range a) := fun hc' =>
      hn (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (ha i).1) hc')
    refine ⟨m + 1, Fin.snoc a (E.1 *ᵥ u), Fin.snoc ζ c, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; induction i using Fin.lastCases <;> simp [hc, hζ]
    · exact linearIndependent_finSnoc.2 ⟨li, hn'⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simp [hB.even hE hu, idem]
      | cast i => simp [le (ha i).1, (ha i).2]
    · intro x hx
      rw [hsup] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      refine add_mem (Submodule.span_mono ?_ (hsp y hy)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last m, by simp⟩))
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, by simp⟩
    · intro w hw j
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        have h3 := hsp _ (scalar_word hA hs hw (hB.even hE hu))
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec (v := u) (M := E.1) (N := E.1), idem] at h3
        refine Submodule.span_mono ?_ h3
        rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, Fin.castSucc_lt_last i, by simp⟩
      | cast j =>
        simp only [Fin.snoc_castSucc]
        refine Submodule.span_mono ?_ (ht w hw j)
        rintro _ ⟨i, hi, rfl⟩
        exact ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.2 hi, by simp⟩

theorem exists_isIdem (ch : (p : k) = 0) (v : ι → Matrix (Fin h) (Fin h) k) (θ : ι → k) (𝒯 : Set ι) :
    ∃ e, ArtinAllFields.EF.BlockStep₂.IsIdem p v θ 𝒯 e := by
  obtain ⟨P, hP, hP2, hf⟩ := exists_flag (v := v) (θ := θ) (𝒯 := 𝒯) ch ⊤ fun _ _ _ _ => trivial
  obtain ⟨N, hN⟩ := hf.nilpotent hP hP2
  let n := N + 1
  let E := 1 - (1 - P ^ n) ^ n
  have hE : E ∈ evenAlg v θ 𝒯 p := sub_mem (one_mem _) (pow_mem (sub_mem (one_mem _) (pow_mem hP _)) _)
  have hE2 : E.2 = 1 := by simp [E, n, hP2]
  obtain ⟨G, hG, hEG⟩ : ∃ G ∈ evenAlg v θ 𝒯 p, E = P * G := by
    refine ⟨P ^ N * ∑ i ∈ Finset.range n, (1 - P ^ n) ^ i, mul_mem (pow_mem hP _)
      (sum_mem fun i _ => pow_mem (sub_mem (one_mem _) (pow_mem hP _)) _), ?_⟩
    rw [← mul_assoc, ← pow_succ']
    have := mul_neg_geom_sum (1 - P ^ n) n
    rw [sub_sub_cancel] at this
    exact this.symm
  have idem : E.1 * E.1 = E.1 := by
    have hz : (P.1 * (P.1 - 1)) ^ n = 0 := by
      refine Matrix.ext_of_mulVec_single fun i => ?_
      rw [Matrix.zero_mulVec, pow_succ', ← Matrix.mulVec_mulVec, hN _ Submodule.mem_top, Matrix.mulVec_zero]
    have e1 : E.1 = 1 - (1 - P.1 ^ n) ^ n := by simp [E]
    have e2 : E.1 = P.1 ^ n * ∑ i ∈ Finset.range n, (1 - P.1 ^ n) ^ i := by
      have := mul_neg_geom_sum (1 - P.1 ^ n) n
      rw [sub_sub_cancel] at this
      rw [e1, this]
    have e3 : (1 - P.1 ^ n) ^ n = (1 - P.1) ^ n * (∑ i ∈ Finset.range n, P.1 ^ i) ^ n := by
      rw [← mul_neg_geom_sum]
      exact Commute.mul_pow (Commute.sum_right _ _ _ fun i _ => (Commute.one_left _).sub_left (Commute.self_pow _ _)) n
    have c1 : Commute P.1 (1 - P.1) := (Commute.one_right _).sub_right (Commute.refl _)
    have hz' : P.1 ^ n * (1 - P.1) ^ n = 0 := by
      rw [← c1.mul_pow, show P.1 * (1 - P.1) = -(P.1 * (P.1 - 1)) by noncomm_ring, neg_pow, hz, mul_zero]
    have : E.1 * (1 - P.1 ^ n) ^ n = 0 := by
      have c2 : Commute (P.1 ^ n) (∑ i ∈ Finset.range n, (1 - P.1 ^ n) ^ i) :=
        Commute.sum_right _ _ _ fun i _ => (((Commute.one_right _).sub_right (Commute.refl _))).pow_right _
      rw [e2, c2.eq, e3, mul_assoc, ← mul_assoc (P.1 ^ n), hz', zero_mul, mul_zero]
    rw [show (1 - P.1 ^ n) ^ n = 1 - E.1 by rw [e1, sub_sub_cancel], mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  have hfE : Flag p v θ 𝒯 E.1 (⊤ : Submodule k (Fin h → k)) := hf.mono fun A B _ hB hk x hx => by
    rw [hEG, Prod.fst_mul, ← Matrix.mulVec_mulVec]
    exact hk _ (hB.even hG hx)
  obtain ⟨m, a, ζ, hζ, li, ha, hsp, ht⟩ := hfE.triangular hE hE2 idem
  choose b hb using fun x : Fin h => (Submodule.mem_span_range_iff_exists_fun k).1
    (hsp (Pi.single x 1) Submodule.mem_top)
  let A : Matrix (Fin h) (Fin m) k := .of fun x i => a i x
  let B : Matrix (Fin m) (Fin h) k := .of fun i x => b x i
  have hA : ∀ c, A *ᵥ c = ∑ i, c i • a i := fun c => by
    ext x
    simp [A, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have inj : Function.Injective A.mulVec := by
    intro c d hcd
    exact funext fun i => Fintype.linearIndependent_iffₛ.1 li c d (by rw [← hA, ← hA]; exact hcd) i
  have hAB : A * B = E.1 := Matrix.ext_of_mulVec_single fun x => by
    rw [← Matrix.mulVec_mulVec, ← hb x, hA]
    simp [B]
  have hBA : B * A = 1 := Matrix.ext_of_mulVec_single fun i => inj <| by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hAB, ← Matrix.mulVec_mulVec, Matrix.one_mulVec, hA]
    simp [Pi.single_apply, (ha i).2]
  rw [← Subalgebra.mem_toSubmodule, evenAlg_eq_span, Finsupp.mem_span_image_iff_linearCombination] at hE
  obtain ⟨e, he, heE⟩ := hE
  have hv : ArtinAllFields.EF.BlockStep₂.evalWords id v e = E.1 := by
    rw [← heE]
    simp [ArtinAllFields.EF.BlockStep₂.evalWords, Finsupp.linearCombination_apply, Finsupp.sum, Prod.fst_sum, pr]
  have hθ : ArtinAllFields.EF.BlockStep₂.evalWords id θ e = E.2 := by
    rw [← heE]
    simp [ArtinAllFields.EF.BlockStep₂.evalWords, Finsupp.linearCombination_apply, Finsupp.sum, Prod.snd_sum, pr]
  refine ⟨e, ⟨fun w hw => (Finsupp.mem_supported k e).1 he hw, hθ.trans hE2, m, A, B, ζ, hAB.trans hv.symm, hBA,
    funext hζ, fun w hw i j hji => ?_⟩⟩
  let M := (w.map v).prod
  let c := ζ j ^ w.length * (w.map θ).prod
  let d : Fin m → k := fun l => (B * M * A) l j - if l = j then c else 0
  have hd : ∑ l, d l • a l ∈ Submodule.span k (a '' Set.Iio j) := by
    convert ht w hw j using 1
    rw [← hA]
    have : d = (B * M * A) *ᵥ Pi.single j 1 - Pi.single j c := by
      ext l
      simp [d, Pi.single_apply]
    rw [this, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    · congr 2
      simp [A]
      rfl
    · rw [hA]
      simp [Pi.single_apply, c]
  have hdi : d i = 0 := by
    obtain ⟨l, hl, hle⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1 hd
    have : l = Finsupp.equivFunOnFinite.symm d := li (by simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hle)
    by_contra hne
    have : i ∈ Set.Iio j := (Finsupp.mem_supported k l).1 hl (by simp [this, hne])
    exact absurd this (not_lt.2 hji)
  rcases eq_or_ne j i with rfl | hne
  · simpa [d, c, sub_eq_zero] using hdi
  · simpa [d, hne, hne.symm] using hdi

end ArtinAllFieldsProofs.IdempotentCompression
