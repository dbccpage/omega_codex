import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.KroneckerEigenvalues
noncomputable section
open Classical Polynomial Kronecker Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ProductFormulaPart04
open HE HR LocalFrobenius ComapCoprimePartFixed KroneckerEigenvalues
variable {l p d : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H : Subgroup (GK K)} {s : ClosureValuationSubring K} {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {Y Y' : Multiset (PadicAlgClosure₃ l)}
theorem can {k m : ℕ} {b : Matrix (Fin d) (Fin k) (PadicAlgClosure₃ l)} (hb : Function.Injective b.mulVec) {X Y : Matrix (Fin k) (Fin m) (PadicAlgClosure₃ l)} (h : b * X = b * Y) : X = Y :=
  ext_of_mulVec_single fun i => hb (by rw [mulVec_mulVec, h, mulVec_mulVec])
theorem fac {k m : ℕ} {b : Matrix (Fin d) (Fin k) (PadicAlgClosure₃ l)} {b' : Matrix (Fin d) (Fin m) (PadicAlgClosure₃ l)} (h : ∀ v, b' *ᵥ v ∈ Set.range b.mulVec) : ∃ c : Matrix (Fin k) (Fin m) (PadicAlgClosure₃ l), b' = b * c := by
  choose c hc using fun j => h (Pi.single j 1)
  exact ⟨(of c)ᵀ, ext_of_mulVec_single fun i => by rw [← hc, ← mulVec_mulVec]; congr 1; ext; simp⟩
theorem uq (h : IsInertiaInvariantRoots p H f s Y) (h' : IsInertiaInvariantRoots p H f s Y') : Y' = Y := by
  obtain ⟨k, b, A, h1, h2, h3, rfl⟩ := h
  obtain ⟨k', b', A', h1', h2', h3', rfl⟩ := h'
  obtain ⟨c, e⟩ := fac fun v => (h2 _).2 ((h2' _).1 ⟨v, rfl⟩)
  obtain ⟨c', e'⟩ := fac fun v => (h2' _).2 ((h2 _).1 ⟨v, rfl⟩)
  have a : c * c' = 1 := can h1 (by rw [← Matrix.mul_assoc, ← e, ← e', Matrix.mul_one])
  have a' : c' * c = 1 := can h1' (by rw [← Matrix.mul_assoc, ← e', ← e, Matrix.mul_one])
  have t := trace_mul_comm c c'
  simp only [a, a', trace_one, Fintype.card_fin, Nat.cast_inj] at t
  subst t
  rw [← cpc A c' c a]
  congr 2
  exact can h1' (by rw [← h3', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← e', ← h3, Matrix.mul_assoc, ← e])
theorem mv (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (hf : IsMultiplicativeOn₄ H f) (hs : s ≠ ⊤) (h : IsInertiaInvariantRoots p H f s Y) {g} (hg : g ∈ H) : IsInertiaInvariantRoots p H f (act g s) Y := by
  obtain ⟨k, b, A, h1, h2, h3, rfl⟩ := h
  have gi := H.inv_mem hg
  have m : ∀ a ∈ H, ∀ c ∈ H, ∀ v, f a *ᵥ f c *ᵥ v = f (a * c) *ᵥ v := fun a ha c hc v => by rw [mulVec_mulVec, hf.2 a ha c hc]
  have a := lo hB hH hs
  have a' := lo hB hH (act_ne g hs)
  refine ⟨k, f g * b, A, fun x y e => h1 (mulVec_injective_iff_isUnit.2 (hu hf hg) (by simpa only [mulVec_mulVec] using e)), fun v => ⟨?_, fun hv => ?_⟩,
    ext_iff_mulVec.2 fun v => ?_, rfl⟩
  · rintro ⟨v, rfl⟩ i hi h
    have := inert_conj g⁻¹ h
    rw [act_inv, inv_inv] at this
    have q := H.mul_mem (H.mul_mem gi hi) hg
    rw [← mulVec_mulVec, m _ hi _ hg, show i * g = g * (g⁻¹ * i * g) by group, ← m _ hg _ q, (h2 _).1 ⟨v, rfl⟩ _ q this]
  · obtain ⟨w, hw⟩ := (h2 (f g⁻¹ *ᵥ v)).2 fun i hi h => by
      have q := H.mul_mem (H.mul_mem hg hi) gi
      rw [m _ hi _ gi, show i * g⁻¹ = g⁻¹ * (g * i * g⁻¹) by group, ← m _ gi _ q, hv _ q (inert_conj g h)]
    exact ⟨w, by rw [← mulVec_mulVec, hw, m _ hg _ gi, mul_inv_cancel, hf.1, one_mulVec]⟩
  · have := fr_conj p g⁻¹ a'.2
    rw [act_inv, inv_inv, frobeniusDegree_act_eq hg] at this
    have q := H.mul_mem a.1 (H.inv_mem (H.mul_mem (H.mul_mem gi a'.1) hg))
    rw [Matrix.mul_assoc, ← h3]
    simp only [← mulVec_mulVec]
    conv_rhs => rw [← (h2 _).1 ⟨v, rfl⟩ _ q (dif hB a.2 this), m _ (H.inv_mem a.1) _ q, m _ hg _ (H.mul_mem (H.inv_mem a.1) q)]
    rw [m _ (H.inv_mem a'.1) _ hg]
    congr 2; group
theorem kv {k d' : ℕ} (M : Matrix (Fin d) (Fin k) (PadicAlgClosure₃ l)) (v : Fin (k * d') → PadicAlgClosure₃ l) (i j) :
    (reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ (1 : Matrix (Fin d') (Fin d') (PadicAlgClosure₃ l))) *ᵥ v) (finProdFinEquiv (i, j)) = (M *ᵥ fun a => v (finProdFinEquiv (a, j))) i := by
  simp [mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, one_apply, -finProdFinEquiv_apply_val, -finProdFinEquiv_symm_apply]
theorem p6 : P6 := by
  intro l p _ ka K _ _ _ hB H d f s Y hH hf hs h
  refine ⟨fun g hg Y' => ⟨uq (mv hB hH hf hs h hg), fun e => e ▸ mv hB hH hf hs h hg⟩, ?_⟩
  have n0 := ne_zero_of_isY hf (lo hB hH hs).1 h
  obtain ⟨k, b, A, h1, h2, h3, rfl⟩ := h
  have c : A.charpoly.roots.card = k := by rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have fi := H.inv_mem (lo hB hH hs).1
  rw [c]
  refine ⟨by simpa using LinearMap.finrank_le_finrank_of_injective (f := b.mulVecLin) h1, ?_, ?_, fun d' W hW hI => ?_⟩
  · rintro rfl
    have u := mulVec_injective_iff_isUnit.1 h1
    refine ⟨?_, fun g hg hi => ext_iff_mulVec.2 fun v => by rw [(h2 v).1 (mulVec_surjective_iff_isUnit.2 u v) g hg hi, one_mulVec]⟩
    obtain ⟨b, rfl⟩ := u
    rw [← cpc A b.val b⁻¹.val b.inv_mul, ← h3, Units.mul_inv_cancel_right]
  · rintro ⟨g, hg, x, hi, hx, e⟩
    rcases k with _ | k
    · exact Multiset.card_eq_zero.1 c
    have := (h2 _).1 ⟨1, rfl⟩ g hg hi
    rw [e, smul_mulVec, one_mulVec, ← sub_eq_zero, ← one_smul (PadicAlgClosure₃ l) (b *ᵥ 1), smul_smul, mul_one, ← sub_smul, smul_eq_zero, sub_eq_zero, or_iff_right hx] at this
    exact absurd (h1 (this.trans (mulVec_zero b).symm)) one_ne_zero
  have uA : IsUnit A := (isUnit_iff_isUnit_det A).2 (Ne.isUnit (by
    rw [det_eq_prod_roots_charpoly]; exact Multiset.prod_ne_zero fun e => n0 0 e rfl))
  refine ⟨k * d', reindex finProdFinEquiv finProdFinEquiv (b ⊗ₖ 1), reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ W (fr p H s)⁻¹), fun x y e => ?_,
    fun v => ⟨?_, fun hv => ?_⟩, ?_, by rw [charpoly_reindex, kr uA (hu hW fi)]⟩
  · funext a
    obtain ⟨⟨a, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    exact congrFun (h1 (funext fun i => (kv b x i j).symm.trans ((congrFun e _).trans (kv b y i j)))) a
  · rintro ⟨v, rfl⟩ g hg hi
    funext a
    obtain ⟨⟨a, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    simp only [tn, hI g hg hi, kv]
    exact congrFun ((h2 _).1 ⟨_, rfl⟩ g hg hi) a
  · choose w hw using fun j => (h2 fun a => v (finProdFinEquiv (a, j))).2 fun g hg hi => funext fun a => by
      have := congrFun (hv g hg hi) (finProdFinEquiv (a, j))
      simpa only [tn, hI g hg hi, kv] using this
    refine ⟨fun a => w (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm a).1, funext fun a => ?_⟩
    obtain ⟨⟨a, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    simp only [kv, Equiv.symm_apply_apply]
    exact congrFun (hw j) a
  · simp only [tn, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul, h3, Matrix.mul_one, Matrix.one_mul]
@[to_additive fsm]
theorem fpr {A : Type} [CommMonoid A] {ι κ : Type} {q : κ → Prop} (b : ι ≃ {o // ¬ q o}) (G : κ → A) (h : ∀ o, q o → G o = 1) : ∏ᶠ o, G o = ∏ᶠ x, G (b x).1 := by
  rw [finprod_comp_equiv b (f := fun y => G y.1), finprod_subtype_eq_finprod_cond]
  exact finprod_congr fun o => by by_cases e : q o <;> simp [e, h]
theorem p1 : ProductFormulaFirstImplication := by
  intro _ h0 hp l p _ ka K _ _ _ hB r Z d f A B hr hf hR hA
  obtain ⟨b, hb⟩ := hp l p ka K hB r hr
  have r0 := r1 hB hr
  have B0 : 0 ∉ B := fun e => by simpa using hR.1 0 (by simpa using e)
  have e : ∀ n, 1 ≤ n → psm B n = -∑ᶠ (x : P ka K) (_ : x.1 ∉ Z ∧ r * x.deg ∣ n), (r : PadicAlgClosure₃ l) * (x.deg * psm (A x) (n / (r * x.deg))) := fun n hn => by
    have := hR.2 n hn
    rw [sn, fsm (q := fun o : PlaceOrbitQuotient ⊤ => o.out = ⊤) b _ fun o ho => by simp [IsPlaceOff, ho]] at this
    rw [← neg_eq_iff_eq_neg, ← zero_sub]
    refine this.symm.trans (finsum_congr fun x => ?_)
    obtain ⟨a1, a2⟩ := hb x
    obtain ⟨-, a2, a3⟩ := a2 _ a1
    have a4 := (lo (H := ⊤) hB isOpen_univ (b x).2).2
    rw [a2] at a4 ⊢
    refine finsum_congr_Prop (by rw [IsPlaceOff, a1, and_iff_right (b x).2]) fun hx => ?_
    obtain ⟨g, g1, g2⟩ := hA x hx.1
    rw [g2, auxCountIdentity hB hf.1 (fun s hs i hi => hf.2.2.2 i trivial ⟨s, ⟨RankOneTwistsMain.nt (hs ▸ x.2.2), hs ▸ hx.1⟩, hi⟩) g1 ⟨_, a1, (a3 _).2 a4⟩,
      TopologicallyUnipotent.psm_charpoly_roots_eq_trace_pow _ _ (Nat.div_pos (Nat.le_of_dvd hn hx.2) a4.1), AveragedTraces.hpow hf.1 trivial, Nat.cast_mul, mul_assoc]
  obtain ⟨B₀, c1, c2⟩ := (h0 l r r0).2.1 B B0 fun n hn => by
    rw [e n (Nat.pos_of_ne_zero fun z => hn (z ▸ dvd_zero r)), neg_eq_zero]
    exact finsum_eq_zero_of_forall_eq_zero fun x => by rw [finsum_eq_if, if_neg fun h => hn (dvd_of_mul_right_dvd h.2)]
  refine ⟨B₀, ⟨c1, fun n hn => mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.ne_of_gt r0)) ?_⟩, c2⟩
  have := (((h0 l r r0).2.2 _ _ c1 B0 c2).2.2.1 (r * n)).symm.trans (e _ (Nat.mul_pos r0 hn))
  simp only [dvd_mul_right, if_true, Nat.mul_div_cancel_left _ r0, Nat.mul_dvd_mul_iff_left r0, Nat.mul_div_mul_left _ _ r0] at this
  rw [Sat.sn, mul_sub, this]; simp [psm, ← smul_eq_mul (r : PadicAlgClosure₃ l), smul_finsum, -smul_eq_mul]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ProductFormulaPart04
