import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Lemmas
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : Mark D S} {R Λ : Type} [CommRing R] [CommRing Λ] {Y : ParallelSolutionData M n R} {𝔵 𝔷 : Ideal R}
open DensityLemmas

namespace Cv
open Ideal.Quotient (eq_zero_iff_mem)

theorem entries [IsDomain R] [Algebra Λ R] (G : Submonoid (Mat n R)) (tr : ∀ a ∈ G, IsIntegral Λ a.trace) {l} (m : .diagonal l ∈ G) (inj : Function.Injective l)
    (int : ∀ i, IsIntegral Λ (l i)) {a b} (ha : a ∈ G) (hb : b ∈ G) (i k) : ∃ u ≠ 0, IsIntegral Λ (u * (a i k * b k i)) := by
  let A := Algebra.adjoin (integralClosure Λ R) (G : Set (Mat n R))
  have tr {a} (h : a ∈ A.toSubmodule) : IsIntegral Λ a.trace := by
    rw [Algebra.adjoin_eq_span, G.closure_eq] at h
    induction h using Submodule.span_induction with
    | mem a h => exact tr a h
    | zero => simpa using isIntegral_zero
    | add _ _ _ _ a b => simpa using a.add b
    | smul c _ _ a => rw [Matrix.trace_smul]; exact IsIntegral.mul c.2 a
  have pr (i) : ∃ u ≠ 0, Matrix.single i i u ∈ A := by
    refine ⟨∏ k ∈ {i}ᶜ, (l i - l k), Finset.prod_ne_zero_iff.2 fun k h => sub_ne_zero.2 (inj.ne (by simpa [eq_comm] using h)), ?_⟩
    let A' := A.comap (Matrix.diagonalAlgHom (integralClosure Λ R))
    have : Matrix.diagonal (∏ k ∈ {i}ᶜ, fun j => l j - l k) ∈ A :=
      A'.prod_mem fun k _ => A'.sub_mem (x := l) (Algebra.subset_adjoin m) (A'.algebraMap_mem ⟨l k, int k⟩)
    rw [← Matrix.diagonal_single]; convert this using 2
    ext j; rw [Finset.prod_apply]
    by_cases h : j = i
    · simp [h]
    rw [Pi.single_eq_of_ne h, Finset.prod_eq_zero (i := j) (by simpa) (sub_self _)]
  obtain ⟨u, u0, hu⟩ := pr i
  obtain ⟨v, v0, hv⟩ := pr k
  refine ⟨u * v, mul_ne_zero u0 v0, ?_⟩
  convert tr (A.mul_mem (A.mul_mem (A.mul_mem hu (Algebra.subset_adjoin ha)) hv) (Algebra.subset_adjoin hb)) using 1
  rw [Matrix.single_mul_mul_single, Matrix.trace_single_mul, smul_eq_mul]; ring

theorem vanish [Algebra Λ R] [𝔷.IsPrime] (le : 𝔷 ≤ 𝔵) (h : 𝔵.under Λ ≤ 𝔷.under Λ) {a} (m : a ∈ 𝔵.map (Ideal.Quotient.mk 𝔷)) (int : IsIntegral Λ a) : a = 0 :=
  by_contra fun n => (Ideal.comap_lt_comap_of_integral_mem_sdiff (I := ⊥) bot_le ⟨m, n⟩ int).not_ge fun _ m => eq_zero_iff_mem.2 (h ((Ideal.mem_quotient_iff_mem le).1 m))

theorem eq_diag (t) {y : Mat n R} (h : Pairwise fun i k => y i k ∈ 𝔷) : (toMat t y).map (Ideal.Quotient.mk 𝔷) = .diagonal fun i => Ideal.Quotient.mk 𝔷 (y i i) := by
  ext i k; by_cases e : i = k
  · simp [e, Gal.toMat_apply]
  simp [e, Gal.toMat_apply, eq_zero_iff_mem.2 (h e)]

theorem diag_int [Algebra Λ R] [𝔷.IsPrime] {t} {y : Mat n R} (h : Pairwise fun i k => y i k ∈ 𝔷) (int : ∀ i, IsIntegral Λ ((toMat t y).charpoly.coeff i)) (i) :
    IsIntegral Λ (Ideal.Quotient.mk 𝔷 (y i i)) := by
  refine .of_aeval_monic_of_isIntegral_coeff ((toMat t y).map (Ideal.Quotient.mk 𝔷)).charpoly_monic (by simp) ?_ fun k => ?_
  · rw [eq_diag t h, Matrix.charpoly_diagonal, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]; exact isIntegral_zero
  rw [Matrix.charpoly_map, Polynomial.coeff_map]; exact (int k).map (Ideal.Quotient.mkₐ Λ 𝔷)

variable [IsCNL R]

theorem diagonal [Algebra Λ R] [𝔷.IsPrime] (sl : Y.AtLim) (sum : IsSum Y 𝔵) (le : 𝔷 ≤ 𝔵) (h : 𝔵.under Λ ≤ 𝔷.under Λ)
    (int : ∀ g ∈ D.k, ∀ i, IsIntegral Λ ((toMat Y.t (Y.x g)).charpoly.coeff i)) {g₀} (m₀ : g₀ ∈ D.k) (reg : Pairwise fun i k => Y.x g₀ i i - Y.x g₀ k k ∉ 𝔵)
    (d : Pairwise fun i k => Y.x g₀ i k ∈ 𝔷) (g) (m : g ∈ D.k) : Pairwise fun i k => Y.x g i k ∈ 𝔷 := fun i k ne => by
  let ρ : D.k.toSubgroup →* Mat n (R ⧸ 𝔷) := ⟨⟨fun g => (toMat Y.t (Y.x g)).map (Ideal.Quotient.mk 𝔷), by simp [apply_one_of_isResiduallyTrivialRep sl.toIsResiduallyTrivialRep]⟩, fun g h => by
    simp [sl.mul g g.2 h h.2, Gal.toMat_orderMul, Matrix.map_mul]⟩
  have hρ (g) : ρ g = (toMat Y.t (Y.x g)).map (Ideal.Quotient.mk 𝔷) := rfl
  obtain ⟨u, u0, I⟩ := entries (Λ := Λ) (MonoidHom.mrange ρ) (by
      rintro _ ⟨g, rfl⟩
      rw [Matrix.trace_eq_neg_charpoly_coeff, hρ, Matrix.charpoly_map, Polynomial.coeff_map]; exact ((int g g.2 _).map (Ideal.Quotient.mkₐ Λ 𝔷)).neg)
    ⟨⟨g₀, m₀⟩, eq_diag Y.t d⟩ (fun i k e => by_contra fun n => reg n (le (Ideal.Quotient.eq.1 e))) (diag_int d (int _ m₀))
    ⟨⟨g, m⟩, rfl⟩ ⟨⟨_, D.galois_k.conj_mem _ D.c_mem _ (inv_mem m)⟩, rfl⟩ i k
  have e := congrFun₂ (transpose_complexConjugation_conj_eq_inv sl.toIsPr (inv_mem m)) i k
  rw [inv_inv, Matrix.transpose_apply] at e
  have w (i k) : Ideal.Quotient.mk 𝔷 (Gal.wt Y.t i k) ≠ 0 := by
    rw [Gal.map_wt]; refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    split_ifs; exacts [fun h => sum.t j (le (eq_zero_iff_mem.1 h)), one_ne_zero]
  refine eq_zero_iff_mem.1 ?_
  simpa [hρ, Gal.toMat_apply, e, u0, w] using vanish le h (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (𝔵.mul_mem_left _ (sum.x g m ne))))) I

theorem frames [𝔷.IsPrime] (sl : Y.AtLim) (sum : IsSum Y 𝔵) (le : 𝔷 ≤ 𝔵) (d : ∀ g ∈ D.k, Pairwise fun i k => Y.x g i k ∈ 𝔷) (v) {i k} (lt : k < i) : Y.j v i k ∈ 𝔷 := by
  induction k using WellFoundedLT.induction with | _ k ih
  obtain ⟨g, m, reg⟩ := sum.wild v
  have e := congrArg (Ideal.Quotient.mk 𝔷) (congrFun₂ (sl.frame v g m) i k)
  simp only [Gal.orderMul_apply, map_sum] at e
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single k, Ideal.Quotient.eq] at e
  · refine (Ideal.IsPrime.mem_or_mem ‹_› ?_).resolve_left fun h => reg lt.ne' (le h)
    convert e using 1; simp; ring
  · intro a n; rcases n.lt_or_gt with h | h
    · simp [eq_zero_iff_mem.2 (ih a h (h.trans lt))]
    · simp [(sl.loc v).upper g m a k h]
  · intro a n; simp [eq_zero_iff_mem.2 (d g m.2 n.symm)]

theorem short [IsLocalRing Λ] {I J : Ideal Λ} [a : I.IsPrime] [b : J.IsPrime] (d : ringKrullDim (Λ ⧸ I) ≤ 1) (l : I ≤ J) : J ≤ I ∨ maximalIdeal Λ ≤ J := by
  rw [ringKrullDim_quotient, Order.krullDim_le_one_iff] at d
  exact (d ⟨⟨J, b⟩, l⟩).imp (fun h => @h ⟨⟨I, a⟩, le_refl I⟩ l) fun h => @h ⟨⟨maximalIdeal Λ, inferInstance⟩, le_maximalIdeal_of_isPrime I⟩ (le_maximalIdeal_of_isPrime J)

theorem curve [Algebra Λ R] [IsLocalRing Λ] [𝔵.IsPrime] (sl : Y.AtLim) (sp : Y.Spans) (sum : IsSum Y 𝔵)
    (int : ∀ g ∈ D.k, ∀ i, IsIntegral Λ ((toMat Y.t (Y.x g)).charpoly.coeff i)) {T} (hT : T ∉ 𝔵) :
    ∃ s : Finset R, s.card ≤ n + (n + 1).choose 2 + Fintype.card M.V * (n + 2).choose 2 ∧ (∀ a ∈ s, a ∈ 𝔵) ∧ ∀ 𝔷 𝔫 : Ideal R, 𝔷.IsPrime → 𝔫.IsPrime → 𝔷 ≤ 𝔵 → 𝔷 ≤ 𝔫 →
      (p : R) ∈ 𝔷 → (∀ v i, Y.η v i ∈ 𝔷) → (∀ a ∈ s, a ∈ 𝔷) → T ∈ 𝔫 → 𝔵.under Λ ≤ 𝔷.under Λ → maximalIdeal Λ ≤ 𝔫.under Λ → maximalIdeal R ≤ 𝔫 := by
  classical
  have one (a) (m : a ∈ maximalIdeal R) : ∃ b ∈ 𝔵, ∀ 𝔫 : Ideal R, 𝔫.IsPrime → T ∈ 𝔫 → b ∈ 𝔫 → a ∈ 𝔫 := by
    obtain ⟨e, h⟩ : a ∈ (Ideal.span {T} ⊔ 𝔵).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]; rintro J ⟨l, _⟩
      exact (short sum.dim (le_sup_right.trans l)).resolve_left (fun h => hT (h (l (Ideal.mem_sup_left (Ideal.mem_span_singleton_self T))))) m
    obtain ⟨c, b, m, h⟩ := Ideal.mem_span_singleton_sup.1 h
    exact ⟨b, m, fun 𝔫 pr t b => pr.mem_of_pow_mem e (h ▸ add_mem (𝔫.mul_mem_left c t) b)⟩
  choose! E mE hE using one
  obtain ⟨g₀, m₀, sy, reg⟩ := sum.symm
  let F : (Fin n ⊕ {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag}) ⊕ M.V × Sym2 (Fin (n + 1)) → R :=
    Sum.elim (Sum.elim (fun j => E (Y.t j)) fun e => Sym2.lift ⟨fun i k => Y.x g₀ i k, fun i k => congrFun₂ sy k i⟩ e.1) fun e => E ((Y.j e.1 - 1) e.2.inf e.2.sup)
  refine ⟨Finset.univ.image F, Finset.card_image_le.trans (by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Sym2.card, Sym2.card_subtype_not_diag]; simp), ?_⟩
  simp only [Finset.forall_mem_image, Finset.mem_univ, true_imp_iff]
  refine ⟨?_, fun 𝔷 𝔫 _ pn zx zn mp η s t u max => ?_⟩
  · rintro ((j | ⟨⟨i, k⟩, h⟩) | e)
    exacts [mE _ (sl.t_mem j), sum.x _ m₀ h, mE _ (sl.j_near _ _ _)]
  have d := diagonal sl sum zx u int m₀ reg fun i k h => @s (.inl (.inr ⟨s(i, k), h⟩))
  refine sp 𝔫 (zn mp) (fun j => hE _ (sl.t_mem j) 𝔫 pn t (zn (@s (.inl (.inl j))))) (fun g m i k => ?_) (fun v i k => ?_) fun v i => zn (η v i)
  · rcases ne_or_eq i k with h | rfl
    · simpa [h] using zn (d g m h)
    refine eq_zero_iff_mem.1 (vanish (le_maximalIdeal_of_isPrime 𝔫) ((le_maximalIdeal_of_isPrime _).trans max) (Ideal.mem_map_of_mem _ (sl.near g m i i)) ?_)
    simpa using (diag_int (fun _ _ h => zn (d g m h)) (int g m) i).sub isIntegral_one
  rcases lt_or_ge k i with h | h
  · simpa [h.ne'] using zn (frames sl sum zx d v h)
  exact hE _ (sl.j_near v i k) 𝔫 pn t (zn (by have : E ((Y.j v - 1) (i ⊓ k) (i ⊔ k)) ∈ 𝔷 := @s (.inr (v, s(i, k))); rwa [inf_of_le_left h, sup_of_le_right h] at this))

variable [Finite (ResidueField R)]

theorem divide {a b : R} (ha : a - 1 ∈ maximalIdeal R) (h : ∀ e : ℕ, ∃ m : ℕ, b - a ^ m ∈ 𝔵 ⊔ maximalIdeal R ^ e) :
    ∃ w ∈ 𝔵, ∀ e : ℕ, ∃ m : ℕ, b - (1 + w) * a ^ m ∈ maximalIdeal R ^ e := by
  choose m h using h
  obtain ⟨c, hc⟩ := exists_conv fun e => a ^ m e
  obtain ⟨c, rfl⟩ : IsUnit c := by
    obtain ⟨e, k⟩ := (hc 1).exists
    rw [pow_one] at k
    rw [← residue_ne_zero_iff_isUnit, ← show residue R _ = residue R c from Ideal.Quotient.eq.2 k, map_pow, show residue R a = 1 from Ideal.Quotient.eq.2 ha]; simp
  refine ⟨c⁻¹ * (b - c), 𝔵.mul_mem_left _ (mem_of_sup fun e => ?_), fun e => ?_⟩
  · obtain ⟨i, k, l⟩ := ((hc e).and (Nat.hyperfilter_le_atTop (eventually_ge_atTop e))).exists
    simpa using add_mem (sup_le_sup_left (Ideal.pow_le_pow_right l) 𝔵 (h i)) (Ideal.mem_sup_right k)
  obtain ⟨i, k⟩ := (hc e).exists
  exact ⟨m i, by convert Ideal.mul_mem_left _ (-(c⁻¹ * b)) k using 1; linear_combination (a ^ m i - b) * c.inv_mul⟩

theorem params [PComplete p R] [Algebra ℤ_[p] R] [𝔵.IsPrime] (sl : Y.AtLim) (sp : Y.Spans) (int : Y.Integral) (sum : IsSum Y 𝔵) :
    ∃ (W : M.U × Fin (n + 1) → R) (o : _) (s : Finset R), W o ∈ maximalIdeal R ∧ W o ∉ 𝔵 ∧
      s.card ≤ n + (n + 1).choose 2 + Fintype.card M.V * (n + 2).choose 2 ∧ (∀ a ∈ s, a ∈ 𝔵) ∧
      (∀ (B : Type) [CommRing B] (f : R →+* B) (q : ℕ), (∀ u i, f (Y.wt u i) ^ q = 1) ↔ ∀ j, (1 + f (W j)) ^ q = 1) ∧
      ∀ 𝔷 𝔫 : Ideal R, 𝔷.IsPrime → 𝔫.IsPrime → 𝔷 ≤ 𝔵 → 𝔷 ≤ 𝔫 → (p : R) ∈ 𝔷 → (∀ v i, Y.η v i ∈ 𝔷) → (∀ a ∈ s, a ∈ 𝔷) → W o ∈ 𝔫 →
        (∀ j, W j ∈ 𝔵 → W j ∈ 𝔷) → maximalIdeal R ≤ 𝔫 := by
  have xm := le_maximalIdeal_of_isPrime 𝔵
  have mu (v a) : M.u v a ∈ (M.w v).D ⊓ D.k := ⟨(M.w v).I_le_D ((M.units v).mem a).1, ((M.units v).mem a).2⟩
  have red {I} (l : 𝔵 ≤ I) (v a i) : Ideal.Quotient.mk I (Y.wt ⟨v, a⟩ i) = Ideal.Quotient.mk I (Y.c v (M.u v a) i i) := by
    obtain ⟨𝔯, rx, -, mp, -⟩ := sum.tame
    rw [Ideal.Quotient.eq, ParallelSolutionData.wt, ← mul_sub_one]
    refine I.mul_mem_left _ (I.mem_of_dvd ?_ (l (rx mp)))
    have := map_dvd (algebraMap ℤ_[p] R) ((dvd_pow_self _ D.a_pos.ne').trans (D.K_mu _ (zpow_mem (D.L_le_K (D.split (M.wild.mem v) ⟨(mu v a).1, (mu v a).2.1⟩)) (2 * i.1 - n))))
    rwa [map_natCast, map_sub, map_one, map_zpow] at this
  obtain ⟨v, a, i, ne, pow⟩ := sum.wt
  have small : Y.wt ⟨v, a⟩ i - 1 ∈ maximalIdeal R := by
    rw [← Ideal.Quotient.eq, red xm, Ideal.Quotient.eq]; simpa using (sl.loc v).near _ (mu v a) i i
  rw [← Ideal.Quotient.eq, ← red le_rfl, Ideal.Quotient.eq] at ne
  let o : M.U × Fin (n + 1) := (⟨v, a⟩, i)
  have ex (j) : ∃ w ∈ maximalIdeal R, (j = o → w = Y.wt o.1 o.2 - 1) ∧ (j ≠ o → w ∈ 𝔵) ∧ ∀ e : ℕ, ∃ m : ℕ, Y.wt j.1 j.2 - (1 + w) * Y.wt o.1 o.2 ^ m ∈ maximalIdeal R ^ e := by
    by_cases h : j = o
    · exact ⟨_, small, fun _ => rfl, absurd h, fun e => ⟨0, by simp [h, o]⟩⟩
    obtain ⟨w, m, k⟩ := divide (𝔵 := 𝔵) (b := Y.wt ⟨j.1.1, j.1.2⟩ j.2) small (by simpa only [← Ideal.Quotient.eq, map_pow, red le_sup_left] using pow j.1.1 j.1.2 j.2)
    exact ⟨w, xm m, h.elim, fun _ => m, k⟩
  choose W Wm Wo Wx ap using ex
  replace ne : W o ∉ 𝔵 := Wo o rfl ▸ ne
  replace Wo := eq_add_of_sub_eq' (Wo o rfl).symm
  rw [Wo] at ap; clear_value o
  obtain ⟨σ, _, y, hy, int⟩ := int
  have := Fintype.ofFinite σ
  obtain ⟨f, loc, hf⟩ := exists_local_eval p (Sum.elim W y) (Sum.rec Wm (hy _ sl.η_mem))
  let _ := f.toRingHom.toAlgebra
  have mem {I : Ideal R} {a} : a ∈ I.under _ ↔ f a ∈ I := .rfl
  obtain ⟨s, card, sx, H⟩ := curve sl sp sum (int _ f.toRingHom (fun a => ⟨_, hf (.inr a)⟩) fun v a i => by
    obtain ⟨r, e : f r = _⟩ := chevalley_closed f.toRingHom (fun e : ℕ => maximalIdeal R ^ e) (Antitone.directed_ge fun _ _ => Ideal.pow_le_pow_right)
      (Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top') (fun e => ⟨e, fun a m => by simpa using map_cong f.toRingHom (e := e) (a := a) (b := 0) (by simpa)⟩)
      (Y.wt ⟨v, a⟩ i) fun e => let ⟨m, h⟩ := ap (⟨v, a⟩, i) e; ⟨(1 + .X (.inl (⟨v, a⟩, i))) * (1 + .X (.inl o)) ^ m, by simpa [hf] using h⟩
    refine ⟨r * algebraMap ℤ_[p] _ ↑(ArtinSoluble.eps p (M.u v a) ^ (2 * i.1 - n : ℤ))⁻¹, (map_mul f _ _).trans ?_⟩
    rw [e, f.commutes, ParallelSolutionData.wt, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]) ne
  refine ⟨W, o, s, Wm o, ne, card, sx, fun B _ g q => ?_, fun 𝔷 𝔫 pz pn zx zn mp η sz t w => ?_⟩
  · have key (h : (1 + g (W o)) ^ q = 1) (j : _ × _) : g (Y.wt j.1 j.2) ^ q = (1 + g (W j)) ^ q := by
      suffices Y.wt j.1 j.2 ^ q - (1 + W j) ^ q ∈ RingHom.ker g by simpa [sub_eq_zero]
      refine mem_of_sup fun e => ?_
      obtain ⟨m, k⟩ := ap j e
      refine (Submodule.sub_mem_iff_left _ (Ideal.mem_sup_right (Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ q) k))).1 (Ideal.mem_sup_left ?_)
      simp [mul_pow, pow_right_comm _ m q, h]
    exact ⟨fun h j => (key (by simpa [Wo] using h o.1 o.2) j).symm.trans (h _ _), fun h u i => (key (h o) (u, i)).trans (h _)⟩
  have le : maximalIdeal (MvPowerSeries (M.U × Fin (n + 1) ⊕ σ) ℤ_[p]) ≤ 𝔷.under _ ⊔ .span (.range fun _ : Unit => .X (.inl o)) := by
    refine DensityLemmas.max_le (Ideal.mem_sup_left (by rwa [mem, map_natCast])) fun j => ?_
    by_cases h : j = .inl o
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨(), by rw [h]⟩)
    refine Ideal.mem_sup_left ?_
    rw [mem, hf]; cases j; exacts [w _ (Wx _ (by simpa using h)), hy _ η _]
  refine H 𝔷 𝔫 pz pn zx zn mp η sz t ((short (dim_quot_le_card (fun _ => X_mem _) (le.trans Ideal.le_radical)) (J := 𝔵.under _) (Ideal.comap_mono zx)).resolve_right fun h => ne ?_)
    (le.trans (sup_le (Ideal.comap_mono zn) (span_range_le.2 fun _ => by rwa [mem, hf])))
  have := h (X_mem (.inl o)); rwa [mem, hf] at this

end Cv

end ArtinAllFields.EF.MC.ParallelDensity
