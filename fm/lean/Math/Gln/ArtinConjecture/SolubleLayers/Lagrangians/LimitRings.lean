import Gln.ArtinConjecture.SolubleLayers.Lagrangians.UnitBall
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.ChangeOfRing
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
namespace ArtinSoluble.T
open Filter Ultra IsLocalRing Polynomial Topology
variable {F : Type} [NormedField F] [IsUltrametricDist F]

namespace Ball
lemma lim_congr {a b : ℕ → Ball F} (h : ∀ᶠ n in hyperfilter ℕ, a n = b n) : lim a = lim b :=
  Subtype.ext (((hasLim a).congr (h.mono fun _ => congrArg _)).unique (hasLim b))
lemma norm_lim_const (a : Ball F) : ‖(lim fun _ => a).1‖ = ‖a.1‖ := tendsto_nhds_unique (hasLim _).tendsto_norm tendsto_const_nhds

lemma isAdicComplete [CompleteSpace F] {J : Ideal (Ball F)} (hf : J.FG) (h : J ≤ maximalIdeal _) : IsAdicComplete J (Ball F) := by
  obtain ⟨t, rfl⟩ : ∃ t, J = Ideal.span {t} := (IsBezout.isPrincipal_of_FG J hf).1
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (mem_max.1 (h (Ideal.mem_span_singleton_self t)))
  have e (x : Ball F) (n : ℕ) : x ∈ Ideal.span {t} ^ n ↔ ‖x.1‖ ≤ ‖t.1‖ ^ n := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_iff]; simp
  apply Iwasawa.Adic.isAdicComplete_of <;> simp only [e]
  · exact fun x hx => Subtype.ext (norm_le_zero_iff.1 (ge_of_tendsto' ht hx))
  · intro f hf
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun n => (f n).1) _
      (fun m n h => by rw [dist_eq_norm]; exact hf m n h) ht)
    exact ⟨⟨z, mem_ball.2 (le_of_tendsto' hz.norm fun _ => norm_le _)⟩,
      fun n => le_of_tendsto (hz.const_sub (f n).1).norm (eventually_atTop.2 ⟨n, hf n⟩)⟩

variable [IsAlgClosed F]
omit [IsAlgClosed F] in
lemma mem_of_integral {x : F} (h : IsIntegral (Ball F) x) : x ∈ Ball F :=
  (Valuation.valuationSubring.integers (NormedField.valuation (K := F))).mem_of_integral h

lemma exists_extend {S A : Type} [CommRing S] [CommRing A] (f : S →+* A) (hi : Function.Injective f) (hf : f.IsIntegral)
    (y : S →+* Ball F) : ∃ x : A →+* Ball F, ∀ s, x (f s) = y s := by
  algebraize [f]
  have := RingHom.ker_isPrime y
  obtain ⟨Q, -, _, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker y) (⊥ : Ideal A)
    ((Ideal.comap_bot_of_injective f hi).le.trans bot_le)
  have : Q.LiesOver (RingHom.ker y) := ⟨hQ.symm⟩
  let _ : Algebra (S ⧸ RingHom.ker y) F := ((Ball F).subtype.comp y.kerLift).toAlgebra
  have : FaithfulSMul (S ⧸ RingHom.ker y) F := (faithfulSMul_iff_algebraMap_injective _ _).2 (Subtype.val_injective.comp y.kerLift_injective)
  have : Module.IsTorsionFree (S ⧸ RingHom.ker y) (A ⧸ Q) := Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
  have : Module.IsTorsionFree (S ⧸ RingHom.ker y) F := Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
  have : Algebra.IsIntegral (S ⧸ RingHom.ker y) (A ⧸ Q) := .tower_top S
  have : Algebra.IsAlgebraic (S ⧸ RingHom.ker y) (A ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let g : A ⧸ Q →ₐ[S ⧸ RingHom.ker y] F := IsAlgClosed.lift
  let x := g.toRingHom.comp (Ideal.Quotient.mk Q)
  have e : x.comp f = (algebraMap (Ball F) F).comp y := RingHom.ext fun s => g.commutes (Ideal.Quotient.mk _ s)
  exact ⟨x.codRestrict (Ball F) fun a => mem_of_integral (IsIntegral.map_of_comp_eq y x e.symm (hf a)),
    fun s => Subtype.ext (RingHom.congr_fun e s)⟩

lemma exists_root {m : (Ball F)[X]} (hm : m.Monic) (h0 : 0 < m.natDegree) : ∃ a, m.eval a = 0 ∧ ∀ i < m.natDegree, a ∣ m.coeff i := by
  have hs : m.Splits := (IsAlgClosed.splits (m.map (algebraMap _ F))).of_splits_map_of_injective Subtype.val_injective
    fun a ha => ⟨⟨a, mem_of_integral ⟨m, hm, by rw [← eval_map]; exact isRoot_of_mem_roots ha⟩⟩, rfl⟩
  obtain ⟨a, ha, h⟩ := Multiset.exists_max_image (fun a : Ball F => ‖a.1‖) (hs.roots_ne_zero h0.ne')
  refine ⟨a, isRoot_of_mem_roots ha, fun i hi => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_dvd, ← coeff_map, hs.eq_prod_roots_of_monic hm, Polynomial.map_multiset_prod, Multiset.map_map,
    Multiset.map_congr rfl (g := fun _ => X) fun b hb => by simp [(Ideal.Quotient.eq_zero_iff_dvd a b).2 (dvd_iff.2 (h b hb))]]
  simp [← hs.natDegree_eq_card_roots, hi.ne]

lemma exists_near [CharZero F] {p : ℕ} [hp : Fact p.Prime] {r : ℝ} (hr : r < 1) (n : ℕ) :
    ∃ t : Ball F, (∃ k, (1 + t) ^ p ^ k = 1) ∧ r < ‖t.1‖ ^ n := by
  by_contra! h
  have := hp.out.two_le
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero (R := F) |>.2 hp.out.ne_zero)) n) hr
  have r0 : 0 ≤ r := le_trans (by positivity) (h 0 ⟨0, by simp⟩)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F (p ^ (k + 1))
  refine hk.not_ge ?_
  rw [← eval_one_cyclotomic_prime_pow (R := F) (p := p) k, cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod, ← Finset.prod_pow]
  refine (Finset.prod_le_prod₀ (g := fun _ => r) (fun _ _ => by positivity) fun μ hμ => ?_).trans ?_
  · have e := (isPrimitiveRoot_of_mem_primitiveRoots hμ).pow_eq_one
    simpa [norm_sub_rev] using h (⟨μ, mem_of_integral (.of_pow (n := p ^ (k + 1)) (by positivity) (e ▸ isIntegral_one))⟩ - 1)
      ⟨k + 1, Subtype.ext (by simpa using e)⟩
  · rw [Finset.prod_const, hζ.card_primitiveRoots, Nat.totient_prime_pow_succ hp.out]
    exact pow_le_pow_of_le_one r0 hr.le ((Nat.lt_pow_self this).le.trans (Nat.le_mul_of_pos_right _ (by omega)))
end Ball

lemma exists_reindex {s : ℕ → Prop} (h : ∀ᶠ n in hyperfilter ℕ, s n) : ∃ e : ℕ → ℕ, (∀ n, s (e n)) ∧ ∀ᶠ n in hyperfilter ℕ, e n = n := by
  classical
  obtain ⟨m, hm⟩ := h.exists
  exact ⟨fun n => if s n then n else m, fun n => by dsimp only; split_ifs <;> assumption, h.mono fun _ h => if_pos h⟩

theorem HasThreeRoots.lim {ι : Type} [LinearOrder ι] {n r d : ℕ} {e : ι → ℤˣ} {D D' Db : ℕ → Finset ι → Ball F}
    (h : ∀ᶠ i in hyperfilter ℕ, HasThreeRoots n r d e (D i) (D' i) (Db i)) :
    HasThreeRoots n r d e (fun J => Ball.lim (D · J)) (fun J => Ball.lim (D' · J)) fun J => Ball.lim (Db · J) := by
  obtain ⟨s, h, hs⟩ := exists_reindex h
  convert (HasThreeRoots.pi h).map Ball.lim using 2 <;> exact Ball.lim_congr (hs.mono fun _ h => by simp only [h])
end ArtinSoluble.T
