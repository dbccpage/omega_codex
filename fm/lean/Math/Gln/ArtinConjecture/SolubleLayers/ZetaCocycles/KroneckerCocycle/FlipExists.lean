import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FlipDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.HahnBanachIngleton
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.Existence
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LubinTate
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
noncomputable section
open NumberField Function Polynomial
namespace ArtinSoluble.Z.K.Make
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] (X : CMTypeData k p)

theorem boundary (z : P.Roots p) : ∃ B : P.Boundary p ℂ_[p], B.toRoots = z := by
  have m := (Witt.irreducible (p := p)).maximalIdeal_eq
  have : IsAdicComplete (IsLocalRing.maximalIdeal (Witt p)) (Witt p) := by
    refine @IsAdicComplete.mk _ _ _ _ _ _ inferInstance ⟨fun f hf => ?_⟩
    simp only [SModEq.sub_mem, m, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hf ⊢
    refine (Witt.spherical (.range fun n => ((p : Witt p) ^ n, f n)) ?_).imp fun w h n => h _ ⟨n, rfl⟩
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    have i := Witt.irreducible (p := p)
    dsimp only at h ⊢; rw [pow_dvd_pow_iff i.ne_zero i.1] at h; exact hf h
  have : IsAlgClosed (IsLocalRing.ResidueField (Witt p)) := inferInstanceAs (IsAlgClosed (IsLocalRing.ResidueField (WittSubring p)))
  obtain ⟨κ, _, _, _, θ, hθ⟩ := exists_witt (Witt p) m
  refine (P.Bdry.Closure.exists_boundary z ((Witt p).subtype.comp θ) (fun x => Witt.norm_le (θ x))
    (Dense.mono ?_ UniformSpace.Completion.denseRange_coe)).imp fun _ h => h.1
  rintro _ ⟨a, rfl⟩
  let i := (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])
  exact ((IsFractionRing.isAlgebraic_iff ℤ_[p] ℚ_[p] (PadicAlgCl p)).2 (Algebra.IsAlgebraic.isAlgebraic a)).ringHom_of_comp_eq
    (i.codRestrict ((Witt p).subtype.comp θ).range fun x => (hθ ⟨_, algebraMap_mem_wittSubring x⟩).imp fun _ => congrArg Subtype.val) (algebraMap _ ℂ_[p])
    (fun x y e => IsFractionRing.injective ℤ_[p] ℚ_[p] ((algebraMap ℚ_[p] ℂ_[p]).injective (congrArg Subtype.val e))) (RingHom.ext fun _ => rfl)

theorem residue : ∃ (D : Type) (_ : Field D) (_ : CharP D p) (ρ : (k →+* ℂ) → 𝓞 k →+* D), Injective ρ ∧
    ∀ σ σ' (x y : 𝓞 k), ρ σ x = ρ σ' y ↔ ‖X.ι (σ x) - X.ι (σ' y)‖ < 1 := by
  let v := (NormedField.valuation (K := ℂ_[p])).comap X.ι
  let r := IsLocalRing.residue v.valuationSubring
  have hr (x) : r x = 0 ↔ ‖X.ι x‖ < 1 := (IsLocalRing.residue_eq_zero_iff x).trans (Valuation.mem_maximalIdeal_iff _ v)
  let e (σ : k →+* ℂ) := (σ.comp (algebraMap (𝓞 k) k)).codRestrict v.valuationSubring fun x =>
    (Valuation.integer.integers v).mem_of_integral (map_isIntegral_int σ x.2).tower_top
  have ch : CharP (IsLocalRing.ResidueField v.valuationSubring) p :=
    (CharP.charP_iff_prime_eq_zero hp.1).2 ((hr p).2 (by simpa using WittSubring.norm_p))
  refine ⟨_, _, ch, fun σ => r.comp (e σ), fun σ σ' h => by_contra fun ne => X.unr ?_, fun σ σ' x y => ?_⟩
  · classical
    let o := (NumberField.equivReindex k).symm
    let A := Matrix.of fun i j => e (o j) (RingOfIntegers.basis k i)
    have : (NumberField.discr k : v.valuationSubring) = A.det ^ 2 := v.valuationSubring.subtype_injective (by
      have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ (integralBasis k) (o.trans (RingHom.equivRatAlgHom k ℂ))
      rw [← coe_discr, map_intCast] at this
      rw [map_intCast, this, map_pow, RingHom.map_det]; congr 2; ext i j; exact congrArg (o j) (integralBasis_apply k i))
    rw [← ch.intCast_eq_zero_iff, ← map_intCast r, this, map_pow, r.map_det,
      Matrix.det_zero_of_column_eq (o.symm.injective.ne ne) fun i => by simpa [A] using RingHom.congr_fun h _, zero_pow two_ne_zero]
  · rw [← sub_eq_zero, ← map_sub X.ι]; exact hr (e σ x - e σ' y)

variable {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] (B : P.Boundary p C)

theorem frob_of_root {x : C} {m : ℕ} (hm : ¬ p ∣ m) (h : ‖x * (x ^ m - 1)‖ < 1) : ‖B.ς x - x ^ p‖ < 1 := by
  have := IsUltrametricDist.of_normedAlgebra (L := C) (PadicAlgCl p)
  have : NeZero (m : B.k) := .of_not_dvd _ hm
  have : NeZero m := .of_neZero_natCast B.k
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot B.k m
  have h1 := (hζ.map_of_injective (f := WittVector.teichmuller p) fun a b e => congrArg (·.coeff 0) e).map_of_injective
    (P.Bdry.Closure.emb_inj (j := B.j) (by constructor <;> first | exact B.norm_j | exact P.Bdry.Closure.norm_p_of C))
  obtain ⟨a, ha⟩ : ∃ a, ‖x - B.j (WittVector.teichmuller p a)‖ < 1 := by
    contrapose! h
    have e := congrArg (Polynomial.eval x) (X_pow_sub_C_eq_prod h1 (NeZero.pos m) (one_pow m))
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, mul_one] at e
    rw [e, norm_mul, norm_prod]
    exact one_le_mul_of_one_le_of_one_le (by simpa using h 0) (Finset.one_le_prod₀ fun i _ => by simpa using h (ζ ^ i))
  have e : B.ς (B.j (WittVector.teichmuller p a)) = B.j (WittVector.teichmuller p a) ^ p := by
    rw [B.ς_j, WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def, map_pow, map_pow]
  have y1 := B.norm_j (WittVector.teichmuller p a)
  generalize B.j (WittVector.teichmuller p a) = y at *
  have x1 : ‖x‖ ≤ 1 := by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.le y1)
  rw [← sub_add_sub_cancel _ (B.ς y)]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [← map_sub, B.norm_ς]) ?_)
  rw [e, norm_sub_rev, ← geom_sum₂_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
    simp only [norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) x1) (by positivity) (pow_le_one₀ (norm_nonneg _) y1)) (norm_nonneg _) ha

theorem flipDat (h7 : 7 ≤ p) (hX : X.mixed = ∅) (c : ℂ_[p] →+* C) (nc : ∀ x, ‖c x‖ = ‖x‖) (cc : ∀ x : PadicAlgCl p, c x = algebraMap _ C x)
    {τ} (hτ : τ ∈ X.Φ) : ∃ (f : ℕ) (T : FlipDat X B f), 0 < f ∧ T.c = c ∧ T.τ true 0 = τ ∧
      ∀ u w, Induces X.ι (T.τ u 0) w → ∀ σ, Induces X.ι σ w ↔ ∃ r, σ = T.τ u r := by
  classical
  have := B.algClosed; have := X.isCM; have : CharZero C := (c.charZero_iff c.injective).1 inferInstance
  let E (σ : k →+* ℂ) := (c.comp X.ι).comp σ
  have bij : Bijective E := (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun _ _ => (RingHom.cancel_left (RingHom.injective _)).1, by rw [Embeddings.card, Embeddings.card]⟩
  choose F hF using fun σ => bij.2 (B.ς.toRingHom.comp (E σ))
  replace hF (σ) (x : k) : c (X.ι (F σ x)) = B.ς (c (X.ι (σ x))) := RingHom.congr_fun (hF σ) x
  have inj : Injective F := fun σ σ' e => RingHom.ext fun x => X.ι.injective (c.injective (B.ς.injective (by rw [← hF, e, hF])))
  have cj : Function.Commute F ComplexEmbedding.conjugate := fun σ => RingHom.ext fun x => X.ι.injective (c.injective (by
    simp only [ComplexEmbedding.conjugate_coe_eq, ← IsCMField.complexEmbedding_complexConj, hF]))
  have ind {σ w} (h : Induces X.ι σ w) (r : ℕ) : Induces X.ι (F^[r] σ) w :=
    Iterate.rec (Induces X.ι · w) h (fun σ h x => by rw [← nc, hF, B.norm_ς, nc, h]) r
  have pos := minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts τ)
  refine ⟨minimalPeriod F τ, ⟨h7, hX, c, nc, cc, fun u r => F^[r] (cond u τ (ComplexEmbedding.conjugate τ)), fun r => ?_, fun r => cj.iterate_left r τ,
    fun u r x => by rw [iterate_succ_apply', hF], fun r r' => ?_⟩, pos, rfl, rfl, fun u w h σ => ⟨fun h' => ?_, by rintro ⟨r, rfl⟩; exact ind h r⟩⟩
  · obtain ⟨w, h, -⟩ := existsUnique_induces X.ι τ
    by_contra e; exact hX.le ⟨⟨τ, hτ, h⟩, _, e, ind h r⟩
  · simpa only [iterate_mod_minimalPeriod_eq, cond_true, Nat.ModEq] using iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt r pos) (Nat.mod_lt r' pos)
  simp only [iterate_zero_apply] at h ⊢
  generalize cond u τ (ComplexEmbedding.conjugate τ) = τ at h
  obtain ⟨D, _, _, ρ, ρ1, ρ2⟩ := residue X
  let _ := Ideal.Quotient.field w.asIdeal
  have : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  have := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
  let q {σ} (h : Induces X.ι σ w) := Ideal.Quotient.lift w.asIdeal (ρ σ) fun x hx => by rw [← (ρ σ).map_zero, ρ2]; simpa using (h x).1 hx
  have := (q h).charP (q h).injective p
  have fr {σ} (h : Induces X.ι σ w) (x) : ρ (F σ) x = ρ σ x ^ p := by
    have c1 := Fintype.card_pos (α := 𝓞 k ⧸ w.asIdeal)
    have := (h (x * (x ^ (Fintype.card (𝓞 k ⧸ w.asIdeal) - 1) - 1))).1 (by
      rw [mul_sub_one, mul_pow_sub_one c1.ne', ← Ideal.Quotient.eq, map_pow, FiniteField.pow_card])
    rw [← nc] at this; rw [← map_pow, ρ2, ← nc]
    simpa [hF] using frob_of_root B (x := c (X.ι (σ x))) (m := Fintype.card (𝓞 k ⧸ w.asIdeal) - 1)
      (by rw [← CharP.cast_eq_zero_iff (𝓞 k ⧸ w.asIdeal), Nat.cast_pred c1]; simp) (by simpa using this)
  have key (κ : Type) [Field κ] [Fintype κ] [CharP κ p] (a b : κ →+* D) : ∃ r : ℕ, ∀ x, b x = a x ^ p ^ r := by
    let _ := ZMod.algebra κ p; let _ := ZMod.algebra D p; let _ := a.toAlgebra
    have : IsScalarTower (ZMod p) κ D := .of_algebraMap_eq' (Subsingleton.elim _ _)
    let b' : κ →ₐ[ZMod p] D := ⟨b, RingHom.congr_fun (Subsingleton.elim (b.comp (algebraMap (ZMod p) κ)) (algebraMap _ D))⟩
    obtain ⟨r, hr⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) κ).2 (b'.restrictNormal κ)
    refine ⟨r, fun x => (b'.restrictNormal_commutes κ x).symm.trans ?_⟩
    rw [← hr]; simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card, map_pow]; rfl
  obtain ⟨r, hr⟩ := key _ (q h) (q h')
  refine ⟨r, ρ1 (RingHom.ext fun x => (hr (Ideal.Quotient.mk _ x)).trans ?_)⟩
  clear hr; induction r with
  | zero => exact pow_one _
  | succ r ih => rw [pow_succ, pow_mul, ih, iterate_succ_apply', fr (ind h r)]

theorem cover (h7 : 7 ≤ p) {f : ℕ} (hf : 2 ≤ f) : ∃ (κ : Type) (_ : Field κ) (_ : Fintype κ) (_ : CharP κ p), Nonempty (P.Cover B f κ) := by
  have := Fintype.ofFinite (GaloisField p f); let _ := ZMod.algebra B.k p
  obtain ⟨L, -⟩ := ClassicalResults.exists_cover h7 B hf (κ := GaloisField p f) (by rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ (by omega)])
    (IsAlgClosed.lift (R := ZMod p)).toRingHom
  exact ⟨_, _, _, _, ⟨L⟩⟩

end ArtinSoluble.Z.K.Make
