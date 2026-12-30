import Mathlib
noncomputable section
open Matrix Submodule
namespace ArtinSoluble.L.Op.FiniteDomination

section
variable {R E : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field E] [Algebra R E] (inj : Function.Injective (algebraMap R E))

theorem factor {F F' Q : Type} [AddCommGroup F] [Module R F] [AddCommGroup F'] [Module R F'] [AddCommGroup Q] [Module R Q]
    (dv : ∀ r : R, r ≠ 0 → ∀ x : Q, ∃ y, r • y = x) (D : F →ₗ[R] F') (f : F →ₗ[R] Q) (h : ∀ x, D x = 0 → f x = 0) :
    ∃ g : F' →ₗ[R] Q, ∀ x, g (D x) = f x := by
  have b : Module.Baer R Q := fun I g => by
    obtain ⟨r, rfl⟩ := IsPrincipal.principal I
    obtain ⟨y, e⟩ : ∃ y, r • y = g ⟨r, mem_span_singleton_self r⟩ := by
      obtain rfl | n := eq_or_ne r 0
      exacts [⟨0, (smul_zero _).trans g.map_zero.symm⟩, dv r n _]
    refine ⟨.toSpanSingleton R Q y, fun x m => ?_⟩
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 m
    exact (mul_smul a r y).trans (e ▸ (g.map_smul a ⟨r, _⟩).symm)
  obtain ⟨g, e⟩ := b.extension_property (D.ker.liftQ D le_rfl) (LinearMap.ker_eq_bot.1 (ker_liftQ_eq_bot _ _ _ le_rfl)) (D.ker.liftQ f h)
  exact ⟨g, fun x => LinearMap.congr_fun e (Submodule.Quotient.mk x)⟩

include inj

theorem periods {F : Type} [AddCommGroup F] [Module R F] [Module.Projective R F] (D : F →ₗ[R] F) (η : F →ₗ[R] E) {S : Set E} (fin : S.Finite)
    (h : ∀ z, D z = 0 → η z ∈ span R S) (ne : ¬ ∃ ζ : F →ₗ[R] E, ∀ x, ζ (D x) = η x) :
    ∃ (l : E →ₗ[R] E) (ζ : F →ₗ[R] E) (z : F), D z = 0 ∧ l (η z) = 1 ∧ ∀ x, ∃ r, algebraMap R E r = ζ (D x) + l (η x) := by
  have dv (r : R) (n : r ≠ 0) (x : E) : ∃ y, r • y = x :=
    ⟨x / algebraMap R E r, by rw [Algebra.smul_def, mul_div_cancel₀ _ ((map_ne_zero_iff _ inj).2 n)]⟩
  let M := D.ker.map η
  have : Module.Finite R M := .of_fg ((fg_span fin).of_le (map_le_iff_le_comap.2 h))
  have := (faithfulSMul_iff_algebraMap_injective R E).2 inj
  have : Nontrivial M := nontrivial_iff_ne_bot.2 fun e => ne (factor dv D η fun x z => e.le ⟨x, z, rfl⟩)
  have b := Module.Free.chooseBasis R M
  obtain ⟨i⟩ := b.index_nonempty
  obtain ⟨l, hl⟩ := factor dv M.subtype (Algebra.linearMap R E ∘ₗ b.coord i) fun x z => by rw [show x = 0 from Subtype.ext z, map_zero]
  obtain ⟨z, hz, e⟩ := (b i).2
  let O := (Algebra.linearMap R E).range
  obtain ⟨g, hg⟩ := factor (Q := E ⧸ O) (fun r n => O.mkQ_surjective.forall.2 fun x => let ⟨y, e⟩ := dv r n x; ⟨O.mkQ y, congrArg O.mkQ e⟩)
    D (O.mkQ ∘ₗ l ∘ₗ η) fun x z => (Quotient.mk_eq_zero O).2 ⟨_, (hl ⟨_, x, z, rfl⟩).symm⟩
  obtain ⟨ζ, rfl⟩ := Module.projective_lifting_property O.mkQ g O.mkQ_surjective
  exact ⟨l, -ζ, z, hz, by simpa [e] using hl (b i), fun x => QuotientAddGroup.eq.1 (hg x)⟩

theorem of_dot {I : Type} [Fintype I] [DecidableEq I] (L : Submodule R (I → E)) (sep : ∀ c, (∀ y ∈ L, y ⬝ᵥ c = 0) → c = 0)
    (dot : ∀ y ∈ L, ∀ z ∈ L, ∃ r, algebraMap R E r = y ⬝ᵥ z) :
    ∃ T : (Matrix I I E)ˣ, ∀ A : Matrix I I E, (∀ y ∈ L, A *ᵥ y ∈ L) → ∀ i j, ∃ r, algebraMap R E r = (T.1 * A * T⁻¹.1) i j := by
  have top : ⊤ ≤ span E (L : Set (I → E)) := by
    by_contra n
    obtain ⟨l, l0, k⟩ := exists_le_ker_of_lt_top _ (le_top.lt_of_not_ge n)
    obtain ⟨c, rfl⟩ := (dotProductEquiv E I).surjective l
    exact l0 (by rw [sep c fun y m => (dotProduct_comm _ _).trans (k (subset_span m)), map_zero])
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis I E (I → E), ∀ i, b i ∈ L := let e := Module.Basis.ofSpan top
    ⟨e.reindex (e.indexEquiv (Pi.basisFun E I)), fun i => Module.Basis.ofSpan_subset top ⟨_, (e.reindex_apply _ i).symm⟩⟩
  choose d hd using fun (y : L) i => dot y y.2 _ (hb i)
  let f : L →ₗ[R] I → R := ⟨⟨d, fun _ _ => funext fun _ => inj (by simp [hd])⟩, fun _ _ => funext fun _ => inj (by simp [hd, ← Algebra.smul_def])⟩
  have fi : Function.Injective f := fun y z e => Subtype.ext ((dotProductEquiv E I).injective (b.ext fun i =>
    (hd y i).symm.trans ((congrArg _ (congrFun e i)).trans (hd z i))))
  have := Module.Finite.of_injective f fi
  have := (faithfulSMul_iff_algebraMap_injective R E).2 inj
  have sp {J : Type} [Fintype J] (e : Module.Basis J R L) : ⊤ ≤ span E (.range fun j => (e j).1) := top.trans (span_le.2 fun y m =>
    span_le_restrictScalars R E _ ((mem_span_range_iff_exists_fun R).2 ((e.mem_submodule_iff'.1 m).imp fun _ => Eq.symm)))
  have e : Module.Basis I R L := (Module.finBasis R L).reindex (Fintype.equivOfCardEq (le_antisymm
    (by simpa using LinearMap.finrank_le_finrank_of_injective fi) (by simpa using finrank_le_of_span_eq_top (top_unique (sp (Module.finBasis R L))))))
  obtain ⟨c, hc⟩ : ∃ c : Module.Basis I E (I → E), ∀ i, (e i).1 = c i := ⟨basisOfTopLeSpanOfCardEqFinrank _ (sp e) (by simp), by simp⟩
  refine ⟨⟨_, _, c.toMatrix_mul_toMatrix_flip (Pi.basisFun E I), (Pi.basisFun E I).toMatrix_mul_toMatrix_flip c⟩, fun A h i j => ?_⟩
  obtain ⟨r, hr⟩ := e.mem_submodule_iff'.1 (h _ (e j).2)
  have := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c (Pi.basisFun E I) c (Pi.basisFun E I) (toLin' A)
  rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at this
  simp only [hc, algebra_compatible_smul E (r _)] at hr
  exact ⟨r i, Eq.trans (by rw [LinearMap.toMatrix_apply, toLin'_apply, hr, c.repr_sum_self]) (congrFun₂ this.symm i j)⟩

end

open Classical in
theorem sep_fixed {F E K d : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K] [FiniteDimensional F K] [Fintype ((K →ₐ[F] E) → d)]
    (c : ((K →ₐ[F] E) → d) → E) (h : ∀ y : ((K →ₐ[F] E) → d) → E, (∀ (s : E ≃ₐ[F] E) u, s (y fun σ => u (s.toAlgHom.comp σ)) = y u) → y ⬝ᵥ c = 0) :
    c = 0 := by
  ext u₀
  obtain ⟨M, _, j, e⟩ : ∃ (M : IntermediateField F E) (_ : FiniteDimensional F M) (j : (K →ₐ[F] E) → K →ₐ[F] M), ∀ σ, M.val.comp (j σ) = σ :=
    ⟨IntermediateField.normalClosure F K E, inferInstance, _, (normalClosure.algHomEquiv F K E).apply_symm_apply⟩
  have := Fintype.linearIndependent_iff.1 (linearIndependent_algHom_toLinearMap F M E)
    (fun τ => ∑ u, if (fun σ => u (τ.comp (j σ))) = u₀ then c u else 0) (LinearMap.ext fun a => ?_) M.val
  · simpa [e] using this
  refine Eq.trans ?_ (h (fun u => ∑ τ : M →ₐ[F] E, if (fun σ => u (τ.comp (j σ))) = u₀ then τ a else 0) fun s u => ?_)
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]; simp [mul_comm]
  · rw [map_sum]; exact Fintype.sum_equiv (AlgEquiv.arrowCongr .refl s) _ _ fun τ => by rw [apply_ite s, map_zero]; rfl

theorem tensor_lattice (p : ℕ) [hp : Fact p.Prime] (K d : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Fintype (K →ₐ[ℚ_[p]] PadicAlgCl p)]
    [Fintype ((K →ₐ[ℚ_[p]] PadicAlgCl p) → d)] [DecidableEq ((K →ₐ[ℚ_[p]] PadicAlgCl p) → d)] :
    ∃ T : GL ((K →ₐ[ℚ_[p]] PadicAlgCl p) → d) (PadicAlgCl p), ∀ A : Matrix d d K, (∀ (σ : K →ₐ[ℚ_[p]] PadicAlgCl p) i j, ‖σ (A i j)‖ ≤ 1) →
      ∀ i j, ∃ r : ℤ_[p], algebraMap ℚ_[p] _ r = (T.1 * of (fun u v : (K →ₐ[ℚ_[p]] PadicAlgCl p) → d => ∏ σ : K →ₐ[ℚ_[p]] PadicAlgCl p, σ (A (u σ) (v σ))) * T⁻¹.1) i j := by
  obtain ⟨O, hO⟩ : ∃ O : Subring (PadicAlgCl p), ∀ x, x ∈ O ↔ ‖x‖ ≤ 1 := ⟨NormedField.valuation.integer, fun _ => .rfl⟩
  have e (r : ℤ_[p]) : algebraMap ℤ_[p] (PadicAlgCl p) r = algebraMap ℚ_[p] _ r := rfl
  let L : Submodule ℤ_[p] (((K →ₐ[ℚ_[p]] PadicAlgCl p) → d) → PadicAlgCl p) :=
    { carrier := {y | (∀ (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) u, s (y fun σ => u (s.toAlgHom.comp σ)) = y u) ∧ ∀ u, y u ∈ O}
      zero_mem' := by simp
      add_mem' a b := ⟨fun s u => by simp only [Pi.add_apply, map_add, a.1 s u, b.1 s u], fun u => add_mem (a.2 u) (b.2 u)⟩
      smul_mem' r y a := by
        simp only [Set.mem_setOf_eq, Pi.smul_apply]; simp only [Algebra.smul_def, e]
        exact ⟨fun s u => by rw [map_mul, a.1, s.commutes], fun u => mul_mem ((hO _).2 ((norm_algebraMap' _ _).trans_le r.2)) (a.2 u)⟩ }
  have sum (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) {x y z : ((K →ₐ[ℚ_[p]] PadicAlgCl p) → d) → PadicAlgCl p} (hz : z ∈ L)
      (h : ∀ u, s (x fun σ => u (s.toAlgHom.comp σ)) = y u) : s (x ⬝ᵥ z) = y ⬝ᵥ z :=
    (map_sum s _ _).trans (Fintype.sum_equiv ((AlgEquiv.arrowCongr (.refl (A₁ := K)) s).symm.arrowCongr (.refl d)) _ _ fun u => by
      rw [← h u, ← hz.1 s u, map_mul]; rfl).symm
  refine (of_dot (R := ℤ_[p]) (E := PadicAlgCl p) (fun a b h => Subtype.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective h)) L (fun c h => sep_fixed c fun y hy => ?_)
    fun y hy z hz => ?_).imp fun T h A hA => h _ fun y hy => ⟨fun s u => sum s hy fun v => ?_, fun u => ?_⟩
  · have lt : ‖(p : PadicAlgCl p)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
    obtain ⟨n, hn⟩ := (Filter.eventually_all.2 fun u =>
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).mul_const (y u)).norm.eventually_le_const (u := 1) (by simp)).exists
    simpa [hp.out.ne_zero] using h ((p : PadicAlgCl p) ^ n • y)
      ⟨fun s u => by simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast, hy s u], fun u => (hO _).2 (hn u)⟩
  · obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) (y ⬝ᵥ z)).2 fun s => sum s hz (hy.1 s)
    exact ⟨⟨r, by rw [← norm_algebraMap' (PadicAlgCl p), hr, ← hO]; exact sum_mem fun u _ => mul_mem (hy.2 u) (hz.2 u)⟩, hr⟩
  · exact (map_prod s _ _).trans (Fintype.prod_equiv (AlgEquiv.arrowCongr .refl s) _ _ fun _ => rfl)
  · exact O.sum_mem fun v _ => mul_mem (O.prod_mem fun σ _ => (hO _).2 (hA σ _ _)) (hy.2 v)

end ArtinSoluble.L.Op.FiniteDomination
