import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PerfectComplexes.RieszProjector
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PerfectComplexOperators
open CategoryTheory _root_.ArtinAllFields.OperatorCalculus Polynomial
open _root_.ArtinAllFields.OperatorCalculus.Mod (ho htpy_iff HomotopyEnd)
variable {A B L : Type} {κ : Type*} [CommRing A] [CommRing B] {Y : ArtinAllFields.OperatorCalculus.Cx A} {u : A}

theorem exists_test (pf : Perf u Y) : ∃ (N : Type) (_ : AddCommGroup N) (_ : Module A N) (ℓ : End Y →ₗ[A] N), Module.Finite A N ∧ ∀ a b : Y ⟶ Y, ℓ b = ℓ a →
    ∀ {C : Type} [CommRing C] {φ : A →+* C} (D : Coeff φ), IsUnit (φ u) → (ho C).map (D.cx.map b) = (ho C).map (D.cx.map a) := by
  obtain ⟨r, h⟩ := pf
  obtain ⟨k, E, e, m⟩ := exists_finite h r.support
  choose s t m using m
  refine ⟨∀ i : r.support, (Fin (r i) → A) →ₗ[A] Fin (r i) → A, inferInstance, inferInstance, LinearMap.pi fun i : r.support => ModuleCat.homLinearEquiv.toLinearMap ∘ₗ
    Linear.leftComp A _ (t i i.2) ∘ₗ Linear.rightComp A _ (s i i.2) ∘ₗ (⟨⟨fun b => b.f i, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : End Y →ₗ[A] _),
    inferInstance, fun a b eq C _ φ D un => ?_⟩
  obtain ⟨ι, one, z⟩ := Mod.exists_small (x := .id C) Function.surjective_id (1 : HomotopyEnd (D.cx.obj Y))
  have one : (ho C).map ι = 𝟙 _ := one.trans (mul_one _)
  have : ι ≫ D.cx.map (E ≫ b ≫ E) = ι ≫ D.cx.map (E ≫ a ≫ E) := HomologicalComplex.hom_ext _ _ fun i => by
    by_cases hi : i ∈ r.support
    · have : t i hi ≫ b.f i ≫ s i hi = t i hi ≫ a.f i ≫ s i hi := ModuleCat.hom_ext (congrFun eq ⟨i, hi⟩)
      exact congrArg (ι.f i ≫ D.F.map ·) (by simp [m i hi, reassoc_of% this] : (E ≫ b ≫ E).f i = (E ≫ a ≫ E).f i)
    · have : ι.f i = 0 := (Submodule.bot_smul (A := C) (⊤ : Submodule C _)).le (z i ⟨𝟙 _, rfl, Finsupp.notMem_support_iff.1 hi ▸ (h.coeff D).rankAt un i⟩)
      simp only [HomologicalComplex.comp_f, this, Limits.zero_comp]
  have e : (ho C).map (D.cx.map E) = (ho C).map (D.cx.map (u ^ k • 𝟙 Y)) := htpy_iff.1 ((htpy_iff.2 (by simpa using e)).map D.F.mapHomotopy)
  simpa only [Functor.map_comp, e, one, D.coeffComplex_map_smul, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Category.comp_id, map_pow, (un.pow k).smul_left_cancel] using congrArg (ho C).map this

theorem near_pair {H ι : Type} [Ring H] [Algebra A H] [Fintype ι] {G : Set (H × A)} {𝔟 : Ideal A} {c s : ι → A} {b : ι → H} {a t}
    (h : a - ∑ q, c q • b q ∈ 𝔟 • (⊤ : Submodule A H)) (k : t - ∑ q, s q * c q ∈ 𝔟) (m : ∀ q, (b q, s q) ∈ G) :
    ∃ x ∈ Submodule.span A G, (a, t) - x ∈ 𝔟 • (⊤ : Submodule A (H × A)) := by
  refine ⟨∑ q, c q • (b q, s q), sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span (m q)), ?_⟩
  convert add_mem (Submodule.mem_comap.1 (Submodule.smul_top_le_comap_smul_top _ (.inl A H A) h))
    (Submodule.smul_mem_smul k (Submodule.mem_top (x := ((0, 1) : H × A)))) using 1
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, mul_comm]

variable [Monoid κ] (T : κ →* End Y) (z : L → κ) (φ : L → A)

def valued : Submonoid (End Y × A) where
  carrier := .range fun l : List L => (T (l.map z).prod, (l.map φ).prod)
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ++ b, by simp⟩
  one_mem' := ⟨[], by simp⟩

theorem exists_words [ArtinSoluble.CA.IsCNL B] (pf : Perf u Y) {w} {t : A} (wk : InWeakClosure₂ A (valued T z φ) (T w, t)) (f : A →+* B) (Q : B[X]) : ∃ e : List L →₀ B,
    (e.sum fun l c => c * f (l.map φ).prod) = Q.eval (f t) ∧ ∀ {C : Type} [CommRing C] (g : B →+* C) (D : Coeff (g.comp f)), IsUnit (g (f u)) → ∀ {K val},
      Part K (fun a => D.cx.map (T a)) g (comb w Q) val → Part K (fun a => D.cx.map (T a)) g (e.mapDomain fun l => (l.map z).prod) val := by
  obtain ⟨N, _, _, ℓ, _, H⟩ := exists_test pf
  have (n : ℕ) : ∃ e : List L →₀ A, ℓ (∑ l ∈ e.support, e l • T (l.map z).prod) = ℓ (T (w ^ n)) ∧ ∑ l ∈ e.support, e l * (l.map φ).prod = t ^ n := by
    have : InWeakClosure₂ A (valued T z φ) ((T w, t) ^ n) := by
      induction n with
      | zero => rw [pow_zero]; exact InWeakClosure₂.of_mem (valued T z φ).one_mem
      | succ n ih => rw [pow_succ]; exact InWeakClosure₂.mul ih wk
    obtain ⟨b, m, k⟩ := this (ℓ.prodMap .id)
    obtain ⟨e, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 m
    exact ⟨e, by simpa [Finsupp.sum, Prod.fst_sum, Prod.snd_sum, Prod.ext_iff] using k⟩
  choose e a b using this
  refine ⟨∑ n ∈ Q.support, ∑ l ∈ (e n).support, .single l (Q.coeff n * f (e n l)), ?_, fun {C} _ g D un K val h => ?_⟩
  · change Finsupp.linearCombination B (fun l : List L => f (l.map φ).prod) _ = _
    simp only [eval_eq_sum, Polynomial.sum, ← map_pow, ← b, map_sum, Finsupp.linearCombination_single, Finset.mul_sum, map_mul, smul_eq_mul, mul_assoc]
  obtain ⟨ι, π, h1, h2, h3⟩ := part_iff.1 h
  refine part_iff.2 ⟨ι, π, h1, ?_, h3⟩
  rw [h2, sum_comb, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul]), ← Finsupp.sum_finset_sum_index (by simp) (by simp [add_smul])]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← H (T (w ^ n)) (∑ l ∈ (e n).support, e n l • (T (l.map z).prod).asHom) (a n) D un, ← Finsupp.sum_finset_sum_index (by simp) (by simp [add_smul])]
  simp [D.coeffComplex_map_smul, Finset.smul_sum, mul_smul, -Finsupp.single_mul]

end ArtinAllFields.EF.Sh.PerfectComplexOperators
