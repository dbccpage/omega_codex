import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.JordanHolder

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
open Matrix Module

variable {K : Type} [Field K] [NumberField K] {ℓ r N : ℕ} [Fact ℓ.Prime]

namespace Abelian

theorem charpoly_piMap {k : Type*} [Field k] {M : Fin r → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] [∀ i, FiniteDimensional k (M i)] (f : ∀ i, M i →ₗ[k] M i) :
    (LinearMap.piMap f).charpoly = ∏ i, (f i).charpoly := by
  induction r with
  | zero => simp [Subsingleton.elim (LinearMap.piMap f) 0, finrank_zero_of_subsingleton]
  | succ r ih =>
    rw [Fin.prod_univ_succ, ← ih, ← LinearMap.charpoly_prodMap,
      ← (Fin.consLinearEquiv k M).charpoly_conj]
    congr 1
    exact LinearMap.ext fun x => funext (Fin.cases rfl fun _ => rfl)

variable {n : Fin r → ℕ} {t : AbelianCuspForms.Rep K ℓ N} {s : ∀ i, AbelianCuspForms.Rep K ℓ (n i)}

variable (t s) in
def IsDirectSum : Prop :=
  ∃ j : (Fin N → PadicAlgCl ℓ) ≃ₗ[PadicAlgCl ℓ] ∀ i, Fin (n i) → PadicAlgCl ℓ,
    ∀ σ x i, j ((t σ).val *ᵥ x) i = (s i σ).val *ᵥ j x i

variable (s) in
theorem exists_isDirectSum (h : ∑ i, n i = N) : ∃ t : AbelianCuspForms.Rep K ℓ N, IsDirectSum t s := by
  let ρ : Representation (PadicAlgCl ℓ) (GaloisGroup K) (∀ i, Fin (n i) → PadicAlgCl ℓ) :=
    { toFun σ := LinearMap.piMap fun i => (s i σ).val.mulVecLin
      map_one' := LinearMap.ext fun x => funext fun i => by simp
      map_mul' σ τ := LinearMap.ext fun x => funext fun i => by simp }
  obtain ⟨t, e, he, -⟩ := Series.exists_coordinates (n := N) ρ
    (by simpa [finrank_pi_fintype] using h) fun x φ =>
      (IsModuleTopology.continuous_of_linearMap φ).comp <| continuous_pi fun i =>
        (Units.continuous_val.comp (map_continuous (s i))).matrix_mulVec continuous_const
  refine ⟨t, e.symm, fun σ x i => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [← he, e.symm_apply_apply, e.symm_apply_apply]
  rfl

theorem IsDirectSum.charpoly (h : IsDirectSum t s) (σ : GaloisGroup K) :
    (t σ).val.charpoly = ∏ i, (s i σ).val.charpoly := by
  obtain ⟨j, hj⟩ := h
  have : j.conj (t σ).val.mulVecLin = LinearMap.piMap fun i => (s i σ).val.mulVecLin :=
    LinearMap.ext fun x => funext fun i => by simp [hj]
  rw [← charpoly_mulVecLin, ← j.charpoly_conj, this, charpoly_piMap]
  simp only [charpoly_mulVecLin]

theorem IsDirectSum.eq_one (h : IsDirectSum t s) {σ : GaloisGroup K} (hσ : ∀ i, s i σ = 1) :
    t σ = 1 := by
  obtain ⟨j, hj⟩ := h
  exact Units.ext (ext_iff_mulVec.2 fun x => j.injective (funext fun i => by simp [hj, hσ]))

theorem stable_sup {V W : Submodule (PadicAlgCl ℓ) (Fin N → PadicAlgCl ℓ)}
    (hV : AbelianCuspForms.Stable t V) (hW : AbelianCuspForms.Stable t W) : AbelianCuspForms.Stable t (V ⊔ W) := by
  intro σ x hx
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
  rw [mulVec_add]
  exact Submodule.add_mem_sup (hV σ v hv) (hW σ w hw)

theorem IsDirectSum.semisimple (h : IsDirectSum t s) (hs : ∀ i, AbelianCuspForms.Irreducible (s i)) :
    AbelianCuspForms.Semisimple t := by
  obtain ⟨j, hj⟩ := h
  intro V hV
  obtain ⟨W, ⟨hW, hVW⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun W => AbelianCuspForms.Stable t W ∧ Disjoint V W) ⟨⊥, by simp [AbelianCuspForms.Stable], disjoint_bot_right⟩
  let e (i) := j.symm.toLinearMap ∘ₗ .single (PadicAlgCl ℓ) (fun i => Fin (n i) → PadicAlgCl ℓ) i
  have he (i σ x) : e i ((s i σ).val *ᵥ x) = (t σ).val *ᵥ e i x := j.injective <| funext fun k => by
    obtain rfl | hk := eq_or_ne k i
    · simp [e, hj]
    · simp [e, hj, hk]
  have hle (i) : LinearMap.range (e i) ≤ V ⊔ W := by
    obtain hbot | htop := (hs i).2 ((V ⊔ W).comap (e i)) fun σ x hx => by
      rw [Submodule.mem_comap, he]
      exact stable_sup hV hW σ _ hx
    · have hd : Disjoint (V ⊔ W) (LinearMap.range (e i)) := by
        rw [disjoint_comm, disjoint_iff, ← Submodule.map_comap_eq, hbot, Submodule.map_bot]
      have hr : AbelianCuspForms.Stable t (LinearMap.range (e i)) := by
        rintro σ _ ⟨x, rfl⟩
        exact ⟨_, he i σ x⟩
      exact le_sup_of_le_right <| le_sup_right.trans <|
        hmax ⟨stable_sup hW hr, hVW.disjoint_sup_right_of_disjoint_sup_left hd⟩ le_sup_left
    · exact LinearMap.range_le_iff_comap.2 htop
  refine ⟨W, hW, hVW, codisjoint_iff_le_sup.2 fun x _ => ?_⟩
  rw [← j.symm_apply_apply x, ← Finset.univ_sum_single (j x), map_sum]
  exact Submodule.sum_mem _ fun i _ => hle i ⟨j x i, rfl⟩

theorem sum_dimension (h : ∀ σ, (t σ).val.charpoly = ∏ i, (s i σ).val.charpoly) : ∑ i, n i = N := by
  have := congrArg Polynomial.natDegree (h 1).symm
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => charpoly_monic _] at this
  simpa only [charpoly_natDegree_eq_dim, Fintype.card_fin] using this

variable (t) in
theorem exists_semisimplification : ∃ t' : AbelianCuspForms.Rep K ℓ N, AbelianCuspForms.Semisimple t' ∧
    (∀ σ, (t' σ).val.charpoly = (t σ).val.charpoly) ∧ ∀ σ, t σ = 1 → t' σ = 1 := by
  obtain ⟨r, n, s, hs, h⟩ := jordanHolder K ℓ N t
  obtain ⟨t', ht'⟩ := exists_isDirectSum s (sum_dimension h)
  exact ⟨t', ht'.semisimple fun i => (hs i).1, fun σ => (ht'.charpoly σ).trans (h σ).symm,
    fun σ hσ => ht'.eq_one fun i => Series.eq_one_of_isSubquotient (hs i).2 hσ⟩

theorem isAbelianRep_iff (h : AbelianCuspForms.GaloisForm K ℓ) : IsAbelianRep t ↔
    ∃ t' : AbelianCuspForms.Rep K ℓ N, AbelianCuspForms.Semisimple t' ∧
      (∀ σ, (t' σ).val.charpoly = (t σ).val.charpoly) ∧ AbelianCuspForms.WeilOfWeightOne t' := by
  constructor
  · rintro ⟨r, P, n, d, s, hs, ht⟩
    obtain ⟨t', j, hj⟩ := exists_isDirectSum s (sum_dimension ht)
    obtain ⟨hss, hw⟩ := (h.sum N t').2 ⟨r, P, n, d, s, j, hs, hj⟩
    exact ⟨t', hss, fun σ => (IsDirectSum.charpoly ⟨j, hj⟩ σ).trans (ht σ).symm, hw⟩
  · rintro ⟨t', hss, ht, hw⟩
    obtain ⟨r, P, n, d, s, j, hs, hj⟩ := (h.sum N t').1 ⟨hss, hw⟩
    exact ⟨r, P, n, d, s, hs, fun σ => (ht σ).symm.trans (IsDirectSum.charpoly ⟨j, hj⟩ σ)⟩

end Abelian

theorem abelianProduct : AbelianProduct := by
  intro K _ _ ℓ N r _ t n s hs ht
  choose m P a d u hu hs using hs
  let e := (finSigmaFinEquiv (n := m)).symm
  refine ⟨_, fun k => P _ (e k).2, fun k => a _ (e k).2, fun k => d _ (e k).2, fun k => u _ (e k).2,
    fun k => hu _ _, fun σ => ?_⟩
  rw [ht, e.prod_comp fun p => (u p.1 p.2 σ).val.charpoly, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => hs i σ

theorem abelianIffWeil (h : AbelianCuspForms.GaloisFormAllNumberFields) : AbelianIffWeil := by
  intro K _ _ ℓ N _ t
  refine ⟨Abelian.isAbelianRep_iff (h K ℓ), ?_⟩
  rintro ⟨M, _, hM, ψ, P, hP⟩
  obtain ⟨t', hss, ht, hker⟩ := Abelian.exists_semisimplification t
  refine (Abelian.isAbelianRep_iff (h K ℓ)).2 ⟨t', hss, ht, M, _, hM, ψ, P, ?_⟩
  filter_upwards [hP] with v hv
  refine ⟨fun 𝔓 hprime hover σ => ?_, hv.2⟩
  obtain ⟨hI, hF⟩ := hv.1 𝔓 hprime hover σ
  exact ⟨fun hσ => hker σ (hI hσ), fun hσ => (ht σ).trans (hF hσ)⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
