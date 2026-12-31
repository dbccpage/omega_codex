import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.QuotientExistence
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeriesSupport.PrincipalSeriesStability
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesQuotient
open ArtinGalois.PrincipalSeriesJacquet

theorem perm_of_map {α : Type} {n : ℕ} (f g : Fin n → α)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ e : Fin n ≃ Fin n, ∀ k, g (e k) = f k := by
  classical
  have hc : ∀ y, Fintype.card {k // f k = y} = Fintype.card {k // g k = y} := fun y => by
    have := congrArg (Multiset.count y) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter_val, eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv fun y => Fintype.equivOfCardEq (hc y), Equiv.ofFiberEquiv_map _⟩

variable {x : LocalCorrespondence.LF}

theorem par_map (M : LocalCorrespondence.LocalFieldModel x) {n : ℕ} (U : Fin n → LocalCorrespondence.WD x 1) (V : LocalCorrespondence.WD x n) (h : LocalCorrespondence.WD.IsSum U 0 V) :
    ∃ z : Fin n → (WeilDeligneTheory.locOf M.pt).Irr × ℝ, (∀ k, M.par (U k) = {z k}) ∧ M.par V = Finset.univ.val.map z := by
  have hS' : LocalCorrespondence.WD.IsSum U (fun _ : Fin n => (((0 : ℝ)) : ℂ)) V := by
    rw [show (fun _ : Fin n => ((0 : ℝ) : ℂ)) = 0 from funext fun _ => Complex.ofReal_zero]
    exact h
  have hp := (WeilDeligneDictionary.Fin1.pSum x M (Fin n) (fun _ => 1) U (fun _ => (0 : ℝ)) n V).1 hS'
  choose z hz using fun k => dim_one ((((WeilDeligneDictionary.flat x M).2 1).1 (U k)).2.1)
  refine ⟨z, hz, ?_⟩
  rw [hp]
  simp only [SymmetricPowerDeduction.Loc.shift_zero, hz]
  exact AutomorphicComparison.sum_sing z

theorem match_sum {n : ℕ} (U U' : Fin n → LocalCorrespondence.WD x 1) (V : LocalCorrespondence.WD x n) (h : LocalCorrespondence.WD.IsSum U 0 V)
    (h' : LocalCorrespondence.WD.IsSum U' 0 V) : ∃ e : Fin n ≃ Fin n, ∀ k w, (U k).ρ w 0 0 = (U' (e k)).ρ w 0 0 := by
  obtain ⟨M⟩ : Nonempty (LocalCorrespondence.LocalFieldModel x) := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨z, hz, hV⟩ := par_map M U V h
  obtain ⟨z', hz', hV'⟩ := par_map M U' V h'
  obtain ⟨e, he⟩ := perm_of_map z z' (hV.symm.trans hV')
  refine ⟨e, fun k w => ?_⟩
  have hpar : M.par (U k) = M.par (U' (e k)) := by rw [hz, hz', he]
  obtain ⟨X, -, hX⟩ := ((WeilDeligneDictionary.pIso x M 1).1 _ _).2 hpar
  have h1 := congrFun (congrFun (hX w) 0) 0
  have h2 := congrFun (congrFun (Units.mul_inv X) 0) 0
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1 h2
  have hX0 : X.val 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one (by simpa using h2)
  rw [mul_comm] at h1
  exact (mul_left_cancel₀ hX0 h1).symm

theorem zero_case (σ : LocalCorrespondence.Irr x 0) : ∃ (T : (GL (Fin 0) x.K → ℂ) →ₗ[ℂ] σ.V),
    T '' (PS (Fin.elim0 : Fin 0 → (x.Kˣ →* ℂˣ)) : Set (GL (Fin 0) x.K → ℂ)) = Set.univ ∧
      ∀ g, ∀ f ∈ PS (Fin.elim0 : Fin 0 → (x.Kˣ →* ℂˣ)), T (rr g f) = σ.π g (T f) := by
  have hg1 : ∀ g : GL (Fin 0) x.K, g = 1 := fun g => Units.ext (Subsingleton.elim _ _)
  have hπ : ∀ g : GL (Fin 0) x.K, σ.π g = 1 := fun g => by rw [hg1 g, map_one]
  have hirr := σ.irr
  have hnt : Nontrivial σ.V := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    have hbt : (⊥ : Subrepresentation σ.π) = ⊤ := by
      cases hb : (⊥ : Subrepresentation σ.π)
      cases ht : (⊤ : Subrepresentation σ.π)
      congr 1
      exact Subsingleton.elim _ _
    exact bot_ne_top hbt
  obtain ⟨v0, hv0⟩ := exists_ne (0 : σ.V)
  let W : Subrepresentation σ.π := ⟨Submodule.span ℂ {v0}, fun g v hv => by rw [hπ g]; exact hv⟩
  have hW : W = ⊤ := by
    rcases eq_bot_or_eq_top W with h | h
    · exfalso
      have hm : v0 ∈ W.toSubmodule := Submodule.subset_span rfl
      rw [h] at hm
      exact hv0 ((Submodule.mem_bot ℂ).1 hm)
    · exact h
  have hspan : ∀ y : σ.V, ∃ a : ℂ, a • v0 = y := fun y => by
    have hm : y ∈ W.toSubmodule := by rw [hW]; exact Submodule.mem_top
    exact Submodule.mem_span_singleton.1 hm
  let T : (GL (Fin 0) x.K → ℂ) →ₗ[ℂ] σ.V := (LinearMap.proj 1 : (GL (Fin 0) x.K → ℂ) →ₗ[ℂ] ℂ).smulRight v0
  refine ⟨T, Set.eq_univ_of_forall fun y => ?_, fun g f _ => ?_⟩
  · obtain ⟨a, rfl⟩ := hspan y
    refine ⟨fun _ => a, Submodule.subset_span ⟨?_, fun b g _ => ?_⟩, rfl⟩
    · simp
    · simp
  · rw [hπ g, hg1 g]
    show f (1 * 1) • v0 = f 1 • v0
    rw [one_mul]

end ArtinGaloisProofs.PrincipalSeriesQuotient

namespace ArtinGalois.Fam

theorem quoPS_holds : ArtinGalois.Fam.QuotientOfPrincipalSeries := by
  unfold ArtinGalois.Fam.QuotientOfPrincipalSeries
  intro a ε r hL x n σ U hS
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨T, hT, hE⟩ := ArtinGaloisProofs.PrincipalSeriesQuotient.zero_case σ
    exact ⟨Fin.elim0, Equiv.refl _, T, fun k => k.elim0, hT, hE⟩
  obtain ⟨C, T, hT, hE⟩ := ArtinGaloisProofs.PrincipalSeriesQuotient.quo_exists hL hn σ U hS
  have hst : ArtinGalois.PrincipalSeriesJacquet.Stab (ArtinGalois.PrincipalSeriesJacquet.PS C) := ArtinGalois.PrincipalSeriesJacquet.pSStab_holds x n C
  have hCon : ArtinGalois.PrincipalSeriesJacquet.Con C σ := by
    refine ⟨ArtinGalois.PrincipalSeriesJacquet.PS C ⊓ LinearMap.ker T, ArtinGalois.PrincipalSeriesJacquet.PS C, le_rfl, inf_le_left, fun g f hf => ⟨hst g f hf.1, ?_⟩,
      hst, T, hT, fun f hf => ⟨fun h => ⟨hf, h⟩, fun h => h.2⟩, hE⟩
    show T (ArtinGalois.PrincipalSeriesJacquet.rr g f) = 0
    rw [hE g f hf.1, show T f = 0 from hf.2, map_zero]
  obtain ⟨U', hS', hU'⟩ := ArtinGaloisProofs.PrincipalSeriesLanglandsParameter.main hL n σ C hCon
  obtain ⟨e, he⟩ := ArtinGaloisProofs.PrincipalSeriesQuotient.match_sum U U' _ hS hS'
  exact ⟨C, e, T, fun k w => (he k w).trans (hU' (e k) w), hT, hE⟩

end ArtinGalois.Fam
