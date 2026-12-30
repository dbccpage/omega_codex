import Gln.AnabelianGeometry.SectionConjecture.Specialisation.Reductions

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.UnramifiedSpecialisation
open scoped IntermediateField Classical
open Module

theorem isPlace_of_comap {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    {w : ValuationSubring L} (h : IsPlace k (w.comap (algebraMap F L))) : IsPlace k w :=
  ⟨fun hw => h.ne (by rw [hw]; rfl), fun a => by rw [IsScalarTower.algebraMap_apply k F L]; exact h.mem a⟩

section
variable {Ω κ F F' L L' : Type} [Field Ω] [IsAlgClosed Ω] [Field κ] [Field F] [Field F'] [Field L] [Field L'] [Algebra Ω F] [Algebra κ F']
  [Algebra F L] [Algebra Ω L] [IsScalarTower Ω F L] [Algebra F' L'] [Algebra κ L'] [IsScalarTower κ F' L']
  [FiniteDimensional F L] [IsGalois F L] {ρ : Red Ω κ} {R : Red F F'} {t : F} {t' : F'} {S : Red L L'}

theorem exists_conjugates (S : Red L L') : ∃ s : Fin (stab F S.W).index → (L ≃ₐ[F] L),
    Function.Injective fun i => (pull S (s i : L →+* L)).W := by
  let e := (Finite.equivFin ((L ≃ₐ[F] L) ⧸ stab F S.W)).symm
  refine ⟨fun i => (e i).out⁻¹, fun i j hij => e.injective ?_⟩
  rw [← (e i).out_eq, ← (e j).out_eq]
  refine QuotientGroup.eq.2 fun x => ?_
  have : (e j).out x ∈ (pull S (((e i).out⁻¹ : L ≃ₐ[F] L) : L →+* L)).W ↔
      (e j).out x ∈ (pull S (((e j).out⁻¹ : L ≃ₐ[F] L) : L →+* L)).W := by
    have h := hij
    dsimp only at h
    rw [h]
  simpa [pull, AlgEquiv.aut_inv] using this

theorem tame (i0 : I0) (h : R.Const ρ t t') (hd : finrank κ⟮t'⟯ F' = finrank Ω⟮t⟯ F) (hL : IsCurve Ω L) (hn : (finrank F L : κ) ≠ 0)
    (hS : Function.Surjective S.r) (ho : S.Over R (algebraMap F L) (algebraMap F' L')) :
    FiniteDimensional F' L' ∧ IsGalois F' L' ∧ (stab F S.W).index * finrank F' L' = finrank F L ∧
      ∃ φ : stab F S.W ≃* (L' ≃ₐ[F'] L'), ∀ σ x y, S.Sends x y → S.Sends (σ.1 x) (φ σ y) := by
  obtain ⟨s, hs⟩ := exists_conjugates (F := F) S
  have hc := const_over h hL hS ho
  have h1 := i0 Ω κ L ρ _ 1 (fun _ => L') (fun _ => S) (fun _ => algebraMap F' L' t') hL (const_transcendental hc) (fun _ => hc)
    (Function.injective_of_subsingleton _)
  have h2 := i0 Ω κ L ρ _ _ (fun _ => L') (fun i => pull S (s i : L →+* L)) (fun _ => algebraMap F' L' t') hL (const_transcendental hc)
    (fun i => const_over h hL (pull_over hS ho _).1 (pull_over hS ho _).2) hs
  have hpos : 0 < finrank κ⟮algebraMap F' L' t'⟯ L' := have := (h1.curve 0).2; finrank_pos
  rw [finrank_adjoin κ t', hd] at hpos
  have hfin : FiniteDimensional F' L' := Module.finite_of_finrank_pos (Nat.pos_of_mul_pos_left hpos)
  have hle := h2.le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  rw [finrank_adjoin κ t', finrank_adjoin Ω t, hd, mul_left_comm] at hle
  replace hle := Nat.le_of_mul_le_mul_left hle (Nat.pos_of_mul_pos_right hpos)
  obtain ⟨φ, hφ⟩ := exists_action h.onto hS ho
  have hi : Function.Injective φ := by
    refine action_injective ?_ (fun y hy => ?_) φ hφ
    · rw [IsGalois.card_aut_eq_finrank, ← map_natCast (algebraMap κ L')]
      exact (map_ne_zero _).2 hn
    · obtain ⟨a, y', h3, h4⟩ := h1.scale 0 y hy
      exact ⟨algebraMap Ω F a, y', h3, by rwa [← IsScalarTower.algebraMap_apply]⟩
  have h3 := Nat.card_le_card_of_injective φ hi
  have h4 : Nat.card (L' ≃ₐ[F'] L') ≤ finrank F' L' := by rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
  have h5 := (stab F S.W).index_mul_card
  rw [IsGalois.card_aut_eq_finrank] at h5
  have h6 : finrank F' L' ≤ Nat.card (stab F S.W) :=
    Nat.le_of_mul_le_mul_left (hle.trans h5.ge) (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  refine ⟨hfin, .of_card_aut_eq_finrank F' L' (by omega), by rw [← h5]; congr 1; omega,
    .ofBijective φ ((Nat.bijective_iff_injective_and_card φ).2 ⟨hi, by omega⟩), hφ⟩

theorem lifts (i0 : I0) (ba : Basics) (h : R.Const ρ t t') (hd : finrank κ⟮t'⟯ F' = finrank Ω⟮t⟯ F) (hn : (finrank F L : κ) ≠ 0)
    (hS : Function.Surjective S.r) (ho : S.Over R (algebraMap F L) (algebraMap F' L')) (ht : stab F S.W = ⊤) :
    FiniteDimensional F' L' ∧ finrank F' L' = finrank F L ∧ ∃ e, Lifts R L L' S e := by
  obtain ⟨h1, h2, h3, φ, hφ⟩ := tame i0 h hd (ba.index Ω F L h.curve).1 hn hS ho
  have hm (σ : L ≃ₐ[F] L) : σ ∈ stab F S.W := ht ▸ Subgroup.mem_top σ
  refine ⟨h1, by rwa [ht, Subgroup.index_top, one_mul] at h3,
    (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr ht.symm)).trans φ, hS, ho, fun W hW => ?_, h2,
    fun σ x y hxy => hφ ⟨σ, hm σ⟩ x y hxy, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  obtain ⟨σ, hσ⟩ := ba.conj F L W S.W (hW.trans ho.1.symm)
  ext x
  exact (hσ x).symm.trans (hm σ x)
end

theorem r1 (rr : RiemannRochStatement) (hu : Hurwitz) (ba : Basics) (i0 : I0) (i1 : I1) : R1 := by
  intro Ω κ F F' L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ R t t' ha h hn hur
  obtain ⟨W, hW⟩ := exists_comap (algebraMap F L) R.W
  obtain ⟨L', _, _, _, _, S, -, hS, ho⟩ := exists_red (κ := κ) h.onto W hW
  have hL := (ba.index Ω F L h.curve).1
  obtain ⟨h1, h2, h3, -⟩ := tame i0 h.toConst h.degree hL hn hS ho
  have hF' : IsCurve κ F' := ((i0 Ω κ F ρ t 1 (fun _ => F') (fun _ => R) (fun _ => t') h.curve (const_transcendental h.toConst)
    (fun _ => h.toConst) (Function.injective_of_subsingleton _)).curve 0).1
  have hL' := (ba.index κ F' L' hF').1
  obtain ⟨g, hg, -⟩ := (rr Ω F h.curve).riemannRoch
  obtain ⟨γ, hγ, -⟩ := (rr Ω L hL).riemannRoch
  obtain ⟨γ', hγ', -⟩ := (rr κ L' hL').riemannRoch
  obtain ⟨D, hD, -, hD1⟩ := hu Ω F L g γ h.curve hg hγ
  obtain ⟨D', hD', hD1', -⟩ := hu κ F' L' g γ' hF' (h.genus.trans hg) hγ'
  have hD0 : D = 0 := by
    ext w
    rw [hD, ← (ba.galois Ω F L h.curve w).1, hur w.1 ((ba.index Ω F L h.curve).2 w).2.1 (Set.notMem_empty _)]
    simp
  replace hD1 := hD1 inferInstance
  rw [hD0, Finsupp.sum_zero_index, add_zero] at hD1
  have hnn (w) : 0 ≤ D' w := by
    have := ((ba.index κ F' L' hF').2 w).1
    rw [hD']; omega
  have hsum : 0 ≤ D'.sum fun _ n => n := Finset.sum_nonneg fun w _ => hnn w
  obtain ⟨s, hs⟩ := exists_conjugates (F := F) S
  have hc := const_over h.toConst hL hS ho
  have hI := i1.main Ω κ L ρ _ _ (fun _ => L') (fun i => pull S (s i : L →+* L)) (fun _ => algebraMap F' L' t') γ (fun _ => γ') hL
    (const_transcendental hc) (fun i => const_over h.toConst hL (pull_over hS ho _).1 (pull_over hS ho _).2) hs (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [finrank_adjoin κ t', finrank_adjoin Ω t, h.degree, mul_left_comm, h3]) hγ (fun _ => hγ')
  have hle := hI.le
  have hone := hI.one
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle hone
  rw [← h3, Nat.cast_mul] at hD1
  have hr : (0 : ℤ) ≤ (stab F S.W).index := Nat.cast_nonneg _
  have heq : ((stab F S.W).index : ℤ) * (γ' - 1) = γ - 1 := by
    have := mul_le_mul_of_nonneg_left hD1' hr
    have := mul_nonneg hr hsum
    linarith
  replace hone := hone heq ha
  rw [hone] at heq hD1
  obtain ⟨-, h4, e, he⟩ := lifts i0 ba h.toConst h.degree hn hS ho (Subgroup.index_eq_one.1 hone)
  refine ⟨L', _, _, _, inferInstance, S, e, he, ⟨hc, ?_, ?_⟩, fun w hw _ => ?_⟩
  · rw [finrank_adjoin κ t', finrank_adjoin Ω t, h.degree, h4]
  · rw [hγ, hγ']; congr 1; omega
  · let v : Place κ L' := ⟨w, isPlace_of_comap hw⟩
    have h5 : D'.sum (fun _ n => n) = 0 := by push_cast at heq hD1; linarith
    have h6 : D' v = 0 := by
      by_contra hv
      exact hv ((Finset.sum_eq_zero_iff_of_nonneg fun w _ => hnn w).1 h5 v (Finsupp.mem_support_iff.2 hv))
    have h7 := (ba.galois κ F' L' hF' v).1
    rw [hD'] at h6
    exact Subgroup.card_eq_one.1 (h7.trans (by omega))

end SectionsAndComplements.FunctionField₂.UnramifiedSpecialisation
