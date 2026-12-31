import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.TriangularLevelData.DiagonalConjugation
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter
open AdelicSymplecticBasics (Pl Fv)
open scoped Topology
open ArtinAllFieldsProofs.P3_11
noncomputable section
namespace ArtinAllFieldsLemmas.TriangularLevelData

variable {E : Type} [Field E] [NumberField E] {N p : ℕ}

set_option maxHeartbeats 800000 in
theorem main_holds [Fact p.Prime] (b : ℕ) (hb : 0 < b) (Kt : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w)))
    (hKt : ArithmeticGroupCohomology.IsLev Kt) (Np T₁ J Jm : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) (t : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    (hNp : ∀ g, g ∈ Np ↔ ∀ w : Pl E,
      ((p : 𝓞 E) ∈ w.asIdeal → (ArithmeticGroupCohomology.localComponentGL w g).val.BlockTriangular id ∧ ∀ j, (ArithmeticGroupCohomology.localComponentGL w g).val j j = 1) ∧
      ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g = 1))
    (hT : ∀ g, g ∈ T₁ ↔ ∀ w : Pl E, ((p : 𝓞 E) ∈ w.asIdeal → (ArithmeticGroupCohomology.localComponentGL w g).val.IsDiag ∧
        ∀ j, ∃ y ∈ w.adicCompletionIntegers E, (ArithmeticGroupCohomology.localComponentGL w g).val j j = 1 + (p : Fv E w) ^ b * y) ∧
      ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g ∈ Kt w))
    (hJ : ∀ g, g ∈ J ↔ ∀ w : Pl E, ((p : 𝓞 E) ∈ w.asIdeal → IsCongruentOneModPrimePower p b w (ArithmeticGroupCohomology.localComponentGL w g).val) ∧
      ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g ∈ Kt w))
    (hJm : ∀ g, g ∈ Jm ↔ ∀ w : Pl E, ((p : 𝓞 E) ∈ w.asIdeal →
        (∀ i j : Fin N, i < j → (ArithmeticGroupCohomology.localComponentGL w g).val i j = 0) ∧ (∀ j, (ArithmeticGroupCohomology.localComponentGL w g).val j j = 1) ∧
        IsCongruentOneModPrimePower p b w (ArithmeticGroupCohomology.localComponentGL w g).val) ∧ ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g = 1))
    (ht : ∀ w : Pl E, ((p : 𝓞 E) ∈ w.asIdeal →
        (ArithmeticGroupCohomology.localComponentGL w t).val = diagonal (fun j : Fin N => (p : Fv E w) ^ ((j : ℕ) + 1))) ∧
      ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w t = 1)) :
    T₁ ≤ J ∧ Jm ≤ J ∧ SchwartzLifting.IwahoriGroupHypotheses Np J Jm T₁ t := by
  classical
  have hTJ : T₁ ≤ J := fun g hg => (hJ g).2 fun w => ⟨fun h i j => by
    obtain ⟨hd, he⟩ := ((hT g).1 hg w).1 h
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨y, hy, e⟩ := he i
      exact ⟨y, hy, by simpa using e⟩
    · exact ⟨0, zero_mem _, by simpa [hij] using hd hij⟩, ((hT g).1 hg w).2⟩
  have hmJ : Jm ≤ J := fun g hg => (hJ g).2 fun w =>
    ⟨fun h => (((hJm g).1 hg w).1 h).2.2, fun h => by rw [((hJm g).1 hg w).2 h]; exact one_mem _⟩
  obtain ⟨hcJ, hoJ⟩ := J_compact_open hb hKt J hJ
  obtain ⟨x, hx, hxp⟩ := exists_small (E := E) (p := p)
  have e1 : ∀ (l : ℕ), ∀ c ∈ Np, ((MulAut.conj ((t ^ l)⁻¹)).toMonoidHom c).val = scale₃ (x ^ l) c.val := fun l c hc => by
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    exact conj_global_up x hxp t c ht ((hNp c).1 hc) l
  have e2 : ∀ (l : ℕ), ∀ c ∈ Jm, ((MulAut.conj (t ^ l)).toMonoidHom c).val = scale₃ (x ^ l) c.val := fun l c hc => by
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact conj_global_low x hxp t c ht
      (fun w => ⟨fun h => ⟨(((hJm c).1 hc w).1 h).1, (((hJm c).1 hc w).1 h).2.1⟩, ((hJm c).1 hc w).2⟩) l
  refine ⟨hTJ, hmJ, ?_, hcJ, hoJ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (Np : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) = {g | ∀ w : Pl E, _} from Set.ext hNp]
    exact isClosed_unipotentAtP
  · intro g hg
    have hloc := fun w : Pl E => fun h : (p : 𝓞 E) ∈ w.asIdeal =>
      (exists_ldu_of_congruent_one hb h (((hJ g).1 hg w).1 h)).2
    choose L D U eg l0 l1 lI dd dI u0 u1 uI using hloc
    obtain ⟨a, a1, a2⟩ := glue (finite_above (E := E) (p := p)).toFinset
      (fun w => if h : (p : 𝓞 E) ∈ w.asIdeal then L w h else 1)
    obtain ⟨n, n1, n2⟩ := glue (finite_above (E := E) (p := p)).toFinset
      (fun w => if h : (p : 𝓞 E) ∈ w.asIdeal then U w h else 1)
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at a1 a2 n1 n2
    refine ⟨a, (hJm a).2 fun w => ⟨fun h => ?_, a2 w⟩, a⁻¹ * g * n⁻¹, (hT _).2 fun w => ⟨fun h => ?_, fun h => ?_⟩,
      n, ⟨(hJ n).2 fun w => ⟨fun h => ?_, fun h => ?_⟩, (hNp n).2 fun w => ⟨fun h => ?_, n2 w⟩⟩, by group⟩
    · rw [a1 w h, dif_pos h]; exact ⟨l0 w h, l1 w h, lI w h⟩
    · have e : ArithmeticGroupCohomology.localComponentGL w (a⁻¹ * g * n⁻¹) = D w h := by
        rw [map_mul, map_mul, map_inv, map_inv, a1 w h, n1 w h, dif_pos h, dif_pos h, eg w h]; group
      rw [e]
      exact ⟨dd w h, fun j => (dI w h).entry j⟩
    · rw [map_mul, map_mul, map_inv, map_inv, a2 w h, n2 w h, inv_one, one_mul, mul_one]
      exact ((hJ g).1 hg w).2 h
    · rw [n1 w h, dif_pos h]; exact uI w h
    · rw [n2 w h]; exact one_mem _
    · rw [n1 w h, dif_pos h]; exact ⟨u0 w h, u1 w h⟩
  · intro n
    rw [hNp, hNp]
    refine forall_congr' fun w => and_congr (imp_congr_right fun h => ?_) (imp_congr_right fun h => ?_)
    · simp only [map_mul, map_inv]
      exact (conj_diag _ _ _ ((ht w).1 h)).symm
    · simp [(ht w).2 h]
  · intro a ha n hn
    refine (hNp _).2 fun w => ⟨fun h => ?_, fun h => ?_⟩
    · simp only [map_mul, map_inv]
      exact (conj_diag _ _ _ (((hT a).1 ha w).1 h).1.diagonal_diag.symm).2 (((hNp n).1 hn w).1 h)
    · simp [((hNp n).1 hn w).2 h]
  · intro a ha
    refine gl_ext fun w => ?_
    by_cases h : (p : 𝓞 E) ∈ w.asIdeal
    · refine Units.ext ?_
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, (ht w).1 h,
        ← (((hT a).1 ha w).1 h).1.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
      simp only [mul_comm]
    · simp [(ht w).2 h]
  · intro U hU
    filter_upwards [contract x hx (fun l => (MulAut.conj (t ^ l)).toMonoidHom) Jm e2 _ hcJ U hU] with l hl y hy
    have h := hl y (hmJ hy) hy
    rwa [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h
  · intro C hC hCc U hU
    filter_upwards [contract x hx (fun l => (MulAut.conj ((t ^ l)⁻¹)).toMonoidHom) Np e1 C hCc U hU] with l hl y hy
    have h := hl y hy (hC hy)
    rwa [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at h

end ArtinAllFieldsLemmas.TriangularLevelData

theorem ArtinAllFieldsProofs.P3_11.p2DataH_holds : ArtinAllFieldsProofs.P3_11.P2DataH := by
  unfold ArtinAllFieldsProofs.P3_11.P2DataH
  intro E _ N _ p b _ hb Kt hKt Np T₁ J Jm t hNp hT hJ hJm ht
  exact ArtinAllFieldsLemmas.TriangularLevelData.main_holds b hb Kt hKt Np T₁ J Jm t hNp hT hJ hJm ht
