import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InvariantCharacters.BoundedKernel
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.FreeProLGroup
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.ConjugationAutomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Eigenvalues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
noncomputable section
open Classical Multiplicative
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusFixedCharacters
open B GaloisConjugationBicontinuous FoxDerivatives
theorem pl {G : Type} [Group G] (g : G) : placeElement₂ ⊤ g 1 = g := by
  have : sInf {e : ℕ | 1 ≤ e ∧ 1 * g ^ e * 1⁻¹ ∈ (⊤ : Subgroup G)} = 1 :=
    IsLeast.csInf_eq ⟨⟨le_rfl, trivial⟩, fun _ h => h.1⟩
  rw [placeElement₂, this]; simp
theorem chr {l : ℕ} (D : SdDatum l) (h : sdRes D) (v : Fin D.r → ZMod l) :
    ∃ ch : D.E →* Multiplicative (ZMod l), IsOpen (ch.ker : Set D.E) ∧ ∀ i, toAdd (ch (D.c i)) = v i := by
  let e : Option (Fin D.r) ↪ Option (Fin D.r) × D.E := ⟨fun o => (o, 1), fun _ _ h => congrArg Prod.fst h⟩
  have := (h 1 ⊤ isOpen_univ (Finset.univ.map e) ⟨fun x => ⟨e x.1, by simp, rfl, x.2, trivial, 1, one_mem _, show x.2 = x.2 * 1 * 1 by simp⟩, by
    simp only [Finset.mem_map]
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h
    exact congrArg e h.1⟩).2
  rw [pow_one] at this
  obtain ⟨ch, h1, h2⟩ := this (fun x => x.1.elim (-∑ i, v i) v) (by rw [Finset.sum_map, Fintype.sum_option]; exact neg_add_cancel _)
  refine ⟨ch.comp ((MonoidHom.id _).codRestrict _ fun _ => trivial), h1.preimage (continuous_id.subtype_mk _), fun i => ?_⟩
  have := h2 (e (some i)) (by simp)
  change sdEval ⊤ ch (placeElement₂ ⊤ (D.c i) 1) = v i at this
  rw [pl, sdEval, dif_pos (Subgroup.mem_top _)] at this
  exact this
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ} [Fact l.Prime]
theorem bas {S : Set (HPlace k L)} {x : HPlace k L} (hx : x ∈ S) (hT : twTowHyp k L A l (S \ {x})) (hS : twHypS S)
    (W : ↥(S \ {x}) → towerPlace k L A l S) (hW : ∀ V, (W V).1.comap (algebraMap L _) = V.1.1) :
    ∃ (c : ↥(S \ {x}) → towerGaloisGroup₂ k L A l S) (r : ℕ) (w : Fin r → towerGaloisGroup₂ k L A l S), FrI l ∅ (Sum.elim c w) ∧
      ∀ V, twStab (W V) = (Subgroup.zpowers (c V)).topologicalClosure := by
  have e1 : insert x (S \ {x}) = S := by simp [hx]
  have e2 : x ∉ S \ {x} := by simp
  generalize S \ {x} = S₀ at *
  subst e1
  have := hT.1
  have : Fintype S₀ := hT.2.2.2.2.2.2.2.1.fintype
  obtain ⟨z, hz⟩ := exists_compatible_primitive_roots (k := k) hT.2.2.2.2.2.1 hT.2.2.2.2.2.2.1
  obtain ⟨W0, hW0⟩ := exists_towerPlace_comap_eq (A := A) (l := l) (insert x S₀) x
  let e := Fintype.equivFin S₀
  obtain ⟨D, j, hr, -, -, -, -, -, h1, -, -, h2, -⟩ := twDatumC_final k L A l S₀ x hT e2 z hz W0 hW0 _ (fun i => W (e.symm i))
    (fun i => ⟨_, (e.symm i).2, hW _⟩) fun V hV => ⟨e ⟨V, hV⟩, by simp [hW], fun i hi => by
      rw [← e.symm_apply_eq]; exact Subtype.ext (Subtype.ext ((hW _).symm.trans hi))⟩
  obtain ⟨t1, t2, t3, t4, t5, -, t6, -⟩ := hT
  obtain ⟨hP, d, y, hy⟩ := TraceFormulaFiniteLevelParts.galoisGroupFreeProL_holds k L A l _ t1 t2 t3 t4 t5 t6 hS ⟨x, hx⟩
  have := isGalois_proLTower k L A l (insert x S₀)
  obtain ⟨r, w, hw⟩ := BoundedKernel.ext hP hy (fun V => j (D.c (Fin.cast hr.symm (e V)))) fun v => by
    obtain ⟨ch, c1, c2⟩ := chr D h2 fun i => v (e.symm (Fin.cast hr i))
    exact ⟨ch.comp j.symm.toMulEquiv.toMonoidHom, c1.preimage j.symm.continuous, fun V => (congrArg (fun a => toAdd (ch a)) (j.symm_apply_apply _)).trans (by simpa using c2 (Fin.cast hr.symm (e V)))⟩
  exact ⟨_, r, w, hw, fun V => by simpa using h1 (e V)⟩
theorem eig {S : Set (HPlace k L)} (hT : twTowHyp k L A l S) (hS : S.Nonempty) {Q : ℕ} {ph} (h : twFrob (l := l) (S := S) (A := A) Q ph) :
    ∃ e, ∀ c (ch : towerGaloisGroup₂ k L A l S →* Multiplicative (ZMod (l ^ c))), IsOpen (ch.ker : Set (towerGaloisGroup₂ k L A l S)) →
      (∀ g g', twIsConj ph g g' → ch g' = ch g) → ∀ g, (l : ZMod (l ^ c)) ^ e * toAdd (ch g) = 0 := by
  obtain ⟨σ, -, -, hσ⟩ := twistedFrobeniusConjBicontinuous_holds k L A l S Q ph h
  obtain ⟨e, he⟩ := character_coker_bound_of_kummer (towerKummerTheory_of_layerTowerEqTower twLayer) (unit_coker_bound_of_function_field frobenius_units_eigenvalue_holds layer_finite_places_over) k L A l S σ
    ⟨hT, Q, ph, h, 1, 1, le_rfl, by simpa using hσ⟩ ⊤ isOpen_univ (fun _ _ => trivial) fun _ _ => trivial
  obtain ⟨t1, t2, t3, t4, t5, t7, t6, t8⟩ := hT
  obtain ⟨hP, d, y, hy⟩ := TraceFormulaFiniteLevelParts.galoisGroupFreeProL_holds k L A l _ t1 t2 t3 t4 t5 t6 t8 hS
  refine ⟨e * d, fun c ch c1 c2 g => ?_⟩
  rw [pow_mul, ← Nat.cast_pow]
  refine BoundedKernel.eig t7.ne_zero hy σ c _ (fun ch c1 => ?_) ch c1 (fun g => c2 _ _ (hσ g)) g
  obtain ⟨u, u1, u2⟩ := he c (ch.comp (Subgroup.subtype _)) (c1.preimage continuous_subtype_val)
  exact ⟨u.comp ((MonoidHom.id _).codRestrict _ fun _ => trivial), u1.preimage (continuous_id.subtype_mk _), fun g => u2 ⟨g, trivial⟩⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusFixedCharacters
