import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas
import Gln.GaussianModel.Foundations.Motives.ArtinInduction.Characters
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.UnitaryRepresentations

open Matrix Function MeasureTheory ComplexConjugate
open ModelCorollaries.Statement (Rep)
open GaussianFoundations GaussianFoundations.Zeros GaussianFoundations.Flow
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.CharP

section
variable {Z : Flow} {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem card_fiber (ρ : κ → URep Z) (h : ∀ k, (ρ k).Irreducible) {χ : Z → ℂ} (m : χ ∈ Irr Z) :
    ∫ g, (∑ k, (ρ k).char) g * conj (χ g) ∂haar Z = Fintype.card {k // (ρ k).char = χ} := by
  have := Irr.continuous m
  simp only [Finset.sum_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop)]
  simp [fun k => Irr.orthonormal (χ := (ρ k).char) ⟨_, h k, rfl⟩ m, Fintype.card_subtype]

theorem exists_equiv (ρ : κ → URep Z) (ρ' : κ' → URep Z) (h : ∀ k, (ρ k).Irreducible) (h' : ∀ k, (ρ' k).Irreducible)
    (e : ∑ k, (ρ k).char = ∑ k, (ρ' k).char) : ∃ a : κ ≃ κ', ∀ k, (ρ k).char = (ρ' (a k)).char := by
  have (χ : Z → ℂ) : Fintype.card {k // (ρ k).char = χ} = Fintype.card {k // (ρ' k).char = χ} := by
    by_cases m : χ ∈ Irr Z
    · have := card_fiber ρ h m
      rw [e, card_fiber ρ' h' m] at this
      exact_mod_cast this.symm
    · exact (Fintype.card_eq_zero_iff.2 ⟨fun ⟨k, q⟩ => m ⟨_, h k, q⟩⟩).trans (Fintype.card_eq_zero_iff.2 ⟨fun ⟨k, q⟩ => m ⟨_, h' k, q⟩⟩).symm
  exact ⟨Equiv.ofFiberEquiv fun χ => Fintype.equivOfCardEq (this χ), fun k => (Equiv.ofFiberEquiv_map (fun χ => Fintype.equivOfCardEq (this χ)) k).symm⟩

open scoped ComplexOrder in
theorem orth {ι : Type} [Fintype ι] [DecidableEq ι] {n : κ → Type} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)] (V : ∀ k, Matrix ι (n k) ℂ)
    (u : ∀ k, (V k)ᴴ * V k = 1) (s : ∑ k, V k * (V k)ᴴ = 1) {k l : κ} (ne : k ≠ l) : (V k)ᴴ * V l = 0 := by
  have e : ∑ k, (((V k)ᴴ * V l)ᴴ * ((V k)ᴴ * V l)).trace = ((V l)ᴴ * V l).trace := by
    have := congr(((V l)ᴴ * $s * V l).trace)
    simpa [Matrix.mul_sum, Matrix.sum_mul, trace_sum, Matrix.mul_assoc] using this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), u, conjTranspose_one, Matrix.one_mul, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => (posSemidef_conjTranspose_mul_self _).trace_nonneg] at e
  exact trace_conjTranspose_mul_self_eq_zero_iff.1 (e k (by simpa))

theorem exists_mat (σ σ' : URep Z) (e : σ.char = σ'.char) : ∃ B : Matrix σ.ι σ'.ι ℂ, ∀ z, σ.hom z = B * σ'.hom z * Bᴴ := by
  obtain ⟨κ, _, ρ, V, h, s⟩ := σ.decompose
  obtain ⟨κ', _, ρ', V', h', s'⟩ := σ'.decompose
  have c : σ.char = ∑ k, (ρ k).char := by ext z; simp [URep.char, s, trace_mul_cycle (V _), (h _).2]
  have c' : σ'.char = ∑ k, (ρ' k).char := by ext z; simp [URep.char, s', trace_mul_cycle (V' _), (h' _).2]
  obtain ⟨a, ha⟩ := exists_equiv ρ' ρ (fun k => (h' k).1) (fun k => (h k).1) (by rw [← c, ← c', e])
  choose U _ hU using fun k => (h (a k)).1.exists_unitary (h' k).1 (ha k).symm
  have one : ∑ k, V' k * (V' k)ᴴ = 1 := by simpa using (s' 1).symm
  have key (l) : (∑ k, V (a k) * U k * (V' k)ᴴ) * V' l = V (a l) * U l := by
    rw [Matrix.sum_mul, Finset.sum_eq_single l (fun k _ n => by rw [Matrix.mul_assoc, orth V' (fun k => (h' k).2) one n, Matrix.mul_zero]) (by simp),
      Matrix.mul_assoc, (h' l).2, Matrix.mul_one]
  refine ⟨∑ k, V (a k) * U k * (V' k)ᴴ, fun z => ?_⟩
  generalize ∑ k, V (a k) * U k * (V' k)ᴴ = B at key
  rw [s, s', ← a.sum_comp, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  trans (B * V' l) * (ρ' l).hom z * (B * V' l)ᴴ
  · rw [key, hU]; simp only [conjTranspose_mul, Matrix.mul_assoc]
  · simp only [conjTranspose_mul, Matrix.mul_assoc]
end

variable {G : Cpt} {d e : ℕ}

abbrev up (ρ : Rep G d) : URep (prod G) :=
  ⟨Fin d, (mats ρ).comp (snd G).toMonoidHom, (continuous_mats ρ).comp (snd G).continuous, fun z => (star_mats ρ (snd G z)).symm, fun _ => (mats ρ).map_one⟩
def dn (σ : URep (prod G)) : Rep G σ.dim :=
  mkRep (Fintype.equivFin σ.ι) (σ.hom.comp (inr G).toMonoidHom) (σ.continuous.comp (inr G).continuous) fun g => (σ.unitary _).symm.trans (by simp)
theorem up_char (ρ : Rep G d) : (up ρ).char = tr ρ ∘ snd G := rfl
theorem tr_dn (σ : URep (prod G)) : tr (dn σ) = σ.char ∘ inr G := funext (tr_mkRep _ _ _ _)
theorem up_irr {ρ : Rep G d} (h : IrrOn Set.univ ρ) : (up ρ).Irreducible := ⟨⟨⟨0, h.1⟩⟩, fun M c => h.2 M fun g _ => c (inr G g)⟩
theorem dn_irr {σ : URep (prod G)} (h : σ.Irreducible) : IrrOn Set.univ (dn σ) := ⟨h.dim_pos, fun M c => by
  obtain ⟨M, rfl⟩ := (reindexAlgEquiv ℂ ℂ (Fintype.equivFin σ.ι)).surjective M
  obtain ⟨a, rfl⟩ := h.2 M fun z => by
    rw [← real_mul_inr z, map_mul, σ.real, one_mul]
    exact Commute.of_map (f := reindexAlgEquiv ℂ ℂ (Fintype.equivFin σ.ι)) (AlgEquiv.injective _) (c (snd G z) trivial)
  exact ⟨a, by rw [map_smul, map_one]⟩⟩

theorem orthonormal [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {ρ : Rep G d} {σ : Rep G e}
    (h : IrrOn Set.univ ρ) (k : IrrOn Set.univ σ) : ∫ g, tr ρ g * conj (tr σ g) ∂μ = if tr ρ = tr σ then 1 else 0 := by
  let e : G →* (prod G).ker := (inr G).toMonoidHom.codRestrict _ pos_inr
  have c : Continuous e := (inr G).continuous.subtype_mk _
  have inv (z : (prod G).ker) : e (snd G z) = z := Subtype.ext (prod_ext z.2.symm rfl)
  refine ((e.measurePreserving (μ := μ) (ν := haar _) c (fun z => ⟨_, inv z⟩) (by simp)).integral_comp
      (c.isClosedEmbedding fun a b h => congr(snd G $h)).measurableEmbedding fun z => (up ρ).char z * conj ((up σ).char z)).trans ?_
  rw [(up_irr h).integral_char (up_irr k)]; congr 1
  exact propext ⟨fun q => funext fun g => congrFun q (inr G g), fun q => by rw [up_char, up_char, q]⟩

theorem isCh_finset_sum {κ : Type} (s : Finset κ) {f : κ → G → ℂ} (h : ∀ k ∈ s, IsUnitaryRepCharacter (f k)) : IsUnitaryRepCharacter (∑ k ∈ s, f k) :=
  Finset.sum_induction _ IsUnitaryRepCharacter (fun _ _ => IsUnitaryRepCharacter.add) isUnitaryCharacter_zero h

theorem sum_irr {f : G → ℂ} (h : IsUnitaryRepCharacter f) : ∃ (κ : Type) (_ : Fintype κ) (n : κ → ℕ) (σ : ∀ k, Rep G (n k)), (∀ k, IrrOn Set.univ (σ k)) ∧ f = ∑ k, tr (σ k) := by
  obtain ⟨d, ρ, rfl⟩ := h
  obtain ⟨κ, _, σ, h, e⟩ := (up ρ).char_eq_sum
  exact ⟨κ, inferInstance, _, fun k => dn (σ k), fun k => dn_irr (h k), funext fun g => by simpa [tr_dn, up_char] using congrFun e (inr G g)⟩

theorem conj_of_tr (ρ ρ' : Rep G d) (h : tr ρ = tr ρ') : ∃ B, ∀ g, ρ' g = B * ρ g * B⁻¹ := by
  obtain ⟨B, k⟩ := exists_mat (up ρ') (up ρ) (by rw [up_char, up_char, h])
  exact ⟨⟨B, mem_unitaryGroup_iff.2 (by simpa [star_eq_conjTranspose] using (k 1).symm)⟩, fun g => Subtype.ext (k (inr G g))⟩

theorem irr_of_tr {ρ : Rep G d} {σ : Rep G e} (k : IrrOn Set.univ σ) (h : tr ρ = tr σ) : IrrOn Set.univ ρ := by
  obtain rfl : d = e := by simpa [tr_one] using congrFun h 1
  obtain ⟨B, q⟩ := conj_of_tr ρ σ h
  have b : B⁻¹.1 * B.1 = 1 := B.2.1
  refine ⟨k.1, fun M c => (k.2 (B.1 * M * B⁻¹.1) fun g _ => ?_).imp fun a r => ?_⟩
  · rw [q]
    show B.1 * M * B⁻¹.1 * (B.1 * (ρ g).1 * B⁻¹.1) = B.1 * (ρ g).1 * B⁻¹.1 * (B.1 * M * B⁻¹.1)
    simp only [mul_assoc, ← mul_assoc B⁻¹.1, b, one_mul]
    rw [← mul_assoc M, (c g trivial).eq, mul_assoc]
  · simpa only [mul_assoc, ← mul_assoc B⁻¹.1, b, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] using congr(B⁻¹.1 * $r * B.1)

theorem tr_ne_zero (ρ : Rep G d) (h : 0 < d) : tr ρ ≠ 0 := fun e => h.ne' (by simpa [tr_one] using congrFun e 1)

theorem irr_iff (ρ : Rep G d) : IrrOn Set.univ ρ ↔ 0 < d ∧ ∀ f f', IsUnitaryRepCharacter f → IsUnitaryRepCharacter f' → tr ρ = f + f' → f = 0 ∨ f' = 0 := by
  refine ⟨fun h => ⟨h.1, fun f f' c c' e => ?_⟩, fun ⟨p, h⟩ => ?_⟩
  · obtain ⟨κ, _, n, σ, i, rfl⟩ := sum_irr c
    obtain ⟨κ', _, n', σ', i', rfl⟩ := sum_irr c'
    obtain ⟨a, -⟩ := exists_equiv (fun _ : Unit => up ρ) (Sum.elim (fun k => up (σ k)) fun k => up (σ' k)) (fun _ => up_irr h)
      (by rintro (k | k); exacts [up_irr (i k), up_irr (i' k)]) (by ext z; simp [up_char, e])
    rcases isEmpty_or_nonempty κ with _ | ⟨⟨k⟩⟩
    · simp
    rcases isEmpty_or_nonempty κ' with _ | ⟨⟨k'⟩⟩
    · simp
    cases a.symm.injective (Subsingleton.elim (a.symm (.inl k)) (a.symm (.inr k')))
  · obtain ⟨κ, _, n, σ, i, e⟩ := sum_irr (isCh_tr_rep ρ)
    rcases isEmpty_or_nonempty κ with _ | ⟨⟨k⟩⟩
    · exact absurd (by simpa using e) (tr_ne_zero ρ p)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at e
    rcases h _ _ (isCh_tr_rep _) (isCh_finset_sum _ fun _ _ => isCh_tr_rep _) e with q | q
    · exact absurd q (tr_ne_zero _ (i k).1)
    · exact irr_of_tr (i k) (by rw [e, q, add_zero])

end CharP
open _root_.GeneralLinearForms.Unique.CharP

theorem s_char : St_char := fun G => by
  refine ⟨fun f => ⟨fun h => ?_, fun h => ?_⟩, fun _ => irr_iff, fun g h k => ?_, fun _ => conj_of_tr⟩
  · obtain ⟨κ, _, n, σ, i, rfl⟩ := sum_irr h
    exact sum_mem fun k _ => AddSubmonoid.subset_closure ⟨_, _, i k, rfl⟩
  · exact AddSubmonoid.closure_induction (fun _ ⟨d, ρ, _, e⟩ => ⟨d, ρ, e⟩) isUnitaryCharacter_zero (fun _ _ _ _ => IsUnitaryRepCharacter.add) h
  · exact (snd G).toMonoidHom.map_isConj (FiniteCoverTheory.Completion.isConj_of_char (a := inr G g) (b := inr G h) rfl fun σ => by
      simpa [tr_dn] using k _ (isCh_tr_rep (dn σ)))

end GeneralLinearForms.Unique
