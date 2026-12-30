import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.Functoriality.Statements.ArchimedeanParameters.GaloisRepresentations
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix
open scoped Classical Quaternion
noncomputable section
namespace ArtinGaloisProofs.StrongArtinFromAutomorphy
open ArchimedeanWeilGroup

theorem W_comp {F K : Type} [Field F] [Field K] (σ : K ≃+* F) (τ : F →+* ℂ) : ArchimedeanLanglandsParameter.W (τ.comp σ.toRingHom) = ArchimedeanLanglandsParameter.W τ := by
  unfold ArchimedeanLanglandsParameter.W
  congr 2
  ext x
  constructor
  · rintro ⟨a, ha⟩; exact ⟨σ a, ha⟩
  · rintro ⟨b, hb⟩; exact ⟨σ.symm b, by simpa using hb⟩

theorem root_sign {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : A * A = 1) {z : ℂ} (hz : z ∈ A.charpoly.roots) :
    z = 1 ∨ z = -1 := by
  have hr := (Polynomial.mem_roots'.1 hz).2
  have hn : Nonempty (Fin n) := by
    by_contra e
    rw [not_nonempty_iff] at e
    simp [Matrix.charpoly] at hz
  have h2 := spectrum.pow_mem_pow A 2 (Matrix.mem_spectrum_iff_isRoot_charpoly.2 hr)
  rw [pow_two A, h, spectrum.one_eq] at h2
  exact sq_eq_one_iff.1 h2

theorem sum_split {ι α : Type} [Fintype ι] {f : ι → Multiset α} {s : Multiset α} (h : s = ∑ i, f i)
    (hc : Multiset.card s = Fintype.card ι) (h1 : ∀ i, Multiset.card (f i) ≤ 1) (i : ι) :
    ∃ x ∈ s, f i = {x} := by
  have e : ∑ i, Multiset.card (f i) = ∑ _i : ι, 1 := by
    rw [← Multiset.card_sum, ← h]
    simpa using hc
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.1 ((Finset.sum_eq_sum_iff_of_le fun i _ => h1 i).1 e i (Finset.mem_univ i))
  refine ⟨x, ?_, hx⟩
  have : f i ≤ s := h ▸ Finset.single_le_sum (fun j _ => Multiset.zero_le (f j)) (Finset.mem_univ i)
  exact Multiset.mem_of_le this (by simp [hx])

variable {k : Type} [Field k] {t : k →+* ℂ} {n : ℕ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W t) (Fin n → ℂ)}

theorem triv_C {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {l : Fin n → ℤ} {u : Fin n → ℂ} (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis a b l u)
    (hl : ∀ i, l i = 0) (hu : ∀ i, u i = 0) (x : ArchimedeanLanglandsParameter.W t) (hx : InC x.1) : a x = 1 := by
  obtain ⟨z, e⟩ := (WeilGroupStructure.inC_iff_exists_eq_coe _).1 hx
  refine b.ext fun i => ?_
  rw [h.1 x z i e, hl, hu, GaloisRepInfinitePlaces.complexCharacter_zero_zero, one_smul, Module.End.one_apply]

theorem trace_complex_parameter (h : ArtinGalois.Par.HasComplexParameter₂ a (Multiset.replicate n ((0 : ℤ), (0 : ℂ)))) (x : ArchimedeanLanglandsParameter.W t) (hx : InC x.1) :
    LinearMap.trace ℂ _ (a x) = n := by
  obtain ⟨b, l, u, hW, hP⟩ := h
  have hp : ∀ i, l i = 0 ∧ u i = 0 := fun i => by
    obtain ⟨y, hy, e⟩ := sum_split (f := fun i => ({(l i, u i)} : Multiset (ℤ × ℂ))) hP (by simp) (fun i => by simp) i
    obtain rfl := Multiset.singleton_inj.1 e
    simpa [Prod.ext_iff] using Multiset.eq_of_mem_replicate hy
  rw [triv_C hW (fun i => (hp i).1) (fun i => (hp i).2) x hx]
  simp

theorem trace_real_parameter (A : Matrix (Fin n) (Fin n) ℂ) (hA : A * A = 1)
    (h : ArtinGalois.Par.HasRealParameter₂ a (A.charpoly.roots.map fun z => ((Sum.inl (decide (z = -1), (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ)))) (x : ArchimedeanLanglandsParameter.W t) :
    (InC x.1 → LinearMap.trace ℂ _ (a x) = n) ∧ (InJ x.1 → LinearMap.trace ℂ _ (a x) = A.trace) := by
  obtain ⟨b, l, u, e, j, hj, hW, hs, hP⟩ := h
  have hp : ∀ i, l i = 0 ∧ u i = 0 := fun i => by
    obtain ⟨y, hy, he⟩ := sum_split hP
      (by rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim])
      (fun i => by split_ifs <;> simp) i
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
    split_ifs at he with h1 h2
    · simp at he
    · simp only [Multiset.singleton_inj, Prod.ext_iff, Sum.inl.injEq] at he
      exact ⟨h2, Complex.ext he.2 he.1.2⟩
    · simp at he
  have hC : ∀ x : ArchimedeanLanglandsParameter.W t, InC x.1 → a x = 1 := triv_C hW (fun i => (hp i).1) (fun i => (hp i).2)
  refine ⟨fun hx => by rw [hC x hx]; simp, fun hx => ?_⟩
  have hju : j.1 = WeilGroupStructure.quatJUnit := Units.ext hj
  obtain ⟨z, hz⟩ := WeilGroupStructure.exists_eq_mul_quatJUnit_of_inJ hx
  have hx' : x = WeilGroupStructure.toW t z * j := Subtype.ext (by rw [hz, ← hju]; rfl)
  rw [hx', map_mul, hC _ (WeilGroupStructure.inC_complexUnitToQuat z), one_mul, WeightVectorBasis.trace_eq b]
  have hsum : ∀ i, b.repr (a j (b i)) i = (-1 : ℂ) ^ e i := fun i => by rw [hs i (hp i).1]; simp
  rw [Finset.sum_congr rfl fun i _ => hsum i, Matrix.trace_eq_sum_roots_charpoly]
  let g : SymmetricPowerDeduction.RI × ℝ → ℂ := fun p => Sum.elim (fun q => if q.1 then -1 else 1) (fun _ => 0) p.1
  have e1 : A.charpoly.roots.map (fun z => g (Sum.inl (decide (z = -1), (0 : ℝ)), (0 : ℝ))) = A.charpoly.roots := by
    conv_rhs => rw [← Multiset.map_id A.charpoly.roots]
    refine Multiset.map_congr rfl fun z hz => ?_
    rcases root_sign hA hz with rfl | rfl <;> norm_num [g]
  have e2 := congrArg (fun s => (Multiset.map g s).sum) hP
  simp only [Multiset.map_map, Function.comp_def] at e2
  rw [← e1, e2]
  rw [← Multiset.coe_mapAddMonoidHom, map_sum, ← Multiset.coe_sumAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [(hp i).1, (hp i).2, Multiset.coe_mapAddMonoidHom, Multiset.coe_sumAddMonoidHom]
  rcases Nat.even_or_odd (e i) with he | he
  · simp [g, he.neg_one_pow, Nat.not_odd_iff_even.2 he]
  · simp [g, he.neg_one_pow, he]

end ArtinGaloisProofs.StrongArtinFromAutomorphy
end
