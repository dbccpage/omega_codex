import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.InductionInGroup
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.BrauerInductionTensorProduct
open HE HR
open InductionInGroup
variable {G R : Type} [Group G] [CommRing R] {d d' : ℕ} {l : ℕ} [Fact l.Prime]
theorem isMultiplicativeOn_rankOne_iff {H : Subgroup G} {μ : G → R} : IsMultiplicativeOn₄ H (o1 μ) ↔ μ 1 = 1 ∧ ∀ g ∈ H, ∀ h ∈ H, μ (g * h) = μ g * μ h := by
  have e : ∀ A B : Matrix (Fin 1) (Fin 1) R, A = B ↔ A 0 0 = B 0 0 := fun A B =>
    ⟨fun h => h ▸ rfl, fun h => by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h]⟩
  simp only [IsMultiplicativeOn₄, e, o1, Matrix.mul_apply, Fin.sum_univ_one]
  rfl
theorem o1_one {μ : G → R} {g : G} : o1 μ g = 1 ↔ μ g = 1 :=
  ⟨fun h => congrFun (congrFun h 0) 0, fun h => by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact h⟩
theorem isMultiplicativeOn_of_le {H H' : Subgroup G} {f : MatrixValuedFunction G R d} (h : IsMultiplicativeOn₄ H f) (hl : H' ≤ H) : IsMultiplicativeOn₄ H' f :=
  ⟨h.1, fun g hg k hk => h.2 g (hl hg) k (hl hk)⟩
theorem hm_sc_algebraMap {H : Subgroup G} {f : MatrixValuedFunction G R d} {O : Type} [CommRing O] [Algebra O R] {μ : G → O} (hμ : IsMultiplicativeOn₄ H (o1 μ)) (h : IsMultiplicativeOn₄ H f) :
    IsMultiplicativeOn₄ H (sc (fun g => algebraMap O R (μ g)) f) := by
  rw [isMultiplicativeOn_rankOne_iff] at hμ
  refine ⟨by simp [sc, hμ.1, h.1], fun g hg k hk => ?_⟩
  simp only [sc]
  rw [hμ.2 g hg k hk, h.2 g hg k hk, map_mul, smul_mul_smul_comm]
def tn {H : Subgroup G} {f : MatrixValuedFunction G R d} {W : MatrixValuedFunction G R d'} (hf : IsMultiplicativeOn₄ H f) (hW : IsMultiplicativeOn₄ H W) : H →* Matrix (Fin d × Fin d') (Fin d × Fin d') R where
  toFun g := f g ⊗ₖ W g
  map_one' := by simp [hf.1, hW.1]
  map_mul' a b := by rw [Subgroup.coe_mul, hf.2 _ a.2 _ b.2, hW.2 _ a.2 _ b.2, Matrix.mul_kronecker_mul]
theorem k2_comm (f : MatrixValuedFunction G R d) (W : MatrixValuedFunction G R d') : k2 f W = k2 W f := by
  funext g
  rw [k2, k2, ← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, ← Matrix.charpoly_reindex (Equiv.prodComm _ _)]
  congr 2; ext i j; simp [mul_comm]
theorem k2_o1 (f : MatrixValuedFunction G R d) (c : G → R) : k2 f (o1 c) = k1 (sc c f) := by
  funext g
  rw [k2, k1, ← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, ← Matrix.charpoly_reindex (Equiv.prodUnique _ _)]
  congr 2; ext i j; simp [mul_comm, o1, sc]
theorem k2_sc (f : MatrixValuedFunction G R d) (W : MatrixValuedFunction G R d') (c : G → R) : k2 (sc c f) W = k2 f (sc c W) := by
  funext g; simp only [k2, sc, Matrix.smul_kronecker, Matrix.kronecker_smul]
theorem det_kronecker_inducedFactor {O : Type} [CommRing O] [Algebra O R] {H : Subgroup G} (H' : Subgroup G) [H'.FiniteIndex] {f : MatrixValuedFunction G R d} {W : MatrixValuedFunction G R d'}
    (hf : IsMultiplicativeOn₄ H f) (hW : IsMultiplicativeOn₄ H W) (μ : G → O) (g : H) :
    DetOfPolynomialAtMatrix O (f g ⊗ₖ W g) (ik H' H (k1 (o1 μ)) g) = ik H' H (k2 (sc (fun g => algebraMap O R (μ g)) f) W) g := by
  refine (detOfPolynomialAtMatrix_inducedFactor (H'.subgroupOf H) (tn hf hW) (fun h : H => μ h) g).trans ?_
  rw [ik_eq_ig_subgroupOf]; congr 1; funext x
  simp only [k2, sc, Matrix.smul_kronecker]; rfl
theorem th_lin {O : Type} [CommRing O] [Algebra O R] (f : MatrixValuedFunction G R d) (W : MatrixValuedFunction G R d') (μ : G → O) (g : G) :
    DetOfPolynomialAtMatrix O (f g ⊗ₖ W g) (1 - C (μ g) * X) = k2 (sc (fun g => algebraMap O R (μ g)) f) W g := by
  have := th_ap (f g ⊗ₖ W g) (μ g) 1
  rw [pow_one, pow_one, expand_one] at this
  rw [this]; simp only [k2, sc, Matrix.smul_kronecker]
def IsNilpotentSubquotient (N H : Subgroup G) : Prop := ∃ (Q : Type) (_ : Group Q) (π : H →* Q), Group.IsNilpotent Q ∧ π.ker = N.subgroupOf H
theorem IsNilpotentSubquotient.le {N H H' : Subgroup G} (h : IsNilpotentSubquotient N H) (hl : H' ≤ H) : IsNilpotentSubquotient N H' := by
  obtain ⟨Q, _, π, h1, h2⟩ := h
  refine ⟨Q, _, π.comp (Subgroup.inclusion hl), h1, ?_⟩
  rw [← MonoidHom.comap_ker, h2]; rfl
theorem IsNilpotentSubquotient.out {N H : Subgroup G} (h : IsNilpotentSubquotient N H) : ∃ _ : (N.subgroupOf H).Normal, Group.IsNilpotent (H ⧸ N.subgroupOf H) := by
  obtain ⟨Q, _, π, h1, h2⟩ := h
  rw [← h2]
  exact ⟨inferInstance, nilpotent_of_mulEquiv (QuotientGroup.quotientKerEquivRange π).symm⟩
theorem br (l : ℕ) [Fact l.Prime] (hB : B1) (N H : Subgroup G) [N.FiniteIndex] (hl : N ≤ H) [(N.subgroupOf H).Normal] :
    ∃ (n : ℕ) (Hs : Fin n → Subgroup G) (μ : Fin n → G → PadicAlgClosureIntegers₅ l) (A : Finset (Fin n)),
    (∀ i, N ≤ Hs i ∧ Hs i ≤ H ∧ IsNilpotentSubquotient N (Hs i) ∧ IsMultiplicativeOn₄ (Hs i) (o1 (μ i)) ∧ ∀ g ∈ N, μ i g = 1) ∧
    ∀ (R : Type) [CommRing R] [Algebra (PadicAlgClosureIntegers₅ l) R] d d' (f : MatrixValuedFunction G R d) (W : MatrixValuedFunction G R d'), IsMultiplicativeOn₄ H f → IsMultiplicativeOn₄ H W → ∀ g : H,
      ∏ i ∈ A, ik (Hs i) H (k2 (sc (fun g => algebraMap _ R (μ i g)) f) W) g =
      (∏ i ∈ Aᶜ, ik (Hs i) H (k2 (sc (fun g => algebraMap _ R (μ i g)) f) W) g) * k2 f W g := by
  obtain ⟨n, U, ν, A, h1, h2⟩ := hB l (H ⧸ N.subgroupOf H)
  let π₀ := QuotientGroup.mk' (N.subgroupOf H)
  let π : H →* (⊤ : Subgroup (H ⧸ N.subgroupOf H)) := π₀.codRestrict ⊤ fun _ => trivial
  let μ : Fin n → G → PadicAlgClosureIntegers₅ l := fun i g => if h : g ∈ H then ν i (π₀ ⟨g, h⟩) else 0
  have hμ : ∀ i (g : H), μ i g = ν i (π₀ g) := fun i g => dif_pos g.2
  have hN : ∀ g (h : g ∈ N), π₀ ⟨g, hl h⟩ = 1 := fun g h => (QuotientGroup.eq_one_iff _).2 h
  have hle : ∀ i, N ≤ ((U i).comap π₀).map H.subtype := fun i g h =>
    ⟨⟨g, hl h⟩, by show π₀ _ ∈ U i; rw [hN g h]; exact (U i).one_mem, rfl⟩
  refine ⟨n, fun i => ((U i).comap π₀).map H.subtype, μ, A, fun i => ⟨hle i, Subgroup.map_subtype_le _, ?_, ?_, fun g h => ?_⟩, ?_⟩
  · refine ⟨U i, _, (π₀.comp (Subgroup.inclusion (Subgroup.map_subtype_le _))).codRestrict (U i) ?_, (h1 i).1, ?_⟩
    · rintro ⟨_, g, hg, rfl⟩; exact hg
    · rw [MonoidHom.ker_codRestrict, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']; rfl
  · have := isMultiplicativeOn_rankOne_iff.1 (h1 i).2
    refine isMultiplicativeOn_rankOne_iff.2 ⟨(hμ i 1).trans this.1, ?_⟩
    rintro _ ⟨g, hg, rfl⟩ _ ⟨k, hk, rfl⟩
    exact (hμ i (g * k)).trans ((this.2 _ hg _ hk).trans (by rw [← hμ, ← hμ]; rfl))
  · rw [hμ i ⟨g, hl h⟩, hN g h, (isMultiplicativeOn_rankOne_iff.1 (h1 i).2).1]
  intro R _ _ d d' f W hf hW g
  have e : ∀ i, ik (((U i).comap π₀).map H.subtype) H (k1 (o1 (μ i))) g = ik (U i) ⊤ (k1 (o1 (ν i))) (π g) := by
    intro i
    have := isMultiplicativeOn_rankOne_iff.1 (h1 i).2
    rw [ik_eq_ig_subgroupOf, ik_eq_ig_subgroupOf, ← ig_comap π]
    · congr 1
      · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective H.subtype_injective]; rfl
      · funext x; rw [k1_o1, k1_o1, hμ]; rfl
    · rintro ⟨x, -⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
      exact ⟨x, rfl⟩
    · intro a ha b hb
      have ha : a.1 ∈ U i := ha
      have hb : b.1 ∈ U i := hb
      rw [k1_o1, k1_o1, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, this.2 _ ((U i).mul_mem hb ha) _ ((U i).inv_mem hb),
        this.2 _ hb _ ha, mul_right_comm (ν i b), ← this.2 _ hb _ ((U i).inv_mem hb), mul_inv_cancel, this.1, one_mul]
  have h3 := congrArg (DetOfPolynomialAtMatrix (PadicAlgClosureIntegers₅ l) (f g ⊗ₖ W g)) (h2 (π g))
  have h4 := th_lin f W (fun _ => (1 : PadicAlgClosureIntegers₅ l)) g
  have h5 : sc (fun _ : G => algebraMap (PadicAlgClosureIntegers₅ l) R 1) f = f := by funext x; simp [sc]
  rw [h5, C_1, one_mul] at h4
  have := fun i => Subgroup.finiteIndex_of_le (hle i)
  simp only [← e, map_mul, map_prod, h4, det_kronecker_inducedFactor _ hf hW] at h3
  rw [h3, mul_comm]

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.BrauerInductionTensorProduct
