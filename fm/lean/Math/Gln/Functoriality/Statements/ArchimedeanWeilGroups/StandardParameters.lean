import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
open NumberField Matrix Complex Representation
open scoped Quaternion Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.StandardParameterSorting
open ArchimedeanLanglandsParameter (W tw IsRealParameterOf IsComplexParameterOf IsOrderedWeightBasis)
open SymmetricPowerDeduction (RI)
open ArchimedeanWeilGroup.WeilGroupStructure
def cz (x : ℍˣ) : ℂ := ⟨x.val.re, x.val.imI⟩
theorem cz_unitC_eq (z : ℂˣ) : cz (complexUnitToQuat z) = z := by
  apply Complex.ext <;> simp [cz]
theorem complexPart_mul {x y : ℍˣ} (hx : InC x) (hy : InC y) : cz (x * y) = cz x * cz y := by
  obtain ⟨z, rfl, -⟩ := exists_eq_complexUnitToQuat_of_inC hx
  obtain ⟨w, rfl, -⟩ := exists_eq_complexUnitToQuat_of_inC hy
  rw [← map_mul, cz_unitC_eq, cz_unitC_eq, cz_unitC_eq]; simp
theorem cz_eq_of_val_eq_coe {x : ℍˣ} {z : ℂ} (h : x.val = z) : cz x = z := by
  apply Complex.ext <;> simp [cz, h]
theorem val_eq_coe_complexPart {x : ℍˣ} (h : InC x) : x.val = cz x := by
  obtain ⟨z, e⟩ := (inC_iff_exists_eq_coe x).1 h
  rw [cz_eq_of_val_eq_coe e, e]
theorem complexChar_map_mul (l : ℤ) (u z w : ℂ) : ArchimedeanLanglandsParameter.complexQuasiCharacter l u (z * w) = ArchimedeanLanglandsParameter.complexQuasiCharacter l u z * ArchimedeanLanglandsParameter.complexQuasiCharacter l u w := by
  unfold ArchimedeanLanglandsParameter.complexQuasiCharacter
  rw [norm_mul, ofReal_mul, mul_div_mul_comm, mul_zpow, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  ring
theorem chC_one (l : ℤ) (u : ℂ) : ArchimedeanLanglandsParameter.complexQuasiCharacter l u 1 = 1 := by
  simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]
theorem trace_diag {V : Type} [AddCommMonoid V] [Module ℂ V] {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V)
    (f : V →ₗ[ℂ] V) (c : ι → ℂ) (h : ∀ a, f (b a) = c a • b a) : LinearMap.trace ℂ V f = ∑ a, c a := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [LinearMap.toMatrix_apply, h]
theorem complexTrace_map_univ {n : ℕ} (a : Fin n → ℤ × ℂ) (x : ℍˣ) :
    trC (Finset.univ.val.map a) x = ∑ i, ArchimedeanLanglandsParameter.complexQuasiCharacter (a i).1 (a i).2 (cz x) := by
  simp only [trC, Multiset.map_map]
  rfl
variable {F : Type} [Field F] {τ : F →+* ℂ} {V : Type} [AddCommMonoid V] [Module ℂ V] {n : ℕ}
theorem trace_wt (ρ : Representation ℂ (W τ) V) (b : Module.Basis (Fin n) ℂ V) (a : Fin n → ℤ × ℂ)
    (h : ∀ (x : W τ) (z : ℂ) i, x.1.val = z → ρ x (b i) = ArchimedeanLanglandsParameter.complexQuasiCharacter (a i).1 (a i).2 z • b i) (x : W τ) (hx : InC x.1) :
    LinearMap.trace ℂ V (ρ x) = trC (Finset.univ.val.map a) x.1 := by
  rw [complexTrace_map_univ]
  exact trace_diag b _ _ fun i => h x _ i (val_eq_coe_complexPart hx)
theorem cls_diag (hτ : ¬ IsRealEmbedding τ) (ρ : Representation ℂ (W τ) V) (b : Module.Basis (Fin n) ℂ V) (a : Fin n → ℤ × ℂ)
    (h : ∀ (x : W τ) (z : ℂ) i, x.1.val = z → ρ x (b i) = ArchimedeanLanglandsParameter.complexQuasiCharacter (a i).1 (a i).2 z • b i) :
    Cls ρ (trC (Finset.univ.val.map a)) :=
  ⟨⟨Fin n, inferInstance, b, fun i => (a i).1, fun i => (a i).2, h⟩, fun x => trace_wt ρ b a h x (inC_of_not_isRealEmbedding hτ x)⟩
def diagonalComplexModel (hτ : ¬ IsRealEmbedding τ) (a : Fin n → ℤ × ℂ) : Representation ℂ (W τ) (Fin n → ℂ) where
  toFun x := Matrix.toLin' (diagonal fun i => ArchimedeanLanglandsParameter.complexQuasiCharacter (a i).1 (a i).2 (cz x.1))
  map_one' := by
    have e : cz (1 : ℍˣ) = 1 := cz_eq_of_val_eq_coe (z := 1) (by simp)
    simp [e, chC_one]
    rfl
  map_mul' x y := by
    have : cz ((x * y : W τ) : ℍˣ) = cz x.1 * cz y.1 := complexPart_mul (inC_of_not_isRealEmbedding hτ x) (inC_of_not_isRealEmbedding hτ y)
    rw [this, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, diagonal_mul_diagonal]
    simp only [complexChar_map_mul]
theorem mdl_basisFun_eq_chC_smul (hτ : ¬ IsRealEmbedding τ) (a : Fin n → ℤ × ℂ) (x : W τ) (z : ℂ) (i : Fin n) (h : x.1.val = z) :
    diagonalComplexModel hτ a x (Pi.basisFun ℂ (Fin n) i) = ArchimedeanLanglandsParameter.complexQuasiCharacter (a i).1 (a i).2 z • Pi.basisFun ℂ (Fin n) i := by
  have : diagonalComplexModel hτ a x = Matrix.toLin' (diagonal fun i => ArchimedeanLanglandsParameter.complexQuasiCharacter (a i).1 (a i).2 (cz x.1)) := rfl
  rw [this, cz_eq_of_val_eq_coe h]
  ext j
  simp only [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_diagonal, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs with q
  · rw [q]
  · simp
theorem realReciprocity_of_equiv {Γ : Subgroup ℍˣ} {V' : Type} [AddCommMonoid V'] [Module ℂ V'] {ρ : Representation ℂ Γ V}
    {ρ' : Representation ℂ Γ V'} (e : ρ.Equiv ρ') {R : Set (GL (Fin n) ℝ → ℂ) → Prop} (h : IsRealParameterOf R ρ) : IsRealParameterOf R ρ' := by
  have c (x : Γ) (v : V) : ρ' x (e.toLinearEquiv v) = e.toLinearEquiv (ρ x v) :=
    (LinearMap.congr_fun (e.isIntertwining' x) v).symm
  obtain ⟨b, l, u, ε, x, hx, ⟨hw, ha⟩, hh, hR⟩ := h
  refine ⟨b.map e.toLinearEquiv, l, u, ε, x, hx, ⟨fun y z i hy => ?_, ha⟩, fun i => ⟨fun q => ?_, fun q => ?_, (hh i).2.2⟩, hR⟩
  · simp only [Module.Basis.map_apply, c, hw y z i hy, map_smul]
  · simp only [Module.Basis.map_apply, c, (hh i).1 q, map_smul]
  · obtain ⟨i', h1, h2, h3⟩ := (hh i).2.1 q
    exact ⟨i', h1, by simp only [Module.Basis.map_apply, c, h2], h3⟩
theorem dim_pos (a : RI) : 0 < SymmetricPowerDeduction.RI.dim a := by
  cases a <;> simp [SymmetricPowerDeduction.RI.dim]
def consBlock (d : ℕ) (hd : 0 < d) (β : SymplecticTransfer.Blocks n) : SymplecticTransfer.Blocks (d + n) where
  r := β.r + 1
  blk := Fin.addCases (fun _ => 0) (fun y => (β.blk y).succ)
  mono := by
    intro x y
    induction x using Fin.addCases with
    | left x =>
      intro _
      simp only [Fin.addCases_left]
      exact Fin.zero_le _
    | right x =>
      induction y using Fin.addCases with
      | left y =>
        intro h
        have h' : d + x.val ≤ y.val := by simpa [Fin.le_def] using h
        omega
      | right y =>
        intro h
        have h' : x ≤ y := by
          have q : d + x.val ≤ d + y.val := h
          exact Nat.le_of_add_le_add_left q
        simp only [Fin.addCases_right, Fin.succ_le_succ_iff]
        exact β.mono h'
  surj := by
    intro i
    induction i using Fin.cases with
    | zero => exact ⟨Fin.castAdd n ⟨0, hd⟩, Fin.addCases_left (motive := fun _ => Fin (β.r + 1)) _⟩
    | succ i =>
      obtain ⟨y, rfl⟩ := β.surj i
      exact ⟨Fin.natAdd d y, by simp⟩
theorem card_zero (d : ℕ) (hd : 0 < d) (β : SymplecticTransfer.Blocks n) [Fintype ((consBlock d hd β).B (0 : Fin (β.r + 1)))] :
    Fintype.card ((consBlock d hd β).B (0 : Fin (β.r + 1))) = d := by
  have e : Function.Bijective (fun y : Fin d => (⟨Fin.castAdd n y, by simp [consBlock]⟩ : (consBlock d hd β).B (0 : Fin (β.r + 1)))) := by
    refine ⟨fun x y h => Fin.castAdd_injective _ _ (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, hx⟩
    induction x using Fin.addCases with
    | left x => exact ⟨x, rfl⟩
    | right x => simp [consBlock] at hx
  simpa using (Fintype.card_of_bijective e).symm
theorem card_succ (d : ℕ) (hd : 0 < d) (β : SymplecticTransfer.Blocks n) (i : Fin β.r) [Fintype ((consBlock d hd β).B (i.succ : Fin (β.r + 1)))] :
    Fintype.card ((consBlock d hd β).B (i.succ : Fin (β.r + 1))) = Fintype.card (β.B i) := by
  have e : Function.Bijective (fun y : β.B i => (⟨Fin.natAdd d y.1, by simp [consBlock, y.2]⟩ : (consBlock d hd β).B (i.succ : Fin (β.r + 1)))) := by
    refine ⟨fun x y h => Subtype.ext (Fin.natAdd_injective _ _ (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x, hx⟩
    induction x using Fin.addCases with
    | left x =>
      have : (0 : Fin (β.r + 1)) = i.succ := by simpa [consBlock] using hx
      exact absurd this (Fin.succ_ne_zero i).symm
    | right x =>
      have : β.blk x = i := by simpa [consBlock] using hx
      exact ⟨⟨x, this⟩, rfl⟩
  exact (Fintype.card_of_bijective e).symm
theorem sorted_blocks (l : List (RI × ℝ)) : ∀ n : ℕ, (l.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = n →
    l.Pairwise (fun p q => q.2 ≤ p.2) → ∃ (β : SymplecticTransfer.Blocks n) (a : Fin β.r → RI × ℝ),
      (∀ i, Fintype.card (β.B i) = (a i).1.dim) ∧ (Antitone fun i => (a i).2) ∧ l = List.ofFn a := by
  induction l with
  | nil =>
    intro n hn _
    simp only [List.map_nil, List.sum_nil] at hn
    subst hn
    exact ⟨⟨0, id, monotone_id, Function.surjective_id⟩, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  | cons p l ih =>
    intro n hn hs
    simp only [List.map_cons, List.sum_cons] at hn
    subst hn
    obtain ⟨hp, hs⟩ := List.pairwise_cons.1 hs
    obtain ⟨β, a, hc, hm, e⟩ := ih _ rfl hs
    refine ⟨consBlock _ (dim_pos p.1) β, (Fin.cons p a : Fin (β.r + 1) → RI × ℝ), ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero =>
        refine Eq.trans ?_ (rfl : p.1.dim = _)
        convert card_zero p.1.dim (dim_pos p.1) β
      | succ i =>
        refine Eq.trans ?_ (hc i)
        convert card_succ p.1.dim (dim_pos p.1) β i
    · show Antitone (fun i : Fin (β.r + 1) => ((Fin.cons p a : Fin (β.r + 1) → RI × ℝ) i).2)
      intro i j
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact fun _ => le_rfl
        | succ j =>
          have : a j ∈ l := by rw [e]; simp
          exact fun _ => hp _ this
      | succ i =>
        induction j using Fin.cases with
        | zero => exact fun h => absurd h (by simp)
        | succ j => exact fun h => hm (Fin.succ_le_succ_iff.1 h)
    · show _ = List.ofFn (Fin.cons p a : Fin (β.r + 1) → RI × ℝ)
      simpa [List.ofFn_succ] using e
theorem exists_sorted {α : Type} (f : α → ℝ) (M : Multiset α) :
    ∃ l : List α, (l : Multiset α) = M ∧ l.Pairwise fun p q => f q ≤ f p := by
  induction M using Quotient.inductionOn with | h l =>
  exact ⟨l.mergeSort fun a b => decide (f b ≤ f a), Multiset.coe_eq_coe.2 (List.mergeSort_perm _ _),
    (List.pairwise_mergeSort (fun a b c h k => by simp only [decide_eq_true_eq] at *; exact k.trans h)
      (fun a b => by simpa using le_total _ _) l).imp (by simp)⟩
theorem sorted_fin (φ : ComplexParameter₄) (hn : φ.card = n) :
    ∃ a : Fin n → ℤ × ℂ, (Antitone fun i => (a i).2.re) ∧ φ = Finset.univ.val.map a := by
  obtain ⟨l, rfl, hs⟩ := exists_sorted (fun a : ℤ × ℂ => a.2.re) φ
  simp only [Multiset.coe_card] at hn
  subst hn
  refine ⟨l.get, fun i j h => ?_, ?_⟩
  · rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact List.pairwise_iff_get.1 hs _ _ h
  · rw [Fin.univ_val_map, List.ofFn_get]
end ArchimedeanWeilGroup.StandardParameterSorting
namespace ArchimedeanWeilGroup
open ArchimedeanWeilGroup.StandardParameterSorting ArchimedeanWeilGroup.WeilGroupStructure
open ArchimedeanLanglandsParameter (W)
open SymmetricPowerDeduction (RI)
theorem w3 (h1 : L1) (h2 : W2) (ha : W3a) (hb : W3b) (h4 : W4a) : W3 := by
  intro F _ τ V _ _ ρ n
  refine ⟨fun hτ R => ⟨ha F τ V ρ hτ n R, ?_⟩, fun hτ R => ⟨?_, ?_⟩⟩
  · rintro ⟨φ, ⟨β, a, ε, hc, hm, rfl, hR⟩, hcl⟩
    obtain ⟨ρ0, hc0, hr⟩ := hb F τ hτ n β a ε hc hm
    obtain ⟨e⟩ := h2 F τ _ ρ0 V ρ _ hc0 hcl
    exact realReciprocity_of_equiv e (hr R hR)
  · rintro ⟨b, l, u, hw, hR⟩
    have d := h1.1 ℂ n fun i => AutomorphicRepresentationsGL.chC (l i) (u i)
    refine ⟨Finset.univ.val.map fun i => (l i, u i), ⟨fun i => (l i, u i), hw.2, rfl, ?_⟩,
      cls_diag hτ ρ b _ hw.1⟩
    rw [d.2.1, ← d.1]
    exact hR
  · rintro ⟨φ, ⟨a, hm, rfl, hR⟩, hcl⟩
    have d := h1.1 ℂ n fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2
    obtain ⟨e⟩ := h2 F τ _ (diagonalComplexModel hτ a) V ρ _ (cls_diag hτ _ (Pi.basisFun ℂ (Fin n)) a (mdl_basisFun_eq_chC_smul hτ a)) hcl
    have c (x : W τ) (v : Fin n → ℂ) : ρ x (e.toLinearEquiv v) = e.toLinearEquiv (diagonalComplexModel hτ a x v) :=
      (LinearMap.congr_fun (e.isIntertwining' x) v).symm
    refine ⟨(Pi.basisFun ℂ (Fin n)).map e.toLinearEquiv, fun i => (a i).1, fun i => (a i).2,
      ⟨fun x z i hx => ?_, hm⟩, ?_⟩
    · simp only [Module.Basis.map_apply, c, mdl_basisFun_eq_chC_smul hτ a x z i hx, map_smul]
    · rw [d.2.1] at hR
      rw [← d.1] at hR
      exact hR
theorem w3e (hb : W3b) (h5 : W5) : W3e := by
  have s1 : ∀ φ : RealParameter₃, IsStandardRealParameter (n := dimR φ) (fun _ => True) φ := by
    intro φ
    obtain ⟨l, rfl, hs⟩ := exists_sorted (fun a : RI × ℝ => a.2) φ
    obtain ⟨β, a, hc, hm, e⟩ := sorted_blocks l (dimR (l : RealParameter₃)) (by simp [dimR]) hs
    exact ⟨β, a, fun _ => 0, hc, hm, by rw [Fin.univ_val_map, ← e], trivial⟩
  have inj := h5.2.2.1
  refine ⟨s1, fun φ => ?_, fun F _ τ n => ⟨fun hτ φ hn => ?_, fun hτ φ hn => ?_⟩,
    fun F _ τ V _ _ ρ n b l u hw => ⟨fun φ hc => inj _ _ fun x hx => ?_, fun φ hc => inj _ _ fun x hx => ?_⟩⟩
  · obtain ⟨a, hm, e⟩ := sorted_fin φ rfl
    exact ⟨a, hm, e, trivial⟩
  · subst hn
    obtain ⟨β, a, ε, hc, hm, e, -⟩ := s1 φ
    obtain ⟨ρ, hρ, -⟩ := hb F τ hτ _ β a ε hc hm
    have : trR φ = trR (Finset.univ.val.map a) := congrArg _ e
    exact ⟨ρ, by rw [this]; exact hρ⟩
  · obtain ⟨a, -, rfl⟩ := sorted_fin φ hn
    exact ⟨diagonalComplexModel hτ a, cls_diag hτ _ (Pi.basisFun ℂ (Fin n)) a (mdl_basisFun_eq_chC_smul hτ a)⟩
  · have t := hc.2 ⟨x, mem_weilGroup_of_inC τ hx⟩
    rw [trace_wt ρ b (fun a => (l a, u a)) hw.1 _ hx] at t
    simpa [trR, hx] using t.symm
  · have t := hc.2 ⟨x, mem_weilGroup_of_inC τ hx⟩
    rw [trace_wt ρ b (fun a => (l a, u a)) hw.1 _ hx] at t
    exact t.symm
end ArchimedeanWeilGroup
end
