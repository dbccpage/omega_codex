import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.NormalisedTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GaussFieldGalois.OpenImages

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.GaussFields.HyodoTheorem IntermediateField

noncomputable section

theorem isGalois_normalClosure_of_charZero {F E : Type} [Field F] [Field E] [Algebra F E] [IsAlgClosed E] [CharZero F]
    (K : IntermediateField F E) [FiniteDimensional F K] : IsGalois F (normalClosure F K E) := by
  have h := Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := F) (K := K) (L := E)
    (fun x => IsAlgClosed.splits _)
  have h1 : Normal F (normalClosure F K E) := h.normal
  exact isGalois_iff.2 ⟨inferInstance, h1⟩

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [MulSemiringAction Γ Cp] (S : W4Base p Cp Γ)

theorem gl_emb (K : IntermediateField S.F' Cp) [FiniteDimensional S.F' K] (φ : K →ₐ[S.F'] Cp) :
    ∃ σ ∈ S.De, ∀ y : K, σ • (y : Cp) = φ y := by
  have hG := isGalois_normalClosure_of_charZero K
  let φ' : K →ₐ[S.F'] normalClosure S.F' K Cp :=
    φ.codRestrict (normalClosure S.F' K Cp).toSubalgebra fun x => φ.fieldRange_le_normalClosure ⟨x, rfl⟩
  obtain ⟨σ, hσ, he⟩ := S.galois (normalClosure S.F' K Cp) inferInstance hG
    (AlgEquiv.ofBijective (φ'.liftNormal (normalClosure S.F' K Cp)) (AlgHom.normal_bijective _ _ _ _))
  refine ⟨σ, hσ, fun y => ?_⟩
  have h1 := he (algebraMap K (normalClosure S.F' K Cp) y)
  rw [AlgEquiv.coe_ofBijective, AlgHom.liftNormal_commutes] at h1
  exact h1

theorem gl_restr (L : IntermediateField S.F' Cp) [Normal S.F' L] (σ : Γ) (hσ : σ ∈ S.De) :
    ∃ e : L ≃ₐ[S.F'] L, ∀ y : L, σ • (y : Cp) = (e y : Cp) := by
  let φ : Cp →ₐ[S.F'] Cp :=
    { MulSemiringAction.toRingHom Γ Cp σ with commutes' := fun r => hσ r r.2 }
  exact ⟨φ.restrictNormal' L, fun y => (φ.restrictNormal_commutes L y).symm⟩

theorem exists_finset_algebraic_fixing_le (hf : ∀ γ : Γ, (∀ x : Cp, γ • x = x) → γ = 1) (H : Subgroup Γ) (hH : IsOpen (H : Set Γ)) :
    ∃ T : Finset Cp, (∀ x ∈ T, IsAlgebraic S.F' x) ∧ ∀ σ ∈ S.De, (∀ x ∈ T, σ • x = x) → σ ∈ H := by
  classical
  have := S.G_compact
  have hc : IsCompact ((H : Set Γ)ᶜ) := hH.isClosed_compl.isCompact
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover
    (fun x : {x : Cp // IsAlgebraic S.F' x} => {σ : Γ | σ • (x : Cp) ≠ x})
    (fun x => isOpen_ne_fun (S.orbit_cont _) continuous_const) (by
      intro σ hσ
      by_contra hn
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hn
      refine hσ (hf σ (fun x => ?_) ▸ H.one_mem)
      refine eq_of_forall_dist_le fun ε hε => ?_
      obtain ⟨y, hy, hxy⟩ := S.dense_alg x ε hε
      have e : σ • x - x = σ • (x - y) + (y - x) := by rw [smul_sub, hn ⟨y, hy⟩]; ring
      rw [dist_eq_norm, e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [S.isom]; exact hxy.le
      · rw [norm_sub_rev]; exact hxy.le)
  refine ⟨t.image Subtype.val, fun x hx => ?_, fun σ _ h => ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact y.2
  · by_contra hn
    have := ht hn
    simp only [Set.mem_iUnion, Set.mem_setOf_eq] at this
    obtain ⟨y, hy, hne⟩ := this
    exact hne (h _ (Finset.mem_image_of_mem _ hy))

theorem mem_open_subgroup_of_fixes_fixedField (hf : ∀ γ : Γ, (∀ x : Cp, γ • x = x) → γ = 1) (H : Subgroup Γ) (hH : IsOpen (H : Set Γ))
    (τ : Γ) (hτ : τ ∈ S.De) (h : ∀ x ∈ S.fix H, τ • x = x) : τ ∈ H := by
  obtain ⟨T, hT, hTH⟩ := exists_finset_algebraic_fixing_le S hf H hH
  let K : IntermediateField S.F' Cp := adjoin S.F' (T : Set Cp)
  have : FiniteDimensional S.F' K := finiteDimensional_adjoin fun x hx => (hT x hx).isIntegral
  have hG := isGalois_normalClosure_of_charZero K
  set L := normalClosure S.F' K Cp with hL
  have hKL : K ≤ L := le_normalClosure K
  let Hb : Subgroup (L ≃ₐ[S.F'] L) :=
    { carrier := {e | ∃ σ ∈ H, σ ∈ S.De ∧ ∀ y : L, σ • (y : Cp) = (e y : Cp)}
      one_mem' := ⟨1, H.one_mem, S.De.one_mem, fun y => one_smul _ _⟩
      mul_mem' := by
        rintro a b ⟨σ, h1, h2, h3⟩ ⟨σ', h1', h2', h3'⟩
        exact ⟨σ * σ', H.mul_mem h1 h1', S.De.mul_mem h2 h2', fun y => by
          rw [mul_smul, h3', h3]; rfl⟩
      inv_mem' := by
        rintro a ⟨σ, h1, h2, h3⟩
        refine ⟨σ⁻¹, H.inv_mem h1, S.De.inv_mem h2, fun y => ?_⟩
        rw [inv_smul_eq_iff, h3]
        exact congrArg Subtype.val (a.apply_symm_apply y).symm }
  obtain ⟨e, he⟩ := gl_restr S L τ hτ
  have hm : e ∈ Hb := by
    rw [← fixingSubgroup_fixedField Hb]
    rintro ⟨y, hy⟩
    refine Subtype.ext ?_
    show (e y : Cp) = y
    rw [← he]
    refine h _ fun σ hσ => ?_
    obtain ⟨e', he'⟩ := gl_restr S L σ hσ.2
    rw [he']
    exact congrArg Subtype.val (hy ⟨e', σ, hσ.1, hσ.2, he'⟩)
  obtain ⟨σ, h1, h2, h3⟩ := hm
  have h4 : σ⁻¹ * τ ∈ H := hTH _ (S.De.mul_mem (S.De.inv_mem h2) hτ) fun x hx => by
    have hxL : x ∈ L := hKL (subset_adjoin _ _ hx)
    rw [mul_smul, inv_smul_eq_iff]
    exact (he ⟨x, hxL⟩).trans (h3 ⟨x, hxL⟩).symm
  simpa using H.mul_mem h1 h4

theorem gl_fin (hf : ∀ γ : Γ, (∀ x : Cp, γ • x = x) → γ = 1) (H : Subgroup Γ) (hH : IsOpen (H : Set Γ)) :
    ∃ (N M : ℕ) (o o' : Fin N → Cp) (σ : Fin M → Γ),
    (∀ k, σ k ∈ S.De) ∧ (∀ i, isAlgebraicOverSubfield S.F' (o i)) ∧ (∀ i, o i ∈ S.fix H ∧ o' i ∈ S.fix H) ∧
    (∀ i j, ∑ k, σ k • (o i * o' j) = if i = j then 1 else 0) ∧
    (∀ τ ∈ S.De, (∀ i, τ • o i = o i) → τ ∈ H) ∧
    ∀ x ∈ S.fix H, ∃ c : Fin N → Cp, (∀ i, c i ∈ S.F') ∧ x = ∑ i, c i * o i := by
  classical
  have := finiteDimensional_fixedIntermediateField S H hH
  set K := fixedIntermediateField S H with hK
  let b := Module.finBasis S.F' K
  choose s hs hs' using fun φ : K →ₐ[S.F'] Cp => gl_emb S K φ
  let e := Fintype.equivFin (K →ₐ[S.F'] Cp)
  have hsp : ∀ x ∈ S.fix H, ∃ c : Fin (Module.finrank S.F' K) → Cp, (∀ i, c i ∈ S.F') ∧
      x = ∑ i, c i * (b i : Cp) := by
    intro x hx
    refine ⟨fun i => (b.repr ⟨x, hx⟩ i : Cp), fun i => (b.repr ⟨x, hx⟩ i).2, ?_⟩
    have h1 := congrArg (fun z : K => (z : Cp)) (b.sum_repr ⟨x, hx⟩)
    simp only [IntermediateField.coe_sum] at h1
    exact h1.symm
  refine ⟨_, _, fun i => (b i : Cp), fun i => (b.traceDual i : Cp), fun k => s (e.symm k),
    fun k => hs _, fun i => (gl_isAlg _ _).2 (isIntegral_and_natDegree_minpoly_le_index S H hH _ (b i).2).1.isAlgebraic,
    fun i => ⟨(b i).2, (b.traceDual i).2⟩, fun i j => ?_, fun τ hτ h => ?_, hsp⟩
  · rw [Equiv.sum_comp e.symm (fun φ => s φ • ((b i : Cp) * (b.traceDual j : Cp)))]
    have h1 : ∀ φ, s φ • ((b i : Cp) * (b.traceDual j : Cp)) = φ (b i * b.traceDual j) :=
      fun φ => hs' φ (b i * b.traceDual j)
    simp_rw [h1]
    rw [← trace_eq_sum_embeddings, b.trace_mul_traceDual]
    split_ifs <;> simp
  · refine mem_open_subgroup_of_fixes_fixedField S hf H hH τ hτ fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := hsp x hx
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul', hτ _ (hc i), h i]

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois
