import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnitRootPart.AlgebraicEigenvalues
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands
open HE HR VirtualRepresentationBasic OpenNormalKernel DegreeOneElement UnitRootSlopeBounds OpenSubgroups AlgebraicEigenvalues TraceDivisibilityCharacters.KOfA
private theorem inv_roots_mem_range {F G : Type} [Field F] [Group G] (j : HR.Qb →+* F) (τ : MatrixRepresentation₂ F G) (g : G) (h : ∀ x ∈ τ.charpolyRoots₂ g, ∃ a, j a = x) : ∀ x ∈ τ.charpolyRoots₂ g⁻¹, ∃ a, j a = x := fun x hx => by
  have e : ∀ g x, x ∈ τ.charpolyRoots₂ g ↔ x ∈ spectrum F (τ.2 g).val := fun g x => by
    rw [MatrixRepresentation₂.charpolyRoots₂, mem_roots (Matrix.charpoly_monic _).ne_zero, Matrix.mem_spectrum_iff_isRoot_charpoly]
  rw [e, map_inv, ← spectrum.inv₀_mem_iff, ← e] at hx
  obtain ⟨a, ha⟩ := h _ hx
  exact ⟨a⁻¹, by simp [ha]⟩
theorem j8d_holds : J8d := by
  rintro ke ks - - - h1 h2 h3 l p _ hp hl N _ _ _ _ _ ι PP hP ka K _ _ _ _ _ hK n W w1 - S hS w2 ⟨s₀, a₀, b₀, g₀, c₀, A₀, d₀⟩
  have := Fact.mk hp
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have := AutomorphismDegreeMod.charP_cl (K := K) p
  have : Algebra.IsAlgebraic ℚ_[l] (AlgebraicClosure N) := Algebra.IsAlgebraic.trans ℚ_[l] N _
  let e : AlgebraicClosure N →ₐ[ℚ_[l]] PadicAlgCl l := IsAlgClosed.lift
  let φ : N →ₐ[ℚ_[l]] PadicAlgCl l := e.comp (IsScalarTower.toAlgHom _ _ _)
  let j := e.toRingHom.comp ι
  let τ : MatrixRepresentation₂ (PadicAlgCl l) (GK K) := ⟨n, (Matrix.GeneralLinearGroup.map φ.toRingHom).comp W⟩
  have eig : ∀ g A, EigIs ι (W g).val A ↔ A.map j = τ.charpolyRoots₂ g := fun g A => by
    have : (τ.2 g).val.charpoly = ((W g).val.charpoly.map (algebraMap N (AlgebraicClosure N))).map e.toRingHom := by
      rw [Polynomial.map_map]; exact Matrix.charpoly_map (W g).val φ.toRingHom
    have h : ((A.map fun a => X - C (ι a)).prod).map e.toRingHom = ((A.map j).map fun a => X - C a).prod := by simp [Polynomial.map_multiset_prod, j]
    rw [EigIs, ← (Polynomial.map_injective _ e.toRingHom.injective).eq_iff, ← this, h, MatrixRepresentation₂.charpolyRoots₂]
    exact ⟨fun h => by rw [h, roots_multiset_prod_X_sub_C], fun h => by rw [h]; exact (IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _)⟩
  have fo : ∀ (T : ValuationSubringSet K) s g, s ≠ ⊤ → below s ∉ T → FrobAt g s → ∃ D, IsInverseFrobeniusOutside p T g⁻¹ D ∧ DegIs p s D := fun T s g a b c =>
    (PuncturedLineFrobeniusOrbits.exists_frobenius_degree_of_frobAt p hp g s c).imp fun D h => ⟨⟨s, ⟨a, b⟩, by rw [inv_inv]; exact h.1⟩, h.2⟩
  have ex : ∀ T : ValuationSubringSet K, T.Finite → ∃ s g, s ≠ ⊤ ∧ below s ∉ T ∧ FrobAt g s := fun T hT => by
    obtain ⟨x, hx, ph, ⟨w, hw, hF⟩, -⟩ := FunctionFieldLFunctionRoots.cFDenL_holds p hp ka K hK ⊤ isOpen_univ 1 (hT.preimage (f := fun x : B.HPlace ka K => x.1) Subtype.val_injective.injOn).toFinset
    exact ⟨w, ph, by rintro rfl; exact x.2.2 hw.symm, by rw [hw]; simpa using hx, hF⟩
  have key : ∀ v, ∃ v', v ≠ v' ∧ (∀ g D, IsInverseFrobeniusOutside p (insert v' S) g D → ∃ A : Multiset HR.Qb, A.map j = τ.charpolyRoots₂ g) ∧ HasVirtualUnitPartAndSlopeGap PP p j ⊤ fun g _ => τ.charpolyRoots₂ g := fun v => by
    obtain ⟨s, -, a, b, -⟩ := ex {v, below s₀} (Set.toFinite _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at b
    have hs : ∃ s' : ValuationSubring (Cl K), s' ≠ ⊤ ∧ below s' ∈ insert (below s) S := ⟨s, a, .inl rfl⟩
    obtain ⟨C, ok, rfl⟩ := chart (p := p) ks.1 hK (hS.insert _) hs
    obtain ⟨D, hD, -⟩ := fo (insert (below s) S) s₀ g₀ a₀ (by simp [b₀, Ne.symm b.2]) c₀
    refine ⟨_, Ne.symm b.1, core ke ks j PP ok hl hs (sub j PP ks.1 h1 h2 h3 hl hP hK) τ ⟨⟨by simp, by simp⟩, Continuous.continuousOn (continuous_matrix fun u v => ?_),
      ⟨φ.fieldRange, φ.toLinearMap.finiteDimensional_range, fun g _ u v => ⟨_, rfl⟩⟩, fun g _ ⟨s, a, b⟩ => ?_⟩ hD (inv_roots_mem_range j τ g₀ fun x hx => ?_)⟩
    · exact (IsModuleTopology.continuous_of_linearMap φ.toLinearMap).comp (w1 u v)
    · simp [τ, w2 s a.1 (fun h => a.2 (.inr h)) g b]
    · rw [← (eig _ _).1 d₀] at hx
      exact (Multiset.mem_map.1 hx).imp fun _ => And.right
  have alg : ∀ s g, s ≠ ⊤ → below s ∉ S → FrobAt g s → ∃ A : Multiset HR.Qb, A.map j = τ.charpolyRoots₂ g⁻¹ := fun s g a b c => by
    obtain ⟨v, hv, h, -⟩ := key (below s)
    obtain ⟨D, hD, -⟩ := fo (insert v S) s g a (by simp [b, hv]) c
    exact h _ D hD
  refine ⟨fun s a b g c => ?_, ?_⟩
  · obtain ⟨A, hA⟩ := alg s g a b c
    simp only [eig]
    refine MatrixPowerEigenvalues.exists_multiset_map_eq_of_forall_exists j _ ?_
    simpa using inv_roots_mem_range j τ g⁻¹ fun x hx => (Multiset.mem_map.1 (hA ▸ hx)).imp fun _ => And.right
  obtain ⟨-, -, -, S', Ne, sf, ne, k1, k2⟩ := key ⊤
  obtain ⟨s₁, g₁, a₁, b₁, c₁⟩ := ex _ (hS.union sf)
  obtain ⟨A₁, hA₁⟩ := alg s₁ g₁ a₁ (fun h => b₁ (.inl h)) c₁
  obtain ⟨D₁, hD₁, -⟩ := fo S' s₁ g₁ a₁ (fun h => b₁ (.inr h)) c₁
  refine ⟨S', (A₁.filter fun a => PP.valuation a = 1).card, Ne, sf, ne, fun c hc => ?_⟩
  have := RootsOfUnityModPrimePower.nontriv PP p c hP hc
  obtain ⟨M, -, m1, m2, m3⟩ := k2 c hc
  obtain ⟨m', U, U', u1, u2, u3⟩ := IsVirtualRepTrivialOn.out (Y := fun g B => ∃ (D : ℕ) (A : Multiset HR.Qb), IsInverseFrobeniusOutside p S' g D ∧ A.map j = τ.charpolyRoots₂ g ∧ B = un PP p c A)
    (m3.mono le_rfl (by rintro g - _ ⟨_, ⟨D, A, a, b, rfl⟩, rfl⟩; exact ⟨D, A, a, b, rfl⟩)) (by rintro g _ ⟨D, A, -, -, rfl⟩; exact isUnit_of_mem_unitPart _ _ _ _)
    ⟨_, _, hD₁, hA₁, rfl⟩ (Multiset.card_map _ _)
  refine ⟨U.ker ⊓ U'.ker, m', U, U', Subgroup.isOpen_mono (le_inf u1 u2) m1, inferInstance, fun g => id, fun s a b g c => le_inf u1 u2 (m2 ⟨trivial, s, ⟨a, b⟩, c⟩),
    fun s a b d hd g c A hA => ?_⟩
  obtain ⟨D, hD, hD'⟩ := fo S' s g a b c
  obtain rfl := Nat.pow_right_injective hp.two_le (hd.symm.trans hD')
  rw [eig] at hA
  exact ⟨by rw [u3 _ _ ⟨_, _, hD, hA, rfl⟩, un, Multiset.map_map]; rfl, k1 _ trivial _ A hD hA⟩
end PadicSections.G.FunctionFieldLanglands
