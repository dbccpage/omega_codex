import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Main

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels Pf
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor Val)
open scoped Classical
theorem exists_mem_apply_eq_of_lattice_relation {l : ℕ} [Fact l.Prime] {U Z E : Type} [AddCommGroup U] [Module ℚ_[l] U] [AddCommGroup Z] [Module ℚ_[l] Z] [AddCommGroup E] [Module ℚ_[l] E] {L : AddSubgroup (Z →ₗ[ℚ_[l]] E)} {ι : U →ₗ[ℚ_[l]] Z}
    {D : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E)} (hm : ∀ x, x ∈ D ↔ ∃ N : ℤ, N ≠ 0 ∧ ∃ j ∈ L, N • x = j ∘ₗ ι) (R : U → U → Prop) (h : ∀ j ∈ L, ∃ j' ∈ L, ∃ N ≠ (0 : ℤ), ∀ v v', R v v' → j' (ι v) = N • j (ι v')) :
    ∀ j ∈ D, ∃ j' ∈ D, ∀ v v', R v v' → j' v = j v' := fun x o => by
  obtain ⟨N, n0, j, m, e⟩ := (hm x).1 o
  obtain ⟨j', m', N', n1, q⟩ := h j m
  have n : ((N' * N : ℤ) : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 (mul_ne_zero n1 n0)
  refine ⟨((N' * N : ℤ) : ℚ_[l])⁻¹ • (j' ∘ₗ ι), (hm _).2 ⟨N' * N, mul_ne_zero n1 n0, j', m', (Int.cast_smul_eq_zsmul ℚ_[l] _ _).symm.trans (smul_inv_smul₀ n _)⟩, fun v v' g => (inv_smul_eq_iff₀ n).2 ?_⟩
  rw [Int.cast_smul_eq_zsmul, mul_smul]
  exact (q v v' g).trans (congrArg (N' • ·) (LinearMap.congr_fun e v').symm)
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F E : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] [AddCommGroup E] [Module ℚ_[l] E] {T : PicardTorsionBasis l Ω F} {U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])}
def CorrespondencePreservesLattice (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E)) (a : Pic Ω F →+ Pic Ω F) : Prop := ∀ j ∈ L, ∃ j' ∈ L, ∀ v v' : U, v'.1 = mq T a v → j' v = j v'
variable {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {Λ : Lw b a ε k} {M : GaussModel b F} (c : AbsoluteGenusZero.N.Lc τ T Λ M)
theorem n_lr {a' : Pic Ω F →+ Pic Ω F} (h : ∀ i u J, IsInducedByPoint c.X Λ.E i u J → ∃ j' ∈ InducedHomLattice c.X Λ.E, ∃ N ≠ (0 : ℤ), ∀ y z z', c.X.PicardSequenceMapsTo y z → c.X.PicardSequenceMapsTo (a' ∘ y) z' → j' z = N • J z') : CorrespondencePreservesLattice c.lat a' :=
  exists_mem_apply_eq_of_lattice_relation (q3_mem c) _ fun j o => (exists_multiple_in_la_of_generators c.X a' h j o).imp fun j' r => r.imp_right fun r => r.imp fun N r => r.imp_right fun q v v' g => q _ _ _ (c.ok.2.1 v) (by
    have := c.ok.2.1 v'
    rwa [show (fun n : ℕ => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v'.1)) = a' ∘ fun n : ℕ => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v.1) from funext fun n => by rw [g, ← map_smul, ← PadicSections.G.EquivariantMatrixRingMap.spec]; rfl] at this)
theorem exists_sub_one_sub_one_mem : ∃ k' : FinitePadicSubfield l, ∀ σ σ', PadicSections.G.LocalCurveModels.IsInertiaElement₄ k' σ → IsIsometryFixingField k' σ' → ∀ v, (ms T (τ σ) - 1) ((ms T (τ σ') - 1) v) ∈ c.U := by
  obtain ⟨k', hk⟩ := hM9 l Ω κ F b M k τ c.X.pl.1.1
  obtain ⟨le, -, m9⟩ := hk k' le_rfl
  replace m9 := m9 fun σ s => c.ok.2.2.1 σ ⟨s.1, fun z hz => s.2 z (le hz)⟩
  have tb : ∀ σ (r : ℚ_[l]) y, T.b (r • (ms T (τ σ) - 1) y) = Pic.push (τ σ) (T.b (r • y)) - T.b (r • y) := fun σ r y => by
    rw [LinearMap.sub_apply, smul_sub, map_sub, torsionBasisMatrixStatement_holds l Ω F T, LinearMap.map_smul]; rfl
  exact ⟨k', fun σ σ' s s' v => (c.ok.1 _).2 fun n => by rw [tb, tb]; exact (m9 σ σ' _ s').2 s (m9 σ σ' _ s').1⟩
theorem n_nz {k₀ : FinitePadicSubfield l} {C} (h : Λ.IsCompatibleCyclotomicDatum k₀ C) (k' : FinitePadicSubfield l) (y) (o : ∀ σ, PadicSections.G.LocalCurveModels.IsInertiaElement₄ k' σ → C.t σ y = y) : y = 0 :=
  (hC2 l Λ.f 0 k Λ.ρ Λ.R Λ.E.K Λ.P Λ.E.D Λ.E.C Λ.E.V y).1 ⟨k', fun σ s i => (LinearMap.congr_fun ((h.2.2 σ).2.2.1 ((h.2.2 σ).1.2 i.1)) y).symm.trans (o σ ⟨s, i.2⟩)⟩
end
def Q0' : Prop := ForAllCurveActions fun l _ Ω _ F _ _ _ _ b a ε _ τ T => ∀ (t x : F) (n : ℕ) (a' : Fin n → _), Transcendental Ω t → Transcendental Ω x → (∀ i, Cor (a' i)) → ∀ k₀ : FinitePadicSubfield l, ∃ M : GaussModel b F,
  M.t ∈ Subfield.closure (insert t (algebraMap Ω F '' {c | b.j c ∈ k₀.1})) ∧ (∀ U, LiesOverGaussPoint₂ b x U → U ∈ Set.range M.V) ∧ IsGoodChart τ a M ∧ ∃ k₂ : FinitePadicSubfield l, ∀ k : FinitePadicSubfield l, k₂.1 ≤ k.1 → ∀ (Λ : Lw b a ε k) (c : AbsoluteGenusZero.N.Lc τ T Λ M) i, CorrespondencePreservesLattice c.lat (a' i)
theorem n_q0 : Q0' := by
  intro l _ Ω κ F _ _ _ _ b a ε k τ T _ ss ac t x n a' ht hx co k₀
  obtain ⟨M₁, k₁, hk, s₁⟩ := hSR l Ω κ F b k τ ac
  obtain ⟨M₂, rfl, -⟩ := ((hM0 l Ω F).2 κ b).2.2 x ac.ff.2.1 hx
  obtain ⟨t', c', tr, gs⟩ := hM5 l Ω κ F b k₀ t (Set.range M₁.V ∪ Set.range M₂.V) ac.ff.2.1 ht ((Set.finite_range _).union (Set.finite_range _)) (by
    rintro V (o | o)
    exacts [⟨_, (M₁.ff.2.2.2 _).2 o⟩, ⟨_, (M₂.ff.2.2.2 _).2 o⟩])
  obtain ⟨M, rfl, -⟩ := ((hM0 l Ω F).2 κ b).2.2 t' ac.ff.2.1 tr
  have sr : M.ActsWithinComponentClasses k₁ τ := sr_of_range_V_subset hM8 (fun V o => (M.ff.2.2.2 _).1 (gs V (.inl o))) s₁
  choose S sf hS using fun i => everyReadingPreservesModule_holds l Ω κ F b k τ a ε (a' i) M k₁ ac ss (co i) hk sr
  obtain ⟨T₁, f₁, hm⟩ := q0_pol k₀ M ((Set.finite_iUnion sf).union (hM3 l Ω κ F b M).1)
  obtain ⟨T', f', d, hU⟩ := hU3 l Ω κ F b M k τ a ε T₁ ac ss f₁
  obtain ⟨m, h1, h2, h3, h4, h5⟩ := hm T' f' d
  obtain ⟨h, sm⟩ := hM6 l Ω κ F b M m h1 h2
  obtain ⟨r, u, u', N, k₂, bl⟩ := hU _ h h5
  choose ks _ hs using fun i => hS i _ h (fun w o => h4 w (.inl (Set.mem_iUnion.2 ⟨i, o⟩))) sm
  obtain ⟨k₃, nl, l₃⟩ := exists_common_extension_field k₁ ![k₂]
  obtain ⟨k₄, -, l₄⟩ := exists_common_extension_field k₁ ks
  refine ⟨{M with t := _, ff := h}, Subfield.inv_mem _ ?_, fun U o => (M.ff.2.2.2 _).1 (gs U (.inr ((M₂.ff.2.2.2 _).1 o))),
    ⟨fun w o => (sm w).2.2 (by_contra fun g => o (h4 w (.inr g))), k₃, fun k' e => ⟨sr_of_field_le (nl.1.trans e) (sr_model_with_param sm sr), r, u, u', N, bl k' ((l₃ 0).trans e)⟩⟩,
    k₄, fun k' e Λ c i => n_lr c (hs i k' Λ.ρ Λ.f Λ.R Λ.P Λ.E ((l₄ i).trans e) c.r c.S c.X)⟩
  rw [Polynomial.eval₂_eq_sum_range]
  exact Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (Subfield.subset_closure (.inr ⟨_, h3 i, rfl⟩)) (Subfield.pow_mem _ c' _)
def PicardMapsCondition {l : ℕ} [Fact l.Prime] {Ω κ F F' E : Type} [Field Ω] [Field κ] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] [AddCommGroup E] [Module ℚ_[l] E] (b : ConstantFieldWithResidueMap l Ω κ) (C : Cy l (Au l) E) (τ : Au l → ConstantPreservingAut₃ Ω F) (τ' : Au l → ConstantPreservingAut₃ Ω F')
    (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω F') (k : FinitePadicSubfield l) (t x w : F) (z : ConstantPreservingAut₃ Ω F) (t' : F') {n : ℕ} (a' : Fin n → Pic Ω F' →+ Pic Ω F') : Prop := ∃ (U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E))
    (U' : Submodule ℚ_[l] (Fin T'.w → ℚ_[l])) (L' : Submodule (RationalSubfieldOfPadics l) (U' →ₗ[ℚ_[l]] E)), IsStableMapLattice b C τ L t ∧ HasTailMap₂ b C L t z x w ∧
    IsStableMapLattice b C τ' L' t' ∧ DetectsFullImages C τ' L' ∧ (∀ i, CorrespondencePreservesLattice L' (a' i)) ∧ LatticeMapsAreCorrespondences τ L τ' L' k z ∧
    ∃ k' : FinitePadicSubfield l, ∀ σ σ', PadicSections.G.LocalCurveModels.IsInertiaElement₄ k' σ → IsIsometryFixingField k' σ' → ∀ v, (ms T' (τ' σ) - 1) ((ms T' (τ' σ') - 1) v) ∈ U'
def PK' : Prop := ForAllCurveActions fun l _ Ω _ F _ _ _ _ b a ε k₁ τ T => ∀ (F' : Type) [Field F'] [Algebra Ω F'] τ' (T' : PicardTorsionBasis l Ω F') (k₀ : FinitePadicSubfield l) (t x w : F) z (t' : F') (n : ℕ) (a' : Fin n → _), Ac b.j k₁ τ' → Transcendental Ω t → Transcendental Ω t' →
  IsCommutingOrderPrimeAut τ t k₁ z → IsTailOverDisc b z x w → (∀ i, Cor (a' i)) → ∃ ks : FinitePadicSubfield l, k₁.1 ≤ ks.1 ∧ ∀ (k : FinitePadicSubfield l) (Λ : Lw b a ε k) (C : Cy l (Au l) Λ.E.toSv.Z), ks.1 ≤ k.1 → Λ.IsCompatibleCyclotomicDatum k₀ C → PicardMapsCondition b C τ τ' T T' k t x w z t' a'
set_option maxHeartbeats 800000 in
theorem picard_maps_statement_holds : PK' := by
  obtain ⟨q0, q1, q3, q4, q5, q6⟩ : Q0' ∧ Q1 ∧ Q3 ∧ ProPGrothendieck.AbsoluteGenusZero.N.Q4 ∧ Q5 ∧ Q6 := ⟨n_q0, q1_holds, q3_holds, q4_holds, q5_of nz_holds as_holds, q6_of q1_holds q2_holds q4_holds⟩
  intro l _ Ω κ F _ _ _ _ b a ε k₁ τ T l2 ss ac F' _ _ τ' T' k₀ t x w z t' n a' ac' ht ht' dk td co
  obtain ⟨M, mt, mv, gh, -⟩ := q0 l Ω κ F b a ε k₁ τ T l2 ss ac t x 0 Fin.elim0 ht td.1 (fun i => i.elim0) k₀
  obtain ⟨M', mt', -, gh', k₂, h2⟩ := q0 l Ω κ F' b a ε k₁ τ' T' l2 ss ac' t' t' n a' ht' ht' co k₀
  obtain ⟨-, h3⟩ := q1 l Ω κ F b a ε k₁ τ T l2 ss ac
  obtain ⟨k₃, h3⟩ := h3 M gh
  obtain ⟨k₄, h4⟩ := (q1 l Ω κ F' b a ε k₁ τ' T' l2 ss ac').2 M' gh'
  obtain ⟨ks, -, hs⟩ := exists_common_extension_field k₀ ![k₁, k₂, k₃, k₄]
  refine ⟨ks, hs 0, fun k Λ C le is => ?_⟩
  obtain ⟨c⟩ := h3 k ((hs 2).trans le) Λ
  obtain ⟨c'⟩ := h4 k ((hs 3).trans le) Λ
  have k1 : k₁.1 ≤ k.1 := (hs 0).trans le
  have dk' : IsCommutingOrderPrimeAut τ M.t k z := ⟨dk.1, dk.2.1, aut_apply_eq_of_mem_closure_of_autLiesOver (σ := 1) mt ⟨1, dk.1, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩ dk.2.2.1, fun σ g => dk.2.2.2 σ ⟨g.1, fun c m => g.2 c (k1 m)⟩⟩
  obtain ⟨a1, a2, a3, a4⟩ := q3 l Ω κ F b a ε k₁ τ T l2 ss ac k₀ k Λ C M c is
  obtain ⟨b1, b2, b3, b4⟩ := q3 l Ω κ F' b a ε k₁ τ' T' l2 ss ac' k₀ k Λ C M' c' is
  obtain ⟨j, c1, c2, c3, c4⟩ := q5 l Ω κ F b a ε k₁ τ T l2 ss ac k₀ k Λ C M c z x w is dk' td mv
  have i : ∀ σ ∈ C.I, IsIsometryFixingField k₀ σ := fun σ m => ((is.2.2 σ).2.1.1 m).1
  exact ⟨c.U, c.lat, c'.U, c'.lat, ⟨a1, a2, a3, fun σ m s o e => a4 σ m s o (aut_apply_eq_of_mem_closure_of_autLiesOver mt o (i σ m) e)⟩,
    ⟨j, c1, c2, c3, fun σ m s o e => c4 σ m s o (aut_apply_eq_of_mem_closure_of_autLiesOver mt o (i σ m) e)⟩, ⟨b1, b2, b3, fun σ m s o e => b4 σ m s o (aut_apply_eq_of_mem_closure_of_autLiesOver mt' o (i σ m) e)⟩,
    (q4 l Ω κ F' b a ε k₁ τ' T' l2 ss ac' k₀ k Λ C M' c' is).1, h2 k ((hs 1).trans le) Λ c', q6 l Ω κ F b a ε k₁ τ T l2 ss ac F' τ' T' k Λ M M' c c' z dk', exists_sub_one_sub_one_mem c'⟩
end ProPGrothendieck.AbsoluteGenusZero.N
