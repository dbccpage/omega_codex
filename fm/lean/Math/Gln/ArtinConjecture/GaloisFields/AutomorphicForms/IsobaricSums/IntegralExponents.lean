import Gln.ArtinConjecture.GaloisFields.Statements.FamilySystems.Defs
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Main
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RamanujanSupercuspidalIntegralExponents
open ArtinGalois.Aut ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
open LocalCorrespondence (lf WD)

theorem tempered_of_iso {x : LocalCorrespondence.LF} {n : ℕ} {V U : WD x n} (h : V.Iso U) (hU : U.IsTemperedParameter) : V.IsTemperedParameter := by
  obtain ⟨X, hN, hρ⟩ := h
  obtain ⟨k, d, W, hE, hn, j, hsup, hj⟩ := hU
  have conj : ∀ A B : Matrix (Fin n) (Fin n) ℂ, A * X.val = X.val * B → X⁻¹.val * A = B * X⁻¹.val := by
    intro A B e
    calc X⁻¹.val * A = X⁻¹.val * (A * X.val) * X⁻¹.val := by
          rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      _ = B * X⁻¹.val := by rw [e, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨k, d, W, hE, hn, fun i => X⁻¹.val * j i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · have hsurj : LinearMap.range (X⁻¹.val).mulVecLin = ⊤ := by
      refine LinearMap.range_eq_top.2 fun y => ⟨Matrix.mulVec X.val y, ?_⟩
      simp [Matrix.mulVec_mulVec]
    simp_rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    rw [← Submodule.map_iSup, hsup, Submodule.map_top, hsurj]
  · show V.N * (X⁻¹.val * j i) = X⁻¹.val * j i * (W i).N
    rw [← Matrix.mul_assoc, ← conj _ _ hN, Matrix.mul_assoc, (hj i).1, ← Matrix.mul_assoc]
  · show V.ρ w * (X⁻¹.val * j i) = _ • (X⁻¹.val * j i * (W i).ρ w)
    rw [← Matrix.mul_assoc, ← conj _ _ (hρ w), Matrix.mul_assoc, (hj i).2 w, Matrix.mul_smul, ← Matrix.mul_assoc]

theorem two_mem {F : Type} [Field F] (τ : F →+* ℂ) : ∃ x : ArchimedeanLanglandsParameter.W τ, x.1.val = ((2 : ℂ) : Quaternion ℝ) := by
  have h2 : ((2 : ℝ) : Quaternion ℝ) ≠ 0 := fun h => by
    have := congrArg QuaternionAlgebra.re h
    simp only [Quaternion.re_coe] at this
    exact absurd (this.trans rfl) two_ne_zero
  let u : (Quaternion ℝ)ˣ := Units.mk0 _ h2
  have hc : ∀ y : (Quaternion ℝ)ˣ, y * u = u * y := fun y => Units.ext (by
    simp only [Units.val_mul, u, Units.val_mk0]
    exact (Quaternion.coe_commutes _ _).symm)
  have hx : u ∈ ArchimedeanLanglandsParameter.W τ := by
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · rw [Subgroup.mem_set_normalizer_iff]
      intro h
      rw [← hc h, mul_inv_cancel_right]
    · rw [Subgroup.mem_centralizer_iff]
      intro h _
      exact hc h
  refine ⟨⟨u, hx⟩, ?_⟩
  show ((2 : ℝ) : Quaternion ℝ) = _
  ext <;> simp [Quaternion.coeComplex]

theorem re_zero {F : Type} [Field F] {τ : F →+* ℂ} {n : ℕ} (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ))
    {b b' : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {l l' : Fin n → ℤ} {u u' : Fin n → ℂ}
    (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis a b l u) (h' : ArchimedeanLanglandsParameter.IsOrderedWeightBasis a b' l' u') (h0 : ∀ i, (u' i).re = 0) (i : Fin n) : (u i).re = 0 := by
  obtain ⟨x, hx⟩ := two_mem τ
  have hch : ∀ (m : ℤ) (s : ℂ), ArchimedeanLanglandsParameter.complexQuasiCharacter m s 2 = (2 : ℂ) ^ (2 * s) := by
    intro m s
    simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]
  have e1 := h.1 x 2 i hx
  have e2 : ∀ j, a x (b' j) = ArchimedeanLanglandsParameter.complexQuasiCharacter (l' j) (u' j) 2 • b' j := fun j => h'.1 x 2 j hx
  obtain ⟨j, hj⟩ : ∃ j, b'.repr (b i) j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact b.ne_zero i (b'.repr.injective (by ext j; simp [hc j]))
  have key : b'.repr (a x (b i)) j = ArchimedeanLanglandsParameter.complexQuasiCharacter (l' j) (u' j) 2 * b'.repr (b i) j := by
    have hs : a x (b i) = ∑ k, (b'.repr (b i) k * ArchimedeanLanglandsParameter.complexQuasiCharacter (l' k) (u' k) 2) • b' k := by
      conv_lhs => rw [← b'.sum_repr (b i)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, e2, smul_smul]
    have hr := congrFun (b'.repr_sum_self fun k => b'.repr (b i) k * ArchimedeanLanglandsParameter.complexQuasiCharacter (l' k) (u' k) 2) j
    rw [hs, hr]
    ring
  rw [e1, map_smul, Finsupp.smul_apply, smul_eq_mul] at key
  have heq : ArchimedeanLanglandsParameter.complexQuasiCharacter (l i) (u i) 2 = ArchimedeanLanglandsParameter.complexQuasiCharacter (l' j) (u' j) 2 := mul_right_cancel₀ hj key
  rw [hch, hch] at heq
  have hn := congrArg norm heq
  have two : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [two, Complex.norm_cpow_eq_rpow_re_of_pos two_pos, Complex.norm_cpow_eq_rpow_re_of_pos two_pos] at hn
  have hl := congrArg Real.log hn
  rw [Real.log_rpow two_pos, Real.log_rpow two_pos] at hl
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have := mul_right_cancel₀ hlog hl
  simp [h0 j] at this
  exact this

theorem infinitesimalCharacter_eq_of_inf {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (hS : Sph f.φ)
    (hu : ∀ τ, ∃! l, HasFormInfinitesimalCharacter f τ l) (τ : F →+* ℂ) (l : Multiset ℂ) (hl : RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l) : formInfinitesimalCharacter f τ = l := by
  have h1 : HasFormInfinitesimalCharacter f τ l :=
    ⟨f.φ, Submodule.subset_span ⟨hS, f.cusp, Filter.Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, hl⟩
  have hex : ∃ l, HasFormInfinitesimalCharacter f τ l := ⟨l, h1⟩
  unfold formInfinitesimalCharacter; rw [dif_pos hex]
  exact (hu τ).unique hex.choose_spec h1

theorem inf_int {k : Type} [Field k] [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (hPol : Polarised f)
    (hOdd : Odd f.n) (hCD : ConductorInfCharCompat) (π : AutomorphicRepresentation.Rep k f.n) (hC : π.Cuspidal) (hU : π.Unitary)
    (hS : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a ∧ π.HasSatakeParameters v a) (τ : k →+* ℂ) (a : ArchimedeanLanglandsParameter.Param τ f.n)
    (hA : π.RecAt τ a) {b : Module.Basis (Fin f.n) ℂ (Fin f.n → ℂ)} {l : Fin f.n → ℤ} {u : Fin f.n → ℂ}
    (hW : ArchimedeanLanglandsParameter.IsOrderedWeightBasis a b l u) :
    (Finset.univ.val.map fun i => u i + (l i : ℂ) / 2).Nodup ∧
      ∀ i, ∃ A B : ℤ, u i + (l i : ℂ) / 2 = A ∧ u i - (l i : ℂ) / 2 = B := by
  obtain ⟨-, hu, -⟩ := hCD k f hPol.1
  obtain ⟨t, ht⟩ := hOdd
  have hck := AutomorphicRepMainTheorems.checks
  have hFL := (hck.1.2.1 k).1 f.n π hC hU
  obtain ⟨g, hgV, hg0, hgS⟩ := hFL.2.2
  have hgSp : g ∈ SatakeSpan f.φ := Submodule.subset_span ⟨hPol.1, hFL.1 g hgV hg0, by
    filter_upwards [hS] with v hv a' ha'
    obtain ⟨a0, ha0, hpa⟩ := hv
    rw [ArchimedeanWeilGroup.CuspFormReciprocityLink.sat_uniq f.cusp.ne ha' ha0]
    exact hgS v a0 hpa⟩
  have hfSp : f.φ ∈ SatakeSpan f.φ :=
    Submodule.subset_span ⟨hPol.1, f.cusp, Filter.Eventually.of_forall fun _ _ h => h⟩
  have eq_of : ∀ σ M L, RamanujanSelberg.HasInfinitesimalCharacter σ g M → RamanujanSelberg.HasInfinitesimalCharacter σ f.φ L → M = L := fun σ M L hM hL =>
    (hu σ).unique ⟨g, hgSp, hg0, hM⟩ ⟨f.φ, hfSp, f.cusp.ne, hL⟩
  have int_of : ∀ σ M, RamanujanSelberg.HasInfinitesimalCharacter σ g M → M.Nodup ∧ ∀ z ∈ M, ∃ m : ℤ, z = m := by
    intro σ M hM
    obtain ⟨L, hL, hnd, hz⟩ := hPol.2.1 σ
    rw [eq_of σ M L hM hL]
    refine ⟨hnd, fun z hz' => ?_⟩
    obtain ⟨m, rfl⟩ := hz z hz'
    exact ⟨m + t, by rw [ht]; push_cast; ring⟩
  have h1 := int_of τ _ ((hck.2.2.2.2.2.2.1.2.2.2.1 k f.n π τ a hC hA).1 b l u hW |>.2 g hgV)
  have h2 := int_of _ _ (hck.2.2.2.2.2.2.1.2.2.2.2.1 k f.n π τ a hC hA b l u hW g hgV)
  refine ⟨h1.1, fun i => ?_⟩
  obtain ⟨A, hA'⟩ := h1.2 _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  obtain ⟨B, hB⟩ := h2.2 _ (Multiset.mem_map_of_mem (fun i => u i - (l i : ℂ) / 2) (Finset.mem_univ_val i))
  exact ⟨A, B, hA', hB⟩

theorem ramanujanSupercuspidalOfLLC_holds' : ArtinGalois.BaseChangeLemmaOfInputs.RamanujanSupercuspidalOfLLC := by
  intro _ _ _ hCD a ε r hL k _ _ _ f φ hPol hOdd _ hOF
  obtain ⟨h, π, ψ, ⟨hC, hU, hS⟩, hRec, hX⟩ := hOF
  obtain ⟨n, fin, re, co, dimR, dimC, unr⟩ := φ
  dsimp only at h hX ⊢
  subst h
  have hIC : ∀ (w : InfinitePlace k) (hw : w.IsComplex), ∃ b l u,
      ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := f.n) (ψ.inf w.embedding) b l u ∧ co w hw = ∑ i, {(l i, u i)} := by
    intro w hw
    have hI := hX.2.2 w.embedding (by rw [InfinitePlace.mk_embedding]; exact hw)
    simp only [InfinitePlace.mk_embedding, if_true] at hI
    exact hI
  have hsum : ∀ {α : Type} (x : Fin f.n → α), (∑ i, ({x i} : Multiset α)) = Finset.univ.val.map x := by
    intro α x
    rw [Finset.sum_eq_multiset_sum]
    induction (Finset.univ : Finset (Fin f.n)).val using Multiset.induction_on with
    | empty => simp
    | cons y s ih => simp [ih]
  have hint := fun τ {b} {l} {u} (hW : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := f.n) (ψ.inf τ) b l u) =>
    inf_int f hPol hOdd hCD π hC hU hS τ (ψ.inf τ) (hRec.2 τ) hW
  have hRam := (((AutomorphicRepMainTheorems.functoriality.1.2.2 a ε r hL).2.2.2 ℚ).2.2.2.2 k (Or.inr inferInstance)).1 f.n π ψ hC hU hRec
  obtain ⟨w0⟩ : Nonempty (InfinitePlace k) := inferInstance
  obtain ⟨b0, l0, u0, hW0, -⟩ := hIC w0 (IsTotallyComplex.isComplex w0)
  have halg : ∀ i j : Fin f.n, ∃ d : ℤ, (u0 i + (l0 i : ℂ) / 2 - (u0 j + (l0 j : ℂ) / 2)).re = d := by
    intro i j
    obtain ⟨A, _, hA, -⟩ := (hint _ hW0).2 i
    obtain ⟨A', _, hA', -⟩ := (hint _ hW0).2 j
    refine ⟨A - A', ?_⟩
    rw [hA, hA']; simp
  have hT := (hRam (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w0.embedding, b0, l0, u0, hW0, halg⟩))))))).2.1
  refine ⟨fun v => tempered_of_iso (hX.1 v) (hT.1 v), fun w hw => ?_⟩
  obtain ⟨b, l, u, hW, he⟩ := hIC w hw
  rw [hsum (fun i => (l i, u i))] at he
  obtain ⟨b', l', s', hW', hs'⟩ := hT.2 w.embedding
  have hz : ∀ i, u i = 0 ∧ l i = 2 * (l i / 2) ∧ u i + (l i : ℂ) / 2 = ((l i / 2 : ℤ) : ℂ) := by
    intro i
    have hre := re_zero _ hW hW' hs' i
    obtain ⟨A, B, hA, hB⟩ := (hint _ hW).2 i
    have him : (u i).im = 0 := by
      have := congrArg Complex.im hA
      simpa using this
    have hu : u i = 0 := Complex.ext hre him
    rw [hu, zero_add] at hA
    have h2 : l i = 2 * A := by
      have : ((l i : ℤ) : ℂ) = ((2 * A : ℤ) : ℂ) := by push_cast; linear_combination 2 * hA
      exact_mod_cast this
    refine ⟨hu, ?_, ?_⟩
    · rw [h2, Int.mul_ediv_cancel_left _ two_ne_zero]
    · rw [hu, zero_add, h2, Int.mul_ediv_cancel_left _ two_ne_zero]; push_cast; ring
  refine ⟨Finset.univ.val.map fun i => l i / 2, ?_, ?_⟩
  · have e : (Finset.univ.val.map fun i => u i + (l i : ℂ) / 2) =
        (Finset.univ.val.map fun i => l i / 2).map (fun m : ℤ => (m : ℂ)) := by
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun i _ => (hz i).2.2
    exact Multiset.Nodup.of_map _ (e ▸ (hint _ hW).1)
  · rw [he, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => by
      simp only [Function.comp]
      rw [← (hz i).2.1, (hz i).1]

end ArtinGaloisProofs.RamanujanSupercuspidalIntegralExponents
