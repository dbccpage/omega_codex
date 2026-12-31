import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.ModelComparison.CuspidalTransport
section
open scoped Topology Classical InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula SymplecticTransfer
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped Kronecker
open Matrix
namespace UnitaryBaseChange.HarmonicDataCorrespondence
open UnitaryBaseChange.FlathDecompositionLemmas
theorem irr_inj {Gf : Type} [Group Gf] {M : AutomorphicComparison.Rp Gf} {N : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N) (e : Module.End ℂ M.Y)
    (τ : Gf → Gf) (eq : ∀ x, ∀ y ∈ N, e (M.π x y) = M.π (τ x) (e y)) {y₀} (m0 : y₀ ∈ N) (e0 : e y₀ ≠ 0) :
    ∀ y ∈ N, e y = 0 → y = 0 := fun y hy ey => by
  rcases hN.2.2 (N ⊓ LinearMap.ker e) inf_le_left (fun x y hy => ⟨hN.2.1 x y hy.1, by
    have : e y = 0 := hy.2
    simp [LinearMap.mem_ker, eq x y hy.1, this]⟩) with b | b
  · have : y ∈ N ⊓ LinearMap.ker e := ⟨hy, ey⟩
    rw [b] at this
    exact this
  · have : y₀ ∈ N ⊓ LinearMap.ker e := by rw [b]; exact m0
    exact (e0 this.2).elim
section
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {g : Glob G Gf}
  {S : Sym G A ι κ} {w : S.CoefficientSystem δ} {s₀ : G} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y}
theorem inner_proj {Z : Submodule ℂ g.π.E} [Z.HasOrthogonalProjection] {v z : g.π.E} (hz : z ∈ Z) :
    ⟪Z.starProjection v, z⟫_ℂ = ⟪v, z⟫_ℂ := by
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hz]
variable (h : IsHarm g w s₀ M i I)
include h
theorem exists_projection_harmonicCochains {Z} (hZ : g.π.IrrSub Z) (hy : ∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Z) :
    ∃ (_ : Z.HasOrthogonalProjection) (e : Module.End ℂ M.Y), (∀ y p, i (e y) p = Z.starProjection (i y p)) ∧
      ∀ x y, e (M.π x y) = M.π x (e y) := by
  have := hZ.1.1.completeSpace_coe
  let P := Z.starProjection
  have Pρ : ∀ x v, P (g.π.ρ x v) = g.π.ρ x (P v) := fun x v => hZ.1.proj x v
  have PZ : ∀ v, P v ∈ Z := fun v => Submodule.starProjection_apply_mem _ _
  let B : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E) := (P.toLinearMap.compLeft _) ∘ₗ i
  have Ap : ∀ y p, B y p = P (i y p) := fun _ _ => rfl
  have mem : ∀ y, B y ∈ LinearMap.range i := fun y => (h.closed Z hZ hy _ (co_map w (π := g.π1) (π' := g.π1) P.toLinearMap
    (fun x v => Pρ _ v) (h_co h y)) fun p => ⟨PZ _, (harmonic_cochain_mem_smooth h y p).mono fun k e => by
      show g.π.ρ _ (P _) = P _
      rw [← Pρ]
      exact congrArg P e⟩).1
  let e := lif i h.inj B mem
  have ie : ∀ y, i (e y) = B y := apply_lif_eq i h.inj B mem
  refine ⟨inferInstance, e, fun y p => by rw [ie]; rfl, fun x y => h.inj (funext fun p => ?_)⟩
  rw [ie, Ap, h.eqv, h.eqv, ie, Ap, Pρ]
theorem le_part {N} (hN : IsIrreducibleSubrepresentation M N) {Zs} (hZs : g.π.IrrSub Zs)
    (hE : ∃ e : Module.End ℂ M.Y, ∀ y ∈ N, e y ∈ part g i Zs ∧ (e y = 0 → y = 0) ∧ ∀ x, e (M.π x y) = M.π x (e y))
    (orth : ∀ Z, g.π.IrrSub Z → Z ≠ Zs → Z ⟂ Zs)
    (smo : ∀ Z, g.π.IrrSub Z → (∃ e : Module.End ℂ M.Y, ∀ y ∈ N, e y ∈ part g i Z ∧ (e y = 0 → y = 0) ∧
      ∀ x, e (M.π x y) = M.π x (e y)) → Z = Zs) : N ≤ part g i Zs := by
  intro y hy
  obtain ⟨y₀, m0, y0⟩ := (Submodule.ne_bot_iff _).1 hN.1
  obtain ⟨e₁, he₁⟩ := hE
  have hyZ : ∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Zs :=
    ⟨e₁ y₀, fun z => y0 ((he₁ _ m0).2.1 z), (mem_part g).1 (he₁ _ m0).1⟩
  obtain ⟨_, e, ie, eq⟩ := exists_projection_harmonicCochains h hZs hyZ
  have key : y - e y = 0 := by
    by_contra c
    obtain ⟨Z, hZ, hy', p, z, zZ, hz⟩ := nz_span h c
    have ap : i (y - e y) p = i y p - Zs.starProjection (i y p) := by simp [ie]
    rw [ap, inner_sub_left] at hz
    by_cases eZ : Z = Zs
    · subst eZ
      exact hz (by rw [inner_proj zZ, sub_self])
    · obtain ⟨_, e', ie', eq'⟩ := exists_projection_harmonicCochains h hZ hy'
      have e'0 : e' y = 0 := by
        by_contra c'
        exact eZ (smo Z hZ ⟨e', fun y' hy'' => ⟨(mem_part g).2 fun p => by
          rw [ie']; exact Submodule.starProjection_apply_mem _ _,
          irr_inj hN e' id (fun x y _ => eq' x y) hy c' y' hy'', fun x => eq' x y'⟩⟩)
      have a1 : ⟪Zs.starProjection (i y p), z⟫_ℂ = 0 := by
        have := (orth Z hZ eZ).inner_eq zZ (Submodule.starProjection_apply_mem Zs (i y p))
        rw [← inner_conj_symm, this, map_zero]
      have a2 : ⟪i y p, z⟫_ℂ = 0 := by
        rw [← inner_proj zZ, ← ie', e'0]
        simp
      exact hz (by rw [a1, a2, sub_zero])
  rw [sub_eq_zero.1 key]
  exact (mem_part g).2 fun p => by rw [ie]; exact Submodule.starProjection_apply_mem _ _
end
end UnitaryBaseChange.HarmonicDataCorrespondence
end
end
section
open scoped Topology Classical InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula SymplecticTransfer
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped Kronecker
open Matrix
namespace UnitaryBaseChange.HarmonicDataCorrespondence
open UnitaryBaseChange.FlathDecompositionLemmas
section
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ) {π π' : UnitaryContinuousRep G}
theorem d_map (T : π.E →L[ℂ] π'.E) (h : ∀ x v, T (π.ρ x v) = π'.ρ x (T v)) {c : Finset ι × δ → π.E}
    (hc : ∀ p, c p ∈ UnitaryBaseChange.SmoothVectorEstimates.SmoothVectors₄ S π) : w.d π' (fun p => T (c p)) = fun p => T (w.d π c p) := by
  funext p
  simp only [Sym.CoefficientSystem.d, Finset.sum_apply, Pi.add_apply, map_sum, map_add, UnitaryBaseChange.SmoothVectorEstimates.matrixTensorOperator_apply, map_smul, Module.End.one_apply,
    DL_map_intertwiner T h (hc _)]
end
section
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {g : Glob G Gf}
  {S : Sym G A ι κ} {w : S.CoefficientSystem δ} {s₀ : G} {θf : Gf → Gf} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)}
  {I : Module.End ℂ M.Y} {I₀ : g.π.E ≃ₗᵢ[ℂ] g.π.E}
abbrev cI (I₀ : g.π.E ≃ₗᵢ[ℂ] g.π.E) (Z : Submodule ℂ g.π.E) : Submodule ℂ g.π.E := Z.comap I₀.toLinearEquiv.toLinearMap
theorem mem_comapIsometry {Z : Submodule ℂ g.π.E} {v} : v ∈ cI I₀ Z ↔ I₀ v ∈ Z := Iff.rfl
variable (hT : g.Th S s₀ θf) (hI : IsCompositionOperator g.𝒩 g.hD g.θ I₀)
include hT hI
theorem closedInvariant_comapIsometry {Z : Submodule ℂ g.π.E} (hZ : g.π.IsClosedInvariant Z) : g.π.IsClosedInvariant (cI I₀ Z) := by
  refine ⟨hZ.1.preimage I₀.continuous, fun x v hv => ?_⟩
  rw [mem_comapIsometry, I_tw g hT hI]
  exact hZ.2 _ _ hv
theorem irrSub_comapIsometry {Z : Submodule ℂ g.π.E} (hZ : g.π.IrrSub Z) : g.π.IrrSub (cI I₀ Z) := by
  have sq := I_sq g hI
  refine ⟨closedInvariant_comapIsometry hT hI hZ.1, ?_, fun W hle hW => ?_⟩
  · obtain ⟨z, zZ, z0⟩ := (Submodule.ne_bot_iff _).1 hZ.2.1
    refine (Submodule.ne_bot_iff _).2 ⟨I₀ z, by rw [mem_comapIsometry, sq]; exact zZ, fun e => z0 ?_⟩
    rw [← sq z, e, map_zero]
  · have hle' : cI I₀ W ≤ Z := fun v hv => by
      have : I₀ (I₀ v) ∈ Z := hle hv
      rwa [sq] at this
    rcases hZ.2.2 (cI I₀ W) hle' (closedInvariant_comapIsometry hT hI hW) with b | b
    · left
      refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
      have : I₀ v ∈ cI I₀ W := by rw [mem_comapIsometry, sq]; exact hv
      rw [b] at this
      rw [← sq v, (Submodule.mem_bot ℂ).1 this, map_zero]
    · right
      refine le_antisymm hle fun v hv => ?_
      have : I₀ v ∈ cI I₀ W := by rw [b]; exact hv
      rw [mem_comapIsometry, sq] at this
      exact this
theorem emb_tw (II : I * I = 1) (Iπ : ∀ x, I * M.π x = M.π (θf x) * I)
    (act : ∀ y, i (I y) = w.sθ (I₀.toLinearEquiv.toLinearMap ∘ₗ (g.π.ρ (g.j1 s₀)).toLinearEquiv.toLinearMap) (i y))
    {N} (hN : IsIrreducibleSubrepresentation M N) {k : Module.End ℂ M.Y} (hk : ∀ y ∈ N, k y ∈ N ∧ ∀ x, k (M.π x y) = M.π (θf x) (k y))
    {y₀} (m0 : y₀ ∈ N) (k0 : k y₀ ≠ 0) {Zs : Submodule ℂ g.π.E} (hZ : g.π.IsClosedInvariant Zs)
    (hE : ∃ e : Module.End ℂ M.Y, ∀ y ∈ N, e y ∈ part g i Zs ∧ (e y = 0 → y = 0) ∧ ∀ x, e (M.π x y) = M.π x (e y)) :
    ∃ e : Module.End ℂ M.Y, ∀ y ∈ N, e y ∈ part g i (cI I₀ Zs) ∧ (e y = 0 → y = 0) ∧
      ∀ x, e (M.π x y) = M.π x (e y) := by
  obtain ⟨e, he⟩ := hE
  have kinj := irr_inj hN k θf (fun x y hy => (hk y hy).2 x) m0 k0
  have II' : ∀ v, I (I v) = v := fun v => LinearMap.congr_fun II v
  have sq := I_sq g hI
  refine ⟨I * e * k, fun y hy => ⟨?_, fun e0 => ?_, fun x => ?_⟩⟩
  · refine (mem_part g).2 fun p => ?_
    have a1 := (mem_part g).1 (he _ (hk y hy).1).1
    show i (I (e (k y))) p ∈ _
    rw [act]
    refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
    show I₀ (I₀ (g.π.ρ (g.j1 s₀) (i (e (k y)) q))) ∈ Zs
    rw [sq]
    exact hZ.2 _ _ (a1 q)
  · have e1 : e (k y) = 0 := by
      have : I (e (k y)) = 0 := e0
      rw [← II' (e (k y)), this, map_zero]
    exact kinj y hy ((he _ (hk y hy).1).2.1 e1)
  · show I (e (k (M.π x y))) = M.π x (I (e (k y)))
    rw [(hk y hy).2 x, (he _ (hk y hy).1).2.2 (θf x)]
    have := LinearMap.congr_fun (Iπ (θf x)) (e (k y))
    rw [θf_θf g hT] at this
    exact this
end
section
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {g : Glob G Gf}
  {S : Sym G A ι κ} {w : S.CoefficientSystem δ} {s₀ : G} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)}
  {I : Module.End ℂ M.Y}
theorem closedX (h : IsHarm g w s₀ M i I) (lg : HasCompactOpenSubgroupBasis Gf) {Z} (hZ : g.π.IrrSub Z) {X} (o : IsArchComponent g X Z)
    (hy : ∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Z) {c} (hc : c ∈ w.RelativeLieCochains (ur X)) (sm : ∀ p, S.SmV (ur X) (c p)) :
    w.d (ur X) c = 0 := by
  obtain ⟨ip, P⟩ := pk' g lg hZ o
  have := P.irr.1
  obtain ⟨T, T0⟩ := exists_ne (0 : JSp X (ur hZ.irreducibleSubrep) g.j1 g.j2)
  have cl := (h.closed Z hZ hy _ (lf_comp_mem_chevalleyEilenbergAlgebra hZ T hc) fun p => ⟨lift_apply_mem hZ T _, (lift_eventually_fixed hZ T).mono fun _ e => e _⟩).2
  have dm := d_map (π := ur X) (π' := g.π1) w (lf hZ T) (fun x v => lf_mem_HomG hZ T x v) (c := c) sm
  funext p
  exact eq_zero_of_lf_eq_zero hZ P T0 (by have := congrFun (dm.symm.trans cl) p; simpa using this)
end
end UnitaryBaseChange.HarmonicDataCorrespondence
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V cP Split LocalOddUnitary chosenPlaceAbove₂)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace RepIsoPigeonhole
theorem repIso_symm₁₀ {H : Type} [Group H] {ρ ρ' : Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun g y => e.injective (by rw [he]; simp)⟩
theorem rtrans {H : Type} [Group H] {a b c : Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep a b) (h' : AutomorphicRepresentationsGL.IsIsomorphicRep b c) : AutomorphicRepresentationsGL.IsIsomorphicRep a c := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, fun g y => by simp [he, hf]⟩
theorem sy {H : Type} [Group H] {ρ ρ' : Rp H} {e : ρ.Y ≃ₗ[ℂ] ρ'.Y} (he : ∀ g y, e (ρ.π g y) = ρ'.π g (e y)) (g : H) (y : ρ'.Y) :
    e.symm (ρ'.π g y) = ρ.π g (e.symm y) := e.injective (by rw [he]; simp)
theorem ne0 {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    (e : A ≃ₗ[ℂ] B) {j : A →ₗ[ℂ] C} (h : j ≠ 0) : j ∘ₗ e.symm.toLinearMap ≠ 0 := fun h' => h (by
  ext y
  simpa using LinearMap.congr_fun h' (e y))
theorem gl_surj {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅]
    [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅) {w : Pl E} (hw : w ∉ Z.SB) :
    Function.Surjective (Z.gl hw) := fun u =>
  ⟨Units.map (Z.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom u, Units.ext (by simp)⟩
theorem mu_anti {n i : ℕ} (hi : i ≤ n) : Antitone (μ3 n i 1 1) := by
  intro p q h
  have h' : (p : ℕ) ≤ q := h
  simp only [μ3]
  split_ifs <;> omega
theorem mu_sum {n i : ℕ} (hi : i ≤ n) : ∑ a, |(μ3 n i 1 1 a : ℝ)| = 2 * i := by
  have h1 : ∀ a : Fin (2 * n + 1), |(μ3 n i 1 1 a : ℝ)| =
      (if (a : ℕ) < i then 1 else 0) + (if 2 * n + 1 ≤ (a : ℕ) + i then 1 else 0) := by
    intro a
    simp only [μ3]
    split_ifs <;> first | omega | simp
  simp only [h1, Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun a => if a < i then (1 : ℝ) else 0),
    Fin.sum_univ_eq_sum_range (fun a => if 2 * n + 1 ≤ a + i then (1 : ℝ) else 0)]
  have e1 : (Finset.range (2 * n + 1)).filter (· < i) = Finset.range i := by
    ext a; simp; omega
  have e2 : (Finset.range (2 * n + 1)).filter (fun a => 2 * n + 1 ≤ a + i) = Finset.Ico (2 * n + 1 - i) (2 * n + 1) := by
    ext a; simp; omega
  rw [← Finset.sum_filter, ← Finset.sum_filter, e1, e2]
  simp
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring
end RepIsoPigeonhole
open RepIsoPigeonhole
theorem directedPigeonhole_holds : DirectedPigeonhole := by
  intro α β _ _ _ f s hs hf
  by_contra hc
  push Not at hc
  choose! a ha using hc
  obtain ⟨M, hM⟩ := (hs.toFinset.image a).exists_le
  have hb := hf M
  exact ha _ hb M (hM _ (Finset.mem_image_of_mem _ (hs.mem_toFinset.2 hb))) rfl
theorem expl : JacquetExponentBound := by
  intro E _ _ _ n v i h1 h2 ρ θ lam c hE hJ hd hg hc
  set g := UnitaryLift.δG (UnitaryLift.omV (chosenPlaceAbove₂ v) n i) with hgd
  set δ := SymplecticTransfer.δnh (chosenPlaceAbove₂ v).1 (μ3 n i 1 1) with hδ
  set q := SymplecticTransfer.qv (chosenPlaceAbove₂ v).1 with hq
  have q0 : 0 ≤ q := by
    rw [hq]; unfold SymplecticTransfer.qv; positivity
  have key := hE _ _ (mu_anti h2) hJ
  rw [mu_sum h2, ← hδ, ← hq] at key
  have hδ0 : 0 < δ := by rw [hd]; positivity
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ0.le, hc, hd] at key
  have e : q ^ (θ * (2 * (i : ℝ))) = (q ^ ((i : ℝ) * θ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0]
    congr 1
    push_cast
    ring
  rw [e] at key
  have hQ : 0 ≤ q ^ ((i : ℝ) * θ) := Real.rpow_nonneg q0 _
  have : ‖lam‖ ^ 2 ≤ (g * q ^ ((i : ℝ) * θ)) ^ 2 := by
    have g0 : g ≠ 0 := hg.ne'
    have e2 : (‖lam‖ / g ^ 2) ^ 2 * (g ^ 2) ^ 2 = ‖lam‖ ^ 2 := by field_simp
    nlinarith [sq_nonneg g, key]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
theorem harmonicCochain_statement_holds : LocalComponentsIsomorphismInvariant := by
  intro E _ _ _ n 𝔅 _ _ _ _ _ Z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => rtrans, fun _ _ => repIso_symm₁₀⟩
  · intro M N w ρ ρ' ⟨s, i, j, j0, jN, jc⟩ h
    have G := AutomorphicRepresentationsGL.CM.good_iso (repIso_symm₁₀ h) ⟨s, i⟩
    obtain ⟨e, he⟩ := h
    exact ⟨G.1, G.2, j ∘ₗ e.symm.toLinearMap, ne0 e j0, fun y => jN _, fun g hg y => by
      simpa [sy he] using jc g hg (e.symm y)⟩
  · intro M N w ρ ρ' ⟨s, i, j, j0, jN, jc⟩ h
    have G := AutomorphicRepresentationsGL.CM.good_iso (repIso_symm₁₀ h) ⟨s, i⟩
    obtain ⟨e, he⟩ := h
    exact ⟨G.1, G.2, j ∘ₗ e.symm.toLinearMap, ne0 e j0, fun y => jN _, fun g hg y => by
      simpa [sy he] using jc g hg (e.symm y)⟩
  · intro M N v hv σ σ' ⟨s, i, j, j0, jN, jc⟩ h
    have G := AutomorphicRepresentationsGL.CM.good_iso (repIso_symm₁₀ h) ⟨s, i⟩
    obtain ⟨e, he⟩ := h
    exact ⟨G.1, G.2, j ∘ₗ e.symm.toLinearMap, ne0 e j0, fun y => jN _, fun g t hg ht y => by
      simpa [sy he] using jc g t hg ht (e.symm y)⟩
  · intro w ρ ρ' σ ⟨hS, d, r, hr, hJ⟩ h
    exact ⟨hS, d, r, rtrans (repIso_symm₁₀ h) hr, hJ⟩
  · intro w hw σ σ'
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e, fun g y => ?_⟩
      obtain ⟨x, rfl⟩ := gl_surj Z hw g
      exact he x y
    · rintro ⟨e, he⟩
      exact ⟨e, fun g y => he _ y⟩
  · intro Pi w σ σ' ⟨G0, j, j0, jN, jc⟩ h
    have G := AutomorphicRepresentationsGL.CM.good_iso (repIso_symm₁₀ h) G0
    obtain ⟨e, he⟩ := h
    exact ⟨G, j ∘ₗ e.symm.toLinearMap, ne0 e j0, fun y => jN _, fun g y => by
      simpa [sy he] using jc g (e.symm y)⟩
end UnitaryBaseChange
end
end
