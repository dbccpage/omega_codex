import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.GeneralLinearFiniteVolume
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.Abstract
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.Symplectic
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FlathNumberField
open SymplecticTransfer Red WhittakerFunctionals
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)} {Γ : Subgroup H}
open CuspFormDecay EisensteinContinuation.K
abbrev pI : GL ι (R × B) →* GL ι R := GeneralLinearGroup.map (RingHom.fst _ _)
abbrev pF : GL ι (R × B) →* GL ι B := GeneralLinearGroup.map (RingHom.snd _ _)
theorem p_ext {a b : GL ι (R × B)} (h : pI a = pI b) (h' : pF a = pF b) : a = b :=
  Units.ext (Matrix.ext fun i j => Prod.ext (congrArg (fun g : GL ι _ => g.val i j) h)
    (congrArg (fun g : GL ι _ => g.val i j) h'))
theorem fin_comm {Y w : GL ι (R × B)} (hY : pF Y = 1) (hw : pI w = 1) : w * Y = Y * w :=
  p_ext (by simp [hw]) (by simp [hY])
theorem rat_fin {S : Set (GL ι (R × B))} (hS : IsCompact S) : {γ : GL ι F | D.rat γ ∈ S}.Finite := by
  have h (i j) := D.disc _ (hS.image (gl_entry_cont i j))
  refine Set.Finite.of_finite_image (f := Units.val) ((Set.Finite.pi' fun i => Set.Finite.pi' (h i)).subset ?_)
    Units.val_injective.injOn
  rintro _ ⟨γ, hγ, rfl⟩ i j
  exact ⟨_, hγ, rfl⟩
theorem IsNormOneEmbedding.fin (X : IsNormOneEmbedding D j Γ) (K : Set H) (hK : IsCompact K) : (K ∩ Γ).Finite :=
  Set.Finite.of_finite_image (f := j) (((rat_fin (D := D) (hK.image X.emb.continuous)).image D.rat).subset (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨γ, e⟩ := (X.gam x).1 hx.2
    exact ⟨γ, ⟨x, hx.1, e.symm⟩, e⟩)) X.emb.injective.injOn
def uA (c : ι) (x : ι × ι → R × B) : GL ι (R × B) := uX c (of fun a b => x (a, b))
variable {c : ι}
theorem radicalElement_add (x y : ι × ι → R × B) : uA c (x + y) = uA c x * uA c y := unipotentOfMatrix_add _ _
theorem radicalElement_zero : uA c (0 : ι × ι → R × B) = 1 := unipotentOfMatrix_zero
theorem continuous_radicalElement : Continuous (uA c : (ι × ι → R × B) → _) :=
  continuous_unipotentOfMatrix.comp (continuous_matrix fun a b => continuous_apply (a, b))
theorem radicalElement_rational (q : ι × ι → F) : uA c (fun p => D.φ (q p)) = D.rat (uX c (of fun a b => q (a, b))) := (map_unipotentOfMatrix D.φ _).symm
theorem radicalElement_mem_radical (x : ι × ι → R × B) : Rad (wc c) (uA c x).val := rad_wc_uX_val _
def ent (u : GL ι (R × B)) : ι × ι → R × B := fun p => u.val p.1 p.2
theorem radicalElement_entries {u : GL ι (R × B)} (h : Rad (wc c) u.val) : uA c (ent u) = u := uX_val_eq_self_of_rad h
variable (j c) in
abbrev ComapUnipotentRadical : Subgroup H := (unipotentRadicalGL (wc c) (R × B)).comap j
theorem IsNormOneEmbedding.isClosed_comap_radical (X : IsNormOneEmbedding D j Γ) : IsClosed (ComapUnipotentRadical j c : Set H) := (isClosed_unipotentRadicalGL _).preimage X.emb.continuous
def IsNormOneEmbedding.mkN (X : IsNormOneEmbedding D j Γ) (u : GL ι (R × B)) (h : Rad (wc c) u.val) : ComapUnipotentRadical j c :=
  ⟨X.mk1 u (D.Ld_eq_zero_of_det_eq_one h.det), by rw [Subgroup.mem_comap, X.j_mk]; exact mem_unipotentRadicalGL.2 h⟩
theorem IsNormOneEmbedding.embedding_mk_radical (X : IsNormOneEmbedding D j Γ) (u) (h : Rad (wc c) u.val) : j (X.mkN u h).1 = u := X.j_mk _ (D.Ld_eq_zero_of_det_eq_one h.det)
theorem IsNormOneEmbedding.isQ (X : IsNormOneEmbedding D j Γ) [Countable Γ] [LocallyCompactSpace (ComapUnipotentRadical j c)] : ∃ ν E, IsQ Γ (ComapUnipotentRadical j c) ν E := by
  have : DiscreteTopology Γ := disc_of_inter X.fin
  obtain ⟨C, c1, c3⟩ := D.cocpt
  choose q hq using c3
  refine WhittakerFunctionals.exists_quotient_measure_of_cocompact (X.isClosed_comap_radical.isClosedEmbedding_subtypeVal.isCompact_preimage (X.emb.isCompact_preimage
    ((isCompact_univ_pi fun _ : ι × ι => c1).image (continuous_radicalElement (c := c))))) fun u => ?_
  refine ⟨X.mkN _ (radicalElement_mem_radical fun p => D.φ (q (ent (j u.1) p))), (X.gam _).2 ⟨_, (radicalElement_rational _).symm.trans (X.embedding_mk_radical _ _).symm⟩,
    (fun p => D.φ (q (ent (j u.1) p))) + ent (j u.1), fun p _ => ?_, ?_⟩
  · rw [Pi.add_apply, add_comm]; exact hq _
  · rw [radicalElement_add, radicalElement_entries (mem_unipotentRadicalGL.1 u.2), Subgroup.coe_mul, map_mul, X.embedding_mk_radical]
theorem approx {N : Set B} {K : Set (R × B)} (hN : N ∈ 𝓝 0) (hK : IsCompact K) : ∃ b : ℝ,
    ∀ x ∈ K, ∃ q : F, (x - D.φ q).2 ∈ N ∧ ‖(x - D.φ q).1‖ ≤ b := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun q : F => {x | (x - D.φ q).2 ∈ interior N})
    (fun q => isOpen_interior.preimage (by fun_prop)) fun x _ => Set.mem_iUnion.2
      (D.dense.exists_mem_open (s := {y | x.2 - y ∈ interior N}) (isOpen_interior.preimage (by fun_prop))
        ⟨x.2, by simpa using mem_interior_iff_mem_nhds.2 hN⟩)
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn (f := fun x => x.1) (by fun_prop)
  refine ⟨b + ∑ q ∈ t, ‖(D.φ q).1‖, fun x hx => ?_⟩
  obtain ⟨q, hq, h⟩ := Set.mem_iUnion₂.1 (ht hx)
  exact ⟨q, interior_subset h, (norm_sub_le x.1 (D.φ q).1).trans (add_le_add (hb x hx)
    (Finset.single_le_sum (f := fun q => ‖(D.φ q).1‖) (fun _ _ => norm_nonneg _) hq))⟩
variable (D) in
theorem reduce (c : ι) {K W : Set (GL ι (R × B))} (hK : IsCompact K) (hKN : ∀ u ∈ K, Rad (wc c) u.val)
    (hW : W ∈ 𝓝 1) : ∃ S : Set (GL ι (R × B)), IsCompact S ∧ (∀ Y ∈ S, Rad (wc c) Y.val ∧ pF Y = 1) ∧
      ∀ u ∈ K, ∃ η, Rad (wc c) (D.rat η).val ∧ ∃ Y ∈ S, ∃ w ∈ W, Rad (wc c) w.val ∧ pI w = 1 ∧ u = D.rat η * Y * w := by
  have := FiniteDimensional.proper_real R
  have h1 : (fun x : ι × ι → B => uA c fun p => ((0 : R), x p)) ⁻¹' W ∈ 𝓝 0 :=
    (continuous_radicalElement.comp (by fun_prop)).continuousAt.preimage_mem_nhds (by
      rwa [show (uA c ∘ fun (x : ι × ι → B) p => ((0 : R), x p)) 0 = 1 from radicalElement_zero])
  rw [nhds_pi] at h1
  obtain ⟨I, N, hN, hI⟩ := Filter.mem_pi'.1 h1
  choose b hB using fun p : ι × ι => approx (D := D) (hN p) (hK.image (f := fun u => ent u p) (gl_entry_cont _ _))
  refine ⟨(fun x : ι × ι → R => uA c fun p => (x p, (0 : B))) '' (Set.univ.pi fun p => Metric.closedBall 0 (b p)),
    (isCompact_univ_pi fun p => isCompact_closedBall _ _).image (continuous_radicalElement.comp (by fun_prop)), ?_, fun u hu => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨radicalElement_mem_radical _, (map_unipotentOfMatrix _ _).trans unipotentOfMatrix_zero⟩
  choose q hq1 hq2 using fun p => hB p _ ⟨u, hu, rfl⟩
  refine ⟨_, radicalElement_rational (D := D) (c := c) q ▸ radicalElement_mem_radical _, _, ⟨fun p => (ent u p - D.φ (q p)).1,
    fun p _ => mem_closedBall_zero_iff.2 (hq2 p), rfl⟩, uA c fun p => (0, (ent u p - D.φ (q p)).2),
    hI fun p _ => hq1 p, radicalElement_mem_radical _, (map_unipotentOfMatrix _ _).trans unipotentOfMatrix_zero, ?_⟩
  rw [← radicalElement_rational (D := D) q, ← radicalElement_add, ← radicalElement_add]
  refine (radicalElement_entries (hKN u hu)).symm.trans (congrArg _ (funext fun p => Prod.ext ?_ ?_)) <;> simp
def matL (g : GL ι (R × B)) : ι → ι → R := fun i j => (g.val i j).1
theorem continuous_archimedeanMatrix₂ : Continuous (matL : GL ι (R × B) → _) :=
  continuous_pi fun i => continuous_pi fun j => (gl_entry_cont i j).fst
def mL (A A' : ι → ι → R) : ι → ι → R := (of A * of A' : Matrix _ _ R)
theorem archimedeanMatrix_mul₂ (g g' : GL ι (R × B)) : matL (g * g') = mL (matL g) (matL g') := by
  funext i j
  simp [matL, mL, Matrix.mul_apply, Prod.fst_sum]
theorem norm_matrixMul_le₂ (A A' : ι → ι → R) : ‖mL A A'‖ ≤ Fintype.card ι * (‖A‖ * ‖A'‖) := mnorm_mul_le (of A) (of A')
theorem matrixMul_sub_left₂ (A A' C : ι → ι → R) : mL (A - A') C = mL A C - mL A' C := Matrix.sub_mul (of A) (of A') (of C)
theorem matrixMul_sub_right (A C C' : ι → ι → R) : mL A (C - C') = mL A C - mL A C' := Matrix.mul_sub (of A) (of C) (of C')
def lL (A : ι → ι → R) : (ι → ι → R) →L[ℝ] (ι → ι → R) := LinearMap.mkContinuous
  { toFun := mL A
    map_add' := fun C C' => Matrix.mul_add (of A) (of C) (of C')
    map_smul' := fun c C => Matrix.mul_smul (of A) c (of C) } (Fintype.card ι * ‖A‖)
  fun C => (norm_matrixMul_le₂ A C).trans_eq (mul_assoc _ _ _).symm
theorem norm_leftMul_le (A : ι → ι → R) : ‖lL A‖ ≤ Fintype.card ι * ‖A‖ := LinearMap.mkContinuous_norm_le _ (by positivity) _
def d1 (g : GL ι (R × B)) : ℝ := ‖matL g - matL (1 : GL ι (R × B))‖
theorem d1_conj (c g : GL ι (R × B)) :
    d1 (c⁻¹ * g * c) ≤ Fintype.card ι * (Fintype.card ι * (‖matL c⁻¹‖ * d1 g) * ‖matL c‖) := by
  have : matL (c⁻¹ * g * c) - matL (1 : GL ι (R × B)) =
      mL (mL (matL c⁻¹) (matL g - matL (1 : GL ι (R × B)))) (matL c) := by
    rw [matrixMul_sub_right, matrixMul_sub_left₂, ← archimedeanMatrix_mul₂, ← archimedeanMatrix_mul₂, ← archimedeanMatrix_mul₂, ← archimedeanMatrix_mul₂]; simp
  rw [d1, this]
  exact (norm_matrixMul_le₂ _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_matrixMul_le₂ _ _) (norm_nonneg _))
    (by positivity))
theorem step_leftMul_archimedeanMatrix (g x : GL ι (R × B)) : st (lL (matL g - matL (1 : GL ι (R × B)))) (matL x) = matL (g * x) := by
  show matL x + mL _ _ = _
  rw [matrixMul_sub_left₂, ← archimedeanMatrix_mul₂, ← archimedeanMatrix_mul₂, one_mul]; abel
theorem nhds_L : Tendsto id (comap (fun g : GL ι (R × B) => (matL g, pF g)) (𝓝 (matL (1 : GL ι (R × B)), 1))) (𝓝 1) := by
  have := FiniteDimensional.complete ℝ R
  set 𝓕 := comap (fun g : GL ι (R × B) => (matL g, pF g)) (𝓝 (matL (1 : GL ι (R × B)), 1))
  have t0 : Tendsto (fun g : GL ι (R × B) => (matL g, pF g)) 𝓕 (𝓝 (matL (1 : GL ι (R × B)), 1)) := tendsto_comap
  obtain ⟨t1, t2⟩ := (Prod.tendsto_iff _ _).1 t0
  have o1 : of (matL (1 : GL ι (R × B))) = 1 := Matrix.ext fun a b => by
    simp only [matL, of_apply, Units.val_one, one_apply]; split_ifs <;> rfl
  have t3 : Tendsto (fun g : GL ι (R × B) => matL g⁻¹) 𝓕 (𝓝 (matL (1 : GL ι (R × B)))) := by
    have c : ContinuousAt (Inv.inv : Matrix ι ι R → _) 1 := continuousAt_matrix_inv _ (by
      rw [det_one]; exact NormedRing.inverse_continuousAt (1 : Rˣ))
    have a : Tendsto (fun g : GL ι (R × B) => of (matL g)) 𝓕 (𝓝 1) := o1 ▸ t1
    have b := c.tendsto.comp a
    rw [inv_one, ← o1] at b
    refine b.congr fun g => Matrix.inv_eq_left_inv ?_
    rw [← o1, ← inv_mul_cancel g, archimedeanMatrix_mul₂]; rfl
  have k : ∀ f : GL ι (R × B) → GL ι (R × B), Tendsto (fun g => matL (f g)) 𝓕 (𝓝 (matL (1 : GL ι (R × B)))) →
      Tendsto (fun g => pF (f g)) 𝓕 (𝓝 1) → Tendsto (fun y => (f y).val) 𝓕 (𝓝 1) := fun f h1 h2 => by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (Prod.tendsto_iff _ _).2
      ⟨tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h1 i) j, ?_⟩
    convert ((gl_entry_cont i j).tendsto _).comp h2 using 2
    · rfl
    simp only [Units.val_one, one_apply]; split_ifs <;> rfl
  exact gl_closedEmb.isInducing.tendsto_nhds_iff.2 ((Prod.tendsto_iff _ _).2
    ⟨k id t1 t2, k (·⁻¹) t3 (by simpa using t2.inv)⟩)
theorem near_L {V : Set (GL ι (R × B))} (hV : V ∈ 𝓝 1) : ∃ δ > (0 : ℝ), ∀ y, pF y = 1 → d1 y ≤ δ → y ∈ V := by
  obtain ⟨U, hU, hUV⟩ := mem_comap.1 (nhds_L hV)
  obtain ⟨U1, h1, U2, h2, e1⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨δ, d0, hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  exact ⟨δ, d0, fun y hy hd => hUV (e1 ⟨hδ (mem_closedBall_iff_norm.2 hd), show pF y ∈ U2 from hy ▸ mem_of_mem_nhds h2⟩)⟩
theorem aT_F (t : ι → ℝ) : pF (aT t : GL ι (R × B)) = 1 :=
  Units.ext ((diagonal_map (map_zero (RingHom.snd R B))).trans diagonal_one)
theorem contract {τ : ι → ℝ} {wt} {Y : GL ι (R × B)} (hY : Rad wt Y.val) {s : ℝ}
    (hs : ∀ x y, wt y < wt x → s ≤ τ x - τ y) : d1 ((aT τ)⁻¹ * Y * aT τ) ≤ Real.exp (-s) * ‖matL Y‖ := by
  have p : 0 ≤ Real.exp (-s) * ‖matL Y‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg p).2 fun x => (pi_norm_le_iff_of_nonneg p).2 fun y => ?_
  show ‖(((aT τ)⁻¹ * Y * aT τ).val x y).1 - ((1 : Matrix ι ι (R × B)) x y).1‖ ≤ _
  rw [aT_conj]
  by_cases hxy : wt y < wt x
  · rw [one_apply_ne (fun e => by simp [e] at hxy), Prod.fst_zero, sub_zero, e_norm]
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith [hs x y hxy])) ((norm_le_pi_norm (matL Y x) y).trans
      (norm_le_pi_norm (matL Y) x)) (norm_nonneg _) (Real.exp_pos _).le
  · rw [hY x y (not_lt.1 hxy), one_apply]
    split_ifs with e
    · subst e; simpa [e_zero] using p
    · simpa using p
theorem conj_U {υ Y : GL ι (R × B)} (h : IsUpperUnitriangularGL υ) (hY : Rad (wc c) Y.val) : Rad (wc c) (υ⁻¹ * Y * υ).val := by
  obtain ⟨wt, hw⟩ := exists_strictAnti ι
  have k : ∀ {x : GL ι (R × B)}, IsUpperUnitriangularGL x → ∀ a b, wc c a < wc c b → x.val a b = 0 := fun hx a b e => by
    have l := (wc_lt_wc_iff.1 e).1.trans_lt (wc_lt_wc_iff.1 e).2
    rw [hx a b l.le, one_apply_ne l.ne']
  exact ConstantTermBlocks.SymplecticTransfer.Rad.conj_par hY (k h) (k ((isUpperUnitriangular_iff_rad hw).2 (mem_unipotentRadicalGL.1 (inv_mem (mem_unipotentRadicalGL.2 ((isUpperUnitriangular_iff_rad hw).1 h))))))
    υ.inv_mul
include D in
theorem exists_J {U : Set (GL ι B)} (hU : U ∈ 𝓝 1) : ∃ J : Subgroup (GL ι B), IsOpen (J : Set (GL ι B)) ∧
    (J : Set (GL ι B)) ⊆ U := by
  let f : GL ι B → (ι × ι) ⊕ (ι × ι) → B := fun g => Sum.elim (fun p => (g.val - 1) p.1 p.2) fun p => ((g⁻¹).val - 1) p.1 p.2
  have fc : Continuous f := continuous_pi fun p => p.rec (fun p => (gl_entry_cont _ _).sub continuous_const)
    fun p => (gl_inv_entry_cont _ _).sub continuous_const
  have t : Tendsto id (comap f (𝓝 0)) (𝓝 (1 : GL ι B)) := by
    have t0 := fun p => tendsto_pi_nhds.1 (tendsto_comap (f := f) (x := 𝓝 0)) p
    refine gl_closedEmb.isInducing.tendsto_nhds_iff.2 ((Prod.tendsto_iff _ _).2 ⟨?_, ?_⟩) <;>
      refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => tendsto_sub_nhds_zero_iff.1 ?_
    exacts [t0 (.inl (a, b)), t0 (.inr (a, b))]
  obtain ⟨V, hV, hVU⟩ := mem_comap.1 (t hU)
  rw [nhds_pi] at hV
  obtain ⟨T, N, hN, hT⟩ := Filter.mem_pi'.1 hV
  obtain ⟨I, Io, IU, Im⟩ := D.idl _ (iInter_mem.2 hN)
  have mul : ∀ x y : Matrix ι ι B, (∀ a b, (x - 1) a b ∈ I) → (∀ a b, (y - 1) a b ∈ I) → ∀ a b, (x * y - 1) a b ∈ I :=
    fun x y hx hy a b => by
      rw [show x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) by noncomm_ring, Matrix.add_apply, Matrix.add_apply,
        mul_apply]
      exact add_mem (add_mem (sum_mem fun e _ => Im _ (hx a e) _ (hy e b)) (hx a b)) (hy a b)
  refine ⟨{ carrier := {g | ∀ p, f g p ∈ I}
            one_mem' := fun p => p.rec (fun p => by simp [f]) fun p => by simp [f]
            mul_mem' := fun {x y} hx hy p => p.rec (fun p => mul _ _ (fun a b => hx (.inl (a, b)))
              (fun a b => hy (.inl (a, b))) _ _) fun p => by
                show ((x * y)⁻¹.val - 1) p.1 p.2 ∈ I
                rw [_root_.mul_inv_rev]
                exact mul _ _ (fun a b => hy (.inr (a, b))) (fun a b => hx (.inr (a, b))) _ _
            inv_mem' := fun {x} hx p => p.rec (fun p => hx (.inr p)) fun p => hx (.inl p) }, ?_,
    fun g hg => hVU (hT fun p _ => mem_iInter.1 (IU (hg p)) p)⟩
  show IsOpen {g | ∀ p, f g p ∈ I}
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun p => Io.preimage ((continuous_apply p).comp fc)
end LocalHarmonicAnalysis.FlathNumberField
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FlathNumberField
open SymplecticTransfer Red WhittakerFunctionals
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)} {Γ : Subgroup H}
variable (D) in
theorem lattice {C : Set B} (hC : IsCompact C) : ∃ (c : ℝ) (r : ℕ), 0 ≤ c ∧ ∀ T ≥ (1 : ℝ),
    {q | ‖(D.φ q).1‖ ≤ T ∧ (D.φ q).2 ∈ C}.Finite ∧ ({q | ‖(D.φ q).1‖ ≤ T ∧ (D.φ q).2 ∈ C}.ncard : ℝ) ≤ c * T ^ r := by
  classical
  have := FiniteDimensional.proper_real R
  let e := (Module.finBasis ℝ R).equivFunL
  let m := ‖e.toContinuousLinearMap‖
  have m0 : 0 ≤ m := norm_nonneg _
  have fN := D.disc _ (((isCompact_closedBall 0 1).image e.symm.continuous).prod
    ((hC.prod hC).image continuous_sub))
  refine ⟨fN.toFinset.card * (2 * m + 3) ^ Module.finrank ℝ R, Module.finrank ℝ R, by positivity, fun T hT => ?_⟩
  have fs : {q | ‖(D.φ q).1‖ ≤ T ∧ (D.φ q).2 ∈ C}.Finite :=
    (D.disc _ ((isCompact_closedBall 0 T).prod hC)).subset fun q h => ⟨mem_closedBall_zero_iff.2 h.1, h.2⟩
  refine ⟨fs, ?_⟩
  let f : F → Fin (Module.finrank ℝ R) → ℤ := fun q i => ⌊e (D.φ q).1 i⌋
  have h1 := Finset.card_le_mul_card_image (f := f) fs.toFinset fN.toFinset.card fun a ha => by
    obtain ⟨q0, h0, rfl⟩ := Finset.mem_image.1 ha
    refine Finset.card_le_card_of_injOn (· - q0) (fun q hq => ?_) fun _ _ _ _ h => sub_left_injective h
    simp only [Finset.coe_filter, Finite.mem_toFinset, mem_setOf_eq] at hq h0
    simp only [Finite.coe_toFinset, mem_setOf_eq, map_sub]
    refine ⟨⟨e ((D.φ q).1 - (D.φ q0).1), mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_),
      e.symm_apply_apply _⟩, ⟨_, _⟩, ⟨hq.1.2, h0.2⟩, rfl⟩
    rw [map_sub]
    exact (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hq.2 i)).le
  have h2 : (fs.toFinset.image f).card ≤ (Fintype.piFinset fun _ : Fin (Module.finrank ℝ R) =>
      Finset.Icc (-(⌈m * T⌉₊ : ℤ)) ⌈m * T⌉₊).card := Finset.card_le_card fun a ha => by
    obtain ⟨q, h0, rfl⟩ := Finset.mem_image.1 ha
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have := abs_le.1 (((norm_le_pi_norm _ i).trans (e.toContinuousLinearMap.le_of_opNorm_le_of_le le_rfl
      (fs.mem_toFinset.1 h0).1)).trans (Nat.le_ceil _))
    exact ⟨Int.le_floor.2 (by exact_mod_cast this.1), by
      exact_mod_cast (Int.floor_le _).trans this.2⟩
  rw [Fintype.card_piFinset_const, Int.card_Icc] at h2
  have h3 : ((((⌈m * T⌉₊ : ℤ) + 1 - -(⌈m * T⌉₊ : ℤ)).toNat : ℕ) : ℝ) ≤ (2 * m + 3) * T := by
    rw [show ((⌈m * T⌉₊ : ℤ) + 1 - -(⌈m * T⌉₊ : ℤ)).toNat = 2 * ⌈m * T⌉₊ + 1 by omega]
    have := (Nat.ceil_lt_add_one (show 0 ≤ m * T by positivity)).le
    push_cast; nlinarith
  rw [Set.ncard_eq_toFinset_card _ fs, mul_assoc, ← mul_pow]
  refine (Nat.cast_le.2 (h1.trans (Nat.mul_le_mul_left _ h2))).trans ?_
  push_cast
  gcongr
variable (D) in
theorem card_rational_points_le_pow {K : Set (GL ι B)} (hK : IsCompact K) : ∃ (c : ℝ) (r : ℕ), 0 ≤ c ∧ ∀ T ≥ (1 : ℝ), ∀ S : Set (GL ι F),
    (∀ γ ∈ S, ‖matL (D.rat γ)‖ ≤ T ∧ pF (D.rat γ) ∈ K) → S.Finite ∧ (S.ncard : ℝ) ≤ c * T ^ r := by
  classical
  obtain ⟨c, r, c0, h⟩ := lattice D (isCompact_iUnion fun a => isCompact_iUnion fun b => hK.image (gl_entry_cont a b))
  refine ⟨c ^ Fintype.card (ι × ι), r * Fintype.card (ι × ι), by positivity, fun T hT S hS => ?_⟩
  obtain ⟨h1, h2⟩ := h T hT
  have m : MapsTo (fun (γ : GL ι F) (p : ι × ι) => γ.val p.1 p.2) S (Fintype.piFinset fun _ : ι × ι => h1.toFinset) :=
    fun γ hγ => Fintype.mem_piFinset.2 fun p => h1.mem_toFinset.2 ⟨((norm_le_pi_norm (matL (D.rat γ) p.1) p.2).trans
      (norm_le_pi_norm _ p.1)).trans (hS γ hγ).1, mem_iUnion₂.2 ⟨p.1, p.2, _, (hS γ hγ).2, rfl⟩⟩
  have i : InjOn (fun (γ : GL ι F) (p : ι × ι) => γ.val p.1 p.2) S := fun a _ b _ e =>
    Units.ext (Matrix.ext fun x y => congrFun e (x, y))
  refine ⟨Finite.of_injOn m i (Finset.finite_toSet _), (Nat.cast_le.2 (ncard_le_ncard_of_injOn _ m i
    (Finset.finite_toSet _))).trans ?_⟩
  rw [ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, ← Set.ncard_eq_toFinset_card _ h1,
    pow_mul, ← mul_pow]
  push_cast
  gcongr
theorem aT_norm {t : ι → ℝ} {h : ℝ} (ht : ∀ i, |t i| ≤ h) : ‖matL (aT t : GL ι (R × B))‖ ≤ Real.exp h :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => by
    show ‖(Matrix.diagonal (fun i => (eA (t i) : R × B)) a b).1‖ ≤ _
    rw [diagonal_apply]
    split_ifs
    · simpa [eA] using (abs_le.1 (ht a)).2
    · simp [(Real.exp_pos h).le]
theorem aT_inv (t : ι → ℝ) : (aT t : GL ι (R × B))⁻¹ = aT (-t) := Units.ext rfl
theorem mat3 (a b c : GL ι (R × B)) {x y z : ℝ} (ha : ‖matL a‖ ≤ x) (hb : ‖matL b‖ ≤ y) (hc : ‖matL c‖ ≤ z) :
    ‖matL (a * b * c)‖ ≤ Fintype.card ι * (Fintype.card ι * (x * y) * z) := by
  have := (norm_nonneg _).trans ha
  have := (norm_nonneg _).trans hb
  rw [archimedeanMatrix_mul₂, archimedeanMatrix_mul₂]
  refine (norm_matrixMul_le₂ _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul ((norm_matrixMul_le₂ _ _).trans ?_) hc (norm_nonneg _)
    (by positivity)) (by positivity))
  gcongr
theorem IsNormOneEmbedding.count (X : IsNormOneEmbedding D j Γ) {Ω : Set H} (hΩ : IsCompact Ω) {ω Y : Set (GL ι (R × B))} (hω : IsCompact ω)
    (hY : IsCompact Y) : ∃ (N : H → ℝ) (b : ℝ) (p : ℕ), 0 ≤ b ∧ (∀ g, 1 ≤ N g) ∧
    (∀ g x, {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.Finite ∧ ({γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.ncard : ℝ) ≤ 1 * N g ^ (1 : ℝ)) ∧
    ∀ g, ∀ υ ∈ ω, ∀ k ∈ Y, ∀ τ h, 0 ≤ h → (∀ i, |τ i| ≤ h) → j g = υ * aT τ * k → N g ≤ b * Real.exp h ^ p := by
  have hO := hΩ.mul hΩ.inv
  let Z : H → Set Γ := fun g => {γ | g⁻¹ * γ.1 * g ∈ Ω * Ω⁻¹}
  have Zf : ∀ g, (Z g).Finite := fun g =>
    ((X.fin _ (hO.image (f := fun x => g * x * g⁻¹) (by fun_prop))).preimage Subtype.val_injective.injOn).subset
      fun γ h => ⟨⟨_, h, by simp [mul_assoc]⟩, γ.2⟩
  have pc : Continuous (pF : GL ι (R × B) → _) := glMap_cont continuous_snd
  have hC := (hω.mul hY).image pc
  obtain ⟨c, r, c0, hc⟩ := card_rational_points_le_pow D ((hC.mul (hO.image (pc.comp X.emb.continuous))).mul hC.inv)
  obtain ⟨m, hm⟩ := (((hω.union hω.inv).union (hY.union hY.inv)).union
    (hO.image X.emb.continuous)).exists_bound_of_continuousOn continuous_archimedeanMatrix₂.continuousOn
  set n : ℝ := (Fintype.card ι : ℝ)
  set A := n * (n * (|m| * 1) * |m|)
  set A' := 1 + n * (n * (A * |m|) * A)
  refine ⟨fun g => max 1 (Z g).ncard, 1 + c * A' ^ r, 2 * r, by positivity, fun g => le_max_left _ _, fun g x => ?_,
    fun g υ hυ k hk τ h h0 hτ e => ?_⟩
  · rcases {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.eq_empty_or_nonempty with z | ⟨γ0, h0⟩
    · simp [z]
    have mp : MapsTo (· * γ0⁻¹) {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω} (Z g) := fun γ h =>
      ⟨_, h, _, Set.inv_mem_inv.2 h0, by simp [mul_assoc]⟩
    have i := (mul_left_injective γ0⁻¹).injOn (s := {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω})
    refine ⟨Finite.of_injOn mp i (Zf g), ?_⟩
    rw [one_mul, Real.rpow_one]
    exact (Nat.cast_le.2 (ncard_le_ncard_of_injOn _ mp i (Zf g))).trans (le_max_right _ _)
  have E1 : 1 ≤ Real.exp h := Real.one_le_exp h0
  have am := fun x hx => (hm x hx).trans (le_abs_self m)
  have b1 : ‖matL (j g)‖ ≤ A * Real.exp h := by
    rw [e]
    exact (mat3 _ _ _ (am _ (.inl (.inl (.inl hυ)))) (aT_norm hτ) (am _ (.inl (.inr (.inl hk))))).trans_eq (by ring)
  have b2 : ‖matL (j g)⁻¹‖ ≤ A * Real.exp h := by
    rw [e, _root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc, aT_inv]
    exact (mat3 _ _ _ (am _ (.inl (.inr (.inr (inv_mem_inv.2 hk))))) (aT_norm (h := h) fun i => by simpa using hτ i)
      (am _ (.inl (.inl (.inr (inv_mem_inv.2 hυ)))))).trans_eq (by ring)
  have pg : pF (j g) ∈ pF '' (ω * Y) := ⟨_, ⟨υ, hυ, k, hk, rfl⟩, by rw [e]; simp [aT_F]⟩
  choose f hf using fun γ : Γ => (X.gam γ.1).1 γ.2
  have fi : Function.Injective f := fun a b e => Subtype.ext (X.emb.injective (by rw [← hf, ← hf, e]))
  have A0 : 0 ≤ n * (n * (A * |m|) * A) := by positivity
  have := (hc (A' * Real.exp h ^ 2) (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ E1)) (f '' Z g) (by
    rintro _ ⟨γ, hγ, rfl⟩
    have e2 : D.rat (f γ) = j g * j (g⁻¹ * γ * g) * (j g)⁻¹ := by rw [hf]; simp [mul_assoc]
    rw [e2]
    refine ⟨(mat3 _ _ _ b1 (am _ (.inr ⟨_, hγ, rfl⟩)) b2).trans ?_, ?_⟩
    · have : 0 ≤ Real.exp h ^ 2 := by positivity
      nlinarith
    · rw [map_mul, map_mul, map_inv]
      exact mul_mem_mul (mul_mem_mul pg ⟨_, hγ, rfl⟩) (inv_mem_inv.2 pg))).2
  rw [ncard_image_of_injective _ fi, mul_pow, ← pow_mul] at this
  have q := one_le_pow₀ (n := 2 * r) E1
  have : 0 ≤ c * A' ^ r := by positivity
  exact max_le (by nlinarith) (by nlinarith)
end LocalHarmonicAnalysis.FlathNumberField
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FlathNumberField
open SymplecticTransfer Red WhittakerFunctionals
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)} {Γ : Subgroup H}
open CuspFormDecay EisensteinContinuation.K
def dL (g : GL ι (R × B)) : ℝ := max (d1 g) (d1 g⁻¹)
theorem IsNormOneEmbedding.bump (X : IsNormOneEmbedding D j Γ) {U : Set H} (hU : U ∈ 𝓝 1) : ∃ a : H → ℝ,
    Ker (ι → ι → R) (pF.comp j).ker (fun g => dL (j g)) (fun g => (a g : ℂ)) ∧ Continuous a ∧ HasCompactSupport a ∧
    (∀ x, 0 ≤ a x) ∧ a 1 ≠ 0 ∧ (∀ x, a x ≠ 0 → x ∈ U) ∧
    ∀ᶠ w in 𝓝 (1 : GL ι (R × B)), pI w = 1 → ∀ y z, j y = w → a (y⁻¹ * z) = a z := by
  obtain ⟨W, hW, W1⟩ := exists_compact_mem_nhds (1 : H)
  have ind : ∀ V ∈ 𝓝 (1 : H), ∃ V' ∈ 𝓝 (1 : GL ι (R × B)), j ⁻¹' V' ⊆ V := fun V hV => by
    rw [X.emb.isInducing.nhds_eq_comap, map_one] at hV; exact mem_comap.1 hV
  obtain ⟨V, hV, hVU⟩ := ind _ (inter_mem hU W1)
  obtain ⟨U', hU', hUV⟩ := mem_comap.1 (nhds_L hV)
  obtain ⟨U1, h1, U2, h2, e1⟩ := mem_nhds_prod_iff.1 hU'
  obtain ⟨J, Jo, hJ⟩ := exists_J (D := D) h2
  obtain ⟨f, f1, -, f3, f4, f5⟩ := exists_contDiff_tsupport_subset (n := ⊤) h1
  have pc : Continuous (pF : GL ι (R × B) → _) := glMap_cont continuous_snd
  let b : H → ℝ := fun g => (J : Set _).indicator 1 (pF (j g))
  have bJ : ∀ y z, pF (j y) ∈ J → b (y * z) = b z := fun y z hy => by
    simp only [b, map_mul]
    by_cases hx : pF (j z) ∈ J
    · rw [Set.indicator_of_mem (J.mul_mem hy hx), Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem (fun h => hx ((J.mul_mem_cancel_left hy).1 h)), Set.indicator_of_notMem hx]
  have b01 : ∀ g, b g = 0 ∨ b g = 1 := fun g => by by_cases h : pF (j g) ∈ J <;> simp [b, h]
  have mc := continuous_archimedeanMatrix₂.comp X.emb.continuous
  have ac : Continuous fun g => f (matL (j g)) * b g := (f3.continuous.comp mc).mul
    ((IsClopen.continuous_indicator ⟨J.isClosed_of_isOpen Jo, Jo⟩ continuous_const).comp (pc.comp X.emb.continuous))
  have sub : ∀ x, f (matL (j x)) * b x ≠ 0 → x ∈ U ∩ W := fun x hx =>
    hVU (hUV (e1 ⟨f1 (subset_tsupport _ (left_ne_zero_of_mul hx)),
      hJ (Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul hx))⟩))
  have as : HasCompactSupport fun g => f (matL (j g)) * b g :=
    HasCompactSupport.intro hW fun x hx => not_not.1 fun h => hx (sub x h).2
  refine ⟨_, ⟨Complex.continuous_ofReal.comp ac, as.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp), fun V hV => ?_,
    fun g => matL (j g), fun g => lL (matL (j g) - matL (1 : GL ι (R × B))), Fintype.card ι, 1, fun x => (f x : ℂ),
    fun g => (b g : ℂ), mc, by positivity, fun g x => by simp only [step_leftMul_archimedeanMatrix, map_mul],
    fun g => (norm_leftMul_le _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)),
    Complex.ofRealCLM.contDiff.comp f3, fun g => by rcases b01 g with h | h <;> simp [h], fun y hy g => by
      simp only [bJ y g (by rw [show pF (j y) = 1 from hy]; exact one_mem _), Complex.ofReal_mul]⟩, ac, as,
    fun x => mul_nonneg (f4 ⟨_, rfl⟩).1 (by rcases b01 x with h | h <;> simp [h]), by simp [f5, b],
    fun x hx => (sub x hx).1, ?_⟩
  · obtain ⟨V', a, b⟩ := ind V hV
    obtain ⟨δ, d0, hδ⟩ := near_L a
    exact ⟨δ, d0, fun y hy hd => b (hδ _ hy (le_trans (by simp [dL]) hd))⟩
  filter_upwards [(pc.tendsto' 1 1 (map_one _)).eventually (Jo.mem_nhds J.one_mem)] with w hw h1 y z e
  have : matL (j (y⁻¹ * z)) = matL (j z) := by
    have : pI (j (y⁻¹ * z)) = pI (j z) := by simp [e, h1]
    funext a b
    exact congrArg (fun g : GL ι _ => g.val a b) this
  simp only [this, bJ y⁻¹ z (by rw [map_inv, map_inv, e]; exact inv_mem hw)]
theorem IsNormOneEmbedding.smoother (X : IsNormOneEmbedding D j Γ) (P : KD D ι) [Countable Γ] (μ : Measure H) [μ.IsHaarMeasure] {S : Set H}
    (hS : IsFundamentalDomain Γ S μ) {𝒩 : Set (Subgroup H)} (h𝒩 : ∀ c, (∃ b, c < b) → ComapUnipotentRadical j c ∈ 𝒩) :
    Smoother Γ 𝒩 μ S := by
  refine smoother_of fun U hU => ?_
  obtain ⟨a, ka, ac, as, a0, a1, aU, aw⟩ := X.bump hU
  refine ⟨a, ac, as, a0, a1, aU, fun φ hφ => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨_, fun g => by rw [X.emb.injective (Subsingleton.elim (j g) (j 1))]⟩
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨ω, E, c, r, hω, hE, hU, h4⟩ := X.sieg P
  have hΩ := (hE.image continuous_dU).mul P.cpt
  set Ω := dU '' E * (P.K : Set (GL ι (R × B)))
  obtain ⟨K2, hK2, Hc⟩ := core (μ := μ) ka (MonoidHom.id H) continuous_id
  obtain ⟨N, B1, p, B10, N1, Nc, hB1⟩ := X.count hK2 hω hΩ
  obtain ⟨C, ρ, hC⟩ := lintegral_local_le_height_pow_of_memL2 hS hφ.1 hφ.2.1 hφ.2.2.1 N1 hK2 Nc
  set n := Fintype.card ι
  set D' := |r| + n * (2 * n * |c|)
  obtain ⟨J, hJ⟩ := exists_nat_ge (((n * p : ℕ) : ℝ) * (|ρ| + (0 : ℕ)))
  obtain ⟨b, b0, Hc⟩ := Hc J
  have Hg := fun g => Hc φ hφ.1 g _ (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg (zero_le_one.trans (N1 g)) _))
    ((hC g).trans (ofReal_mono (N1 _)))
  have key : ∀ c0 : ι, (∃ b, c0 < b) → ∃ B', ∀ g : H, ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ τ s, j g = υ * aT τ * k →
      0 ≤ s → (∀ i, |τ i| ≤ D' + n * s) → (∀ a b, a ≤ c0 → c0 < b → s ≤ τ a - τ b) →
      ‖cv μ (fun x => (a x : ℂ)) φ g‖ * N g ^ 0 ≤ B' := fun c0 hc0 => by
    have : LocallyCompactSpace (ComapUnipotentRadical j c0) := locallyCompactSpace_closed_subgroup X.isClosed_comap_radical
    obtain ⟨ν, E', q⟩ := X.isQ (c := c0)
    obtain ⟨K, hK, hEK⟩ := q.2.2.2
    obtain ⟨T, hT, hTN, hred⟩ := reduce D c0 (hK.image (X.emb.continuous.comp continuous_subtype_val))
      (by rintro _ ⟨u, -, rfl⟩; exact mem_unipotentRadicalGL.1 u.2) (conj_unif' hω (conj_unif' hΩ aw))
    obtain ⟨R0, hR0⟩ := (hω.prod (hT.union hT.inv)).exists_bound_of_continuousOn
      (f := fun p => matL (p.1⁻¹ * p.2 * p.1)) (continuous_archimedeanMatrix₂.comp (by fun_prop)).continuousOn
    obtain ⟨R1, hR1⟩ := (hΩ.union hΩ.inv).exists_bound_of_continuousOn continuous_archimedeanMatrix₂.continuousOn
    set c3 : ℝ := n * (n * (|R1| * |R0|) * |R1|) with hc3
    refine ⟨_, fun g υ hυ k hk τ s eg s0 hH hs => arith (t := 1) (a := Real.exp s) (c3 := c3) (c := n * p)
      (J := J + 1) (B1 := B1 * Real.exp D' ^ p) one_pos (Real.one_le_exp s0) (N1 _) ?_ b0 (by positivity)
      (abs_nonneg _) (abs_nonneg _) (by push_cast at hJ ⊢; linarith) ((Hg g).2 _ _ ν E' {Y | j Y.1 ∈ T} _ q
        (by positivity) hφ.2.1 (hφ.2.2.2 _ (h𝒩 c0 hc0) ν E' q) (fun Y hY => ⟨?_, ?_⟩) fun u hu => ?_)⟩
    · refine (hB1 g υ hυ k hk τ _ (by positivity) hH eg).trans_eq ?_
      rw [Real.exp_add, Real.exp_nat_mul, mul_pow, ← pow_mul, mul_assoc]
    · show pF (j (g⁻¹ * Y.1 * g)) = 1
      simp [(hTN _ hY).2]
    · have k1 : ∀ Z ∈ T ∪ T⁻¹, Rad (wc c0) Z.val → d1 ((j g)⁻¹ * Z * j g) ≤ c3 / Real.exp s := fun Z h1 h2 => by
        have b0 := (contract (conj_U (hU υ hυ) h2) fun x y h => hs x y (wc_lt_wc_iff.1 h).1 (wc_lt_wc_iff.1 h).2).trans
          (mul_le_mul_of_nonneg_left ((hR0 (υ, Z) ⟨hυ, h1⟩).trans (le_abs_self _)) (Real.exp_pos _).le)
        have b1 := (hR1 k (.inl hk)).trans (le_abs_self _)
        have b2 := (hR1 k⁻¹ (.inr (by simpa using hk))).trans (le_abs_self _)
        have : 0 ≤ d1 ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) := norm_nonneg _
        rw [show (j g)⁻¹ * Z * j g = k⁻¹ * ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) * k by rw [eg]; group]
        calc _ ≤ _ := d1_conj k _
          _ ≤ n * (n * (|R1| * (Real.exp (-s) * |R0|)) * |R1|) := by gcongr
          _ = _ := by rw [hc3, Real.exp_neg]; ring
      simp only [MonoidHom.id_apply, map_inv, map_mul, dL, inv_inv]
      refine max_le ?_ (k1 _ (.inl hY) (mem_unipotentRadicalGL.1 Y.2))
      simpa [mul_assoc] using k1 (j Y.1)⁻¹ (.inr (by simpa using hY)) (mem_unipotentRadicalGL.1 (inv_mem Y.2))
    · obtain ⟨η, h1, Y, h2, w, h3, h4, h5, h6⟩ := hred _ ⟨u, hEK hu, rfl⟩
      refine ⟨X.mkN _ h1, (X.gam _).2 ⟨η, (X.embedding_mk_radical _ _).symm⟩, X.mkN Y (hTN Y h2).1, by
        rwa [mem_setOf_eq, X.embedding_mk_radical], X.mkN w h4, fun Y' hY' => Subtype.ext (X.emb.injective ?_), fun z => ?_,
        Subtype.ext (X.emb.injective ?_)⟩
      · simp only [Subgroup.coe_mul, map_mul, X.embedding_mk_radical]; exact fin_comm (hTN _ hY').2 h5
      · have h7 : pI (υ⁻¹ * w * υ) = 1 := by simp [h5]
        refine congrArg _ (h3 υ hυ k hk (by simp [h5]) _ z ?_)
        simp only [MonoidHom.id_apply, map_inv, map_mul, X.embedding_mk_radical]
        rw [show (j g)⁻¹ * w * j g = k⁻¹ * ((aT τ)⁻¹ * ((υ⁻¹ * w * υ) * aT τ)) * k by rw [eg]; group,
          fin_comm (aT_F τ) h7, inv_mul_cancel_left]
      · simp only [Subgroup.coe_mul, map_mul, X.embedding_mk_radical]; exact h6
  choose! B' hB' using key
  obtain ⟨B2, h2⟩ := (Set.finite_range B').bddAbove
  refine ⟨max B2 (b * 1 ^ 0 * |C| * (B1 * Real.exp D' ^ p) ^ (|ρ| + (0 : ℕ)) *
    (1 : ℝ) ^ (((0 : ℕ) : ℝ) * (|ρ| + (0 : ℕ)) - (0 : ℕ))), fun g => ?_⟩
  obtain ⟨γ, hγ, υ, hυ, τ, d, hd, k, hk, ht, hr, e1⟩ := h4 g
  have eφ : ∫ x, (a x : ℂ) * φ (g * x) ∂μ = cv μ (fun x => (a x : ℂ)) φ (γ * g) := by
    simp only [cv, mul_assoc, hφ.2.1 γ hγ]
  have kΩ : dU d * k ∈ Ω := ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  rw [eφ, ← mul_one ‖_‖, ← pow_zero (N (γ * g))]
  rcases comb (monoEquivOfFin ι rfl) (abs_nonneg c) (abs_nonneg r)
    (fun a b h => (neg_le_neg (le_abs_self c)).trans (ht a b h.le)) (hr.trans (le_abs_self r))
    with h | ⟨c0, hc0, s, s0, h3, h4⟩
  · exact le_max_of_le_right (arith (t := 1) (a := 1) (c3 := 1) (c := 0) (J := 0) (B1 := B1 * Real.exp D' ^ p)
      one_pos le_rfl (N1 _) (by rw [pow_zero, mul_one]; exact hB1 _ υ hυ _ kΩ τ _ (by positivity) h e1) b0 zero_le_one
      (abs_nonneg C) (abs_nonneg ρ) (by simp) (by simpa using (Hg (γ * g)).1))
  · exact le_max_of_le_left ((hB' c0 hc0 _ υ hυ _ kΩ τ s e1 s0 h3 h4).trans (h2 ⟨c0, rfl⟩))
end LocalHarmonicAnalysis.FlathNumberField
end
end
