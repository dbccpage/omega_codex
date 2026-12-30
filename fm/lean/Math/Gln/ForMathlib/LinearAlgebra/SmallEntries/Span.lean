import Gln.ForMathlib.Height.Linear
import Gln.ForMathlib.LinearAlgebra.Integral.Projection
import Gln.ForMathlib.LinearAlgebra.BaseChange.RealSpan
import Gln.ForMathlib.LinearAlgebra.SmallEntries.Matrix

open Matrix

namespace Submodule

variable {ι κ : Type*}

def IsSpannedBelow (U : Submodule ℚ (ι → ℚ)) (X : ℝ) : Prop :=
  U ≤ Submodule.span ℚ {x ∈ U | ∃ a : ι → ℤ, x = (↑) ∘ a ∧ ∀ i, (|a i| : ℝ) ≤ X}

variable {U V : Submodule ℚ (ι → ℚ)} {X Y : ℝ} {σ : GrowthScale} {s : ℕ}

theorem isSpannedBelow_span {S : Set (ι → ℤ)} (small : ∀ a ∈ S, ∀ i, (|a i| : ℝ) ≤ X) :
    (span ℚ ((fun a => ((↑) ∘ a : ι → ℚ)) '' S)).IsSpannedBelow X := by
  apply span_mono
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨subset_span ⟨a, ha, rfl⟩, a, rfl, small a ha⟩

theorem isSpannedBelow_span_of_nsmul {S : Set (ι → ℚ)} {X : ℕ}
    (small : ∀ x ∈ S, ∃ d > 0, ∃ a : ι → ℤ, (↑) ∘ a = d • x ∧ ∀ i, (a i).natAbs ≤ X) :
    (span ℚ S).IsSpannedBelow X := by
  refine span_le.2 fun x hx ↦ ?_
  obtain ⟨d, pos, a, eq, a_le⟩ := small x hx
  rw [SetLike.mem_coe, ← smul_mem_iff _ (s := (d : ℚ)) (by positivity), Nat.cast_smul_eq_nsmul]
  exact subset_span ⟨nsmul_mem (subset_span hx) d, a, eq.symm, fun i ↦
    Int.natAbs_le_iff_abs_cast_le.1 (a_le i)⟩

theorem IsSpannedBelow.exists_eq_span (hU : U.IsSpannedBelow X) :
    ∃ S : Set (ι → ℤ), (∀ a ∈ S, ∀ i, (|a i| : ℝ) ≤ X) ∧
      U = span ℚ ((fun a => ((↑) ∘ a : ι → ℚ)) '' S) := by
  refine ⟨{a | (↑) ∘ a ∈ U ∧ ∀ i, (|a i| : ℝ) ≤ X}, fun a ha => ha.2, le_antisymm ?_ ?_⟩
  · refine le_trans hU (span_mono ?_)
    rintro _ ⟨mem, a, rfl, small⟩
    exact ⟨a, ⟨mem, small⟩, rfl⟩
  · exact span_le.mpr (Set.image_subset_iff.mpr fun a ha => ha.1)

theorem IsSpannedBelow.mono (hU : U.IsSpannedBelow X) (le : X ≤ Y) : U.IsSpannedBelow Y := by
  refine le_trans hU (span_mono ?_)
  rintro x ⟨mem, a, rfl, small⟩
  exact ⟨mem, a, rfl, fun i => (small i).trans le⟩

theorem isSpannedBelow_sSup {S : Set (Submodule ℚ (ι → ℚ))} (small : ∀ U ∈ S, U.IsSpannedBelow X) :
    (sSup S).IsSpannedBelow X :=
  sSup_le fun U hU => (small U hU).trans (span_mono fun _ hx => ⟨le_sSup hU hx.1, hx.2⟩)

theorem IsSpannedBelow.sup (hU : U.IsSpannedBelow X) (hV : V.IsSpannedBelow X) :
    (U ⊔ V).IsSpannedBelow X := by
  simpa using isSpannedBelow_sSup (S := {U, V}) (by simp [hU, hV])

theorem isSpannedBelow_bot : (⊥ : Submodule ℚ (ι → ℚ)).IsSpannedBelow X := bot_le

theorem IsSpannedBelow.map_of_forall (hU : U.IsSpannedBelow X) (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ)
    (small : ∀ a : ι → ℤ, (∀ i, (|a i| : ℝ) ≤ X) →
      ∃ c : κ → ℤ, f ((↑) ∘ a) = (↑) ∘ c ∧ ∀ k, (|c k| : ℝ) ≤ Y) :
    (U.map f).IsSpannedBelow Y := by
  refine map_le_iff_le_comap.mpr (hU.trans (span_le.mpr ?_))
  rintro _ ⟨mem, a, rfl, ha⟩
  exact subset_span ⟨mem_map_of_mem mem, small a ha⟩

theorem IsSpannedBelow.map_funLeft (hU : U.IsSpannedBelow X) (e : κ → ι) :
    (U.map (LinearMap.funLeft ℚ ℚ e)).IsSpannedBelow X :=
  hU.map_of_forall _ fun a small ↦ ⟨a ∘ e, rfl, fun k ↦ small (e k)⟩

theorem IsSpannedBelow.sum {V : Submodule ℚ (κ → ℚ)} (hU : U.IsSpannedBelow X)
    (hV : V.IsSpannedBelow X) (nonneg : 0 ≤ X) :
    (U.comap (.funLeft ℚ ℚ Sum.inl) ⊓ V.comap (.funLeft ℚ ℚ Sum.inr)).IsSpannedBelow X := by
  let e := (LinearEquiv.sumArrowLequivProdArrow ι κ ℚ ℚ).symm.toLinearMap
  have left : (U.map (e ∘ₗ .inl ..)).IsSpannedBelow X := hU.map_of_forall _ fun a small ↦
    ⟨Sum.elim a 0, by simp [e, funext_iff], by simp [small, nonneg]⟩
  have right : (V.map (e ∘ₗ .inr ..)).IsSpannedBelow X := hV.map_of_forall _ fun a small ↦
    ⟨Sum.elim 0 a, by simp [e, funext_iff], by simp [small, nonneg]⟩
  have sup_eq := calc U.map (e ∘ₗ .inl ..) ⊔ V.map (e ∘ₗ .inr ..)
    _ = (U.prod V).map e := by rw [LinearMap.prod_eq_sup_map, map_sup, map_comp, map_comp]
    _ = U.comap (.funLeft ℚ ℚ Sum.inl) ⊓ V.comap (.funLeft ℚ ℚ Sum.inr) :=
      map_equiv_eq_comap_symm ..
  exact sup_eq ▸ left.sup right

theorem IsSpannedBelow.map₂ {μ : Type*} {V : Submodule ℚ (κ → ℚ)} {Z : ℝ} (hU : U.IsSpannedBelow X)
    (hV : V.IsSpannedBelow Y) (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ) →ₗ[ℚ] μ → ℚ)
    (small : ∀ (a : ι → ℤ) (b : κ → ℤ), (∀ i, (|a i| : ℝ) ≤ X) → (∀ j, (|b j| : ℝ) ≤ Y) →
      ∃ c : μ → ℤ, f ((↑) ∘ a) ((↑) ∘ b) = (↑) ∘ c ∧ ∀ k, (|c k| : ℝ) ≤ Z) :
    (Submodule.map₂ f U V).IsSpannedBelow Z := by
  refine (map₂_le_map₂ hU hV).trans ?_
  rw [map₂_span_span]
  apply span_mono
  rintro _ ⟨_, ⟨mem_U, a, rfl, ha⟩, _, ⟨mem_V, b, rfl, hb⟩, rfl⟩
  exact ⟨apply_mem_map₂ f mem_U mem_V, small a b ha hb⟩

variable [Fintype ι]

theorem isSpannedBelow_top : (⊤ : Submodule ℚ (ι → ℚ)).IsSpannedBelow 1 := by
  classical
  refine (Pi.basisFun ℚ ι).span_eq.ge.trans (span_mono (Set.range_subset_iff.2 fun i ↦ ?_))
  refine ⟨trivial, Pi.single i 1, by simp [funext_iff, Pi.single_apply], fun j ↦ ?_⟩
  by_cases eq : j = i <;> simp [eq]

theorem IsSpannedBelow.comap_funLeft {W : Submodule ℚ (κ → ℚ)} (hW : W.IsSpannedBelow X)
    (one_le : 1 ≤ X) {e : κ → ι} (injective : Function.Injective e) :
    (W.comap (LinearMap.funLeft ℚ ℚ e)).IsSpannedBelow X := by
  classical
  let f := ((Equiv.ofInjective e injective).sumCongr (.refl _)).trans (.sumCompl _)
  convert (hW.sum (isSpannedBelow_top.mono one_le) (zero_le_one.trans one_le)).map_funLeft f.symm
  symm
  rw [comap_top, inf_top_eq]
  exact map_equiv_eq_comap_symm (.funCongrLeft ℚ ℚ f.symm) _

theorem IsSpannedBelow.map (hU : U.IsSpannedBelow (σ s)) (card : Fintype.card ι ≤ σ.dim s)
    {A : Matrix κ ι ℤ} (small : ∀ i j, (|A i j| : ℝ) ≤ σ s) :
    (U.map (A.map ((↑) : ℤ → ℚ)).mulVecLin).IsSpannedBelow (σ (s + 2)) :=
  hU.map_of_forall _ fun a a_small ↦ ⟨A *ᵥ a, (A.intCast_comp_mulVec a).symm, fun i ↦ by small⟩

theorem exists_nat_isSpannedBelow (U : Submodule ℚ (ι → ℚ)) : ∃ X : ℕ, U.IsSpannedBelow X := by
  obtain ⟨S, rfl⟩ := IsNoetherian.noetherian U
  choose d pos a eq using exists_intCast_eq_nsmul (ι := ι)
  obtain ⟨X, le⟩ := Finite.exists_le fun p : S × ι ↦ (a p.1 p.2).natAbs
  refine ⟨X, isSpannedBelow_span_of_nsmul fun x hx ↦ ?_⟩
  exact ⟨d x, pos x, a x, eq x, fun i ↦ le (⟨x, hx⟩, i)⟩

theorem IsSpannedBelow.exists_matrix_range_mulVecLin_eq (hU : U.IsSpannedBelow X) :
    ∃ r ≤ Fintype.card ι, ∃ B : Matrix ι (Fin r) ℤ, (∀ i j, (|B i j| : ℝ) ≤ X) ∧
      (B.map (↑)).mulVecLin.range = U ∧ (B.map ((↑) : ℤ → ℚ)).mulVec.Injective := by
  obtain ⟨S, small, rfl⟩ := hU.exists_eq_span
  obtain ⟨v, mem_image, span_eq, independent⟩ :=
    exists_fun_fin_finrank_span_eq ℚ ((fun a => ((↑) ∘ a : ι → ℚ)) '' S)
  choose a mem cast_eq using mem_image
  obtain rfl := funext cast_eq
  exact ⟨_, by simpa using independent.fintype_card_le_finrank, (of a)ᵀ,
    fun i j ↦ small _ (mem j) i, (range_mulVecLin _).trans span_eq,
    mulVec_injective_iff.2 independent⟩

theorem _root_.Matrix.realSpan_range_intCast {ι κ : Type*} [Fintype κ] (B : Matrix ι κ ℤ) :
    (LinearMap.range (B.map ((↑) : ℤ → ℚ)).mulVecLin).realSpan =
      LinearMap.range (B.map ((↑) : ℤ → ℝ)).mulVecLin := by
  simp [LinearMap.range_eq_map, Submodule.realSpan_map, -Submodule.map_top, Function.comp_def]

theorem IsSpannedBelow.exists_square_matrix_span_rows_eq (hU : U.IsSpannedBelow X)
    (nonneg : 0 ≤ X) :
    ∃ A : Matrix ι ι ℤ, (∀ i j, (|A i j| : ℝ) ≤ X) ∧
      span ℚ (Set.range fun i => ((↑) ∘ A i : ι → ℚ)) = U := by
  obtain ⟨A, mem, spans⟩ := exists_span_image_le (a := 0) (ψ := fun a ↦ ((↑) ∘ a : ι → ℚ))
    (A := {a : ι → ℤ | (↑) ∘ a ∈ U ∧ ∀ i, (|a i| : ℝ) ≤ X})
    (by simp [nonneg, Function.comp_def, ← Pi.zero_def])
  refine ⟨A, fun i ↦ (mem i).2, span_eq_of_le U (Set.range_subset_iff.2 fun i ↦ (mem i).1)
    (hU.trans ((span_mono ?_).trans spans))⟩
  rintro _ ⟨hx, a, rfl, small⟩
  exact ⟨a, ⟨hx, small⟩, rfl⟩

theorem encard_isSpannedBelow_le (card : Fintype.card ι ≤ σ.dim s) :
    {U : Submodule ℚ (ι → ℚ) | U.IsSpannedBelow (σ s)}.encard ≤ σ (s + 4) := by
  classical
  obtain ⟨T, card_le, mem⟩ := exists_finset_card_le_forall_mem_of_abs_le card
  let rowSpan (A : Matrix ι ι ℤ) := span ℚ (Set.range fun i => ((↑) ∘ A i : ι → ℚ))
  calc _ ≤ (rowSpan '' T).encard := Set.encard_le_encard fun U hU =>
        have ⟨A, small, span_eq⟩ :=
          IsSpannedBelow.exists_square_matrix_span_rows_eq hU (Nat.cast_nonneg _)
        ⟨A, mem A small, span_eq⟩
    _ ≤ (T : Set (Matrix ι ι ℤ)).encard := Set.encard_image_le _ _
    _ ≤ σ (s + 4) := by simpa using card_le

theorem finite_setOf_isSpannedBelow (X : ℝ) :
    {U : Submodule ℚ (ι → ℚ) | U.IsSpannedBelow X}.Finite := by
  have few := encard_isSpannedBelow_le (GrowthScale.le_dim_slowest (Fintype.card ι) ⌈X⌉₊ 0)
  exact (Set.finite_of_encard_le_coe few).subset fun U hU =>
    IsSpannedBelow.mono hU (Nat.ceil_le.1 (GrowthScale.le_slowest _ _ 0))

theorem le_span_of_mem_iff_mulVec_eq_zero {K : Type*} [Field K] {U : Submodule K (ι → K)}
    {A : Matrix κ ι ℤ} (card : Fintype.card ι ≤ σ.dim s) (small : ∀ k i, (|A k i| : ℝ) ≤ σ s)
    (mem_iff : ∀ x, x ∈ U ↔ A.map (↑) *ᵥ x = 0) :
    U ≤ span K {x ∈ U | ∃ a : ι → ℤ, x = (↑) ∘ a ∧ ∀ i, (|a i| : ℝ) ≤ σ (s + 3)} := fun x hx ↦ by
  classical
  let φ := Int.castRingHom K
  obtain ⟨p, det_ne, solution⟩ := (A.map φ).exists_mulVec_adjugate_eq_zero
  let G := A.completion p
  have G_le : ∀ i j, (|G i j| : ℝ) ≤ σ s :=
    A.completion_apply_mem p (T := {a | (|a| : ℝ) ≤ σ s}) (by simp) (by simp [σ.one_le]) small
  have adjugate_le (i j) : (|G.adjugate i j| : ℝ) ≤ σ (s + 2) :=
    congr(|$((Int.castRingHom ℝ).map_adjugate G) i j|).trans_le (σ.abs_adjugate_le card G_le i j)
  have integral (j) : ((A.map φ).completion p).adjugate.col j = (↑) ∘ G.adjugate.col j := by
    rw [completion_map, ← φ.map_adjugate]
    rfl
  rw [← smul_mem_iff _ det_ne, (A.map φ).det_completion_smul p ((mem_iff x).1 hx)]
  refine sum_smul_mem _ _ fun j unit ↦ subset_span ⟨?_, _, integral j, fun i ↦ ?_⟩
  · exact (mem_iff _).2 (solution j (by simpa using unit))
  · exact (adjugate_le i j).trans (by small)

abbrev dotOrthogonal {R : Type*} [CommRing R] (N : Submodule R (ι → R)) : Submodule R (ι → R) :=
  N.orthogonalBilin (dotProductBilin R R)

theorem dotOrthogonal_dotOrthogonal_of_field {K : Type*} [Field K] (W : Submodule K (ι → K)) :
    W.dotOrthogonal.dotOrthogonal = W :=
  have symm : (dotProductBilin K K (m := ι)).IsRefl := fun x y => by simp [dotProduct_comm]
  LinearMap.BilinForm.orthogonal_orthogonal
    (symm.nondegenerate_iff_separatingLeft.2 fun x => dotProduct_eq_zero x) symm W

theorem IsSpannedBelow.dotOrthogonal (hU : U.IsSpannedBelow (σ s))
    (card : Fintype.card ι ≤ σ.dim s) : U.dotOrthogonal.IsSpannedBelow (σ (s + 3)) := by
  obtain ⟨S, small, rfl⟩ := hU.exists_eq_span
  exact le_span_of_mem_iff_mulVec_eq_zero (A := of fun a : S ↦ a.1) card (fun a ↦ small a a.2)
    fun x ↦ mem_orthogonalBilin_span.trans <|
      Set.forall_mem_image.trans (.symm (funext_iff.trans Subtype.forall))

theorem IsSpannedBelow.inf (hU : U.IsSpannedBelow (σ s)) (hV : V.IsSpannedBelow (σ s))
    (card : Fintype.card ι ≤ σ.dim s) : (U ⊓ V).IsSpannedBelow (σ (s + 6)) := by
  simpa only [orthogonalBilin_sup, dotOrthogonal_dotOrthogonal_of_field] using
    ((hU.dotOrthogonal card).sup (hV.dotOrthogonal card)).dotOrthogonal (by small)

theorem IsSpannedBelow.inf_pi_bot (hU : U.IsSpannedBelow (σ s)) (card : Fintype.card ι ≤ σ.dim s)
    (T : Set ι) : (U ⊓ pi T fun _ => ⊥).IsSpannedBelow (σ (s + 6)) := by
  have coordinates : (pi T fun _ ↦ (⊥ : Submodule ℚ ℚ)).IsSpannedBelow (σ s) := by
    convert isSpannedBelow_bot.comap_funLeft (σ.one_le_cast s)
      (Subtype.val_injective (p := (· ∈ T)))
    ext x
    simp [funext_iff]
  exact hU.inf coordinates card

variable [Fintype κ] {W : Submodule ℚ (κ → ℚ)} (hW : W.IsSpannedBelow (σ s))
  (card : Fintype.card ι ≤ σ.dim s) (card' : Fintype.card κ ≤ σ.dim s)
include hW card card'

theorem IsSpannedBelow.iInf_comap {J : Type*} {A : J → Matrix κ ι ℤ}
    (small : ∀ k i j, (|A k i j| : ℝ) ≤ σ s) :
    (⨅ k, W.comap ((A k).map ((↑) : ℤ → ℚ)).mulVecLin).IsSpannedBelow (σ (s + 8)) := by
  let E (k) := W.dotOrthogonal.map ((A k)ᵀ.map ((↑) : ℤ → ℚ)).mulVecLin
  have E_small (k) : (E k).IsSpannedBelow (σ (s + 5)) :=
    (hW.dotOrthogonal card').map (by small) fun i j ↦ by small [small k j i]
  have preimage (k) : W.comap ((A k).map (↑)).mulVecLin = (E k).dotOrthogonal := by
    ext z
    nth_rw 1 [← W.dotOrthogonal_dotOrthogonal_of_field]
    simp [E, dotProduct_mulVec, transpose_map]
  simp only [preimage, ← orthogonalBilin_iSup]
  exact (isSpannedBelow_sSup (Set.forall_mem_range.2 E_small)).dotOrthogonal (by small)

theorem IsSpannedBelow.comap {A : Matrix κ ι ℤ} (small : ∀ i j, (|A i j| : ℝ) ≤ σ s) :
    (W.comap (A.map ((↑) : ℤ → ℚ)).mulVecLin).IsSpannedBelow (σ (s + 8)) := by
  simpa using hW.iInf_comap card card' fun _ : Unit ↦ small

theorem IsSpannedBelow.of_mem_iff_forall_mulVec_mem {μ : Type*} {T : Submodule ℚ (μ → ℚ)}
    (hT : T.IsSpannedBelow X) (m : (μ → ℚ) →ₗ[ℚ] Matrix κ ι ℚ)
    (small : ∀ a : μ → ℤ, (∀ i, (|a i| : ℝ) ≤ X) →
      ∃ A : Matrix κ ι ℤ, m ((↑) ∘ a) = A.map (↑) ∧ ∀ i j, (|A i j| : ℝ) ≤ σ s)
    (mem_iff : ∀ z, z ∈ U ↔ ∀ a ∈ T, m a *ᵥ z ∈ W) : U.IsSpannedBelow (σ (s + 8)) := by
  obtain ⟨S, S_small, T_eq⟩ := hT.exists_eq_span
  choose A eq A_le using fun a : S ↦ small a (S_small a a.2)
  convert hW.iInf_comap card card' A_le
  ext z
  calc z ∈ U ↔ T ≤ W.comap ((mulVecBilin ℚ ℚ).flip z ∘ₗ m) := mem_iff z
    _ ↔ _ := by simp [T_eq, span_le, Set.subset_def, ← eq]

end Submodule
