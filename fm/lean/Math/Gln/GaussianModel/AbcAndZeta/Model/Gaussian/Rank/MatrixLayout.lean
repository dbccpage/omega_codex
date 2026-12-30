import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Rank.ThinTriangleSegments
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Profile.Frame
import Gln.ForMathlib.AsymptoticSpectrum.Tensor.RealPowers

open Filter Finset Tensor Matrix Real Discrete Discrete.PartitionProfile
open Fintype (card)
open scoped Classical NNReal

noncomputable section

namespace Gaussian

open Layout

local notation "Λ" => PartitionProfile × ℝ

variable {K O κ κ' ι : Type} (S : Stage) (o : Plane)

abbrev Patterns : Type := Fin S.count → Pattern S.sites

local notation "ω[" w "]" => Function.updateFinset (0 : SampleSpace) _ w

@[simps! support] def sideLayout (a : ι → Λ) : Layout (ι × Patterns S) :=
  .on (S.side o) fun p => .refineFibers Prod.fst fun i =>
    ⨅ (t) (_ : p ∈ S.edgeUntil t o) (l), ((a i).1 t).comap (ω[·.2 l])

section Side

variable {S o} {a : ι → Λ} {g : ι → LocalPerm} {p : Plane} {v w : ι × Patterns S}

theorem partitionAt_sideLayout : (sideLayout S o a).partitionAt p v w ↔ (p ∈ S.side o → v.1 = w.1 ∧
    ∀ t, p ∈ S.edgeUntil t o → ∀ l, (a v.1).1 t ω[v.2 l] ω[w.2 l]) :=
  imp_congr_right fun _ => and_congr_right' (by simp only [Setoid.iInf_iff, Setoid.comap_rel])

theorem sideLayout_start : (sideLayout S o a).partitionAt o ≤ ⊥ := fun _ _ same =>
  have ⟨index, letter⟩ := partitionAt_sideLayout.1 same start_mem_edge
  Prod.ext index <| funext fun l => Function.LeftInverse.injective (pattern_updateFinset 0)
    (eq_of_forall _ (letter · start_mem_edge l))

theorem partitionAt_sideLayout_frames {a} :
    (sideLayout S o (frames g a)).partitionAt p v w ↔ (p ∈ S.side o → v.1 = w.1 ∧ ∀ l n,
      p ∈ S.edgeUntil ((a v.1).1 n) o → (g v.1).1.symm ω[v.2 l] n = (g v.1).1.symm ω[w.2 l] n) := by
  rw [partitionAt_sideLayout]
  refine imp_congr_right fun _ => and_congr_right' ⟨fun h l n mem => ?_, fun h t mem l => ?_⟩
  · exact ofCoeffs_iff.1 (h _ mem l) n le_rfl
  · exact ofCoeffs_iff.2 fun n later => h l n (edge_mono (by gcongr) mem)

theorem eventually_edgeUntil_le (ξ : Site →₀ ℝ) : ∀ᶠ S in stageUltrafilter₂, ∀ n,
    S.ε + S.ε ^ 2 * ξ n ∈ Set.Icc 0 1 ∧ ∀ o, S.edgeUntil (ξ n) o ≤ S.side o := by
  filter_upwards [ξ.finite_range.eventually_all.2 fun t _ =>
    tendsto_sites.fst.eventually (eventually_mem_Ioo t)] with S fits n
  have ⟨⟨_, early⟩, _⟩ := fits _ ⟨n, rfl⟩
  exact ⟨by grind, fun o => edge_mono early.le⟩

variable (g) in
theorem eventually_meanRefines [Finite ι] {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ')
    (add_eq : θ + θ' = 1) (a a') : ∀ᶠ S in stageUltrafilter₂, ∀ o,
      let L (a) := sideLayout S o (frames g a)
      (L a).MeanRefines (L a') (L (θ • a + θ' • a')) θ θ' := by
  filter_upwards [eventually_all.2 fun i => eventually_edgeUntil_le (a i).1,
    eventually_all.2 fun i => eventually_edgeUntil_le (a' i).1]
    with S fits fits' o L p (i, x) w known
  refine partitionAt_sideLayout_frames.2 fun hp => ⟨?index, fun l n mem => ?symbol⟩
  case index =>
    have index (a) : (L a).partitionAt p ≤ .ker Prod.fst := fun _ _ same => (same hp).1
    exact known _ p p (Convex.combo_self add_eq p) (index a) (index a')
  obtain ⟨q, hq, q', hq', mean⟩ : ∃ q ∈ S.edgeUntil ((a i).1 n) o,
      ∃ q' ∈ S.edgeUntil ((a' i).1 n) o, θ • q + θ' • q' = p := by
    refine exists_smul_add_smul_eq hθ hθ' add_eq (edge_mono ?_ mem)
    simp
    linear_combination -S.ε * add_eq
  let Y : Setoid (ι × Patterns S) :=
    .refineFibers Prod.fst fun j => ⨅ _ : i = j, .ker ((g i).1.symm ω[·.2 l] n)
  have knows {a q} (hq : q ∈ S.edgeUntil ((a i).1 n) o) (inside : q ∈ S.side o) :
      (L a).partitionAt q ≤ Y := by
    refine fun (j, _) _ same => ⟨(same inside).1, Setoid.iInf_iff.2 ?_⟩
    rintro (rfl : i = j)
    exact (partitionAt_sideLayout_frames.1 same inside).2 l n hq
  have same : Y (i, x) w :=
    known Y q q' mean (knows hq ((fits i n).2 o hq)) (knows hq' ((fits' i n).2 o hq'))
  exact Setoid.iInf_iff.1 same.2 rfl

end Side

abbrev row {A : Type} (s : κ × ι × A) : κ × A := (s.1, s.2.2)

abbrev arrayLayout (b : κ → Λ) (a : ι → Λ) : Layout (κ × ι × Patterns S) :=
  ((sideLayout S S.rowStart b).comap row).commonRefinement
    ((sideLayout S S.columnStart a).comap Prod.snd)

variable [CommRing K] [ValuedDomainWithHeight K] [CommRing O] (F : GeodesicFunctional K)

section Bare

variable {S} [Fintype κ] [Fintype ι] {b : κ → Λ} {a : ι → Λ} {g : LocalPerm}

theorem size_arrayLayout_smul (hg : g ∈ localPermsOn S.sites) {μ ν}
    (coeff : ∀ k i v w, μ (k, i, v) = ν (k, i, w) := by simp) :
    (arrayLayout S (Prod.map (g • ·) id ∘ b) (Prod.map (g • ·) id ∘ a)).size F μ =
      (arrayLayout S b a).size F ν := by
  obtain ⟨e, he⟩ := exists_perm_symm_updateFinset hg
  let back : Equiv.Perm (κ × ι × Patterns S) :=
    .prodCongr (.refl κ) (.prodCongr (.refl ι) (.piCongrRight fun _ => e))
  have moved (y : PartitionProfile) (t v w) :
      (g • y) t ω[v] ω[w] ↔ y t ω[e v] ω[e w] :=
    calc _ ↔ y t (g.1.symm ω[v]) (g.1.symm ω[w]) := .rfl
      _ ↔ _ := by rw [he, he]
  have known (p s s') : (arrayLayout S b a).partitionAt p (back s) (back s') ↔
      (arrayLayout S (Prod.map (g • ·) id ∘ b) (Prod.map (g • ·) id ∘ a)).partitionAt p s s' :=
    and_congr (by simp [partitionAt_sideLayout, back, ← moved])
      (by simp [partitionAt_sideLayout, back, ← moved])
  exact .symm (size_eq_of_injective _ back.injective (by simp) (fun _ => coeff ..)
    fun p s s' _ _ => known p s s')

variable (S) in
abbrev entrySize (y x : PartitionProfile) : ℝ :=
  (arrayLayout S (fun _ : Unit => (y, 0)) fun _ : Unit => (x, 0)).size F 1

variable (K g) in
theorem eventually_entrySize_eq (η ξ : Site →₀ ℝ) : ∀ᶠ S in stageUltrafilter₂, ∀ F : GeodesicFunctional K,
    entrySize S F (g • ofCoeffs η) (g • ofCoeffs ξ) =
      exp (S.count * ∑ n : S.sites, F.ghzRateOn (S.edgesUntil (η n) (ξ n)) * log n.1.1) := by
  filter_upwards [tendsto_sites.snd.eventually g.eventually_mem_localPermsOn,
    eventually_edgeUntil_le η, eventually_edgeUntil_le ξ] with S hg rows columns F
  have sees {ζ o q v w} (inside : ∀ n o, S.edgeUntil (ζ n) o ≤ S.side o) :
      (sideLayout S o fun _ => (ofCoeffs ζ, 0)).partitionAt q ((), v) ((), w) ↔
        ∀ l (n : S.sites), q ∈ S.edgeUntil (ζ n) o → v l n = w l n :=
    calc _ ↔ (q ∈ S.side o → () = () ∧ ∀ l n, q ∈ S.edgeUntil (ζ n) o → ω[v l] n = ω[w l] n) :=
          partitionAt_sideLayout_frames (g := 1) (a := fun _ => (ζ, 0))
      _ ↔ ∀ l n, q ∈ S.edgeUntil (ζ n) o → ω[v l] n = ω[w l] n :=
          ⟨fun h l n mem => (h (inside n o mem)).2 l n mem, fun h _ => ⟨rfl, h⟩⟩
      _ ↔ _ := by
          refine ⟨fun h l n mem => ?_, fun h l n mem => ?_⟩
          · simpa [Function.updateFinset] using h l n mem
          ·
            exact dite_congr rfl (fun site => h l ⟨n, site⟩ mem) fun _ => rfl
  have known (q v w) :
      (arrayLayout S (fun _ => (ofCoeffs η, 0)) fun _ => (ofCoeffs ξ, 0)).partitionAt q
        ((), (), v) ((), (), w) ↔
      ∀ l (n : S.sites), q ∈ S.edgesUntil (η n) (ξ n) → v l n = w l n := by
    refine (and_congr (sees fun n => (rows n).2) (sees fun n => (columns n).2)).trans ?_
    simp [or_imp, forall_and]
  let L (n : S.sites) := constOn (S.edgesUntil (η n) (ξ n)) (⊥ : Setoid (Discrete.Symbol n))
  calc _ = entrySize S F (ofCoeffs η) (ofCoeffs ξ) := size_arrayLayout_smul F hg
    _ = ∏ _ : Fin S.count, ∏ n, (L n).size F 1 := by
        simp only [← size_pi]
        exact size_eq_of_injective F (f := fun v => ((), (), v)) (by simp [Function.Injective])
          (support := by simp) (coeff := by simp) fun q v w _ _ => known q v w
    _ = _ := by simp [L, size_constOn, exp_sum, exp_nat_mul]

end Bare

def logWeight (x : Λ) : ℝ := x.2 - log (entrySize S F x.1 x.1) / 2

theorem exists_eventually_logWeight_eq [F.IsHomogeneous] : ∃ u C : Stage → ℝ, ∀ g a,
    ∀ᶠ S in stageUltrafilter₂,
      logWeight S F (frame g a) = a.2 - u S * ∑ n : S.sites, a.1 n * log n.1.1 - C S := by
  let V (S : Stage) := F.ghzRateOn {0, S.columnStart, S.rowStart}
  let γ (S : Stage) := F.gromovProduct S.columnStart S.rowStart
  refine ⟨fun S => S.count * S.ε ^ 2 * γ S / 2,
    fun S => S.count * (V S - (1 - S.ε) * γ S) / 2 * ∑ n : S.sites, log n.1.1, fun g (ξ, β) => ?_⟩
  filter_upwards [eventually_entrySize_eq K g ξ ξ, eventually_edgeUntil_le ξ] with S entry fits
  simp only [logWeight, frame, entry F, log_exp, F.ghzRateOn_edge_sup_edge_self (fits _).1, sub_sub,
    mul_sum, sum_div, ← sum_add_distrib]
  congr! 2
  ring

abbrev _root_.Tensor.GeodesicFunctional.WithRates (σ : ValuedPoint O) :=
  {G : GeodesicFunctional σ.Ω // G.ghzRateOn = F.ghzRateOn}

variable (σ : ValuedPoint O) (b : κ → Λ) (a : ι → Λ) (m : Matrix κ ι O)

def arrayCoeff (s : κ × ι × Patterns S) : σ.Ω :=
  σ.realPower (logWeight S F (b s.1) + logWeight S F (a s.2.1)) * σ.hom (m s.1 s.2.1)

def _root_.Matrix.RespectsLabelsAt : Prop :=
  ∀ k i, m k i ≠ 0 → (a i).1 = (b k).1 ∧ abv σ.Ω (σ.hom (m k i)) * exp (a i).2 ≤ exp (b k).2

variable {F σ} [Fintype κ] [Fintype κ'] [Fintype ι] (G : F.WithRates σ)

def arraySize : ℝ := (arrayLayout S b a).size G (arrayCoeff S F σ b a m)

variable {S b a}

@[bound] theorem arraySize_nonneg : 0 ≤ arraySize S b a m G := size_nonneg ..

theorem arraySize_comap {O' : Type} [CommRing O'] [Algebra O' O] (m : Matrix κ ι O') :
    arraySize (σ := σ.comap O') S b a m G = arraySize S b a (m.map (algebraMap O' O)) G := rfl

theorem arraySize_smul {g : LocalPerm} (hg : g ∈ localPermsOn S.sites) :
    arraySize S (Prod.map (g • ·) id ∘ b) (Prod.map (g • ·) id ∘ a) m G = arraySize S b a m G :=
  have weight (x) : logWeight S F (x.map (g • ·) id) = logWeight S F x :=
    congrArg (_ - log · / 2) (size_arrayLayout_smul F hg)
  size_arrayLayout_smul _ hg (by simp [arrayCoeff, weight])

theorem arraySize_transpose :
    arraySize { S with rowStart := S.columnStart, columnStart := S.rowStart } a b mᵀ G =
      arraySize S b a m G := by
  set S' := { S with rowStart := S.columnStart, columnStart := S.rowStart }
  have weight (x) : logWeight S' F x = logWeight S F x :=
    congrArg (_ - log · / 2) (size_congr F fun _ _ _ => and_comm)
  exact size_eq_of_injective _ (f := fun (k, i, x) => (i, k, x)) (fun _ => by grind)
    (fun (i, k, x) _ => ⟨(k, i, x), rfl⟩) (by simp [arrayCoeff, weight, add_comm])
    fun _ _ _ _ _ => and_comm

theorem arraySize_mul_le {b'} {p : Matrix κ' κ O} (hp : pᵀ.RespectsLabelsAt σ b b') :
    arraySize S b' a (p * m) G ≤
      arraySize S b a m G * exp (F.ghzRateOn (S.side S.rowStart) * log (card κ')) := by
  let p' (j j') := σ.hom (p j' j) * σ.realPower (logWeight S F (b' j') - logWeight S F (b j))
  have integral (j j') : p' j j' ∈ integers σ.Ω := by
    by_cases zero : p j' j = 0
    · simp [p', zero]
    · simpa [p', logWeight, (hp j j' zero).1, mem_integers, exp_sub, ← mul_div_assoc,
        div_le_one (exp_pos _)] using (hp j j' zero).2
  let L := (arrayLayout S b a).prod (constOn (S.side S.rowStart) (⊥ : Setoid κ'))
  let μ : _ × κ' → σ.Ω := fun (s, j') => p' s.1 j' * arrayCoeff S F σ b a m s
  have term (j j' s) : μ ((j, s), j') = arrayCoeff S F σ b' a (of (p · j * m j ·)) (j', s) := by
    simp [μ, p', arrayCoeff, AddChar.map_add_eq_mul, AddChar.map_sub_eq_div]
    field [σ.realPower_ne_zero]
  let forget (x : (κ × ι × Patterns S) × κ') := (x.2, x.1.2)
  have sum : ∀ s, arrayCoeff S F σ b' a (p * m) s = ∑ x with forget x = s, μ x := by
    simp [forget, term, arrayCoeff, sum_filter, Fintype.sum_prod_type (α₁ := κ),
      Fintype.sum_prod_type (α₂ := κ'), ite_and, Matrix.mul_apply, mul_sum]
  have finer (z) : ∀ x ∈ μ.support, ∀ y ∈ μ.support, L.partitionAt z x y →
      (arrayLayout S b' a).partitionAt z (forget x) (forget y) := by
    rintro ⟨⟨j, s⟩, j'⟩ ne _ - ⟨⟨old, column⟩, new⟩
    have profile : (b' j').1 = (b j).1 :=
      (hp j j' fun zero : p j' j = 0 => by simp [μ, p', zero] at ne).1
    refine ⟨partitionAt_sideLayout.2 fun hz => ⟨new hz, ?_⟩, column⟩
    exact profile ▸ (partitionAt_sideLayout.1 old hz).2
  calc arraySize S b' a (p * m) G ≤ L.size G μ :=
        size_le_of_isSimulatedBy _ (.of_sum_fiber μ forget id sum (by simp [sum_filter]) finer)
    _ ≤ L.size G (arrayCoeff S F σ b a m ·.1) :=
        size_mul_le_of_le_ker _ (fun _ => integral _ _) fun _ _ ⟨⟨old, _⟩, new⟩ =>
          congrArg₂ p' (old start_mem_edge).1 (new start_mem_edge)
    _ ≤ _ := by grw [size_prod_constOn_le, G.2, arraySize]

section Blocks

omit [Fintype κ] [Fintype ι]
variable {A : Type} {n : ℕ} (x : Fin n → κ × ι × A)

abbrev blockType : (κ × A → ℕ) × (ι × A → ℕ) := (letterCount (row ∘ x), letterCount (Prod.snd ∘ x))

theorem blockType_comp_perm (τ : Equiv.Perm (Fin n)) : blockType (x ∘ τ) = blockType x := by
  simp only [blockType, ← Function.comp_assoc, letterCount_comp_perm]

def Block : Type := {y : Fin n → κ × ι × A // blockType y = blockType x}

instance [Fintype A] : Fintype (Block x) := Subtype.fintype _

def blockCoeff (m : Matrix κ ι O) (y : Block x) : O := ∏ l, m (y.1 l).1 (y.1 l).2.1

variable {x}

instance : MulAction (Equiv.Perm (Fin n)) (Block x) where
  smul τ y := ⟨y.1 ∘ τ.symm, (blockType_comp_perm ..).trans y.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def Block.row : Block x →[Equiv.Perm (Fin n)] Rearrangement (row ∘ x) :=
  ⟨fun y => ⟨_, congrArg Prod.fst y.2⟩, fun _ _ => rfl⟩

def Block.column : Block x →[Equiv.Perm (Fin n)] Rearrangement (Prod.snd ∘ x) :=
  ⟨fun y => ⟨_, congrArg Prod.snd y.2⟩, fun _ _ => rfl⟩

variable (b a) (x : Fin n → κ × ι × Patterns S)

abbrev blockLayout : Layout (Block x) := ((arrayLayout S b a).pow n).comap (·.1)

variable (F) in
abbrev blockWeight : ℝ := exp (∑ l, (logWeight S F (b (x l).1) + logWeight S F (a (x l).2.1)))

abbrev blockSize : ℝ :=
  blockWeight F b a x * (blockLayout b a x).size G (σ.hom ∘ blockCoeff x m)

variable {b a x}

theorem blockLayout_row : (blockLayout b a x).partitionAt S.rowStart ≤ .ker Block.row :=
  fun _ _ same => Subtype.ext (funext fun l => sideLayout_start (same l).1)

theorem blockLayout_column :
    (blockLayout b a x).partitionAt S.columnStart ≤ .ker Block.column :=
  fun _ _ same => Subtype.ext (funext fun l => sideLayout_start (same l).2)

end Blocks

variable {n : ℕ} (x : Fin n → κ × ι × Patterns S)

theorem blockSize_eq : blockSize b a m G x = ((arrayLayout S b a).pow n).size G fun y =>
    if blockType y = blockType x then ∏ l, arrayCoeff S F σ b a m (y l) else 0 := by
  let scale (z) := σ.realPower (logWeight S F z)
  have rows (y : Block x) : ∏ l, scale (b (y.1 l).1) = ∏ l, scale (b (x l).1) :=
    y.row.prod_comp (scale <| b ·.1)
  have columns (y : Block x) : ∏ l, scale (a (y.1 l).2.1) = ∏ l, scale (a (x l).2.1) :=
    y.column.prod_comp (scale <| a ·.1)
  simp_rw [blockSize, exp_sum, ← σ.abv_realPower, ← map_prod, ← size_smul]
  refine .symm (size_eq_of_injective _ Subtype.val_injective ?support ?coeff (by simp))
  case support => exact fun y ne => ⟨⟨y, (ite_ne_right_iff.1 ne).1⟩, rfl⟩
  case coeff =>
    intro y
    simp [y.2, arrayCoeff, blockCoeff, AddChar.map_add_eq_mul, prod_mul_distrib, scale, rows y,
      columns y]

theorem blockSize_le_pow : blockSize b a m G x ≤ arraySize S b a m G ^ n := by
  simp only [blockSize_eq, Prod.ext_iff, ite_and]
  grw [size_ite_le_of_le_ker _ ?rows, size_ite_le_of_le_ker _ ?columns, size_pow, arraySize]
  case rows =>
    exact fun _ _ same => congr(letterCount (fun l => $(sideLayout_start (same l).1)) = _)
  case columns =>
    exact fun _ _ same => congr(letterCount (fun l => $(sideLayout_start (same l).2)) = _)

theorem arraySize_le_of_blockSize_le {z : ℝ} (hz : 0 ≤ z)
    (le : ∀ n (x : Fin n → κ × ι × Patterns S), blockSize b a m G x ≤ z ^ n) :
    arraySize S b a m G ≤ z :=
  size_le_of_types _ blockType blockType_comp_perm hz (by simpa only [blockSize_eq] using le)

attribute [irreducible] arraySize

end Gaussian
