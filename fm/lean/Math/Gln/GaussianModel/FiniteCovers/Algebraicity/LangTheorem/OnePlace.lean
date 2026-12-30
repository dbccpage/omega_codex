import Gln.GaussianModel.FiniteCovers.Algebraicity.LangTheorem.VectorCount
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Lang
open Shtuka₂ Shtuka₂.Count FiniteCoverTheory.Flags DivisibilityMarkings.Packing DivisibilityMarkings.Fibre Filter
open scoped Pointwise

variable {I : Index} {φ ψ : Fibre I} {A B : FinAb I} {q : ∀ i, Setoid (A i)}

structure IsBox (φ : Fibre I) (q : ∀ i, Setoid (A i)) : Prop where
  cells : IsCells q
  sides : ∃ r : I → ℕ, (I.Tame fun i => r i) ∧ ∀ i, IsCell (q i) (r i)
  wide : ∀ ε > 0, ∃ ζ > 0, ∃ Z ≥ φ.cells cells, Z.dim ≤ (φ.cells cells).dim + ε ∧
    ∀ y, (∀ᶠ i in I.𝒰, y i ∈ cellDiffs (q i)) → φ.ray y ζ ≤ Z

theorem isBox {J : I → Type} [∀ i, Fintype (J i)] (few : I.Tame fun i => Fintype.card (J i)) {N : I → ℕ} [∀ i, NeZero (N i)]
    (e : ∀ i, A i ≃+ (J i → ZMod (N i))) {d : ∀ i, J i → ℕ} (h : ∀ i j, d i j ∣ N i) : IsBox φ fun i => boxCells (e i) (d i) := by
  classical
  have cells := isCells_boxCells few e h
  refine ⟨cells, ⟨_, few, fun i => isCell_sides (e i).toAddMonoidHom (e i).surjective (h i)⟩, fun ε pos => ?_⟩
  have d0 (i j) : (0 : ℝ) < d i j := mod_cast Nat.pos_of_dvd_of_pos (h i j) (NeZero.pos _)
  obtain ⟨ζ, ζ0, small⟩ := exists_pos_mul_lt pos (I.st fun i => Fintype.card (J i))
  obtain ⟨L, two, hL⟩ := exists_nat_of_size ζ0.le
  obtain ⟨Z, -, dim, -, sp⟩ := φ.exists_rays few (fun i j => (e i).symm (Pi.single j 1))
    (W := fun i j => Real.log (L i) + Real.log (d i j)) <| ((is_dim_cells (φ := φ) cells).add (few.is.mul hL)).congr <| .of_forall fun i => by
      rw [card_boxCells _ (h i), Nat.cast_prod, Real.log_prod fun j _ => (d0 i j).ne',
        Finset.sum_congr rfl fun j _ => max_eq_left (a := Real.log (L i) + Real.log (d i j)) (by positivity)]
      simp [Finset.sum_add_distrib]; ring
  have key {i y} (m : y ∈ cellDiffs (boxCells (e i) (d i))) : mults y (Real.exp (Real.log (L i))) ⊆
      ∑ j, mults ((e i).symm (Pi.single j 1)) (Real.exp (Real.log (L i) + Real.log (d i j))) := by
    obtain ⟨a, lt, k⟩ := (mem_cellDiffs_boxCells _ (h i)).1 m
    rintro _ ⟨n, le, rfl⟩
    rw [sum_mults]
    refine ⟨fun j => n * a j, fun j => ?_, (e i).injective (funext fun j => ?_)⟩
    · rw [abs_mul, Int.cast_mul, Real.exp_add, Real.exp_log (d0 i j)]
      exact mul_le_mul le (mod_cast (lt j).le) (by positivity) (by positivity)
    · simp only [map_sum, map_zsmul, k, AddEquiv.apply_symm_apply]
      simp [Pi.single_apply]
  exact ⟨ζ, ζ0, Z, (spans_cells cells).le sp.receives (.of_forall fun i y m => key m ⟨1, by simpa using Real.log_natCast_nonneg _, by simp⟩),
    by linarith, fun y m => (spans_mults hL).le sp.receives (m.mono fun _ => key)⟩

theorem exists_vector {k : I.N} {z : ∀ i, ℕ → ℝ → (φ.S i).Flag (B i)} {V : (I → ℝ) → I.N → φ.State B} {r : I → ℕ} {ρ}
    {b s s' n : I.K}
    {Y : φ.State A} {g : A.Hom B} {bad : ∀ i, Finset (A i)} (sA : IsSmallFiniteAbelian A) (sB : IsSmallFiniteAbelian B) (box : IsBox φ q)
    (tame : I.Tame fun i => r i) (hρ : I.IsTameRepresentative ρ b) (b0 : 0 ≤ b) (red : ∀ i, (ψ.S i).Hom (φ.S i))
    (flow : ∀ᶠ i in I.𝒰, ∀ j, Flows (ψ.S i) (r i) (ρ i) (z i j)) (hV : ∀ ξ j, (V ξ j).RepresentsState fun i => z i (j.out i) (ξ i))
    (bound : ∀ ξ j, V ξ j ≤ b • 1) (noise : Y.IsSelfPairedStateNoise) (sub : Y ≤ φ.cells box.cells) (le : ∀ ξ j, (s • Y).map g ≤ V ξ j)
    (pos : 0 < s') (lt : s' < s) (hn : I.IsTameRepresentative (fun i => Real.log (bad i).card / I.U i) n) (big : n < Y.dim) :
    ∃ ζ > 0, ∃ α : ∀ i, A i, (∀ᶠ i in I.𝒰, α i ∈ cellDiffs (q i) ∧ α i ∉ bad i) ∧
      ∀ Q, (∀ ξ, ∃ j < k, V ξ j ≤ Q) → s' • (φ.ray α ζ).map g ≤ Q := by
  obtain ⟨r', tame', cell⟩ := box.sides
  have s0 := pos.trans lt
  have int (ξ) : Internal (V ξ) := ⟨fun p => ⟨by
    obtain ⟨f, e⟩ := internal_id.indexedN.plot p
    exact ⟨fun i j => z i (f i j) (ξ i), fun j => Flag.RepresentsFlag.congr (hV ξ _) ((e j).mono fun i e => by rw [e])⟩, b, fun _ => bound ..⟩⟩
  let f : A.Hom (B.pow k) := fun i => (Pi.constAddMonoidHom _ _).comp (g i)
  let δ := (FinAb.Hom.id A).prod f
  have eval {j} (h : j < k) (x : φ.E A) : (FinAb.Hom.eval B k j).app (f.app x) = g.app x :=
    FinAb.Hom.app_app g ((Index.N.lt_iff_out.1 h).mono fun i h a => by simp [FinAb.Hom.eval, h, f]) x
  obtain ⟨w, sw, bw⟩ := exists_ge_ge s b
  have w0 := s0.trans_le sw
  obtain ⟨C, eC⟩ : ∃ C, C = w • φ.cells box.cells := ⟨_, rfl⟩
  have hC : C.RepresentsState fun i => ((w.out i : ℝ) • cellFlag (φ.S i) (q i)) := by rw [eC]; exact Flag.RepresentsFlag.smul w.is_out (is_cells box.cells)
  have hD : (C.map δ).RepresentsState fun i => (φ.S i).move (gate (f i)) ((φ.S i).oplus ((w.out i : ℝ) • cellFlag _ (q i)) 0) := by
    have e : C.map δ = (C.prod ⊥).map ((FinAb.Hom.fst _ _).prod (f.coprod (.id _))) := by
      rw [← State.map_inl, State.map_map]
      exact State.map_congr fun _ _ => by simp [δ]
    rw [State.RepresentsState, e, State.flag_shear]
    exact (Flag.RepresentsFlag.oplus hC Flag.is_zero).move _
  have slim := sA.prod (sB.pow k)
  have YC : s • Y ≤ C := eC ▸ State.smul_le_smul sw sub
  obtain ⟨ζ, ζ0, Ξ, c, ne, hc, nc, vec⟩ := count (Z := fun ξ => C.prod (.pi k (V ξ)) + C.map δ) (r := r + r') (t := s + w) (t' := s' + w)
    (z := fun i ξ => (((φ.S i).oplus ((w.out i : ℝ) • cellFlag _ (q i)) ((φ.S i).pi (z i · ξ) (k.out i))) + _ : GaussianFoundations.Flag _))
    slim (by simpa using tame.add tame') ((w.is_out.add (k.is_out.mul hρ)).add w.is_out) red
    ((flow.and (Index.K.out_pos w0)).mono fun i h =>
      have c := Flows.cell (ψ.exact i) (red i) ((cell i).mono (Nat.le_add_left _ (r i))) h.2.le
      (c.oplus (ψ.exact i) (φ.exact i) (.pi (ψ.exact i) (φ.exact i) (red i) (fun j => by
        simpa only [add_zero] using (h.1 j).mono (Nat.le_add_right _ (r' i)) 0) _)).add (φ.exact i)
        ((c.oplus_zero (ψ.exact i)).move (gate (f i)) fun _ _ => Prod.ext rfl (by simp; abel)))
    (fun ξ => (Flag.RepresentsFlag.oplus hC (State.is_pi (y := fun i j => z i j (ξ i)) (int ξ) fun j _ => hV ξ j)).add hD) (noise.map δ)
    (fun ξ => by
      rw [State.add_smul s0.le w0.le, ← State.map_smul, ← State.map_smul]
      refine State.add_le_add (State.map_le_iff.2 fun x m => State.mem_prod.2 ⟨by simpa [δ] using YC m, ?_⟩)
        (State.map_mono (eC ▸ State.smul_le_smul le_rfl sub))
      exact (State.mem_pi (int ξ)).2 fun j h => by simpa [δ, eval h] using State.map_le_iff.1 (le ξ j) x m)
    (by positivity) (by linarith) (by linarith [mul_nonneg k.val_nonneg b0])
    (big.trans_eq (State.dim_map_eq_iff.2 fun x _ e => by simp_all [δ]).symm)
  have top {x} (m : ∀ᶠ i in I.𝒰, x i ∈ Ξ i) {Q} (h : ∀ ξ, C.prod (.pi k (V ξ)) ⊓ C.map δ ≤ Q) : s' • φ.ray x ζ ≤ Q := by
    have C1 : C ≤ w • 1 := eC ▸ State.smul_le_smul le_rfl (isSelfPairedNoise_cells _).le_one
    rw [← isSelfPairedNoise_ray.smul_above w0.le pos.le, State.above_le_iff, add_comm w]
    refine vec x m _ fun ξ => State.above_le_iff.1 <| (le_inf ?_ ?_).trans (h ξ)
    · exact State.above_le_iff.2 (State.add_le_add le_rfl (State.map_le_smul_one C1 _))
    refine State.above_le_iff.2 ((State.add_le_add ?_ le_rfl).trans_eq (add_comm _ _))
    rw [← State.one_prod_one, State.smul_prod]
    exact State.prod_mono C1 ((State.pi_le_iff (int ξ)).2 fun j _ =>
      State.map_le_smul_one ((bound ξ j).trans (State.smul_le_smul bw le_rfl)) _)
  obtain ⟨ζ', ζ0', Z, CZ, dim, wide⟩ := box.wide _ (half_pos (sub_pos.2 nc))
  have common := exists_common (D := Z.map δ) (P := fun i => (Set.toFinite {y | q i 0 y}).toFinset) δ slim ne
    (fun i => ⟨0, by simp⟩) hc ((is_dim_cells (φ := φ) box.cells).congr <| .of_forall fun i => by
      rw [← Set.ncard_eq_toFinset_card]; rfl) hn (lt_min ζ0 ζ0')
    (fun x m => (ray_mono (min_le_left ..)).trans <| le_trans
      ((((isSelfPairedNoise_cells box.cells).map δ).isLayer (b := w) (half_pos pos) (by linarith)).le_of_smul_le isSelfPairedNoise_ray
        (top m fun _ => by rw [← State.map_smul, ← eC]; exact inf_le_right) (half_lt_self pos)) (State.map_mono CZ))
    (fun y m => State.map_mono <| (ray_mono (min_le_right ..)).trans <| wide y <| m.mono fun i m =>
      ⟨y i, 0, (q i).symm (by simpa using m), (sub_zero _).symm⟩) (by linarith [Z.dim_map_le δ])
  simp only [Index.eventually_exists, eventually_and] at common
  obtain ⟨x, mx, x', mx', y, my, y', my', e, good⟩ := common
  refine ⟨ζ, ζ0, y - y', .and ((my.and my').mono fun i m => ⟨y i, y' i, ?_, rfl⟩) good, fun Q h => ?_⟩
  · simp only [Set.Finite.mem_toFinset] at m
    exact (q i).trans ((q i).symm m.1) m.2
  have key {x : ∀ i, A.prod (B.pow k) i} (m : ∀ᶠ i in I.𝒰, x i ∈ Ξ i) :
      s' • φ.ray x ζ ≤ (C.map δ).pull (g.comp (FinAb.Hom.fst A (B.pow k))) Q := by
    refine top m fun ξ => ?_
    obtain ⟨j, lt, le⟩ := h ξ
    refine State.le_pull_iff.2 ⟨inf_le_right, State.map_le_iff.2 fun a m => le ?_⟩
    rw [State.mem_inf, State.mem_prod, State.mem_map] at m
    obtain ⟨⟨-, m⟩, a, -, rfl⟩ := m
    simpa [δ, eval lt] using (State.mem_pi (int ξ)).1 m j lt
  have k := (State.le_pull_iff.1 ((State.smul_le_smul le_rfl ray_sub_le).trans (State.smul_sup.trans_le (sup_le (key mx) (key mx'))))).2
  rw [State.map_smul, map_ray] at k
  rwa [map_ray, ray_congr (α' := fun i => g i (x i - x' i).1) (e.mono fun i e => by rw [e]; rfl)]

variable {G : Type} [Group G] [Finite G] {W : Ground G} {L : Laws W} {C : Marks W B} {S : I → Finset ℕ} {v : I → ℕ × G}

theorem lang {Y : (W.generic I).State A} {g : A.Hom B} {bad : ∀ i, Finset (A i)} {all : Prop} {ξ₀ : I → ℝ} {s s' n : I.K}
    (sA : IsSmallFiniteAbelian A) (sB : IsSmallFiniteAbelian B) (box : IsBox (L.place v) q) (cl : C.IsClassical) (hS : C.IsSupportedAtGoodPrimes L S)
    (free : ∀ᶠ i in I.𝒰, L.Good (v i).1 ∧ (v i).1 ∉ S i) (tame : I.Tame fun i => Real.log (v i).1)
    (split : all ∨ ∀ᶠ i in I.𝒰, W.Split (v i).1) (noise : Y.IsSelfPairedStateNoise) (sub : Y ≤ (W.generic I).cells box.cells)
    (le : ∀ ξ σ, (∀ᶠ i in I.𝒰, ξ i ∈ Set.Icc (ξ₀ i) (ξ₀ i + Real.log (v i).1)) → all ∨ σ = 1 → (s • Y).map g ≤ (C.turn σ).av ξ)
    (pos : 0 < s') (lt : s' < s) (hn : I.IsTameRepresentative (fun i => Real.log (bad i).card / I.U i) n) (big : n < Y.dim) :
    ∃ ζ > 0, ∃ α : ∀ i, A i, (∀ᶠ i in I.𝒰, α i ∈ cellDiffs (q i) ∧ α i ∉ bad i) ∧
      ∀ ξ σ, all ∨ σ = 1 → s' • (L.place v).ray (fun i => g i (α i)) ζ ≤ ((C.turn σ).av ξ).red (L.reduce v) := by
  have period (ξ₀ ξ : I → ℝ) {σ} (ok : all ∨ σ = 1) : ∃ ξ' σ', (∀ᶠ i in I.𝒰, ξ' i ∈ Set.Icc (ξ₀ i) (ξ₀ i + Real.log (v i).1)) ∧
      (all ∨ σ' = 1) ∧ ((C.turn σ).av ξ).red (L.reduce v) = ((C.turn σ').av ξ').red (L.reduce v) :=
    let ⟨ξ', σ', a, b, c⟩ := hS.exists_period free ξ₀ ξ σ
    ⟨ξ', σ', a, split.elim .inl fun k => b k ▸ ok, c⟩
  obtain ⟨r, few, pile⟩ := cl
  obtain ⟨ε, ε0, hε⟩ := exists_pos_add_of_lt' (exists_between lt).choose_spec.1
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt ε0 C.weight.total
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {σ : G // all ∨ σ = 1}
  have m0 : NeZero m := ⟨(e ⟨1, .inr rfl⟩).pos.ne'⟩
  choose σ hσ using fun j : I.N => (Ultrafilter.eventually_exists_iff (f := I.𝒰)).1
    (.of_forall fun i => ⟨e.symm (.ofNat m (j.out i)), rfl⟩ : ∀ᶠ i in I.𝒰, ∃ σ, σ = e.symm (.ofNat m (j.out i)))
  have grid : I.Tame fun i => ((⌊Real.log (v i).1 * (δ.out i)⁻¹⌋₊ + 1) * m : ℕ) := by
    simpa using ((tame.mul (δ.is_out.inv δ0.ne').tame).floor.add (I.tame_const 1)).mul (I.tame_const m)
  obtain ⟨ζ, ζ0, α, mem, vec⟩ := exists_vector (k := .mk _ grid) (Y := Y.red (L.reduce v)) (g := g) (s' := s' + ε) (b := C.weight.total)
    (z := fun i j ξ => (L.red (v i)).flag (Av.translateAverage ((C.turn (e.symm (.ofNat m j))).flag i) (Real.exp (ξ + (j / m : ℕ) * δ.out i)) 1))
    (V := fun ξ j => ((C.turn (σ j)).av fun i => ξ i + (j.out i / m : ℕ) * δ.out i).red (L.reduce v))
    sA sB box few C.weight.tame.is C.weight.total_nonneg (L.reduce v)
    (pile.mono fun i h j => by
      generalize (e.symm (.ofNat m j)).1 = σ
      rw [← Av.mass_colour _ σ⁻¹]
      exact ((flows_translateAverage ((C.weight.turn σ).isMarking i) ((C.turn σ).isMarking i) fun _ => h _).mono le_rfl _).red W.exact _)
    (fun ξ j => Flag.RepresentsFlag.congr (State.is_red _ (Marks.av_is_translateAverage _ _)) ((hσ j).mono fun i k => by rw [k]))
    (fun ξ j => by simpa using State.red_mono (L.reduce v) (C.turn (σ j)).av_le_total_smul_one) (noise.red _)
    (by simpa using State.red_mono (L.reduce v) sub)
    (fun ξ j => by
      obtain ⟨ξ', σ', a, b, k⟩ := period ξ₀ (fun i => ξ i + (j.out i / m : ℕ) * δ.out i) (σ j).2
      rw [k, ← State.red_smul]
      exact State.red_map_le _ (le ξ' σ' a b))
    (add_pos pos ε0) (hε.trans_lt (exists_between lt).choose_spec.2) hn (by simpa using big)
  refine ⟨ζ, ζ0, α, mem, fun ξ τ ok => ?_⟩
  rw [← isSelfPairedNoise_ray.smul_above ε0.le pos.le, State.above_le_iff, add_comm ε, ← map_ray]
  refine vec _ fun η => ?_
  obtain ⟨ξ, τ, mem, ok, k⟩ := period η ξ ok
  obtain ⟨l, el⟩ : ∃ l : I → ℕ, ∀ i, l i = ⌊(ξ i - η i) * (δ.out i)⁻¹⌋₊ := ⟨_, fun _ => rfl⟩
  have near : ∀ᶠ i in I.𝒰, l i * m + e ⟨τ, ok⟩ < (⌊Real.log (v i).1 * (δ.out i)⁻¹⌋₊ + 1) * m ∧
      |η i + l i * δ.out i - ξ i| ≤ δ.out i := by
    filter_upwards [mem, Index.K.out_pos δ0] with i mem p
    have a := Nat.abs_floor_sub_le (mul_nonneg (sub_nonneg.2 mem.1) (inv_pos.2 p).le)
    rw [el, add_one_mul]
    refine ⟨add_lt_add_of_le_of_lt (by gcongr; linarith [mem.2]) (Fin.is_lt _), le_of_eq_of_le ?_ (mul_le_of_le_one_left p.le a)⟩
    rw [← abs_of_pos p, ← abs_mul, abs_of_pos p]
    congr 1; field_simp; ring
  have tj : I.Tame fun i => (l i * m + e ⟨τ, ok⟩ : ℕ) := grid.mono (near.mono fun i k => by simp only [Nat.abs_cast]; exact mod_cast k.1.le)
  have out := Index.N.out_mk tj
  generalize Index.N.mk _ tj = j at out
  refine ⟨j, Index.N.lt_iff_out.2 ?_, ?_⟩
  · filter_upwards [out, Index.N.out_mk grid, near] with i a b c
    exact a ▸ b ▸ c.1
  obtain ⟨i, a, b⟩ := ((hσ j).and out).exists
  rw [b, show Fin.ofNat m (l i * m + e ⟨τ, ok⟩) = e ⟨τ, ok⟩ from Fin.ext (Nat.mul_add_mod_of_lt (Fin.is_lt _)), e.symm_apply_apply] at a
  replace near : ∀ᶠ i in I.𝒰, |η i + (j.out i / m : ℕ) * δ.out i - ξ i| ≤ δ.out i := (out.and near).mono fun i h => by
    rw [h.1, mul_comm _ m, Nat.mul_add_div (NeZero.pos m), Nat.div_eq_of_lt (Fin.is_lt _)]
    exact h.2.2
  have d := (δ.is_out.tame.of_le near).abs.is
  rw [k, ← State.red_shift, a]
  refine State.red_mono _ ((Marks.average_le_shift _ d).trans (State.add_le_add le_rfl (State.smul_le_smul ?_ le_rfl)))
  rw [Marks.turn_weight, Weights.total_turn]
  linarith [mul_le_mul_of_nonneg_right (d.le δ.is_out near) C.weight.total_nonneg]

end FiniteCoverTheory.DivisibilityMarkings.Lang
