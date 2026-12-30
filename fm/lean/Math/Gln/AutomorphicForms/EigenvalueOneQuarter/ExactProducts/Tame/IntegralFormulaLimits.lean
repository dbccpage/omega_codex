import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.Defs

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {K V ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  {L : V → Loc K}

private theorem formula_ext {R T ι A E : Type} [CommRing R] {_ : Fintype A} {_ : Fintype E}
    {l l' : A → T} {e e' : Matrix E A R} {o o' : Matrix ι A R} {h h'} (hl : l = l') (he : e = e')
    (ho : o = o') : PositivePrimitiveFormula.mk l e o h = PositivePrimitiveFormula.mk l' e' o' h' := by
  subst hl he ho
  rfl

omit [NumberField K] in
private theorem read_box [DecidableEq ι] (M : Loc K) (p : ι → ProfileWithHeight) :
    M.read (.box p) = .box fun i => (M.c : ℝ≥0) • p i :=
  formula_ext rfl (by simp) (by simp)

omit [NumberField K] in
private theorem read_mapSup (M : Loc K) (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι) (t : Matrix κ ι (𝓞 K))
    (w' : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight κ) :
    M.read (w.mapSup t w') = (M.read w).mapSup (t.map M.σ) (M.read w') :=
  formula_ext (funext fun j => by cases j <;> rfl) (by simp [fromBlocks_map])
    (by simp [fromCols_map])

omit [NumberField K] in
private theorem read_infComap (M : Loc K) (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι) (t : Matrix κ ι (𝓞 K))
    (w' : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight κ) :
    M.read (w.infComap t w') = (M.read w).infComap (t.map M.σ) (M.read w') :=
  formula_ext (funext fun j => by cases j <;> rfl)
    (by simp [PositivePrimitiveFormula.rows, fromRows_map, fromBlocks_map, fromCols_map]) (by simp [fromCols_map])

omit [Fintype κ] in
private theorem cost_formulaSize_mapSup_eq_add (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι) (t : Matrix κ ι (𝓞 K))
    (w' : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight κ) : cost (w.mapSup t w') = cost w + cost w' := by
  simp [cost, hadamardSize, rowNorm, house]
  ring

private theorem cost_formulaSize_infComap_eq_add_hadamardSize (w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι) (t : Matrix κ ι (𝓞 K))
    (w' : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight κ) :
    cost (w.infComap t w') = cost (w.mapSup t w') + (w.mapSup t w').out.hadamardSize := by
  simp only [cost, hadamardSize, add_assoc]
  rw [Fintype.sum_sum_type]
  rfl

omit [Fintype κ] in
private theorem rowNorm_mapSup {r : ℝ} {r' : κ → ℝ} {w : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight ι}
    (t : Matrix κ ι (𝓞 K)) {w' : PositivePrimitiveFormula (𝓞 K) ProfileWithHeight κ} (h : ∀ i, w.out.rowNorm i ≤ r)
    (h' : ∀ j, w'.out.rowNorm j ≤ r' j) (j) :
    (w.mapSup t w').out.rowNorm j ≤ t.rowNorm j * r + r' j :=
  (rowNorm_fromCols ..).trans_le (add_le_add
    ((t.rowNorm_mul_le h j).trans_eq (Finset.sum_mul ..).symm) (h' j))

theorem isClosed_near {C : ℝ} {r : ι → ℝ} : IsClosed (Near L C r) := isClosed_closure

theorem near_mono {C C' : ℝ} {r r' : ι → ℝ} (hC : C ≤ C') (hr : ∀ i, r i ≤ r' i) :
    Near L C r ⊆ Near L C' r' :=
  closure_mono fun _ ⟨w, h, h', eq⟩ => ⟨w, h.trans hC, fun i => (h' i).trans (hr i), eq⟩

theorem near_box (p : ι → ProfileWithHeight) :
    (fun v => Sub.box fun i => (L v).hf.lattice (((L v).c : ℝ≥0) • p i)) ∈
      Near L (card ι) fun _ : ι => 1 := by
  classical
  refine subset_closure ⟨.box p, by simp [cost, hadamardSize], fun i => by simp, fun v => ?_⟩
  rw [read_box, lat_box]
  rfl

theorem near_lattice (p : ProfileWithHeight) :
    (fun v => (L v).hf.lattice (((L v).c : ℝ≥0) • p)) ∈ Near L 1 fun _ : Unit => 1 := by
  simpa using near_box (L := L) fun _ : Unit => p

theorem near_ball (s : ℝ) :
    (fun v => (L v).hf.place.ball ((L v).c * s) ι) ∈ Near L (card ι) fun _ : ι => 1 := by
  have eq (v) : (L v).hf.place.ball ((L v).c * s) ι =
      Sub.box fun _ : ι => (L v).hf.lattice (((L v).c : ℝ≥0) • ((0, -s) : ProfileWithHeight)) := by
    rw [ball_eq_box, ← (L v).hf.lattice_zero_neg, ← frame_zero 1 (-s), ← frame_smul]
    simp [NNReal.smul_def]
  simpa only [eq] using near_box (L := L) fun _ : ι => (0, -s)

theorem near_mapSup {C C' r : ℝ} {r' : κ → ℝ} {A : LatticeTuple L ι} {B : LatticeTuple L κ}
    (hA : A ∈ Near L C fun _ => r) (t : Matrix κ ι (𝓞 K)) (hB : B ∈ Near L C' r') :
    (fun v => (A v).mapSup (t.map (L v).σ) (B v)) ∈
      Near L (C + C') fun j => t.rowNorm j * r + r' j := by
  refine map_mem_closure₂ (f := fun (A : LatticeTuple L ι) (B : LatticeTuple L κ) v =>
    (A v).mapSup (t.map (L v).σ) (B v)) ?_ hA hB ?_
  · exact continuous_pi fun v => (continuous_mapSup (t.map (L v).σ)).comp
      (f := fun a : LatticeTuple L ι × LatticeTuple L κ => (a.1 v, a.2 v))
      (((continuous_apply v).comp continuous_fst).prodMk ((continuous_apply v).comp continuous_snd))
  · rintro A ⟨w, h, hr, eq⟩ B ⟨w', h', hr', eq'⟩
    refine ⟨w.mapSup t w', (cost_formulaSize_mapSup_eq_add ..).trans_le (add_le_add h h'), rowNorm_mapSup t hr hr',
      fun v => ?_⟩
    rw [read_mapSup, lat_mapSup, ← eq, ← eq']

theorem near_infComap {C C' r : ℝ} {r' : κ → ℝ} {A : LatticeTuple L ι} {B : LatticeTuple L κ}
    (hA : A ∈ Near L C fun _ => r) (t : Matrix κ ι (𝓞 K)) (hB : B ∈ Near L C' r') :
    (fun v => (A v).infComap (t.map (L v).σ) (B v)) ∈
      Near L (C + C' + ∑ j, Real.log (t.rowNorm j * r + r' j + 1)) fun _ => r := by
  refine map_mem_closure₂ (f := fun (A : LatticeTuple L ι) (B : LatticeTuple L κ) v =>
    (A v).infComap (t.map (L v).σ) (B v)) ?_ hA hB ?_
  · exact continuous_pi fun v => (continuous_infComap (t.map (L v).σ)).comp
      (f := fun a : LatticeTuple L ι × LatticeTuple L κ => (a.1 v, a.2 v))
      (((continuous_apply v).comp continuous_fst).prodMk ((continuous_apply v).comp continuous_snd))
  · rintro A ⟨w, h, hr, eq⟩ B ⟨w', h', hr', eq'⟩
    refine ⟨w.infComap t w', (cost_formulaSize_infComap_eq_add_hadamardSize ..).trans_le (add_le_add
      ((cost_formulaSize_mapSup_eq_add ..).trans_le (add_le_add h h')) (hadamardSize_le (rowNorm_mapSup t hr hr'))),
      fun i => by simpa using hr i, fun v => ?_⟩
    rw [read_infComap, lat_infComap, ← eq, ← eq']

end ExactProducts
