import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.IntegralFormulaLimits
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.Products
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.Images

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {K V ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  {L : V → Loc K}

variable {I : Type} {F F' : I → LatticeTuple L ι} {G : I → LatticeTuple L κ}

theorem bdd_of_near {C : ℝ} {r : ι → ℝ} (h : ∀ i, F i ∈ Near L C r) : Bdd L F := by
  have sum : 0 ≤ ∑ j, |r j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨|C| + ∑ j, |r j|, by positivity, fun i => near_mono ?_ (fun j => ?_) (h i)⟩
  · linarith [le_abs_self C]
  · linarith [le_abs_self (r j), abs_nonneg C,
      Finset.single_le_sum (fun j _ => abs_nonneg (r j)) (Finset.mem_univ j)]

theorem Bdd.comp {I' : Type} (h : Bdd L F) (g : I' → I) : Bdd L fun i => F (g i) :=
  h.imp fun _ h => ⟨h.1, fun i => h.2 (g i)⟩

theorem Bdd.congr (h : Bdd L F) (eq : ∀ i v, F i v = F' i v) : Bdd L F' :=
  (funext fun i => funext (eq i) : F = F') ▸ h

theorem bdd_lattice (p : I → ProfileWithHeight) :
    Bdd L fun i v => (L v).hf.lattice (((L v).c : ℝ≥0) • p i) :=
  bdd_of_near fun i => near_lattice (p i)

theorem bounded_copy_lattice (a : Fin 2) (p : I → ProfileWithHeight) :
    Bdd L fun i v => cp (L v).hf a ((L v).hf.lattice (((L v).c : ℝ≥0) • p i)) :=
  (bdd_lattice fun i => (Symmetry.copy a • (p i).1, (p i).2)).congr fun i v => by
    rw [copy_lattice]
    simp [smul_comm (Symmetry.copy a)]

theorem bdd_ball (s : I → ℝ) : Bdd L fun i v => (L v).hf.place.ball ((L v).c * s i) ι :=
  bdd_of_near fun i => near_ball (s i)

theorem Bdd.mapSup (h : Bdd L F) (t : Matrix κ ι (𝓞 K)) (h' : Bdd L G) :
    Bdd L fun i v => (F i v).mapSup (t.map (L v).σ) (G i v) := by
  obtain ⟨C, -, h⟩ := h
  obtain ⟨C', -, h'⟩ := h'
  exact bdd_of_near fun i => near_mapSup (h i) t (h' i)

theorem Bdd.infComap (h : Bdd L F) (t : Matrix κ ι (𝓞 K)) (h' : Bdd L G) :
    Bdd L fun i v => (F i v).infComap (t.map (L v).σ) (G i v) := by
  obtain ⟨C, -, h⟩ := h
  obtain ⟨C', -, h'⟩ := h'
  exact bdd_of_near fun i => near_infComap (h i) t (h' i)

theorem Bdd.sup (h : Bdd L F) (h' : Bdd L F') : Bdd L fun i v => F i v ⊔ F' i v := by
  classical exact (h.mapSup 1 h').congr fun i v => by simp

theorem Bdd.inf (h : Bdd L F) (h' : Bdd L F') : Bdd L fun i v => F i v ⊓ F' i v := by
  classical exact (h.infComap 1 h').congr fun i v => by simp

theorem Bdd.op (s : Bool) (h : Bdd L F) (h' : Bdd L F') :
    Bdd L fun i v => op s (F i v) (F' i v) := by
  cases s
  · exact h.inf h'
  · exact h.sup h'

theorem Bdd.pi {J : Type} [Fintype J] {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι)
    {A : ∀ j, I → LatticeTuple L (μ j)} (h : ∀ j, Bdd L (A j)) :
    Bdd L fun i v => Sub.pi e fun j => A j i v := by
  choose C pos h using h
  have le (j) : C j ≤ ∑ j, C j := Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ j)
  exact bdd_of_near fun i => near_pi e fun j => near_mono (le j) (fun _ => le j) (h j i)

theorem Bdd.pow {U : I → LatticeTuple L Unit} (h : Bdd L U) : Bdd L fun i v => (U i v).pow ι :=
  Bdd.pi (.sigmaPUnit ι) (A := fun _ => U) fun _ => h

theorem Bdd.clamp (h : Bdd L F) (k : I → ℕ) :
    Bdd L fun i v => clamp ((L v).c * k i) (F i v) :=
  (((bdd_ball fun i => -(k i : ℝ)).inf h).sup (bdd_ball fun i => (k i : ℝ))).congr fun i v => by
    simp [ExactProducts.clamp]

theorem Bdd.img (h : Bdd L G) {t : Matrix ρ κ (𝓞 K)} (ht : t.mulVec.Surjective) :
    Bdd L fun i v => img (t.map (L v).σ) (G i v) := by
  obtain ⟨C, -, h⟩ := h
  exact bdd_of_near fun i => near_img (h i) ht

theorem Bdd.limit {J : Type} {H : I × J → LatticeTuple L ι} (h : Bdd L H) (l : Filter J) [l.NeBot]
    (lim : ∀ i v, Tendsto (fun j => H (i, j) v) l (𝓝 (F i v))) : Bdd L F :=
  h.imp fun _ h => ⟨h.1, fun i => isClosed_near.mem_of_tendsto (tendsto_pi_nhds.2 (lim i))
    (.of_forall fun j => h.2 (i, j))⟩

omit [Fintype ι] [Fintype κ] [Fintype ρ] in
theorem onRows_map {O O' : Type} [CommRing O] [CommRing O'] (σ : O →+* O') (v : Matrix ρ κ O) :
    (onRows ι v).map σ = onRows ι (v.map σ) := by
  ext x y
  simp [onRows, Matrix.one_apply, apply_ite σ]

theorem rowNorm_onRows (v : Matrix ρ κ (𝓞 K)) (x : ι × ρ) :
    (onRows ι v).rowNorm x = v.rowNorm x.2 := by
  classical
  have entry (i k) : house ((onRows ι v x (i, k) : 𝓞 K) : K) =
      if x.1 = i then house (v x.2 k : K) else 0 := by
    by_cases h : x.1 = i <;> simp [onRows, Matrix.one_apply, h, house]
  simp only [rowNorm, Fintype.sum_prod_type, entry]
  rw [Finset.sum_comm]
  simp

omit [Fintype ι] [Fintype ρ] in
theorem colDiag_map {O O' : Type} [CommRing O] [CommRing O'] (σ : O →+* O') (a : ρ → O) :
    (colDiag ι a).map σ = colDiag ι fun j => σ (a j) := by
  ext x y
  simp [colDiag, diagonal_apply, apply_ite σ]

theorem rowNorm_colDiag (a : ρ → ℕ) (x : ι × ρ) :
    (colDiag ι fun j => (a j : 𝓞 K)).rowNorm x = a x.2 := by
  classical
  rw [rowNorm, Finset.sum_eq_single x (fun y _ ne => by simp [colDiag, diagonal_apply, ne.symm, house])
    (by simp)]
  simpa [colDiag] using house_intCast (K := K) (a x.2)

end ExactProducts
