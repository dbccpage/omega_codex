import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.LaurentMatrices
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ProductGroups
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.Averaging
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.LocalHypotheses
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerTensorProducts.Uniqueness
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerTensorProducts.GeneralLinearLocalCase
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
section
open Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Cl
open LocalFactorsTheory
section kr
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → Type} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
def kr (M : ∀ i, Matrix (d i) (d i) ℂ) : Matrix (∀ i, d i) (∀ i, d i) ℂ := Matrix.of fun x y => ∏ i, M i (x i) (y i)
def tv (a : ∀ i, d i → ℂ) : (∀ i, d i) → ℂ := fun x => ∏ i, a i (x i)
theorem tensorVector_dotProduct (a b : ∀ i, d i → ℂ) : tv a ⬝ᵥ tv b = ∏ i, a i ⬝ᵥ b i := by
  simp only [dotProduct, tv, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
theorem piKronecker_mulVec (M : ∀ i, Matrix (d i) (d i) ℂ) (u : ∀ i, d i → ℂ) :
    kr M *ᵥ tv u = tv fun i => M i *ᵥ u i := by
  funext x
  simp only [mulVec, dotProduct, kr, tv, of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
theorem piKronecker_mul₆ (M N : ∀ i, Matrix (d i) (d i) ℂ) : kr M * kr N = kr fun i => M i * N i := by
  ext x y
  simp only [Matrix.mul_apply, kr, of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
theorem piKronecker_one₅ : kr (fun i => (1 : Matrix (d i) (d i) ℂ)) = 1 := by
  ext x y
  simp only [kr, of_apply, one_apply, Finset.prod_ite_zero, Finset.prod_const_one]
  by_cases h : x = y
  · simp [h]
  · have : ¬ ∀ i, x i = y i := fun e => h (funext e)
    simp [h, this]
def sg (i : ι) : Matrix (d i) (d i) ℂ →* Matrix (∀ i, d i) (∀ i, d i) ℂ where
  toFun M := kr (Function.update (fun j => (1 : Matrix (d j) (d j) ℂ)) i M)
  map_one' := by rw [Function.update_eq_self_iff.2 rfl]; exact piKronecker_one₅
  map_mul' M N := by
    rw [piKronecker_mul₆]; congr 1; funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h]
theorem prod_map_sg_eq_kronecker (L : List ι) (h : L.Nodup) (P : ∀ i, Matrix (d i) (d i) ℂ) :
    (L.map fun i => sg i (P i)).prod = kr fun i => if i ∈ L then P i else 1 := by
  induction L with
  | nil => simpa using piKronecker_one₅.symm
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ih (List.nodup_cons.1 h).2]
    change kr _ * _ = _
    rw [piKronecker_mul₆]; congr 1; funext j
    by_cases e : j = a
    · subst e; simp [(List.nodup_cons.1 h).1]
    · simp [e]
theorem isUnit_sg (i : ι) {M : Matrix (d i) (d i) ℂ} (h : IsUnit M) : IsUnit (sg i M) := h.map _
theorem singleKronecker_apply (i : ι) (M : Matrix (d i) (d i) ℂ) (x y : ∀ i, d i) :
    sg i M x y = M (x i) (y i) * ∏ j ∈ Finset.univ.erase i, (1 : Matrix (d j) (d j) ℂ) (x j) (y j) := by
  change ∏ j, _ = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
theorem singleKronecker_algebraMap_sub (i : ι) (e : ℂ) (M : Matrix (d i) (d i) ℂ) :
    sg i (algebraMap ℂ _ e - M) = algebraMap ℂ _ e - sg i M := by
  have h1 : sg i (1 : Matrix (d i) (d i) ℂ) = 1 := map_one _
  ext x y
  have h2 := congrFun (congrFun h1 x) y
  rw [singleKronecker_apply] at h2
  simp only [Matrix.sub_apply, singleKronecker_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, smul_eq_mul]
  rw [sub_mul, mul_assoc, h2]
theorem mem_spectrum_of_singleKronecker (i : ι) {M : Matrix (d i) (d i) ℂ} {e : ℂ} (h : e ∈ spectrum ℂ (sg i M)) : e ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff] at h ⊢
  exact fun u => h (singleKronecker_algebraMap_sub i e M ▸ u.map (sg i))
end kr
section dat
variable {σ : Type} [Fintype σ] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {K : Type} [TopologicalSpace K]
def P1 {X : Type} [Fintype X] [DecidableEq X] (U : Fin n → Matrix X X ℂ) (a : Fin n → ℕ) : Matrix X X ℂ :=
  (List.ofFn fun i => U i ^ a i).prod
def matrixProductOverPlaces {X : Type} [Fintype X] [DecidableEq X] (L : List ι) (U : ι → Fin n → Matrix X X ℂ) (a : ι → Fin n → ℕ) :
    Matrix X X ℂ := (L.map fun w => P1 (U w) (a w)).prod
def D1 (q : ℝ) (S : Fin n → (σ → ℂ) → ℂ → Prop) (G : (σ → ℂ) → (Fin n → ℕ) → K → ℂ) (X : Type) [Fintype X]
    [DecidableEq X] : Prop :=
  ∃ (U : Fin n → (σ → ℂ) → Matrix X X ℂ) (l : (σ → ℂ) → X → ℂ) (u : K → (σ → ℂ) → X → ℂ), IsLocallyConstant u ∧
    (∀ i j j', Laurent q fun z => U i z j j') ∧ (∀ j, Laurent q fun z => l z j) ∧
    (∀ k j, Laurent q fun z => u k z j) ∧ (∀ i z, ∀ e ∈ spectrum ℂ (U i z), S i z e) ∧
    ∀ z k a, G z a k = l z ⬝ᵥ P1 (fun i => U i z) a *ᵥ u k z
def HasIndexedMatrixData (q : ℝ) (L : List ι) (S : ι → Fin n → (σ → ℂ) → ℂ → Prop) (G : (σ → ℂ) → (ι → Fin n → ℕ) → K → ℂ)
    (X : Type) [Fintype X] [DecidableEq X] : Prop :=
  ∃ (U : ι → Fin n → (σ → ℂ) → Matrix X X ℂ) (l : (σ → ℂ) → X → ℂ) (u : K → (σ → ℂ) → X → ℂ), IsLocallyConstant u ∧
    (∀ w i j j', Laurent q fun z => U w i z j j') ∧ (∀ j, Laurent q fun z => l z j) ∧
    (∀ k j, Laurent q fun z => u k z j) ∧ (∀ w i z, ∀ e ∈ spectrum ℂ (U w i z), S w i z e) ∧
    ∀ z k a, G z a k = l z ⬝ᵥ matrixProductOverPlaces L (fun w i => U w i z) a *ᵥ u k z
def HasMatrixData (q : ℝ) (L : List ι) (S : ι → Fin n → (σ → ℂ) → ℂ → Prop) (G : (σ → ℂ) → (ι → Fin n → ℕ) → K → ℂ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X), HasIndexedMatrixData q L S G X
variable {q : ℝ} {L : List ι} {S : ι → Fin n → (σ → ℂ) → ℂ → Prop}
theorem lc_pi {κ Y : Type} [Finite κ] {Z : κ → Type} {f : ∀ i, K → Z i} (h : ∀ i, IsLocallyConstant (f i))
    (Φ : (∀ i, Z i) → Y) : IsLocallyConstant fun k => Φ fun i => f i k := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  choose V hV hx e using fun i => (IsLocallyConstant.iff_exists_open _).1 (h i) x
  exact ⟨⋂ i, V i, isOpen_iInter_of_finite hV, Set.mem_iInter.2 hx, fun y hy => by
    congr 1; funext i; exact e i y (Set.mem_iInter.1 hy i)⟩
theorem D1.matrixData_tensor_indexed (hL : L.Nodup) (hm : ∀ w, w ∈ L) {d : ι → Type} [∀ w, Fintype (d w)] [∀ w, DecidableEq (d w)]
    {G : ∀ _ : ι, (σ → ℂ) → (Fin n → ℕ) → K → ℂ} (h : ∀ w, D1 q (S w) (G w) (d w)) :
    HasIndexedMatrixData q L S (fun z a k => ∏ w, G w z (a w) k) (∀ w, d w) := by
  choose U l u hu hU hl huL hs e using h
  refine ⟨fun w i z => sg w (U w i z), fun z => tv fun w => l w z, fun k z => tv fun w => u w k z,
    lc_pi hu fun f z => tv fun w => f w z, fun w i x y => ?_, fun x => ?_, fun k x => ?_, fun w i z e he => ?_,
    fun z k a => ?_⟩
  · simp only [singleKronecker_apply]; exact (hU w i _ _).mul (Laurent.const _)
  · exact SymplecticTransfer.LC.laurent_finset_prod₂ _ fun w _ => hl w _
  · exact SymplecticTransfer.LC.laurent_finset_prod₂ _ fun w _ => huL w _ _
  · exact hs w i z e (mem_spectrum_of_singleKronecker w he)
  · have e1 : matrixProductOverPlaces L (fun w i => sg w (U w i z)) a = kr fun w => P1 (fun i => U w i z) (a w) := by
      have : ∀ w, P1 (fun i => sg w (U w i z)) (a w) = sg w (P1 (fun i => U w i z) (a w)) := fun w => by
        simp only [P1, map_list_prod, List.map_ofFn, Function.comp_def, map_pow]
      simp only [matrixProductOverPlaces, this]
      rw [prod_map_sg_eq_kronecker L hL]; simp [hm]
    rw [e1, piKronecker_mulVec, tensorVector_dotProduct]
    exact Finset.prod_congr rfl fun w _ => e w z k (a w)
def fbH (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    Matrix X X ℂ × Matrix Y Y ℂ →* Matrix (X ⊕ Y) (X ⊕ Y) ℂ where
  toFun p := fromBlocks p.1 0 0 p.2
  map_one' := by simp
  map_mul' p p' := by simp [fromBlocks_multiply]
theorem mem_spectrum_fromBlocks {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {A : Matrix X X ℂ}
    {B : Matrix Y Y ℂ} {e : ℂ} (h : e ∈ spectrum ℂ (fromBlocks A 0 0 B)) : e ∈ spectrum ℂ A ∨ e ∈ spectrum ℂ B := by
  by_contra c
  rw [not_or, spectrum.mem_iff, spectrum.mem_iff, not_not, not_not] at c
  rw [spectrum.mem_iff] at h
  refine h ?_
  have := (Prod.isUnit_iff.2 ⟨c.1, c.2⟩ : IsUnit (_ , _)).map (fbH X Y)
  convert this using 1
  ext (i | i) (j | j) <;> simp [fbH, Algebra.algebraMap_eq_smul_one, one_apply]
theorem pU_fromBlocks {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (L : List ι)
    (A : ι → Fin n → Matrix X X ℂ) (B : ι → Fin n → Matrix Y Y ℂ) (a) :
    matrixProductOverPlaces L (fun w i => fromBlocks (A w i) 0 0 (B w i)) a = fromBlocks (matrixProductOverPlaces L A a) 0 0 (matrixProductOverPlaces L B a) := by
  have h1 : ∀ w, P1 (fun i => fbH X Y (A w i, B w i)) (a w) = fbH X Y (P1 (A w) (a w), P1 (B w) (a w)) := fun w => by
    have e : (P1 (A w) (a w), P1 (B w) (a w)) = (List.ofFn fun i => ((A w i, B w i) ^ a w i :
        Matrix X X ℂ × Matrix Y Y ℂ)).prod := by
      apply Prod.ext
      · have := map_list_prod (MonoidHom.fst (Matrix X X ℂ) (Matrix Y Y ℂ))
          (List.ofFn fun i => ((A w i, B w i) ^ a w i : Matrix X X ℂ × Matrix Y Y ℂ))
        simpa [P1, List.map_ofFn, Function.comp_def] using this.symm
      · have := map_list_prod (MonoidHom.snd (Matrix X X ℂ) (Matrix Y Y ℂ))
          (List.ofFn fun i => ((A w i, B w i) ^ a w i : Matrix X X ℂ × Matrix Y Y ℂ))
        simpa [P1, List.map_ofFn, Function.comp_def] using this.symm
    rw [e, map_list_prod, P1, List.map_ofFn]
    simp only [Function.comp_def, map_pow]
  have h2 : (matrixProductOverPlaces L A a, matrixProductOverPlaces L B a) = (L.map fun w => ((P1 (A w) (a w), P1 (B w) (a w)) :
      Matrix X X ℂ × Matrix Y Y ℂ)).prod := by
    apply Prod.ext
    · have := map_list_prod (MonoidHom.fst (Matrix X X ℂ) (Matrix Y Y ℂ))
        (L.map fun w => ((P1 (A w) (a w), P1 (B w) (a w)) : Matrix X X ℂ × Matrix Y Y ℂ))
      simpa [List.map_map, Function.comp_def, matrixProductOverPlaces] using this.symm
    · have := map_list_prod (MonoidHom.snd (Matrix X X ℂ) (Matrix Y Y ℂ))
        (L.map fun w => ((P1 (A w) (a w), P1 (B w) (a w)) : Matrix X X ℂ × Matrix Y Y ℂ))
      simpa [List.map_map, Function.comp_def, matrixProductOverPlaces] using this.symm
  change matrixProductOverPlaces L (fun w i => fbH X Y (A w i, B w i)) a = fbH X Y (matrixProductOverPlaces L A a, matrixProductOverPlaces L B a)
  rw [h2, map_list_prod, matrixProductOverPlaces, List.map_map]
  simp only [Function.comp_def, h1]
variable {G G' : (σ → ℂ) → (ι → Fin n → ℕ) → K → ℂ}
theorem HasMatrixData.add (h : HasMatrixData q L S G) (h' : HasMatrixData q L S G') : HasMatrixData q L S fun z a k => G z a k + G' z a k := by
  obtain ⟨X, _, _, U, l, u, hu, hU, hl, huL, hs, e⟩ := h
  obtain ⟨Y, _, _, U', l', u', hu', hU', hl', huL', hs', e'⟩ := h'
  refine ⟨X ⊕ Y, inferInstance, inferInstance, fun w i z => fromBlocks (U w i z) 0 0 (U' w i z),
    fun z => Sum.elim (l z) (l' z), fun k z => Sum.elim (u k z) (u' k z),
    lc_pi (κ := Bool) (Z := fun b => cond b _ _) (f := fun b => match b with | true => u | false => u')
      (fun b => by cases b <;> assumption) fun f z => Sum.elim (f true z) (f false z),
    fun w i x y => ?_, fun x => ?_, fun k x => ?_, fun w i z c hc => ?_, fun z k a => ?_⟩
  · rcases x with x | x <;> rcases y with y | y <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply]
    exacts [hU .., Laurent.const 0, Laurent.const 0, hU' ..]
  · rcases x with x | x <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [hl x, hl' x]
  · rcases x with x | x <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [huL k x, huL' k x]
  · exact (mem_spectrum_fromBlocks hc).elim (hs w i z c) (hs' w i z c)
  · dsimp only
    rw [pU_fromBlocks, e, e', fromBlocks_mulVec]
    simp [Function.comp_def, dotProduct, Fintype.sum_sum_type]
theorem HasMatrixData.smul (c : ℂ) (h : HasMatrixData q L S G) : HasMatrixData q L S fun z a k => c * G z a k := by
  obtain ⟨X, _, _, U, l, u, hu, hU, hl, huL, hs, e⟩ := h
  refine ⟨X, _, _, U, fun z => c • l z, u, hu, hU, fun j => ?_, huL, hs, fun z k a => ?_⟩
  · simpa using (Laurent.const c).mul (hl j)
  · dsimp only
    rw [e, smul_dotProduct, smul_eq_mul]
theorem HasMatrixData.zero : HasMatrixData q L S fun (z : σ → ℂ) (a : ι → Fin n → ℕ) (k : K) => (0 : ℂ) :=
  ⟨Empty, inferInstance, inferInstance, fun _ _ _ => 0, fun _ => 0, fun _ _ => 0, IsLocallyConstant.const _,
    fun _ _ j => j.elim, fun j => j.elim, fun _ j => j.elim, fun w i z e he => by
      simp [spectrum.of_subsingleton] at he, fun z k a => by simp [dotProduct]⟩
theorem HasMatrixData.fin (h : HasMatrixData q L S G) : ∃ D, HasIndexedMatrixData q L S G (Fin D) := by
  obtain ⟨X, _, _, U, l, u, hu, hU, hl, huL, hs, e⟩ := h
  let r := Fintype.equivFin X
  let R := reindexAlgEquiv ℂ ℂ r
  refine ⟨_, fun w i z => R (U w i z), fun z x => l z (r.symm x), fun k z x => u k z (r.symm x),
    hu.comp fun f z x => f z (r.symm x), fun w i x y => hU w i _ _, fun x => hl _, fun k x => huL k _,
    fun w i z c hc => hs w i z c (by rwa [AlgEquiv.spectrum_eq] at hc), fun z k a => ?_⟩
  have e1 : matrixProductOverPlaces L (fun w i => R (U w i z)) a = R (matrixProductOverPlaces L (fun w i => U w i z) a) := by
    simp only [matrixProductOverPlaces, P1, map_list_prod, List.map_map, List.map_ofFn, Function.comp_def, map_pow]
  rw [e1, e]
  simp only [R, reindexAlgEquiv_apply, reindex_apply, dotProduct, mulVec, submatrix_apply]
  rw [← Equiv.sum_comp r.symm]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [← Equiv.sum_comp r.symm]
end dat
end UnitaryLift.Cl
end
end
section
open Matrix Filter Topology
open scoped Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Cl
open LocalFactorsTheory
section tw
variable {K : Type} [Group K] {Y : Type}
def bi (u : K → Y) : Subgroup K where
  carrier := {j | ∀ k k', u (k * j * k') = u (k * k')}
  one_mem' k k' := by simp
  mul_mem' {a b} ha hb k k' := by
    rw [show k * (a * b) * k' = k * a * (b * k') by group, ha k (b * k'), ← mul_assoc, hb]
  inv_mem' {j} h k k' := by
    rw [← h (k * j⁻¹) k']; congr 1; group
theorem mem_bi {u : K → Y} {j} : j ∈ bi u ↔ ∀ k k', u (k * j * k') = u (k * k') := Iff.rfl
instance (u : K → Y) : (bi u).Normal := ⟨fun j h g k k' => by
  rw [show k * (g * j * g⁻¹) * k' = k * g * j * (g⁻¹ * k') by group, h]; congr 1; group⟩
variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
theorem bi_open {u : K → Y} (hu : IsLocallyConstant u) : IsOpen (bi u : Set K) := by
  let f : (K × K) × K → Y := fun p => u (p.1.1 * p.2 * p.1.2)
  let g : (K × K) × K → Y := fun p => u (p.1.1 * p.1.2)
  have hf : IsLocallyConstant f := hu.comp_continuous (by fun_prop)
  have hg : IsLocallyConstant g := hu.comp_continuous (by fun_prop)
  have hn : IsOpen {p | f p = g p} := (hf.prodMk hg) {y | y.1 = y.2}
  obtain ⟨a, b, -, hb, ha, h1, hab⟩ := generalized_tube_lemma (s := Set.univ) isCompact_univ (t := {(1 : K)})
    isCompact_singleton hn (by rintro ⟨p, j⟩ ⟨-, h⟩; obtain rfl : j = 1 := h; simp [f, g])
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ (Filter.mem_of_superset (hb.mem_nhds (h1 rfl)) fun j hj k k' => ?_)
  exact @hab ((k, k'), j) ⟨ha (Set.mem_univ _), hj⟩
end tw
section perm
variable {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
def RightTranslationMatrix : Q →* Matrix Q Q ℂ where
  toFun t := Matrix.of fun x y => if y = x * t then 1 else 0
  map_one' := by ext x y; simp [one_apply, eq_comm]
  map_mul' s t := by
    ext x y
    simp only [Matrix.mul_apply, of_apply]
    rw [Finset.sum_eq_single (x * s) (fun j _ hj => by simp [hj]) (by simp)]
    simp [mul_assoc]
variable {X : Type} [Fintype X] [DecidableEq X]
def kH (X Q : Type) [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q] :
    Matrix X X ℂ × Matrix Q Q ℂ →* Matrix (X × Q) (X × Q) ℂ where
  toFun p := p.1 ⊗ₖ p.2
  map_one' := by simp
  map_mul' p p' := by simp [Matrix.mul_kronecker_mul]
theorem list_pair {A B : Type} [Monoid A] [Monoid B] (L : List (A × B)) :
    L.prod = ((L.map Prod.fst).prod, (L.map Prod.snd).prod) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.prod_cons, List.map_cons, ih]; rfl
theorem dotProduct_kronecker_regular_mulVec (l : X → ℂ) (M : Matrix X X ℂ) (s : Q) (v : X × Q → ℂ) :
    (fun p : X × Q => if p.2 = 1 then l p.1 else 0) ⬝ᵥ (M ⊗ₖ RightTranslationMatrix s) *ᵥ v = l ⬝ᵥ M *ᵥ fun y => v (y, s) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, RightTranslationMatrix, MonoidHom.coe_mk, OneHom.coe_mk,
    of_apply]
  simp
theorem exists_spectrum_norm_eq_of_kronecker {U : Matrix X X ℂ} {s : Q} {e : ℂ} (h : e ∈ spectrum ℂ (U ⊗ₖ RightTranslationMatrix s)) :
    ∃ e' ∈ spectrum ℂ U, ‖e'‖ = ‖e‖ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty (X × Q) := inferInstance
    simp [spectrum.of_subsingleton] at h
  have hN : 0 < Fintype.card Q := Fintype.card_pos
  set N := Fintype.card Q
  have e1 : (U ⊗ₖ RightTranslationMatrix s) ^ N = (U ^ N) ⊗ₖ (1 : Matrix Q Q ℂ) := by
    have : (U ⊗ₖ RightTranslationMatrix s) = kH X Q (U, RightTranslationMatrix s) := rfl
    rw [this, ← map_pow]
    change (U ^ N) ⊗ₖ ((RightTranslationMatrix s) ^ N) = _
    rw [← map_pow, pow_card_eq_one, map_one]
  have e2 := spectrum.pow_mem_pow _ N h
  rw [e1] at e2
  have e3 : e ^ N ∈ spectrum ℂ (U ^ N) := by
    rw [spectrum.mem_iff] at e2 ⊢
    intro c
    refine e2 ?_
    have := c.map (MonoidHom.comp (kH X Q) (MonoidHom.inl _ _))
    convert this using 1
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [kH, Algebra.algebraMap_eq_smul_one, one_apply, sub_mul, Matrix.sub_apply]
    by_cases h1 : b = d <;> by_cases h2 : a = c <;> simp [h1, h2]
  rw [spectrum.map_pow_of_pos _ hN] at e3
  obtain ⟨e', h', h''⟩ := e3
  refine ⟨e', h', ?_⟩
  have := congrArg norm h''
  simp only [norm_pow] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hN.ne').1 this
end perm
section twd
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {σ : Type} [Fintype σ] {n : ℕ} {q : ℝ} {S S' : Fin n → (σ → ℂ) → ℂ → Prop}
  {G : (σ → ℂ) → (Fin n → ℕ) → K → ℂ}
theorem D1.twist {X : Type} [Fintype X] [DecidableEq X] (h : D1 q S G X) (d : Fin n → K)
    (hS : ∀ i z e e', S i z e' → ‖e'‖ = ‖e‖ → S' i z e) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y),
      D1 q S' (fun z a k => G z a ((List.ofFn fun i => d i ^ a i).prod * k)) Y := by
  classical
  obtain ⟨U, l, u, hu, hU, hl, huL, hs, e⟩ := h
  have hB := bi_open hu
  have : Finite (K ⧸ bi u) := Subgroup.quotient_finite_of_isOpen _ hB
  have : Fintype (K ⧸ bi u) := Fintype.ofFinite _
  let π : K →* K ⧸ bi u := QuotientGroup.mk' _
  have hout : ∀ g k, u ((π g).out * k) = u (g * k) := fun g k => by
    obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul (bi u) g
    change u ((g : K ⧸ bi u).out * k) = _
    rw [hb]; exact b.2 g k
  refine ⟨X × (K ⧸ bi u), inferInstance, inferInstance, fun i z => U i z ⊗ₖ RightTranslationMatrix (π (d i)),
    fun z p => if p.2 = 1 then l z p.1 else 0, fun k z p => u (p.2.out * k) z p.1, ?_, fun i p p' => ?_, fun p => ?_,
    fun k p => huL _ _, fun i z c hc => ?_, fun z k a => ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro k
    refine ⟨(fun x => k⁻¹ * x) ⁻¹' (bi u : Set K), hB.preimage (by fun_prop), by simp [one_mem], fun k' hk' => ?_⟩
    have e1 : ∀ t : K ⧸ bi u, u (t.out * k') = u (t.out * k) := fun t => by
      have := hk' (t.out * k) 1
      simpa [mul_assoc] using this
    funext z p; rw [e1]
  · simp only [kroneckerMap_apply]; exact (hU i _ _).mul (Laurent.const _)
  · dsimp only
    split_ifs
    exacts [hl _, Laurent.const 0]
  · obtain ⟨e', h1, h2⟩ := exists_spectrum_norm_eq_of_kronecker hc
    exact hS i z c e' (hs i z e' h1) h2
  · have e1 : P1 (fun i => U i z ⊗ₖ RightTranslationMatrix (π (d i))) a =
        P1 (fun i => U i z) a ⊗ₖ RightTranslationMatrix (π (List.ofFn fun i => d i ^ a i).prod) := by
      have : ∀ i, (U i z ⊗ₖ RightTranslationMatrix (π (d i))) ^ a i = kH X _ (U i z ^ a i, RightTranslationMatrix (π (d i ^ a i))) := fun i => by
        rw [show (U i z ⊗ₖ RightTranslationMatrix (π (d i))) = kH X _ (U i z, RightTranslationMatrix (π (d i))) from rfl, ← map_pow]
        simp only [Prod.pow_mk, map_pow]
      simp only [P1, this]
      have e2 : (List.ofFn fun i => kH X (K ⧸ bi u) (U i z ^ a i, RightTranslationMatrix (π (d i ^ a i)))).prod =
          kH X _ (List.ofFn fun i => ((U i z ^ a i, RightTranslationMatrix (π (d i ^ a i))) : Matrix X X ℂ × Matrix _ _ ℂ)).prod := by
        rw [map_list_prod, List.map_ofFn]; rfl
      rw [e2, list_pair, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, List.map_ofFn, List.map_ofFn]
      rfl
    dsimp only
    rw [e, e1, dotProduct_kronecker_regular_mulVec]
    change _ = l z ⬝ᵥ _ *ᵥ fun y => u ((π _).out * k) z y
    rw [hout]
end twd
section pull
variable {K K' : Type} [TopologicalSpace K] [TopologicalSpace K'] {σ σ' : Type} [Fintype σ] [Fintype σ'] {n : ℕ}
  {q q' : ℝ} {S : Fin n → (σ → ℂ) → ℂ → Prop} {S' : Fin n → (σ' → ℂ) → ℂ → Prop}
  {G : (σ → ℂ) → (Fin n → ℕ) → K → ℂ} {G' : (σ' → ℂ) → (Fin n → ℕ) → K' → ℂ}
theorem D1.pull {X : Type} [Fintype X] [DecidableEq X] (h : D1 q S G X) (ζ : (σ' → ℂ) → σ → ℂ)
    (hζ : ∀ F, Laurent q F → Laurent q' fun z => F (ζ z)) (f : K' → K) (hf : Continuous f)
    (hS : ∀ i z e, S i (ζ z) e → S' i z e) (hG : ∀ z a k, G' z a k = G (ζ z) a (f k)) : D1 q' S' G' X := by
  obtain ⟨U, l, u, hu, hU, hl, huL, hs, e⟩ := h
  exact ⟨fun i z => U i (ζ z), fun z => l (ζ z), fun k z => u (f k) (ζ z),
    (hu.comp_continuous hf).comp fun g z => g (ζ z), fun i j j' => hζ _ (hU i j j'), fun j => hζ _ (hl j),
    fun k j => hζ _ (huL _ j), fun i z c hc => hS i z c (hs i _ c hc), fun z k a => by rw [hG, e]⟩
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : List ι} {T : ι → Fin n → (σ → ℂ) → ℂ → Prop}
theorem D1.matrixData_tensor (hL : L.Nodup) (hm : ∀ w, w ∈ L) {G : ∀ _ : ι, (σ → ℂ) → (Fin n → ℕ) → K → ℂ}
    (h : ∀ w, ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y), D1 q (T w) (G w) Y) :
    HasMatrixData q L T fun z a k => ∏ w, G w z (a w) k := by
  choose Y i1 i2 h using h
  letI := i1; letI := i2
  exact ⟨∀ w, Y w, inferInstance, inferInstance, D1.matrixData_tensor_indexed hL hm h⟩
end pull
end UnitaryLift.Cl
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.BlockParabolicSections
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Jac
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem generalLinearDatum_torus_eq {ι : Type} [Fintype ι] [DecidableEq ι] (ν : ι → ℤ) : (glD v ι).t ν = tG v ν :=
  Function.invFun_eq (f := (glD v ι).φ) ⟨tG v ν, rfl⟩
theorem levi_lev {β : Blocks n} (l : ∀ i, GL (β.B i) (Fv F v)) : β.levi l ∈ weightLeviGL v (mu β) :=
  mem_weightLeviGL.2 fun a b h => by
    simp only [Blocks.levi_val, Blocks.leviMatrix]
    exact dif_neg fun e => h (by simp [mu, e])
variable {𝔣 : Fam n v}
theorem dl_eq_prod_smul_of_scalar {l : G4.LL 𝔣} {c : Fin 𝔣.β.r → ℂ} (hc : ∀ i, (𝔣.δ i).π (l i) = c i • 1) (y : 𝔣.Y) :
    G4.dl 𝔣 l y = (∏ i, c i) • y := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul, G4.dl_tprod_eq_tprod_apply]
    simp only [hc, LinearMap.smul_apply, Module.End.one_apply]
    rw [MultilinearMap.map_smul_univ, smul_comm]
  | add a b ha hb => rw [map_add, ha, hb, smul_add]
theorem exists_dl_eq_smul_of_uniformiser_pow (k : ℕ) {l : G4.LL 𝔣} (hl : 𝔣.β.HasLeviComponent l (tG v (k • mu 𝔣.β))) : ∃ c : ℂ, ∀ y, G4.dl 𝔣 l y = c • y := by
  have : ∀ i, ∃ c : ℂ, (𝔣.δ i).π (l i) = c • 1 := fun i => by
    have e : l i = tG v (fun a : 𝔣.β.B i => (k • mu 𝔣.β) a.1) := Units.ext (Matrix.ext fun a b => by
      rw [← hl.2 i a b]
      show (diagonal fun a => (unif v ^ (k • mu 𝔣.β) a).val) a.1 b.1 =
        (diagonal fun a : 𝔣.β.B i => (unif v ^ (k • mu 𝔣.β) a.1).val) a b
      simp only [diagonal_apply, Subtype.ext_iff])
    rw [e, ← generalLinearDatum_torus_eq]
    exact (glD v (𝔣.β.B i)).cen_scalar (𝔣.δ i).smooth (𝔣.δ i).irr _ (AddSubgroup.mem_top _)
      fun a b _ => by simp [mu, a.2, b.2]
  choose c hc using this
  exact ⟨∏ i, c i, dl_eq_prod_smul_of_scalar hc⟩
theorem exists_cyc : ∃ w : 𝔣.Y, ∀ y, y ∈ Submodule.span ℂ (Set.range fun l => G4.dl 𝔣 l w) := by
  by_cases h : ∃ w : 𝔣.Y, w ≠ 0
  · obtain ⟨w, hw⟩ := h
    refine ⟨w, fun y => ?_⟩
    rcases invariant_dl_eq_bot_or_top 𝔣 (Submodule.span ℂ (Set.range fun l => G4.dl 𝔣 l w)) (fun g x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        exact Submodule.subset_span ⟨g * l, by simp only [map_mul, Module.End.mul_apply]⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx) with e | e
    · exact absurd ((Submodule.eq_bot_iff _).1 e w (Submodule.subset_span ⟨1, by simp⟩)) hw
    · rw [e]; trivial
  · exact ⟨0, fun y => by rw [not_not.1 (not_exists.1 h y)]; exact zero_mem _⟩
theorem exists_fix (w : 𝔣.Y) : ∃ M, 0 < M ∧ ∀ l : G4.LL 𝔣, (∀ i, l i ∈ PrincipalCongruenceSubgroupGL v (𝔣.β.B i) M) → G4.dl 𝔣 l w = w := by
  have h := G4.tensorRep_eventually_fixes 𝔣 w
  rw [Filter.Eventually, nhds_pi] at h
  obtain ⟨I, -, t, ht, hsub⟩ := Filter.mem_pi.1 h
  choose mi hmi using fun i => exists_principalCongruenceSubgroupGL (ht i)
  refine ⟨Finset.univ.sup mi + 1, by omega, fun l hl => hsub fun i _ => hmi i (l i) (principalCongruenceSubgroupGL_anti ?_ (hl i))⟩
  have := Finset.le_sup (f := mi) (Finset.mem_univ i); omega
end UnitaryLift.BlockParabolicSections
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.BlockParabolicSections
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Jac
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {𝔣 : Fam n v} {z : Fin 𝔣.β.r → ℂ}
theorem cut {m : ℕ} (St : GL (Fin n) (Fv F v) → Prop) [DecidablePred St]
    (hQ : ∀ l q g, 𝔣.β.HasLeviComponent l q → (St (q * g) ↔ St g))
    (hK : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, ∀ g, (St (g * j) ↔ St g))
    {φ} (hφ : φ ∈ 𝔣.InducedFamilySpace z) (hfix : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt j φ = φ) :
    (fun g => if St g then φ g else 0) ∈ 𝔣.InducedFamilySpace z ∧
      ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt j (fun g => if St g then φ g else 0) = fun g => if St g then φ g else 0 := by
  have fix : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m,
      rt j (fun g => if St g then φ g else 0) = fun g => if St g then φ g else 0 := fun j hj => funext fun g => by
    show (if St (g * j) then φ (g * j) else 0) = _
    rw [show φ (g * j) = rt j φ g from rfl, hfix j hj]
    by_cases h : St g
    · rw [if_pos ((hK j hj g).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((hK j hj g).1 h')), if_neg h]
  refine ⟨Fam.mem_Pi.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, principalCongruenceSubgroupGL_open m, fix⟩, fun l q g hq => ?_⟩, fix⟩
  show (if St (q * g) then φ (q * g) else 0) = chi 𝔣 z l • G4.dl 𝔣 l (if St g then φ g else 0)
  by_cases h : St g
  · rw [if_pos ((hQ l q g hq).2 h), if_pos h, eqv_of_mem hφ l q g hq]
  · rw [if_neg (fun h' => h ((hQ l q g hq).1 h')), if_neg h, map_zero, smul_zero]
section
variable {A : Submodule ℂ (GL (Fin n) (Fv F v) → 𝔣.Y)} (hA : ∀ g, ∀ φ ∈ A, rt g φ ∈ A)
  (hAe : ∀ φ ∈ A, φ ∈ 𝔣.InducedFamilySpace z)
include hA hAe
theorem mem_of_P {m : ℕ} (hm : 0 < m) (hy : ∀ y, P A y (· ∈ PrincipalCongruenceSubgroupGL v (Fin n) m)) {φ} (hφ : φ ∈ 𝔣.InducedFamilySpace z)
    (hfix : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt j φ = φ)
    (hs : ∀ g, φ g ≠ 0 → ∃ l p j, 𝔣.β.HasLeviComponent l p ∧ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * j) : φ ∈ A := by
  classical
  obtain ⟨hS, hr⟩ := support_and_restriction_of_principalCongruence hm (eqv_of_mem hφ) hfix hs
  obtain ⟨ψ, hψ, hψs, hψr⟩ := hy (φ 1)
  have : φ - ψ = 0 := uniq (eqv_of_mem (sub_mem hφ (hAe ψ hψ))) (fun g hg => by
      by_cases h1 : φ g = 0
      · exact hψs g (by simpa [h1] using hg)
      · exact hS g h1)
    (fun u hu => by rw [Pi.sub_apply, hr u hu, hψr u hu, sub_self])
  rwa [sub_eq_zero.1 this]
theorem mem_of_cosets {m : ℕ} (hm : 0 < m) (hy : ∀ y, P A y (· ∈ PrincipalCongruenceSubgroupGL v (Fin n) m))
    (T : Finset (GL (Fin n) (Fv F v))) (hT : ∀ t ∈ T, t ∈ IntegralGLSubgroup v (Fin n)) :
    ∀ φ ∈ 𝔣.InducedFamilySpace z, (∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt j φ = φ) →
    (∀ g, φ g ≠ 0 → ∃ l p t j, 𝔣.β.HasLeviComponent l p ∧ t ∈ T ∧ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * t * j) → φ ∈ A := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro φ _ _ hs
    rw [show φ = 0 from funext fun g => by_contra fun h => by
      obtain ⟨_, _, _, _, _, h, _⟩ := hs g h; simp at h]
    exact zero_mem _
  | insert t T _ ih =>
    intro φ hφ hfix hs
    have htK := hT t (Finset.mem_insert_self t T)
    let St : GL (Fin n) (Fv F v) → Prop := fun g =>
      ∃ l p j, 𝔣.β.HasLeviComponent l p ∧ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * t * j
    have hQ : ∀ l q g, 𝔣.β.HasLeviComponent l q → (St (q * g) ↔ St g) := fun l q g hq =>
      ⟨fun ⟨l', p, j, hl', hj, e⟩ => ⟨l⁻¹ * l', q⁻¹ * p, j, hq.inv.mul hl', hj, by
          rw [← inv_mul_cancel_left q g, e]; group⟩,
        fun ⟨l', p, j, hl', hj, e⟩ => ⟨l * l', q * p, j, hq.mul hl', hj, by rw [e]; group⟩⟩
    have hK : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, ∀ g, (St (g * j) ↔ St g) := fun j hj g =>
      ⟨fun ⟨l, p, j', hl, hj', e⟩ => ⟨l, p, j' * j⁻¹, hl, mul_mem hj' (inv_mem hj), by
          rw [← mul_inv_cancel_right g j, e]; group⟩,
        fun ⟨l, p, j', hl, hj', e⟩ => ⟨l, p, j' * j, hl, mul_mem hj' hj, by rw [e]; group⟩⟩
    obtain ⟨h1, f1⟩ := cut St hQ hK hφ hfix
    obtain ⟨h2, f2⟩ := cut (fun g => ¬ St g) (fun l q g hq => not_congr (hQ l q g hq))
      (fun j hj g => not_congr (hK j hj g)) hφ hfix
    have split : φ = (fun g => if St g then φ g else 0) + (fun g => if ¬ St g then φ g else 0) :=
      funext fun g => by by_cases h : St g <;> simp [h]
    rw [split]
    refine add_mem ?_ (ih (fun t' h => hT t' (Finset.mem_insert_of_mem h)) _ h2 f2 fun g hg => ?_)
    · have hfix' : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt j (rt t (fun g => if St g then φ g else 0)) =
          rt t (fun g => if St g then φ g else 0) := fun j hj => by
        have hc : t⁻¹ * j * t ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := by simpa using principalCongruenceSubgroupGL_conj (inv_mem htK) hj
        rw [rightTranslate_rightTranslate, show j * t = t * (t⁻¹ * j * t) by group, ← rightTranslate_rightTranslate, f1 _ hc]
      have hs' : ∀ g, rt t (fun g => if St g then φ g else 0) g ≠ 0 →
          ∃ l p j, 𝔣.β.HasLeviComponent l p ∧ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * j := fun g hg => by
        have hg' : St (g * t) := by
          by_contra h; exact hg (by simp only [rt]; rw [if_neg h])
        obtain ⟨l, p, j, hl, hj, e⟩ := hg'
        exact ⟨l, p, t * j * t⁻¹, hl, principalCongruenceSubgroupGL_conj htK hj, by rw [← mul_inv_cancel_right g t, e]; group⟩
      have hψ := mem_of_P hA hAe hm hy ((𝔣.isRightInvariantSpace_inducedFamilySpace z) t _ h1) hfix' hs'
      simpa using hA t⁻¹ _ hψ
    · have hn : ¬ St g := fun h => hg (by simp [h])
      have hφg : φ g ≠ 0 := fun h => hg (by simp [h])
      obtain ⟨l, p, t', j, hl, ht', hj, e⟩ := hs g hφg
      rcases Finset.mem_insert.1 ht' with rfl | ht'
      · exact absurd ⟨l, p, j, hl, hj, e⟩ hn
      · exact ⟨l, p, t', j, hl, ht', hj, e⟩
end
theorem exists_finset_span_translates_eq (z : Fin 𝔣.β.r → ℂ) : ∃ S : Finset 𝔣.Fn, (∀ ξ ∈ S, ξ ∈ 𝔣.InducedFamilySpace z) ∧
    Submodule.span ℂ {η | ∃ a, ∃ ξ ∈ S, η = rt a ξ} = 𝔣.InducedFamilySpace z := by
  classical
  obtain ⟨w, hcyc⟩ := exists_cyc (𝔣 := 𝔣)
  obtain ⟨M, hM, hw⟩ := exists_fix w
  have hf := f0_mem (z := z) hw
  refine ⟨{f0 𝔣 z M w}, by simpa using hf, ?_⟩
  set A := Submodule.span ℂ {η | ∃ a, ∃ ξ ∈ ({f0 𝔣 z M w} : Finset 𝔣.Fn), η = rt a ξ}
  have hAe : ∀ φ ∈ A, φ ∈ 𝔣.InducedFamilySpace z := fun φ hφ => (Submodule.span_le.2 (by
    rintro _ ⟨a, ξ, hξ, rfl⟩; rw [Finset.mem_singleton.1 hξ]; exact 𝔣.isRightInvariantSpace_inducedFamilySpace z a _ hf)) hφ
  have hA : ∀ g, ∀ φ ∈ A, rt g φ ∈ A := fun g φ hφ => by
    induction hφ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ξ, hξ, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * a, ξ, hξ, by rw [rightTranslate_rightTranslate]⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact A.smul_mem c hx
  have hAe' : ∀ φ ∈ A, Eqv 𝔣 z φ := fun φ hφ => eqv_of_mem (hAe φ hφ)
  have hP0 : P A w (· ∈ PrincipalCongruenceSubgroupGL v (Fin n) M) := by
    obtain ⟨hS, hr⟩ := support_and_restriction_of_principalCongruence hM (eqv_of_mem hf) (f0_fix hw) (fun g h => f0_supp g h)
    exact ⟨_, Submodule.subset_span ⟨1, _, Finset.mem_singleton_self _, (rightTranslate_one₃ _).symm⟩, hS,
      fun u hu => by rw [hr u hu, f0_one hw]⟩
  have hsc : ∀ (k : ℕ) l, 𝔣.β.HasLeviComponent l (tG v (k • mu 𝔣.β)) → ∃ c : ℂ, G4.dl 𝔣 l w = c • w :=
    fun k l hl => by obtain ⟨c, hc⟩ := exists_dl_eq_smul_of_uniformiser_pow k hl; exact ⟨c, hc w⟩
  have hy : ∀ m y, P A y (· ∈ PrincipalCongruenceSubgroupGL v (Fin n) m) := fun m y => by
    induction hcyc y using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      have h1 := P_conj hA hAe' (P_small hA hAe' hP0 hsc (levi_lev l) m) (Blocks.hasLeviComponent_levi l) (levi_lev l)
      have h2 := P_smul (chi 𝔣 z l)⁻¹ h1
      rw [inv_smul_smul₀ (chi_ne l)] at h2
      exact P_congr (fun u _ => by simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]) h2
    | zero => exact P_zero
    | add x y _ _ hx hy => exact P_add hx hy
    | smul c x _ hx => exact P_smul c hx
  refine le_antisymm (fun φ hφ => hAe φ hφ) fun ψ hψ => ?_
  obtain ⟨m, hm1, hmfix⟩ := LA.exists_principalCongruence_level_fixing (Fam.smooth_of_mem_inducedFamilySpace hψ) 1
  obtain ⟨T, hT1, hT⟩ := cover_cosets (principalCongruenceSubgroupGL_open m) (integralGLSubgroup_compact (v := v) (ι := Fin n))
  refine mem_of_cosets hA hAe (by omega) (hy m) T hT1 ψ hψ hmfix fun g _ => ?_
  obtain ⟨p, k, hp, hk, rfl⟩ := iwasawa_parabolicGL (𝔣.β.wt) g
  obtain ⟨l, hl⟩ := Blocks.exists_hasLeviComponent (β := 𝔣.β) (p := p) fun i j h => mem_weightParabolicGL.1 hp i j (by
    rw [Fin.lt_def] at h; simp only [Blocks.wt]; omega)
  obtain ⟨t, ht, htk⟩ := hT k hk
  exact ⟨l, p, t, t⁻¹ * k, hl, ht, htk, by group⟩
end UnitaryLift.BlockParabolicSections
namespace UnitaryLift
theorem induced_finitely_generated {K : Type} [Field K] [NumberField K] {n : ℕ} {w : AdelicSymplecticBasics.Pl K} (𝔣 : SymplecticTransfer.Fam n w)
    (z : Fin 𝔣.β.r → ℂ) : ∃ S : Finset 𝔣.Fn, (∀ ξ ∈ S, ξ ∈ 𝔣.InducedFamilySpace z) ∧
      Submodule.span ℂ {η | ∃ a, ∃ ξ ∈ S, η = SymplecticTransfer.rt a ξ} = 𝔣.InducedFamilySpace z :=
  BlockParabolicSections.exists_finset_span_translates_eq z
end UnitaryLift
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Fl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB SymplecticTransfer.LA LocalHarmonicAnalysis.Jac
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
variable (𝔉) in
def Flats : Set (∀ w : Ov v, (𝔉 w).Z → (𝔉 w).Fn) := {ξ | ∀ w, (𝔉 w).Flat (ξ w)}
variable (Λ) in
def flatTensorGenerator (ξ : ∀ w : Ov v, (𝔉 w).Z → (𝔉 w).Fn) : ZZ 𝔉 → FnL n v :=
  fun z => tensorOverPlaces fun w => whL (Λ w) (zc z w) (ξ w (zc z w))
def DL (n : ℕ) (v : V E) (σ : Type) : (σ → FnL n v) →ₗ[ℂ] (σ → FnL n v) where
  toFun F z := dualWhittakerFunction₂ (F z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem flatWhittakerFamilies_false : flatWhittakerFamilies 𝔉 Λ false = Submodule.span ℂ (flatTensorGenerator Λ '' Flats 𝔉) := by
  unfold flatWhittakerFamilies; congr 1; ext F
  constructor
  · rintro ⟨ξ, h, rfl⟩; exact ⟨ξ, h, rfl⟩
  · rintro ⟨ξ, h, rfl⟩; exact ⟨ξ, h, rfl⟩
theorem flatWhittakerFamilies_true : flatWhittakerFamilies 𝔉 Λ true = (flatWhittakerFamilies 𝔉 Λ false).map (DL n v (ZZ 𝔉)) := by
  rw [flatWhittakerFamilies_false, Submodule.map_span]
  unfold flatWhittakerFamilies; congr 1; ext F
  constructor
  · rintro ⟨ξ, h, rfl⟩; exact ⟨_, ⟨ξ, h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨ξ, h, rfl⟩, rfl⟩; exact ⟨ξ, h, rfl⟩
theorem whittakerModelOverPlaces_false (z : ZZ 𝔉) : WhittakerModelOverPlaces 𝔉 ψ false z = PlaceTensorSpan fun w => (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w) := rfl
theorem whittakerModelOverPlaces_true (z : ZZ 𝔉) : WhittakerModelOverPlaces 𝔉 ψ true z = dualWhittakerSpace (PlaceTensorSpan fun w => (𝔉 w).FamilyWhittakerModel (ψ w) (zc z w)) := rfl
theorem flatTensorGenerator_mem_whittakerModel (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {ξ} (h : ξ ∈ Flats 𝔉) (z : ZZ 𝔉) : flatTensorGenerator Λ ξ z ∈ WhittakerModelOverPlaces 𝔉 ψ false z :=
  tensorOverPlaces_mem fun w => whittakerFunction_mem_whittakerModel (hΛ w) ((h w).1 _)
theorem mem_false (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) (z : ZZ 𝔉) : F z ∈ WhittakerModelOverPlaces 𝔉 ψ false z := by
  rw [flatWhittakerFamilies_false] at hF
  induction hF using Submodule.span_induction with
  | mem x hx => obtain ⟨ξ, h, rfl⟩ := hx; exact flatTensorGenerator_mem_whittakerModel hΛ h z
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx
theorem surj_false (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (z : ZZ 𝔉) {W} (hW : W ∈ WhittakerModelOverPlaces 𝔉 ψ false z) :
    ∃ F ∈ flatWhittakerFamilies 𝔉 Λ false, F z = W := by
  suffices H : WhittakerModelOverPlaces 𝔉 ψ false z ≤ (flatWhittakerFamilies 𝔉 Λ false).map (LinearMap.proj (R := ℂ) (φ := fun _ => FnL n v) z) by
    obtain ⟨F, hF, e⟩ := H hW; exact ⟨F, hF, e⟩
  rw [whittakerModelOverPlaces_false, PlaceTensorSpan, Submodule.span_le]
  rintro _ ⟨X, hX, rfl⟩
  choose ξ hξ e using fun w => exists_flat_of_mem_whittakerModel (hΛ w) (hX w)
  refine ⟨flatTensorGenerator Λ ξ, by rw [flatWhittakerFamilies_false]; exact Submodule.subset_span ⟨ξ, hξ, rfl⟩, ?_⟩
  simp only [LinearMap.proj_apply, flatTensorGenerator]
  congr 1; funext w; exact (e w).symm
def RtF (σ : Type) (k : LocalSiegelLevi n v) : (σ → FnL n v) →ₗ[ℂ] (σ → FnL n v) where
  toFun F z := rt k (F z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem translate_flatTensorGenerator_mem_image {ξ} (h : ξ ∈ Flats 𝔉) {k : LocalSiegelLevi n v} (hk : k ∈ SemilocalIntegralGL (Fin n) v) :
    RtF (ZZ 𝔉) k (flatTensorGenerator Λ ξ) ∈ flatTensorGenerator Λ '' Flats 𝔉 := by
  refine ⟨fun w z => rt (gw w k) (ξ w z), fun w => flat_rightTranslate_of_integral (h w) (mem_semilocalIntegralGL_iff.1 hk w), funext fun z => ?_⟩
  change flatTensorGenerator Λ _ z = rt k (flatTensorGenerator Λ ξ z)
  simp only [flatTensorGenerator, rt_tensorOverPlaces₃, whittakerFunction_rightTranslate]
theorem translate_mem_flatWhittakerFamilies_false {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) {k : LocalSiegelLevi n v} (hk : k ∈ SemilocalIntegralGL (Fin n) v) :
    (fun z => rt k (F z)) ∈ flatWhittakerFamilies 𝔉 Λ false := by
  rw [flatWhittakerFamilies_false] at hF ⊢
  have : Submodule.span ℂ (flatTensorGenerator Λ '' Flats 𝔉) ≤ (Submodule.span ℂ (flatTensorGenerator Λ '' Flats 𝔉)).comap (RtF (ZZ 𝔉) k) :=
    Submodule.span_le.2 fun F hF => by
      obtain ⟨ξ, h, rfl⟩ := hF; exact Submodule.subset_span (translate_flatTensorGenerator_mem_image h hk)
  exact this hF
def familyStabilizer {H X σ : Type} [Group H] (F : σ → H → X) : Subgroup H where
  carrier := {h | ∀ z, rt h (F z) = F z}
  mul_mem' {a b} ha hb z := by rw [rightTranslate_mul₂, hb z, ha z]
  one_mem' z := rightTranslate_one₃ _
  inv_mem' {h} ha z := by
    conv_lhs => rw [← ha z]
    rw [← rightTranslate_mul₂, inv_mul_cancel, rightTranslate_one₃]
theorem mem_familyStabilizer {H X σ : Type} [Group H] {F : σ → H → X} {h : H} : h ∈ familyStabilizer F ↔ ∀ z, rt h (F z) = F z :=
  Iff.rfl
theorem isOpen_familyStabilizer_flatTensorGenerator {ξ} (h : ξ ∈ Flats 𝔉) : IsOpen (familyStabilizer (flatTensorGenerator Λ ξ) : Set (LocalSiegelLevi n v)) := by
  refine Subgroup.isOpen_mono (H₁ := ⨅ w, (familyStabilizer (ξ w)).comap (gw w)) (fun j hj => mem_familyStabilizer.2 fun z => ?_) ?_
  · simp only [flatTensorGenerator, rt_tensorOverPlaces₃, ← whittakerFunction_rightTranslate]
    congr 1; funext w
    rw [(mem_familyStabilizer.1 (Subgroup.mem_iInf.1 hj w : _)) (zc z w)]
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun w => (flat_open (h w)).preimage (continuous_semilocalGLComponent w)
theorem lev_false {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) : IsOpen (familyStabilizer F : Set (LocalSiegelLevi n v)) := by
  rw [flatWhittakerFamilies_false] at hF
  induction hF using Submodule.span_induction with
  | mem x hx => obtain ⟨ξ, h, rfl⟩ := hx; exact isOpen_familyStabilizer_flatTensorGenerator h
  | zero => exact Subgroup.isOpen_mono (H₁ := ⊤) (fun j _ => mem_familyStabilizer.2 fun z => rfl) isOpen_univ
  | add x y _ _ hx hy =>
    exact Subgroup.isOpen_mono (H₁ := familyStabilizer x ⊓ familyStabilizer y)
      (fun j hj => mem_familyStabilizer.2 fun z => by rw [Pi.add_apply, rightTranslate_add, hj.1 z, hj.2 z]) (hx.inter hy)
  | smul c x _ hx =>
    exact Subgroup.isOpen_mono (H₁ := familyStabilizer x) (fun j hj => mem_familyStabilizer.2 fun z => by
      rw [Pi.smul_apply, rightTranslate_smul, hj z]) hx
end UnitaryLift.Fl
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Fl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB SymplecticTransfer.LA LocalHarmonicAnalysis.Jac LocalFactorsTheory
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
theorem laurent_comp_component {w : Ov v} {G : (𝔉 w).Z → ℂ} (h : Laurent (qv w.1) G) :
    Laurent (residueCardAbove v) fun z : ZZ 𝔉 => G (zc z w) := by
  rw [← qv_placeOver_eq_qE w]
  exact laurent_comp (one_lt_residueCard₇ _) (fun i => (⟨w, i⟩ : FamilyBlockIndex 𝔉)) h
theorem cpow_prod {ι : Type} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (c : ℂ) :
    ∏ i ∈ s, ((x i : ℝ) : ℂ) ^ c = ((∏ i ∈ s, x i : ℝ) : ℂ) ^ c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hx a) (Finset.prod_nonneg fun i _ => hx i)]
theorem absDet_cpow_eq_prod (a : LocalSiegelLevi n v) (c : ℂ) : ((abA a : ℝ) : ℂ) ^ c = ∏ w, ((‖(gw w a).val.det‖ : ℝ) : ℂ) ^ c := by
  rw [cpow_prod _ _ (fun _ => norm_nonneg _), absDet_eq_prod_norm_det]
theorem laurent_genF (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {ξ} (h : ξ ∈ Flats 𝔉) (a : LocalSiegelLevi n v) :
    Laurent (residueCardAbove v) fun z => flatTensorGenerator Λ ξ z a :=
  SymplecticTransfer.LC.laurent_finset_prod₂ Finset.univ fun w _ => laurent_comp_component ((hΛ w).2.1 (ξ w) (h w) (gw w a))
theorem laurent_of_mem_flatW_false (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) (a : LocalSiegelLevi n v) :
    Laurent (residueCardAbove v) fun z => F z a := by
  rw [flatWhittakerFamilies_false] at hF
  induction hF using Submodule.span_induction with
  | mem x hx => obtain ⟨ξ, h, rfl⟩ := hx; exact laurent_genF hΛ h a
  | zero => exact Laurent.const 0
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact (Laurent.const c).mul hx
theorem flatTensorGenerator_add_const (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {ξ} (h : ξ ∈ Flats 𝔉) (z : ZZ 𝔉) (s : ℂ) (a : LocalSiegelLevi n v) :
    flatTensorGenerator Λ ξ (fun j => z j + s) a = ((abA a : ℝ) : ℂ) ^ s * flatTensorGenerator Λ ξ z a := by
  simp only [flatTensorGenerator, tensorOverPlaces_apply, absDet_cpow_eq_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => whittakerFunction_flat_add_const (hΛ w) (h w) (zc z w) s (gw w a)
theorem line_false (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) (z : ZZ 𝔉) (s : ℂ) (a : LocalSiegelLevi n v) :
    F (fun j => z j + s) a = ((abA a : ℝ) : ℂ) ^ (boolSignComplex false * s) * F z a := by
  simp only [boolSignComplex, Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [flatWhittakerFamilies_false] at hF
  induction hF using Submodule.span_induction with
  | mem x hx => obtain ⟨ξ, h, rfl⟩ := hx; exact flatTensorGenerator_add_const hΛ h z s a
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy]; ring
  | smul c x _ hx => simp only [Pi.smul_apply, smul_eq_mul, hx]; ring
variable (Λ) in
def FlatTranslationProperty (du : Bool) (a : LocalSiegelLevi n v) (F : ZZ 𝔉 → FnL n v) : Prop :=
  ∃ (m : ℕ) (ρ : Fin m → ZZ 𝔉 → ℂ) (F' : Fin m → ZZ 𝔉 → FnL n v),
    (∀ l, Laurent (residueCardAbove v) (ρ l) ∧ F' l ∈ flatWhittakerFamilies 𝔉 Λ du ∧
      ∀ z (s : ℂ), ρ l (fun j => z j + s) = ((abA a : ℝ) : ℂ) ^ (boolSignComplex du * s) * ρ l z) ∧
    ∀ z, rt a (F z) = ∑ l, ρ l z • F' l z
theorem FlatTranslationProperty.zero (du : Bool) (a : LocalSiegelLevi n v) : FlatTranslationProperty Λ du a 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, fun z => by simp [rt]⟩
theorem FlatTranslationProperty.add {du : Bool} {a : LocalSiegelLevi n v} {F G} (hF : FlatTranslationProperty Λ du a F) (hG : FlatTranslationProperty Λ du a G) : FlatTranslationProperty Λ du a (F + G) := by
  obtain ⟨m, ρ, F', h1, h2⟩ := hF
  obtain ⟨m', ρ', G', h1', h2'⟩ := hG
  refine ⟨m + m', Fin.append ρ ρ', Fin.append F' G', fun l => ?_, fun z => ?_⟩
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simpa using h1 l
    · simpa using h1' l
  · rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right, Pi.add_apply, rightTranslate_add, h2 z, h2' z]
theorem FlatTranslationProperty.smul {du : Bool} {a : LocalSiegelLevi n v} {F} (c : ℂ) (hF : FlatTranslationProperty Λ du a F) : FlatTranslationProperty Λ du a (c • F) := by
  obtain ⟨m, ρ, F', h1, h2⟩ := hF
  refine ⟨m, fun l z => c * ρ l z, F', fun l => ⟨(Laurent.const c).mul (h1 l).1, (h1 l).2.1, fun z s => ?_⟩,
    fun z => ?_⟩
  · dsimp only; rw [(h1 l).2.2 z s]; ring
  · simp only [Pi.smul_apply, rightTranslate_smul, h2 z, Finset.smul_sum, smul_smul]
theorem flatTranslationProperty_flatTensorGenerator (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {ξ} (h : ξ ∈ Flats 𝔉) (a : LocalSiegelLevi n v) : FlatTranslationProperty Λ false a (flatTensorGenerator Λ ξ) := by
  choose m ρ η hρ e using fun w => flat_tr' (h w) (gw w a)
  let eq := Fintype.equivFin (∀ w, Fin (m w))
  refine ⟨Fintype.card (∀ w, Fin (m w)), fun l z => ∏ w, ρ w (eq.symm l w) (zc z w),
    fun l => flatTensorGenerator Λ fun w => η w (eq.symm l w), fun l => ⟨?_, ?_, fun z s => ?_⟩, fun z => ?_⟩
  · exact SymplecticTransfer.LC.laurent_finset_prod₂ Finset.univ fun w _ => laurent_comp_component (hρ w _).1
  · rw [flatWhittakerFamilies_false]; exact Submodule.subset_span ⟨_, fun w => (hρ w _).2.1, rfl⟩
  · simp only [boolSignComplex, Bool.false_eq_true, ↓reduceIte, one_mul, absDet_cpow_eq_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => (hρ w _).2.2 (zc z w) s
  · have e1 : rt a (flatTensorGenerator Λ ξ z) = tensorMultilinear n v fun w => ∑ l, ρ w l (zc z w) • whL (Λ w) (zc z w) (η w l (zc z w)) := by
      simp only [flatTensorGenerator, rt_tensorOverPlaces₃, ← whittakerFunction_rightTranslate, e, map_sum, map_smul, tenM_apply_eq_tensorOverPlaces]
    rw [e1, MultilinearMap.map_sum, ← eq.symm.sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MultilinearMap.map_smul_univ]; rfl
end UnitaryLift.Fl
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Fl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB SymplecticTransfer.LA SymplecticTransfer.LF LocalHarmonicAnalysis.Jac LocalFactorsTheory
open scoped Classical
section one
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {𝔣 : Fam n v} {Λ : 𝔣.Lam}
theorem bd_w (hn : 1 ≤ n) (hc : Continuous ψ) (hψ : ψ ≠ 1) (hΛ : 𝔣.Jac ψ Λ) {ξ} (hξ : 𝔣.Flat ξ) (B : ℝ) :
    ∃ C c D, 0 ≤ C ∧ ∀ z : 𝔣.Z, (∀ i, |(z i).re| ≤ B) → ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin n),
      (Λ z (rt (tμ n v μ * k) (ξ z)) ≠ 0 → ∀ i j : Fin n, (j : ℕ) = i + 1 → μ j - c ≤ μ i) ∧
      ‖Λ z (rt (tμ n v μ * k) (ξ z))‖ ≤ C * δnh v μ * qv v ^ (B * ∑ i, |(μ i : ℝ)|) * (1 + ∑ i, |(μ i : ℝ)|) ^ D := by
  obtain ⟨C, c, D, h⟩ := whittakerBoundGL_of_ne_one hn hc hψ (gl_adm 𝔣) (gl_exp 𝔣) Λ hΛ false ξ hξ B
  refine ⟨|C|, c, D, abs_nonneg _, fun z hz μ k hk => ⟨(h z hz μ k hk).1, ?_⟩⟩
  obtain ⟨π, hπ⟩ := (h z hz μ k hk).2
  refine hπ.trans ?_
  have := δnh_pos (v := v) μ
  have := residueCard_pos₃ v
  have := exp_le (v := v) (b0 := B) μ (fun i => (SymplecticTransfer.sgn 𝔣 false z (𝔣.β.blk (π i))).re) fun i => by
    simpa [SymplecticTransfer.sgn] using hz _
  gcongr
  exact le_abs_self _
end one
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
theorem wBdV_zero (B : ℝ) : SemilocalWhittakerBound B 0 0 0 (0 : FnL n v) := fun μ k hk => ⟨fun h => (h rfl).elim, by simp⟩
theorem wBdV_add {B C : ℝ} {c : ℤ} {D : ℕ} {W W' : FnL n v} (h : SemilocalWhittakerBound B C c D W) (h' : SemilocalWhittakerBound B C c D W') :
    SemilocalWhittakerBound B (C + C) c D (W + W') := fun μ k hk => by
  refine ⟨fun hne => ?_, ?_⟩
  · by_cases e : W (tA μ * k) = 0
    · exact (h' μ k hk).1 (by simpa [e] using hne)
    · exact (h μ k hk).1 e
  · refine (norm_add_le _ _).trans ?_
    have := add_le_add (h μ k hk).2 (h' μ k hk).2
    linarith
theorem wBdV_smul₂ {B C : ℝ} {c : ℤ} {D : ℕ} {W : FnL n v} (h : SemilocalWhittakerBound B C c D W) (a : ℂ) :
    SemilocalWhittakerBound B (‖a‖ * C) c D (a • W) := fun μ k hk => by
  refine ⟨fun hne => (h μ k hk).1 (right_ne_zero_of_mul hne), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using (h μ k hk).2) (norm_nonneg _)
def FlatBoundProperty (F : ZZ 𝔉 → FnL n v) : Prop := ∀ B : ℝ, ∃ C c D, ∀ z : ZZ 𝔉, (∀ j, |(z j).re| ≤ B) → SemilocalWhittakerBound B C c D (F z)
theorem FlatBoundProperty.zero : FlatBoundProperty (0 : ZZ 𝔉 → FnL n v) := fun B => ⟨0, 0, 0, fun z _ => wBdV_zero B⟩
theorem FlatBoundProperty.add {F G : ZZ 𝔉 → FnL n v} (hF : FlatBoundProperty F) (hG : FlatBoundProperty G) : FlatBoundProperty (F + G) := fun B => by
  obtain ⟨C, c, D, h⟩ := hF B
  obtain ⟨C', c', D', h'⟩ := hG B
  refine ⟨(|C| + |C'|) + (|C| + |C'|), max c c', max D D', fun z hz => wBdV_add ?_ ?_⟩
  · exact Pk.whittakerBound_mono_of_le (h z hz) (by linarith [le_abs_self C, abs_nonneg C']) (by positivity) (le_max_left _ _)
      (le_max_left _ _)
  · exact Pk.whittakerBound_mono_of_le (h' z hz) (by linarith [le_abs_self C', abs_nonneg C]) (by positivity) (le_max_right _ _)
      (le_max_right _ _)
theorem FlatBoundProperty.smul {F : ZZ 𝔉 → FnL n v} (hF : FlatBoundProperty F) (a : ℂ) : FlatBoundProperty (a • F) := fun B => by
  obtain ⟨C, c, D, h⟩ := hF B
  exact ⟨‖a‖ * C, c, D, fun z hz => wBdV_smul₂ (h z hz) a⟩
theorem flatBoundProperty_flatTensorGenerator (hn : 1 ≤ n) (hok : IsUnramifiedAdditiveDatum ψ) (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {ξ} (h : ξ ∈ Flats 𝔉) : FlatBoundProperty (flatTensorGenerator Λ ξ) := by
  intro B
  choose C c D hC hb using fun w => bd_w hn (hok.cont w) (hok.ne w) (hΛ w) (h w) B
  refine ⟨∏ w, C w, ∑ w, |c w|, ∑ w, D w, fun z hz μ k hk => ?_⟩
  have hz' : ∀ w i, |(zc z w i).re| ≤ B := fun w i => hz _
  have hk' : ∀ w, gw w k ∈ IntegralGLSubgroup w.1 (Fin n) := mem_semilocalIntegralGL_iff.1 hk
  have e : ∀ w, whL (Λ w) (zc z w) (ξ w (zc z w)) (gw w (tA μ * k)) =
      Λ w (zc z w) (rt (tμ n w.1 (μ w) * gw w k) (ξ w (zc z w))) := fun w => by
    rw [whittakerFunction_apply, map_mul, placeComponent_tA]
  constructor
  · intro hne w i j hij
    rw [flatTensorGenerator, tensorOverPlaces_apply, Finset.prod_ne_zero_iff] at hne
    have h1 := (hb w (zc z w) (hz' w) (μ w) _ (hk' w)).1 (by rw [← e]; exact hne w (Finset.mem_univ _)) i j hij
    have h2 : c w ≤ ∑ w, |c w| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun w => |c w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w))
    omega
  · rw [flatTensorGenerator, tensorOverPlaces_apply, norm_prod]
    have hS : ∀ w, (1 + ∑ i, |(μ w i : ℝ)|) ≤ 1 + ∑ w, ∑ i, |(μ w i : ℝ)| := fun w => by
      have := Finset.single_le_sum (f := fun w => ∑ i, |(μ w i : ℝ)|) (fun _ _ => by positivity) (Finset.mem_univ w)
      linarith
    calc ∏ w, ‖whL (Λ w) (zc z w) (ξ w (zc z w)) (gw w (tA μ * k))‖
        ≤ ∏ w, (C w * δnh w.1 (μ w) * qv w.1 ^ (B * ∑ i, |(μ w i : ℝ)|) * (1 + ∑ i, |(μ w i : ℝ)|) ^ D w) :=
          Finset.prod_le_prod₀ (fun w _ => norm_nonneg _) fun w _ => by
            rw [e]; exact (hb w _ (hz' w) (μ w) _ (hk' w)).2
      _ ≤ (∏ w, C w) * (∏ w, δnh w.1 (μ w) * qv w.1 ^ (B * ∑ i, |(μ w i : ℝ)|)) *
          (1 + ∑ w, ∑ i, |(μ w i : ℝ)|) ^ ∑ w, D w := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun w _ => ?_) fun w _ => ?_
        · have := δnh_pos (v := w.1) (μ w)
          have := Real.rpow_pos_of_pos (residueCard_pos₃ w.1) (B * ∑ i, |(μ w i : ℝ)|)
          have := hC w
          positivity
        · have := δnh_pos (v := w.1) (μ w)
          have := Real.rpow_pos_of_pos (residueCard_pos₃ w.1) (B * ∑ i, |(μ w i : ℝ)|)
          have := hC w
          calc C w * δnh w.1 (μ w) * qv w.1 ^ (B * ∑ i, |(μ w i : ℝ)|) * (1 + ∑ i, |(μ w i : ℝ)|) ^ D w
              = C w * (δnh w.1 (μ w) * qv w.1 ^ (B * ∑ i, |(μ w i : ℝ)|)) * (1 + ∑ i, |(μ w i : ℝ)|) ^ D w := by
                ring
            _ ≤ _ := by gcongr; linarith [hS w]
theorem bd_false (hn : 1 ≤ n) (hok : IsUnramifiedAdditiveDatum ψ) (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) : FlatBoundProperty F := by
  rw [flatWhittakerFamilies_false] at hF
  induction hF using Submodule.span_induction with
  | mem x hx => obtain ⟨ξ, h, rfl⟩ := hx; exact flatBoundProperty_flatTensorGenerator hn hok hΛ h
  | zero => exact FlatBoundProperty.zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c
theorem cpow_div_real {x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 < x') (y : ℂ) :
    ((x / x' : ℝ) : ℂ) ^ y = (x : ℂ) ^ y * (x' : ℂ) ^ (-y) := by
  rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx (inv_nonneg.2 hx'.le),
    Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hx'.le]; exact Real.pi_pos.ne),
    Complex.cpow_neg]
theorem flatTensorGenerator_shift (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {ξ} (h : ξ ∈ Flats 𝔉) {w : Ov v} (hw : cP w.1 ≠ w.1) (y : ℂ) (z : ZZ 𝔉)
    (a : LocalSiegelLevi n v) : flatTensorGenerator Λ ξ (shift 𝔉 w y z) a =
      ((‖(gw w a).val.det‖ / ‖(gw (cO w) a).val.det‖ : ℝ) : ℂ) ^ y * flatTensorGenerator Λ ξ z a := by
  have hs : Split v := (split_iff w).2 hw
  have hne : cO w ≠ w := (split_iff' w).1 hs
  have ez : ∀ u, zc (shift 𝔉 w y z) u = fun i => zc z u i + (if u = w then y else -y) := fun u => by
    funext i; simp [zc, shift]
  simp only [flatTensorGenerator, tensorOverPlaces_apply, ez]
  rw [Finset.prod_congr rfl fun u _ => whittakerFunction_flat_add_const (hΛ u) (h u) (zc z u) _ (gw u a), Finset.prod_mul_distrib,
    prod_placesOver_of_split hs w (fun u => ((‖(gw u a).val.det‖ : ℝ) : ℂ) ^ (if u = w then y else -y)), if_pos rfl, if_neg hne,
    cpow_div_real (norm_nonneg _) (norm_pos_iff.2 (gw (cO w) a).det_ne_zero)]
theorem shift_false (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) {w : Ov v} (hw : cP w.1 ≠ w.1) (y : ℂ)
    (z : ZZ 𝔉) (a : LocalSiegelLevi n v) : F (shift 𝔉 w y z) a =
      ((‖(gw w a).val.det‖ / ‖(gw (cO w) a).val.det‖ : ℝ) : ℂ) ^ y * F z a := by
  rw [flatWhittakerFamilies_false] at hF
  induction hF using Submodule.span_induction with
  | mem x hx => obtain ⟨ξ, h, rfl⟩ := hx; exact flatTensorGenerator_shift hΛ h hw y z a
  | zero => simp
  | add x y' _ _ hx hy => simp only [Pi.add_apply, hx, hy]; ring
  | smul c x _ hx => simp only [Pi.smul_apply, smul_eq_mul, hx]; ring
end UnitaryLift.Fl
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Cl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB SymplecticTransfer.LA LocalHarmonicAnalysis.Jac LocalFactorsTheory UnitaryLift.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def cG (w : Ov v) : GL (Fin n) (Fv E (cO w).1) →* GL (Fin n) (Fv E w.1) := GeneralLinearGroup.map (cW' w)
theorem placeComponent_map_star (w : Ov v) (x : LocalSiegelLevi n v) :
    gw w (GeneralLinearGroup.map (starRingEnd (SemilocalCompletion v)) x) = cG w (gw (cO w) x) := Units.ext (Matrix.ext fun i j => rfl)
theorem placeComponent_stU (w : Ov v) (a : LocalSiegelLevi n v) : gw w (stU a) = starGL (cG w (gw (cO w) a)) := by
  rw [stU, placeComponent_map_star]
  exact (congrArg (cG w) (map_starGL (evO (cO w)) a)).trans (map_starGL (cW' w) _)
theorem placeComponent_dSign (w : Ov v) : gw w (dSign n (SemilocalCompletion v)) = dSign n _ := by
  simp only [gw, dSign, map_diagonalGL₂]
  congr 1
theorem cG_cont (w : Ov v) : Continuous (cG (n := n) w) := glMap_cont (cL_cont _)
theorem cG_mem {w : Ov v} {x : GL (Fin n) (Fv E (cO w).1)} (h : x ∈ IntegralGLSubgroup (cO w).1 (Fin n)) :
    cG w x ∈ IntegralGLSubgroup w.1 (Fin n) := by
  rw [mem_integralGLSubgroup] at h ⊢
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · exact (norm_cL (conjPlace_conjPlace₆ w.1) _).trans_le (h.1 i j)
  · rw [← map_inv]; exact (norm_cL (conjPlace_conjPlace₆ w.1) _).trans_le (h.2 i j)
def ep (w : Ov v) : (Fv E w.1)ˣ := Units.map (cW' w).toMonoidHom (unif (cO w).1) * (unif w.1)⁻¹
theorem norm_placeUnit_eq_one (w : Ov v) : ‖(ep w).val‖ = 1 := by
  have h : ‖cW' w (unif (cO w).1).val‖ = (qv w.1)⁻¹ := by
    rw [show ‖cW' w (unif (cO w).1).val‖ = _ from norm_cL _ _, norm_unif, coe_conjPlaceOver, residueCard_conjPlace₅]
  have q := (residueCard_pos₃ w.1).ne'
  simp only [ep, Units.val_mul, norm_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, h]
  rw [Units.val_inv_eq_inv_val, norm_inv, norm_unif]
  simp [q]
def dK (w : Ov v) (ν : Fin n → ℤ) : IntegralGLSubgroup w.1 (Fin n) := ⟨dg fun i => ep w ^ ν i, diagonal_mem_integralGL_iff.2 fun i => by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_placeUnit_eq_one, _root_.one_zpow]⟩
theorem dK_add_eq_mul (w : Ov v) (ν ν' : Fin n → ℤ) : dK w (ν + ν') = dK w ν * dK w ν' := Subtype.ext (by
  change dg _ = dg _ * dg _
  rw [← diagonalGL_mul₂]; congr 1; funext i; simp [_root_.zpow_add])
theorem diagonalFactor_zero (w : Ov v) : dK (n := n) w 0 = 1 := Subtype.ext (by
  change dg _ = 1
  rw [← diagonalGL_one₃]; congr 1)
def dH (w : Ov v) : Multiplicative (Fin n → ℤ) →* IntegralGLSubgroup w.1 (Fin n) where
  toFun ν := dK w ν.toAdd
  map_one' := diagonalFactor_zero w
  map_mul' a b := dK_add_eq_mul w _ _
theorem prod_ofFn_dK_pow (w : Ov v) (a : Fin n → ℕ) :
    (List.ofFn fun i : Fin n => dK w (om n (i + 1)) ^ a i).prod = dK w (∑ i, a i • om n (i + 1)) := by
  have h := map_list_prod (dH (n := n) w) (List.ofFn fun i : Fin n => Multiplicative.ofAdd (a i • om n (i + 1)))
  rw [List.prod_ofFn, List.map_ofFn] at h
  have e : ∀ i : Fin n, dK w (om n (i + 1)) ^ a i = dH w (Multiplicative.ofAdd (a i • om n (i + 1))) := fun i => by
    rw [ofAdd_nsmul, map_pow]; rfl
  simp only [e]
  rw [← ofAdd_sum] at h
  exact h.symm
theorem cG_t (w : Ov v) (ν : Fin n → ℤ) : cG w (tμ n (cO w).1 ν) = tμ n w.1 ν * (dK w ν).1 := by
  change GeneralLinearGroup.map _ (dg _) = dg _ * dg _
  rw [map_diagonalGL₂, ← diagonalGL_mul₂]
  congr 1; funext i
  simp only [Pi.mul_apply, map_zpow, ep, mul_zpow, _root_.inv_zpow]
  simp
theorem placeComponent_dSign_mul_stU (u : Ov v) (μ : LocalCocharacter n v) (k : LocalSiegelLevi n v) : gw u (dSign n _ * stU (tA μ * k)) =
    signedDualTwist true (tμ n u.1 (μ (cO u)) * (dK u (μ (cO u))).1 * cG u (gw (cO u) k)) := by
  rw [map_mul, placeComponent_dSign, placeComponent_stU, map_mul, map_mul, placeComponent_tA, cG_t]; rfl
section one
variable {w : Ov v} {𝔣 : Fam n w.1} {ψ : AddChar (Fv E w.1) Circle} {Λ : 𝔣.Lam} {ξ : 𝔣.Z → 𝔣.Fn}
def LocalExponentBound₂ (𝔣 : Fam n w.1) (du : Bool) (i : Fin n) (z : 𝔣.Z) (e : ℂ) : Prop :=
  ∃ I : Finset (Fin n), I.card = i + 1 ∧
    ‖e‖ ≤ δnh w.1 (om n (i + 1)) * qv w.1 ^ (-∑ a ∈ I, (SymplecticTransfer.sgn 𝔣 du z (𝔣.β.blk a)).re)
theorem d1_gl (hc : Continuous ψ) (hψ : ψ ≠ 1) (hΛ : 𝔣.Jac ψ Λ) (hξ : 𝔣.Flat ξ) (du : Bool) :
    ∃ c0 : ℕ, ∀ c ≥ c0, ∃ D : ℕ, D1 (qv w.1) (LocalExponentBound₂ 𝔣 du)
      (fun z a (k : IntegralGLSubgroup w.1 (Fin n)) => Λ z (rt (signedDualTwist du (tμ n w.1 (cumulativeExponent c a) * k.1)) (ξ z))) (Fin D) := by
  obtain ⟨c0, h⟩ := stMatGL (𝔣 := 𝔣) hc hψ (gl_adm 𝔣) (gl_exp 𝔣) Λ hΛ du ξ hξ
  refine ⟨c0, fun c hcc => ?_⟩
  obtain ⟨D, U, l, u, q0, q1, q2, q3, q4, q5⟩ := h c hcc
  exact ⟨D, U, l, u, q0, q1, q2, q3, q4, fun z k a => (q5 z k).1 a⟩
theorem d1_dual (hc : Continuous ψ) (hψ : ψ ≠ 1) (hΛ : 𝔣.Jac ψ Λ) (hξ : 𝔣.Flat ξ) :
    ∃ c0 : ℕ, ∀ c ≥ c0, ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y), D1 (qv w.1) (LocalExponentBound₂ 𝔣 true)
      (fun z a (k : IntegralGLSubgroup w.1 (Fin n)) =>
        Λ z (rt (signedDualTwist true (tμ n w.1 (cumulativeExponent c a) * (dK w (cumulativeExponent c a)).1 * k.1)) (ξ z))) Y := by
  obtain ⟨c0, h⟩ := d1_gl hc hψ hΛ hξ true
  refine ⟨c0, fun c hcc => ?_⟩
  obtain ⟨D, h⟩ := h c hcc
  have : CompactSpace (IntegralGLSubgroup w.1 (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
  obtain ⟨Y, i1, i2, h⟩ := h.twist (S' := LocalExponentBound₂ 𝔣 true) (fun i : Fin n => dK w (om n (i + 1)))
    fun i z e e' ⟨I, h1, h2⟩ h3 => ⟨I, h1, by rwa [← h3]⟩
  refine ⟨Y, i1, i2, h.pull id (fun F h => h) (fun k => dK w (cumulativeExponent c 0) * k) (by fun_prop) (fun i z e h => h)
    fun z a k => ?_⟩
  simp only [id, prod_ofFn_dK_pow]
  rw [cumulativeExponent_eq_sum c a, dK_add_eq_mul]
  simp only [Subgroup.coe_mul, mul_assoc]
end one
end UnitaryLift.Cl
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Cl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB SymplecticTransfer.LA LocalHarmonicAnalysis.Jac LocalFactorsTheory UnitaryLift.Fl
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
abbrev PlacesAboveList (v : V E) : List (Ov v) := (Finset.univ : Finset (Ov v)).toList
variable (𝔉) in
def FamilyExponentBound (du : Bool) (w : Ov v) (i : Fin n) (z : ZZ 𝔉) (e : ℂ) : Prop :=
  ∃ I : Finset (Fin n), I.card = i + 1 ∧ ‖e‖ ≤ δnh w.1 (om n (i + 1)) *
    qv w.1 ^ (-∑ a ∈ I, (UnitaryLift.sgn 𝔉 du z ⟨if du then cO w else w, (𝔉 _).β.blk a⟩).re)
variable (𝔉) in
def FamilyHasMatrixData (du : Bool) (F : ZZ 𝔉 → FnL n v) : Prop := ∃ c0 : ℕ, ∀ c ≥ c0,
  HasMatrixData (K := SemilocalIntegralGL (Fin n) v) (residueCardAbove v) (PlacesAboveList v) (FamilyExponentBound 𝔉 du) fun z a k => F z (tA (cumulativeCocharacter c a) * k.1)
theorem FamilyHasMatrixData.add {du} {F F' : ZZ 𝔉 → FnL n v} (h : FamilyHasMatrixData 𝔉 du F) (h' : FamilyHasMatrixData 𝔉 du F') : FamilyHasMatrixData 𝔉 du (F + F') := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  exact ⟨max c c', fun d hd => (h d (le_trans (le_max_left _ _) hd)).add (h' d (le_trans (le_max_right _ _) hd))⟩
theorem FamilyHasMatrixData.smul {du} {F : ZZ 𝔉 → FnL n v} (x : ℂ) (h : FamilyHasMatrixData 𝔉 du F) : FamilyHasMatrixData 𝔉 du (x • F) := by
  obtain ⟨c, h⟩ := h
  exact ⟨c, fun d hd => (h d hd).smul x⟩
theorem FamilyHasMatrixData.zero {du} : FamilyHasMatrixData 𝔉 du (0 : ZZ 𝔉 → FnL n v) := ⟨0, fun d _ => HasMatrixData.zero⟩
theorem placeComponent_tA_mul (w : Ov v) (μ : LocalCocharacter n v) (k : LocalSiegelLevi n v) : gw w (tA μ * k) = tμ n w.1 (μ w) * gw w k := by
  rw [map_mul, placeComponent_tA]
theorem mp_false (hok : IsUnramifiedAdditiveDatum ψ) (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {ξ} (hξ : ξ ∈ Flats 𝔉) : FamilyHasMatrixData 𝔉 false (flatTensorGenerator Λ ξ) := by
  have key := fun w : Ov v => d1_gl (hok.cont w) (hok.ne w) (hΛ w) (hξ w) false
  choose c0 h using key
  refine ⟨Finset.univ.sup c0, fun c hc => ?_⟩
  have := D1.matrixData_tensor (K := SemilocalIntegralGL (Fin n) v) (q := residueCardAbove v) (L := PlacesAboveList v) (T := FamilyExponentBound 𝔉 false) (Finset.nodup_toList _) (by simp)
    (G := fun w z b k => Λ w (zc z w) (rt (signedDualTwist false (tμ n w.1 (cumulativeExponent c b) * gw w k.1)) (ξ w (zc z w)))) fun w => by
    obtain ⟨D, h⟩ := h w c ((Finset.le_sup (Finset.mem_univ w)).trans hc)
    exact ⟨Fin D, inferInstance, inferInstance, h.pull (fun z => zc z w) (fun F h => laurent_comp_component h)
      (fun k => ⟨gw w k.1, mem_semilocalIntegralGL_iff.1 k.2 w⟩) (Continuous.subtype_mk ((continuous_semilocalGLComponent w).comp continuous_subtype_val) _) (fun i z e ⟨I, h1, h2⟩ => ⟨I, h1, by
        simpa [LocalExponentBound₂, SymplecticTransfer.sgn, UnitaryLift.sgn, zc] using h2⟩) fun z a k => rfl⟩
  convert this using 5 with z a k
  simp only [flatTensorGenerator, tensorOverPlaces_apply, whittakerFunction_apply, placeComponent_tA_mul]
  rfl
theorem mp_true (hok : IsUnramifiedAdditiveDatum ψ) (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {ξ} (hξ : ξ ∈ Flats 𝔉) :
    FamilyHasMatrixData 𝔉 true fun z => dualWhittakerFunction₂ (flatTensorGenerator Λ ξ z) := by
  have key := fun w : Ov v => d1_dual (hok.cont (cO w)) (hok.ne (cO w)) (hΛ (cO w)) (hξ (cO w))
  choose c0 h using key
  refine ⟨Finset.univ.sup c0, fun c hc => ?_⟩
  have := D1.matrixData_tensor (K := SemilocalIntegralGL (Fin n) v) (q := residueCardAbove v) (L := PlacesAboveList v) (T := FamilyExponentBound 𝔉 true) (Finset.nodup_toList _) (by simp)
    (G := fun w z b k => Λ (cO w) (zc z (cO w)) (rt (signedDualTwist true (tμ n (cO w).1 (cumulativeExponent c b) * (dK (cO w) (cumulativeExponent c b)).1 *
      cG (cO w) (gw (cO (cO w)) k.1))) (ξ (cO w) (zc z (cO w))))) fun w => by
    obtain ⟨Y, i1, i2, h⟩ := h w c ((Finset.le_sup (Finset.mem_univ w)).trans hc)
    refine ⟨Y, i1, i2, h.pull (fun z => zc z (cO w)) (fun F h => laurent_comp_component h)
      (fun k => ⟨cG (cO w) (gw (cO (cO w)) k.1), cG_mem (mem_semilocalIntegralGL_iff.1 k.2 _)⟩)
      (Continuous.subtype_mk (((cG_cont _).comp (continuous_semilocalGLComponent _)).comp continuous_subtype_val) _)
      (fun i z e ⟨I, h1, h2⟩ => ⟨I, h1, ?_⟩) fun z a k => rfl⟩
    have e1 : δnh (cO w).1 (om n (i + 1)) = δnh w.1 (om n (i + 1)) := by simp only [δnh, coe_conjPlaceOver, residueCard_conjPlace₅]
    have e2 : qv (cO w).1 = qv w.1 := residueCard_conjPlace₅ _
    rw [e1, e2] at h2
    simpa [LocalExponentBound₂, SymplecticTransfer.sgn, UnitaryLift.sgn, zc] using h2
  convert this using 5 with z a k
  change dualWhittakerFunction₂ _ _ = _
  simp only [dualWhittakerFunction₂, flatTensorGenerator, tensorOverPlaces_apply, whittakerFunction_apply, placeComponent_dSign_mul_stU]
  rw [← prod_comp_conjPlaceOver₂]
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : cumulativeCocharacter c a (cO (cO w)) = cumulativeExponent c (a w) := by simp [cumulativeCocharacter]
  rw [e]
theorem mp_flat (hok : IsUnramifiedAdditiveDatum ψ) (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (du) {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ du) : FamilyHasMatrixData 𝔉 du F := by
  unfold flatWhittakerFamilies at hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ξ, h, rfl⟩ := hx
    cases du
    · exact mp_false hok hΛ h
    · exact mp_true hok hΛ h
  | zero => exact FamilyHasMatrixData.zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c
end UnitaryLift.Cl
namespace UnitaryLift
open Classical in
theorem tMatL : LeviMatrixExpansionAll := fun E _ _ _ n v ψ hn hok 𝔉 _ Λ hΛ du F hF => by
  obtain ⟨c0, h⟩ := Cl.mp_flat hok hΛ du hF
  refine ⟨c0, fun c hc => ?_⟩
  obtain ⟨D, U, l, u, q0, q1, q2, q3, q4, q5⟩ := (h c hc).fin
  exact ⟨D, U, l, u, q0, q1, q2, q3, q4, fun z k a => q5 z k a⟩
end UnitaryLift
end
end
section
open NumberField Filter Topology Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Fl
open SymplecticTransfer SymplecticTransfer.LB SymplecticTransfer.LA AdelicSymplecticBasics LocalHarmonicAnalysis.Jac LocalFactorsTheory
theorem compact_subgroupOf {G : Type} [Group G] [TopologicalSpace G] {H K : Subgroup G}
    (hH : IsCompact (H : Set G)) (hle : H ≤ K) : IsCompact ((H.subgroupOf K : Subgroup K) : Set K) := by
  rw [Subtype.isCompact_iff]
  convert hH
  ext g
  simp only [Set.mem_image, SetLike.mem_coe, Subgroup.mem_subgroupOf, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hle h, h⟩⟩
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {𝔣 : Fam n v} {Λ : 𝔣.Lam}
theorem isGoodWhittakerSpace_whittakerModel (hΛ : 𝔣.Jac ψ Λ) (z : 𝔣.Z) : IsGoodWhittakerSpace ψ (𝔣.FamilyWhittakerModel ψ z) where
  rinv := 𝔣.rInv_whittakerModel z
  sm _ h := Fam.fSmooth_of_mem_whittakerModel h
  wh _ h := Fam.isWhittakerFunctionGL_of_mem_WM h
  fd m hm := ⟨(fx (𝔣.rInv_whittakerModel (ψ := ψ) z).rep (PrincipalCongruenceSubgroupGL v (Fin n) m)).map (𝔣.FamilyWhittakerModel ψ z).subtype,
    by have := finiteDimensional_fixed_whittakerModel hΛ z hm; infer_instance,
    fun W hW hJ => ⟨⟨W, hW⟩, fun j hj => Subtype.ext (hJ j hj), rfl⟩⟩
  uniq := whittakerModel_functional_unique hΛ z
  ne := WhittakerFunctionals.exists_mem_whittakerModel_one_ne_zero ⟨Λ, hΛ⟩ z
  fg := by
    classical
    obtain ⟨S, hS, e⟩ := UnitaryLift.induced_finitely_generated 𝔣 z
    refine ⟨S.image (whL Λ z), fun W hW => ?_, le_antisymm (Submodule.span_le.2 ?_) ?_⟩
    · obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.1 hW; exact whittakerFunction_mem_whittakerModel hΛ (hS ξ hξ)
    · rintro _ ⟨a, _, hW, rfl⟩
      obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.1 hW
      rw [← whittakerFunction_rightTranslate]; exact whittakerFunction_mem_whittakerModel hΛ (𝔣.isRightInvariantSpace_inducedFamilySpace z a _ (hS ξ hξ))
    · intro W hW
      obtain ⟨η, hη, rfl⟩ := WhittakerFunctionals.exists_eq_jacquet_of_mem_whittakerModel hΛ hW
      rw [← e] at hη
      have : (Submodule.span ℂ {η | ∃ a, ∃ ξ ∈ S, η = rt a ξ}).map (whL Λ z) ≤
          Submodule.span ℂ {W | ∃ a, ∃ W' ∈ S.image (whL Λ z), W = rt a W'} := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨a, ξ, hξ, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨a, whL Λ z ξ, Finset.mem_image_of_mem _ hξ, whittakerFunction_rightTranslate z ξ a⟩
      exact this ⟨η, hη, rfl⟩
variable (Λ) in
def Φ : 𝔣.InducedFamilySpace 0 →ₗ[ℂ] (𝔣.Z → GL (Fin n) (Fv F v) → ℂ) where
  toFun x z := whL Λ z (TT 𝔣 z x)
  map_add' x y := funext fun z => by simp only [map_add, Pi.add_apply]
  map_smul' c x := funext fun z => by simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
theorem Φ_flat {ξ : 𝔣.Z → 𝔣.Fn} (h : 𝔣.Flat ξ) : (fun z => whL Λ z (ξ z)) = Φ Λ ⟨ξ 0, h.1 0⟩ :=
  funext fun z => by simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, TT_eq h]
theorem Φ_K {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) (x : 𝔣.InducedFamilySpace 0) :
    Φ Λ ((𝔣.isRightInvariantSpace_inducedFamilySpace 0).rep k x) = fun z => rt k (Φ Λ x z) := funext fun z => by
  simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, ← piZ_eq_of_mem_integralGL z hk, TT_pi, whittakerFunction_rightTranslate]
def rtW (σ : Type) (k : GL (Fin n) (Fv F v)) : (σ → GL (Fin n) (Fv F v) → ℂ) →ₗ[ℂ] (σ → GL (Fin n) (Fv F v) → ℂ) where
  toFun G z := rt k (G z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
variable (Λ) in
def repΦ : Representation ℂ (IntegralGLSubgroup v (Fin n)) (LinearMap.range (Φ Λ)) where
  toFun k := (rtW 𝔣.Z k.1).restrict fun G hG => by
    obtain ⟨x, rfl⟩ := hG; exact ⟨_, Φ_K k.2 x⟩
  map_one' := by ext G z g; simp [rtW, rightTranslate_one₃]
  map_mul' a b := by
    ext G z g
    change G.1 z (g * (a * b).1) = G.1 z (g * a.1 * b.1)
    rw [Subgroup.coe_mul, mul_assoc]
theorem repΦ_val (k : IntegralGLSubgroup v (Fin n)) (G : LinearMap.range (Φ Λ)) : (repΦ Λ k G).1 = fun z => rt k.1 (G.1 z) := rfl
def repK (𝔣 : Fam n v) : Representation ℂ (IntegralGLSubgroup v (Fin n)) (𝔣.InducedFamilySpace 0) := (𝔣.isRightInvariantSpace_inducedFamilySpace 0).rep.comp (IntegralGLSubgroup v (Fin n)).subtype
theorem smooth_maximalCompactRep : Smooth (repK 𝔣) := smooth_comp (pi_smooth 0) _ continuous_subtype_val
theorem repΦ_smooth : Smooth (repΦ Λ) := smooth_iff.2 fun G => by
  obtain ⟨x, hx⟩ := G.2
  filter_upwards [smooth_iff.1 (smooth_maximalCompactRep (𝔣 := 𝔣)) x] with k hk
  apply Subtype.ext
  rw [repΦ_val, ← hx, ← Φ_K k.2 x]
  exact congrArg (Φ Λ) hk
theorem repΦ_fd {m : ℕ} (hm : 0 < m) :
    FiniteDimensional ℂ (fx (repΦ Λ) ((PrincipalCongruenceSubgroupGL v (Fin n) m).subgroupOf (IntegralGLSubgroup v (Fin n)))) := by
  have hL := compact_subgroupOf (principalCongruenceSubgroupGL_compact (v := v) (ι := Fin n) m) (principalCongruenceSubgroupGL_le₄ m)
  have h1 : FiniteDimensional ℂ (fx (repK 𝔣) ((PrincipalCongruenceSubgroupGL v (Fin n) m).subgroupOf (IntegralGLSubgroup v (Fin n)))) := by
    have := Pi_adm (gl_adm 𝔣) 0 hm
    exact Submodule.finiteDimensional_of_le (S₂ := fx (𝔣.isRightInvariantSpace_inducedFamilySpace 0).rep (PrincipalCongruenceSubgroupGL v (Fin n) m))
      fun x hx g hg => hx ⟨g, principalCongruenceSubgroupGL_le₄ m hg⟩ hg
  have eqv : ∀ (k : IntegralGLSubgroup v (Fin n)) x, (Φ Λ).rangeRestrict (repK 𝔣 k x) = repΦ Λ k ((Φ Λ).rangeRestrict x) :=
    fun k x => Subtype.ext (Φ_K k.2 x)
  refine Submodule.finiteDimensional_of_le (S₂ := (fx (repK 𝔣) ((PrincipalCongruenceSubgroupGL v (Fin n) m).subgroupOf (IntegralGLSubgroup v (Fin n)))).map
    (Φ Λ).rangeRestrict) fun G hG => ?_
  obtain ⟨x, hx⟩ := G.2
  have eG : G = (Φ Λ).rangeRestrict x := Subtype.ext hx.symm
  refine ⟨ej smooth_maximalCompactRep hL x, ej_mem_fx _ _ _, ?_⟩
  rw [← averaging_comm_equivariant_map smooth_maximalCompactRep repΦ_smooth hL _ eqv, ← eG, ej_eq_self_of_mem_fx _ _ hG]
end UnitaryLift.Fl
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Fl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB SymplecticTransfer.LA LocalHarmonicAnalysis.Jac LocalFactorsTheory
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
theorem placeInsertion_mem_integralGL {w : Ov v} {k : GL (Fin n) (Fv E w.1)} (hk : k ∈ IntegralGLSubgroup w.1 (Fin n)) : ins w k ∈ SemilocalIntegralGL (Fin n) v :=
  mem_semilocalIntegralGL_iff.2 fun u => by
    by_cases e : u = w
    · subst e; rwa [placeComponent_placeInsertion_self]
    · rw [placeComponent_placeInsertion_of_ne e]; exact one_mem _
theorem KC_le_integralGL (m : ℕ) : ProductCongruenceSubgroup n v m ≤ SemilocalIntegralGL (Fin n) v := fun g hg =>
  mem_semilocalIntegralGL_iff.2 fun w => principalCongruenceSubgroupGL_le₄ m (mem_productCongruenceSubgroup.1 hg w)
def κK (w : Ov v) : IntegralGLSubgroup w.1 (Fin n) →* SemilocalIntegralGL (Fin n) v :=
  ((ins w).comp (IntegralGLSubgroup w.1 (Fin n)).subtype).codRestrict _ fun k => placeInsertion_mem_integralGL k.2
variable (Λ) in
def FlatWhittakerTensor : MultilinearMap ℂ (fun w : Ov v => LinearMap.range (Φ (Λ w))) (ZZ 𝔉 → FnL n v) :=
  MultilinearMap.pi fun z => (tensorMultilinear n v).compLinearMap fun w =>
    (LinearMap.proj (R := ℂ) (φ := fun _ => GL (Fin n) (Fv E w.1) → ℂ) (zc z w)) ∘ₗ (LinearMap.range (Φ (Λ w))).subtype
theorem Tf_apply_eq_tensorOverPlaces (x : ∀ w : Ov v, LinearMap.range (Φ (Λ w))) (z : ZZ 𝔉) :
    FlatWhittakerTensor Λ x z = tensorOverPlaces fun w => (x w).1 (zc z w) := rfl
theorem flatWhittakerTensor_mem (x : ∀ w : Ov v, LinearMap.range (Φ (Λ w))) : FlatWhittakerTensor Λ x ∈ flatWhittakerFamilies 𝔉 Λ false := by
  choose y hy using fun w => (x w).2
  rw [flatWhittakerFamilies_false]
  refine Submodule.subset_span ⟨fun w z => TT (𝔉 w) z (y w), fun w => TT_flat (y w), funext fun z => ?_⟩
  simp only [flatTensorGenerator, Tf_apply_eq_tensorOverPlaces, ← hy]; rfl
def flatFamilyRep (𝔉 : FamilyOverPlaces n v) (Λ : FunctionalsOverPlaces 𝔉) : Representation ℂ (SemilocalIntegralGL (Fin n) v) (flatWhittakerFamilies 𝔉 Λ false) where
  toFun k := (RtF (ZZ 𝔉) k.1).restrict fun F hF => translate_mem_flatWhittakerFamilies_false hF k.2
  map_one' := by ext F z g; change F.1 z (g * 1) = F.1 z g; rw [mul_one]
  map_mul' a b := by
    ext F z g
    change F.1 z (g * (a * b).1) = F.1 z (g * a.1 * b.1)
    rw [Subgroup.coe_mul, mul_assoc]
theorem coe_flatFamilyRep_apply (k : SemilocalIntegralGL (Fin n) v) (F : flatWhittakerFamilies 𝔉 Λ false) : (flatFamilyRep 𝔉 Λ k F).1 = fun z => rt k.1 (F.1 z) := rfl
theorem smooth_flatFamilyRep : Smooth (flatFamilyRep 𝔉 Λ) := smooth_iff.2 fun F => by
  have h := (lev_false F.2).mem_nhds (one_mem (familyStabilizer F.1))
  have h' : (Subtype.val : SemilocalIntegralGL (Fin n) v → LocalSiegelLevi n v) ⁻¹' (familyStabilizer F.1 : Set (LocalSiegelLevi n v)) ∈ 𝓝 (1 : SemilocalIntegralGL (Fin n) v) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (by rw [OneMemClass.coe_one]; exact h)
  filter_upwards [h'] with k hk
  exact Subtype.ext (funext fun z => hk z)
variable (Λ) in
def Tq : MultilinearMap ℂ (fun w : Ov v => LinearMap.range (Φ (Λ w))) (flatWhittakerFamilies 𝔉 Λ false) :=
  (FlatWhittakerTensor Λ).codRestrict _ flatWhittakerTensor_mem
theorem Tq_coe_eq_Tf (x : ∀ w : Ov v, LinearMap.range (Φ (Λ w))) : (Tq Λ x).1 = FlatWhittakerTensor Λ x := rfl
theorem mem_span_range_flatTensor (x : flatWhittakerFamilies 𝔉 Λ false) : x ∈ Submodule.span ℂ (Set.range (Tq Λ)) := by
  obtain ⟨F, hF⟩ := x
  refine Submodule.span_induction (p := fun F hF => (⟨F, hF⟩ : flatWhittakerFamilies 𝔉 Λ false) ∈ Submodule.span ℂ (Set.range (Tq Λ)))
    ?_ (zero_mem _) (fun _ _ _ _ a b => add_mem a b) (fun c _ _ a => Submodule.smul_mem _ c a) hF
  rintro _ ⟨ξ, h, rfl⟩
  refine Submodule.subset_span ⟨fun w => ⟨Φ (Λ w) ⟨ξ w 0, (h w).1 0⟩, LinearMap.mem_range_self _ _⟩, ?_⟩
  apply Subtype.ext; funext z
  simp only [Tq_coe_eq_Tf, Tf_apply_eq_tensorOverPlaces, ← Φ_flat (h _)]
  rfl
theorem adm_false (J : Subgroup (LocalSiegelLevi n v)) (hJ : IsOpen (J : Set (LocalSiegelLevi n v))) :
    ∃ X : Submodule ℂ (ZZ 𝔉 → FnL n v), FiniteDimensional ℂ X ∧
      ∀ F ∈ flatWhittakerFamilies 𝔉 Λ false, (∀ z, ∀ j ∈ J, rt j (F z) = F z) → F ∈ X := by
  obtain ⟨m, hm, hmJ⟩ := exists_productCongruenceSubgroup_subset (n := n) (v := v) (hJ.mem_nhds J.one_mem)
  have hJK := compact_subgroupOf (isCompact_productCongruenceSubgroup (n := n) (v := v) m) (KC_le_integralGL m)
  have hT : Eqv (fun w => repΦ (Λ w)) (flatFamilyRep 𝔉 Λ) (Tq Λ) fun w => κK w := by
    intro x w k y
    apply Subtype.ext; funext z
    have e : ∀ y' : LinearMap.range (Φ (Λ w)), (fun u => (Function.update x w y' u).1 (zc z u)) =
        Function.update (fun u => (x u).1 (zc z u)) w (y'.1 (zc z w)) := fun y' => funext fun u =>
      Function.apply_update (fun u (p : LinearMap.range (Φ (Λ u))) => p.1 (zc z u)) x w y' u
    simp only [Tq_coe_eq_Tf, Tf_apply_eq_tensorOverPlaces, coe_flatFamilyRep_apply, e, repΦ_val]
    exact (rightTranslate_placeInsertion_tensorOverPlaces _ w _ k.1).symm
  have hJ' : ∀ w : Ov v, ∀ k ∈ (PrincipalCongruenceSubgroupGL w.1 (Fin n) m).subgroupOf (IntegralGLSubgroup w.1 (Fin n)),
      κK w k ∈ (ProductCongruenceSubgroup n v m).subgroupOf (SemilocalIntegralGL (Fin n) v) := fun w k hk =>
    Subgroup.mem_subgroupOf.2 (mem_productCongruenceSubgroup.2 fun u => by
      change gw u (ins w k.1) ∈ _
      by_cases e : u = w
      · subst e; rw [placeComponent_placeInsertion_self]; exact Subgroup.mem_subgroupOf.1 hk
      · rw [placeComponent_placeInsertion_of_ne e]; exact one_mem _)
  have hK : ∀ j ∈ (ProductCongruenceSubgroup n v m).subgroupOf (SemilocalIntegralGL (Fin n) v), ∃ k : ∀ w : Ov v, IntegralGLSubgroup w.1 (Fin n),
      (∀ w, k w ∈ (PrincipalCongruenceSubgroupGL w.1 (Fin n) m).subgroupOf (IntegralGLSubgroup w.1 (Fin n))) ∧
      ∀ y, flatFamilyRep 𝔉 Λ j (Tq Λ y) = Tq Λ fun w => repΦ (Λ w) (k w) (y w) := fun j hj =>
    ⟨fun w => ⟨gw w j.1, principalCongruenceSubgroupGL_le₄ m (mem_productCongruenceSubgroup.1 (Subgroup.mem_subgroupOf.1 hj) w)⟩,
      fun w => Subgroup.mem_subgroupOf.2 (mem_productCongruenceSubgroup.1 (Subgroup.mem_subgroupOf.1 hj) w),
      fun y => Subtype.ext (funext fun z => by simp only [coe_flatFamilyRep_apply, Tq_coe_eq_Tf, Tf_apply_eq_tensorOverPlaces, rt_tensorOverPlaces₃, repΦ_val])⟩
  have fdw : ∀ w : Ov v, FiniteDimensional ℂ
      (fx (repΦ (Λ w)) ((PrincipalCongruenceSubgroupGL w.1 (Fin n) m).subgroupOf (IntegralGLSubgroup w.1 (Fin n)))) := fun w => repΦ_fd hm
  refine ⟨(Submodule.span ℂ (Tq Λ '' {x | ∀ w, x w ∈ fx (repΦ (Λ w))
    ((PrincipalCongruenceSubgroupGL w.1 (Fin n) m).subgroupOf (IntegralGLSubgroup w.1 (Fin n)))})).map (flatWhittakerFamilies 𝔉 Λ false).subtype, ?_, fun F hF hFJ => ?_⟩
  · have := fd_span (T := Tq Λ) fun w => fx (repΦ (Λ w)) ((PrincipalCongruenceSubgroupGL w.1 (Fin n) m).subgroupOf (IntegralGLSubgroup w.1 (Fin n)))
    infer_instance
  · refine ⟨⟨F, hF⟩, fixed_span smooth_flatFamilyRep hJK (fun w => repΦ_smooth)
      (fun w => compact_subgroupOf (principalCongruenceSubgroupGL_compact m) (principalCongruenceSubgroupGL_le₄ m)) hT hJ' hK (mem_span_range_flatTensor _)
      (fun j hj => Subtype.ext (funext fun z => hFJ z j.1 (hmJ _ (Subgroup.mem_subgroupOf.1 hj)))), rfl⟩
end UnitaryLift.Fl
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Fl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB SymplecticTransfer.LA LocalHarmonicAnalysis.Jac LocalFactorsTheory
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
theorem mem_flatWhittakerFamilies_true {F} : F ∈ flatWhittakerFamilies 𝔉 Λ true ↔ ∃ G ∈ flatWhittakerFamilies 𝔉 Λ false, DL n v (ZZ 𝔉) G = F := by
  rw [flatWhittakerFamilies_true]; rfl
theorem DL_apply_eq_dualU (G : ZZ 𝔉 → FnL n v) (z : ZZ 𝔉) : DL n v (ZZ 𝔉) G z = dualWhittakerFunction₂ (G z) := rfl
theorem mem_true (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ true) (z : ZZ 𝔉) : F z ∈ WhittakerModelOverPlaces 𝔉 ψ true z := by
  obtain ⟨G, hG, rfl⟩ := mem_flatWhittakerFamilies_true.1 hF
  exact ⟨G z, mem_false hΛ hG z, rfl⟩
theorem surj_true (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (z : ZZ 𝔉) {W} (hW : W ∈ WhittakerModelOverPlaces 𝔉 ψ true z) :
    ∃ F ∈ flatWhittakerFamilies 𝔉 Λ true, F z = W := by
  obtain ⟨W0, hW0, e⟩ := hW
  obtain ⟨G, hG, e'⟩ := surj_false hΛ z hW0
  exact ⟨DL n v (ZZ 𝔉) G, mem_flatWhittakerFamilies_true.2 ⟨G, hG, rfl⟩, by rw [DL_apply_eq_dualU, e']; exact e⟩
theorem translate_mem_flatWhittakerFamilies_true {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ true) {k : LocalSiegelLevi n v} (hk : k ∈ SemilocalIntegralGL (Fin n) v) :
    (fun z => rt k (F z)) ∈ flatWhittakerFamilies 𝔉 Λ true := by
  obtain ⟨G, hG, rfl⟩ := mem_flatWhittakerFamilies_true.1 hF
  have hk' : stU k ∈ SemilocalIntegralGL (Fin n) v := outerInvolution_mem_integralGL_iff.2 hk
  refine mem_flatWhittakerFamilies_true.2 ⟨fun z => rt (stU k) (G z), translate_mem_flatWhittakerFamilies_false hG hk', ?_⟩
  ext z a
  show dualWhittakerFunction₂ (rt (stU k) (G z)) a = rt k (dualWhittakerFunction₂ (G z)) a
  rw [rightTranslate_dualU]
theorem lev_true {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ true) : IsOpen (familyStabilizer F : Set (LocalSiegelLevi n v)) := by
  obtain ⟨G, hG, rfl⟩ := mem_flatWhittakerFamilies_true.1 hF
  refine Subgroup.isOpen_mono (H₁ := (familyStabilizer G).comap (starInverseHom (n := n) (A := SemilocalCompletion v))) ?_ ((lev_false hG).preimage continuous_outerInvolution)
  intro j hj
  refine (mem_familyStabilizer (F := DL n v (ZZ 𝔉) G)).2 fun z => ?_
  have h1 : rt (stU j) (G z) = G z := mem_familyStabilizer.1 (Subgroup.mem_comap.1 hj) z
  show rt j (dualWhittakerFunction₂ (G z)) = dualWhittakerFunction₂ (G z)
  rw [rightTranslate_dualU, h1]
theorem adm_true (J : Subgroup (LocalSiegelLevi n v)) (hJ : IsOpen (J : Set (LocalSiegelLevi n v))) :
    ∃ X : Submodule ℂ (ZZ 𝔉 → FnL n v), FiniteDimensional ℂ X ∧
      ∀ F ∈ flatWhittakerFamilies 𝔉 Λ true, (∀ z, ∀ j ∈ J, rt j (F z) = F z) → F ∈ X := by
  obtain ⟨X, hX, hXF⟩ := adm_false (Λ := Λ) (J.comap starInverseHom) (hJ.preimage continuous_outerInvolution)
  refine ⟨X.map (DL n v (ZZ 𝔉)), inferInstance, fun F hF hFJ => ?_⟩
  obtain ⟨G, hG, rfl⟩ := mem_flatWhittakerFamilies_true.1 hF
  refine ⟨G, hXF G hG fun z j hj => dualWhittakerFunction_injective ?_, rfl⟩
  have := hFJ z (stU j) hj
  rwa [DL_apply_eq_dualU, rightTranslate_dualU, outerInvolution_outerInvolution] at this
theorem laurent_of_mem_flatW_true (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ true) (a : LocalSiegelLevi n v) :
    Laurent (residueCardAbove v) fun z => F z a := by
  obtain ⟨G, hG, rfl⟩ := mem_flatWhittakerFamilies_true.1 hF
  exact laurent_of_mem_flatW_false hΛ hG (dSign n (SemilocalCompletion v) * stU a)
theorem cpow_inv_real {x : ℝ} (hx : 0 < x) (s : ℂ) : ((x⁻¹ : ℝ) : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne),
    Complex.cpow_neg]
theorem line_true (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ true) (z : ZZ 𝔉) (s : ℂ) (a : LocalSiegelLevi n v) :
    F (fun j => z j + s) a = ((abA a : ℝ) : ℂ) ^ (boolSignComplex true * s) * F z a := by
  obtain ⟨G, hG, rfl⟩ := mem_flatWhittakerFamilies_true.1 hF
  simp only [DL_apply_eq_dualU]
  show G _ (dSign n (SemilocalCompletion v) * stU a) = _ * G z (dSign n (SemilocalCompletion v) * stU a)
  rw [line_false hΛ hG, absDet_signDiagonal_mul_outerInvolution, cpow_inv_real (absDet_pos₃ a)]
  simp [boolSignComplex]
theorem tr_false (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) (a : LocalSiegelLevi n v) : FlatTranslationProperty Λ false a F := by
  rw [flatWhittakerFamilies_false] at hF
  induction hF using Submodule.span_induction with
  | mem x hx => obtain ⟨ξ, h, rfl⟩ := hx; exact flatTranslationProperty_flatTensorGenerator hΛ h a
  | zero => exact FlatTranslationProperty.zero false a
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c
theorem tr_true (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ true) (a : LocalSiegelLevi n v) : FlatTranslationProperty Λ true a F := by
  obtain ⟨G, hG, rfl⟩ := mem_flatWhittakerFamilies_true.1 hF
  obtain ⟨m, ρ, G', h1, h2⟩ := tr_false hΛ hG (stU a)
  refine ⟨m, ρ, fun l => DL n v (ZZ 𝔉) (G' l), fun l => ⟨(h1 l).1, mem_flatWhittakerFamilies_true.2 ⟨_, (h1 l).2.1, rfl⟩,
    fun z s => ?_⟩, fun z => ?_⟩
  · rw [(h1 l).2.2 z s, absDet_outerInvolution, cpow_inv_real (absDet_pos₃ a)]; simp [boolSignComplex]
  · rw [DL_apply_eq_dualU, rightTranslate_dualU, h2 z, ← DU_apply_eq_dualU, map_sum]
    simp only [map_smul, DU_apply_eq_dualU, DL_apply_eq_dualU]
theorem dual_false {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) : (fun z => dualWhittakerFunction₂ (F z)) ∈ flatWhittakerFamilies 𝔉 Λ true :=
  mem_flatWhittakerFamilies_true.2 ⟨F, hF, rfl⟩
theorem dual_true {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ true) : (fun z => dualWhittakerFunction₂ (F z)) ∈ flatWhittakerFamilies 𝔉 Λ false := by
  obtain ⟨G, hG, rfl⟩ := mem_flatWhittakerFamilies_true.1 hF
  convert translate_mem_flatWhittakerFamilies_false hG (centralSign_mem_integralGL (n := n) (v := v)) using 1
  funext z; funext a
  rw [DL_apply_eq_dualU, dualFunction_dualFunction, centralSign_comm]; rfl
end UnitaryLift.Fl
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Fl
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB SymplecticTransfer.LA LocalHarmonicAnalysis.Jac LocalFactorsTheory
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉}
theorem δnh_rev {F : Type} [Field F] [NumberField F] (w : Pl F) (μ : Fin n → ℤ) :
    δnh w (fun i => -μ i.rev) = δnh w μ := by
  unfold δnh
  rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  simp only [Fin.revPerm_apply, Fin.rev_rev, Int.cast_neg, Fin.val_rev]
  have hi := i.2
  rw [Nat.cast_sub (by omega : (i : ℕ) + 1 ≤ n)]
  push_cast; ring
theorem dSign_mul_torus_comm (μ : LocalCocharacter n v) : dSign n (SemilocalCompletion v) * tA μ = tA μ * dSign n (SemilocalCompletion v) := by
  rw [dSign, cocharacterTorusElement_eq_diagonal, ← diagonalGL_mul₂, ← diagonalGL_mul₂, mul_comm]
theorem wBdV_dualU {B C : ℝ} {c : ℤ} {D : ℕ} {W : FnL n v} (h : SemilocalWhittakerBound B C c D W) : SemilocalWhittakerBound B C c D (dualWhittakerFunction₂ W) := by
  intro μ k hk
  obtain ⟨k0, hk0, e⟩ := outerInvolution_torusElement μ
  set μ' : LocalCocharacter n v := fun w i => -μ (cO w) i.rev
  have hk' : dSign n (SemilocalCompletion v) * dg k0 * stU k ∈ SemilocalIntegralGL (Fin n) v :=
    mul_mem (mul_mem signDiagonal_mem_integralGL hk0) (outerInvolution_mem_integralGL_iff.2 hk)
  have key : dSign n (SemilocalCompletion v) * stU (tA μ * k) = tA μ' * (dSign n (SemilocalCompletion v) * dg k0 * stU k) := by
    rw [outerInvolution_mul, e, ← mul_assoc, ← mul_assoc, dSign_mul_torus_comm, mul_assoc (tA μ'), mul_assoc (tA μ')]
  have hb := h μ' _ hk'
  have hv : dualWhittakerFunction₂ W (tA μ * k) = W (tA μ' * (dSign n (SemilocalCompletion v) * dg k0 * stU k)) := by
    show W (dSign n (SemilocalCompletion v) * stU (tA μ * k)) = _; rw [key]
  have s1 : ∑ w, ∑ i, |(μ' w i : ℝ)| = ∑ w, ∑ i, |(μ w i : ℝ)| := by
    simp only [μ', Int.cast_neg, abs_neg]
    rw [← sum_comp_conjPlaceOver fun w => ∑ i, |(μ w i : ℝ)|]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact Equiv.sum_comp Fin.revPerm fun i => |(μ (cO w) i : ℝ)|
  have s2 : ∏ w, δnh w.1 (μ' w) * qv w.1 ^ (B * ∑ i, |(μ' w i : ℝ)|) =
      ∏ w, δnh w.1 (μ w) * qv w.1 ^ (B * ∑ i, |(μ w i : ℝ)|) := by
    rw [← prod_comp_conjPlaceOver₂ fun w => δnh w.1 (μ w) * qv w.1 ^ (B * ∑ i, |(μ w i : ℝ)|)]
    refine Finset.prod_congr rfl fun w _ => ?_
    have q1 : qv (cO w).1 = qv w.1 := residueCard_conjPlaceOver w
    have d1 : δnh (cO w).1 (μ (cO w)) = δnh w.1 (μ (cO w)) := by unfold δnh; rw [q1]
    have a1 : ∑ i, |(μ' w i : ℝ)| = ∑ i, |(μ (cO w) i : ℝ)| := by
      simp only [μ', Int.cast_neg, abs_neg]; exact Equiv.sum_comp Fin.revPerm fun i => |(μ (cO w) i : ℝ)|
    rw [d1, q1, a1, δnh_rev]
  refine ⟨fun hne w i j hij => ?_, ?_⟩
  · rw [hv] at hne
    have hij' : ((i.rev : Fin n) : ℕ) = (j.rev : ℕ) + 1 := by
      simp only [Fin.val_rev]; have := i.2; have := j.2; omega
    have := hb.1 hne (cO w) j.rev i.rev hij'
    simp only [μ', conjPlaceOver_conjPlaceOver, Fin.rev_rev] at this
    omega
  · rw [hv]; refine hb.2.trans (le_of_eq ?_); rw [s1, s2]
theorem bd_true (hn : 1 ≤ n) (hok : IsUnramifiedAdditiveDatum ψ) (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ true) : FlatBoundProperty F := by
  obtain ⟨G, hG, rfl⟩ := mem_flatWhittakerFamilies_true.1 hF
  intro B
  obtain ⟨C, c, D, h⟩ := bd_false hn hok hΛ hG B
  exact ⟨C, c, D, fun z hz => wBdV_dualU (h z hz)⟩
theorem norm_det_dual (u : Ov v) (a : LocalSiegelLevi n v) :
    ‖(gw u (dSign n (SemilocalCompletion v) * stU a)).val.det‖ = ‖(gw (cO u) a).val.det‖⁻¹ := by
  rw [map_mul, Units.val_mul, det_mul, norm_mul, norm_det_integralGLSubgroup (mem_semilocalIntegralGL_iff.1 signDiagonal_mem_integralGL u), one_mul, placeComponent_det, placeComponent_det,
    det_outerInvolution, norm_semilocalEval_star]
  have := congrArg (fun x => ‖evO (cO u) x‖) (congrArg Matrix.det a.inv_mul)
  simp only [det_mul, det_one, map_mul, norm_mul, map_one, norm_one] at this
  exact eq_inv_of_mul_eq_one_left this
theorem shift_true (hΛ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ true) {w : Ov v} (hw : cP w.1 ≠ w.1) (y : ℂ)
    (z : ZZ 𝔉) (a : LocalSiegelLevi n v) : F (shift 𝔉 w y z) a =
      ((‖(gw w a).val.det‖ / ‖(gw (cO w) a).val.det‖ : ℝ) : ℂ) ^ y * F z a := by
  obtain ⟨G, hG, rfl⟩ := mem_flatWhittakerFamilies_true.1 hF
  show G _ (dSign n (SemilocalCompletion v) * stU a) = _ * G z (dSign n (SemilocalCompletion v) * stU a)
  rw [shift_false hΛ hG hw, norm_det_dual, norm_det_dual, conjPlaceOver_conjPlaceOver, inv_div_inv]
end UnitaryLift.Fl
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer Fl
theorem tFlat : FlatFamiliesAll := by
  intro E _ _ _ n v ψ hn hok 𝔉 _
  refine ⟨⟨fun w => (gl_jac (hok.cont w) (hok.ne w) (𝔉 w)).choose,
    fun w => (gl_jac (hok.cont w) (hok.ne w) (𝔉 w)).choose_spec⟩, fun Λ hΛ du => ?_⟩
  cases du
  · exact
    { good := fun z => good_placeTensorSpan fun w => isGoodWhittakerSpace_whittakerModel (hΛ w) (zc z w)
      mem := fun F hF z => mem_false hΛ hF z
      surj := fun z W hW => surj_false hΛ z hW
      compact_stable := fun F hF k hk => translate_mem_flatWhittakerFamilies_false hF hk
      lev := fun F hF => lev_false hF
      adm := adm_false
      lau := fun F hF a => laurent_of_mem_flatW_false hΛ hF a
      line := fun F hF z s a => line_false hΛ hF z s a
      tr := fun F hF a => tr_false hΛ hF a
      dual := fun F hF => dual_false hF
      bd := fun F hF => bd_false hn hok hΛ hF
      shift := fun F hF w hw z y a => shift_false hΛ hF hw y z a }
  · exact
    { good := fun z => good_dualWhittakerSpace hok (good_placeTensorSpan fun w => isGoodWhittakerSpace_whittakerModel (hΛ w) (zc z w))
      mem := fun F hF z => mem_true hΛ hF z
      surj := fun z W hW => surj_true hΛ z hW
      compact_stable := fun F hF k hk => translate_mem_flatWhittakerFamilies_true hF hk
      lev := fun F hF => lev_true hF
      adm := adm_true
      lau := fun F hF a => laurent_of_mem_flatW_true hΛ hF a
      line := fun F hF z s a => line_true hΛ hF z s a
      tr := fun F hF a => tr_true hΛ hF a
      dual := fun F hF => dual_true hF
      bd := fun F hF => bd_true hn hok hΛ hF
      shift := fun F hF w hw z y a => shift_true hΛ hF hw y z a }
end UnitaryLift
end
end
