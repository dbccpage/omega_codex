import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ChangeOfWeight.CartanContraction
import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.QuotientFibres
noncomputable section
namespace ArtinSoluble.X.ChangeOfWeight₂
open ArtinGalois.Fam ArtinGaloisProofs.NormalizedDiagonalPreservesLattice PiTensorProduct
section
variable {L : Type} [Field L] {O : Subring L} (R : Type) [CommRing R] [Algebra O R] {V V' V'' : Type} [AddCommGroup V] [Module L V] [AddCommGroup V'] [Module L V']
  [AddCommGroup V''] [Module L V'']

open Classical in
def red (A : Submodule O V) (A' : Submodule O V') (f : V →ₗ[L] V') : TensorProduct O R A →ₗ[R] TensorProduct O R A' :=
  if h : ∀ x ∈ A, f x ∈ A' then ((f.restrictScalars O).restrict h).baseChange R else 0

variable {R} {A : Submodule O V} {A' : Submodule O V'} {A'' : Submodule O V''} {f g : V →ₗ[L] V'}
theorem red_eq (h : ∀ x ∈ A, f x ∈ A') : red R A A' f = ((f.restrictScalars O).restrict h).baseChange R := dif_pos h
theorem red_comp {g : V' →ₗ[L] V''} (k : ∀ x ∈ A', g x ∈ A'') (h : ∀ x ∈ A, f x ∈ A') : red R A' A'' g ∘ₗ red R A A' f = red R A A'' (g ∘ₗ f) := by
  rw [red_eq h, red_eq k, red_eq (f := g ∘ₗ f) fun x m => k _ (h x m), ← LinearMap.baseChange_comp]; rfl
theorem red_smul (s : O) (h : ∀ x ∈ A, f x ∈ A') : red R A A' (s.1 • f) = algebraMap O R s • red R A A' f := by
  rw [red_eq h, red_eq (f := s.1 • f) fun x m => A'.smul_mem s (h x m), algebraMap_smul, ← LinearMap.baseChange_smul]; rfl
theorem red_sub {s : O} (s0 : s.1 ≠ 0) (k : ∀ x ∈ A, g x ∈ A') (h : ∀ x ∈ A, f x - g x ∈ Ideal.span {s} • A') :
    ∃ E, red R A A' f = red R A A' g + algebraMap O R s • E := by
  obtain ⟨E, rfl⟩ : ∃ E, f = g + s.1 • E := ⟨s.1⁻¹ • (f - g), by rw [smul_inv_smul₀ s0, add_sub_cancel]⟩
  have m (x) (m : x ∈ A) : E x ∈ A' := by
    obtain ⟨y, m, e⟩ := (Submodule.ideal_span_singleton_smul s A').le (h x m)
    exact smul_right_injective _ s0 (e.trans (add_sub_cancel_left (g x) (s.1 • E x))) ▸ m
  use red R A A' E
  rw [red_eq m, red_eq k, red_eq (f := g + s.1 • E) fun x h => A'.add_mem (k x h) (A'.smul_mem s (m x h)), algebraMap_smul, ← LinearMap.baseChange_smul,
    ← LinearMap.baseChange_add]; rfl
end

section
variable {L ι : Type} [Field L] {O : Subring L} {V V' : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module L (V i)] [∀ i, AddCommGroup (V' i)] [∀ i, Module L (V' i)]

def tl (A : ∀ i, Submodule O (V i)) : Submodule O (PiTensorProduct L V) := .span O {x | ∃ f : ∀ i, V i, (∀ i, f i ∈ A i) ∧ x = tprod L f}
variable {A : ∀ i, Submodule O (V i)} {A' : ∀ i, Submodule O (V' i)} {f g : ∀ i, V i →ₗ[L] V' i}

theorem map_mem_tensorLattice (h : ∀ i, ∀ x ∈ A i, f i x ∈ A' i) : ∀ x ∈ tl A, map f x ∈ tl A' :=
  (Submodule.span_le (p := (tl A').comap ((map f).restrictScalars O))).2 fun _ ⟨v, m, e⟩ => Submodule.subset_span ⟨_, fun i => h i _ (m i), e ▸ map_tprod f v⟩

theorem tensorLattice_map_sub_mem [Fintype ι] {I : Ideal O} (k : ∀ i, ∀ x ∈ A i, g i x ∈ A' i) (h : ∀ i, ∀ x ∈ A i, f i x - g i x ∈ I • A' i) : ∀ x ∈ tl A, map f x - map g x ∈ I • tl A' := by
  classical
  have key (a b : ∀ i, V' i) (k : ∀ i, b i ∈ A' i) (h : ∀ i, a i - b i ∈ I • A' i) (s : Finset ι) : tprod L (s.piecewise a b) - tprod L b ∈ I • tl A' := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s n ih =>
      let F := ((PiTensorProduct.tprod L).toLinearMap (s.piecewise a b) i).restrictScalars O
      have le : A' i ≤ (tl A').comap F := fun x m => Submodule.subset_span ⟨Function.update (s.piecewise a b) i x,
        (Function.forall_update_iff _ fun i x => x ∈ A' i).2 ⟨m, fun j _ =>
          s.piecewise_cases a b (· ∈ A' j) ((Submodule.sub_mem_iff_left _ (k j)).1 (Submodule.smul_le_right (h j))) (k j)⟩, rfl⟩
      have m : F (a i - b i) ∈ I • tl A' := Submodule.smul_comap_le_comap_smul F _ I (Submodule.smul_mono le_rfl le (h i))
      rw [map_sub, show F (b i) = tprod L (s.piecewise a b) from congrArg (PiTensorProduct.tprod L) (Function.update_eq_self_iff.2 (s.piecewise_eq_of_notMem _ _ n).symm)] at m
      rw [Finset.piecewise_insert, ← sub_add_sub_cancel]; exact add_mem m ih
  refine (Submodule.span_le (p := (I • tl A').comap ((map f - map g).restrictScalars O))).2 ?_
  rintro _ ⟨v, m, rfl⟩
  simpa using key _ _ (fun i => k i _ (m i)) (fun i => h i _ (m i)) .univ

theorem tensorMap_smul [Fintype ι] (s : ι → L) : map (fun i => s i • f i) = (∏ i, s i) • map f := by ext; simp [MultilinearMap.map_smul_univ]
end

variable {L : Type} [NontriviallyNormedField L] [CharZero L] {n m r : ℕ} {l : Fin n}

theorem up_tprod (f : ∀ j, TensorModelFactor L n m j) : up r l (tprod L f) = tprod L (extendPureTensor r l f) := sl_ext fun J => co_ext fun I => by
  have a (q) : extendPureTensor r l f (.inl (.castAdd r q)) = f (.inl q) := dif_pos q.2
  have b (q) (j : Fin n) : (show Fin n → L from extendPureTensor r l f (.inl (.natAdd m q))) j = if j = l then 1 else 0 :=
    (congrFun (dif_neg (α := Fin n → L) (by simp)) j).trans (Pi.single_apply l (1 : L) j)
  rw [sl_up, co_sl, co_tprod, Fin.prod_univ_add, Fintype.prod_congr _ _ fun q => b q _]
  simp only [Fin.append_left, Fin.append_right, a, prod_single]
  split_ifs
  · rw [co_tprod, one_pow, _root_.mul_one]; rfl
  · rw [mul_zero, map_zero]; exact (zero_mul _).symm

theorem weyl_gen {a} (W : WeylData L n a) : W.S ≤ .span L (.range (tensorPowerDetRep L n W.m W.k · W.v)) :=
  ((W.irr _ (Submodule.span_le.2 (Set.range_subset_iff.2 (W.stab · _ W.vS))) fun g =>
    (Submodule.span_le (p := .comap (tensorPowerDetRep L n W.m W.k g) (.span L (.range (tensorPowerDetRep L n W.m W.k · W.v))))).2 (Set.range_subset_iff.2 fun h => Submodule.subset_span ⟨g * h, by simp⟩)).resolve_left
    fun e => W.ne (Submodule.span_eq_bot.1 e _ ⟨1, by simp⟩)).ge
end ArtinSoluble.X.ChangeOfWeight₂
