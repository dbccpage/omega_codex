import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.HasDeterminant
open Matrix Polynomial Function Set

variable {k V V' ι : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  {W : Set V} {W' : Set V'} {F G : V → V} {F' : V' → V'} {φ : V → V'} {Q Q' : k[X]}

theorem coeff_zero (h : HasDeterminant W F Q) : Q.coeff 0 = 1 := by
  obtain ⟨_, _, M, -, -, -, rfl⟩ := h
  rw [coeff_zero_eq_eval_zero, eval_charpolyRev]

theorem ne_zero (h : HasDeterminant W F Q) : Q ≠ 0 := by
  rintro rfl
  simpa using h.coeff_zero

theorem exists_submodule (h : HasDeterminant W F Q) :
    ∃ U : Submodule k V, FiniteDimensional k U ∧ W = U := by
  obtain ⟨_, b, _, -, hW, -⟩ := h
  exact ⟨_, .span_of_finite k (finite_range b), hW⟩

theorem finiteDimensional {U : Submodule k V} (h : HasDeterminant (U : Set V) F Q) :
    FiniteDimensional k U := by
  obtain ⟨U', hU', e⟩ := h.exists_submodule
  rwa [SetLike.coe_injective e]

theorem congr (h : HasDeterminant W F Q) (hG : EqOn F G W) : HasDeterminant W G Q := by
  obtain ⟨N, b, M, hb, rfl, hM, hQ⟩ := h
  exact ⟨N, b, M, hb, rfl, fun j => (hG (Submodule.subset_span ⟨j, rfl⟩)).symm.trans (hM j), hQ⟩

theorem exists_coordinates (h : HasDeterminant W F Q) (hF : IsLinearMap k F) :
    ∃ (N : ℕ) (M : Matrix (Fin N) (Fin N) k) (ψ : (Fin N → k) →ₗ[k] V), Injective ψ ∧ range ψ = W ∧
      (∀ x, ψ (M *ᵥ x) = F (ψ x)) ∧ M.charpolyRev = Q := by
  obtain ⟨N, b, M, hb, rfl, hM, hQ⟩ := h
  refine ⟨N, M, Fintype.linearCombination k b, hb.fintypeLinearCombination_injective,
    congrArg SetLike.coe (Fintype.range_linearCombination k b), fun x => ?_, hQ⟩
  have : Fintype.linearCombination k b ∘ₗ M.mulVecLin =
      hF.mk' F ∘ₗ Fintype.linearCombination k b := by
    ext j
    simp [Fintype.linearCombination_apply, hM, Pi.single_apply]
  exact LinearMap.congr_fun this x

theorem mapsTo (h : HasDeterminant W F Q) (hF : IsLinearMap k F) : MapsTo F W W := by
  obtain ⟨_, _, ψ, -, rfl, hψ, -⟩ := h.exists_coordinates hF
  rintro _ ⟨x, rfl⟩
  exact ⟨_, hψ x⟩

theorem of_basis [Fintype ι] [DecidableEq ι] (b : ι → V) (M : Matrix ι ι k)
    (hb : LinearIndependent k b) (hW : W = Submodule.span k (range b))
    (hM : ∀ j, F (b j) = ∑ i, M i j • b i) : HasDeterminant W F M.charpolyRev := by
  let e := Fintype.equivFin ι
  refine ⟨_, b ∘ e.symm, reindex e e M, hb.comp _ e.symm.injective, ?_, fun j => ?_, ?_⟩
  · rw [e.symm.surjective.range_comp, hW]
  · exact (hM _).trans (e.symm.sum_comp _).symm
  · rw [← reverse_charpoly, charpoly_reindex, reverse_charpoly]

theorem zero (F : V → V) : HasDeterminant {0} F (1 : k[X]) :=
  ⟨0, Fin.elim0, 0, linearIndependent_empty_type, by simp [range_eq_empty], fun j => j.elim0,
    det_isEmpty⟩

theorem of_ker_of_image (U : Submodule k V) (hU : MapsTo F U U) (hφ : IsLinearMap k φ)
    (hc : ∀ x ∈ U, φ (F x) = F' (φ x)) (h : HasDeterminant {x | x ∈ U ∧ φ x = 0} F Q)
    (h' : HasDeterminant (φ '' U) F' Q') : HasDeterminant (U : Set V) F (Q * Q') := by
  obtain ⟨N, b, M, hb, hW, hM, rfl⟩ := h
  obtain ⟨N', b', M', hb', hW', hM', rfl⟩ := h'
  obtain ⟨φ, rfl⟩ : ∃ f : V →ₗ[k] V', f = φ := ⟨hφ.mk' φ, rfl⟩
  have hbU j : b j ∈ U ∧ φ (b j) = 0 := hW.ge (Submodule.subset_span ⟨j, rfl⟩)
  choose c hcU hcb using fun j => (mem_image ..).1 (hW'.ge (Submodule.subset_span ⟨j, rfl⟩))
  have key {x : V} (hx : x ∈ U) {y : Fin N' → k} (hy : φ x = ∑ i, y i • b' i) :
      ∃ z : Fin N → k, ∑ i, z i • b i = x - ∑ i, y i • c i :=
    (Submodule.mem_span_range_iff_exists_fun k).1 <|
      hW.le ⟨sub_mem hx (sum_mem fun i _ => U.smul_mem _ (hcU i)), by simp [hy, hcb]⟩
  choose B hB using fun j => key (hU (hcU j)) (y := fun i => M' i j)
    (by rw [hc _ (hcU j), hcb, hM'])
  rw [← reverse_charpoly, ← reverse_charpoly, ← reverse_mul_of_domain,
    ← charpoly_fromBlocks_zero₂₁ M (of B)ᵀ M', reverse_charpoly]
  refine of_basis (Sum.elim b c) _ ?_ (Subset.antisymm (fun x hx => ?_) ?_) ?_
  · rw [Fintype.linearIndependent_iff] at hb hb' ⊢
    intro g hg
    have h₂ := hb' (fun i => g (.inr i)) (by simpa [hcb, (hbU _).2] using congrArg φ hg)
    exact Sum.forall.2 ⟨hb _ (by simpa [h₂] using hg), h₂⟩
  · obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hW'.le ⟨x, hx, rfl⟩)
    obtain ⟨z, hz⟩ := key hx hy.symm
    exact (Submodule.mem_span_range_iff_exists_fun k).2 ⟨Sum.elim z y, by simp [hz]⟩
  · exact Submodule.span_le.2 (range_subset_iff.2 (Sum.forall.2 ⟨fun j => (hbU j).1, hcU⟩))
  · rintro (j | j) <;> simp [hM, hB]

theorem map (h : HasDeterminant W F Q) (hφ : IsLinearMap k φ) (hb : BijOn φ W W')
    (hc : ∀ x ∈ W, φ (F x) = F' (φ x)) : HasDeterminant W' F' Q := by
  obtain ⟨N, b, M, hi, rfl, hM, hQ⟩ := h
  obtain ⟨φ, rfl⟩ : ∃ f : V →ₗ[k] V', f = φ := ⟨hφ.mk' φ, rfl⟩
  refine ⟨N, φ ∘ b, M, hi.map_injOn φ hb.injOn, ?_, fun j => ?_, hQ⟩
  · rw [← hb.image_eq, range_comp, Submodule.span_image, Submodule.map_coe]
  · simp [← hc _ (Submodule.subset_span ⟨j, rfl⟩), hM]

theorem comap (h : HasDeterminant W' F' Q) (U : Submodule k V) (hU : MapsTo F U U)
    (hφ : IsLinearMap k φ) (hb : BijOn φ U W') (hc : ∀ x ∈ U, φ (F x) = F' (φ x)) :
    HasDeterminant (U : Set V) F Q := by
  have e : {x | x ∈ U ∧ φ x = 0} = {0} := eq_singleton_iff_unique_mem.2
    ⟨⟨U.zero_mem, hφ.map_zero⟩, fun x hx => hb.injOn hx.1 U.zero_mem (hx.2.trans hφ.map_zero.symm)⟩
  rw [← one_mul Q]
  exact of_ker_of_image U hU hφ hc (e ▸ zero F) (hb.image_eq ▸ h)

theorem univ_iff [FiniteDimensional k V] (f : V →ₗ[k] V) :
    HasDeterminant univ f Q ↔ f.charpoly.reverse = Q := by
  constructor
  · rintro ⟨N, b, M, hb, hW, hM, rfl⟩
    let c := Module.Basis.mk hb fun x _ => hW.le (mem_univ x)
    have : f = toLin c c M := c.ext fun j => by rw [toLin_self]; simpa [c] using hM j
    rw [this, ← LinearMap.charpoly_toMatrix _ c, LinearMap.toMatrix_toLin, reverse_charpoly]
  · rintro rfl
    let c := Module.finBasis k V
    refine ⟨_, c, LinearMap.toMatrix c c f, c.linearIndependent, by simp, fun j => ?_, ?_⟩
    · simp [LinearMap.toMatrix_apply]
    · rw [← reverse_charpoly, LinearMap.charpoly_toMatrix]

theorem iff_charpoly {U : Submodule k V} [FiniteDimensional k U] (f : U →ₗ[k] U)
    (hf : ∀ x : U, F x = f x) : HasDeterminant (U : Set V) F Q ↔ f.charpoly.reverse = Q := by
  have hb : BijOn U.subtype univ U :=
    ⟨fun x _ => x.2, U.injective_subtype.injOn, fun x hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  rw [← univ_iff]
  exact ⟨fun h => h.comap ⊤ (mapsTo_univ _ _) U.subtype.isLinear hb fun x _ => (hf x).symm,
    fun h => h.map U.subtype.isLinear hb fun x _ => (hf x).symm⟩

theorem exists_of_mapsTo (U : Submodule k V) [FiniteDimensional k U] (hF : IsLinearMap k F)
    (hU : MapsTo F U U) : ∃ Q : k[X], HasDeterminant (U : Set V) F Q :=
  ⟨_, (iff_charpoly ((hF.mk' F).restrict fun _ hx => hU hx) fun _ => rfl).2 rfl⟩

theorem unique (h : HasDeterminant W F Q) (h' : HasDeterminant W F Q') (hF : IsLinearMap k F) :
    Q = Q' := by
  obtain ⟨U, _, rfl⟩ := h.exists_submodule
  let f : U →ₗ[k] U := (hF.mk' F).restrict fun _ hx => h.mapsTo hF hx
  rw [iff_charpoly f fun _ => rfl] at h'
  exact ((iff_charpoly f fun _ => rfl).1 h).symm.trans h'

theorem mulVec [Fintype ι] [DecidableEq ι] (M : Matrix ι ι k) :
    HasDeterminant univ (fun x => M *ᵥ x) M.charpolyRev :=
  (univ_iff M.mulVecLin).2 (by rw [charpoly_mulVecLin, reverse_charpoly])

theorem charpolyRev_transpose [Fintype ι] [DecidableEq ι] (M : Matrix ι ι k) :
    Mᵀ.charpolyRev = M.charpolyRev := by
  rw [← reverse_charpoly, charpoly_transpose, reverse_charpoly]

theorem vecMul [Fintype ι] [DecidableEq ι] (M : Matrix ι ι k) :
    HasDeterminant univ (fun x => x ᵥ* M) M.charpolyRev := by
  simpa only [mulVec_transpose, charpolyRev_transpose] using mulVec Mᵀ

theorem dualMap {f : V →ₗ[k] V} (h : HasDeterminant univ f Q) :
    HasDeterminant univ f.dualMap Q := by
  have : FiniteDimensional k (⊤ : Submodule k V) := finiteDimensional h
  have : FiniteDimensional k V := Module.Finite.equiv Submodule.topEquiv
  let c := Module.finBasis k V
  rw [univ_iff] at h ⊢
  rw [← LinearMap.charpoly_toMatrix _ c.dualBasis, LinearMap.dualMap_def,
    LinearMap.toMatrix_transpose, charpoly_transpose, LinearMap.charpoly_toMatrix, h]

theorem scalar (c : k) : HasDeterminant univ (fun x : k => c * x) (1 - c • X : k[X]) := by
  refine ⟨1, fun _ => 1, .of fun _ _ => c, by simp, by simp, by simp, ?_⟩
  simp [charpolyRev, smul_eq_C_mul]

theorem smul (h : HasDeterminant W F Q) (c : k) :
    HasDeterminant W (fun x => c • F x) (Q.comp (c • X)) := by
  obtain ⟨N, b, M, hb, hW, hM, rfl⟩ := h
  refine ⟨N, b, c • M, hb, hW, fun j => by simp [hM, Finset.smul_sum, mul_smul], ?_⟩
  rw [charpolyRev, charpolyRev, comp_eq_aeval, AlgHom.map_det]
  refine congrArg det (Matrix.ext fun i j => ?_)
  by_cases h : i = j <;> simp [h, smul_eq_C_mul] <;> ring

theorem exists_ker_image (h : HasDeterminant W F Q) (hF : IsLinearMap k F) (hF' : IsLinearMap k F')
    (hφ : IsLinearMap k φ) (hc : ∀ x ∈ W, φ (F x) = F' (φ x)) :
    ∃ Q₁ Q₂ : k[X], HasDeterminant {x | x ∈ W ∧ φ x = 0} F Q₁ ∧ HasDeterminant (φ '' W) F' Q₂ ∧
      Q = Q₁ * Q₂ := by
  obtain ⟨U, _, rfl⟩ := h.exists_submodule
  have hU := h.mapsTo hF
  obtain ⟨Q₁, h₁⟩ := exists_of_mapsTo (U ⊓ LinearMap.ker (hφ.mk' φ)) hF fun x hx =>
    ⟨hU hx.1, (hc x hx.1).trans ((congrArg F' hx.2).trans hF'.map_zero)⟩
  obtain ⟨Q₂, h₂⟩ := exists_of_mapsTo (U.map (hφ.mk' φ)) hF' <| by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨F x, hU hx, hc x hx⟩
  exact ⟨Q₁, Q₂, h₁, h₂, h.unique (of_ker_of_image U hU hφ hc h₁ h₂) hF⟩

def cycleMatrix {R : Type} [Ring R] {n : ℕ} (hn : 0 < n) (y : R) : Matrix (Fin n) (Fin n) R :=
  .of fun i j => if h : i.1 + 1 < n then if j = ⟨i + 1, h⟩ then 1 else 0
    else if j = ⟨0, hn⟩ then y else 0

theorem det_cycleMatrix {R : Type} [CommRing R] {n : ℕ} (hn : 0 < n) (x y : R) :
    (1 - x • cycleMatrix hn y).det = 1 - x ^ n * y := by
  let A := 1 - x • cycleMatrix hn y
  let c (i : Fin n) : R := if i.1 = 0 then 1 else x ^ (n - i) * y
  have hc (i : Fin n) : ∑ j, c j • A i j = if i.1 = 0 then 1 - x ^ n * y else 0 := by
    have : ∑ j, c j • A i j = c i - x ^ (n - i) * y := by
      by_cases h : i.1 + 1 < n
      · have e : c ⟨i + 1, h⟩ * x = x ^ (n - i) * y := by
          rw [show n - i = n - (i + 1) + 1 by omega]
          simp [c, pow_succ, mul_right_comm]
        simp [A, cycleMatrix, h, mul_sub, one_apply, e]
      · simp [A, cycleMatrix, h, mul_sub, one_apply, show n - i = 1 by omega,
          show c ⟨0, hn⟩ = 1 from rfl]
    rw [this]
    by_cases h : i.1 = 0 <;> simp [c, h]
  have hA {i j : Fin n} (hj : j.1 ≠ 0) (h : j.1 ≤ i.1) : A i j = if i = j then 1 else 0 := by
    simp [A, cycleMatrix, one_apply, Fin.ext_iff, hj, show j.1 ≠ i + 1 by omega]
  have h := det_updateCol_sum A ⟨0, hn⟩ c
  rw [show c ⟨0, hn⟩ = 1 from rfl, one_smul, funext hc] at h
  rw [← h, det_of_isUpperTriangular, Fintype.prod_eq_single ⟨0, hn⟩]
  · simp
  · intro i hi
    simp [hi, hA (Fin.val_ne_of_ne hi) le_rfl]
  · intro i j (hij : j < i)
    by_cases hj : j = ⟨0, hn⟩
    · simp [hj, show i.1 ≠ 0 by omega]
    · simp [hj, hA (Fin.val_ne_of_ne hj) hij.le, hij.ne']

theorem charpolyRev_cycleMatrix [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 0 < n)
    (M : Matrix ι ι k) :
    (Matrix.comp _ _ _ _ k (cycleMatrix hn M)).charpolyRev = M.charpolyRev.comp (X ^ n) := by
  have h := det_det (1 - (C X : k[X][X]) • cycleMatrix hn (X : k[X][X]))
    (aeval (R := k[X]) (M.map C)).toRingHom
  rw [det_cycleMatrix, ← C_pow, ← smul_eq_C_mul] at h
  rw [charpolyRev, charpolyRev, comp_eq_aeval, AlgHom.map_det]
  refine (congrArg det (Matrix.ext ?_)).trans (h.symm.trans (congrArg det (Matrix.ext ?_)))
  · rintro ⟨i, a⟩ ⟨j, b⟩
    have e : aeval (M.map C) (cycleMatrix hn (X : k[X][X]) i j) = (cycleMatrix hn M i j).map C := by
      simp only [cycleMatrix, of_apply]
      split_ifs <;> simp
    by_cases hij : i = j
    · subst hij
      simp [e, ← Algebra.smul_def, one_apply]
    · simp [e, ← Algebra.smul_def, hij]
  · intro a b
    by_cases hab : a = b <;> simp [hab]

theorem pi [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    {W : ∀ i, Set (V i)} {F : ∀ i, V i → V i} {Q : ι → k[X]}
    (h : ∀ i, HasDeterminant (W i) (F i) (Q i)) (hF : ∀ i, IsLinearMap k (F i)) :
    HasDeterminant {x : ∀ i, V i | ∀ i, x i ∈ W i} (fun x i => F i (x i)) (∏ i, Q i) := by
  classical
  choose U _ hU using fun i => (h i).exists_submodule
  obtain rfl : W = fun i => (U i : Set (V i)) := funext hU
  suffices ∀ s : Finset ι, HasDeterminant {x : ∀ i, V i | (∀ i, x i ∈ U i) ∧ ∀ i ∉ s, x i = 0}
      (fun x i => F i (x i)) (∏ i ∈ s, Q i) by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    convert zero (k := k) fun (x : ∀ i, V i) i => F i (x i)
    ext x
    simp +contextual [funext_iff]
  | insert a s ha ih =>
    let T := Submodule.pi univ U ⊓ Submodule.pi {i | i ∉ insert a s} fun _ => ⊥
    have hT x : x ∈ T ↔ (∀ i, x i ∈ U i) ∧ ∀ i ∉ insert a s, x i = 0 := by simp [T]
    rw [Finset.prod_insert ha, mul_comm]
    simp only [← hT]
    refine of_ker_of_image (φ := fun x => x a) (F' := F a) T (fun x hx => ?_)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ => rfl) ?_ ?_
    · obtain ⟨h₁, h₂⟩ := (hT x).1 hx
      exact (hT _).2 ⟨fun i => (h i).mapsTo (hF i) (h₁ i),
        fun i hi => (congrArg (F i) (h₂ i hi)).trans (hF i).map_zero⟩
    · have e x : x ∈ T ∧ x a = 0 ↔ (∀ i, x i ∈ U i) ∧ ∀ i ∉ s, x i = 0 := by
        rw [hT, and_assoc]
        refine and_congr_right' ⟨fun h i hi => ?_, fun h => ⟨by simp +contextual [h], h a ha⟩⟩
        rcases eq_or_ne i a with rfl | hia
        exacts [h.2, h.1 i (by simp [hi, hia])]
      simpa only [e] using ih
    · convert h a
      refine Subset.antisymm (image_subset_iff.2 fun x hx => ((hT x).1 hx).1 a) fun y hy =>
        ⟨Pi.single a y, (hT _).2 ⟨fun i => ?_, by simp +contextual⟩, by simp⟩
      rcases eq_or_ne i a with rfl | hia
      · simpa using hy
      · simp [hia]

theorem cycle (h : HasDeterminant W F Q) (hF : IsLinearMap k F) {n : ℕ} (hn : 0 < n) :
    HasDeterminant {x : Fin n → V | ∀ j, x j ∈ W}
      (fun x j => if h : j.1 + 1 < n then x ⟨j + 1, h⟩ else F (x ⟨0, hn⟩))
      (Q.comp (X ^ n)) := by
  obtain ⟨N, M, ψ, hi, rfl, hψ, rfl⟩ := h.exists_coordinates hF
  rw [← charpolyRev_cycleMatrix hn]
  refine (mulVec _).map (φ := fun x j => ψ fun a => x (j, a))
    ⟨fun _ _ => funext fun _ => ψ.map_add _ _, fun _ _ => funext fun _ => ψ.map_smul _ _⟩
    ⟨fun _ _ _ => mem_range_self _,
      fun x _ y _ e => funext fun s => congrFun (hi (congrFun e s.1)) s.2,
      fun x (hx : ∀ j, ∃ y, ψ y = x j) => ?_⟩ fun x _ => funext fun j => ?_
  · choose y hy using hx
    exact ⟨uncurry y, trivial, funext hy⟩
  · have e : (fun a => (Matrix.comp _ _ _ _ k (cycleMatrix hn M) *ᵥ x) (j, a)) =
        ∑ i, cycleMatrix hn M j i *ᵥ fun a => x (i, a) := by
      ext a
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [e]
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨j + 1, h⟩] <;> simp +contextual [cycleMatrix, h]
    · rw [Fintype.sum_eq_single ⟨0, hn⟩] <;> simp +contextual [cycleMatrix, h, hψ]

theorem cycles [Fintype ι] {W : ι → Set V} {F : ι → V → V} {Q : ι → k[X]}
    (h : ∀ i, HasDeterminant (W i) (F i) (Q i)) (hF : ∀ i, IsLinearMap k (F i)) {f : ι → ℕ}
    (hf : ∀ i, 0 < f i) :
    HasDeterminant {x : (Σ i, Fin (f i)) → V | ∀ s, x s ∈ W s.1}
      (fun x s => if h : s.2.1 + 1 < f s.1 then x ⟨s.1, s.2 + 1, h⟩ else F s.1 (x ⟨s.1, 0, hf s.1⟩))
      (∏ i, (Q i).comp (X ^ f i)) := by
  refine (pi (fun i => (h i).cycle (hF i) (hf i)) fun i => ?_).map (φ := fun x s => x s.1 s.2)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ ⟨fun x hx s => hx s.1 s.2,
      fun x _ y _ e => funext₂ fun i j => congrFun e ⟨i, j⟩,
      fun x hx => ⟨fun i j => x ⟨i, j⟩, fun i j => hx ⟨i, j⟩, rfl⟩⟩ fun _ _ => rfl
  constructor <;> intros <;> ext j <;> by_cases h : j.1 + 1 < f i <;>
    simp [h, (hF i).map_add, (hF i).map_smul]

theorem perm_of_cycles {S : Type} [Fintype ι] (σ : S → S) (f : ι → ℕ) (t : ι → S)
    (hf : ∀ i, 0 < f i) (ht : ∀ i, σ^[f i] (t i) = t i)
    (hb : Bijective fun s : Σ i, Fin (f i) => σ^[s.2] (t s.1)) :
    HasDeterminant univ (fun (u : S → k) s => u (σ s)) (∏ i, (1 - X ^ f i) : k[X]) := by
  have h := cycles (fun _ : ι => scalar (1 : k)) (fun _ => (LinearMap.mulLeft k 1).isLinear) hf
  simp only [mem_univ, implies_true, one_smul, sub_comp, one_comp, X_comp, one_mul] at h
  refine h.comap (φ := fun (u : S → k) s => u (σ^[s.2] (t s.1))) ⊤ (mapsTo_univ _ _)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hb.comp_right.bijOn_univ fun u _ => funext fun s => ?_
  rw [← iterate_succ_apply' σ]
  split_ifs with hs
  · rfl
  · rw [show s.2.1.succ = f s.1 by omega, ht]
    rfl

theorem perm {S : Type} [Finite S] (σ : S → S) (hσ : Injective σ) :
    HasDeterminant univ (fun (u : S → k) s => u (σ s))
      (∏ᶠ O ∈ range fun s => range fun i : ℕ => σ^[i] s, (1 - X ^ O.ncard) : k[X]) := by
  classical
  let orbit (s : S) := range fun i : ℕ => σ^[i] s
  have hp s : 0 < minimalPeriod σ s := minimalPeriod_pos_of_mem_periodicPts (hσ.mem_periodicPts s)
  have ho s : orbit s = (σ^[·] s) '' Iio (minimalPeriod σ s) := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨i, rfl⟩
    exact ⟨i % minimalPeriod σ s, Nat.mod_lt i (hp s), iterate_mod_minimalPeriod_eq⟩
  have hi s i : orbit (σ^[i] s) = orbit s := Set.ext fun x => by
    simp only [orbit, mem_range, ← mem_periodicOrbit_iff (hσ.mem_periodicPts _),
      periodicOrbit_apply_iterate_eq (hσ.mem_periodicPts s)]
  have := Fintype.ofFinite (range orbit)
  choose t ht using fun O : range orbit => mem_range.1 O.2
  have hn (O : range orbit) : O.1.ncard = minimalPeriod σ (t O) := by
    rw [← ht, ho, iterate_injOn_Iio_minimalPeriod.ncard_image, ncard_Iio_nat]
  rw [← finprod_set_coe_eq_finprod_mem (range orbit), finprod_eq_prod_of_fintype]
  simp only [hn]
  refine perm_of_cycles σ _ t (fun _ => hp _) (fun _ => iterate_minimalPeriod) ⟨?_, fun s => ?_⟩
  · rintro ⟨O, i⟩ ⟨O', j⟩ e
    obtain rfl : O = O' := Subtype.ext (by simpa only [hi, ht] using congrArg orbit e)
    rw [Fin.ext (iterate_injOn_Iio_minimalPeriod i.2 j.2 e)]
  · obtain ⟨i, hi, e⟩ := (ho _).le ((ht ⟨_, s, rfl⟩).ge ⟨0, rfl⟩)
    exact ⟨⟨_, i, hi⟩, e⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.HasDeterminant
