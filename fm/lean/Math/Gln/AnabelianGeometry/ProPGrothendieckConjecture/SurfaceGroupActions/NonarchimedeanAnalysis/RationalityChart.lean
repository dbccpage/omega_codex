import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ResidueClassEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Limits

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
open scoped Pointwise IntermediateField
section
variable {C X G n : Type} [NormedField C] [Group G] [MulAction G X] [Fintype n] {H H' : Subgroup G} {J : X → Submodule C (n → C)}
theorem isStableMatrixKernel_mono {Y Y' : Set X} {A A' : Set (X → C)} (h : IsStableMatrixKernel H J Y A) (l : H' ≤ H) (y : Y' ⊆ Y) (a : A ⊆ A') : IsStableMatrixKernel H' J Y' A' := by
  obtain ⟨m, N, δ, p, b, q, r⟩ := h
  exact ⟨m, N, δ, p, fun i j => isNormBoundedOn_mono (b i j) y, fun x o => ⟨(q x (y o)).1, fun s u => (q x (y o)).2.1 s (l u), (q x (y o)).2.2⟩, lim_mono r y a⟩
theorem submodule_le_at_smul_of_mem {Y : Set X} {A : Set (X → C)} (h : IsStableMatrixKernel H J Y A) {x : X} {s : G} (u : s ∈ H) (o : x ∈ Y) (o' : s • x ∈ Y) : J x ≤ J (s • x) := by
  obtain ⟨m, N, δ, p, b, q, r⟩ := h
  intro v hv
  obtain ⟨c, e⟩ := (q x o).2.1 s u
  rw [(q _ o').2.2, e, Matrix.smul_mulVec, ((q x o).2.2 v).1 hv, smul_zero]
def ratSum (n : Type) (d : ℕ) (b : C) : (n × Fin d → C) →ₗ[C] (n → C) where
  toFun v i := ∑ j : Fin d, b ^ (j : ℕ) * v (i, j)
  map_add' v w := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by ext i; simp [Finset.mul_sum, mul_left_comm]
def fibrewiseSumSubmodule (d : ℕ) (O : Set X) (t β : X → C) (J : X → Submodule C (n → C)) (τ : C) : Submodule C (n × Fin d → C) :=
  ⨅ x ∈ O, ⨅ _ : t x = τ, (J x).comap (ratSum n d (β x))
omit [Fintype n] in
theorem rat_memJ {d : ℕ} {O : Set X} {t β : X → C} {τ : C} {v} :
    v ∈ fibrewiseSumSubmodule d O t β J τ ↔ ∀ x ∈ O, t x = τ → (fun i => ∑ j : Fin d, β x ^ (j : ℕ) * v (i, j)) ∈ J x := by
  simp only [fibrewiseSumSubmodule, Submodule.mem_iInf, Submodule.mem_comap]; rfl
omit [Fintype n] in
theorem rat_fib [H.FiniteIndex] {O : Set X} {t β : X → C} (hs : ∀ x ∈ O, ∀ s : G, s • x ∈ O) (hf : ∀ x ∈ O, ∀ y ∈ O, t y = t x → ∃ s : G, y = s • x)
    (hb : ∀ x ∈ O, ∀ s : G, β (s • x) = β x ↔ s ∈ H) {x : X} (o : x ∈ O) (hj : ∀ s ∈ H, J x ≤ J (s • x)) :
    J x = (fibrewiseSumSubmodule H.index O t β J (t x)).map (ratSum n H.index (β x)) := by
  refine le_antisymm (fun u hu => ?_) ?_
  swap
  · rintro _ ⟨v, hv, rfl⟩; exact rat_memJ.1 hv x o rfl
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let T : Finset C := Finset.univ.image fun q : G ⧸ H => β (q.out⁻¹ • x)
  have mT : ∀ s : G, β (s • x) ∈ T := fun s => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H s⁻¹
    refine Finset.mem_image.2 ⟨(s⁻¹ : G), Finset.mem_univ _, ?_⟩
    rw [e, mul_inv_rev, inv_inv, mul_smul]
    exact (hb _ (hs x o s) _).2 (H.inv_mem h.2)
  have m1 : β x ∈ T := by simpa using mT 1
  have cT : T.card ≤ H.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]; exact Finset.card_image_le
  let L := Lagrange.basis T id (β x)
  have dL : L.natDegree < H.index := by
    have := Lagrange.natDegree_basis (v := id) (Set.injOn_id _) m1
    have := Finset.card_pos.2 ⟨_, m1⟩
    simp only [L]; omega
  have ev : ∀ b : C, (fun i => ∑ j : Fin H.index, b ^ (j : ℕ) * (L.coeff j * u i)) = L.eval b • u := fun b => by
    ext i
    rw [eval_eq_sum_range' dL, ← Fin.sum_univ_eq_sum_range fun j => L.coeff j * b ^ j, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun q => L.coeff q.2 * u q.1, rat_memJ.2 fun y oy e => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := hf x o y oy e
    rw [ev]
    by_cases q : β (s • x) = β x
    · exact Submodule.smul_mem _ _ (hj s ((hb x o s).1 q) hu)
    · have := Lagrange.eval_basis_of_ne (v := id) (Ne.symm q) (mT s)
      rw [show L.eval (β (s • x)) = 0 from this, zero_smul]; exact zero_mem _
  · have := Lagrange.eval_basis_self (v := id) (Set.injOn_id _) m1
    refine (ev _).trans ?_
    rw [show L.eval (β x) = 1 from this, one_smul]
end
section
variable {k Ω C : Type} [Field k] [Field Ω] [Algebra k Ω] [NormedField C] {ι : k →+* C} {V : ValuationSubring Ω}
theorem placeValue_mul_of_residue_hom (h : ∃ φ : V →+* k, ∀ x : V, V.valuation (x.1 - algebraMap k Ω (φ x)) < 1 ∧ vl ι x.1 V = ι (φ x)) {f g : Ω} (a : f ∈ V) (b : g ∈ V) :
    vl ι (f * g) V = vl ι f V * vl ι g V := by
  obtain ⟨φ, h⟩ := h
  rw [(h ⟨f, a⟩).2, (h ⟨g, b⟩).2, ← map_mul, ← map_mul]; exact (h (⟨f, a⟩ * ⟨g, b⟩)).2
theorem placeValue_pow_of_residue_hom (h : ∃ φ : V →+* k, ∀ x : V, V.valuation (x.1 - algebraMap k Ω (φ x)) < 1 ∧ vl ι x.1 V = ι (φ x)) {f : Ω} (a : f ∈ V) (M : ℕ) :
    vl ι (f ^ M) V = vl ι f V ^ M := by
  obtain ⟨φ, h⟩ := h
  rw [(h ⟨f, a⟩).2, ← map_pow, ← map_pow]; exact (h (⟨f, a⟩ ^ M)).2
theorem inv_mem_and_placeValue_inv (h : ∃ φ : V →+* k, ∀ x : V, V.valuation (x.1 - algebraMap k Ω (φ x)) < 1 ∧ vl ι x.1 V = ι (φ x))
    (g : ∀ (x : Ω) (c : k), V.valuation (x - algebraMap k Ω c) < 1 → x ∈ V ∧ vl ι x V = ι c) {f : Ω} (a : f ∈ V) (z : vl ι f V ≠ 0) :
    f⁻¹ ∈ V ∧ vl ι f⁻¹ V = (vl ι f V)⁻¹ := by
  have l : 1 ≤ V.valuation f := not_lt.1 fun o => z (by simpa using (g f 0 (by simpa using o)).2)
  have f0 : f ≠ 0 := by rintro rfl; simp at l
  have b : f⁻¹ ∈ V := by rw [← V.valuation_le_one_iff, map_inv₀]; exact inv_le_one_of_one_le₀ l
  refine ⟨b, eq_inv_of_mul_eq_one_right ?_⟩
  rw [← placeValue_mul_of_residue_hom h a b, mul_inv_cancel₀ f0]
  simpa using (g 1 1 (by simp)).2
theorem valuation_function_set_mono {Y Y' : Set (ValuationSubring Ω)} (l : Y' ⊆ Y) : Rb ι Y ⊆ Rb ι Y' := by
  rintro _ ⟨f, rfl, a, b⟩; exact ⟨f, rfl, fun V m => a V (l m), isNormBoundedOn_mono b l⟩
end
theorem rat_chart (hP : ValuesAtPlaces) (hC : LimitPlacesConjugate) (hT : SumsOverFibre) (p : ℕ) [Fact p.Prime] {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [CharZero C] [IsAlgClosed C]
    (hp : ‖(p : C)‖ = (p : ℝ)⁻¹) {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {ι : k →+* C} (t : Ω) [IsAlgClosed Ω] {K : IntermediateField k Ω} (e : k⟮t⟯ = K)
    [Algebra.IsAlgebraic K Ω] (B : Finset C) (hι : DenseRange ι) (ht : Transcendental k t) (z : (0 : C) ∈ B) {O : Set (ValuationSubring Ω)} (eO : PlacesOffFiniteSet ι t B = O)
    {n : Type} [Fintype n] (J : ValuationSubring Ω → Submodule C (n → C)) (H : Subgroup (Ω ≃ₐ[K] Ω)) [H.FiniteIndex] (β : Ω) (M : ℕ) {Y : Set C} (hY : IsClosedDiscsLessOpenDiscs Y)
    (hb : ∀ V ∈ O, β ∈ V ∧ ∀ s : Ω ≃ₐ[K] Ω, vl ι β (s • V) = vl ι β V ↔ s ∈ H) (bd : IsNormBoundedOn (fun V => vl ι t V ^ M * vl ι β V) (O ∩ vl ι t ⁻¹' Y))
    (pj : IsStableMatrixKernel H J (O ∩ vl ι t ⁻¹' Y) (Rb ι (O ∩ vl ι t ⁻¹' Y))) :
    Cov (fun W => IsKernelOfAnalyticMatrix (fibrewiseSumSubmodule H.index O (vl ι t) (vl ι β) J) (W ∩ vl ι t '' O)) Y := by
  subst e eO
  obtain ⟨P1, P2, -, P4, P5, P6⟩ := hP p C hp k Ω ι t B hι ht
  have bt : IsNormBoundedOn (vl ι t) (PlacesOffFiniteSet ι t B ∩ vl ι t ⁻¹' Y) := by
    obtain ⟨N, h⟩ := exists_norm_le_of_isClosedDiscsLessOpenDiscs hY; exact ⟨N, fun V m => h _ m.2⟩
  refine hT p C hp _ _ n H _ (vl ι t) (vl ι β) (fun V => vl ι t V ^ M) Y _ J _ P6 hY (fun x o y => ⟨fun h => P5 x o y h.1 h.2, ?_⟩)
    (fun x o s => ⟨pow_ne_zero _ fun q => o.2.2 (q ▸ z), by simp only [(P4 s x).2.2.1], fun q => ⟨s, ((hb x o).2 s).1 q, rfl⟩, ?_⟩) ?_ ?_
    (hC p C hp k Ω ι t B hι ht Y hY) pj fun _ _ => rat_memJ
  · rintro ⟨s, rfl⟩; exact ⟨(P4 s x).2.1 o, (P4 s x).2.2.1⟩
  · rintro ⟨h, m, q⟩; rw [q]; exact ((hb x o).2 h).2 m
  · rintro _ ⟨f, rfl, a, ⟨N, b⟩⟩
    have st : ∀ (s : Ω ≃ₐ[k⟮t⟯] Ω), ∀ V ∈ PlacesOffFiniteSet ι t B ∩ vl ι t ⁻¹' Y, s • V ∈ PlacesOffFiniteSet ι t B ∩ vl ι t ⁻¹' Y := fun s V m =>
      ⟨(P4 s V).2.1 m.1, by rw [Set.mem_preimage, (P4 s V).2.2.1]; exact m.2⟩
    exact ⟨⟨N, b⟩, fun s => ⟨s⁻¹ f, funext fun V => ((P4 s V).2.2.2 f).2, fun V m => ((P4 s V).2.2.2 f).1.1 (a _ (st s V m)), N, fun V m => b _ (st s V m)⟩⟩
  · have e1 : ∀ V ∈ PlacesOffFiniteSet ι t B, vl ι (t ^ M) V = vl ι t V ^ M := fun V o => placeValue_pow_of_residue_hom (P1 V o.1) o.2.1 M
    have e2 : ∀ V ∈ PlacesOffFiniteSet ι t B, vl ι (t ^ M * β) V = vl ι t V ^ M * vl ι β V := fun V o => by
      rw [placeValue_mul_of_residue_hom (P1 V o.1) (pow_mem o.2.1 M) (hb V o).1, e1 V o]
    exact ⟨_, ⟨t ^ M, rfl, fun V m => pow_mem m.1.2.1 M, isNormBoundedOn_congr (isNormBoundedOn_pow bt M) fun V m => (e1 V m.1).symm⟩,
      _, ⟨t ^ M * β, rfl, fun V m => mul_mem (pow_mem m.1.2.1 M) (hb V m.1).1, isNormBoundedOn_congr bd fun V m => (e2 V m.1).symm⟩, fun V o => ⟨e1 V o, e2 V o⟩⟩
end ProPGrothendieck.SurfaceActionLimitTower.A
