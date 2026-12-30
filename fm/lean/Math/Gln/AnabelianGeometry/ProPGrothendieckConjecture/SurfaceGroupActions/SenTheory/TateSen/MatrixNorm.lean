import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
def Mx (n A : Type) : Type := Matrix n n A
namespace Mx
variable {n A : Type} [Fintype n] [DecidableEq n] [NormedRing A]
instance : NormedAddCommGroup (Mx n A) := Matrix.normedAddCommGroup
omit [DecidableEq n] in
theorem le_iff (x : Mx n A) {r : ℝ} (h : 0 ≤ r) : ‖x‖ ≤ r ↔ ∀ i j, ‖x i j‖ ≤ r := Matrix.norm_le_iff h
omit [DecidableEq n] in
theorem ent (x : Mx n A) (i j : n) : ‖x i j‖ ≤ ‖x‖ := (le_iff x (norm_nonneg _)).1 le_rfl i j
variable [IsUltrametricDist A]
instance : NormedRing (Mx n A) :=
  { (inferInstance : NormedAddCommGroup (Mx n A)), (Matrix.instRing : Ring (Matrix n n A)) with
    norm_mul_le := fun a b => (le_iff _ (mul_nonneg (norm_nonneg a) (norm_nonneg b))).2 fun i j =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.univ) (f := fun k => a i k * b k j) (mul_nonneg (norm_nonneg a) (norm_nonneg b)) fun k _ =>
        (norm_mul_le _ _).trans (mul_le_mul (ent a i k) (ent b k j) (norm_nonneg _) (norm_nonneg a)) }
instance : IsUltrametricDist (Mx n A) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b =>
  (le_iff _ (le_max_of_le_left (norm_nonneg a))).2 fun i j => (IsUltrametricDist.norm_add_le_max (a i j) (b i j)).trans (max_le_max (ent a i j) (ent b i j))
instance instCompleteSpace [CompleteSpace A] : CompleteSpace (Mx n A) := inferInstanceAs (CompleteSpace (n → n → A))
instance instNormedAlgebra {k : Type} [NormedField k] [NormedAlgebra k A] : NormedAlgebra k (Mx n A) :=
  { (Matrix.instAlgebra : Algebra k (Matrix n n A)) with
    norm_smul_le := fun r a => (le_iff _ (mul_nonneg (norm_nonneg r) (norm_nonneg a))).2 fun i j =>
      (norm_smul_le r (a i j)).trans (mul_le_mul_of_nonneg_left (ent a i j) (norm_nonneg r)) }
variable {G : Type} [Group G] [MulSemiringAction G A]
instance : MulSemiringAction G (Mx n A) where
  smul s x := Matrix.map x (s • ·)
  one_smul x := Matrix.ext fun i j => one_smul G (x i j)
  mul_smul s t x := Matrix.ext fun i j => mul_smul s t (x i j)
  smul_zero s := Matrix.ext fun _ _ => smul_zero s
  smul_add s x y := Matrix.ext fun i j => smul_add s (x i j) (y i j)
  smul_one s := map_one (MulSemiringAction.toRingHom G A s).mapMatrix
  smul_mul s x y := map_mul (MulSemiringAction.toRingHom G A s).mapMatrix x y
theorem smul_def (s : G) (x : Mx n A) : s • x = Matrix.map x (s • ·) := rfl
theorem one_le (h : ‖(1 : A)‖ ≤ 1) : ‖(1 : Mx n A)‖ ≤ 1 := (le_iff _ zero_le_one).2 fun i j => by
  show ‖(1 : Matrix n n A) i j‖ ≤ 1
  rw [Matrix.one_apply]; split_ifs <;> simp [h]
theorem iso (h : ∀ (s : G) (x : A), ‖s • x‖ = ‖x‖) (s : G) (x : Mx n A) : ‖s • x‖ = ‖x‖ :=
  le_antisymm ((le_iff _ (norm_nonneg _)).2 fun i j => (h s (x i j)).trans_le (ent x i j)) ((le_iff _ (norm_nonneg _)).2 fun i j => (h s (x i j)).symm.trans_le (ent (s • x) i j))
theorem sl {H : Subgroup G} {s : G} {c : ℝ} (hc : 0 ≤ c) (h : KernelImageSplittingBound nb s (FixedElements₂ H (Set.univ : Set A)) c) : KernelImageSplittingBound nb s (FixedElements₂ H (Set.univ : Set (Mx n A))) c := by
  have m : ∀ f : Mx n A, f ∈ FixedElements₂ H (Set.univ : Set (Mx n A)) ↔ ∀ i j, f i j ∈ FixedElements₂ H (Set.univ : Set A) := fun f =>
    ⟨fun a i j => ⟨trivial, fun t ht => congrFun (congrFun (a.2 t ht) i) j⟩, fun a => ⟨trivial, fun t ht => Matrix.ext fun i j => (a i j).2 t ht⟩⟩
  refine ⟨fun f hf M hM => ?_, fun y hy e => Matrix.ext fun i j => h.2 _ ((m y).1 hy i j) (congrFun (congrFun e i) j)⟩
  choose a ha y hy h1 h2 h3 h4 using fun i j => h.1 (f i j) ((m f).1 hf i j) M ((ent f i j).trans hM)
  have M0 : 0 ≤ c * M := mul_nonneg hc ((norm_nonneg f).trans hM)
  exact ⟨a, (m a).2 ha, y, (m y).2 hy, Matrix.ext h1, Matrix.ext h2, (le_iff _ M0).2 h3, (le_iff _ M0).2 h4⟩
omit [MulSemiringAction G A] in
theorem cn {𝒩 : Set (Subgroup G)} (hb : Ba 𝒩) {u : G → Mx n A} (h : ∀ i j, IsContinuousAtOne 𝒩 fun s => u s i j) : IsContinuousAtOne 𝒩 u := fun ε hε => by
  choose N hN h2 using fun q : n × n => h q.1 q.2 ε hε
  have : ∀ S : Finset (n × n), ∃ M ∈ 𝒩, ∀ q ∈ S, M ≤ N q := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, hb.1.some_mem, by simp⟩
    | insert q S _ ih =>
      obtain ⟨M, hM, h3⟩ := ih
      obtain ⟨M', hM', h4⟩ := hb.2.2 M hM _ (hN q)
      exact ⟨M', hM', Finset.forall_mem_insert _ _ _ |>.2 ⟨h4.trans inf_le_right, fun r hr => (h4.trans inf_le_left).trans (h3 r hr)⟩⟩
  obtain ⟨M, hM, h3⟩ := this Finset.univ
  exact ⟨M, hM, fun s hs => (le_iff _ hε.le).2 fun i j => h2 (i, j) s (h3 _ (Finset.mem_univ _) hs)⟩
theorem ts {p : ℕ} [Fact p.Prime] {κ : G → ℤ_[p]} {χ k e H 𝒩} (h : TateSenConditions p (⊤ : Subring A) κ χ k e H 𝒩) : TateSenConditions p (⊤ : Subring (Mx n A)) κ χ k e H 𝒩 :=
  { h with
    one := one_le h.one
    iso := iso h.iso
    stb := fun _ _ _ => trivial
    con := fun x => cn h.bas fun i j => h.con (x i j)
    tr := fun N hN => by
      obtain ⟨x, -, ⟨h1, h2⟩, h3⟩ := h.tr N hN
      let f : A →+* Mx n A := Matrix.scalar n
      have e : ∀ s : G, s • f x = f (s • x) := fun s => Matrix.diagonal_map (smul_zero s)
      have := (h.bas.2.1 N hN).2
      refine ⟨f x, trivial, ⟨fun s hs => by rw [e, h1 s hs], ?_⟩, (le_iff _ (by positivity)).2 fun i j => ?_⟩
      · simp only [e]
        rw [← map_finsum f (Set.toFinite _), h2, map_one]
      · show ‖Matrix.diagonal (fun _ => x) i j‖ ≤ _
        rw [Matrix.diagonal_apply]; split_ifs <;> simp [h3]
    s1 := fun t a b => sl (by positivity) (h.s1 t a b)
    s2 := fun t a b => sl (by positivity) (h.s2 t a b) }
end Mx
theorem tx_of_tm : TM → TateSenMatrices := by
  intro tm p _ G A _ _ _ _ _ _ κ χ k e H 𝒩 δ n u hp h d0 hd hu hc hn
  obtain ⟨d, θ, Θ, h1, h2, h3, h4⟩ := tm p hp G (Mx (Fin n) A) (Mx.one_le h.one) (Mx.iso h.iso) κ χ k e H 𝒩 δ u (Mx.ts h) hd hu (Mx.cn h.bas hc) fun s => (Mx.le_iff _ d0).2 (hn s)
  exact ⟨d, θ, Θ, h1, fun i j => ⟨(Mx.ent _ i j).trans h2, (Mx.ent _ i j).trans h3, (Mx.ent _ i j).trans h4⟩⟩
end ProPGrothendieck.SenTheoryCharts
