import Gln.AnabelianGeometry.Foundations.LocalFields.SlopeDecomposition.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
variable {K : Type} [NontriviallyNormedField K] {si : K ≃+* K}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace K V]

theorem iterate_smul_of_semilinear (φ : V →+ V) (hφ : ∀ (c : K) v, φ (c • v) = si c • φ v) (n : ℕ) (c : K) (v : V) :
    φ^[n] (c • v) = si^[n] c • φ^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, hφ]

private theorem tw0 (hs : ∀ x, ‖si x‖ = ‖x‖) (c : K) (z : ℕ → V) (hz : Tendsto z atTop (nhds 0)) :
    Tendsto (fun n => si^[n] c • z n) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hz ⊢
  simp only [norm_smul, norm_iterate_eq hs]
  simpa using hz.const_mul ‖c‖

theorem exists_linearForms_tendsto_iterate_iff [CompleteSpace K] (hs : ∀ x, ‖si x‖ = ‖x‖) (φ : V →+ V)
    (hφ : ∀ (c : K) v, φ (c • v) = si c • φ v)
    {ι : Type} [Fintype ι] (t : ℕ → (ι → K) →+ V) (ht : ∀ n (c : K) w, t n (c • w) = si^[n] c • t n w) (C : ℝ)
    (H : ∀ m, ∃ (w : ι → K) (z : ℕ → V), ‖w‖ ≤ C * ‖m‖ ∧ Tendsto z atTop (nhds 0) ∧ z 0 = m - t 0 w ∧
      ∀ n, z (n + 1) = φ (z n) - t (n + 1) w) :
    ∃ (D : ℕ) (l : Fin D → V →L[K] K) (v : Fin D → V) (G : GL (Fin D) K),
      (∀ i j, l i (v j) = if i = j then 1 else 0) ∧ (∀ i m, l i (φ m) = ∑ j, G.val i j * si (l j m)) ∧
      ∀ m, Tendsto (fun n => φ^[n] m) atTop (nhds 0) ↔ ∀ i, l i m = 0 := by
  let P : Submodule K V :=
    { carrier := {m | Tendsto (fun n => φ^[n] m) atTop (nhds 0)}
      add_mem' := fun {a b} ha hb => by
        simpa [iterate_map_add] using Tendsto.add ha hb
      zero_mem' := by simp [iterate_map_zero]
      smul_mem' := fun c m hm => by
        simpa [iterate_smul_of_semilinear φ hφ] using tw0 hs c _ hm }
  have hP : ∀ m, φ m ∈ P ↔ m ∈ P := fun m =>
    tendsto_add_atTop_iff_nat (f := fun n => φ^[n] m) 1
  let Γ : Submodule K (V × (ι → K)) :=
    { carrier := {p | ∃ z : ℕ → V, Tendsto z atTop (nhds 0) ∧ z 0 = p.1 - t 0 p.2 ∧
        ∀ n, z (n + 1) = φ (z n) - t (n + 1) p.2}
      add_mem' := by
        rintro a b ⟨y, y1, y2, y3⟩ ⟨z, z1, z2, z3⟩
        refine ⟨fun n => y n + z n, by simpa using y1.add z1, ?_, fun n => ?_⟩
        · simp only [y2, z2, Prod.fst_add, Prod.snd_add, map_add]; abel
        · simp only [y3, z3, Prod.snd_add, map_add]; abel
      zero_mem' := ⟨fun _ => 0, tendsto_const_nhds, by simp, by simp⟩
      smul_mem' := by
        rintro c a ⟨z, z1, z2, z3⟩
        refine ⟨fun n => si^[n] c • z n, tw0 hs c z z1, ?_, fun n => ?_⟩
        · simp [z2, ht, smul_sub]
        · simp only [z3, Prod.smul_snd, ht, hφ, smul_sub, Function.iterate_succ_apply'] }
  let f : Γ →ₗ[K] (ι → K) := LinearMap.snd K _ _ ∘ₗ Γ.subtype
  let g : Γ →ₗ[K] V ⧸ P := P.mkQ ∘ₗ LinearMap.fst K _ _ ∘ₗ Γ.subtype
  have hk : LinearMap.ker f ≤ LinearMap.ker g := by
    rintro ⟨⟨m, w⟩, z, z1, z2, z3⟩ h
    have h : w = 0 := h
    subst h
    have : ∀ n, z n = φ^[n] m := by
      intro n
      induction n with
      | zero => simpa using z2
      | succ n ih => rw [z3, ih, Function.iterate_succ_apply']; simp
    exact (Submodule.Quotient.mk_eq_zero P).2 (z1.congr this)
  obtain ⟨θ, hθ⟩ := LinearMap.exists_extend
    ((LinearMap.ker f).liftQ g hk ∘ₗ f.quotKerEquivRange.symm.toLinearMap)
  have hθ' : ∀ p : Γ, θ (f p) = g p := fun p => by
    have := LinearMap.congr_fun hθ ⟨f p, p, rfl⟩
    exact this.trans (congrArg ((LinearMap.ker f).liftQ g hk) (f.quotKerEquivRange_symm_apply_image p _))
  have H' : ∀ m, ∃ w, ‖w‖ ≤ C * ‖m‖ ∧ θ w = P.mkQ m := fun m => by
    obtain ⟨w, z, h, h'⟩ := H m
    exact ⟨w, h, hθ' ⟨(m, w), z, h'⟩⟩
  have : Module.Finite K (V ⧸ P) := Module.Finite.of_surjective θ fun q => by
    obtain ⟨m, rfl⟩ := P.mkQ_surjective q
    obtain ⟨w, -, h⟩ := H' m
    exact ⟨w, h⟩
  let b := Module.finBasis K (V ⧸ P)
  choose v hv using fun j => P.mkQ_surjective (b j)
  have hl : ∀ i, ∃ l : V →L[K] K, ∀ m, l m = b.repr (P.mkQ m) i := fun i => by
    let u := LinearMap.toContinuousLinearMap (b.coord i ∘ₗ θ)
    refine ⟨(b.coord i ∘ₗ P.mkQ).mkContinuous (‖u‖ * C) fun m => ?_, fun _ => rfl⟩
    obtain ⟨w, h, h'⟩ := H' m
    rw [LinearMap.comp_apply, ← h', mul_assoc]
    exact (u.le_opNorm w).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  choose l hl using hl
  have h1 : ∀ i j, l i (v j) = if i = j then 1 else 0 := fun i j => by
    rw [hl, hv, b.repr_self, Finsupp.single_apply]; simp only [eq_comm]
  have h2 : ∀ m, m ∈ P ↔ ∀ i, l i m = 0 := fun m => by
    rw [← Submodule.Quotient.mk_eq_zero, ← b.forall_coord_eq_zero_iff]
    simp only [hl]; rfl
  have h3 : ∀ (x : _ → K) i, l i (∑ j, x j • v j) = x i := fun x i => by
    simp [map_sum, h1]
  let G : Matrix _ _ K := Matrix.of fun i j => l i (φ (v j))
  have h4 : ∀ i m, l i (φ m) = ∑ j, G i j * si (l j m) := fun i m => by
    have : m - ∑ j, l j m • v j ∈ P := (h2 _).2 fun k => by rw [map_sub, h3, sub_self]
    have := (h2 _).1 ((hP _).2 this) i
    rw [map_sub, map_sub, sub_eq_zero] at this
    rw [this]
    simp [map_sum, hφ, G, mul_comm]
  have hG : IsUnit G := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero G.mulVecLin).2 fun x hx => funext fun j => ?_
    have := (h2 _).1 ((hP (∑ j, si.symm (x j) • v j)).1 ((h2 _).2 fun i => by
      rw [h4]
      simp only [h3, RingEquiv.apply_symm_apply]
      exact congrFun hx i)) j
    rw [h3] at this
    simpa using this
  exact ⟨_, l, v, hG.unit, h1, h4, h2⟩

end PadicSections.G.FunctionFieldLanglands.SlopeDecomposition
