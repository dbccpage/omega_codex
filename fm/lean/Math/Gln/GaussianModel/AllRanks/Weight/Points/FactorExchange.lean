import Gln.GaussianModel.AllRanks.Weight.Points.ValuesFromPoints
import Gln.GaussianModel.AllRanks.Weight.Points.Basic
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Subfield.Main
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Chain.Union

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology

variable {E L M : Type} [VField E] [VField L] [VField M] {G : Maass.HaarGroup} {F : FunField (lin E) G} (φ : E →ᵥ L)

abbrev swapsFor (A : Set E) : Set (𝔖 × QuaternionForms.Const E) := swapsOf (QuaternionForms.Const.incl E).toNHom A

theorem FunField.exists_steady (B : F.K.Sub Unit) : ∃ A : Set E, A.Countable ∧ ∀ p ∈ swapsFor A, imageBy F.emb (p.2 : E) B ≤ p.1 • B := by
  obtain ⟨g, t⟩ := Maass.exists_tendsto_far (G := G) F.var.base
  let z n : F.VPoint E := FunField.rational (F.var.val (g n • F.var.base)) (F.var.fixes _) fun _ _ _ => F.var.const_val (F.var.rational_base.smul _)
  have k n (B : F.K.Sub Unit) : F.emb ((z n).pt B) = F.var.val (g n • F.var.base) B := FunField.emb_rational ..
  choose a e using fun n => ran_surjective ((z n).pt B)
  refine ⟨range a, countable_range a, fun p ⟨u, h⟩ => excess_eq_zero₂.1 <|
    tendsto_nhds_unique ((F.var.tendsto_excess_value (F.field _) (F.field _)).comp t) (tendsto_const_nhds.congr fun n => .symm ?_)⟩
  replace u := Const.isUnit_coe.2 u
  have : ran (p.2 * a n) = (z n).pt (p.1 • B) := by
    rw [FunField.VPoint.pt_smul, ← e, smul_ran]; exact (congrArg ran (h _ ⟨n, rfl⟩)).trans (ran_mul_unit _ u)
  have := eq_of_le_of_rk_le (this.ge.trans ((z n).ran_mul_le (c := (p.2 : E)) le_rfl (e n).le)) (by simp only [Spec.rk_eq, rk_imageBy _ u, FunField.rk_smul, le_rfl])
  rw [Function.comp_apply, ← k, ← k, this, excess_eq_zero₂]

def served : Subring L where
  carrier := {x | ∃ A : Set E, A.Countable ∧ ∀ p ∈ swapsFor A, φ p.2 * x = p.1 • x * φ p.2}
  zero_mem' := ⟨∅, by simp⟩
  one_mem' := ⟨∅, by simp⟩
  neg_mem' := by simp
  add_mem' := fun ⟨_, c, h⟩ ⟨_, d, k⟩ => ⟨_, c.union d, fun p m => by
    rw [mul_add, h p (Valued.Generic.swapsOf_anti le_sup_left m), k p (Valued.Generic.swapsOf_anti le_sup_right m), smul_add, add_mul]⟩
  mul_mem' := fun ⟨_, c, h⟩ ⟨_, d, k⟩ => ⟨_, c.union d, fun p m => by
    rw [← mul_assoc, h p (Valued.Generic.swapsOf_anti le_sup_left m), mul_assoc, k p (Valued.Generic.swapsOf_anti le_sup_right m), smul_mul', mul_assoc]⟩

theorem map_mem_served (a : E) : φ a ∈ served φ := ⟨{a}, by simp, fun p m => by simpa using congrArg φ (m.2 a rfl)⟩

variable {φ} {x : L}

theorem served_seq {x : ℕ → L} (h : ∀ n, x n ∈ served φ) : ∃ A : Set E, A.Countable ∧ ∀ p ∈ swapsFor A, ∀ n, φ p.2 * x n = p.1 • x n * φ p.2 := by
  choose A c h using h
  exact ⟨_, countable_iUnion c, fun p m n => h n p (Valued.Generic.swapsOf_anti (subset_iUnion A n) m)⟩

theorem isClosed_served : IsClosed (served φ : Set L) := IsSeqClosed.isClosed fun _ _ h t => (served_seq h).imp fun _ h =>
  ⟨h.1, fun p m => (isClosed_eq (f := (φ p.2 * ·)) (g := (p.1 • · * φ p.2)) (by fun_prop) (by fun_prop)).mem_of_tendsto t (.of_forall (h.2 p m))⟩

theorem smul_mem_served (g : 𝔖) : x ∈ served φ → g • x ∈ served φ := fun ⟨A, c, h⟩ => ⟨_, c.image (g • ·), fun p m => by
  simpa [mul_smul] using congrArg (g • ·) <| h (g⁻¹ * p.1 * g, g⁻¹ • p.2) ⟨m.1.map (MulSemiringAction.toRingHom 𝔖 _ g⁻¹), fun a i => by
    simpa [mul_smul] using congrArg (g⁻¹ • ·) (m.2 _ ⟨a, i, rfl⟩)⟩⟩

theorem inverse_mem_served (h : x ∈ served φ) : Ring.inverse x ∈ served φ := h.imp fun _ h => ⟨h.1, fun p m =>
  inverse_mem_swapHull (c := φ.toNHom.comp (QuaternionForms.Const.incl E).toNHom) (subset_swapHull (mem_singleton x)) p ⟨m.1, by simpa using h.2 p m⟩⟩

theorem served_comp (ψ : L →ᵥ M) (h : x ∈ served φ) : ψ x ∈ served (ψ.comp φ) := h.imp fun _ h => ⟨h.1, fun p m => by simpa using congrArg ψ (h.2 p m)⟩

structure ConstantPreservingExtension (E : Type) [VField E] where
  L : Type
  [field : VField L]
  hom : E →ᵥ L
  mem (x : L) : x ∈ served hom

attribute [instance] ConstantPreservingExtension.field

theorem exists_vExt (S : Subring L) (closed : IsClosed (S : Set L)) (copy : ∀ g : 𝔖, ∀ a ∈ S, g • a ∈ S) (inverse : ∀ a ∈ S, Ring.inverse a ∈ S)
    (mem : ∀ a, φ a ∈ S) (le : S ≤ served φ) : ∃ (K : ConstantPreservingExtension E) (ψ : K.L →ᵥ L), range ψ = S ∧ ∀ a, ψ (K.hom a) = φ a := by
  obtain ⟨K, _, ψ, r, -⟩ := exists_valuedSubfield (φ.int.comp (𝒪.ofConst E)) S closed copy inverse (fun _ => mem _)
    (fun g T x c f m => by
      obtain ⟨A, n, h⟩ := served_seq fun n => le (m n)
      obtain ⟨a, s⟩ := countable_iff_exists_subset_range.1 n
      obtain ⟨θ, u, l, e⟩ := CField.serves E g T a c f
      exact ⟨θ, u, l, h (g, θ) ⟨u, fun _ i => let ⟨n, q⟩ := s i; q ▸ e n⟩⟩)
    fun ε p => let ⟨a, w⟩ := exists_within E (half_lt_self p); ⟨_, mem a, _, half_pos p, φ.within_map.2 w⟩
  obtain ⟨χ, e⟩ := Limit.Chain.exists_through ψ φ fun a => r ▸ mem a
  exact ⟨⟨K, χ, fun x => (le (r.le (mem_range_self x))).imp fun _ h => ⟨h.1, fun p m => ψ.toOpHom.injective (by simpa [e] using h.2 p m)⟩⟩, ψ, r, e⟩

variable (φ) in
theorem exists_served : ∃ (K : ConstantPreservingExtension E) (ψ : K.L →ᵥ L), range ψ = served φ ∧ ∀ a, ψ (K.hom a) = φ a :=
  exists_vExt _ isClosed_served (fun g _ => smul_mem_served g) (fun _ => inverse_mem_served) (map_mem_served φ) le_rfl

private theorem swap_of_basis {g : 𝔖} {u c f t h θ d : L} (l : u = c * (f * u)) (q : f * (u * t) = h) (i : θ * u = g • u * d) (a : θ * f = g • f * θ)
    (b : θ * h = g • h * θ) : θ * (u * t) = g • (u * t) * θ := calc
  _ = g • (c * (f * u)) * d * t := by rw [← l, ← i, mul_assoc]
  _ = g • c * (g • f * (θ * u) * t) := by simp only [i, smul_mul', mul_assoc]
  _ = g • c * (θ * h) := by rw [← q, ← mul_assoc θ, a]; simp only [mul_assoc]
  _ = g • (c * (f * u) * t) * θ := by rw [b, ← q]; simp only [smul_mul', mul_assoc]
  _ = _ := by rw [← l]

theorem exists_served_ran (φ : E →ᵥ L) {u : L} {A : Set E} (n : A.Countable) (eq : ∀ p ∈ swapsFor A, ran (φ p.2 * u) = ran (p.1 • u)) :
    ∃ w ∈ served φ, ran w = ran u := by
  obtain ⟨h, -, -, -, -, r⟩ := exists_part_int (one_mul (1 : E)) (by simp) (r := ‖u‖) (rk_ran u ▸ rk_nonneg _) (by simpa using Laurent.rank_le_one u)
  obtain ⟨γ, g⟩ := (CField.serves E).exists_generic (n.insert h)
  rw [← φ.rank_map] at r
  have a {A : Set E} {p} (m : p ∈ swapsFor A) {f} (i : f ∈ A) : φ p.2 * φ f = p.1 • φ f * φ p.2 := by
    rw [← map_smul, ← map_mul, ← map_mul]; exact congrArg φ (m.2 f i)
  have k : ‖φ h * φ γ * u‖ = min ‖φ h‖ ‖u‖ := g.rank_mul_of_swaps (φ.toNHom.comp (QuaternionForms.Const.incl E).toNHom) fun p m =>
    ⟨⟨φ p.2, (a m (mem_insert ..)).symm⟩, ran_le_ran.1 (eq p (Valued.Generic.swapsOf_anti (subset_insert ..) m)).ge⟩
  rw [r, min_self] at k
  obtain ⟨c, l⟩ := exists_mul_of_rank k.ge
  obtain ⟨t, q⟩ := mul_dvd_of_rank (a := φ h) (b := φ γ * u) (by rw [← mul_assoc, k, r])
  replace q : φ (h * γ) * (u * t) = φ h := by simpa only [map_mul, mul_assoc] using q.symm
  rw [← map_mul] at l
  generalize h * γ = f at l q
  refine ⟨u * t, ⟨insert f (insert h A), (n.insert h).insert f, fun p m => ?_⟩, eq_of_le_of_rk_le (ran_mul_le ..) ?_⟩
  · obtain ⟨d, i⟩ := ran_le_ran.1 (eq p ⟨m.1, fun f i => m.2 f (.inr (.inr i))⟩).le
    exact swap_of_basis l q i (a m (mem_insert ..)) (a m (.inr (.inl rfl)))
  · rw [rk_ran u, rk_ran (u * t)]; exact (r.symm.trans (congrArg norm q.symm)).trans_le (Laurent.rank_mul_le_right (φ f) (u * t))

namespace FunField.VPoint

variable (y : F.VPoint L)

theorem exists_steady_ran {B : F.K.Sub Unit} {u : L} (e : ran u = y.pt B) :
    ∃ A : Set E, A.Countable ∧ ∀ p ∈ swapsFor A, ran (y.hom p.2 * u) = ran (p.1 • u) := by
  obtain ⟨A, n, s⟩ := exists_steady B
  refine ⟨A, n, fun p m => eq_of_le_of_rk_le ?_ ?_⟩
  · simpa only [pt_smul, ← e, smul_ran] using y.ran_mul_le (s p m) e.le
  · rw [← imageBy_id_ran, rk_imageBy _ ((Const.isUnit_coe.2 m.1).map y.hom), rk_ran, rk_ran, rank_smul]

theorem exists_factor (ψ : M →ᵥ L) (χ : E →ᵥ M) (r : ↑(served y.hom) ⊆ range ψ) (e : ∀ a, ψ (χ a) = y.hom a) :
    ∃ z : F.VPoint M, z.hom = χ ∧ ∀ B : F.K.Sub Unit, F.var.Subbundle₃ B → linEmb ψ.toOpHom (z.pt B) = y.pt B := by
  have (B : F.K.Sub Unit) : ∃ X, linEmb ψ.toOpHom X = y.pt B := by
    obtain ⟨u, q⟩ := ran_surjective (y.pt B)
    obtain ⟨A, n, s⟩ := y.exists_steady_ran q
    obtain ⟨w, m, h⟩ := exists_served_ran y.hom n s
    obtain ⟨w, rfl⟩ := r m
    exact ⟨ran w, by simpa [q] using h⟩
  choose f h using this
  obtain ⟨z, a, b⟩ := F.exists_point_of_values χ.toOpHom f (fun B _ => by simpa using congrArg rk (h B))
    (fun g B _ => (linEmb ψ.toOpHom).eq_iff.1 (by simp [h])) fun c A B a _ _ l m => (linEmb ψ.toOpHom).le_iff.1 <| by
      simpa [h, e] using y.ran_mul_le l (a := ψ a) (by simpa [h] using (linEmb ψ.toOpHom).mono m)
  exact ⟨⟨χ, z, a⟩, rfl, fun B m => b B m ▸ h B⟩

end FunField.VPoint

end Grand
