import Gln.ArtinConjecture.AllFields.GaloisPoints.ZariskiTangent
noncomputable section
namespace ArtinAllFields.Gal.NonSpan
open Module Submodule
variable {k Z X X' : Type} [Field k] [AddCommGroup Z] [Module k Z] [AddCommGroup X] [Module k X] [AddCommGroup X'] [Module k X']
  {V : Submodule k Z} {P Q : Z → Prop} {r s : ℤ}

def Cuts (V : Submodule k Z) (P : Z → Prop) (r : ℤ) : Prop := ∃ W ≤ V, (∀ v ∈ W, P v) ∧ (finrank k V : ℤ) ≤ finrank k W + r

theorem Cuts.mono (h : Cuts V P r) (i : ∀ v ∈ V, P v → Q v) (l : r ≤ s) : Cuts V Q s :=
  let ⟨W, a, b, c⟩ := h; ⟨W, a, fun v m => i v (a m) (b v m), by omega⟩

theorem Cuts.le (h : Cuts V P r) (i : ∀ v ∈ V, P v → v = 0) : (finrank k V : ℤ) ≤ r := by
  obtain ⟨W, a, b, c⟩ := h
  obtain rfl : W = ⊥ := eq_bot_iff.2 fun v m => i v (a m) (b v m)
  simpa using c

variable [FiniteDimensional k V]

theorem Cuts.trans (h : Cuts V P r) (H : ∀ W ≤ V, FiniteDimensional k W → (∀ v ∈ W, P v) → Cuts W Q s) :
    Cuts V (fun v => P v ∧ Q v) (r + s) := by
  obtain ⟨W, a, b, c⟩ := h
  obtain ⟨W', a', b', c'⟩ := H W a (finiteDimensional_of_le a) b
  exact ⟨W', a'.trans a, fun v m => ⟨b v (a' m), b' v m⟩, by omega⟩

theorem Cuts.and (h : Cuts V P r) (h' : Cuts V Q s) : Cuts V (fun v => P v ∧ Q v) (r + s) := by
  obtain ⟨W, a, b, c⟩ := h
  obtain ⟨W', a', b', c'⟩ := h'
  have := finiteDimensional_of_le a
  have := finiteDimensional_of_le a'
  have := finrank_sup_add_finrank_inf_eq W W'
  have := finrank_mono (sup_le a a')
  exact ⟨W ⊓ W', inf_le_left.trans a, fun v m => ⟨b v m.1, b' v m.2⟩, by omega⟩

theorem Cuts.all {I : Type} (J : Finset I) {P : I → Z → Prop} {r : I → ℤ} (h : ∀ i ∈ J, Cuts V (P i) (r i)) :
    Cuts V (fun v => ∀ i ∈ J, P i v) (∑ i ∈ J, r i) := by
  induction J using Finset.cons_induction with
  | empty => exact ⟨V, le_rfl, by simp, by simp⟩
  | cons i J m ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.forall_mem_cons, Finset.sum_cons] using h.1.and (ih h.2)

theorem cuts_sub (f : Z →ₗ[k] X) (U : Submodule k X) [FiniteDimensional k U] (h : ∀ v ∈ V, f v ∈ U) :
    Cuts V (f · = 0) (finrank k U) := by
  refine ⟨(LinearMap.ker (f ∘ₗ V.subtype)).map V.subtype, map_subtype_le _ _, by rintro _ ⟨v, m, rfl⟩; exact m, ?_⟩
  have := (f ∘ₗ V.subtype).finrank_range_add_finrank_ker
  have := finrank_mono (show LinearMap.range (f ∘ₗ V.subtype) ≤ U by rintro _ ⟨v, rfl⟩; exact h v v.2)
  rw [finrank_map_subtype_eq]; omega

variable (V) in
theorem cuts_lin [FiniteDimensional k X] (f : Z →ₗ[k] X) : Cuts V (f · = 0) (finrank k X) := by
  simpa using cuts_sub (V := V) f ⊤ fun _ _ => trivial

variable (V) in
theorem cuts_all [FiniteDimensional k X] {I : Type} (J : Finset I) (f : I → Z →ₗ[k] X) :
    Cuts V (fun v => ∀ i ∈ J, f i v = 0) (J.card * finrank k X) := by
  simpa using Cuts.all J fun i _ => cuts_lin V (f i)

theorem cuts_rel [FiniteDimensional k X] (f : Z →ₗ[k] X) (B : X' →ₗ[k] X →ₗ[k] k) (W : Submodule k X')
    (h : ∀ v ∈ V, ∀ y ∈ W, B y (f v) = 0) (i : ∀ y ∈ W, B y = 0 → y = 0) : Cuts V (f · = 0) (finrank k X - finrank k W) := by
  refine (cuts_sub f (LinearMap.range (B ∘ₗ W.subtype)).dualCoannihilator fun v m => ?_).mono (fun _ _ => id) ?_
  · rw [mem_dualCoannihilator]; rintro _ ⟨y, rfl⟩; exact h v m y y.2
  have := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range (B ∘ₗ W.subtype))
  rw [LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun y e => Subtype.ext (i y y.2 e))] at this
  omega

section Rank
open Matrix
variable {R I σ : Type} [CommRing R] [Fintype σ] (x : I → σ → R) {y z : Point R}

def spanAt (z : Point R) : Submodule z.k (σ → z.k) := span z.k (Set.range fun i => z.f ∘ x i)

theorem exists_minor (z : Point R) : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (a : κ → I) (π : κ → σ),
    Fintype.card κ = finrank z.k (spanAt x z) ∧ z.f (Matrix.of fun i j => x (a i) (π j)).det ≠ 0 := by
  classical
  obtain ⟨κ, a, -, e, li⟩ := exists_linearIndependent' z.k fun i => z.f ∘ x i
  have := li.finite
  let _ := Fintype.ofFinite κ
  obtain ⟨κ', π, -, e', li'⟩ := exists_linearIndependent' z.k (flip ((fun i => z.f ∘ x i) ∘ a))
  let q := (Pi.basisFun z.k κ).indexEquiv (Basis.mk li' (e'.trans (span_flip_eq_top_iff_linearIndependent.2 li)).ge)
  refine ⟨κ, inferInstance, inferInstance, a, π ∘ q, by rw [spanAt, ← e, finrank_span_eq_card li], ?_⟩
  rw [RingHom.map_det]
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (li'.comp q q.injective))).ne_zero

omit [Fintype σ] in
theorem eq_zero_of_minor {κ : Type} [Fintype κ] [DecidableEq κ] {a : κ → I} {π : κ → σ}
    (h : y.f (Matrix.of fun i j => x (a i) (π j)).det ≠ 0) (c : κ → y.k) (e : ∀ j, (∑ i, c i • y.f ∘ x (a i)) (π j) = 0) : c = 0 := by
  rw [RingHom.map_det] at h
  exact eq_zero_of_vecMul_eq_zero h (funext fun j => by simpa [vecMul, dotProduct] using e j)

theorem spanAt_le (l : y.ker ≤ z.ker) : finrank z.k (spanAt x z) ≤ finrank y.k (spanAt x y) ∧
    (finrank y.k (spanAt x y) ≤ finrank z.k (spanAt x z) → FiniteDimensional z.k (Der z.f y.ker) →
      Cuts (Der z.f y.ker) (fun d => ∀ i, d ∘ x i ∈ spanAt x z) (Fintype.card σ * Fintype.card σ)) := by
  obtain ⟨κ, _, _, a, π, e, h⟩ := exists_minor x z
  have hy := eq_zero_of_minor x (y := y) fun c => h (l c)
  have fr := finrank_span_eq_card (Fintype.linearIndependent_iff (R := y.k) (v := fun i => y.f ∘ x (a i)) |>.2
    fun c e => congrFun (hy c fun j => by rw [e]; rfl))
  have le : span y.k (Set.range fun i => y.f ∘ x (a i)) ≤ spanAt x y := span_mono (Set.range_comp_subset_range a fun i => y.f ∘ x i)
  refine ⟨by have := finrank_mono le; omega, fun H _ => ?_⟩
  refine (cuts_all (Der z.f y.ker) .univ fun i => LinearMap.funLeft z.k z.k (x (a i))).mono (fun d hd d0 g => ?_) ?_
  swap
  · have := (spanAt x z).finrank_le
    simp only [finrank_fintype_fun_eq_card, Finset.card_univ] at this ⊢
    gcongr; omega
  set M : Matrix κ κ R := .of fun i j => x (a i) (π j)
  let c := (x g ∘ π) ᵥ* M.adjugate
  have hc (j) : ∑ i, c i * x (a i) (π j) = M.det * x g (π j) := by
    change (c ᵥ* M) j = _
    simp [c, adjugate_mul, vecMul_smul]
  let w (j) := M.det * x g j - ∑ i, c i * x (a i) j
  have m : y.f ∘ w ∈ spanAt x y := by
    rw [show y.f ∘ w = y.f M.det • y.f ∘ x g - ∑ i, y.f (c i) • y.f ∘ x (a i) by ext; simp [w]]
    exact sub_mem (smul_mem _ _ (subset_span ⟨_, rfl⟩)) (sum_mem fun i _ => smul_mem _ _ (subset_span ⟨_, rfl⟩))
  rw [← eq_of_le_of_finrank_le le (by omega), mem_span_range_iff_exists_fun] at m
  obtain ⟨u, hu⟩ := m
  obtain rfl := hy u fun j => by rw [hu]; simp [w, hc]
  let D : R →+ z.k := .mk' d hd.1
  have Dm : ∀ a b, D (a * b) = z.f a * D b + z.f b * D a := hd.2.1
  have D0 (i j) : D (x (a i) j) = 0 := congrFun (d0 i (Finset.mem_univ _)) j
  rw [← smul_mem_iff _ h, show z.f M.det • d ∘ x g = ∑ i, D (c i) • z.f ∘ x (a i) - D M.det • z.f ∘ x g from ?_]
  · exact sub_mem (sum_mem fun i _ => smul_mem _ _ (subset_span ⟨_, rfl⟩)) (smul_mem _ _ (subset_span ⟨_, rfl⟩))
  ext j
  have : D (w j) = 0 := hd.2.2 _ (by simpa using (congrFun hu j).symm)
  simp only [w, map_sub, map_sum, Dm, D0, mul_zero, zero_add] at this
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, Function.comp, smul_eq_mul, mul_comm (D _)]
  change _ * D _ = _
  linear_combination this

end Rank
end ArtinAllFields.Gal.NonSpan
