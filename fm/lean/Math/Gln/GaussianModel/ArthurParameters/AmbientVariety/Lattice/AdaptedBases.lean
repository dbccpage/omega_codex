import Gln.GaussianModel.Ramanujan.Lattice.Forms
import Gln.GaussianModel.Ramanujan.Tube.WittVectors.Parahoric

noncomputable section

namespace ArthurParameters.Ambient

open RamanujanBound Matrix

variable {F : Local} {k S : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n : ℕ} {T : Finset (Fin n)}

def jump (T : Finset (Fin n)) : GL (Fin n) (F.UnramifiedCompletion k) := Lat.torus fun i => if i ∈ T then .mk0 (F.ϖK k) Local.ϖK_ne_zero else 1

def whole : GL (Fin n) (F.W k) →* GL (Fin n) (F.UnramifiedCompletion k) := GeneralLinearGroup.map (algebraMap _ _)

def corner (T : Finset (Fin n)) (u : GL (Fin n) (F.W k)) : k := det (.of fun i j : T => (u i j).res)

structure Adapted (T : Finset (Fin n)) (L L' : F.WLat k n) (t : GL (Fin n) (F.UnramifiedCompletion k)) : Prop where
  upper : t • Lat.std _ _ n = L'
  lower : (t * jump T) • Lat.std _ _ n = L

section

variable {L L' : F.WLat k n} {t t' : GL (Fin n) (F.UnramifiedCompletion k)} {u : GL (Fin n) (F.W k)}

theorem coe_whole : (whole u).1 = u.1.map (algebraMap _ _) := rfl

theorem coe_jump : (jump T).1 = (Witt.wt _ T).map (algebraMap (F.W k) (F.UnramifiedCompletion k)) := by
  simp [jump, Lat.torus_val, Witt.wt, apply_ite Units.val, apply_ite (algebraMap (F.W k) _), Local.algebraMap_ϖK]

@[simp] theorem whole_std : whole u • Lat.std (F.W k) (F.UnramifiedCompletion k) n = .std .. := Lat.smul_std_eq.2 ⟨u, rfl⟩

theorem exists_whole (e : t' • Lat.std (F.W k) (F.UnramifiedCompletion k) n = t • .std ..) : ∃ u, t' = t * whole u := by
  rw [← inv_smul_eq_iff, ← mul_smul, Lat.smul_std_eq] at e
  exact e.imp fun _ e => inv_mul_eq_iff_eq_mul.1 e.symm

theorem jump_std : (jump T : GL _ (F.UnramifiedCompletion k)) • Lat.std (F.W k) (F.UnramifiedCompletion k) n = .diag _ _ fun i => if i ∈ T then 1 else 0 := by
  obtain ⟨u, e⟩ := IsDiscreteValuationRing.associated_of_irreducible _ (irreducible_unif (F.W k)) Witt.irreducible_ϖ
  rw [← Lat.torus_unit_smul (μ := fun i => if i ∈ T then 1 else 0) fun i => if i ∈ T then u else 1, Lat.diag, ← mul_smul, ← map_mul, jump]
  congr 2; ext i; by_cases z : i ∈ T <;> simp [z, unifUnit]
  rw [mul_comm, ← map_mul, e]; rfl

theorem adapted_iff : (∃ t, Adapted T L L' t) ↔ L ≤ L' ∧ L'.scale 1 ≤ L ∧ L'.level = L.level + T.card := by
  have key (t : GL (Fin n) (F.UnramifiedCompletion k)) (μ) {L L' : F.WLat k n} (a : t • .diag _ _ μ = L) (b : t • .std .. = L') :
      L ≤ L' ∧ L'.scale 1 ≤ L ∧ L'.level = L.level + T.card ↔ (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ 1) ∧ ∑ i, μ i = T.card := by
    rw [← a, ← b, Lat.level_smul t (.diag ..), Lat.level_diag, ← Lat.smul_scale]
    simp only [Lat.smul_le_smul, ← Lat.diag_zero, Lat.scale_diag, Lat.diag_le_diag]
    exact .and .rfl (.and (by simp [Pi.le_def]) (by omega))
  refine ⟨fun ⟨t, a, b⟩ => (key t _ (by rwa [mul_smul, jump_std] at b) a).2 ⟨by grind, by grind, by simp⟩, fun h => ?_⟩
  obtain ⟨g, μ, rfl, rfl⟩ := L'.exists_adapted L
  obtain ⟨a, b, c⟩ := (key g μ rfl rfl).1 h
  obtain ⟨U, rfl⟩ : ∃ U : Finset (Fin n), μ = fun i => if i ∈ U then 1 else 0 := ⟨Finset.univ.filter (μ · = 1), by ext i; grind⟩
  obtain ⟨π, rfl⟩ := Equiv.Perm.exists_map_finset_eq T U (by simpa using c.symm)
  obtain ⟨w, h⟩ := Lat.exists_perm (F.W k) (F.UnramifiedCompletion k) π
  refine ⟨g * w, by simpa [mul_smul] using h 0, ?_⟩
  rw [mul_smul, mul_smul, jump_std, ← h fun i => if i ∈ T.map π.toEmbedding then 1 else 0]; simp [Function.comp_def]

namespace Adapted

variable (h : Adapted T L L' t)
include h

theorem le : L ≤ L' := (adapted_iff.1 ⟨t, h⟩).1
theorem level : L'.level = L.level + T.card := (adapted_iff.1 ⟨t, h⟩).2.2
theorem smul (g : GL (Fin n) (F.UnramifiedCompletion k)) : Adapted T (g • L) (g • L') (g * t) := ⟨by rw [mul_smul, h.1], by rw [mul_assoc, mul_smul, h.2]⟩
theorem col_mem (j) : t.1.col j ∈ L'.sub := h.1 ▸ Lat.col_mem_smul t j

theorem mulVec_mem (w : Fin n → F.W k) : t.1 *ᵥ (algebraMap _ _ ∘ w) ∈ L.sub ↔ ∀ i ∈ T, (w i).res = 0 := by
  rw [← h.2, mul_smul, Lat.mem_smul, ← Lat.gl_smul, inv_smul_smul, Lat.mem_smul, Lat.mem_std, jump, ← map_inv]
  simp only [Lat.torus_smul, ← Witt.dvd_iff, dvd_def, ← (IsFractionRing.injective (F.W k) (F.UnramifiedCompletion k)).eq_iff, map_mul, Local.algebraMap_ϖK]
  exact forall_congr' fun i => by by_cases z : i ∈ T <;> simp [z, eq_inv_mul_iff_mul_eq₀ (Local.ϖK_ne_zero (F := F) (k := k)), eq_comm]

theorem mul_mem (M : Matrix (Fin n) (Fin n) (F.W k)) (j) : (t.1 * M.map (algebraMap _ (F.UnramifiedCompletion k))).col j ∈ L.sub ↔ ∀ i ∈ T, (M i j).res = 0 :=
  h.mulVec_mem (M · j)

theorem col_mem_lower {j} (n : j ∉ T) : t.1.col j ∈ L.sub := by
  simpa using (h.mul_mem 1 j).2 fun i m => by simp [ne_of_mem_of_not_mem m n]

theorem mul (m : u.1 ∈ Witt.ParahoricSubring _ T) : Adapted T L L' (t * whole u) := by
  have a : Adapted T _ L' (t * whole u) := ⟨by rw [mul_smul, whole_std, h.1], rfl⟩
  refine ⟨a.1, Lat.eq_of_level_le ?_ (by linarith [a.level, h.level])⟩
  rw [Lat.le_def, Lat.sub_smul_std, Submodule.span_le, Set.range_subset_iff, mul_assoc, Units.val_mul, Units.val_mul, coe_whole, coe_jump,
    ← Matrix.map_mul]
  exact fun j => (h.mul_mem _ j).2 fun i a => by by_cases b : j ∈ T <;> simp [Witt.wt, b, m i a j]

theorem para (m : ∀ j ∉ T, (t * whole u).1.col j ∈ L.sub) : u.1 ∈ Witt.ParahoricSubring _ T := fun i a j b => (h.mul_mem u j).1 (m j b) i a

theorem exists_mul (h' : Adapted T L L' t') : ∃ u, t' = t * whole u ∧ u.1 ∈ Witt.ParahoricSubring _ T :=
  (exists_whole (h'.1.trans h.1.symm)).imp fun _ e => ⟨e, h.para fun _ => e ▸ h'.col_mem_lower⟩

end Adapted

theorem corner_ne_zero (m : u.1 ∈ Witt.ParahoricSubring _ T) : corner T u ≠ 0 := by
  refine det_ne_zero_of_right_inverse (B := .of fun i j : T => (u⁻¹ i j).res) (Matrix.ext fun i j => ?_)
  refine (T.sum_coe_sort fun l => (u i l).res * (u⁻¹ l j).res).trans ((Finset.sum_subset T.subset_univ fun l _ n => by simp [m i i.2 l n]).trans ?_)
  simp only [← map_mul, ← map_sum, ← mul_apply, Units.mul_inv]; simp [one_apply, apply_ite Witt.res]

end

def IsRegularBasisFamily (A : Affine k F.p S) (t : S → GL (Fin n) (F.UnramifiedCompletion k)) : Prop := ∀ i j, A.Reg fun s => t s i j

variable {A B : Affine k F.p S} {t t' : S → GL (Fin n) (F.UnramifiedCompletion k)} {L L' : S → F.WLat k n} {s₀ : S}

namespace IsRegularBasisFamily

theorem const (t : GL (Fin n) (F.UnramifiedCompletion k)) : IsRegularBasisFamily A fun _ => t := fun _ _ => Affine.reg_const _
theorem mul (h : IsRegularBasisFamily A t) (h' : IsRegularBasisFamily A t') : IsRegularBasisFamily A fun s => t s * t' s := fun i j => Affine.reg_sum (I := .univ) fun l => (h i l).mul (h' l j)
theorem mono (h : IsRegularBasisFamily A t) (p : B.pts ⊆ A.pts) (r : A.ring ≤ B.ring) : IsRegularBasisFamily B t := fun i j => (h i j).mono p r

theorem spanned (h : IsRegularBasisFamily A t) (e : ∀ s, t s • Lat.std .. = L s) : A.Spanned L :=
  Affine.RegLat.spanned ⟨_, inferInstance, fun j s => (t s).1.col j, fun j i => h i j, fun s _ => e s ▸ Lat.sub_smul_std⟩

end IsRegularBasisFamily

theorem exists_adapted_family (h : A.Spanned L) (h' : A.Spanned L') (a : ∀ s ∈ A.pts, ∃ t, Adapted T (L s) (L' s) t)
    (lev : ∀ s ∈ A.pts, (L s).level = 0) (p : s₀ ∈ A.pts) : ∃ f ∈ A.ring, f s₀ ≠ 0 ∧ ∃ x : S → _,
      (∀ s, (∃ t, Adapted T (L s) (L' s) t) → Adapted T (L s) (L' s) (x s)) ∧
        ∀ B : Affine k F.p S, (∀ s ∈ B.pts, s ∈ A.pts ∧ f s ≠ 0) → A.ring ≤ B.ring → IsRegularBasisFamily B x := by
  replace lev (s) (p : s ∈ A.pts) : (L' s).level = T.card := by rw [(a s p).choose_spec.level, lev s p, zero_add]
  obtain ⟨g, e⟩ := a s₀ p
  have (j : Fin n) : ∃ x, A.RegVec x ∧ (∀ s ∈ A.pts, x s ∈ (L' s).sub ∧ (j ∉ T → x s ∈ (L s).sub)) ∧ x s₀ = g.1.col j := by
    by_cases z : j ∈ T
    · obtain ⟨x, r, m, v⟩ := h' s₀ p (e.col_mem j); exact ⟨x, r, by simpa [z], v⟩
    · obtain ⟨x, r, m, v⟩ := h s₀ p (e.col_mem_lower z); exact ⟨x, r, fun s p => ⟨(a s p).choose_spec.le (m s p), fun _ => m s p⟩, v⟩
  choose x r m v using this
  let G s : Matrix (Fin n) (Fin n) (F.UnramifiedCompletion k) := .of fun i j => x j s i
  obtain ⟨d, -, b, c⟩ := ((Affine.reg_const (unifUnit (F.W k) _ ^ (T.card : ℤ)).1).mul (Affine.reg_det (G := G) fun i j => r j i)).exists_part
  have (s : S) : ∃ t, ((∃ t, Adapted T (L s) (L' s) t) → Adapted T (L s) (L' s) t) ∧ (s ∈ A.pts ∧ (d s).res ≠ 0 → G s = t.1) := by
    by_cases z : s ∈ A.pts ∧ (d s).res ≠ 0
    case neg => exact ⟨Classical.epsilon (Adapted T (L s) (L' s)), Classical.epsilon_spec, (absurd · z)⟩
    obtain ⟨w, h⟩ := Lat.exists_eq_det (G := G s) fun j => (m j s z.1).1
    rw [lev s z.1] at h
    obtain ⟨t, u, e⟩ := h.2 (c s z.1 w h.1 ▸ Witt.isUnit_iff.2 z.2.isUnit)
    refine ⟨t, fun ⟨t', h⟩ => ?_, fun _ => e.symm⟩
    obtain ⟨u, rfl⟩ := exists_whole (u.trans h.1.symm)
    exact h.mul (h.para fun j => e ▸ (m j s z.1).2)
  choose t i j using this
  refine ⟨_, b, ?_, t, i, fun B p l a b => ((r b a).mono (fun s m => (p s m).1) l).congr fun s m => congr($(j s (p s m)) a b)⟩
  obtain ⟨u, h⟩ := Lat.exists_det (F.W k) g
  refine (IsUnit.map Witt.res ⟨u, (c s₀ p u ?_).symm⟩).ne_zero
  rw [show G s₀ = g from Matrix.ext fun i j => congrFun (v j) i, ← GeneralLinearGroup.val_det_apply, ← Units.val_mul, h, e.1, lev _ p]; simp

theorem exists_marks (h : A.Spanned L) (h' : A.Spanned L') (a : ∀ s ∈ A.pts, ∃ t, Adapted T (L s) (L' s) t)
    (b : ∀ s ∈ A.pts, ∃ t, Adapted T (L s).frob (L' s) t) (lev : ∀ s ∈ A.pts, (L s).level = 0) (p : s₀ ∈ A.pts) :
    ∃ (f : S → k) (r : f ∈ A.ring) (x y : _), f s₀ ≠ 0 ∧ IsRegularBasisFamily (A.away r) x ∧ IsRegularBasisFamily (A.away r) y ∧
      (∀ s, (∃ t, Adapted T (L s) (L' s) t) → Adapted T (L s) (L' s) (x s)) ∧
        ∀ s, (∃ t, Adapted T (L s).frob (L' s) t) → Adapted T (L s).frob (L' s) (y s) := by
  obtain ⟨f, r, n, x, i, u⟩ := exists_adapted_family h h' a lev p
  obtain ⟨g, r', n', y, j, v⟩ := exists_adapted_family h.frob h' b (by simpa) p
  exact ⟨_, mul_mem r r', x, y, mul_ne_zero n n', u _ (fun _ m => m.imp_right left_ne_zero_of_mul) (Affine.le_away _),
    v _ (fun _ m => m.imp_right right_ne_zero_of_mul) (Affine.le_away _), i, j⟩

end ArthurParameters.Ambient
