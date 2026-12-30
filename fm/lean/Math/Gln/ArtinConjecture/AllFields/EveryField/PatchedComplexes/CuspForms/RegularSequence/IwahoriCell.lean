import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
noncomputable section
open scoped Classical
open Filter Topology
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.CuspidalRegularSequence
variable {G A : Type} [Group G] [CommGroup A] [TopologicalSpace G] {J : Subgroup G}

variable (J) in
abbrev Fn : Submodule ℂ (G → ℂ) := (ArithmeticGroupCohomology.Level.triv ℂ J).sub ℂ

theorem mem_fn {f : G → ℂ} : f ∈ Fn J ↔ ∀ g, ∀ j ∈ J, f (g * j) = f g :=
  ⟨fun h g j hj => (h ⟨j, hj⟩ g).trans (one_mul _), fun h j g => (h g j j.2).trans (one_mul _).symm⟩

theorem fn_eq (F : Fn J) {g h : G} (e : g⁻¹ * h ∈ J) : F.1 g = F.1 h := by rw [← mem_fn.1 F.2 g _ e, mul_inv_cancel_left]

def left (y : G) (F : Fn J) : Fn J := ⟨fun g => F.1 (y * g), mem_fn.2 fun g j h => by rw [← mul_assoc, mem_fn.1 F.2 _ j h]⟩

theorem fn_smooth [IsTopologicalGroup G] (op : IsOpen (J : Set G)) (F : Fn J) : IsLocallyConstant F.1 :=
  (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨_, op.preimage (continuous_const_mul g⁻¹), by simp, fun _ h => (fn_eq F h).symm⟩

variable (A J) in
structure Cell where
  (L U : Subgroup G)
  d : A →* G
  τ : A
  op : IsOpen (J : Set G)
  cpt : IsCompact (J : Set G)
  le : L ≤ J
  norm : ∀ t, ∀ u ∈ U, d t * u * (d t)⁻¹ ∈ U
  uniq : ∀ t, ∀ u ∈ U, u * d t ∈ L → t = 1 ∧ u = 1
  fac : ∀ j ∈ J, ∃ u ∈ U, ∃ t, d t ∈ J ∧ ∃ l ∈ L, j = u * d t * l
  low : ∀ W ∈ 𝓝 (1 : G), ∀ᶠ n : ℕ in atTop, ∀ l ∈ L, d (τ ^ n) * l * (d (τ ^ n))⁻¹ ∈ W
  up : ∀ u ∈ U, ∀ᶠ n : ℕ in atTop, (d (τ ^ n))⁻¹ * u * d (τ ^ n) ∈ J

namespace Cell
variable (C : Cell A J) {g u l : G} {s t : A} {φ : A → ℂ}

theorem comm (g : G) (s t : A) : g * C.d s * C.d t = g * C.d t * C.d s := by simp only [mul_assoc, ← map_mul, mul_comm]

theorem inj {u' l' : G} (hu : u ∈ C.U) (hu' : u' ∈ C.U) (hl : l ∈ C.L) (hl' : l' ∈ C.L) (e : u * C.d s * l = u' * C.d t * l') : s = t ∧ l = l' := by
  have E : C.d s⁻¹ * (u⁻¹ * u') * (C.d s⁻¹)⁻¹ * C.d (s⁻¹ * t) = l * l'⁻¹ := by
    rw [eq_inv_mul_of_mul_eq e, map_mul, map_inv]; group
  obtain ⟨a, b⟩ := C.uniq _ _ (C.norm s⁻¹ _ (mul_mem (inv_mem hu) hu')) (E ▸ mul_mem hl (inv_mem hl'))
  exact ⟨inv_mul_eq_one.1 a, mul_inv_eq_one.1 (by rw [← E, a, b, map_one, mul_one])⟩

def MemCellAt (g : G) (t : A) : Prop := ∃ u ∈ C.U, ∃ j ∈ J, g = u * C.d t * j

def Inv (φ : A → ℂ) : Prop := ∀ t s, C.d s ∈ J → φ (t * s) = φ t

variable {C}
theorem at_one (h : g ∈ J) : C.MemCellAt g 1 := ⟨1, one_mem _, g, h, by simp⟩

theorem MemCellAt.right (h : C.MemCellAt g t) (hl : l ∈ J) : C.MemCellAt (g * l) t := by
  obtain ⟨u, hu, j, hj, rfl⟩ := h
  exact ⟨u, hu, _, mul_mem hj hl, mul_assoc ..⟩

theorem MemCellAt.unip (h : C.MemCellAt g t) (hu : u ∈ C.U) : C.MemCellAt (u * g) t := by
  obtain ⟨u', hu', j, hj, rfl⟩ := h
  exact ⟨_, mul_mem hu hu', j, hj, by group⟩

theorem MemCellAt.tor (h : C.MemCellAt g t) (s : A) : C.MemCellAt (C.d s * g) (s * t) := by
  obtain ⟨u, hu, j, hj, rfl⟩ := h
  exact ⟨_, C.norm s u hu, j, hj, by rw [map_mul]; group⟩

theorem MemCellAt.low (h : C.MemCellAt g t) : ∃ u ∈ C.U, ∃ s, C.d s ∈ J ∧ ∃ l ∈ C.L, g = u * C.d (t * s) * l := by
  obtain ⟨u, hu, j, hj, rfl⟩ := h
  obtain ⟨u', hu', s, hs, l, hl, rfl⟩ := C.fac j hj
  exact ⟨_, mul_mem hu (C.norm t _ hu'), s, hs, l, hl, by rw [map_mul]; group⟩

theorem MemCellAt.eq (h : C.MemCellAt g t) (h' : C.MemCellAt g s) (hφ : C.Inv φ) : φ t = φ s := by
  obtain ⟨u, hu, a, ha, l, hl, rfl⟩ := h.low
  obtain ⟨u', hu', b, hb, l', hl', e⟩ := h'.low
  rw [← hφ t a ha, (C.inj hu hu' hl hl' e).1, hφ s b hb]

theorem Inv.shift (h : C.Inv φ) (t : A) : C.Inv fun s => φ (s * t) := fun a b hb => by
  show φ _ = _
  rw [mul_right_comm, h _ _ hb]

theorem MemCellAt.back (dom : ∀ l ∈ C.L, C.d t * l * (C.d t)⁻¹ ∈ C.L) (h : C.MemCellAt (g * C.d t) s) : C.MemCellAt g (s * t⁻¹) := by
  obtain ⟨u, hu, a, ha, l, hl, e⟩ := h.low
  refine ⟨u, hu, _, mul_mem ha (C.le (dom l hl)), ?_⟩
  rw [eq_mul_inv_of_mul_eq e]
  simp only [map_mul, ← mul_assoc, C.comm _ a t, map_inv, inv_mul_cancel_right]

variable (C) in
def fn : (A → ℂ) →ₗ[ℂ] Fn J where
  toFun φ := ⟨fun g => if h : ∃ t, C.MemCellAt g t then φ h.choose else 0, mem_fn.2 fun g j hj => by
    rw [show C.MemCellAt (g * j) = C.MemCellAt g from funext fun t => propext ⟨fun h => by simpa using h.right (inv_mem hj), (·.right hj)⟩]⟩
  map_add' _ _ := by ext g; by_cases h : ∃ t, C.MemCellAt g t <;> simp [h]
  map_smul' _ _ := by ext g; simp

theorem MemCellAt.fn (h : C.MemCellAt g t) (hφ : C.Inv φ) : (C.fn φ).1 g = φ t :=
  (dif_pos ⟨t, h⟩).trans (MemCellAt.eq (Exists.choose_spec (p := C.MemCellAt g) _) h hφ)

theorem fn_off (h : ¬ ∃ t, C.MemCellAt g t) : (C.fn φ).1 g = 0 := dif_neg h

theorem fn_ne (h : (C.fn φ).1 g ≠ 0) : ∃ t, C.MemCellAt g t := not_not.1 (mt fn_off h)

theorem fn_mul_d_mul_eq_character_mul {ξ : A →* ℂ} (hξ : C.Inv ξ) (hu : u ∈ C.U) (t g) : (C.fn ξ).1 (u * C.d t * g) = ξ t * (C.fn ξ).1 g := by
  by_cases h : ∃ s, C.MemCellAt g s
  · obtain ⟨s, h⟩ := h
    rw [mul_assoc, ((h.tor t).unip hu).fn hξ, h.fn hξ, map_mul]
  · rw [fn_off h, mul_zero]
    exact fn_off fun ⟨s, e⟩ => h ⟨t⁻¹ * s, by simpa [mul_assoc] using (e.unip (inv_mem hu)).tor t⁻¹⟩

variable (C) in
structure IsCellTranslationOperator (P : Module.End ℂ (Fn J)) (t : A) : Prop where
  dom : ∀ l ∈ C.L, C.d t * l * (C.d t)⁻¹ ∈ C.L
  sum : ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (l : ι → C.L), ∀ F g, (P F).1 g = ∑ i, F.1 (g * l i * C.d t)
  fn : ∀ φ, C.Inv φ → P (C.fn φ) = C.fn fun s => φ (s * t)

variable {P Q : Module.End ℂ (Fn J)}

theorem IsCellTranslationOperator.one : C.IsCellTranslationOperator 1 1 := ⟨by simp, ⟨Unit, inferInstance, inferInstance, 1, by simp⟩, by simp⟩

theorem IsCellTranslationOperator.mul (h : C.IsCellTranslationOperator P s) (h' : C.IsCellTranslationOperator Q t) : C.IsCellTranslationOperator (P * Q) (s * t) := by
  obtain ⟨ι, _, _, l, e⟩ := h.sum
  obtain ⟨κ, _, _, m, e'⟩ := h'.sum
  refine ⟨fun l hl => by simpa [mul_assoc] using h.dom _ (h'.dom l hl),
    ⟨ι × κ, inferInstance, inferInstance, fun i => l i.1 * ⟨_, h.dom _ (m i.2).2⟩, fun F g => ?_⟩, fun φ hφ => ?_⟩
  · simp [e, e', Fintype.sum_prod_type, mul_assoc]
  · rw [Module.End.mul_apply, h'.fn φ hφ, h.fn _ (hφ.shift t)]; simp only [mul_assoc]

theorem IsCellTranslationOperator.pow (h : C.IsCellTranslationOperator P t) (n : ℕ) : C.IsCellTranslationOperator (P ^ n) (t ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem IsCellTranslationOperator.left (h : C.IsCellTranslationOperator P t) (y : G) (F : Fn J) : P (left y F) = left y (P F) := by
  obtain ⟨ι, _, _, l, e⟩ := h.sum
  ext g
  simp only [CuspidalRegularSequence.left, e, mul_assoc]

theorem isCellTranslationOperator_of_cosets (dom : ∀ l ∈ C.L, C.d t * l * (C.d t)⁻¹ ∈ C.L) (up : ∀ u ∈ C.U, u ∈ J → (C.d t)⁻¹ * u * C.d t ∈ J)
    {ι : Type} [Fintype ι] (h : ι → G) (mem : ∀ i, ∃ j ∈ J, (h i)⁻¹ * (j * C.d t) ∈ J) (all : ∀ l ∈ C.L, ∃! i, (h i)⁻¹ * (l * C.d t) ∈ J)
    (hP : ∀ F g, (P F).1 g = ∑ i, F.1 (g * h i)) : C.IsCellTranslationOperator P t := by
  have this (i) : ∃ l : C.L, (h i)⁻¹ * (l * C.d t) ∈ J := by
    obtain ⟨j, hj, m⟩ := mem i
    obtain ⟨u, hu, s, hs, l, hl, e⟩ := C.fac _ (inv_mem hj)
    have uJ : u ∈ J := (mul_mem_cancel_right hs).1 ((mul_mem_cancel_right (C.le hl)).1 (e ▸ inv_mem hj))
    have := mul_mem (mul_mem m (up u hu uJ)) hs
    simp only [← mul_assoc, C.comm _ t s] at this
    exact ⟨⟨_, inv_mem hl⟩, by simpa [inv_eq_iff_eq_inv.1 e, mul_assoc] using this⟩
  choose l hl using this
  refine ⟨dom, ⟨ι, ‹_›, ⟨(all 1 (one_mem _)).choose⟩, l, fun F g => (hP F g).trans
    (Finset.sum_congr rfl fun i _ => fn_eq F (by simpa [mul_assoc] using hl i))⟩, fun φ hφ => ?_⟩
  ext g
  have ne (i) (n : (C.fn φ).1 (g * h i) ≠ 0) : ∃ s, C.MemCellAt (g * l i * C.d t) s :=
    (fn_ne n).imp fun s e => by simpa [mul_assoc] using e.right (hl i)
  rw [hP]
  by_cases H : ∃ s, C.MemCellAt g s
  · obtain ⟨s, H⟩ := H
    obtain ⟨u, hu, a, -, m, hm, rfl⟩ := H.low
    obtain ⟨i, hi, un⟩ := all _ (inv_mem hm)
    rw [MemCellAt.fn ⟨u, hu, m, C.le hm, rfl⟩ (hφ.shift t), Fintype.sum_eq_single i]
    · exact MemCellAt.fn ⟨u, hu, _, inv_mem hi, by simp [mul_assoc]⟩ hφ
    · refine fun k => not_imp_comm.1 fun n => un k ?_
      obtain ⟨s', H'⟩ := ne k n
      obtain ⟨u', hu', b, -, m', hm', e⟩ := H'.low
      have := (C.inj (s := s * a) (t := s' * b * t⁻¹) hu hu' (mul_mem hm (l k).2) (dom _ hm')
        (by simpa [mul_assoc] using eq_mul_inv_of_mul_eq e)).2
      simpa [eq_inv_mul_of_mul_eq this, mul_assoc] using mul_mem (hl k) (inv_mem (C.le hm'))
  · rw [fn_off H]
    refine Finset.sum_eq_zero fun i _ => not_not.1 fun n => H ?_
    obtain ⟨s, e⟩ := ne i n
    exact ⟨s * t⁻¹, by simpa using (e.back dom).right (inv_mem (C.le (l i).2))⟩

theorem IsCellTranslationOperator.onto [IsTopologicalGroup G] (hP : C.IsCellTranslationOperator P C.τ) {ξ : A →* ℂ} (hξ : C.Inv ξ) {f : G → ℂ} (sm : IsLocallyConstant f)
    (eq : ∀ u ∈ C.U, ∀ t g, f (u * C.d t * g) = ξ t * f g) (s : Finset G) (supp : ∀ y, f y ≠ 0 → ∃ g ∈ s, ∃ t, C.MemCellAt (y * g) t) :
    ∃ x : MonoidAlgebra ℂ G, ArithmeticGroupCohomology.transl ℂ x (C.fn ξ).1 = f := by
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨0, funext fun y => by simpa [eq_comm] using supp y⟩
  | insert g s _ ih =>
  have h1 : C.Inv (1 : A →* ℂ) := fun _ _ _ => rfl
  obtain ⟨x, hx⟩ := ih (f := fun y => f y - f y * (C.fn (1 : A →* ℂ)).1 (y * g))
    (sm.sub (sm.mul ((fn_smooth C.op _).comp_continuous (continuous_mul_const g))))
    (fun u hu t y => by rw [eq u hu, mul_assoc _ y, fn_mul_d_mul_eq_character_mul h1 hu, MonoidHom.one_apply]; ring) fun y n => by
      obtain ⟨g', m, t, H⟩ := supp y fun z => n (by simp [z])
      exact ⟨g', (Finset.mem_insert.1 m).resolve_left fun e => n (by rw [← e, H.fn h1]; simp), t, H⟩
  obtain ⟨n, hn⟩ := (C.low {w | ∀ j ∈ J, f (w * (j * g⁻¹)) = f (j * g⁻¹)} (C.cpt.eventually_forall_of_forall_eventually fun j _ => by
    filter_upwards [(sm.comp_continuous (f := fun z : G × G => z.1 * (z.2 * g⁻¹)) (by fun_prop)).eventually_eq (1, j),
      (sm.comp_continuous (f := fun z : G × G => z.2 * g⁻¹) (by fun_prop)).eventually_eq (1, j)] with z a b
    exact a.trans ((congrArg f (one_mul _)).trans b.symm))).exists
  have T := hP.pow n
  generalize C.τ ^ n = t at T hn
  obtain ⟨ι, _, _, l, e⟩ := T.sum
  refine ⟨x + ∑ i, .single (g * l i * C.d t) (ξ t⁻¹ * f ((l i).1⁻¹ * g⁻¹)), funext fun y => ?_⟩
  have E := e (C.fn (1 : A →* ℂ)) (y * g)
  rw [show (P ^ n) (C.fn (1 : A →* ℂ)) = C.fn (1 : A →* ℂ) from T.fn _ h1] at E
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply, hx, ArithmeticGroupCohomology.transl_single, ← mul_assoc]
  rw [sub_add, sub_eq_self, sub_eq_zero, E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases H : ∃ a, C.MemCellAt (y * g * l i * C.d t) a
  · obtain ⟨a, H⟩ := H
    obtain ⟨u, hu, b, hb, m, hm, e⟩ := H.low
    have : y = u * C.d (a * b * t⁻¹) * (C.d t * m * (C.d t)⁻¹ * ((l i).1⁻¹ * g⁻¹)) := by
      simpa [mul_assoc] using congrArg (· * (g * l i * C.d t)⁻¹) e
    rw [H.fn h1, H.fn hξ, this, eq u hu, hn m hm _ (inv_mem (C.le (l i).2)), map_mul, hξ _ _ hb, MonoidHom.one_apply, smul_eq_mul]; ring
  · simp [fn_off H]

end Cell
end ArtinAllFields.EF.Sh.PatchedCuspForms.CuspidalRegularSequence
