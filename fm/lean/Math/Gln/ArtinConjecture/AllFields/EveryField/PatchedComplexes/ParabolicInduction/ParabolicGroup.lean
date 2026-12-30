import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.Par
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Function Topology
variable {p N M : ℕ} {K R R' H : Type} [Group H] [Field K] [NumberField K] [CommRing R] [CommRing R'] {X : Side p K} {S T Q : Set (Pl K)}
  {B : Blk N M K} {v : Pl K} {b b' : GA K N} {g g' : GA K M} {t u : Fin N → (Af K)ˣ}

section
variable (B v) {A : Type} [CommRing A] (m m' : Matrix (Fin N) (Fin N) A)

def lab (i : Fin N) : ℕ := if B.Has v i then B.o v else i
def bl : Matrix (Fin M) (Fin M) A := if v ∈ B.V then m.submatrix (B.idx v) (B.idx v) else 1
def dl (i : Fin N) : A := if B.Has v i then 1 else m i i

theorem idx_mono : StrictMono (B.idx v) := fun _ _ h => Nat.add_lt_add_left h _

variable {B v m m'} {i j : Fin N}
theorem lab_lt_lab_iff : lab B v j < lab B v i ↔ j < i ∧ ¬ (B.Has v i ∧ B.Has v j) := by unfold lab Blk.Has; grind
theorem blockIndex_eq_iff : lab B v j = lab B v i ↔ j = i ∨ B.Has v i ∧ B.Has v j := by unfold lab Blk.Has; grind
theorem has_idx (h : v ∈ B.V) (k) : B.Has v (B.idx v k) := ⟨h, Nat.le_add_right .., Nat.add_lt_add_left k.2 _⟩
theorem exists_idx (h : B.Has v i) : ∃ k, B.idx v k = i := ⟨⟨i - B.o v, by have := h.2; omega⟩, Fin.ext (Nat.add_sub_cancel' h.2.1)⟩

@[simp] theorem blockPart_one : bl B v (1 : Matrix _ _ A) = 1 := by simp [bl, Matrix.submatrix_one _ (idx_mono B v).injective]
@[simp] theorem diagonalEntry_one₂ : dl B v (1 : Matrix _ _ A) i = 1 := by simp [dl]

variable (h : m.BlockTriangular (lab B v)) (h' : m'.BlockTriangular (lab B v))
include h h'

theorem term_eq {k} (e : lab B v i = lab B v j) (ne : lab B v k ≠ lab B v i) : m i k * m' k j = 0 :=
  ne.lt_or_gt.elim (fun l => mul_eq_zero_of_left (h l) _) fun l => mul_eq_zero_of_right _ (h' (e ▸ l))

theorem blockPart_mul : bl B v (m * m') = bl B v m * bl B v m' := by
  unfold bl; split_ifs with hv
  · exact Matrix.ext fun i j => .symm <| Fintype.sum_of_injective _ (idx_mono B v).injective _ _ (fun k n => term_eq h h'
      (blockIndex_eq_iff.2 (.inr ⟨has_idx hv j, has_idx hv i⟩)) fun e => n ((blockIndex_eq_iff.1 e).elim (⟨i, ·.symm⟩) (exists_idx ·.2))) fun _ => rfl
  · simp

theorem diagonalEntry_mul₂ : dl B v (m * m') i = dl B v m i * dl B v m' i := by
  unfold dl; split_ifs with hv
  · simp
  · exact Fintype.sum_eq_single i fun k n => term_eq h h' rfl (by simp [blockIndex_eq_iff, n, hv])
end

variable (X v) in
def nv (x : (Af K)ˣ) : v.adicCompletion K := (evU v (mix X.P (x⁻¹, x))).val

@[simp] theorem localValue_one : nv X v 1 = 1 := by simp [nv]
theorem localValue_mul (x y) : nv X v (x * y) = nv X v x * nv X v y := by by_cases h : v ∈ X.P <;> simp [nv, h, mul_comm]
theorem localValue_eq_iff {x y} : nv X v x = nv X v y ↔ evU v x = evU v y := by by_cases h : v ∈ X.P <;> simp [nv, h, Units.ext_iff]
@[simp] theorem localValue_part (x) : nv X v (part T x) = if v ∈ T then nv X v x else 1 := by by_cases h : v ∈ T <;> simp [nv, h]
theorem ev_nat (i j) : ev v ((X.nat (Cx.diag t)).val i j) = if i = j then nv X v (t i) else 0 := by
  rw [nat_diag, val_diag, Matrix.diagonal_apply, apply_ite (ev v), map_zero]; rfl

theorem isTri_iff : B.IsTri X b g t ↔ ∀ v, (evG v b).val.BlockTriangular (lab B v) ∧ (evG v g).val = bl B v (evG v b).val ∧
    ∀ i, nv X v (t i) = dl B v (evG v b).val i := by
  refine ⟨fun h v => ⟨fun i j l => ?_, ?_, fun i => ?_⟩, fun h => ⟨ga_ext fun v => ?_, fun v hv i j => ?_, fun v i k => ?_, fun v i j l n => ?_⟩⟩
  · rw [lab_lt_lab_iff] at l
    exact (h.tri v i j l.1.le l.2).trans ((ev_nat i j).trans (if_neg l.1.ne'))
  · unfold bl; split_ifs with hv
    · exact Matrix.ext fun i j => (h.block v hv i j).symm
    · rw [← h.at_]; simp [hv]
  · unfold dl; split_ifs with k
    · exact ((localValue_eq_iff (x := t i) (y := 1)).2 (Units.ext (h.one v i k))).trans localValue_one
    · exact ((h.tri v i i le_rfl (k ·.1)).trans ((ev_nat i i).trans (if_pos rfl))).symm
  · rw [evalGL_part, ite_eq_left_iff]; exact fun n => Units.ext ((h v).2.1.trans (if_neg n)).symm
  · exact (congrFun₂ ((h v).2.1.trans (if_pos hv)) i j).symm
  · exact congrArg Units.val (localValue_eq_iff.1 ((((h v).2.2 i).trans (if_pos k)).trans localValue_one.symm))
  · rw [ev_nat]; split_ifs with e
    · subst e; exact (((h v).2.2 i).trans (if_neg fun k => n ⟨k, k⟩)).symm
    · exact (h v).1 (lab_lt_lab_iff.2 ⟨l.lt_of_ne' e, n⟩)

theorem tri_one : B.IsTri X 1 1 1 := by simp [isTri_iff, Matrix.blockTriangular_one]

theorem tri_mul (h : B.IsTri X b g t) (h' : B.IsTri X b' g' u) : B.IsTri X (b * b') (g * g') (t * u) := isTri_iff.2 fun v => by
  obtain ⟨a, c, d⟩ := isTri_iff.1 h v
  obtain ⟨a', c', d'⟩ := isTri_iff.1 h' v
  simp [a.mul a', blockPart_mul a a', diagonalEntry_mul₂ a a', localValue_mul, c, c', d, d']

theorem tri_part (h : B.IsTri X b g t) (T : Set (Pl K)) : B.IsTri X (part T b) (part T g) fun i => part T (t i) := isTri_iff.2 fun v => by
  by_cases m : v ∈ T
  · simpa [m] using isTri_iff.1 h v
  · simp [m, Matrix.blockTriangular_one]

theorem tri_on (h : B.IsTri X b g t) (le : B.V ⊆ T) : B.IsTri X (part T b) g fun i => part T (t i) := by
  have := tri_part h T
  rwa [← h.at_, part_part, Set.inter_eq_right.2 le, h.at_] at this

theorem tri_off (h : B.IsTri X b g t) (le : B.V ⊆ Qᶜ) : X.IsTri (part Q b) fun i => part Q (t i) := fun i j l => ArtinSoluble.Z.K.Ad.ev_ext fun v => by
  change (evG v (part Q b)).val i j = (evG v (X.nat (Cx.diag fun i => part Q (t i)))).val i j
  rw [← part_diag, X.nat_part, evalGL_part, evalGL_part]
  split_ifs with m
  exacts [h.tri v i j l (le ·.1.1 m), rfl]

theorem tri_unique (h : B.IsTri X b g t) (h' : B.IsTri X b g' u) : g = g' ∧ t = u := by
  rw [isTri_iff] at h h'
  exact ⟨ga_ext fun v => Units.ext ((h v).2.1.trans (h' v).2.1.symm), funext fun i => idele_ext fun v => localValue_eq_iff.1 (((h v).2.2 i).trans ((h' v).2.2 i).symm)⟩

variable (B) in
def blockParabolicSubgroup₃ : Subgroup (GA K N) where
  carrier := {b | ∀ v, (evG v b).val.BlockTriangular (lab B v)}
  one_mem' _ := by rw [map_one]; exact Matrix.blockTriangular_one
  mul_mem' a b v := by rw [map_mul]; exact (a v).mul (b v)
  inv_mem' {b} h v := by
    have := (evG v b).invertible
    rw [map_inv, Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular (h v)

theorem tri_mem (h : B.IsTri X b g t) : b ∈ blockParabolicSubgroup₃ B := fun v => (isTri_iff.1 h v).1
theorem borel_le_parabolic : BorelIwasawa.borel₂ N K ≤ blockParabolicSubgroup₃ B := fun _ h v _ _ l => congrArg (ev v) (h (lab_lt_lab_iff.1 l).1)

theorem isClosed_parabolic : IsClosed (blockParabolicSubgroup₃ B : Set (GA K N)) := by
  change IsClosed {b : GA K N | ∀ v i j, lab B v j < lab B v i → ev v (b.val i j) = 0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun i => isClosed_biInter fun j _ =>
    isClosed_eq (Continuous.comp (g := ev v) (RestrictedProduct.continuous_eval v) (Units.continuous_val.matrix_elem i j)) continuous_const

theorem mem_borel_iff_of_isTri (h : B.IsTri X b g t) : b ∈ BorelIwasawa.borel₂ N K ↔ g ∈ BorelIwasawa.borel₂ M K := by
  constructor <;> refine fun m i j (l : j < i) => ArtinSoluble.Z.K.Ad.ev_ext fun v => ?_
  · by_cases hv : v ∈ B.V
    · rw [← h.block v hv, @m (B.idx v i) (B.idx v j) (idx_mono B v l)]
    · exact (congrFun₂ ((isTri_iff.1 h v).2.1.trans (if_neg hv)) i j).trans (Matrix.one_apply_ne l.ne')
  · by_cases k : B.Has v i ∧ B.Has v j
    · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := k.imp exists_idx exists_idx
      rw [h.block v k.1.1, m ((idx_mono B v).lt_iff_lt.1 l)]
    · exact tri_mem h v (lab_lt_lab_iff.2 ⟨l, k⟩)

theorem glue {G : Type} [Group G] [TopologicalSpace G] [ContinuousInv G] (fin : T.Finite) (f : Pl K → G → Mat K N N) (c : ∀ v, Continuous (f v))
    (φ : ∀ v : Pl K, G →* Matrix (Fin N) (Fin N) (v.adicCompletion K)) (e : ∀ v x, φ v x = if v ∈ T then (f v x).map (ev v) else 1) :
    ∃ π : G →* GA K N, Continuous π ∧ ∀ v x, (evG v (π x)).val = φ v x := by
  obtain ⟨F, c, k⟩ : ∃ F : G → Mat K N N, Continuous F ∧ ∀ v x, (F x).map (ev v) = φ v x :=
    ⟨fun x => 1 + ∑ v ∈ fin.toFinset, idem {v} • (f v x - 1), by fun_prop, fun v x => by
      rw [← RingHom.mapMatrix_apply, map_add, map_sum, map_one]
      by_cases h : v ∈ T <;> simp [map_idem_smul, e, h, Matrix.map_sub]⟩
  exact ⟨MonoidHom.toHomUnits ⟨⟨F, mat_ext (by simp [k])⟩, fun _ _ => mat_ext (by simp [k])⟩, continuous_of_val c, k⟩

variable (X) (fin : B.V.Finite)

include fin in
theorem exists_proj : ∃ (π : blockParabolicSubgroup₃ B →* GA K M) (τ : blockParabolicSubgroup₃ B →* Fin N → (Af K)ˣ), Continuous π ∧ Continuous τ ∧ ∀ b : blockParabolicSubgroup₃ B, B.IsTri X b (π b) (τ b) := by
  have c : Continuous fun b : blockParabolicSubgroup₃ B => b.1.val := Units.continuous_val.comp continuous_subtype_val
  obtain ⟨π, cπ, e⟩ := glue fin (fun v (b : blockParabolicSubgroup₃ B) => b.1.val.submatrix (B.idx v) (B.idx v)) (fun _ => c.matrix_submatrix _ _)
    (fun v => ⟨⟨fun b => bl B v (evG v b.1).val, by simp⟩, fun a b => by simp [blockPart_mul (a.2 v) (b.2 v)]⟩) fun _ _ => rfl
  have key (i : Fin N) : ∃ d : blockParabolicSubgroup₃ B →* (Af K)ˣ, Continuous d ∧ ∀ v b, (evU v (d b)).val = dl B v (evG v b.1).val i := by
    obtain ⟨F, c, k⟩ : ∃ F : blockParabolicSubgroup₃ B → Af K, Continuous F ∧ ∀ v b, ev v (F b) = dl B v (evG v b.1).val i :=
      ⟨fun b => 1 + idem {v | ¬ B.Has v i} * (b.1.val i i - 1), continuous_const.add (continuous_const.mul ((c.matrix_elem i i).sub continuous_const)),
        fun v b => by by_cases h : B.Has v i <;> simp [dl, h, ArtinSoluble.Z.K.Ad.ev_idem, val_evalGL]⟩
    exact ⟨MonoidHom.toHomUnits ⟨⟨F, ArtinSoluble.Z.K.Ad.ev_ext (by simp [k])⟩, fun a b => ArtinSoluble.Z.K.Ad.ev_ext fun v => by simp [k, diagonalEntry_mul₂ (a.2 v) (b.2 v)]⟩,
      continuous_of_val c, k⟩
  choose d cd k using key
  refine ⟨π, .pi fun i => (mix X.P).comp ((d i)⁻¹.prod (d i)), cπ, continuous_pi fun i => (continuous_mix X.P).comp ((cd i).inv.prodMk (cd i)),
    fun b => isTri_iff.2 fun v => ⟨b.2 v, e v b, fun i => ?_⟩⟩
  by_cases h : v ∈ X.P <;> simp [nv, h, k]

include fin in
theorem exists_tri (h : b ∈ blockParabolicSubgroup₃ B) : ∃ g t, B.IsTri X b g t := let ⟨_, _, _, _, k⟩ := exists_proj X fin; ⟨_, _, k ⟨b, h⟩⟩

include fin in
theorem exists_levi : ∃ ι : GA K M →* GA K N, Continuous ι ∧ ∀ g, ι (part B.V g) = ι g ∧ B.IsTri X (ι g) (part B.V g) 1 := by
  let L (A : Type) [CommRing A] (v) := (1 : Matrix (Fin N) (Fin N) A).submatrix id (B.idx v)
  let L' (A : Type) [CommRing A] (v) := (1 : Matrix (Fin N) (Fin N) A).submatrix (B.idx v) id
  have key (v : Pl K) : ∃ φ : GA K M →* Matrix (Fin N) (Fin N) (v.adicCompletion K),
      ∀ g, φ g = 1 + L (v.adicCompletion K) v * ((evG v g).val - 1) * L' (v.adicCompletion K) v := by
    refine ⟨⟨⟨fun g => 1 + L (v.adicCompletion K) v * ((evG v g).val - 1) * L' (v.adicCompletion K) v, ?_⟩, fun a b => ?_⟩, fun _ => rfl⟩
    · simp
    have e (m : Matrix (Fin M) (Fin N) (v.adicCompletion K)) : L' (v.adicCompletion K) v * (L (v.adicCompletion K) v * m) = m := by
      rw [← Matrix.mul_assoc, ← Matrix.submatrix_mul _ _ _ _ _ bijective_id, mul_one, Matrix.submatrix_one _ (idx_mono B v).injective, Matrix.one_mul]
    simp only [map_mul, Units.val_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, e]
    abel
  choose φ hφ using key
  obtain ⟨ι, c, e⟩ := glue fin (fun v (g : GA K M) => 1 + L (Af K) v * (g.val - 1) * L' (Af K) v)
    (fun _ => continuous_const.add ((continuous_const.matrix_mul (Units.continuous_val.sub continuous_const)).matrix_mul continuous_const))
    (fun v => if v ∈ B.V then φ v else 1) fun v g => by
      split_ifs <;> simp [hφ, Matrix.map_add, Matrix.map_sub, L, L', ← Matrix.submatrix_map, val_evalGL]
  refine ⟨ι, c, fun g => ⟨ga_ext fun v => Units.ext (by by_cases h : v ∈ B.V <;> simp [e, h, hφ]), isTri_iff.2 fun v => ?_⟩⟩
  by_cases h : v ∈ B.V
  swap; · simp [e, h, Matrix.blockTriangular_one]
  have out (i j : Fin N) (n : ¬ (B.Has v i ∧ B.Has v j)) : φ v g i j = (1 : Matrix (Fin N) (Fin N) (v.adicCompletion K)) i j := by
    rcases not_and_or.1 n with n | n
    · simp [hφ, Matrix.mul_apply, L, fun k => show i ≠ B.idx v k from fun e => n (e ▸ has_idx h k)]
    · simp [hφ, Matrix.mul_apply, L', fun k => show B.idx v k ≠ j from fun e => n (e ▸ has_idx h k)]
  rw [e, if_pos h]
  refine ⟨fun i j l => (out i j (lab_lt_lab_iff.1 l).2).trans (Matrix.one_apply_ne (lab_lt_lab_iff.1 l).1.ne'), Matrix.ext fun i j => ?_, fun i => ?_⟩
  · simp [h, bl, hφ, Matrix.mul_apply, L, L', Matrix.one_apply, (idx_mono B v).injective.eq_iff]
  · by_cases k : B.Has v i <;> simp [dl, k, out]

variable [Fact p.Prime] [Algebra ℤ_[p] R] {δ : Fin N → (Af K)ˣ →* Rˣ}

variable (R B) in
def nu : GA K M →* Rˣ := ∏ᶠ v ∈ B.V, (eps p {v} R).comp X.cls ^ if v ∈ X.P then B.o v else N - M - B.o v

theorem nu_eq : nu R X B g = ∏ v ∈ fin.toFinset, eps p {v} R (X.cls g) ^ if v ∈ X.P then B.o v else N - M - B.o v := by
  rw [nu, finprod_mem_eq_finite_toFinset_prod _ fin, MonoidHom.finsetProd_apply]; rfl

theorem wt_part : X.wt T δ (fun i => part Q (t i)) = X.wt (T ∩ Q) δ t := by simp [Side.wt, part_part]

theorem wt_split (le : Q ⊆ T) : X.wt T δ t = X.wt Q δ t * X.wt (T \ Q) δ t := by
  have : t = (fun i => part Q (t i)) * fun i => part Qᶜ (t i) := funext fun i => (part_mul_compl Q _).symm
  conv_lhs => rw [this, map_mul, wt_part, wt_part, Set.inter_eq_right.2 le]
  rfl

theorem wt_prod (s : Finset (Pl K)) : X.wt s δ t = ∏ v ∈ s, X.wt {v} δ t := by
  induction s using Finset.induction with
  | empty => simp [Side.wt]
  | insert v s n ih => rw [Finset.prod_insert n, wt_split X (Q := {v}) (by simp), ← ih]; simp [n]

theorem wt_smooth (nil : IsNilpotent (p : R)) (sm : ∀ i, IsLocallyConstant (δ i ∘ part T)) : IsLocallyConstant (X.wt T δ) := by
  have e (S : Set (Pl K)) (n : ℕ) := ((eps_smooth S nil).comp_continuous (continuous_part T)).comp (· ^ n)
  refine Finset.prod_induction _ (fun f : _ →* Rˣ => IsLocallyConstant f) (fun _ _ a b => a.mul b) .one fun i _ => ?_
  exact (((sm i).mul (e X.P i)).mul (e X.Pᶜ i.rev)).inv.comp_continuous (continuous_apply i)

include fin

theorem nu_part : nu R X B (part B.V g) = nu R X B g := by
  rw [nu_eq X fin, nu_eq X fin]
  exact Finset.prod_congr rfl fun v h => by
    simp only [eps, MonoidHom.comp_apply, cls_part, part_part, Set.singleton_inter_of_mem (fin.mem_toFinset.1 h)]

theorem nu_smooth (nil : IsNilpotent (p : R)) : IsLocallyConstant (nu R X B) := by
  rw [nu, finprod_mem_eq_finite_toFinset_prod _ fin]
  refine Finset.prod_induction _ (fun f : _ →* Rˣ => IsLocallyConstant f) (fun _ _ a b => a.mul b) .one fun v _ => ?_
  exact ((eps_smooth {v} nil).comp_continuous (continuous_cls X)).comp (· ^ if v ∈ X.P then B.o v else N - M - B.o v)

theorem wt_block (le : B.V ⊆ T) {δ' : Fin M → (Af K)ˣ →* Rˣ} (e : ∀ v ∈ B.V, ∀ i a, δ' i (part {v} a) = δ (B.idx v i) (part {v} a))
    (h : B.IsTri X b g t) (hb : X.IsTri b u) {t'} (hg : X.IsTri g t') : nu R X B g * X.wt T δ u = X.wt T δ t * X.wt B.V δ' t' := by
  obtain ⟨s, rfl⟩ := mul_left_surjective t u
  have dg (v k) : ev v (b.val k k) = nv X v (t k * s k) := by rw [hb k k le_rfl, ev_nat, if_pos rfl]; rfl
  have out {v} {k : Fin N} (n : ¬ B.Has v k) : evU v (s k) = 1 := by
    simpa [dg, ev_nat, localValue_eq_iff] using h.tri v k k le_rfl (n ·.1)
  have ins {v} (m : v ∈ B.V) (i) : evU v (s (B.idx v i)) = evU v (t' i) := by
    simpa [dg, hg i i le_rfl, ev_nat, localValue_eq_iff, show evU v (t (B.idx v i)) = 1 from Units.ext (h.one v _ (has_idx m i))] using h.block v m i i
  have : (fun i => part B.V (s i)) = s := funext fun i => idele_ext fun v => by
    rw [evalUnits_part, ite_eq_left_iff]; exact fun n => (out (n ·.1)).symm
  rw [map_mul, mul_left_comm, mul_right_inj, ← this, wt_part, Set.inter_eq_right.2 le, ← fin.coe_toFinset, wt_prod, wt_prod, nu_eq X fin,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v m => ?_
  rw [fin.mem_toFinset] at m
  have pt {x y : (Af K)ˣ} (e : evU v x = evU v y) : part {v} x = part {v} y := idele_ext fun w => by rcases eq_or_ne w v with rfl | n <;> simp [*]
  have ep (A : Set (Pl K)) (x) : eps p A R (part {v} x) = if v ∈ A then eps p {v} R x else 1 := by by_cases h : v ∈ A <;> simp [eps, part_part, h]
  simp only [Side.wt, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
  rw [← Fintype.prod_of_injective _ (idx_mono B v).injective _ _ (fun k n => ?_) fun _ => rfl]
  swap; · rw [pt ((out (n <| exists_idx ·)).trans (map_one _).symm), map_one, map_one]
  rw [BorelIwasawa.cls_tri X hg, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have r : (B.idx v i).rev.1 = N - M - B.o v + i.rev.1 := by have := B.le v; simp only [Fin.val_rev, Blk.idx]; omega
  simp only [MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, pt (ins m i), ep, e v m, r, show (B.idx v i).1 = B.o v + i from rfl]
  by_cases k : v ∈ X.P <;> simp only [k, Set.mem_compl_iff, if_true, if_false, not_true, not_false_iff, one_pow, mul_one] <;> group

end ArtinAllFields.EF.Sh.Par
