import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.SmallExtensions
noncomputable section
namespace ArtinAllFields.Gal.Pres
variable {p n : ℕ} {R R' D D' : Type} [CommRing R] [CommRing R'] {t t' : Fin n → R} {g h g' h' z w : El n R} {I J 𝔪 : Ideal R}
  (f : R →+* R')

scoped instance : AddCommGroup (El n R) :=
  (⟨fun g => (g.y, g.e), fun g => ⟨g.1, g.2⟩, fun _ => rfl, fun _ => rfl⟩ : El n R ≃ Mat n R × (Fin n → R)).addCommGroup
@[simp] theorem add_y : (g + h).y = g.y + h.y := rfl
@[simp] theorem add_e : (g + h).e = g.e + h.e := rfl
@[simp] theorem sub_y : (g - h).y = g.y - h.y := rfl
@[simp] theorem sub_e : (g - h).e = g.e - h.e := rfl
@[simp] theorem neg_y : (-g).y = -g.y := rfl
@[simp] theorem neg_e : (-g).e = -g.e := rfl
@[simp] theorem zero_y : (0 : El n R).y = 0 := rfl
@[simp] theorem zero_e : (0 : El n R).e = 0 := rfl
theorem matrixVectorPair_map_add : (g + h).map f = g.map f + h.map f := by ext <;> simp
theorem firstOrderGroup_map_sub : (g - h).map f = g.map f - h.map f := by ext <;> simp

def el (I : Ideal R) : AddSubgroup (El n R) where
  carrier := {z | (∀ i k, z.y i k ∈ I) ∧ ∀ j, z.e j ∈ I}
  zero_mem' := by simp
  add_mem' a b := ⟨fun i k => I.add_mem (a.1 i k) (b.1 i k), fun j => I.add_mem (a.2 j) (b.2 j)⟩
  neg_mem' a := ⟨fun i k => I.neg_mem (a.1 i k), fun j => I.neg_mem (a.2 j)⟩

theorem mem_idealElements_iff : z ∈ el I ↔ (∀ i k, z.y i k ∈ I) ∧ ∀ j, z.e j ∈ I := .rfl
theorem idealElements_mono (l : I ≤ J) (a : z ∈ el I) : z ∈ el J := ⟨fun i k => l (a.1 i k), fun j => l (a.2 j)⟩
theorem mem_idealElements_bot : z ∈ el ⊥ ↔ z = 0 := ⟨fun a => El.ext (Matrix.ext a.1) (funext a.2), fun e => e ▸ zero_mem _⟩
theorem mem_el_comap_iff {I : Ideal R'} : z ∈ el (I.comap f) ↔ z.map f ∈ el I := .rfl
theorem mem_el_ker_iff_map_eq_zero : z ∈ el (RingHom.ker f) ↔ z.map f = 0 := (mem_el_comap_iff f).trans mem_idealElements_bot
theorem sub_ker : g - h ∈ el (RingHom.ker f) ↔ g.map f = h.map f := by rw [mem_el_ker_iff_map_eq_zero, firstOrderGroup_map_sub, sub_eq_zero]
theorem res_iff : g - 1 ∈ el I ↔ g.map (Ideal.Quotient.mk I) = 1 := by
  rw [← El.map_one (Ideal.Quotient.mk I), ← sub_ker, Ideal.mk_ker]
theorem res_comap {I : Ideal R'} : g - 1 ∈ el (I.comap f) ↔ g.map f - 1 ∈ el I := by rw [mem_el_comap_iff, firstOrderGroup_map_sub, El.map_one]
theorem res_map (a : g - 1 ∈ el I) : g.map f - 1 ∈ el (I.map f) := (res_comap f).1 (idealElements_mono Ideal.le_comap_map a)

def twist (k y : Mat n R) (j : Fin n) : R := k j.succ j.castSucc * y j.castSucc j.succ - k j.castSucc j.succ * y j.succ j.castSucc

section
variable (hJ : ∀ a ∈ 𝔪, ∀ z ∈ J, a * z = 0)
include hJ

theorem first_order (ht : ∀ j, t j - t' j ∈ 𝔪) (hg : g - g' ∈ el 𝔪) (hh : h - h' ∈ el 𝔪) (hz : z ∈ el J) (hw : w ∈ el J) :
    groupLaw₂ t (g + z) (h + w) - groupLaw₂ t g h = groupLaw₂ t' (g' + z) (h' + w) - groupLaw₂ t' g' h' := by
  let B : Subring (Fin 4 → R) :=
    { carrier := {x | x 1 - x 0 = x 3 - x 2 ∧ x 1 - x 0 ∈ J ∧ x 0 - x 2 ∈ 𝔪}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun a b => by
        simp only [Set.mem_setOf_eq, Pi.add_apply, add_sub_add_comm]
        exact ⟨by rw [a.1, b.1], add_mem a.2.1 b.2.1, add_mem a.2.2 b.2.2⟩
      neg_mem' := fun a => by
        simp only [Set.mem_setOf_eq, Pi.neg_apply, ← neg_sub']
        exact ⟨by rw [a.1], neg_mem a.2.1, neg_mem a.2.2⟩
      mul_mem' := fun {x y} a b => ⟨by
        simp only [Pi.mul_apply]
        rw [sub_eq_iff_eq_add.1 a.1.symm, sub_eq_iff_eq_add.1 b.1.symm]
        linear_combination hJ _ a.2.2 _ b.2.1 + hJ _ b.2.2 _ a.2.1, J.mul_sub_mul_mem a.2.1 b.2.1, 𝔪.mul_sub_mul_mem a.2.2 b.2.2⟩ }
  let π (i : Fin 4) : B →+* R := (Pi.evalRingHom _ i).comp B.subtype
  let c (a a' z : R) (h : a - a' ∈ 𝔪) (hz : z ∈ J) : B := ⟨![a, a + z, a', a' + z], by simp, by simpa, h⟩
  have ex {g g' z : El n R} (a : g - g' ∈ el 𝔪) (b : z ∈ el J) :
      ∃ G : El n B, G.map (π 0) = g ∧ G.map (π 1) = g + z ∧ G.map (π 2) = g' ∧ G.map (π 3) = g' + z :=
    ⟨⟨.of fun i k => c _ _ _ (a.1 i k) (b.1 i k), fun j => c _ _ _ (a.2 j) (b.2 j)⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨G, hG⟩ := ex hg hz
  obtain ⟨H, hH⟩ := ex hh hw
  obtain ⟨T, hT⟩ : ∃ T : Fin n → B, π 0 ∘ T = t ∧ π 1 ∘ T = t ∧ π 2 ∘ T = t' ∧ π 3 ∘ T = t' :=
    ⟨fun j => ⟨![t j, t j, t' j, t' j], by simp, by simp, ht j⟩, rfl, rfl, rfl, rfl⟩
  have (G : El n B) : G.map (π 1) - G.map (π 0) = G.map (π 3) - G.map (π 2) :=
    El.ext (Matrix.ext fun i k => (G.y i k).2.1) (funext fun j => (G.e j).2.1)
  simpa only [map_groupMul, hG, hH, hT] using this (groupLaw₂ T G H)

theorem groupMul_add_left (hg : g - 1 ∈ el 𝔪) (hh : h - 1 ∈ el 𝔪) (hz : z ∈ el J) : groupLaw₂ t (g + z) h = groupLaw₂ t g h + z := by
  simpa [sub_eq_iff_eq_add'] using first_order hJ (t := t) (t' := t) (by simp) hg hh hz (zero_mem _)

theorem groupMul_add_add (le : J ≤ 𝔪) (hg : g - 1 ∈ el 𝔪) (hh : h - 1 ∈ el 𝔪) (hz : z ∈ el J) (hw : w ∈ el J) :
    groupLaw₂ t (g + z) (h + w) = groupLaw₂ t g h + z + w := by
  have : g + z - 1 ∈ el 𝔪 := add_sub_right_comm g z 1 ▸ add_mem hg (idealElements_mono le hz)
  rw [← groupMul_add_left hJ hg hh hz]
  simpa [sub_eq_iff_eq_add'] using first_order hJ (t := t) (t' := t) (by simp) this hh (zero_mem _) hw

theorem p_smul (hp : (p : R) ∈ 𝔪) (hz : z ∈ el J) : p • z = 0 :=
  El.ext (Matrix.ext fun i k => (nsmul_eq_mul p (z.y i k)).trans (hJ _ hp _ (hz.1 i k)))
    (funext fun j => (nsmul_eq_mul p (z.e j)).trans (hJ _ hp _ (hz.2 j)))

omit hJ in
theorem twist_mem (k : Mat n R) (hz : z ∈ el J) : ⟨z.y, twist k z.y⟩ ∈ el J :=
  ⟨hz.1, fun _ => J.sub_mem (J.mul_mem_left _ (hz.1 _ _)) (J.mul_mem_left _ (hz.1 _ _))⟩

theorem groupMul_one_add_comm_twist (ht : ∀ j, t j ∈ 𝔪) {s : Bool} {k : Mat n R} (hk : IsUni s k) (hz : z ∈ el J) (hy : ∀ i l, ¬ Out s i l → z.y i l = 0)
    (he : z.e = 0) : groupLaw₂ t ⟨k, 0⟩ (1 + z) = groupLaw₂ t (1 + ⟨z.y, twist k z.y⟩) ⟨k, 0⟩ := by
  have r (g : El n R) : g - g ∈ el 𝔪 := by simp
  have a := first_order hJ (t := t) (t' := 0) (by simpa) (r ⟨k, 0⟩) (r 1) (zero_mem _) hz
  have b := first_order hJ (t := t) (t' := 0) (by simpa) (r 1) (r ⟨k, 0⟩) (twist_mem k hz) (zero_mem _)
  simp only [add_zero, groupMul_one, one_groupMul, sub_left_inj] at a b
  rw [a, b]
  clear a b
  refine El.ext ?_ (funext fun j => ?_)
  · simp only [groupMul_y_eq_algebraMul, add_y, El.one_y, orderMul_add, add_orderMul, orderMul_one, one_orderMul]
    congr 1; ext i l
    rw [orderMul_apply, orderMul_apply, Fintype.sum_eq_single i, Fintype.sum_eq_single l]
    · simp [hk.2]
    · intro m ne
      by_cases a : Out s m l; · simp [hk.1 _ _ a]
      by_cases b : Out s i m; swap; · simp [hy _ _ b]
      rw [cst_zero, if_neg, zero_mul, zero_mul]
      cases s <;> simp [Out] at a b <;> omega
    · intro m ne
      by_cases a : Out s i m; · simp [hk.1 _ _ a]
      by_cases b : Out s m l; swap; · simp [hy _ _ b]
      rw [cst_zero, if_neg, zero_mul, zero_mul]
      cases s <;> simp [Out] at a b <;> omega
  · have d (i) : z.y i i = 0 := hy i i (by simp [Out])
    have ne : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
    simp [groupLaw₂, defect_zero, minor_zero, he, hk.2, d, twist, ne, ne.symm]; ring
end

variable (t) in
def groupBaseChange₂ : TriangularMonoid t →* TriangularMonoid (f ∘ t) := ⟨⟨El.map f, El.map_one f⟩, map_groupMul t f⟩

theorem Nil.exists_pow_eq_one_of_residually_trivial (h : Nil p 𝔪) (t : Fin n → R) : ∃ a : ℕ, ∀ g : El n R, g - 1 ∈ el 𝔪 → TriangularMonoid.of t g ^ p ^ a = 1 := by
  obtain ⟨⟨k, e⟩, hp⟩ := h
  replace e : 𝔪 ^ (k + 1) = ⊥ := by simp [pow_succ, e]
  refine ⟨k, fun g hg => ?_⟩
  induction k generalizing R with
  | zero => rw [zero_add, pow_one] at e; rw [e, mem_idealElements_bot, sub_eq_zero] at hg; simp [hg]
  | succ k ih =>
    let f := Ideal.Quotient.mk (𝔪 ^ (k + 1))
    have hJ : ∀ a ∈ 𝔪, ∀ z ∈ 𝔪 ^ (k + 1), a * z = 0 := fun a ha z hz => e.le (pow_succ' 𝔪 _ ▸ Ideal.mul_mem_mul ha hz)
    obtain ⟨x, hx⟩ := (TriangularMonoid.of t).surjective (TriangularMonoid.of t g ^ p ^ k)
    have : groupBaseChange₂ t f (TriangularMonoid.of t x) = 1 := by
      rw [hx, map_pow]
      exact ih (𝔪 := 𝔪.map f) (f ∘ t) (Ideal.mem_map_of_mem f hp) (by rw [← Ideal.map_pow, Ideal.map_quotient_self]) _ (res_map f hg)
    have m : x - 1 ∈ el (𝔪 ^ (k + 1)) := res_iff.2 this
    have (i : ℕ) : TriangularMonoid.of t x ^ i = TriangularMonoid.of t (1 + i • (x - 1)) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, ih, ← TriangularMonoid.of_groupMul, groupMul_add_left hJ (by simp) (idealElements_mono (Ideal.pow_le_self (by omega)) m) (nsmul_mem m i), one_groupMul, succ_nsmul]
        congr 1; abel
    rw [pow_succ, pow_mul, ← hx, this, p_smul hJ hp m, add_zero, TriangularMonoid.of_one]

variable {s : Bool} {a c : Fin (n + 1)}

def Adm (s : Bool) (a c : Fin (n + 1)) : Prop := a = c ∨ if s then a.1 + 1 = c.1 else c.1 + 1 = a.1

variable (a c) in
def proj : El n R →+ El n R := .mk' (fun g => ⟨.of fun i k => if i = k ∨ i = a ∧ k = c then g.y i k else 0, g.e⟩) fun g h => by
  ext <;> simp [ite_add_ite]

theorem proj_y (i k) : (proj a c g).y i k = if i = k ∨ i = a ∧ k = c then g.y i k else 0 := rfl
@[simp] theorem proj_diag (i) : (proj a c g).y i i = g.y i i := by simp [proj_y]
@[simp] theorem proj_root : (proj a c g).y a c = g.y a c := by simp [proj_y]
@[simp] theorem proj_e : (proj a c g).e = g.e := rfl
theorem proj_eq : proj a c g = proj a c h ↔ (∀ i, g.y i i = h.y i i) ∧ g.y a c = h.y a c ∧ g.e = h.e := by
  refine ⟨fun e => ⟨fun i => by simpa using congrArg (·.y i i) e, by simpa using congrArg (·.y a c) e, by simpa using congrArg (·.e) e⟩,
    fun e => El.ext (Matrix.ext fun i k => ?_) e.2.2⟩
  simp only [proj_y]; grind
@[simp] theorem proj_proj : proj a c (proj a c g) = proj a c g := proj_eq.2 (by simp)
@[simp] theorem proj_one : proj a c (1 : El n R) = 1 := by ext <;> simp +contextual [proj_y]
theorem proj_eq_one : proj a c g = 1 ↔ (∀ i, g.y i i = 1) ∧ g.y a c = (1 : Mat n R) a c ∧ g.e = 0 := by
  simpa using proj_eq (a := a) (c := c) (g := g) (h := 1)
theorem map_proj : (proj a c g).map f = proj a c (g.map f) := by ext <;> simp [proj_y, apply_ite f]
theorem proj_mem (hz : z ∈ el I) : proj a c z ∈ el I := ⟨fun i k => by rw [proj_y]; split_ifs; exacts [hz.1 i k, zero_mem _], hz.2⟩

theorem Adm.proj_tri (H : Adm s a c) (g : El n R) : (proj a c g).y ∈ tri n R s := fun i k o => by
  rw [proj_y, if_neg]; cases s <;> simp [Adm, Out] at H o <;> omega

theorem Adm.triangularAlgebraMul_apply (H : Adm s a c) {x y : Mat n R} (hx : x ∈ tri n R s) (hy : y ∈ tri n R s) :
    triangularAlgebraMul t x y a c = if a = c then x a a * y a a else x a a * y a c + x a c * y c c := by
  split_ifs with e
  · rw [← e, (triangularAlgebraMul_mem_triangular t hx hy).2]
  rw [triangularAlgebraMul_eq_mul_of_triangular t hx hy, Matrix.mul_apply]
  refine Fintype.sum_eq_add a c e fun m ne => ?_
  obtain o | o : Out s a m ∨ Out s m c := by cases s <;> simp [Adm, Out] at H ⊢ <;> omega
  · simp [hx _ _ o]
  · simp [hy _ _ o]

theorem Adm.proj_groupMul (H : Adm s a c) (hg : g.y ∈ tri n R s) (hh : h.y ∈ tri n R s) :
    proj a c (groupLaw₂ t g h) = groupLaw₂ t (proj a c g) (proj a c h) := by
  have g' := H.proj_tri g
  have h' := H.proj_tri h
  trans proj a c (groupLaw₂ t (proj a c g) (proj a c h))
  · simp [proj_eq, groupLaw₂, triangularAlgebraMul_mem_triangular t hg hh, triangularAlgebraMul_mem_triangular t g' h', H.triangularAlgebraMul_apply, defect_tri t hg hh, defect_tri t g' h',
      minor_tri t hg, minor_tri t hh, minor_tri t g', minor_tri t h', hg, hh, g', h']
  refine El.ext (Matrix.ext fun i k => ?_) rfl
  rw [proj_y, ite_eq_left_iff, groupMul_y_eq_algebraMul, orderMul_apply]
  refine fun ne => (Finset.sum_eq_zero fun m _ => ?_).symm
  simp only [proj_y]
  split_ifs <;> first | ring1 | omega

theorem Adm.comm (H : Adm s a c) (hg : g.y a a = g.y c c) (hh : h.y a a = h.y c c) :
    groupLaw₂ t (proj a c g) (proj a c h) = groupLaw₂ t (proj a c h) (proj a c g) := by
  have g' := H.proj_tri g
  have h' := H.proj_tri h
  rw [← proj_proj (g := g), ← proj_proj (g := h), ← H.proj_groupMul g' h', ← H.proj_groupMul h' g', proj_eq]
  refine ⟨fun i => ?_, ?_, funext fun j => ?_⟩
  · simp [triangularAlgebraMul_mem_triangular t g' h', triangularAlgebraMul_mem_triangular t h' g', mul_comm]
  · simp [H.triangularAlgebraMul_apply, g', h', hg, hh, mul_comm, add_comm]
  · simp only [groupLaw₂, defect_tri t g' h', defect_tri t h' g']; ring

variable [Group D] [TopologicalSpace D] {x : D → El n R}

structure IsHom (t : Fin n → R) (𝔪 : Ideal R) (x : D → El n R) : Prop where
  one : x 1 = 1
  mul : ∀ g h, x (g * h) = groupLaw₂ t (x g) (x h)
  lc : IsLocallyConstant x
  res : ∀ g, x g - 1 ∈ el 𝔪

def IsHom.hom (H : IsHom t 𝔪 x) : D →* TriangularMonoid t := ⟨⟨fun g => TriangularMonoid.of t (x g), H.one⟩, H.mul⟩
theorem IsHom.sub (H : IsHom t 𝔪 x) (K : Subgroup D) : IsHom t 𝔪 fun g : K => x g :=
  ⟨H.one, fun g h => H.mul g h, H.lc.comp_continuous continuous_subtype_val, fun g => H.res g⟩
theorem uni_map {k : Mat n R} (hk : IsUni s k) : IsUni s (k.map f) := ⟨fun i l o => by simp [hk.1 i l o], fun i => by simp [hk.2]⟩
theorem IsHom.isHom_unipotentConj (H : IsHom t 𝔪 x) {k : Mat n R} (hk : IsUni s k) : IsHom t 𝔪 fun g => unipotentConj t k (x g) :=
  ⟨by rw [H.one, hk.uconj_one], fun g h => by rw [H.mul, hk.uconj_gmul_distrib], H.lc.comp (Gal.unipotentConj t k),
    fun g => by rw [res_iff, map_uconj, res_iff.1 (H.res g), (uni_map _ hk).uconj_one]⟩
theorem IsHom.proj (H : IsHom t 𝔪 x) (A : Adm s a c) (tr : ∀ g, (x g).y ∈ tri n R s) : IsHom t 𝔪 fun g => proj a c (x g) :=
  ⟨by simp [H.one], fun g h => by rw [H.mul, A.proj_groupMul (tr g) (tr h)], H.lc.comp _,
    fun g => by simpa using proj_mem (a := a) (c := c) (H.res g)⟩

end ArtinAllFields.Gal.Pres
