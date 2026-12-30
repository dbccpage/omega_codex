import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.DirectSum
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Lift
noncomputable section
namespace ArtinAllFields.Kron.AffineCocycles
open Matrix Filter Topology
open ArtinSoluble.Z.K (Af Pl idem)
variable {E J A : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [CommRing A] {P : Set (Pl E)} (χ : Eˣ →* A)

def heis (ξ w : J → E) (z : E) : Matrix (Bool ⊕ J) (Bool ⊕ J) E :=
  fromBlocks (.of fun k l => cond k (cond l 1 z) (cond l 0 1)) (.of fun k j => cond k (ξ j) 0) (.of fun j k => cond k 0 (w j)) 1

theorem heis_mul (ξ w ξ' w' : J → E) (z z') : heis ξ w z * heis ξ' w' z' = heis (ξ' + ξ) (w + w') (z' + z + ξ ⬝ᵥ w') := by
  ext ((_ | _) | i) ((_ | _) | j) <;> simp [heis, Matrix.mul_apply, Matrix.one_apply, dotProduct]
@[simp] theorem heis_zero : heis (0 : J → E) 0 0 = 1 := by ext ((_ | _) | i) ((_ | _) | j) <;> simp [heis, Matrix.one_apply]

section
variable (a b : E) {t t' : Rat E J} {F : Submodule E (J → E)}
def uni (t : Rat E J) : GL (Bool ⊕ J) E :=
  ⟨heis (-(a • t.1)) (b • t.2) 0, heis (a • t.1) (-(b • t.2)) (-((a • t.1) ⬝ᵥ (b • t.2))), by simp [heis_mul], by simp [heis_mul]⟩

theorem uni_val : (uni a b t).val = heis (-(a • t.1)) (b • t.2) 0 := rfl
theorem uni_inv (h : t ∈ along F) : (uni a b t)⁻¹.val = heis (a • t.1) (-(b • t.2)) 0 := by simp [uni, h.1 _ h.2]
@[simp] theorem uni_zero : uni a b (0 : Rat E J) = 1 := Units.ext (by simp [uni_val])
theorem uni_det (h : t ∈ along F) : (uni a b t).det = 1 := Units.ext <| by
  rw [GeneralLinearGroup.val_det_apply, uni_val, heis, det_fromBlocks_one₂₂, ← det_submatrix_equiv_self finTwoEquiv, det_fin_two]
  simp [finTwoEquiv, Matrix.mul_apply]

def up (γ : GL J E) : GL (Bool ⊕ J) E := directSumGL (.refl _) 1 γ
theorem up_val (γ : GL J E) : (up γ).val = fromBlocks 1 0 0 γ.val := rfl
theorem up_det (γ : GL J E) : γ.det = (up γ).det := by simp [up, det_sum]

def corner (q : SquareVertex) : Submodule E (Bool → E) := .pi {k | q k = false} fun _ => ⊥
def big (q : SquareVertex) (v : LVx E J) (t : Rat E J) : LVx E (Bool ⊕ J) := (uni a b t * up v.1, sumSub (.refl _) (corner q) v.2)
def pad (t : Rat E J) : Rat E (Bool ⊕ J) := sumRat (.refl _) 0 t

theorem up_big (γ : GL J E) (q v) : big a b q (actVx γ v) (actRat γ t) = actVx (up γ) (big a b q v t) := by
  refine Prod.ext ?_ (by simp [big, actVx, up, map_sumSub])
  have : up γ * uni a b t = uni a b (actRat γ t) * up γ := by
    have x (j) : ∑ i, (actRat γ t).1 i * γ.val i j = t.1 j := congrFun (show t.1 ᵥ* γ⁻¹.val ᵥ* γ.val = t.1 by simp [-coe_units_inv]) j
    have l (i) : (actRat γ t).2 i = ∑ j, γ.val i j * t.2 j := rfl
    ext ((_ | _) | i) ((_ | _) | j) <;> simp [up_val, uni_val, heis, Matrix.mul_apply, Matrix.one_apply, mul_assoc, mul_left_comm _ b, ← Finset.mul_sum, x, l]
  simp only [big, actVx, ← mul_assoc, this]; simp [mul_assoc, up, mul_directSumGL]

theorem uni_big (q) {v : LVx E J} (h : t ∈ along v.2) (h' : t' ∈ along v.2) : actVx (uni a b t) (big a b q v t') = big a b q v (t' + t) := by
  refine Prod.ext (Units.ext ?_) (Submodule.ext fun f => ?_)
  · simp [big, actVx, ← mul_assoc, uni_val, heis_mul, h.1 _ h'.2, add_comm]
  obtain ⟨x, y, rfl⟩ := exists_sumVec (.refl _) f
  have : (uni a b t)⁻¹.val *ᵥ sumVec (.refl _) (x, y) = sumVec (.refl _) (fun k => x k + cond k (a * t.1 ⬝ᵥ y) 0, y - (b * x false) • t.2) := by
    rw [uni_inv a b h]
    ext ((_ | _) | i) <;> simp [sumVec, heis, mulVec, dotProduct, Matrix.one_apply, Finset.mul_sum, mul_assoc]; ring
  simp only [big, actVx, mem_map_gl, this, mem_sumSub, v.2.sub_mem_iff_left (v.2.smul_mem _ h.2)]
  exact and_congr_left fun m => by simp [h.1 y m]

theorem uni_pad (h : t ∈ along F) (h' : t' ∈ along F) : actRat (uni a b t) (pad t') = pad t' := by
  have x : ∑ i, t.1 i * t'.2 i = 0 := h.1 _ h'.2
  have y : ∑ i, t'.1 i * t.2 i = 0 := h'.1 _ h.2
  rw [actRat, uni_inv a b h, uni_val]
  ext ((_ | _) | i) <;> simp [pad, sumRat, sumVec, heis, mulVec, vecMul, dotProduct, Matrix.one_apply, mul_assoc, mul_left_comm _ b, ← Finset.mul_sum, x, y]

theorem act_uni (h : t ∈ along F) {z : Bool ⊕ J → Af E} (x : idem P * pair t.2 (z ∘ .inr) = 0) (l : idem Pᶜ * pair t.1 (z ∘ .inr) = 0) :
    act P (uni a b t) z = Sum.elim (z ∘ .inl) fun j => z (.inr j) + idem P * algebraMap E _ a * z (.inl true) * algebraMap E _ (t.1 j) +
      idem Pᶜ * algebraMap E _ b * z (.inl false) * algebraMap E _ (t.2 j) := by
  have e := idem_add_compl P
  rw [act, uni_inv a b h, uni_val]
  simp only [pair, Function.comp] at x l
  funext k
  rcases k with (_ | _) | j <;> simp [heis, mulVec, vecMul, dotProduct, Matrix.one_apply, mul_comm (z (.inr _)), mul_assoc, ← Finset.mul_sum]
  · linear_combination z (.inl false) * e - algebraMap E _ b * x
  · linear_combination z (.inl true) * e - algebraMap E _ a * l
  · linear_combination z (.inr j) * e
end

theorem act_up (γ : GL J E) (z) : act P (up γ) z = Sum.elim (z ∘ .inl) (act P γ (z ∘ .inr)) := by
  obtain ⟨x, y, rfl⟩ := exists_sumVec (.refl _) z
  rw [up, act_sum, act_one]; rfl

variable (P) in
structure Aux where
  a : ℕ → E
  b : ℕ → E
  B : ℕ → Set (Af E)
  test i : IsTest (punct P) (B i)
  x : ∀ N ∈ 𝓝 (idem P), ∀ᶠ i in atTop, ∀ y ∈ B i, idem P * algebraMap E _ (a i) * y ∈ N
  l : ∀ N ∈ 𝓝 (idem Pᶜ), ∀ᶠ i in atTop, ∀ y ∈ B i, idem Pᶜ * algebraMap E _ (b i) * y ∈ N

variable (P) in
def view (u : Vx E J) (z : Bool ⊕ J → Af E) : J → Af E := pt P u.2 + z ∘ .inr

variable (J P) in
def two : Site (Vx E J × Rat E J) (J → Af E) A where
  allowed s := (aff J P χ).allowed (s.map Prod.fst) ∧ ∀ u ∈ s, ∀ v ∈ s, u.2 ∈ along v.1.1.2
  dom := .univ
  supp s := (aff J P χ).supp (s.map Prod.fst)
  sym := (Set.range fun γ : GL J E => (Prod.map (Prod.map (actVx γ) (actRat γ)) (actRat γ), act P γ, χ γ.det)) ∪
    Set.range fun t : Rat E J => (Prod.map (Prod.map id (t + ·)) id, (pt P t + ·), 1)

namespace Aux
variable (Z : Aux P) {s : List (Vx E J)} {u u' : Vx E J}

def f (u : Vx E J) (i : ℕ) (w : SquareVertex × Vx E J) : LVx E (Bool ⊕ J) := big (Z.a i) (Z.b i) w.1 w.2.1 (w.2.2 - u.2)
def f₂ (u : Vx E J × Rat E J) (i : ℕ) (w : SquareVertex × Vx E J × Rat E J) : Vx E (Bool ⊕ J) := (Z.f u.1 i (w.1, w.2.1), pad w.2.2)
def D (i : ℕ) : Set (Bool ⊕ J → Af E) := {z | ∀ k, z (.inl k) ∈ Z.B i}

theorem parts {r i z} (o : Over r s) (h : z ∈ stable P ((r.map (Z.f u i)).map Prod.snd)) :
    z ∘ .inl ∈ stable P (r.map (corner ·.1)) ∧ z ∘ .inr ∈ stable P (s.map (·.1.2)) := by
  rw [List.map_map] at h
  exact (stable_sum (.refl _) r (corner ·.1) (·.2.1.2) h).imp id fun k =>
    stable_mono P (List.forall_mem_map.2 fun w a => List.mem_map.2 ⟨_, o w a, rfl⟩) k

theorem move (a : (aff J P χ).allowed s) (hu : u ∈ s) (hu' : u' ∈ s) (U) (c : IsCompact U) (o : IsOpen U) :
    ∀ᶠ i in atTop, ∀ r, Over r s → r ≠ [] → ∀ z ∈ stable P ((r.map (Z.f u i)).map Prod.snd),
      z ∈ Z.D i ∩ view P u ⁻¹' U ↔ act P (uni (Z.a i) (Z.b i) (u.2 - u'.2)) z ∈ Z.D i ∩ view P u' ⁻¹' U := by
  have al := along_all a hu hu'
  have e : pt P u.2 = pt P u'.2 + pt P (u.2 - u'.2) := by simp [pt_sub]
  generalize u.2 - u'.2 = t at *
  have k : ∀ᶠ d in 𝓝 0, ∀ y, y ∈ U ↔ y + d ∈ U := by
    obtain ⟨N, n, h⟩ := compact_open_separated_add_right c o le_rfl
    filter_upwards [n, neg_mem_nhds_zero _ n] with d a b y
    exact ⟨fun m => h ⟨_, m, _, a, rfl⟩, fun m => h ⟨_, m, -d, b, add_neg_cancel_right _ _⟩⟩
  have T := Continuous.tendsto' (f := fun (w : Af E × Af E) j => w.1 * algebraMap E (Af E) (t.1 j) + w.2 * algebraMap E (Af E) (t.2 j) - pt P t j)
    (continuous_pi fun _ => ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)).sub continuous_const) (idem P, idem Pᶜ) 0 (funext fun _ => sub_self _)
  obtain ⟨N, n, N', n', h⟩ := mem_nhds_prod_iff.1 (T k)
  filter_upwards [Z.x N n, Z.l N' n'] with i x l r v _ z m
  have m := (Z.parts v m).2
  rw [act_uni _ _ (al u hu) (m.1 _ (List.forall_mem_map.2 fun v a => (al v a).2)) (m.2 _ (List.forall_mem_map.2 fun v a => (al v a).1))]
  refine and_congr_right fun d => (h (Set.mk_mem_prod (x _ (d true)) (l _ (d false))) (view P u z)).trans (iff_of_eq (congrArg (· ∈ U) (funext fun j => ?_)))
  simp only [view, e, Pi.add_apply, Function.comp, Sum.elim_inr]; ring

theorem f_up (γ : GL J E) (u i) (w : SquareVertex × Vx E J) :
    Z.f (Prod.map (actVx γ) (actRat γ) u) i (w.1, Prod.map (actVx γ) (actRat γ) w.2) = actVx (up γ) (Z.f u i w) := by
  simp [f, ← up_big, actRat_sub]

variable (J) in
theorem lift : Lift (aff J P χ) (lin (Bool ⊕ J) P χ) Z.f Z.D (view P) where
  good := good_aff
  good' := good_lin
  isOpen i := by rw [D, Set.setOf_forall]; exact isClopen_iInter_of_finite fun k => (Z.test i).isClopen.preimage (continuous_apply _)
  cont u := by unfold view; fun_prop
  proper u i K k := ((homeo_split (.refl (Bool ⊕ J))).homeomorph _).isCompact_preimage.2
    ((isCompact_pi_infinite fun _ => (Z.test i).compact).prod ((Homeomorph.addLeft (pt P u.2)).isCompact_preimage.2 k))
  dom u i z a := ((Z.test i).sub (a.1 true)).imp (fun n e => n (congrFun e _)) fun n e => n (congrFun e _)
  allowed _ _ _ _ := trivial
  supp {s u r} a hu o _ i z d m := by
    obtain ⟨m, m'⟩ := Z.parts o m
    refine ⟨fun v hv => ?_, ?_⟩
    · rw [view, add_sub_right_comm, ← pt_sub]
      exact stable_add (pt_mem_stable P (List.mem_map_of_mem hv) (a u hu v hv)) m'
    rintro ⟨k, _ | _, h⟩
    · exact ((Z.test i).sub (d k)).2 (by simpa using m.2 (Pi.single k 1) (List.forall_mem_map.2 fun w a f b => by simpa using b k (h w a)))
    · refine ((Z.test i).sub (d k)).1 ?_
      simpa using m.1 (Pi.single k 1) (List.forall_mem_map.2 fun w a j b => Pi.single_eq_of_ne (by rintro rfl; simp [h w a] at b) _)
  sym := by
    rintro _ (⟨γ, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨_, ⟨up γ, rfl⟩, congrArg χ (up_det γ), Z.f_up γ, by simp [act_up, D], by simp [act_up, view, act_add, act_pt]⟩
    · exact ⟨_, ⟨1, rfl⟩, by simp, fun _ _ _ => by simp [f], by simp, fun _ _ => by simp [view, pt_add, add_assoc]⟩
  base {s u u'} a hu hu' := ⟨_, fun i => ⟨⟨uni (Z.a i) (Z.b i) (u.2 - u'.2), rfl⟩, by simp [uni_det _ _ (a u hu u' hu')], fun w m =>
    (uni_big _ _ _ (along_all a hu hu' _ m) (along_all a m hu _ m)).trans (by simp [f])⟩, Z.move χ a hu hu'⟩

variable (J) in
theorem lift₂ : Lift (two J P χ) (aff (Bool ⊕ J) P χ) Z.f₂ Z.D (view P ·.1) := by
  have l := Z.lift J χ
  have k {u i z} {r : List (SquareVertex × Vx E J × Rat E J)} {s} (a : (two J P χ).allowed s) (o : Over r s) (n : r ≠ []) (m : z ∈ (aff _ P χ).supp (r.map (Z.f₂ u i))) :
      z ∈ stable P (((r.map fun w => (w.1, w.2.1)).map (Z.f u.1 i)).map Prod.snd) := by
    obtain ⟨w, h⟩ := List.exists_mem_of_ne_nil _ n
    have := stable_add (m _ (List.mem_map_of_mem h)) (pt_mem_stable P (List.mem_map_of_mem (List.mem_map_of_mem h))
      (t := (Z.f₂ u i w).2) (along_sum _ along_zero (a.2 _ (o w h) _ (o w h))))
    simp only [sub_add_cancel, List.map_map] at this ⊢; exact this
  refine ⟨⟨fun a b => ⟨good_aff.allowed a.1 (List.map_subset _ b), fun u x v y => a.2 u (b x) v (b y)⟩,
    fun a b n => good_aff.supp a.1 (List.map_subset _ b) (by simpa), ?_⟩, good_aff, l.isOpen, fun _ => l.cont _, fun _ => l.proper _, fun _ _ _ _ => trivial,
    fun a hu o i => ?_, fun a hu o n i z d m => ?_, ?_, fun {s u u'} a hu hu' => ?_⟩
  · rintro _ (⟨γ, rfl⟩ | ⟨t, rfl⟩)
    exacts [l.good.sym _ (.inl ⟨γ, rfl⟩), l.good.sym _ (.inr ⟨t, rfl⟩)]
  · exact List.forall_mem_map.2 fun v x => List.forall_mem_map.2 fun w y => along_sub
      (along_sum _ along_zero (a.2 _ (o v x) _ (o w y))) (along_sum _ along_zero (a.2 _ (o w y) _ (o w y)))
  · simpa only [Face, List.forall_mem_map, two] using l.supp a.1 (List.mem_map_of_mem hu) (o.map _) (by simpa) i z d (k a o n m)
  · rintro _ (⟨γ, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨_, .inl ⟨up γ, rfl⟩, congrArg χ (up_det γ), fun u i w => Prod.ext (Z.f_up γ u.1 i (w.1, w.2.1)) (by simp [f₂, pad, up, actRat_sum]),
        by simp [act_up, D], by simp [act_up, view, act_add, act_pt]⟩
    · exact ⟨_, .inr ⟨0, rfl⟩, rfl, fun _ _ _ => by simp [f, f₂], by simp, fun _ _ => by simp [view, pt_add, add_assoc]⟩
  · have m {u} (h : u ∈ s) := List.mem_map_of_mem (f := Prod.fst) h
    have al {w} (h : w ∈ s) := along_all a.1 (m hu) (m hu') _ (m h)
    exact ⟨_, fun i => ⟨.inl ⟨uni (Z.a i) (Z.b i) (u.1.2 - u'.1.2), rfl⟩, by simp [uni_det _ _ (al hu)], fun w h =>
      Prod.ext ((uni_big _ _ _ (al h) (along_all a.1 (m h) (m hu) _ (m h))).trans (by simp [f, f₂])) (uni_pad _ _ (al h) (a.2 _ h _ h))⟩,
      fun U c o => (Z.move χ a.1 (m hu) (m hu') U c o).mono fun i e r o n z h => e _ (o.map _) (by simpa) z (k a o n h)⟩

end Aux
end ArtinAllFields.Kron.AffineCocycles
