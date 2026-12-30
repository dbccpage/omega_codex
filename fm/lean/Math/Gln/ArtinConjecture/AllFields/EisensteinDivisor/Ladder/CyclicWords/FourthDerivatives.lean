import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicWords.FrameRelations
noncomputable section
namespace ArtinAllFields.EisensteinLadder.Four
variable {n : ℕ} {L α Λ : Type} [Field L]

def HasZeroDiagonalBlocks (y : Cone n (0 : L)) : Prop := ∀ i k, Same i k → y.m i k = 0

namespace HasZeroDiagonalBlocks
variable {a b : Cone n (0 : L)}
theorem zero : HasZeroDiagonalBlocks (0 : Cone n (0 : L)) := fun _ _ _ => rfl
theorem add (ha : HasZeroDiagonalBlocks a) (hb : HasZeroDiagonalBlocks b) : HasZeroDiagonalBlocks (a + b) := fun i k h => by simp [ha i k h, hb i k h]
theorem sub (ha : HasZeroDiagonalBlocks a) (hb : HasZeroDiagonalBlocks b) : HasZeroDiagonalBlocks (a - b) := fun i k h => by simp [ha i k h, hb i k h]
theorem mul_right (ha : HasZeroDiagonalBlocks a) (b) : HasZeroDiagonalBlocks (a * b) := fun i k h => by
  rw [Cone.mul_m]; refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : Same i j
  · simp [ha i j hj]
  · simp [coneStructureConst, h, hj]
theorem mul_left (hb : HasZeroDiagonalBlocks b) (a) : HasZeroDiagonalBlocks (a * b) := fun i k h => by
  rw [Cone.mul_m]; refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : Same i j
  · simp [hb j k (Iff.trans (Iff.symm hj) h)]
  · simp [coneStructureConst, h, hj]
theorem mul_eq (ha : HasZeroDiagonalBlocks a) (hb : HasZeroDiagonalBlocks b) : a * b = 0 := by
  ext i k
  rw [Cone.mul_m, Cone.zero_m, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : Same i j
  · simp [ha i j hj]
  by_cases hk : Same j k
  · simp [hb j k hk]
  have : Same i k := by unfold Same at *; tauto
  simp [coneStructureConst, this, hj]

theorem exists_comm (hb : HasZeroDiagonalBlocks b) (ha : a.reg ≠ 0) : ∃ y, HasZeroDiagonalBlocks y ∧ a * y - y * a = b := by
  have hM := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 ha)
  obtain ⟨u, hu⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hM fun i => b.m i.castSucc (Fin.last n)
  obtain ⟨v, hv⟩ := Matrix.vecMul_surjective_iff_isUnit.2 hM fun i => b.m (Fin.last n) i.castSucc
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMul_sub, Matrix.vecMul_smul,
    Matrix.vecMul_one] at hu hv
  let y : Cone n (0 : L) := ⟨Matrix.of fun i k =>
    Fin.lastCases (Fin.lastCases 0 (fun k => -v k) k) (fun i => Fin.lastCases (u i) (fun _ => 0) k) i⟩
  have hy : HasZeroDiagonalBlocks y := fun i k => by
    induction i using Fin.lastCases <;> induction k using Fin.lastCases <;> simp [y, Same]
  refine ⟨y, hy, ?_⟩
  ext i k
  by_cases h : Same i k
  · rw [hb i k h, (hy.mul_left a).sub (hy.mul_right a) i k h]
  induction i using Fin.lastCases <;> induction k using Fin.lastCases
  · simp [Same] at h
  · rw [← congrFun hv]
    simp [Cone.mul_m, coneStructureConst, h, Fin.sum_univ_castSucc, y, Matrix.vecMul, dotProduct]; ring
  · rw [← congrFun hu]
    simp [Cone.mul_m, coneStructureConst, h, Fin.sum_univ_castSucc, y, Matrix.mulVec, dotProduct]; ring
  · simp [Same] at h
end HasZeroDiagonalBlocks

theorem gauge_span (g : ℕ → Cone n (0 : L)) (hu : ∀ k, IsUnit (g k)) (φ : ℕ → Cone n (0 : L) →+ L) {l : ℕ}
    (hg : g l = g 0) (hφ : φ l = φ 0) (hr : ((List.range l).map g).prod.reg ≠ 0)
    (H : ∀ k y, HasZeroDiagonalBlocks y → φ k (g k * y) = φ (k + 1) (y * g (k + 1))) (k y) (hy : HasZeroDiagonalBlocks y) : φ k y = 0 := by
  have h1 : ∀ k y, HasZeroDiagonalBlocks y → φ k (y * ((List.range k).map g).prod * g k) =
      φ 0 (((List.range k).map g).prod * y * g 0) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro y hy
      rw [← H _ _ (hy.mul_right _), List.prod_range_succ]
      simpa only [mul_assoc] using ih _ (hy.mul_left (g k))
  induction k generalizing y with
  | zero =>
    obtain ⟨v, hv⟩ := (hu 0).exists_left_inv
    obtain ⟨z, hz, h⟩ := (hy.mul_right v).exists_comm hr
    rw [← mul_one y, ← hv, ← mul_assoc, ← h, sub_mul, map_sub, ← h1 l z hz, hg, hφ, sub_self]
  | succ k ih =>
    obtain ⟨v, hv⟩ := (hu (k + 1)).exists_left_inv
    rw [← mul_one y, ← hv, ← mul_assoc, ← H _ _ (hy.mul_right v), ih _ ((hy.mul_right v).mul_left _)]

section
variable (𝒟 : Fields L) (x : ConeRepresentation n (FreeMonoid α) L)

def Vert (ξ : Derivation ℤ L L) : Prop := ξ ∈ 𝒟.S ∧ ∀ g, HasZeroDiagonalBlocks (dC ξ (x g))
def Flat (η : Derivation ℤ L L) : Prop := Vert 𝒟 x η ∧ ∀ ξ, Vert 𝒟 x ξ → ∀ g, dC ξ (dC η (x g)) = 0
def VLocal (X : Set (FreeMonoid α)) (s : L) : Prop := ∀ ξ, Vert 𝒟 x ξ → (∀ g ∈ X, dC ξ (x g) = 0) → ξ s = 0

variable {𝒟 x} {ξ η η' : Derivation ℤ L L} {X : Set (FreeMonoid α)} {s : L}

theorem vLocal_of_local (h : Local 𝒟 x X s) : VLocal 𝒟 x X s := fun ξ hξ H => h ξ hξ.1 fun g hg => dC_eq_zero_iff.1 (H g hg)

theorem Vert.of (hξ : ξ ∈ 𝒟.S) (h : ∀ a, HasZeroDiagonalBlocks (dC ξ (x (.of a)))) : Vert 𝒟 x ξ := ⟨hξ, fun g => by
  induction g using FreeMonoid.inductionOn' with
  | one => simpa using HasZeroDiagonalBlocks.zero
  | _ a w ih => rw [map_mul, coneDerivation_mul]; exact ((h a).mul_right _).add (ih.mul_left _)⟩

theorem Flat.of (hη : Vert 𝒟 x η) (h : ∀ ξ a, dC ξ (dC η (x (.of a))) = 0) : Flat 𝒟 x η := ⟨hη, fun ξ hξ g => by
  induction g using FreeMonoid.inductionOn' with
  | one => simp
  | _ a w ih => simp [coneDerivation_mul, h, ih, (hξ.2 _).mul_eq (hη.2 _), (hη.2 _).mul_eq (hξ.2 _)]⟩

theorem VLocal.comm (hs : VLocal 𝒟 x X s) (hξ : Vert 𝒟 x ξ) (hη : Flat 𝒟 x η)
    (H : ∀ g ∈ X, dC η (dC ξ (x g)) = 0) : ξ (η s) = η (ξ s) := by
  rw [← sub_eq_zero, ← Derivation.commutator_apply]
  refine hs _ ⟨𝒟.lie_mem _ hξ.1 _ hη.1.1, fun g i k h => ?_⟩ fun g hg => ?_
  · have h1 := hξ.2 g i k h
    have h2 := hη.1.2 g i k h
    simp only [dC_m_apply] at h1 h2
    simp [Derivation.commutator_apply, h1, h2]
  · have : dC ⁅ξ, η⁆ (x g) = dC ξ (dC η (x g)) - dC η (dC ξ (x g)) := rfl
    rw [this, H g hg, hη.2 ξ hξ, sub_self]

theorem VLocal.swap (hs : VLocal 𝒟 x X s) (hξ : Flat 𝒟 x ξ) (hη : Flat 𝒟 x η) : ξ (η s) = η (ξ s) :=
  hs.comm hξ.1 hη fun g _ => hξ.2 η hη.1 g

theorem VLocal.deriv (hs : VLocal 𝒟 x X s) (hη : Flat 𝒟 x η) : VLocal 𝒟 x X (η s) := fun ξ hξ H => by
  rw [hs.comm hξ hη fun g hg => by rw [H g hg, map_zero], hs ξ hξ H, map_zero]

theorem vLocal_second_derivative_mul {f : Full n → α} (F : Frame x fun c => .of (f c)) {e : FreeMonoid α → L}
    (hloc : ∀ g h, Local 𝒟 x (Set.range g ∪ Set.range h) (pairing (full x) e g h))
    (hN : ∀ w, Local 𝒟 x ((Set.range fun c => .of (f c)) ∪ FreeMonoid.of '' {a | a ∈ w.toList}) (e w))
    {u v : FreeMonoid α} (hX : ∀ c, .of (f c) ∈ X) (hu : u ∈ X) (hv : ∀ a ∈ v.toList, .of a ∈ X)
    (hη : Flat 𝒟 x η) (hη' : Flat 𝒟 x η')
    (h1 : ∀ c, dC η (x (.of (f c))) = 0) (h1' : ∀ c, dC η' (x (.of (f c))) = 0)
    (h2 : ∀ a ∈ u.toList, dC η (x (.of a)) = 0) (h2' : ∀ a ∈ u.toList, dC η' (x (.of a)) = 0) :
    VLocal 𝒟 x X (η (η' (e (u * v)))) := by
  have N : ∀ w : FreeMonoid α, (∀ a ∈ w.toList, .of a ∈ X) → e w ∈ loc 𝒟 x X := fun w hw ξ hξ H =>
    hN w ξ hξ (by rintro _ (⟨c, rfl⟩ | ⟨a, ha, rfl⟩); exacts [H _ (hX c), H _ (hw a ha)])
  have K : ∀ η ∈ 𝒟.S, (∀ c, dC η (x (.of (f c))) = 0) → (∀ a ∈ u.toList, dC η (x (.of a)) = 0) →
      ∀ d, η (e (u * .of (f d))) = 0 := fun η hη h1 h2 d => hN _ η hη (by
    simp only [← dC_eq_zero_iff]
    rintro _ (⟨c, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact h1 c
    · obtain ha | rfl : a ∈ u.toList ∨ a = f d := by simpa using ha
      exacts [h2 a ha, h1 d])
  have hu' := Submonoid.subset_closure hu
  have h : e (u * v) - ∑ d, F.b.repr (x v) d * e (u * .of (f d)) ∈ loc 𝒟 x X := by
    rw [← eq_sub_iff_add_eq.1 (F.form_eq e u v)]
    exact add_mem (F.form_mem hloc hX hu' (mem_closure hv)) (sum_mem fun c _ => mul_mem (F.repr_mem hX hu' c)
      (sub_mem (N _ (by simpa [hX] using hv))
        (sum_mem fun d _ => mul_mem (F.repr_mem hX (mem_closure hv) d) (N _ (by simp [hX])))))
  simpa [K η hη.1.1 h1 h2, K η' hη'.1.1 h1' h2', F.deriv_repr h1, F.deriv_repr h1', hη'.2 η hη.1] using
    ((vLocal_of_local h).deriv hη').deriv hη
end

def dir (D : Full n → Derivation ℤ L L) (s : L) : Cone n (0 : L) →+ L where
  toFun y := ∑ c : Full n, y.m c.1 c.2 * D c s
  map_zero' := by simp
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]

theorem dir_eq (D : Full n → Derivation ℤ L L) (s : L) (y : Cone n (0 : L)) :
    (∑ c : Full n, y.m c.1 c.2 • D c) s = dir D s y :=
  map_sum (AddMonoidHom.mk' (fun ξ : Derivation ℤ L L => ξ s) fun _ _ => rfl) _ _

variable [DecidableEq Λ] {𝒟 : Fields L} {x : ConeRepresentation n (FreeMonoid (Full n ⊕ Λ)) L}
  {D : Λ → Full n → Derivation ℤ L L}
  (hD : IsDual 𝒟 x (Set.range fun c => .of (.inl c)) (fun a => .of (.inr a)) D)
include hD

theorem dual_of (a c t i k) : D a c ((x (.of t)).m i k) = if t = .inr a ∧ (i, k) = c then 1 else 0 := by
  cases t with
  | inl d => simpa [full] using hD.frame a c _ ⟨d, rfl⟩ (i, k)
  | inr b => simpa [full] using hD.dual a c b (i, k)

theorem dual_ne {a t} (c) (h : t ≠ .inr a) : dC (D a c) (x (.of t)) = 0 := by ext; simp [dual_of hD, h]

theorem dual_flat (a) {c : Full n} (hc : ¬ Same c.1 c.2) : Flat 𝒟 x (D a c) := by
  refine .of (.of (hD.mem a c) fun t i k h => ?_) fun ξ t => ?_
  · rw [dC_m_apply, dual_of hD, if_neg]; rintro ⟨-, rfl⟩; exact hc h
  · ext; simp [dual_of hD, apply_ite ξ]

theorem gauge_eq {a b : Λ} (hab : a ≠ b) {s : L}
    (hs : VLocal 𝒟 x (insert (.of (.inr a) * .of (.inr b)) (.of '' {t | t ≠ .inr a ∧ t ≠ .inr b})) s)
    {y : Cone n (0 : L)} (hy : HasZeroDiagonalBlocks y) :
    dir (D a) s (x (.of (.inr a)) * y) = dir (D b) s (y * x (.of (.inr b))) := by
  obtain ⟨ξ, hξ, h⟩ : ∃ ξ ∈ 𝒟.S, ∀ s,
      ξ s = dir (D a) s (x (.of (.inr a)) * y) - dir (D b) s (y * x (.of (.inr b))) := by
    have m : ∀ a (y : Cone n (0 : L)), ∑ c : Full n, y.m c.1 c.2 • D a c ∈ 𝒟.S := fun a y =>
      sum_mem fun c _ => 𝒟.S.smul_mem _ (hD.mem a c)
    exact ⟨_, sub_mem (m a (x (.of (.inr a)) * y)) (m b (y * x (.of (.inr b)))), fun s => by
      rw [Derivation.sub_apply, dir_eq, dir_eq]⟩
  have h0 : ∀ a t i k y, dir (D a) ((x (.of t)).m i k) y = (if t = .inr a then y else 0).m i k := by
    intro a t i k y
    by_cases ht : t = .inr a <;> simp [dir, dual_of hD, ht]
  have h1 : ∀ t, dC ξ (x (.of t)) = (if t = .inr a then x (.of (.inr a)) * y else 0) -
      (if t = .inr b then y * x (.of (.inr b)) else 0) := fun t => by ext; simp [h, h0]
  rw [← sub_eq_zero, ← h]
  refine hs ξ (.of hξ fun t => ?_) ?_
  · rw [h1]; apply HasZeroDiagonalBlocks.sub <;> split_ifs
    exacts [hy.mul_left _, .zero, hy.mul_right _, .zero]
  · rintro _ (rfl | ⟨t, ht, rfl⟩)
    · simp [coneDerivation_mul, h1, hab, hab.symm, mul_assoc]
    · simp [h1, ht.1, ht.2]

theorem fourth (hf : frameDet (full x) (fun c => .of (.inl c)) ≠ 0) (hu : ∀ w, IsUnit (x w))
    {e : FreeMonoid (Full n ⊕ Λ) → L} (he : IsTrace e)
    (hloc : ∀ g h, Local 𝒟 x (Set.range g ∪ Set.range h) (pairing (full x) e g h))
    (hN : ∀ w, Local 𝒟 x ((Set.range fun c => .of (.inl c)) ∪ FreeMonoid.of '' {a | a ∈ w.toList}) (e w))
    {l : ℕ} (hl : Even l) (w : Fin l ↪ Λ) (hw : (x (List.ofFn fun i => FreeMonoid.of (.inr (w i))).prod).reg ≠ 0)
    (q : Fin 4 ↪ Fin l) (hq : ∀ j, Odd (q j).1) (c : Fin 4 → Full n) (hc : ∀ j, ¬ Same (c j).1 (c j).2) :
    D (w (q 0)) (c 0) (D (w (q 1)) (c 1) (D (w (q 2)) (c 2) (D (w (q 3)) (c 3)
      (e (List.ofFn fun i => FreeMonoid.of (.inr (w i))).prod)))) = 0 := by
  obtain ⟨F⟩ := nonempty_frame hf
  have l4 : 4 ≤ l := by simpa using Fintype.card_le_of_embedding q
  obtain ⟨m, hm⟩ : ∃ m, l = m + 1 + 1 := ⟨l - 2, by omega⟩
  obtain ⟨W, W1, W2⟩ : ∃ W : ℕ → Λ, (∀ i, w i = W i) ∧ ∀ i k, W i = W k ↔ i ≡ k [MOD l] :=
    ⟨fun k => w ⟨k % l, Nat.mod_lt _ (by omega)⟩, fun i => by simp [Nat.mod_eq_of_lt i.2], by simp [Nat.ModEq]⟩
  have Wl : ∀ k, W (k + l) = W k := fun k => by simp [W2]
  have Wne : ∀ i k, k < i → i < k + l → W i ≠ W k := fun i k h1 h2 h => by
    have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h1.le).1 ((W2 _ _).1 h).symm)
    omega
  let G : ℕ → FreeMonoid (Full n ⊕ Λ) := fun k => .of (.inr (W k))
  have h0 : (List.ofFn fun i => FreeMonoid.of (.inr (w i))) = (List.range l).map G :=
    List.ext_getElem (by simp) (by simp [W1, G])
  rw [h0] at hw ⊢
  have rot : ∀ k, e ((List.range l).map G).prod = e ((List.range' k l).map G).prod := fun k => by
    induction k with
    | zero => rw [List.range_eq_range']
    | succ k ih =>
      have : G (k + 1 + (m + 1)) = G k := by simp only [G, show k + 1 + (m + 1) = k + l by omega, Wl]
      rw [ih, hm, List.range'_succ, List.map_cons, List.prod_cons, he, List.range'_1_concat (n := m + 1)]
      simp [this]
  have fl := fun j => dual_flat hD (w (q j)) (hc j)
  have V := vLocal_of_local (hN ((List.range l).map G).prod)
  generalize e ((List.range l).map G).prod = s at rot V ⊢
  have W0 : W l = W 0 := by simpa using Wl 0
  have := gauge_span (x ∘ G) (fun _ => hu _)
    (fun k => dir (D (W k)) (D (w (q 1)) (c 1) (D (w (q 2)) (c 2) (D (w (q 3)) (c 3) s)))) (l := l)
    (by simp [G, W0]) (by simp [W0]) (by rwa [map_list_prod, List.map_map] at hw) (fun k y hy => ?_) (q 0)
    ⟨Matrix.of fun i k => if (i, k) = c 0 then 1 else 0⟩ fun i k h => if_neg fun h' : (i, k) = c 0 => hc 0 (h' ▸ h)
  · simpa [dir, W1] using this
  refine gauge_eq hD (Wne (k + 1) k (by omega) (by omega)).symm ?_ hy
  let P : Fin 4 → Prop := fun j => W k ≠ w (q j) ∧ W (k + 1) ≠ w (q j)
  have par : ∀ k j, W k = w (q j) → k % 2 = 1 := fun k j h => by
    rw [W1, W2] at h
    exact Eq.trans (h.of_dvd hl.two_dvd) (Nat.odd_iff.1 (hq j))
  have hP : ∀ i j, i ≠ j → P i ∨ P j := fun i j hij => by
    by_contra h
    simp only [P, not_or, not_and_or, not_not] at h
    obtain ⟨a | a, b | b⟩ := h
    · exact hij (q.injective (w.injective (a.symm.trans b)))
    · have := par _ _ a; have := par _ _ b; omega
    · have := par _ _ a; have := par _ _ b; omega
    · exact hij (q.injective (w.injective (a.symm.trans b)))
  have out : ∀ j, P j → ∀ a ∈ (G k * G (k + 1)).toList, dC (D (w (q j)) (c j)) (x (.of a)) = 0 := by
    intro j hj a ha
    obtain rfl | rfl : a = .inr (W k) ∨ a = .inr (W (k + 1)) := by simpa [G] using ha
    exacts [dual_ne hD _ (by simpa using hj.1), dual_ne hD _ (by simpa using hj.2)]
  have J : ∀ i j, P i → P j →
      VLocal 𝒟 x (insert (G k * G (k + 1)) (.of '' {t | t ≠ .inr (W k) ∧ t ≠ .inr (W (k + 1))}))
        (D (w (q i)) (c i) (D (w (q j)) (c j) s)) := fun i j hi hj => by
    have : s = e (G k * G (k + 1) * ((List.range' (k + 1 + 1) m).map G).prod) := by
      rw [rot k, hm]; simp [List.range'_succ, mul_assoc]
    rw [this]
    refine vLocal_second_derivative_mul F hloc hN (fun d => .inr ⟨_, by simp, rfl⟩) (.inl rfl) (fun a ha => .inr ⟨a, ?_, rfl⟩) (fl i) (fl j)
      (fun d => dual_ne hD _ (by simp)) (fun d => dual_ne hD _ (by simp)) (out i hi) (out j hj)
    rw [FreeMonoid.toList_prod, List.map_map, ← List.flatMap_def, List.mem_flatMap] at ha
    obtain ⟨r, hr, ha⟩ := ha
    rw [List.mem_range'_1] at hr
    obtain rfl : a = .inr (W r) := by simpa [G] using ha
    simp [Wne r k (by omega) (by omega), Wne r (k + 1) (by omega) (by omega)]
  by_cases p3 : P 3
  · rcases hP 1 2 (by decide) with p1 | p2
    · rw [(V.deriv (fl 3)).swap (fl 1) (fl 2)]; exact (J 1 3 p1 p3).deriv (fl 2)
    · exact (J 2 3 p2 p3).deriv (fl 1)
  · rw [V.swap (fl 2) (fl 3), (V.deriv (fl 2)).swap (fl 1) (fl 3)]
    exact (J 1 2 ((hP 1 3 (by decide)).resolve_right p3) ((hP 2 3 (by decide)).resolve_right p3)).deriv (fl 3)

end ArtinAllFields.EisensteinLadder.Four
