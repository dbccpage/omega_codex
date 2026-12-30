import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative
open scoped Classical
section
variable {G Q D : Type} [Group G] [Group Q] [Group D] (t : G →* Q) (s : Q → G) (hs : ∀ q, t (s q) = q)
def schreierKernelElement (g : G) (q : Q) : t.ker := ⟨(s q)⁻¹ * g * s ((t g)⁻¹ * q), by simp [MonoidHom.mem_ker, hs]⟩
def fsInd (φ : t.ker →* D) : G →* D ≀ᵣ Q := MonoidHom.mk' (fun g => ⟨fun q => φ (schreierKernelElement t s hs g q), t g⟩) fun g h => by
  ext q
  · simp only [RegularWreathProduct.mul_left, Pi.mul_apply, ← map_mul]
    congr 1
    ext
    simp [schreierKernelElement, mul_assoc]
  · simp
theorem fsInd_lc [TopologicalSpace G] [IsTopologicalGroup G] [Finite Q] (ht : IsLocallyConstant t) (φ : t.ker →* D)
    (hφ : IsLocallyConstant φ) : IsLocallyConstant (fsInd t s hs φ) := by
  have h1 : ∀ q, IsLocallyConstant fun g => φ (schreierKernelElement t s hs g q) := fun q => by
    refine hφ.comp_continuous (Continuous.subtype_mk ?_ _)
    exact (continuous_const.mul continuous_id).mul (ht.comp fun z => s (z⁻¹ * q)).continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [ht.eventually_eq g, Filter.eventually_all.2 fun q => (h1 q).eventually_eq g] with y h k
  ext q
  · exact k q
  · exact h
end
theorem isPGroup_multiplicative_zmod_pow₆ {p n : ℕ} [Fact p.Prime] : IsPGroup p (Multiplicative (ZMod (p ^ n))) :=
  IsPGroup.of_card (n := n) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
theorem isPGroup_regularWreathProduct {p : ℕ} [Fact p.Prime] {D Q : Type} [Group D] [Group Q] [Finite D] [Finite Q] (h : IsPGroup p D) (k : IsPGroup p Q) :
    IsPGroup p (D ≀ᵣ Q) := by
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 h
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 k
  exact IsPGroup.of_card (n := a * Nat.card Q + b) (by rw [RegularWreathProduct.card, ha, pow_add, pow_mul, ← hb])
theorem fs_val {m : ℕ} [NeZero m] (a : ZMod m) : (a + 1).val = a.val + 1 ∨ ((a + 1).val = 0 ∧ a.val + 1 = m) := by
  have h := ZMod.val_lt a
  have e : a + 1 = ((a.val + 1 : ℕ) : ZMod m) := by simp
  rw [e, ZMod.val_natCast]
  rcases (Nat.succ_le_of_lt h).lt_or_eq with k | k
  · exact Or.inl (Nat.mod_eq_of_lt k)
  · refine Or.inr ⟨?_, k⟩
    rw [show a.val + 1 = m from k, Nat.mod_self]
theorem fs_pow {m : ℕ} [NeZero m] {D : Type} [Group D] (d : D) (w : D ≀ᵣ Multiplicative (ZMod m))
    (h : w = ⟨fun q => if (-q.toAdd).val + 1 = m then d else 1, ofAdd 1⟩) (j : ℕ) :
    (w ^ j).right = ofAdd (j : ZMod m) ∧ (j ≤ m → (w ^ j).left 1 = if j = m then d else 1) := by
  induction j with
  | zero => simp [(NeZero.ne m).symm]
  | succ j ih =>
    refine ⟨?_, fun k => ?_⟩
    · rw [pow_succ, RegularWreathProduct.mul_right, ih.1, h]; simp [ofAdd_add]
    · have k' : j < m := k
      rw [pow_succ, RegularWreathProduct.mul_left, Pi.mul_apply, ih.2 k'.le, ih.1, if_neg k'.ne, one_mul, h]
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt k']
theorem fs_holds : FreeExponentKernel := by
  intro p n _ P I _ _ _ O N x t hF ht hx hN
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  set X : Option I → O := fun i => ⟨x i, hF.1 i⟩ with hX
  have h0 : t (X none) = ofAdd 1 := by simpa using hx none (X none) rfl
  have h1 : ∀ i, t (X (some i)) = 1 := fun i => by simpa using hx (some i) (X (some i)) rfl
  have hj : ∀ j : ℕ, t (X none ^ j) = ofAdd (j : ZMod (p ^ n)) := fun j => by
    rw [map_pow, h0, ← ofAdd_nsmul]; simp
  have hm : ∀ y : O, t y = 1 → y.1 ∈ N := fun y h => hN ▸ ⟨y, h, rfl⟩
  have hle : N ≤ O := hN ▸ Subgroup.map_subtype_le _
  have hk : ∀ y : N, t (Subgroup.inclusion hle y) = 1 := fun y => by
    obtain ⟨z, hz, e⟩ := hN.le y.2
    rw [show Subgroup.inclusion hle y = z from Subtype.ext e.symm]; exact hz
  refine ⟨?_, fun D _ _ hD v => ?_⟩
  · rintro (_ | ⟨i, j⟩)
    · exact hm (X none ^ p ^ n) (by rw [hj, ZMod.natCast_self]; rfl)
    · exact hm (X none ^ j.1 * X (some i) * (X none ^ j.1)⁻¹) (by simp [h1])
  refine existsUnique_of_exists_of_unique ?_ ?_
  · let w : Option I → D ≀ᵣ Multiplicative (ZMod (p ^ n)) := fun i => i.elim
      ⟨fun q => if (-q.toAdd).val + 1 = p ^ n then v none else 1, ofAdd 1⟩
      fun i => ⟨fun q => v (some (i, ⟨(-q.toAdd).val, ZMod.val_lt _⟩)), 1⟩
    obtain ⟨T, ⟨hT, hw⟩, -⟩ := hF.2 _ (isPGroup_regularWreathProduct hD isPGroup_multiplicative_zmod_pow₆) w
    have hr : RegularWreathProduct.rightHom.comp T = t := by
      refine (hF.2 _ isPGroup_multiplicative_zmod_pow₆ _).unique ⟨hT.comp RegularWreathProduct.right, fun i y e => ?_⟩ ⟨ht, hx⟩
      show (T y).right = _
      rw [hw i y e]; cases i <;> simp [w]
    have hr' : ∀ y : N, (T (Subgroup.inclusion hle y)).right = 1 := fun y => by
      rw [← hk y, ← hr]; rfl
    have hp := fs_pow (v none) (T (X none)) (hw none _ rfl)
    refine ⟨MonoidHom.mk' (fun y => (T (Subgroup.inclusion hle y)).left 1) fun a b => ?_, ?_, ?_⟩
    · simp [hr']
    · exact (hT.comp fun z => z.left 1).comp_continuous (Continuous.subtype_mk continuous_subtype_val _)
    · rintro (_ | ⟨i, j⟩) y e
      · show (T (Subgroup.inclusion hle y)).left 1 = _
        rw [show Subgroup.inclusion hle y = X none ^ p ^ n from Subtype.ext e, map_pow, (hp _).2 le_rfl, if_pos rfl]
      · show (T (Subgroup.inclusion hle y)).left 1 = _
        rw [show Subgroup.inclusion hle y = X none ^ j.1 * X (some i) * (X none ^ j.1)⁻¹ from Subtype.ext e,
          map_mul, map_mul, map_inv, map_pow, hw (some i) (X (some i)) rfl]
        have a := (hp j).2 j.2.le
        rw [if_neg j.2.ne] at a
        simp [w, a, (hp j).1, ZMod.val_natCast, Nat.mod_eq_of_lt j.2]
  · rintro φ ψ ⟨lφ, hφ⟩ ⟨lψ, hψ⟩
    let e : t.ker →* N := (O.subtype.comp t.ker.subtype).codRestrict N fun y => hm y.1 y.2
    have he : ∀ y, (e y : P) = y.1.1 := fun _ => rfl
    have ce : Continuous e := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    let s : Multiplicative (ZMod (p ^ n)) → O := fun q => (X none ^ (-q.toAdd).val)⁻¹
    have hs : ∀ q, t (s q) = q := fun q => by
      simp only [s, map_inv, hj]; simp
    have key : fsInd t s hs (φ.comp e) = fsInd t s hs (ψ.comp e) := by
      refine (hF.2 _ (isPGroup_regularWreathProduct hD isPGroup_multiplicative_zmod_pow₆) fun i => fsInd t s hs (ψ.comp e) (X i)).unique
        ⟨fsInd_lc t s hs ht _ (lφ.comp_continuous ce), fun i y h => ?_⟩
        ⟨fsInd_lc t s hs ht _ (lψ.comp_continuous ce), fun i y h => by rw [show y = X i from Subtype.ext h]⟩
      rw [show y = X i from Subtype.ext h]
      ext q
      swap
      · rfl
      show φ (e (schreierKernelElement t s hs (X i) q)) = ψ (e (schreierKernelElement t s hs (X i) q))
      have c : (e (schreierKernelElement t s hs (X i) q) : P) = x none ^ (-q.toAdd).val * x i * (x none ^ (-q.toAdd + (t (X i)).toAdd).val)⁻¹ := by
        simp [he, schreierKernelElement, s, X, add_comm]
      cases i with
      | none =>
        rw [h0, toAdd_ofAdd] at c
        rcases fs_val (-q.toAdd) with k | ⟨k, k'⟩
        · rw [show e (schreierKernelElement t s hs (X none) q) = 1 from Subtype.ext (by rw [c, k, pow_succ]; simp), map_one, map_one]
        · have c' : (e (schreierKernelElement t s hs (X none) q) : P) = x none ^ p ^ n := by rw [c, k, ← pow_succ, k']; simp
          rw [hφ none _ c', hψ none _ c']
      | some i =>
        rw [h1, toAdd_one, add_zero] at c
        rw [hφ (some (i, ⟨_, ZMod.val_lt _⟩)) _ c, hψ (some (i, ⟨_, ZMod.val_lt _⟩)) _ c]
    ext y
    have c : e (schreierKernelElement t s hs (Subgroup.inclusion hle y) 1) = y := Subtype.ext (by simp [he, schreierKernelElement, s, hk])
    have d : φ (e (schreierKernelElement t s hs (Subgroup.inclusion hle y) 1)) = ψ (e (schreierKernelElement t s hs (Subgroup.inclusion hle y) 1)) :=
      congrArg (fun f => (f (Subgroup.inclusion hle y)).left 1) key
    rwa [c] at d
theorem fs_member (p n : ℕ) (I : Type) : ∃ (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P) (O N : Subgroup P) (x : Option I → P)
    (t : O →* Multiplicative (ZMod (p ^ n))), IsFreeProPOn p O x ∧ IsLocallyConstant t ∧
    (∀ i (y : O), y = x i → t y = ofAdd (if i = none then 1 else 0)) ∧ N = t.ker.map O.subtype := by
  letI : TopologicalSpace (FreeGroup (Option I)) := ⊥
  have : DiscreteTopology (FreeGroup (Option I)) := ⟨rfl⟩
  refine ⟨FreeGroup (Option I), inferInstance, inferInstance, inferInstance, ⊤, _, FreeGroup.of,
    (FreeGroup.lift fun i => ofAdd (if i = none then 1 else 0)).comp (Subgroup.subtype ⊤),
    ⟨fun _ => trivial, fun D _ _ _ v => ⟨(FreeGroup.lift v).comp (Subgroup.subtype ⊤),
      ⟨IsLocallyConstant.of_discrete _, fun i y e => by simp [e]⟩, fun f h => ?_⟩⟩,
    IsLocallyConstant.of_discrete _, fun i y e => by simp [e], rfl⟩
  have k : f.comp Subgroup.topEquiv.symm.toMonoidHom = FreeGroup.lift v :=
    FreeGroup.ext_hom _ _ fun i => by rw [FreeGroup.lift_apply_of]; exact h.2 i _ rfl
  rw [← k]; rfl
end ProPGrothendieck.AbsoluteGenusZero
