import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.UniversalCrossedHomomorphisms

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

@[ext] structure heisenbergZMod where
  a : ZMod p
  b : ZMod p
  c : ZMod p

instance heisenbergZMod_mul : Mul (heisenbergZMod p) := ⟨fun u v => ⟨u.a + v.a, u.b + v.b, u.c + u.a * v.b + v.c⟩⟩
instance heisenbergZMod_one : One (heisenbergZMod p) := ⟨⟨0, 0, 0⟩⟩
instance heisenbergZMod_inv : Inv (heisenbergZMod p) := ⟨fun u => ⟨-u.a, -u.b, -u.c + u.a * u.b⟩⟩

@[simp] theorem heisenbergZMod_mul_a (u v : heisenbergZMod p) : (u * v).a = u.a + v.a := rfl
@[simp] theorem heisenbergZMod_mul_b (u v : heisenbergZMod p) : (u * v).b = u.b + v.b := rfl
@[simp] theorem heisenbergZMod_mul_c (u v : heisenbergZMod p) : (u * v).c = u.c + u.a * v.b + v.c := rfl
@[simp] theorem heisenbergZMod_one_a : (1 : heisenbergZMod p).a = 0 := rfl
@[simp] theorem heisenbergZMod_one_b : (1 : heisenbergZMod p).b = 0 := rfl
@[simp] theorem heisenbergZMod_one_c : (1 : heisenbergZMod p).c = 0 := rfl
@[simp] theorem heisenbergZMod_inv_a (u : heisenbergZMod p) : u⁻¹.a = -u.a := rfl
@[simp] theorem heisenbergZMod_inv_b (u : heisenbergZMod p) : u⁻¹.b = -u.b := rfl
@[simp] theorem heisenbergZMod_inv_c (u : heisenbergZMod p) : u⁻¹.c = -u.c + u.a * u.b := rfl

instance heisenbergZMod_group : Group (heisenbergZMod p) where
  mul_assoc u v w := by ext <;> simp only [heisenbergZMod_mul_a, heisenbergZMod_mul_b, heisenbergZMod_mul_c] <;> ring
  one_mul u := by ext <;> simp
  mul_one u := by ext <;> simp
  inv_mul_cancel u := by ext <;> simp

def heisenbergZModEquiv : heisenbergZMod p ≃ ZMod p × ZMod p × ZMod p where
  toFun u := (u.a, u.b, u.c)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem heisenbergZMod_fin : Finite (heisenbergZMod p) ∧ IsPGroup p (heisenbergZMod p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨Finite.of_equiv _ (heisenbergZModEquiv p).symm, IsPGroup.of_card (n := 3) ?_⟩
  rw [Nat.card_congr (heisenbergZModEquiv p), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

theorem Z_pgroup : IsPGroup p (Multiplicative (ZMod p)) := fun n => ⟨1, by
  rw [pow_one, ← ofAdd_toAdd n, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    ofAdd_zero]⟩

theorem finite_multiplicative_zmod₂ : Finite (Multiplicative (ZMod p)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact Finite.of_equiv _ Multiplicative.ofAdd

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]
  {d : ℕ} {x : Fin d → (⊤ : Subgroup Φ)}

theorem eps1_unique (hx : FreeSys p ⊤ d x) {ε₁ : Fin d → Φ → ZMod p} (h1 : IsDualCharacterFamily p d x ε₁)
    (i : Fin d) (f : Φ → ZMod p) (hf : ∀ a b, f (a * b) = f a + f b) (hl : IsLocallyConstant f)
    (hv : ∀ j, f (x j) = if i = j then 1 else 0) : f = ε₁ i := by
  have := finite_multiplicative_zmod₂ p
  have e := locallyConstant_hom_unique_of_freeSystem p hx (Z_pgroup p) (fun g => Multiplicative.ofAdd (f g))
    (fun g => Multiplicative.ofAdd (ε₁ i g)) (fun a b => by simp only [hf, ofAdd_add])
    (fun a b => by simp only [(h1 i).2.1, ofAdd_add]) (hl.comp _) ((h1 i).1.comp _)
    (fun j => by simp only [hv, (h1 i).2.2])
  funext g
  simpa using congrFun e g

theorem eps2_unique (hx : FreeSys p ⊤ d x) {ε₁ : Fin d → Φ → ZMod p} (h1 : IsDualCharacterFamily p d x ε₁)
    (i j : Fin d) (f f' : Φ → ZMod p)
    (hf : ∀ a b, f (a * b) = f a + ε₁ i a * ε₁ j b + f b)
    (hf' : ∀ a b, f' (a * b) = f' a + ε₁ i a * ε₁ j b + f' b)
    (hl : IsLocallyConstant f) (hl' : IsLocallyConstant f') (hv : ∀ l, f (x l) = f' (x l)) :
    f = f' := by
  have hH := heisenbergZMod_fin p
  have := hH.1
  have hm : ∀ F : Φ → ZMod p, (∀ a b, F (a * b) = F a + ε₁ i a * ε₁ j b + F b) → ∀ a b,
      (⟨ε₁ i (a * b), ε₁ j (a * b), F (a * b)⟩ : heisenbergZMod p) =
        ⟨ε₁ i a, ε₁ j a, F a⟩ * ⟨ε₁ i b, ε₁ j b, F b⟩ := by
    intro F hF a b
    ext
    · simp [(h1 i).2.1]
    · simp [(h1 j).2.1]
    · simp [hF]
  have hlc : ∀ F : Φ → ZMod p, IsLocallyConstant F →
      IsLocallyConstant (fun g => (⟨ε₁ i g, ε₁ j g, F g⟩ : heisenbergZMod p)) := fun F hF =>
    (((h1 i).1.prodMk (h1 j).1).prodMk hF).comp (fun t => (⟨t.1.1, t.1.2, t.2⟩ : heisenbergZMod p))
  have e := locallyConstant_hom_unique_of_freeSystem p hx hH.2 (fun g => (⟨ε₁ i g, ε₁ j g, f g⟩ : heisenbergZMod p))
    (fun g => (⟨ε₁ i g, ε₁ j g, f' g⟩ : heisenbergZMod p)) (hm f hf) (hm f' hf') (hlc f hl) (hlc f' hl')
    (fun l => by simp only [hv l])
  funext g
  exact congrArg heisenbergZMod.c (congrFun e g)
end

theorem freeSystemCharactersExist_holds₂ : FreeSystemCharactersExist p := by
  unfold FreeSystemCharactersExist
  intro Φ _ _ _ _ _ _ d x hP hx
  have := finite_multiplicative_zmod₂ p
  choose e he hel hev using fun i : Fin d => exists_locallyConstant_hom_of_freeSystem p hx (Z_pgroup p)
    (fun j => Multiplicative.ofAdd (if i = j then (1 : ZMod p) else 0))
  let ε₁ : Fin d → Φ → ZMod p := fun i g => Multiplicative.toAdd (e i g)
  have hE1 : IsDualCharacterFamily p d x ε₁ := fun i =>
    ⟨(hel i).comp _, fun g h => by simp only [ε₁, he, toAdd_mul], fun j => by
      simp only [ε₁, hev, toAdd_ofAdd]⟩
  have hH := heisenbergZMod_fin p
  have := hH.1
  choose q hq hql hqv using fun ij : Fin d × Fin d => exists_locallyConstant_hom_of_freeSystem p hx hH.2
    (fun l => (⟨if ij.1 = l then 1 else 0, if ij.2 = l then 1 else 0, 0⟩ : heisenbergZMod p))
  have ha : ∀ i j, (fun g => (q (i, j) g).a) = ε₁ i := fun i j =>
    eps1_unique p hx hE1 i _ (fun a b => by simp only [hq, heisenbergZMod_mul_a])
      ((hql (i, j)).comp _) (fun l => by simp only [hqv])
  have hb : ∀ i j, (fun g => (q (i, j) g).b) = ε₁ j := fun i j =>
    eps1_unique p hx hE1 j _ (fun a b => by simp only [hq, heisenbergZMod_mul_b])
      ((hql (i, j)).comp _) (fun l => by simp only [hqv])
  refine ⟨ε₁, fun i j g => (q (i, j) g).c, hE1, fun i j =>
    ⟨(hql (i, j)).comp _, fun g h => ?_, fun l => by simp only [hqv]⟩⟩
  have h1 : (q (i, j) g).a = ε₁ i g := congrFun (ha i j) g
  have h2 : (q (i, j) h).b = ε₁ j h := congrFun (hb i j) h
  show (q (i, j) (g * h)).c = (q (i, j) g).c + ε₁ i g * ε₁ j h + (q (i, j) h).c
  rw [hq, heisenbergZMod_mul_c, h1, h2]

section
variable {Φ : Type} [Group Φ] (U : Subgroup Φ) [U.Normal]

theorem augmentation_single₂ (m : Φ ⧸ U) (r : ZMod p) : aug p U (MonoidAlgebra.single m r) = r := by
  simp [aug, MonoidAlgebra.lift_single]

theorem aug_bar (g : Φ) : aug p U (bar p U g) = 1 := augmentation_single₂ p U _ 1

theorem coeffWeightedSum_zero (e : Φ ⧸ U → ZMod p) : coeffWeightedSum p U e 0 = 0 := by
  simp [coeffWeightedSum]

theorem coeffWeightedSum_add (e : Φ ⧸ U → ZMod p) (u v : QuotientGroupAlgebra p U) :
    coeffWeightedSum p U e (u + v) = coeffWeightedSum p U e u + coeffWeightedSum p U e v := by
  unfold coeffWeightedSum
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

theorem coeffWeightedSum_single (e : Φ ⧸ U → ZMod p) (m : Φ ⧸ U) (r : ZMod p) :
    coeffWeightedSum p U e (MonoidAlgebra.single m r) = r * e m := by
  unfold coeffWeightedSum
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

theorem quotientOutFun_mk (f : Φ → ZMod p) (hf : ∀ a b, f (a * b) = f a + f b)
    (hU : ∀ u ∈ U, f u = 0) (y : Φ) : quotientOutFun p U f (y : Φ ⧸ U) = f y := by
  obtain ⟨h, H⟩ := QuotientGroup.mk_out_eq_mul U y
  unfold quotientOutFun
  rw [H, hf, hU h h.2, add_zero]

theorem quotientOutFun_mul (f : Φ → ZMod p) (hf : ∀ a b, f (a * b) = f a + f b)
    (hU : ∀ u ∈ U, f u = 0) (s t : Φ ⧸ U) :
    quotientOutFun p U f (s * t) = quotientOutFun p U f s + quotientOutFun p U f t := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective s
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective t
  rw [← QuotientGroup.mk_mul, quotientOutFun_mk p U f hf hU, quotientOutFun_mk p U f hf hU,
    quotientOutFun_mk p U f hf hU, hf]

theorem coeffWeightedSum_bar_mul (f : Φ → ZMod p) (hf : ∀ a b, f (a * b) = f a + f b)
    (hU : ∀ u ∈ U, f u = 0) (g : Φ) (w : QuotientGroupAlgebra p U) :
    coeffWeightedSum p U (quotientOutFun p U f) (bar p U g * w) =
      f g * aug p U w + coeffWeightedSum p U (quotientOutFun p U f) w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp [coeffWeightedSum_zero]
  | add u v hu hv => rw [mul_add, coeffWeightedSum_add, coeffWeightedSum_add, hu, hv, map_add]; ring
  | single m r =>
    rw [bar, MonoidAlgebra.single_mul_single, one_mul, coeffWeightedSum_single, coeffWeightedSum_single,
      augmentation_single₂, quotientOutFun_mul p U f hf hU, quotientOutFun_mk p U f hf hU]
    ring
end

theorem universalCrossedHomAugmentation_holds : universalCrossedHomAugmentation p := by
  unfold universalCrossedHomAugmentation
  intro Φ _ _ _ _ _ _ d x U _ ε₁ ε₂ dd hP hx hU hE1 hE2 hUk hdd hdv
  have hd : ∀ j g h, dd j (g * h) = dd j g + bar p U g * dd j h := fun j => (hdd j).2
  have haug : ∀ i, (fun g => aug p U (dd i g)) = ε₁ i := fun i =>
    eps1_unique p hx hE1 i _ (fun a b => by simp only [hd, map_add, map_mul, aug_bar, one_mul])
      ((hdd i).1.comp _) (fun j => by
        simp only [hdv]
        by_cases h : j = i
        · subst h; simp
        · simp [h, Ne.symm h])
  intro i g
  refine ⟨congrFun (haug i) g, fun l => ?_⟩
  have hf := (hE1 l).2.1
  have hf0 : ∀ u ∈ U, ε₁ l u = 0 := hUk l
  have e := eps2_unique p hx hE1 l i (fun g => coeffWeightedSum p U (quotientOutFun p U (ε₁ l)) (dd i g))
    (ε₂ l i) (fun a b => by
      simp only [hd, coeffWeightedSum_add, coeffWeightedSum_bar_mul p U (ε₁ l) hf hf0]
      rw [congrFun (haug i) b]; ring)
    (hE2 l i).2.1 ((hdd i).1.comp (coeffWeightedSum p U (quotientOutFun p U (ε₁ l)))) (hE2 l i).1 (fun m => by
      simp only [hdv, (hE2 l i).2.2]
      split_ifs
      · rw [MonoidAlgebra.one_def, coeffWeightedSum_single, one_mul, ← QuotientGroup.mk_one,
          quotientOutFun_mk p U (ε₁ l) hf hf0]
        exact hf0 1 U.one_mem
      · exact coeffWeightedSum_zero p U _)
  exact congrFun e g

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
