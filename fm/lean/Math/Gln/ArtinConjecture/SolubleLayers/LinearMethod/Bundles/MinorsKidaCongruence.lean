import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ShuffleTensor
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Charts Function Matrix

variable {ι ι' G K : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Group G] [Fintype G] [DecidableEq G] [Field K]
  {p : ℕ} [Fact p.Prime]

def zone {β κ : Type} (X : β → Bool) (a : β → κ) (b : Bool) (k : κ) : Prop := ∃ j, X j = b ∧ a j = k

theorem exists_fr {w : (ι → ι ⊕ ι) → K} (h : IsPluckerVector w) {J} (n : w (sel J) ≠ 0) : ∃ F : Matrix (ι ⊕ ι) ι K, w = w (sel J) • pluckerVector₂ F ∧
    (∀ i j, F (sel J i) j = if i = j then 1 else 0) ∧ (∀ j, (F · j) ∈ space w) ∧ ∀ v ∈ space w, ∀ k, v k = ∑ j, F k j * v (sel J j) := by
  rw [h.space_eq n.isUnit]
  exact ⟨_, h.eq_smul_chart n.isUnit, frame_chartCoordinate _ _, fun j => by simp [mem_graph', one_apply], fun v hv => congrFun (eq_frame_mulVec hv)⟩

theorem tensor_of_fr {w : Pair ι K} {c : Bool → K} {F : Bool → Matrix _ ι K} (h : ∀ t, w t = c t • pluckerVector₂ (F t)) (X a) :
    tensor w X a = c true * c false * pluckerVector₂ (big F) fun j => (X j, a j) := by
  rw [show w = _ from funext h, tensor_smul, ← tensor_pluck]; rfl

omit [Fintype ι] [Fintype ι'] in
theorem sum_map_select {f : ι → ι'} {J J' z} (h : f z ∈ J' ↔ z ∈ J) : Sum.map f f (sel J z) = sel J' (f z) := by
  by_cases k : z ∈ J <;> simp [sel, h, k]

theorem tensor_ext {w : Pair ι K} {w' : Pair ι' K} (h : ∀ t, IsPluckerVector (w t)) (h' : ∀ t, IsPluckerVector (w' t)) {f : ι → ι'} (hf : Injective f)
    {c : K} (hc : c ≠ 0) (ne : ∀ t, ∃ J, w t (sel J) ≠ 0) (eq : ∀ t J, w' t (sel (Finset.image f J)) = c * w t (sel J))
    (drop : ∀ t, ∀ v ∈ space (w' t), (∀ z ∉ Set.range f, v (.inl z) = 0) → v ∘ Sum.map f f ∈ space (w t)) {r X} (hX : Fits r X) :
    ∃ X', Fits r X' ∧ ∀ a, ∃ a', tensor w' X' a' = c ^ 2 * tensor w X a ∧
      ∀ b k, zone X' a' b k ↔ zone X (Sum.map f f ∘ a) b k ∨ ∃ z ∉ Set.range f, .inl z = k := by
  choose J n using ne
  choose F e _ _ ex using fun t => exists_fr (h t) (n t)
  choose F' e' one mem _ using fun t => exists_fr (h' t) ((eq t (J t)).trans_ne (mul_ne_zero hc (n t)))
  let ν := {z // z ∉ Set.range f}
  have nf (z : ν) (j) : z.1 ≠ f j := fun e => z.2 ⟨j, e.symm⟩
  have new (t) (z : ν) (j) : F' t (.inl z) j = if z = j then 1 else 0 := by simpa [sel, (nf z _).symm] using one t z j
  have old (t k j) : F' t (Sum.map f f k) (f j) = F t k j := by
    simpa [sum_map_select hf.mem_finset_image, one, hf.eq_iff] using
      ex t _ (drop t _ (mem t (f j)) fun z hz => (new t ⟨z, hz⟩ _).trans (if_neg (nf _ _))) k
  let e₀ : ι ⊕ ν ≃ ι' := .ofBijective (Sum.elim f (↑)) ⟨hf.sumElim Subtype.coe_injective fun _ _ => (nf _ _).symm, fun z =>
    (em (z ∈ Set.range f)).elim (fun ⟨j, e⟩ => ⟨.inl j, e⟩) fun k => ⟨.inr ⟨z, k⟩, rfl⟩⟩
  let E := (Equiv.sumSumSumComm ι ι ν ν).trans (e₀.sumCongr e₀)
  have El (k) : E (.inl k) = Sum.map f f k := by cases k <;> rfl
  have Er (k) : E (.inr k) = Sum.map Subtype.val Subtype.val k := by cases k <;> rfl
  refine ⟨Sum.elim X Sum.isLeft ∘ E.symm, ?_, fun a => ⟨Sum.elim (Sum.map f f ∘ a) (fun k => .inl (k.elim id id).1) ∘ E.symm, ?_, fun b k => ?_⟩⟩
  · rw [Fits, Fintype.card_subtype, Finset.card_filter] at hX ⊢
    rw [← E.sum_comp, Fintype.sum_sum_type, ← Fintype.card_congr e₀]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, hX, Sum.elim_inr]
    rw [Fintype.sum_sum_type]; simp; omega
  · rw [tensor_of_fr e, tensor_of_fr e', eq, eq, pluckerVector₂, ← det_submatrix_equiv_self E,
      show submatrix _ E E = fromBlocks ((big F).submatrix (fun j => (X j, a j)) id) (of fun j k => big F' (X j, Sum.map f f (a j)) (E (.inr k)))
        0 (fromBlocks 1 1 0 1) from ?_]
    · simp [pluckerVector₂]; ring
    ext i j
    simp only [submatrix_apply, Function.comp_apply, Equiv.symm_apply_apply]
    rcases i with i | i | i <;> rcases j with (j | j) | j | j <;> simp [big, El, Er, old, new, nf, one_apply, Subtype.coe_inj]
  · rw [zone, E.surjective.exists, Sum.exists]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact or_congr .rfl ⟨fun ⟨j, _, e⟩ => ⟨_, (j.elim id id).2, e⟩, fun ⟨z, hz, e⟩ => b.rec ⟨.inr ⟨z, hz⟩, rfl, e⟩ ⟨.inl ⟨z, hz⟩, rfl, e⟩⟩

variable [CharP K p] (hG : IsPGroup p G)
include hG

structure Aug (M : Matrix (ι × G) (ι × G) K) (m : Matrix ι ι K) : Prop where
  inv : ∀ g i j x y, M (i, g * x) (j, g * y) = M (i, x) (j, y)
  sum : ∀ i j x, ∑ y, M (i, x) (j, y) = m i j

theorem Aug.det_eq_zero {M : Matrix (ι × G) (ι × G) K} {m} (h : Aug M m) : M.det = 0 ↔ m.det = 0 := by
  have pull (v : ι → K) (z) : (M *ᵥ (v ∘ Prod.fst)) z = (m *ᵥ v) z.1 := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, ← Finset.sum_mul, h.sum z.1 _ z.2]
  simp only [← exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨v, n, z⟩ => ?_, fun ⟨v, n, z⟩ => ⟨v ∘ Prod.fst, fun e => n (funext fun i => congrFun e (i, 1)), funext fun _ => by simp [pull, z]⟩⟩
  let := ZMod.algebra K p
  let C := Submodule.span (ZMod p) (Set.range v)
  have : Module.Finite (ZMod p) C := .span_of_finite _ (Set.finite_range v)
  have : Finite C := Module.finite_of_finite (ZMod p)
  let W : Submodule (ZMod p) (ι × G → K) := (LinearMap.ker M.mulVecLin).restrictScalars (ZMod p) ⊓ Submodule.pi .univ fun _ => C
  have : Finite W := .of_injective (fun (x : W) z => (⟨x.1 z, x.2.2 z trivial⟩ : C)) fun a b e => Subtype.ext (funext fun z => congr(($e z).1))
  let : MulAction G W :=
    { smul g x := ⟨fun z => x.1 (z.1, g⁻¹ * z.2), funext fun z => Eq.trans
        (Fintype.sum_equiv (.prodCongr (.refl _) (.mulLeft g⁻¹)) _ _ fun ⟨j, y⟩ => congrArg (· * _) (h.inv g⁻¹ z.1 j z.2 y).symm)
        (congrFun x.2.1 (z.1, g⁻¹ * z.2)), fun z _ => x.2.2 _ trivial⟩
      one_smul x := Subtype.ext (funext fun z => congrArg x.1 (by simp))
      mul_smul a b x := Subtype.ext (funext fun z => congrArg x.1 (by simp [mul_assoc])) }
  have : Nontrivial W := ⟨⟨v, z, fun z _ => Submodule.subset_span ⟨z, rfl⟩⟩, 0, fun e => n congr(($e).1)⟩
  obtain ⟨x, fix, n⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point W
    (by rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]; exact dvd_pow_self _ Module.finrank_pos.ne') (a := 0) fun _ => rfl
  have e : (fun i => x.1 (i, 1)) ∘ Prod.fst = x.1 := funext fun z => Eq.trans (congrArg x.1 (by simp)) congr(($(fix z.2)).1 z)
  exact ⟨fun i => x.1 (i, 1), fun z => n (Subtype.ext (by rw [← e, z]; rfl)), funext fun i => by rw [← pull _ (i, 1), e]; exact congrFun x.2.1 _⟩

theorem Aug.det {M : Matrix (ι × G) (ι × G) K} {m} (h : Aug M m) : M.det = m.det ^ Fintype.card G := by
  by_cases z : m.det = 0
  · simp [z, h.det_eq_zero hG]
  let N := M * blockDiagonal fun _ : G => m⁻¹
  have hN (z j y) : N z (j, y) = ∑ k, M z (k, y) * m⁻¹ k j := by simp [N, mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  have a : Aug N 1 := ⟨by simp [hN, h.inv], fun i j x => by
    simp only [hN]; rw [Finset.sum_comm, ← mul_nonsing_inv m (Ne.isUnit z)]; simp [← Finset.sum_mul, h.sum, mul_apply]⟩
  suffices N.det = 1 by simpa [N, mul_inv_eq_one₀ (pow_ne_zero _ z)] using this
  let f := algebraMap K (AlgebraicClosure K)
  apply f.injective
  rw [f.map_det, det_eq_prod_roots_charpoly, map_one]
  refine Multiset.prod_eq_one fun x hx => ?_
  have r := (Polynomial.isRoot_of_mem_roots hx).eq_zero
  rw [eval_charpoly, Aug.det_eq_zero hG (m := diagonal fun _ => x - 1) ⟨by simp [diagonal_apply, a.inv], fun i j _ => by
    by_cases e : i = j <;> simp [diagonal_apply, ← map_sum, a.sum, e]⟩] at r
  simp [sub_eq_zero] at r; exact r.1

theorem tensor_kida {w : Pair ι K} {w' : Pair ι' K} (h : ∀ t, IsPluckerVector (w t)) (h' : ∀ t, IsPluckerVector (w' t)) (e₀ : ι × G ≃ ι') {π : ι' → ι}
    {act : G → ι' → ι'} (hπ : ∀ x, π (e₀ x) = x.1) (ha : ∀ z g k, e₀ (z, g * k) = act g (e₀ (z, k))) {c : Bool → K} (hc : ∀ t, c t ≠ 0)
    (ne : ∀ t, ∃ J, w t (sel J) ≠ 0) (eq : ∀ t J, w' t (sel {z | π z ∈ J}) = c t * w t (sel J) ^ Fintype.card G)
    (stable : ∀ t g, ∀ v ∈ space (w' t), v ∘ Sum.map (act g) (act g) ∈ space (w' t))
    (pull : ∀ t, ∀ v ∈ space (w t), v ∘ Sum.map π π ∈ space (w' t)) {r X} (hX : Fits r X) (a) :
    ∃ X' a', Fits (Fintype.card G * r) X' ∧ tensor w' X' a' = c true * c false * tensor w X a ^ Fintype.card G ∧
      ∀ b k, zone X' a' b k ↔ zone X a b (Sum.map π π k) := by
  choose J n using ne
  choose F e one mem _ using fun t => exists_fr (h t) (n t)
  choose F' e' one' mem' ex using fun t => exists_fr (h' t) ((eq t (J t)).trans_ne (mul_ne_zero (hc t) (pow_ne_zero _ (n t))))
  let E := (Equiv.sumProdDistrib ι ι G).trans (e₀.sumCongr e₀)
  have El (z g) : E (.inl z, g) = .inl (e₀ (z, g)) := rfl
  have Er (z g) : E (.inr z, g) = .inr (e₀ (z, g)) := rfl
  have Eπ (k g) : Sum.map π π (E (k, g)) = k := by cases k <;> simp [El, Er, hπ]
  have Ea (k g x) : Sum.map (act g) (act g) (E (k, x)) = E (k, g * x) := by cases k <;> simp [El, Er, ha]
  have Es (t z g) : sel {z | π z ∈ J t} (e₀ (z, g)) = E (sel (J t) z, g) := by by_cases k : z ∈ J t <;> simp [sel, hπ, k, El, Er]
  have ex' (t v hv k) := (ex t v hv k).trans (e₀.sum_comp _).symm
  simp only [Fintype.sum_prod_type_right, Es] at ex'
  have inv (t g k j x y) : F' t (E (k, g * x)) (e₀ (j, g * y)) = F' t (E (k, x)) (e₀ (j, y)) := by
    have := ex' t _ (stable t g _ (mem' t (e₀ (j, g * y)))) (E (k, x))
    simp only [Function.comp_apply, Ea] at this
    simpa [← Es, one', ite_and] using this
  have sum (t k j x) : ∑ y, F' t (E (k, x)) (e₀ (j, y)) = F t k j := by simpa [Eπ, one] using (ex' t _ (pull t _ (mem t j)) (E (k, x))).symm
  refine ⟨X ∘ Sum.map π π, E ∘ Prod.map a id ∘ E.symm, ?_, ?_, fun b k => ?_⟩
  · rw [Fits, Fintype.card_subtype, Finset.card_filter] at hX ⊢
    rw [← E.sum_comp, Fintype.sum_prod_type_right, ← Fintype.card_congr e₀]
    simp only [Function.comp_apply, Eπ, hX]; simp; ring
  · rw [tensor_of_fr e, tensor_of_fr e', eq, eq, pluckerVector₂, ← det_submatrix_equiv_self E, Aug.det hG (m := (big F).submatrix (fun j => (X j, a j)) id)]
    · rw [pluckerVector₂]; ring
    refine ⟨fun g i j x y => ?_, fun i j x => ?_⟩ <;> simp only [submatrix_apply, Function.comp_apply, Eπ, Equiv.symm_apply_apply] <;>
      cases j <;> simp [big, El, Er, inv, sum, Eπ]
  · obtain ⟨⟨k, g⟩, rfl⟩ := E.surjective k
    rw [zone, E.surjective.exists, Prod.exists]
    exact exists_congr fun j => by simp [Eπ]

end ArtinSoluble.L.LagrangianBundles
