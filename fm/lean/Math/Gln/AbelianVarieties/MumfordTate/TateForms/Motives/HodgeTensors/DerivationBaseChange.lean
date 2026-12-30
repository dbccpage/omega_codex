import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {S J : Type} [CommRing S] [Fintype J] [DecidableEq J]

theorem ev_one (w : (J → Fin n) → S) : ev w 1 = w := by
  funext I
  unfold ev
  rw [Finset.sum_eq_single I]
  · simp [Matrix.one_apply]
  · intro i _ hi
    obtain ⟨s, hs⟩ : ∃ s, i s ≠ I s := by
      by_contra hc
      push_neg at hc
      exact hi (funext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [Matrix.one_apply, hs]), mul_zero]
  · intro hI
    exact absurd (Finset.mem_univ I) hI

theorem ev_mul (w : (J → Fin n) → S) (R T : Matrix (Fin n) (Fin n) S) :
    ev (ev w R) T = ev w (R * T) := by
  funext I
  simp only [ev, Matrix.mul_apply]
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem der_comm (X Y : Matrix (Fin n) (Fin n) S) (w : (J → Fin n) → S) :
    der (X * Y - Y * X) w = der Y (der X w) - der X (der Y w) := by
  funext I
  set E : Matrix (Fin n) (Fin n) S → Matrix (Fin n) (Fin n) S → J → J → S := fun A B t s =>
    ∑ b, ∑ a, w (Function.update (Function.update I t b) s a) * A a (Function.update I t b s) *
      B b (I t) with hE
  have hder : ∀ A B, der B (der A w) I = ∑ t, ∑ s, E A B t s := by
    intro A B
    simp only [hE, der, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
  have hoff : ∀ t s, t ≠ s → E X Y t s = E Y X s t := by
    intro t s hts
    simp only [hE, Function.update_of_ne hts.symm, Function.update_of_ne hts]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Function.update_comm hts]
    ring
  have hdiag : ∀ A B s, E A B s s = ∑ a, w (Function.update I s a) * (A * B) a (I s) := by
    intro A B s
    simp only [hE, Function.update_idem, Function.update_self, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hterm : ∀ t s, E X Y t s - E Y X s t = if t = s then E X Y t t - E Y X t t else 0 := by
    intro t s
    split_ifs with hts
    · subst hts; rfl
    · rw [hoff t s hts, sub_self]
  have hswap : ∑ t, ∑ s, E Y X t s = ∑ t, ∑ s, E Y X s t := Finset.sum_comm
  have hinner : ∀ t, ∑ s, E X Y t s - ∑ s, E Y X s t =
      ∑ a, w (Function.update I t a) * (X * Y) a (I t) -
        ∑ a, w (Function.update I t a) * (Y * X) a (I t) := by
    intro t
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun s _ => hterm t s, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ _), hdiag, hdiag]
  rw [Pi.sub_apply, hder, hder, hswap, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun t _ => hinner t]
  simp only [der, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem der_ev {X X' R : Matrix (Fin n) (Fin n) S} (h : R * X' = X * R) (w : (J → Fin n) → S) :
    der X' (ev w R) = ev (der X w) R := by
  funext I
  have swap : ∀ (s : J) (G : (J → Fin n) → Fin n → S),
      ∑ i, ∑ a, G (Function.update i s a) (i s) = ∑ j, ∑ c, G j c := by
    intro s G
    let e : (J → Fin n) × Fin n ≃ (J → Fin n) × Fin n :=
      { toFun := fun p => (Function.update p.1 s p.2, p.1 s)
        invFun := fun p => (Function.update p.1 s p.2, p.1 s)
        left_inv := fun p => Prod.ext
          (by simp only [Function.update_idem, Function.update_eq_self])
          (by simp only [Function.update_self])
        right_inv := fun p => Prod.ext
          (by simp only [Function.update_idem, Function.update_eq_self])
          (by simp only [Function.update_self]) }
    have := e.sum_comp (fun p => G p.1 p.2)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at this
    exact this
  have hP : ∀ (s : J) (i K : J → Fin n) (a c : Fin n),
      ∏ t, R (Function.update i s c t) (Function.update K s a t) =
        R c a * ∏ t ∈ Finset.univ.erase s, R (i t) (K t) := by
    intro s i K a c
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Function.update_self,
      Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun t ht => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ht),
        Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  have hL : ∀ s, ∑ a, (∑ i, w i * ∏ t, R (i t) (Function.update I s a t)) * X' a (I s)
      = ∑ i, ∑ c, w i * (∏ t ∈ Finset.univ.erase s, R (i t) (I t)) * (X (i s) c * R c (I s)) := by
    intro s
    have h1 : ∀ (i : J → Fin n) (a : Fin n), ∏ t, R (i t) (Function.update I s a t) =
        R (i s) a * ∏ t ∈ Finset.univ.erase s, R (i t) (I t) := by
      intro i a
      have := hP s i I a (i s)
      rwa [Function.update_eq_self] at this
    simp_rw [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (R * X') (i s) (I s) = (X * R) (i s) (I s) := by rw [h]
    simp only [Matrix.mul_apply] at h2
    calc _ = w i * (∏ t ∈ Finset.univ.erase s, R (i t) (I t)) *
          ∑ a, R (i s) a * X' a (I s) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = _ := by rw [h2, Finset.mul_sum]
  have hR : ∀ s, ∑ i, ∑ a, w (Function.update i s a) * X a (i s) * ∏ t, R (i t) (I t)
      = ∑ i, ∑ c, w i * (∏ t ∈ Finset.univ.erase s, R (i t) (I t)) * (X (i s) c * R c (I s)) := by
    intro s
    have := swap s (fun j c => w j * X (j s) c * ∏ t, R (Function.update j s c t) (I t))
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
    have h3 := hP s j I (I s) c
    rw [Function.update_eq_self] at h3
    rw [h3]
    ring
  simp only [der, ev]
  rw [Finset.sum_congr rfl fun s _ => hL s]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => (hR s).symm

theorem der_one (w : (J → Fin n) → S) : der 1 w = (Fintype.card J : S) • w := by
  funext I
  simp [der, Matrix.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem ev_two (E R : Matrix (Fin n) (Fin n) S) :
    ev (fun i : Fin 2 → Fin n => E (i 0) (i 1)) R = fun i => (Rᵀ * E * R) (i 0) (i 1) := by
  funext I
  simp only [ev, Matrix.mul_apply, Matrix.transpose_apply, Fin.prod_univ_two, Finset.sum_mul]
  rw [Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin n)
    (fun x : Fin 2 → Fin n => E (x 0) (x 1) * (R (x 0) (I 0) * R (x 1) (I 1)))
    (fun p => E p.1 p.2 * (R p.1 (I 0) * R p.2 (I 1))) (fun _ => rfl), Fintype.sum_prod_type,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem der_two (E X : Matrix (Fin n) (Fin n) S) :
    der X (fun i : Fin 2 → Fin n => E (i 0) (i 1)) = fun i => (Xᵀ * E + E * X) (i 0) (i 1) := by
  funext I
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [der, Fin.sum_univ_two, Function.update_self, Function.update_of_ne h10,
    Function.update_of_ne h10.symm, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mem_span_rat {F I T : Type} [Field F] [CharZero F] [Fintype I] (a : T → I → ℚ) {x : I → F}
    (h : ∀ t, ∑ i, (a t i : F) * x i = 0) :
    x ∈ Submodule.span F ((fun (y : I → ℚ) i => (y i : F)) '' {y | ∀ t, ∑ i, a t i * y i = 0}) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ F
  let K : Finset (Module.Basis.ofVectorSpaceIndex ℚ F) :=
    Finset.univ.biUnion fun i => (B.repr (x i)).support
  have hx : x = ∑ k ∈ K, B k • fun i => ((B.repr (x i) k : ℚ) : F) := by
    funext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [← B.linearCombination_repr (x i)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun i => (B.repr (x i)).support) (Finset.mem_univ i))]
    · exact Finset.sum_congr rfl fun k _ => by rw [Rat.smul_def, mul_comm]
    · intro k _
      exact zero_smul _ _
  rw [hx]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨fun i => B.repr (x i) k, ?_, rfl⟩)
  intro t
  have := congrArg (fun v => B.repr v k) (h t)
  simp only [map_sum, map_zero, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.coe_zero, Pi.zero_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Rat.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem tensor_derivation_eq_sum_entries (X : Matrix (Fin n) (Fin n) S) (w : (J → Fin n) → S) (I : J → Fin n) :
    der X w I = ∑ p : Fin n × Fin n,
      (∑ s, if I s = p.2 then w (Function.update I s p.1) else 0) * X p.1 p.2 := by
  simp only [der, Finset.sum_mul, ite_mul, zero_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

theorem der_baseChange {F : Type} [Field F] [CharZero F] {T : Type} {J : T → Type}
    [∀ t, Fintype (J t)] [∀ t, DecidableEq (J t)] (w : ∀ t, (J t → Fin n) → ℚ)
    {X : Matrix (Fin n) (Fin n) F} (h : ∀ t, der X (fun i => (w t i : F)) = 0) :
    X ∈ Submodule.span F ((fun Y : Matrix (Fin n) (Fin n) ℚ => Y.map (↑)) ''
      {Y | ∀ t, der Y (w t) = 0}) := by
  let a : (Σ t, (J t → Fin n)) → Fin n × Fin n → ℚ := fun q p =>
    ∑ s, if q.2 s = p.2 then w q.1 (Function.update q.2 s p.1) else 0
  have hx := mem_span_rat (F := F) a (x := fun p : Fin n × Fin n => X p.1 p.2) (by
    rintro ⟨t, I⟩
    have := congrFun (h t) I
    rw [tensor_derivation_eq_sum_entries] at this
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [a, Rat.cast_sum, apply_ite (Rat.cast : ℚ → F), Rat.cast_zero])
  let L : (Fin n × Fin n → F) →ₗ[F] Matrix (Fin n) (Fin n) F :=
    { toFun := fun v => Matrix.of fun i j => v (i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL := Submodule.apply_mem_span_image_of_mem_span L hx
  have hLX : L (fun p => X p.1 p.2) = X := rfl
  rw [hLX] at hL
  refine Submodule.span_mono ?_ hL
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  refine ⟨Matrix.of fun i j => y (i, j), ?_, rfl⟩
  intro t
  funext I
  rw [tensor_derivation_eq_sum_entries]
  exact hy ⟨t, I⟩

end MumfordTateTateForms
