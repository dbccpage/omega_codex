import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.PermutedDirectSum

open Subgroup
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.AbelP
open FlatP
variable {G : Cpt} {A : Subgroup G} [A.Normal] {Y : Subgroup (CircleCharacters A)}

theorem act_mul (g : G) (x y : CircleCharacters A) : act g (x * y) = act g x * act g y := rfl
theorem act_pow (g : G) (x : CircleCharacters A) (n : ℕ) : act g (x ^ n) = act g x ^ n := map_pow (actHom g) x n
theorem act_div (g : G) (x y : CircleCharacters A) : act g (x / y) = act g x / act g y := map_div (actHom g) x y

theorem trc_act_eq_act_trc {U : Subgroup G} [Fintype (G ⧸ U)] {θ : CircleCharacters A → CircleCharacters A} (st : Stable Y) (e : ∀ y ∈ Y, ∀ g ∈ U, θ (act g y) = act g (θ y))
    (g : G) {y} (m : y ∈ Y) : trc U θ (act g y) = act g (trc U θ y) := by
  simp only [trc, finprod_eq_prod_of_fintype, act_prod]
  refine (Fintype.prod_equiv (MulAction.toPerm g) _ _ fun x => ?_).symm
  have : (g • x).out⁻¹ * (g * x.out) ∈ U := by
    rw [← QuotientGroup.eq, ← smul_eq_mul, ← MulAction.Quotient.smul_mk]; simp
  have := e _ (st x.out⁻¹ y m) _ this
  rw [act_act, mul_assoc, mul_inv_cancel_right] at this
  rw [MulAction.toPerm_apply, act_act, act_act, this, act_act, mul_inv_cancel_left]

theorem two {V : Subgroup G} [V.Normal] {c g : G} (c2 : c ^ 2 ∈ V) (m : g ∈ zpowers c ⊔ V) : g ∈ V ∨ ∃ v ∈ V, g = c * v := by
  obtain ⟨_, ⟨k, rfl⟩, v, hv, rfl⟩ := mem_sup_of_normal_right.1 m
  have (q : ℤ) : c ^ (2 * q) * v ∈ V := mul_mem (by rw [zpow_mul]; exact zpow_mem (by exact_mod_cast c2) q) hv
  obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' k
  · exact .inl (this q)
  · exact .inr ⟨_, this q, by dsimp only; group⟩

theorem core {V : Subgroup G} [V.Normal] (o : IsOpen (V : Set G)) {c : G} (c2 : c ^ 2 ∈ V) (μ : CircleCharacters A → ℤ) (st : Stable Y)
    (tf : ∀ y ∈ Y, ∀ n : ℕ, 0 < n → y ^ n = 1 → y = 1) (tv : ∀ v ∈ V, ∀ y ∈ Y, act v y = y)
    (add : ∀ x ∈ Y, ∀ y ∈ Y, μ (x * y) = μ x + μ y) (neg : ∀ y ∈ Y, μ (act c y) = -μ y)
    (dv : ∀ y ∈ Y, ∀ n : ℕ, 0 < n → (∀ g, μ (act g y) = 0) → ∃ ψ ∈ Y, ψ ^ n = y)
    {η₀} (m₀ : η₀ ∈ Y) (e₀ : μ η₀ = 1) (z₀ : ∀ g ∉ zpowers c ⊔ V, μ (act g η₀) = 0)
    (re : ∀ y ∈ Y, Realised V y) (r1 : ∀ H, Realised H (1 : CircleCharacters A)) :
    ∃ (n : ℕ) (U : Fin n → Subgroup G) (θ : Fin n → CircleCharacters A → CircleCharacters A), (∀ k, Piece Y (U k) (θ k)) ∧ ∀ y ∈ Y, ∏ k, trc (U k) (θ k) y = y := by
  set U := zpowers c ⊔ V with hU
  let M : Y →* Multiplicative ℤ := .mk' (fun y => .ofAdd (μ y)) fun x y => add _ x.2 _ y.2
  have zp (y) (m : y ∈ Y) (k : ℤ) : μ (y ^ k) = k * μ y := map_zpow M ⟨y, m⟩ k
  have sb (x) (l : x ∈ Y) (y) (m : y ∈ Y) : μ (x / y) = μ x - μ y := map_div M ⟨x, l⟩ ⟨y, m⟩
  have un (x) (l : x ∈ Y) (y) (m : y ∈ Y) (n : ℕ) (p : 0 < n) (e : x ^ n = y ^ n) : x = y :=
    div_eq_one.1 (tf _ (div_mem l m) n p (by rw [div_pow, e, div_self']))
  have tw (g) (m : g ∈ U) : g ∈ V ∨ ∀ y ∈ Y, act g y = act c y :=
    (two c2 m).imp_right fun ⟨v, a, b⟩ y m => by rw [b, ← act_act, tv v a y m]
  have cU : c ∈ U := mem_sup_left (mem_zpowers c)
  have cc (y) (m : y ∈ Y) : act c (act c y) = y := by rw [act_act, ← sq, tv _ c2 y m]
  obtain ⟨η, m₁, e₁, z₁, i₁⟩ : ∃ η ∈ Y, μ η = 1 ∧ (∀ g ∉ U, μ (act g η) = 0) ∧ act c η = η⁻¹ := by
    have mc := st c _ m₀
    have z (g) : μ (act g (η₀ * act c η₀)) = 0 := by
      rw [act_mul, add _ (st _ _ m₀) _ (st _ _ mc)]
      by_cases h : g ∈ U
      · rcases tw g h with k | k
        · rw [tv g k _ m₀, tv g k _ mc, neg _ m₀]; simp
        · rw [k _ m₀, k _ mc, neg _ mc]; simp
      · rw [act_act, z₀ g h, z₀ _ (by rwa [U.mul_mem_cancel_right cU])]; rfl
    obtain ⟨ψ, m, e⟩ := dv _ (mul_mem m₀ mc) 2 two_pos z
    have k (g) : μ (act g (η₀ / ψ)) = μ (act g η₀) := by
      have := z g
      rw [← e, sq, act_mul, add _ (st _ _ m) _ (st _ _ m)] at this
      rw [act_div, sb _ (st _ _ m₀) _ (st _ _ m)]; omega
    have f : act c ψ = ψ := un _ (st _ _ m) _ m 2 two_pos (by rw [← act_pow, e, act_mul, cc _ m₀, mul_comm])
    refine ⟨η₀ / ψ, div_mem m₀ m, by simpa only [act_one, e₀] using k 1, fun g h => (k g).trans (z₀ g h), ?_⟩
    rw [act_div, f, inv_div, div_eq_div_iff_mul_eq_mul, ← sq, e, mul_comm]
  have := V.quotient_finite_of_isOpen o
  have := U.quotient_finite_of_isOpen (isOpen_mono le_sup_right o)
  have := Fintype.ofFinite (G ⧸ V)
  have := Fintype.ofFinite (G ⧸ U)
  let θ (y : CircleCharacters A) := η ^ μ y
  have θm (y) : θ y ∈ Y := zpow_mem m₁ _
  have θe (y) (m : y ∈ Y) (g) (h : g ∈ U) : θ (act g y) = act g (θ y) := by
    rcases tw g h with k | k
    · rw [tv g k _ m, tv g k _ (θm y)]
    · rw [k _ m, k _ (θm y), act_zpow, i₁, inv_zpow']; exact congrArg (η ^ ·) (neg y m)
  have θa (x) (l : x ∈ Y) (y) (m : y ∈ Y) : θ (x * y) = θ x * θ y := by simp only [θ, add x l y m, zpow_add]
  have Tm (y) : trc U θ y ∈ Y := by rw [trc, finprod_eq_prod_of_fintype]; exact prod_mem fun x _ => st _ _ (θm _)
  have Ta (x) (l : x ∈ Y) (y) (m : y ∈ Y) : trc U θ (x * y) = trc U θ x * trc U θ y := by
    simp only [trc, finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib, act_mul, θa _ (st _ _ l) _ (st _ _ m)]
  have Tμ (y) (m : y ∈ Y) : μ (trc U θ y) = μ y := by
    have : μ (trc U θ y) = ∑ x : G ⧸ U, μ (act x.out (θ (act x.out⁻¹ y))) := by
      have := congrArg Multiplicative.toAdd (map_prod M (fun x : G ⧸ U => ⟨act x.out (θ (act x.out⁻¹ y)), st _ _ (θm _)⟩) Finset.univ)
      rw [toAdd_prod] at this
      refine .trans (congrArg μ ?_) this
      rw [trc, finprod_eq_prod_of_fintype, SubmonoidClass.coe_finsetProd]
    have io (x : G ⧸ U) : x.out ∈ U ↔ x = (1 : G) := by
      conv_rhs => rw [← x.out_eq', QuotientGroup.eq, mul_one, inv_mem_iff]
    rw [this, Finset.sum_eq_single ((1 : G) : G ⧸ U) _ (by simp), ← θe _ (st _ _ m) _ ((io _).2 rfl), act_act, mul_inv_cancel, act_one,
      zp _ m₁, e₁, mul_one]
    intro x _ n
    rw [act_zpow, zp _ (st _ _ m₁), z₁ _ (mt (io x).1 n), mul_zero]
  have N0 : 0 < Fintype.card (G ⧸ V) := Fintype.card_pos
  choose! ρ ρm ρe using fun y (m : y ∈ Y) => dv _ (div_mem m (Tm y)) _ N0 fun g => by
    rw [act_div, ← trc_act_eq_act_trc st θe g m, sb _ (st _ _ m) _ (Tm _), Tμ _ (st _ _ m), sub_self]
  have ρa (y) (m : y ∈ Y) (g) : ρ (act g y) = act g (ρ y) := un _ (ρm _ (st _ _ m)) _ (st _ _ (ρm _ m)) _ N0 (by
    rw [← act_pow, ρe _ m, ρe _ (st _ _ m), act_div, trc_act_eq_act_trc st θe g m])
  have nV (g) : Normalises g V := fun p => by rw [‹V.Normal›.mem_comm_iff, inv_mul_cancel_left]
  refine ⟨2, ![U, V], ![θ, ρ], Fin.forall_fin_two.2 ⟨⟨V, c, o, nV c, rfl, fun y m => ⟨θm y, θa y m, θe y m, fun g h => tv g h _ (θm y), fun H a b f => ?_⟩⟩,
    ⟨V, 1, o, nV 1, by simp, fun y m => ⟨ρm y m, fun x l => ?_, fun g _ => ρa y m g, fun g h => tv g h _ (ρm y m), fun H a b _ => ?_⟩⟩⟩, fun y m => ?_⟩
  · by_cases h : H ≤ V
    · obtain rfl := le_antisymm a h
      exact re _ (θm y)
    · obtain ⟨g, p, q⟩ := SetLike.not_le_iff_exists.1 h
      have := congrArg μ (((tw g (b p)).resolve_left q _ (θm y)).symm.trans (f g p))
      change _ = μ (θ y) at this
      rw [neg _ (θm y), zp _ m₁, e₁] at this
      show Realised H (η ^ μ y)
      rw [show μ y = 0 by omega, zpow_zero]; exact r1 H
  · refine un _ (ρm _ (mul_mem m l)) _ (mul_mem (ρm _ m) (ρm _ l)) _ N0 ?_
    show ρ _ ^ _ = (ρ _ * ρ _) ^ _
    rw [mul_pow, ρe _ m, ρe _ l, ρe _ (mul_mem m l), Ta _ m _ l, mul_div_mul_comm]
  · obtain rfl : V = H := le_antisymm a b
    exact re _ (ρm y m)
  · rw [Fin.prod_univ_two]
    show trc U θ y * trc V ρ y = y
    have : trc V ρ y = y / trc U θ y := by
      rw [← ρe y m]
      simp only [trc, finprod_eq_prod_of_fintype, ρa y m, act_act, mul_inv_cancel, act_one, Finset.prod_const, Finset.card_univ]
    rw [this, mul_div_cancel]

end GeneralLinearForms.Unique.AbelP
