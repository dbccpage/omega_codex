import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.CocycleCount
noncomputable section
namespace ArtinSoluble.PoitouTate₃.GreenbergWiles₃
open Function Filter Classical MulAction
variable {G Ω ι κ M M' A : Type} [Group G] [MulAction G Ω] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]
  {U : Subgroup G} {ρ : U → M →+ M} {ρ' : U → M' →+ M'} {𝓖 : Filter G} {n : ℕ}

def sec (x : G ⧸ U) : G := if x = (1 : G) then 1 else x.out
@[simp] theorem mk_sec (x : G ⧸ U) : QuotientGroup.mk (sec x) = x := by unfold sec; split_ifs <;> simp [*]
@[simp] theorem sec_one : sec ((1 : G) : G ⧸ U) = 1 := if_pos rfl
theorem sec_smul (x : G ⧸ U) : (sec x)⁻¹ • x = (1 : G) := by simp [inv_smul_eq_iff]

def sectionCocycle₂ (g : G) (x : G ⧸ U) : U := ⟨(sec x)⁻¹ * (g * sec (g⁻¹ • x)), QuotientGroup.eq.1 (by
  change _ = g • (QuotientGroup.mk (sec (g⁻¹ • x)) : G ⧸ U); rw [mk_sec, mk_sec, smul_inv_smul])⟩
theorem sectionCocycle_mul₄ (a b : G) (x : G ⧸ U) : sectionCocycle₂ (a * b) x = sectionCocycle₂ a x * sectionCocycle₂ b (a⁻¹ • x) := by ext; simp [sectionCocycle₂, mul_assoc, mul_smul]
theorem smul_base (u : U) : u.1⁻¹ • ((1 : G) : G ⧸ U) = (1 : G) := QuotientGroup.eq.2 (by simp)
theorem sectionCocycle_base (u : U) : sectionCocycle₂ u.1 ((1 : G) : G ⧸ U) = u := by ext; simp only [sectionCocycle₂, smul_base]; simp

def ind (ρ : U → M →+ M) (g : G) : (G ⧸ U → M) →+ G ⧸ U → M := .mk' (fun f x => ρ (sectionCocycle₂ g x) (f (g⁻¹ • x))) fun _ _ => by ext; simp
theorem ind_apply (g f x) : ind ρ g f x = ρ (sectionCocycle₂ g x) (f (g⁻¹ • x)) := rfl

variable [Finite (G ⧸ U)]

theorem exists_half {c : G} (h2 : c * c = 1) (hc : ∀ g, g * c * g⁻¹ ∉ U) :
    ∃ Y : Set (G ⧸ U), U.index = 2 * Nat.card Y ∧ ∀ y ∈ Y, c⁻¹ • y ∉ Y := by
  obtain ⟨f, hf⟩ := exists_injective_nat (G ⧸ U)
  have cc (x : G ⧸ U) : c • c • x = x := by rw [← mul_smul, h2, one_smul]
  have ne (x : G ⧸ U) : f x ≠ f (c • x) := QuotientGroup.induction_on x fun g e =>
    hc g⁻¹ (by simpa [mul_assoc] using QuotientGroup.eq.1 (hf e))
  let Y := {x | f x < f (c • x)}
  have hY (x : G ⧸ U) : x ∈ Y ↔ c • x ∈ Yᶜ := by simp [Y, cc, (ne x).le_iff_lt]
  refine ⟨Y, ?_, fun y hy => by rw [inv_eq_of_mul_eq_one_left h2]; exact (hY y).1 hy⟩
  rw [Subgroup.index, ← Nat.card_congr (Equiv.Set.sumCompl Y), Nat.card_sum, two_mul]
  exact congrArg _ (Nat.card_congr ((toPerm c).subtypeEquiv hY)).symm

theorem card_norm (ρ : U → M →+ M) [Finite M] {c : G} (h2 : c * c = 1) (hc : ∀ g, g * c * g⁻¹ ∉ U) :
    Nat.card M ^ (U.index / 2) ≤ Nat.card (Set.range fun f => f + ind ρ c f) := by
  obtain ⟨Y, e, hY⟩ := exists_half h2 hc
  rw [e, Nat.mul_div_cancel_left _ two_pos, ← Nat.card_fun]
  exact Nat.card_le_card_of_surjective (fun f y => f.1 y) fun f =>
    ⟨⟨_, fun x => if h : x ∈ Y then f ⟨x, h⟩ else 0, rfl⟩, funext fun y => by simp [ind_apply, hY y y.2]⟩

theorem card_Z_ind (m : Mod (𝓖.comap Subtype.val) n ρ) [Finite (Z (𝓖.comap Subtype.val) ρ)] :
    Nat.card (Z 𝓖 (ind ρ)) * Nat.card M ≤ Nat.card (Z (𝓖.comap Subtype.val) ρ) * Nat.card M ^ U.index := by
  have := m.finite
  rw [Subgroup.index, ← Nat.card_fun, ← Nat.card_prod, ← Nat.card_prod]
  have mul (h : Z 𝓖 (ind ρ)) (x : G ⧸ U) (g : G) : h.1 (sec x * g) x = h.1 (sec x) x + h.1 g (1 : G) := by
    rw [h.2.1, Pi.add_apply, ind_apply, show sectionCocycle₂ (sec x) x = 1 by ext; simp [sectionCocycle₂, sec_smul], m.one, sec_smul]
  refine Nat.card_le_card_of_injective (fun h => (⟨fun u => h.1.1 u (1 : G),
    fun a b => by simp only [Subgroup.coe_mul, h.1.2.1, Pi.add_apply, ind_apply, sectionCocycle_base, smul_base],
    (h.1.2.2.comap _).mono fun u e => congrFun e _⟩, fun x => h.1.1 (sec x) x + h.2)) ?_
  rintro ⟨h, a⟩ ⟨k, b⟩ e
  have e1 (u : U) : h.1 u (1 : G) = k.1 u (1 : G) := congrArg (·.1.1 u) e
  have e2 (x : G ⧸ U) : h.1 (sec x) x + a = k.1 (sec x) x + b := congrArg (·.2 x) e
  have z (h : Z 𝓖 (ind ρ)) : h.1 1 (1 : G) = 0 := by simpa using mul h (1 : G) 1
  obtain rfl : a = b := by simpa [z] using e2 (1 : G)
  simp only [add_left_inj] at e2
  refine Prod.ext (Subtype.ext (funext₂ fun g x => ?_)) rfl
  have : h.1 (sec x * sectionCocycle₂ g x) x = k.1 (sec x * sectionCocycle₂ g x) x := by rw [mul, mul, e1, e2]
  rw [show sec x * sectionCocycle₂ g x = g * sec (g⁻¹ • x) from mul_inv_cancel_left _ _, h.2.1, k.2.1] at this
  simpa [ind_apply, e2] using this

variable (hU : ∀ᶠ g in 𝓖, g ∈ U) (conj : ∀ t : G, Tendsto (fun g => t⁻¹ * (g * t)) 𝓖 𝓖)
include hU conj

theorem eventually_smul_eq_and_coc {P : U → Prop} (h : ∀ᶠ u in 𝓖.comap Subtype.val, P u) : ∀ᶠ g in 𝓖, ∀ x : G ⧸ U, g⁻¹ • x = x ∧ P (sectionCocycle₂ g x) := by
  refine eventually_all.2 fun x => ((conj (sec x)).eventually (hU.and (eventually_comap.1 h))).mono fun g h => ?_
  have : g⁻¹ • x = x := by rw [inv_smul_eq_iff, ← mk_sec x]; exact QuotientGroup.eq.2 h.1
  exact ⟨this, h.2 _ (by simp [sectionCocycle₂, this])⟩

theorem mod_ind (m : Mod (𝓖.comap Subtype.val) n ρ) : Mod 𝓖 n (ind ρ) :=
  have := m.finite
  ⟨inferInstance, fun _ => funext fun _ => m.tors _, fun f => funext fun x => by
      rw [ind_apply, show sectionCocycle₂ (1 : G) x = 1 by ext; simp [sectionCocycle₂], m.one, inv_one, one_smul],
    fun a b f => funext fun x => by simp [ind_apply, sectionCocycle_mul₄, m.mul, mul_smul],
    (eventually_smul_eq_and_coc hU conj m.triv).mono fun g h f => funext fun x => by simp [ind_apply, h x]⟩

theorem dual_ind {α : G → A →+ A} {B} (a : Mod 𝓖 n α) (d : Dual (𝓖.comap Subtype.val) (fun u : U => α u) ρ ρ' B) :
    ∃ B', Dual 𝓖 α (ind ρ) (ind ρ') B' := by
  have := Fintype.ofFinite (G ⧸ U)
  obtain ⟨B', hB⟩ : ∃ B' : (G ⧸ U → M) →+ (G ⧸ U → M') →+ A, ∀ f k, B' f k = ∑ x, α (sec x) (B (f x) (k x)) :=
    ⟨.mk' (fun f => .mk' (fun k => ∑ x, α (sec x) (B (f x) (k x))) (by simp [Finset.sum_add_distrib]))
      fun _ _ => AddMonoidHom.ext (by simp [Finset.sum_add_distrib]), fun _ _ => rfl⟩
  have z (g : G) {y : A} (h : α g y = 0) : y = 0 := by simpa [h, a.one] using a.mul g⁻¹ g y
  refine ⟨B', mod_ind hU conj d.left, mod_ind hU conj d.right, fun g f k => ?_,
    fun f h => funext fun x => d.sepLeft _ fun y => z (sec x) ?_, fun f h => funext fun x => d.sepRight _ fun y => z (sec x) ?_⟩
  · rw [hB, hB, map_sum]
    exact Fintype.sum_equiv (toPerm g⁻¹) _ _ fun x => by simp [ind_apply, d.equiv, ← a.mul, sectionCocycle₂]
  all_goals rw [← h (Pi.single x y), hB, Fintype.sum_eq_single x fun x' e => by simp [e], Pi.single_eq_same]

theorem card_trivialisedCocycles_ind_ge (m : Mod (𝓖.comap Subtype.val) n ρ) (v : ι → Ω) (P : κ → Ω) (inj : ∀ i j, ∀ g ∈ U, g • v i = v j → i = j)
    (h1 : ∀ l (g : G), ∃ i, ∃ u ∈ U, u • v i = g • P l) (h2 : ∀ i, ∃ (l : κ) (g : G), g • v i = P l)
    (fin : Finite (TrivialisedCocycles 𝓖 (fun l => stabilizer G (P l)) (ind ρ))) :
    Nat.card (TrivialisedCocycles (𝓖.comap Subtype.val) (fun i => (stabilizer G (v i)).subgroupOf U) ρ) * Nat.card M ^ U.index ≤
      Nat.card (TrivialisedCocycles 𝓖 (fun l => stabilizer G (P l)) (ind ρ)) * Nat.card M := by
  have := m.finite
  rw [Subgroup.index, ← Nat.card_fun, ← Nat.card_prod, ← Nat.card_prod]
  set S := TrivialisedCocycles (𝓖.comap Subtype.val) (fun i => (stabilizer G (v i)).subgroupOf U) ρ
  have (z : S) : ∃ μ : Ω → M, ∀ i (u : U), μ (u.1 • v i) = ρ u (z.1.2 i) - z.1.1 u := by
    refine ⟨_, fun i u => FactorsThrough.extend_apply (f := fun x : ι × U => x.2.1 • v x.1) (g := fun x => ρ x.2 (z.1.2 x.1) - z.1.1 x.2) ?_ 0 (i, u)⟩
    rintro ⟨i, a⟩ ⟨j, b⟩ e
    obtain ⟨u, rfl⟩ := mul_left_surjective b a
    have e : u.1 • v i = v j := by simpa [mul_smul] using e
    obtain rfl := inj i j u u.2 e
    simp [m.mul, z.2.1.1, z.2.2 i u e]; abel
  choose μ hμ using this
  have eqv (z : S) (l : κ) (g : G) (u : U) : μ z (u.1 • g • P l) = ρ u (μ z (g • P l)) - z.1.1 u := by
    obtain ⟨i, a, ha, e⟩ := h1 l g
    lift a to U using ha
    rw [← e, ← mul_smul, ← Subgroup.coe_mul, hμ, hμ, z.2.1.1, m.mul, map_sub]; abel
  have mem (z : S) (f : G ⧸ U → M) : ((fun g x => z.1.1 (sectionCocycle₂ g x)) + fun g => ind ρ g f - f,
      fun l => (fun x => μ z ((sec x)⁻¹ • P l)) + f) ∈ TrivialisedCocycles 𝓖 (fun l => stabilizer G (P l)) (ind ρ) := by
    refine ⟨add_mem ⟨fun a b => funext fun x => by simp [sectionCocycle_mul₄, z.2.1.1, ind_apply],
      (eventually_smul_eq_and_coc hU conj z.2.1.2).mono fun g h => funext fun x => (h x).2⟩ ((mod_ind hU conj m).coboundary f), fun l g hg => funext fun x => ?_⟩
    have := eqv z l (sec (g⁻¹ • x))⁻¹ (sectionCocycle₂ g x)
    rw [show (sectionCocycle₂ g x).1 • (sec (g⁻¹ • x))⁻¹ • P l = (sec x)⁻¹ • P l by simpa [sectionCocycle₂, mul_smul] using hg] at this
    simp [ind_apply, this]; abel
  refine Nat.card_le_card_of_injective (fun x => (⟨_, mem x.1 x.2⟩, x.2 (1 : G))) ?_
  rintro ⟨z, f⟩ ⟨z', f'⟩ e
  have e0 : f (1 : G) = f' (1 : G) := congrArg (·.2) e
  have e1 (g x) := congrArg (·.1.1.1 g x) e
  have e2 (l x) := congrArg (·.1.1.2 l x) e
  simp only [Pi.add_apply, Pi.sub_apply, ind_apply] at e1 e2
  have e3 : z.1.1 = z'.1.1 := funext fun u => by simpa only [smul_base, sectionCocycle_base, e0, add_left_inj] using e1 u (1 : G)
  obtain rfl : f = f' := funext fun x => by simpa [e3, sec_smul, e0] using e1 (sec x) x
  refine Prod.ext (Subtype.ext (Prod.ext e3 (funext fun i => ?_))) rfl
  obtain ⟨l, g, hg⟩ := h2 i
  let u : U := ⟨_, QuotientGroup.eq.1 (mk_sec (g : G ⧸ U))⟩
  have := add_right_cancel (e2 l g)
  rw [← hg, ← mul_smul, hμ z i u, hμ z' i u, e3, sub_left_inj] at this
  simpa [← m.mul, m.one] using congrArg (ρ u⁻¹) this

end ArtinSoluble.PoitouTate₃.GreenbergWiles₃
