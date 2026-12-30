import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
noncomputable section
namespace ArtinAllFields.GaloisLifts.Cut
open ArtinSoluble Iwasawa IsLocalRing Module Function
variable {κ Γ α : Type} [Field κ]

variable (κ) in
def van (X : Set Γ) : Submodule κ (Γ → κ) := .pi X fun _ => ⊥

theorem mem_van {X : Set Γ} {η} : η ∈ van κ X ↔ ∀ t ∈ X, η t = 0 := .rfl
theorem mem_van_range {x : α → Γ} {η} : η ∈ van κ (.range x) ↔ ∀ i, η (x i) = 0 := Set.forall_mem_range
theorem van_range (x : α → Γ) : van κ (.range x) = LinearMap.ker (.funLeft κ κ x) := Submodule.ext fun _ => mem_van_range.trans funext_iff.symm

theorem rank_null {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module κ A] [Module κ B] (V : Submodule κ A) [Module.Finite κ V] (f : A →ₗ[κ] B) :
    finrank κ (V.map f) + finrank κ ↥(V ⊓ LinearMap.ker f) = finrank κ V := by
  rw [← (f.domRestrict V).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]; rfl

variable (V : Submodule κ (Γ → κ)) [Module.Finite κ V]

theorem finrank_le_van [Fintype α] (x : α → Γ) : finrank κ V ≤ finrank κ ↥(V ⊓ van κ (.range x)) + Fintype.card α := by
  have := rank_null V (.funLeft κ κ x)
  have := (V.map (.funLeft κ κ x)).finrank_le.trans (finrank_pi κ).le
  rw [van_range]; omega

theorem finrank_van [Fintype α] (x : α → Γ) (h : ∀ φ : α → κ, ∃ η ∈ V, ∀ i, η (x i) = φ i) :
    Fintype.card α + finrank κ ↥(V ⊓ van κ (.range x)) = finrank κ V := by
  have : V.map (.funLeft κ κ x) = ⊤ := eq_top_iff.2 fun φ _ => (h φ).imp fun _ h => ⟨h.1, funext h.2⟩
  rw [← rank_null V (.funLeft κ κ x), van_range, this, finrank_top, finrank_pi]

theorem exists_fin_subfamily_of_equations [Nonempty α] (x : α → Γ) {d : ℕ} (h : finrank κ V ≤ d) :
    ∃ y : Fin d → α, ∀ η ∈ V, (∀ i, η (x (y i)) = 0) → ∀ a, η (x a) = 0 := by
  induction d generalizing V with
  | zero => exact ⟨Fin.elim0, by simp [Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h)]⟩
  | succ d ih =>
    by_cases! e : ∀ η ∈ V, ∀ a, η (x a) = 0
    · exact ⟨Classical.ofNonempty, fun η m _ => e η m⟩
    obtain ⟨η, m, a, e⟩ := e
    have := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun l : V ≤ van κ {x a} => e (l m _ rfl))
    obtain ⟨y, hy⟩ := ih (V ⊓ van κ {x a}) (by omega)
    exact ⟨Fin.cons a y, fun η m z => hy η ⟨m, fun _ e => e ▸ z 0⟩ fun i => z i.succ⟩

theorem exists_dual [Nonempty Γ] : ∃ u : Fin (finrank κ V) → Γ, ∀ φ : _ → κ, ∃ η ∈ V, ∀ i, η (u i) = φ i := by
  obtain ⟨u, hu⟩ := exists_fin_subfamily_of_equations V id le_rfl
  refine ⟨u, fun φ => ?_⟩
  obtain ⟨η, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (LinearMap.funLeft κ κ u).domRestrict V) (by simp)).1
    ((injective_iff_map_eq_zero _).2 fun η e => Subtype.ext (funext (hu η η.2 (congrFun e)))) φ
  exact ⟨η, η.2, congrFun e⟩

open Polynomial in
theorem norm_poly (p : ℕ) [Fact p.Prime] [CharP κ p] {n k : ℕ} (h : k ≤ n) :
    (X - 1 : κ[X]) ^ (p ^ n - p ^ k) = ∑ i ∈ Finset.range (p ^ (n - k)), X ^ (p ^ k * i) := by
  refine mul_right_cancel₀ (pow_ne_zero (p ^ k) (X_sub_C_ne_zero 1)) ?_
  rw [C_1, ← pow_add, Nat.sub_add_cancel (Nat.pow_le_pow_right (Fact.out : p.Prime).pos h)]
  simp only [sub_pow_char_pow, one_pow, pow_mul, geom_sum_mul]
  rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' h]

theorem exists_blocks [Nonempty Γ] (p n : ℕ) [Fact p.Prime] [CharP κ p] (g : Γ → Γ) (hg : ∀ t, g^[p ^ n] t = t) (st : ∀ η ∈ V, η ∘ g ∈ V)
    (F : Submodule κ (Γ → κ)) [Module.Finite κ F] (hF : ∀ η ∈ V, η ∘ g = η → η ∈ F) :
    ∃ (a : ℕ) (u : Fin a → Γ), finrank κ V ≤ a + (p ^ n - 1) * finrank κ F ∧ ∀ k ≤ n, ∀ φ : Fin a × Fin (p ^ k) → κ, ∃ η ∈ V, ∃ ζ ∈ V,
      (∀ t, ζ t = ∑ i ∈ Finset.range (p ^ (n - k)), η (g^[p ^ k * i] t)) ∧ ∀ x : Fin a × Fin (p ^ k), ζ (g^[x.2] (u x.1)) = φ x := by
  obtain ⟨G, hG⟩ : ∃ G : Module.End κ (Γ → κ), ∀ η, G η = η ∘ g := ⟨LinearMap.funLeft κ κ g, fun _ => rfl⟩
  have it (i η t) : (G ^ i) η t = η (g^[i] t) := by
    induction i generalizing t with
    | zero => rfl
    | succ i ih => rw [pow_succ', Module.End.mul_apply, hG]; exact ih _
  have S (l : ℕ) (η) : ((G - 1) ^ (l + 1)) η = ((G - 1) ^ l) η ∘ g - ((G - 1) ^ l) η := by rw [pow_succ', ← hG]; rfl
  have mem (l : ℕ) (η) (h : η ∈ V) : ((G - 1) ^ l) η ∈ V := by
    induction l with
    | zero => exact h
    | succ l ih => rw [S]; exact sub_mem (st _ ih) ih
  have rk (l : ℕ) : finrank κ V ≤ finrank κ (V.map ((G - 1) ^ l)) + l * finrank κ F := by
    induction l with
    | zero => rw [pow_zero, Module.End.one_eq_id, Submodule.map_id]; omega
    | succ l ih =>
      have a := rank_null (V.map ((G - 1) ^ l)) (G - 1)
      have b : V.map ((G - 1) ^ l) ⊓ LinearMap.ker (G - 1) ≤ F := by
        rintro _ ⟨⟨η, m, rfl⟩, e⟩
        exact hF _ (mem _ _ m) ((hG _).symm.trans (sub_eq_zero.1 e))
      have := Submodule.finrank_mono b
      rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp, add_mul]; omega
  have nil : (G - 1) ^ p ^ n = 0 := by
    have := congrArg (Polynomial.aeval G) (sub_pow_char_pow (p := p) (n := n) (.X : Polynomial κ) 1)
    simp only [map_pow, map_sub, Polynomial.aeval_X, map_one, one_pow] at this
    exact this.trans (sub_eq_zero.2 (LinearMap.ext fun η => funext fun t => by rw [it, hg]; rfl))
  obtain ⟨u, hu⟩ := exists_dual (V.map ((G - 1) ^ (p ^ n - 1)))
  have key (l : ℕ) : ∀ m, m + l = p ^ n → ∀ φ : _ → ℕ → κ, ∃ η ∈ V, ∀ j, ∀ x < l, ((G - 1) ^ m) η (g^[x] (u j)) = φ j x := by
    induction l with
    | zero => exact fun _ _ _ => ⟨0, zero_mem _, by simp⟩
    | succ l ih =>
      intro m hm φ
      obtain ⟨η, hη, e⟩ := ih (m + 1) (by omega) fun j x => φ j (x + 1) - φ j x
      obtain ⟨_, ⟨ζ, hζ, rfl⟩, e₀⟩ := hu fun j => φ j 0 - ((G - 1) ^ m) η (u j)
      have A (m : ℕ) : ((G - 1) ^ m) (η + ((G - 1) ^ l) ζ) = ((G - 1) ^ m) η + ((G - 1) ^ (m + l)) ζ := by rw [map_add, pow_add]; rfl
      refine ⟨_, add_mem hη (mem l ζ hζ), fun j x hx => ?_⟩
      induction x with
      | zero => rw [A, show m + l = p ^ n - 1 by omega, iterate_zero_apply, Pi.add_apply, e₀, add_sub_cancel]
      | succ x ix =>
        have := congrFun (S m (η + ((G - 1) ^ l) ζ)) (g^[x] (u j))
        rw [A, show m + 1 + l = p ^ n by omega, nil, LinearMap.zero_apply, add_zero, e j x (by omega), Pi.sub_apply, ix (by omega), sub_left_inj] at this
        rw [iterate_succ_apply', this]; rfl
  refine ⟨_, u, rk _, fun k hk φ => ?_⟩
  obtain ⟨η, m, e⟩ := key (p ^ k) _ (Nat.sub_add_cancel (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hk))
    fun j x => if h : x < p ^ k then φ (j, ⟨x, h⟩) else 0
  refine ⟨η, m, _, mem (p ^ n - p ^ k) η m, fun t => ?_, fun x => (e _ _ x.2.2).trans (dif_pos x.2.2)⟩
  simpa [it] using congrArg (fun P : Polynomial κ => Polynomial.aeval G P η t) (norm_poly p hk)

end ArtinAllFields.GaloisLifts.Cut
