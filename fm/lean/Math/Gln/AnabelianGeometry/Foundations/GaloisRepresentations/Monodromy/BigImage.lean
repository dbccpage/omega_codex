import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.Part01
namespace PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
open MvPolynomial
private theorem pw {G : Type} [Group G] (g h : G) (c : ℕ) :
    (h * g) ^ c = (List.ofFn fun b : Fin c => g ^ (b : ℕ) * h * (g ^ (b : ℕ))⁻¹).prod * g ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.ofFn_succ', pow_succ, ih]
    simp [pow_succ, mul_assoc]

private theorem ml {G M : Type} [Group G] [Monoid M] (H : Subgroup G) (ρ : G → M)
    (h : ∀ x ∈ H, ∀ y ∈ H, ρ (x * y) = ρ x * ρ y) (y : G) (hy : y ∈ H) (l : List G) (hl : ∀ x ∈ l, x ∈ H) :
    ρ (l.prod * y) = (l.map ρ).prod * ρ y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h2 : ∀ x ∈ l, x ∈ H := fun x hx => hl x (by simp [hx])
    rw [List.prod_cons, mul_assoc, h a (hl a (by simp)) _ (mul_mem (H.list_prod_mem h2) hy), ih h2]
    simp [mul_assoc]

private theorem on {M : Type} [Monoid M] (s : M) (c : ℕ) (hc : 1 ≤ c) :
    (List.ofFn fun b : Fin c => if (b : ℕ) = 0 then s else 1).prod = s := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc
  simp [List.ofFn_succ]

theorem monodromy_big_image_holds : BigG := by
  intro E G _ _ N hN g n d c H ρ F h1 h2 ⟨s, hs, hF⟩
  by_contra hn
  push Not at hn
  let σ := (i : Fin n) × Fin (c i) × Fin (d i) × Fin (d i)
  let Z : (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) (MvPolynomial σ E) := fun i =>
    (List.ofFn fun b : Fin (c i) => Matrix.of fun u v => (X ⟨i, b, u, v⟩ : MvPolynomial σ E)).prod *
      (ρ i (g ^ c i)).map C
  have key : ∀ t : (i : Fin n) → Fin (c i) → Matrix (Fin (d i)) (Fin (d i)) E,
      eval (fun x : σ => t x.1 x.2.1 x.2.2.1 x.2.2.2) (bind₁ (fun x => Z x.1 x.2.1 x.2.2) F) =
      eval (fun x => ((List.ofFn (t x.1)).prod * ρ x.1 (g ^ c x.1)) x.2.1 x.2.2) F := by
    intro t
    rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    simp only [RingHom.coe_coe, aeval_bind₁]
    congr 2
    funext x
    have : (aeval (R := E) (fun x : σ => t x.1 x.2.1 x.2.2.1 x.2.2.2)).mapMatrix (Z x.1) =
        (List.ofFn (t x.1)).prod * ρ x.1 (g ^ c x.1) := by
      rw [map_mul, map_list_prod, List.map_ofFn]
      congr 1
      · congr 2
        ext b u v
        simp
      · ext u v
        simp
    rw [← this]; rfl
  have := h2 (bind₁ (fun x => Z x.1 x.2.1 x.2.2) F) (fun h hh => by
    refine (key fun i b => ρ i (g ^ (b : ℕ) * h * (g ^ (b : ℕ))⁻¹)).trans ?_
    rw [← hn h hh]
    congr 2
    funext x
    rw [pw, ml (H x.1) _ (h1 _).2.2.2 _ (h1 _).2.2.1, List.map_ofFn]
    · rfl
    · rw [List.forall_mem_ofFn_iff]
      exact fun b => (h1 _).2.1 (hN.conj_mem _ hh _))
    (fun i b => if (b : ℕ) = 0 then s i else 1) (fun i b => by split_ifs <;> simp [hs])
  rw [key fun i b => if (b : ℕ) = 0 then s i else 1] at this
  simp only [on _ _ (h1 _).1] at this
  exact hF this
end PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
