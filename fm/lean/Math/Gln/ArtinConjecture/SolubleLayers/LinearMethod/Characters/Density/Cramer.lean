import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.WedgeDagger
noncomputable section
namespace ArtinSoluble.L.CharacterCase.CharacterDensity
open C.Gal Matrix Function
variable {A R G σ ι : Type} [CommRing A] [CommRing R] [Fintype ι] [DecidableEq ι]

theorem cramer [Algebra A R] {F : Families A R G Unit} {d : (ι → G) → R} (hd : IsDet F id d) (g : ι → G) :
    (∀ l, (fun x _ => d (update g l x)) ∈ F R) ∧ ∀ h : G → R, (fun x _ => h x) ∈ F R → ∀ x, ∑ l, d (update g l x) * h (g l) = d g * h x := by
  obtain ⟨n, _, _, D, u, P, e⟩ := hd
  obtain ⟨M, hM⟩ : ∃ M, M = fromRows D (.of fun i => u (id (g i)) ()) := ⟨_, rfl⟩
  have k : ∀ l x, d (update g l x) = (u x () ᵥ* M.adjugate) (.inr l) := fun l x => by
    rw [← mulVec_transpose, adjugate_transpose, ← cramer_eq_adjugate_mulVec, cramer_transpose_apply, e, hM]
    congr 1; ext (i | i) j
    · simp
    · by_cases q : i = l <;> simp [q]
  simp only [k]
  refine ⟨fun l => (P R).mapsTo (x := (M.adjugate · (.inr l))) (funext fun i => ?_), fun h m x => ?_⟩
  · refine .trans ?_ ((congrFun₂ M.mul_adjugate (.inl i) (.inr l)).trans (by simp))
    rw [hM]; rfl
  obtain ⟨y, z, q⟩ := (P R).surjOn m
  have q : ∀ x, u x () ⬝ᵥ y = h x := fun x => congrFun₂ q x ()
  have s : M *ᵥ y = Sum.elim (0 : n → R) fun l => h (g l) := by rw [hM]; ext (i | i); exacts [congrFun z i, q _]
  have := dotProduct_mulVec (u x () ᵥ* M.adjugate) M y
  rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one, smul_dotProduct, q, s] at this
  rw [e, ← hM]; simpa [dotProduct] using this

theorem expand {X L : ι → Type} [∀ i, Fintype (L i)] (Δ : (ι → G) → R) (e : ∀ i, X i → G) (m : ι → R) (h : ∀ i, L i → X i → R) (g : ∀ i, L i → X i)
    (k : ∀ (x : ∀ i, X i) i, ∑ l, h i l (x i) * Δ (fun j => e j (update x i (g i l) j)) = m i * Δ fun j => e j (x j)) (c : ∀ i, X i →₀ R) :
    (∏ i, m i) * app Δ (fun i => (c i).mapDomain (e i)) = ∑ l : ∀ i, L i, (∏ i, val (c i) (h i (l i))) * Δ fun i => e i (g i (l i)) := by
  obtain ⟨f, ef, b⟩ : ∃ f : MultilinearMap R (fun i => X i →₀ R) R, app Δ (fun i => (c i).mapDomain (e i)) = f c ∧
      ∀ x : ∀ i, X i, Δ (fun i => e i (x i)) = f fun i => .single (x i) 1 := by
    obtain ⟨f, ef, b⟩ := exists_multilinear Δ
    exact ⟨f.compLinearMap fun i => Finsupp.lmapDomain R R (e i), congrFun ef _, fun x => by simp [b]⟩
  obtain ⟨T, hT⟩ : ∃ T : ∀ i, Module.End R (X i →₀ R), ∀ i c, T i c = ∑ l, val c (h i l) • .single (g i l) 1 :=
    ⟨fun i => ∑ l, (Finsupp.linearCombination R (h i l)).smulRight (.single (g i l) 1), by simp⟩
  have step : ∀ i c, f (update c i (T i (c i))) = m i * f c := fun i => by
    obtain ⟨φ, q⟩ : ∃ φ : MultilinearMap R (fun i => X i →₀ R) R, ∀ c, φ c = f (update c i (T i (c i))) :=
      ⟨f.compLinearMap fun j => if j = i then T j else .id, fun c => congrArg f (funext fun j => by obtain rfl | n := eq_or_ne j i; simp; simp [n])⟩
    suffices φ = m i • f from fun c => by rw [← q, this]; rfl
    refine Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne) fun x => ?_
    have := k x i
    simp only [b, apply_update fun i (x : X i) => Finsupp.single x (1 : R)] at this
    simpa only [q, hT, f.map_update_sum, f.map_update_smul, Finsupp.coe_basisSingleOne, WedgeDagger.val_single, one_mul, smul_eq_mul, MultilinearMap.smul_apply] using this
  have : ∀ s : Finset ι, (∏ i ∈ s, m i) * f c = f (s.piecewise (fun i => T i (c i)) c) := Finset.induction (by simp) fun i s n ih => by
    rw [Finset.prod_insert n, mul_assoc, ih, ← step, Finset.piecewise_insert, Finset.piecewise_eq_of_notMem _ _ _ n]
  simp only [ef, this, Finset.piecewise_univ, hT, f.map_sum, f.map_smul_univ, b, smul_eq_mul]

theorem homog {Φ : MvPolynomial σ A} {n} (h : Φ.IsHomogeneous n) (f : A →+* R) (r : R) (x : σ → R) :
    Φ.eval₂ f (fun j => r * x j) = r ^ n * Φ.eval₂ f x := by
  simp only [MvPolynomial.eval₂_eq, Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact Finset.sum_congr rfl fun d m => by rw [← h.degree_eq_sum_deg_support m, mul_left_comm]

theorem exists_ratio [Fintype σ] [DecidableEq σ] (d : (Option (σ ⊕ ι) → G) → R) {τ : G → R} {e : σ → G → R}
    (dual : ∀ i : Option σ, ∃ l, ∀ j, val l (Option.elim' τ e j) = (1 : Matrix _ _ R) i j) {c : ι → G →₀ R} (cτ : ∀ i, val (c i) τ = 0) (ce : ∀ i j, val (c i) (e j) = 0) :
    ∃ β, ∀ (h : ι → G → R) x, (∀ g, (of fun i j => Option.elim' τ (Sum.elim e h) j (g i)).det = x * d g) → (of fun i j => val (c i) (h j)).det = x * β := by
  choose l hl using dual
  refine ⟨app d (Option.elim' (l none) (Sum.elim (l ∘ some) c)), fun h x k => ?_⟩
  rw [← app_mul, ← funext k, WedgeDagger.app_wedge, WedgeDagger.det_block _ (by rintro i (_ | j); exacts [cτ i, ce i j]), ← one_mul (det _), ← det_one (n := Option σ)]
  congr 2; ext i j; rw [← hl]; cases i <;> cases j <;> rfl

end ArtinSoluble.L.CharacterCase.CharacterDensity
