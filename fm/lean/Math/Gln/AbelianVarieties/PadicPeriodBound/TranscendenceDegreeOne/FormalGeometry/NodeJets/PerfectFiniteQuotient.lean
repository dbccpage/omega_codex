import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.ResidueDisc

open Matrix Classical
noncomputable section
namespace TranscendenceDegreeOne.E.GO
variable {S R F β I : Type} [CommRing S] [CommRing R] [CommRing F] [Fintype β] [DecidableEq β] [Fintype I] [DecidableEq I]

theorem split [IsLocalRing R] (π : Matrix I I R) (h : π * π = π) :
    ∃ (m : ℕ) (B : Matrix I (Fin m) R) (B' : Matrix (Fin m) I R), B * B' = π ∧ B' * B = 1 := by
  let P := LinearMap.range (toLin' π)
  have e : (toLin' π).rangeRestrict ∘ₗ P.subtype = .id := LinearMap.ext fun ⟨_, x, rfl⟩ => Subtype.ext (by simp [h])
  have := Module.Projective.of_split _ _ e
  have : Module.Free R P := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis R P
  refine ⟨_, LinearMap.toMatrix b (Pi.basisFun R I) P.subtype, LinearMap.toMatrix (Pi.basisFun R I) b (toLin' π).rangeRestrict, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, LinearMap.toMatrix_eq_toMatrix']; exact LinearMap.toMatrix'_toLin' π
  · rw [← LinearMap.toMatrix_comp, e, LinearMap.toMatrix_id]

theorem lat [IsLocalRing R] [Nontrivial F] (up : R →+* F) (inj : Function.Injective up) (M : S →+* Matrix β β F) (u : β → F) (fr : β → S) (g : I → S)
    (C : Matrix I β F) (h : S) (hu : ∀ x, M (fr x) *ᵥ u = Pi.single x 1) (hC : ∀ f, ∃ c : I → R, C *ᵥ (M f *ᵥ u) = up ∘ c)
    (hG : ∀ f, ∑ i, (C *ᵥ (M f *ᵥ u)) i • M (g i) *ᵥ u = M f *ᵥ u) (hh : ∀ f, ∃ c : β → R, M (h * f) *ᵥ u = up ∘ c) :
    ∃ (Λ : S →+* Matrix β β R) (ω : β → R) (E E' : Matrix β β R) (B : Matrix I β R), (IsUnit (E.map up) ∧ E.map up *ᵥ u = up ∘ ω ∧
      ∀ f, (Λ f).map up * E.map up = E.map up * M f) ∧ (E' * E).map up = M h ∧ ∀ x, (∑ i, B i x • Λ (g i)) *ᵥ ω = Pi.single x 1 := by
  choose c hc using hC
  choose c' hc' using hh
  let G : Matrix β I F := of fun x i => (M (g i) *ᵥ u) x
  have GC : G * C = 1 := by
    ext y x
    have := congrFun (hG (fr x)) y
    rw [hu] at this
    simpa [G, mul_apply, Finset.sum_apply, mul_comm, one_apply, Pi.single_apply] using this
  have MG : ∀ f y i, (M f * G) y i = (M (f * g i) *ᵥ u) y := fun f y i => by rw [map_mul, ← mulVec_mulVec]; rfl
  let t : S → Matrix I I R := fun f => of fun i i' => c (f * g i') i
  have ht : ∀ f, (t f).map up = C * (M f * G) := fun f => by
    ext i i'
    refine (congrFun (hc _) i).symm.trans ?_
    simp only [mul_apply (M := C), MG]; rfl
  have mi : ∀ {a b : Type} {x y : Matrix a b R}, x.map up = y.map up → x = y := fun e => Matrix.ext fun i j => inj (congrFun₂ e i j)
  have h1 : (t 1).map up = C * G := by rw [ht, map_one, Matrix.one_mul]
  obtain ⟨m, B₁, B₂, e₁, e₂⟩ := split (t 1) (mi (by rw [Matrix.map_mul, h1, Matrix.mul_assoc, ← Matrix.mul_assoc G, GC, Matrix.one_mul]))
  have k : ∀ {J : Type} [Fintype J] [DecidableEq J] (B₁ : Matrix I J R) (B₂ : Matrix J I R), B₁ * B₂ = t 1 → B₂ * B₁ = 1 →
      G * B₁.map up * (B₂.map up * C) = 1 ∧ B₂.map up * C * (G * B₁.map up) = 1 := fun B₁ B₂ e₁ e₂ => ⟨by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B₁.map up), ← Matrix.map_mul, e₁, h1, Matrix.mul_assoc, GC, Matrix.mul_one, GC], by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, ← h1, ← Matrix.map_mul, ← Matrix.map_mul, ← e₁, Matrix.mul_assoc, e₂, Matrix.mul_one, e₂]
    exact Matrix.map_one _ up.map_zero up.map_one⟩
  let e := indexEquivOfInv (k _ _ e₁ e₂).1 (k _ _ e₁ e₂).2
  obtain ⟨B, B', k₁, k₂⟩ : ∃ (B : Matrix I β R) (B' : Matrix β I R), G * B.map up * (B'.map up * C) = 1 ∧ B'.map up * C * (G * B.map up) = 1 := ⟨_, _, k (B₁.submatrix id e) (B₂.submatrix e id)
    (by rw [submatrix_mul_equiv, e₁]; rfl) (by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, e₂, submatrix_one_equiv])⟩
  have hE : (B' * of fun i x => c (fr x) i).map up = B'.map up * C := by
    rw [Matrix.map_mul]; congr 1; ext i x
    refine (congrFun (hc _) i).symm.trans ?_
    rw [hu, mulVec_single_one]; rfl
  generalize (B' * of fun i x => c (fr x) i) = E at hE
  have hΛ : ∀ f, (B' * t f * B).map up = E.map up * M f * (G * B.map up) := fun f => by
    simp only [Matrix.map_mul, ht, hE, Matrix.mul_assoc]
  rw [← hE] at k₁ k₂
  let Λ : S →+* Matrix β β R := .mk' ⟨⟨fun f => B' * t f * B, mi (by
      rw [hΛ, map_one, Matrix.mul_one, k₂, Matrix.map_one _ up.map_zero up.map_one])⟩, fun f f' => mi (by
      rw [hΛ, Matrix.map_mul, hΛ, hΛ, map_mul, mul_assoc _ (G * B.map up), ← mul_assoc (G * B.map up), ← mul_assoc (G * B.map up), k₁, one_mul]
      simp only [mul_assoc])⟩ fun f f' => mi (by
    refine (hΛ _).trans (.trans ?_ (Matrix.map_add _ up.map_add _ _).symm)
    exact (by rw [map_add, mul_add, add_mul] : _ = _ + _).trans (congrArg₂ _ (hΛ f).symm (hΛ f').symm))
  have hl : ∀ f, (Λ f).map up * E.map up = E.map up * M f := fun f => (congrArg (· * _) (hΛ f)).trans (by simp only [mul_assoc, k₁, mul_one])
  have ho : E.map up *ᵥ u = up ∘ (B' *ᵥ c 1) := by
    have := hc 1
    rw [map_one, one_mulVec] at this
    rw [hE, ← mulVec_mulVec, this]; exact funext fun i => (RingHom.map_mulVec ..).symm
  refine ⟨Λ, _, E, (of fun y i => c' (g i) y) * B, B, ⟨.of_mul_eq_one _ k₂, ho, hl⟩, ?_, fun x => funext fun y => inj ?_⟩
  · have : (of fun y i => c' (g i) y).map up = M h * G := Matrix.ext fun y i => (congrFun (hc' _) y).symm.trans (MG ..).symm
    rw [Matrix.map_mul, Matrix.map_mul, this, Matrix.mul_assoc (M h), mul_assoc, k₁, mul_one]
  · have q : ∀ i, up ((Λ (g i) *ᵥ (B' *ᵥ c 1)) y) = (E.map up * G) y i := fun i => by
      rw [RingHom.map_mulVec, ← ho, mulVec_mulVec, hl, ← mulVec_mulVec]; rfl
    have := congrFun₂ k₂ y x
    rw [← Matrix.mul_assoc, mul_apply] at this
    simp only [sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, q]
    simpa [mul_comm, one_apply, Pi.single_apply, apply_ite up] using this

theorem sum_pow_char_pow_of_commute {A : Type} [Ring A] (p r : ℕ) [Fact p.Prime] [CharP A p] (t : β → A) (h : ∀ x y, Commute (t x) (t y)) (s : Finset β) :
    (∑ x ∈ s, t x) ^ p ^ r = ∑ x ∈ s, t x ^ p ^ r := by
  induction s using Finset.induction_on with
  | empty => simp [(Fact.out : p.Prime).ne_zero]
  | insert x s n ih => rw [Finset.sum_insert n, Finset.sum_insert n, add_pow_char_pow_of_commute _ _ (Commute.sum_right _ _ _ fun y _ => h x y), ih]

theorem frob [Nonempty β] (p r : ℕ) [Fact p.Prime] [CharP R p] (Λ : S →+* Matrix β β R) (ω : β → R) (g : I → S) (B : Matrix I β R)
    (h : ∀ x, (∑ i, B i x • Λ (g i)) *ᵥ ω = Pi.single x 1) (φ : R →+* R) (hφ : ∀ x, φ x = x ^ p ^ r) :
    ∃ i : Matrix β β R, i *ᵥ (φ ∘ ω) = ω ∧ ∀ f, i * (Λ f).map φ = Λ f ^ p ^ r * i := by
  let e := fun x => ∑ i, B i x • Λ (g i)
  have c₁ : ∀ f x, Commute (Λ f) (e x) := fun f x => Commute.sum_right _ _ _ fun i _ => ((Commute.all _ _).map Λ).smul_right _
  have c₂ : ∀ y x, Commute (e y) (e x) := fun y x => Commute.sum_left _ _ _ fun i _ => (c₁ _ _).smul_left _
  have k : ∀ t, (∀ x, Commute t (e x)) → t ^ p ^ r *ᵥ ω = (of fun y x => (e x ^ p ^ r *ᵥ ω) y) *ᵥ (φ ∘ (t *ᵥ ω)) := fun t c => by
    have : t = ∑ y, (t *ᵥ ω) y • e y := by
      have a : ∀ s : Matrix β β R, (∀ x, Commute s (e x)) → ∀ y x, s y x = (e x *ᵥ (s *ᵥ ω)) y := fun s c y x => by
        rw [mulVec_mulVec, ← (c x).eq, ← mulVec_mulVec, h, mulVec_single_one]; rfl
      ext y x
      rw [a t c, a _ fun x => Commute.sum_left _ _ _ fun i _ => (c₂ _ _).smul_left _]
      have h' : ∀ x, e x *ᵥ ω = Pi.single x 1 := h
      refine congrArg (fun s => (e x *ᵥ s) y) ?_
      rw [sum_mulVec]
      ext; simp [smul_mulVec, h', Pi.single_apply]
    conv_lhs => rw [this, sum_pow_char_pow_of_commute p r _ fun x y => ((c₂ x y).smul_left _).smul_right _]
    ext y
    simp only [sum_mulVec, smul_pow, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hφ]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  refine ⟨_, by simpa using (k 1 fun _ => Commute.one_left _).symm, fun f => Matrix.ext fun y x => ?_⟩
  have := congrFun (k (Λ f * e x) fun y => (c₁ f y).mul_left (c₂ x y)) y
  rw [(c₁ f x).mul_pow, ← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_single_one] at this
  exact this.symm

theorem unit {k : Type} [Field k] (q : ℕ) (Λ : S →+* Matrix β β k) (ω ω' : β → k) (g : I → S) (B : Matrix I β k) (i : Matrix β β k)
    (h : ∀ x, (∑ i, B i x • Λ (g i)) *ᵥ ω = Pi.single x 1) (a : i *ᵥ ω' = ω) (b : ∀ f, ∃ t, i * t = Λ f ^ q * i) (c : ∀ f, ∃ f', Λ f = Λ f' ^ q) : IsUnit i := by
  choose t ht using b
  choose f hf using c
  refine .of_mul_eq_one (of fun y x => ((∑ j, B j x • t (f (g j))) *ᵥ ω') y) (Matrix.ext fun y x => ?_)
  have : i *ᵥ (∑ j, B j x • t (f (g j))) *ᵥ ω' = Pi.single x 1 := by
    simp only [← h, ← a, mulVec_mulVec, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ht, ← hf]
  exact (congrFun this y).trans (by simp [one_apply, Pi.single_apply])

theorem per {A : Type} [CommRing A] [Finite A] (p : ℕ) [Fact p.Prime] [CharP A p] (π : S →+* A) :
    ∃ Z : Subring S, MumfordTateTateForms.LG.RootCl Z ∧ (∀ f, π f ^ p = π f → f ∈ Z) ∧ ∀ f ∈ Z, π f ∈ (frobenius A p).range := by
  obtain ⟨s, t, n, e⟩ : ∃ s t, s < t ∧ ∀ x : A, x ^ p ^ s = x ^ p ^ t := by
    obtain ⟨s, t, n, e⟩ := Finite.exists_ne_map_eq_of_infinite fun (s : ℕ) (x : A) => x ^ p ^ s
    rcases n.lt_or_gt with n | n
    exacts [⟨s, t, n, congrFun e⟩, ⟨t, s, n, congrFun e.symm⟩]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt n
  let ψ := iterateFrobenius A p (d + 1)
  refine ⟨(ψ.comp π).eqLocus π, fun θ Q c z u => ?_, fun f h => ?_, fun f h => ⟨π f ^ p ^ d, .trans ?_ h⟩⟩
  · have ni : IsNilpotent (ψ (π θ) - π θ) := ⟨p ^ s, by
      rw [sub_pow_char_pow, e (π θ), iterateFrobenius_def, ← pow_mul, ← pow_add, sub_eq_zero]; congr 2; omega⟩
    have m : Q.map (ψ.comp π) = Q.map π := Polynomial.ext fun i => by rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact c i
    obtain ⟨w, hw⟩ := (Q.map π).binomExpansion (π θ) (ψ (π θ) - π θ)
    have z' : (Q.map π).eval (ψ (π θ)) = 0 := by rw [← m]; exact (Polynomial.eval_map_apply (ψ.comp π) θ).trans (by rw [z, map_zero])
    rw [add_sub_cancel, z', Polynomial.derivative_map, Polynomial.eval_map_apply, Polynomial.eval_map_apply, z, map_zero] at hw
    have := ((Commute.all w _).isNilpotent_mul_left ni).isUnit_add_left_of_commute (u.map π) (Commute.all _ _)
    exact sub_eq_zero.1 (this.mul_right_eq_zero.1 (by linear_combination -hw))
  · have : ∀ i, π f ^ p ^ i = π f := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, pow_mul, ih, h]
    exact this _
  · rw [frobenius_def, ← pow_mul, ← pow_succ]; rfl

end TranscendenceDegreeOne.E.GO
