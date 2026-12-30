import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

section
variable {R : Type} [CommRing R] {n : ℕ}

theorem dmul_disc_zero_apply (t : Fin n → R) (A B : Mat n R) (x y : Fin (n + 1)) :
    scaledMul (disc n) t (fun _ : Unit => (0 : R)) A B x y =
      if x = y then A x x * B x x else A x x * B x y + A x y * B y y := by
  rw [dmul_apply_eq_sum]
  split_ifs with hxy
  · subst hxy
    rw [Finset.sum_eq_single x]
    · simp [scaledStructureConst, disc]
    · intro m _ hm
      simp [scaledStructureConst, disc, hm, Ne.symm hm]
    · simp
  · rw [Fintype.sum_eq_add x y hxy]
    · simp [scaledStructureConst, disc, hxy]
    · rintro m ⟨h1, h2⟩
      simp [scaledStructureConst, disc, hxy, h1, h2, Ne.symm h1, Ne.symm h2]

theorem iterate_dmul_one_diag (t : Fin n → R) (N : Mat n R) (x : Fin (n + 1)) (i : ℕ) :
    ((scaledMul (disc n) t (fun _ : Unit => (0 : R)) N)^[i] 1) x x = N x x ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', dmul_disc_zero_apply, if_pos rfl, ih, pow_succ']

end

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

section
variable {R R' : Type} [CommRing R] [CommRing R'] {n : ℕ}

theorem frm_unit (t : Fin n → R) (z : Fin (n + 1) → Fin (n + 1) → R) :
    IsScaledMulUnit (disc n) t (fun _ : Unit => (0 : R)) (frm z) := by
  refine ⟨frm fun x y => -z x y, ?_⟩
  ext a b
  rw [dmul_disc_zero_apply]
  by_cases hab : a = b
  · subst hab; simp [frm]
  · simp [frm, hab, Matrix.one_apply_ne hab]

theorem frm_map (φ : R →+* R') (z : Fin (n + 1) → Fin (n + 1) → R) :
    (frm z).map φ = frm fun x y => φ (z x y) := by
  ext a b; by_cases hab : a = b <;> simp [frm, hab]

theorem mkR_map (φ : R →+* R') (χ : Fin (n + 1) → 𝔾 p → R) (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (g : 𝔾 p) :
    (mkR D χ E g).map φ = mkR D (fun x g => φ (χ x g)) (fun x y g => φ (E x y g)) g := by
  unfold mkR
  split_ifs <;> ext a b <;> simp only [rE, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply] <;> split_ifs <;> simp

theorem mkR_congr {χ : Fin (n + 1) → 𝔾 p → R} {E E' : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R}
    (h : ∀ x y, x < y → E x y = E' x y) : mkR D χ E = mkR D χ E' := by
  funext g
  unfold mkR
  split_ifs <;> ext a b <;> simp only [rE, Matrix.of_apply]
  · split_ifs with h1 h2
    · rfl
    · rw [h a b h2]
    · rw [h b a (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1))]
  · split_ifs with h1 h2
    · rfl
    · rw [h a b h2]
    · rw [h b a (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1))]

theorem mkPt_congr {χ : Fin (n + 1) → 𝔾 p → R} {E E' : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R} (η : TamePrime D.K → Fin (n + 1) → R)
    (z : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R) (t : Fin n → R) (h : ∀ x y, x < y → E x y = E' x y) :
    mkPt D χ E η z t = mkPt D χ E' η z t := by
  unfold mkPt; rw [mkR_congr h]

theorem mkPt_map (φ : R →+* R') (χ : Fin (n + 1) → 𝔾 p → R) (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R)
    (η : TamePrime D.K → Fin (n + 1) → R) (z : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R) (t : Fin n → R) :
    (mkPt D χ E η z t).map φ = mkPt D (fun x g => φ (χ x g)) (fun x y g => φ (E x y g)) (fun v i => φ (η v i))
      (fun v x y => φ (z v x y)) (fun j => φ (t j)) := by
  have hl : (⇑φ ∘ fun _ : Unit => (0 : R)) = fun _ => 0 := funext fun _ => map_zero φ
  have hz : (⇑φ ∘ (0 : Fin n → R)) = 0 := funext fun _ => map_zero φ
  have hr : ∀ g, (mkR D χ E g).map φ = mkR D (fun x g => φ (χ x g)) (fun x y g => φ (E x y g)) g := mkR_map φ χ E
  have hj : ∀ v : WildPrime D.K, (scaledMul (disc n) t (fun _ : Unit => (0 : R)) (mkR D χ E (carry D v))
      (star D (disc n) t (fun _ : Unit => (0 : R)) (carry D v) (frm (z (base D v))))).map φ =
      scaledMul (disc n) (fun j => φ (t j)) (fun _ : Unit => (0 : R')) (mkR D (fun x g => φ (χ x g)) (fun x y g => φ (E x y g)) (carry D v))
        (star D (disc n) (fun j => φ (t j)) (fun _ : Unit => (0 : R')) (carry D v) (frm fun x y => φ (z (base D v) x y))) := by
    intro v
    rw [map_scaledMul, disc_ok.map_star φ (frm_unit t _), hl, hr, frm_map]; rfl
  simp only [mkPt, Pl.map, Sol.map, Loc.map, Par.map, El.map, hr, hj, map_zero, hl, Matrix.diagonal_map (map_zero φ), hz]
  rfl

theorem isCont_map [IsLocalRing R] [IsLocalRing R'] (φ : R →+* R') [IsLocalHom φ] {T : Type} [TopologicalSpace T] {u : T → R}
    (h : IsCont R u) : IsCont R' fun t => φ (u t) := by
  obtain ⟨N, fg, m, c⟩ := h
  have hJ : Ring.jacobson R = maximalIdeal R := by
    rw [← Ideal.jacobson_bot]; exact IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top
  have hJ' : Ring.jacobson R' = maximalIdeal R' := by
    rw [← Ideal.jacobson_bot]; exact IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top
  have hmax : (maximalIdeal R).map φ ≤ maximalIdeal R' := Ideal.map_le_iff_le_comap.2 fun a ha => map_nonunit φ a ha
  refine ⟨Ideal.map φ N, Ideal.FG.map (I := N) fg φ, fun t => Ideal.mem_map_of_mem φ (m t), fun k t => ?_⟩
  filter_upwards [c k t] with t' ht'
  rw [hJ, smul_eq_mul] at ht'
  rw [hJ', smul_eq_mul]
  have := Ideal.mem_map_of_mem φ ht'
  rw [Ideal.map_mul, Ideal.map_pow, map_sub] at this
  exact Ideal.mul_mono_left (Ideal.pow_right_mono hmax k) this

variable {S : D.K.Lev} {χ : Fin (n + 1) → 𝔾 p → R} {E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R}
  {η : TamePrime D.K → Fin (n + 1) → R} {z : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R}

theorem isPl_mkPt_map [IsLocalRing R] [IsLocalRing R'] (φ : R →+* R') [IsLocalHom φ]
    (s : IsPlainSolution (disc n) D.F R S (mkPt D χ E η z (0 : Fin n → R))) :
    IsPlainSolution (disc n) D.F R' S (mkPt D (fun x g => φ (χ x g)) (fun x y g => φ (E x y g)) (fun v i => φ (η v i))
      (fun v x y => φ (z v x y)) (0 : Fin n → R')) := by
  have u : ∀ v, IsScaledMulUnit (disc n) (mkPt D χ E η z (0 : Fin n → R)).t (mkPt D χ E η z (0 : Fin n → R)).l
      ((mkPt D χ E η z (0 : Fin n → R)).j v).y := fun v =>
    disc_ok.unit_mul (s.unit_r disc_ok (carry D v)) (disc_ok.unit_star (frm_unit _ _))
  have := s.map disc_ok φ (fun h => isCont_map φ h) u
  have e : (fun j : Fin n => φ ((0 : Fin n → R) j)) = 0 := funext fun j => map_zero φ
  rw [mkPt_map, e] at this
  exact this

end

end ArtinAllFieldsProofs.GrowthAtP
end
end
