import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.BasePoints
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

section
variable {n : ℕ} {R' : Type} [CommRing R'] [Algebra O R']

theorem hom_uP_r (P : Pl D Unit n R') (hev : ∀ i, P.hom O (Ser.X O i) = P.co i) (g : 𝔾 p) (i k : Fin (n + 1)) :
    P.hom O ((uP O D Unit n).r g i k) = P.r g i k := by
  simp only [uP, Pl.of, Matrix.add_apply, Matrix.of_apply, map_add, hev]
  simp only [Pl.co, Sum.elim_inr, Matrix.sub_apply]
  by_cases hik : i = k
  · subst hik; simp
  · simp [Matrix.one_apply_ne hik]

theorem hom_uP_l (P : Pl D Unit n R') (hev : ∀ i, P.hom O (Ser.X O i) = P.co i) :
    P.hom O ((uP O D Unit n).l ()) = P.l () := by
  have e1 : (uP O D Unit n).l () = Ser.X O (Sum.inr (Sum.inl ())) := rfl
  rw [e1, hev]; rfl

theorem hom_uP_t (P : Pl D Unit n R') (hev : ∀ i, P.hom O (Ser.X O i) = P.co i) (j : Fin n) :
    P.hom O ((uP O D Unit n).t j) = P.t j := by
  have e1 : (uP O D Unit n).t j = Ser.X O (Sum.inl (SCo.loc (LCo.t j))) := rfl
  rw [e1, hev]; rfl

variable [IsDomain R']

variable (O) in
def ιq (P : Pl D Unit n R') : FractionRing (PlainUniversalRing O D Unit n ⧸ RingHom.ker (P.hom O)) →+* FractionRing R' :=
  IsFractionRing.map (j := (Ideal.kerLiftAlg (P.hom O)).toRingHom) (Ideal.kerLiftAlg_injective _)

theorem ιq_injective (P : Pl D Unit n R') : Function.Injective (ιq O P) := by
  haveI : (RingHom.ker (P.hom O)).IsPrime := RingHom.ker_isPrime _
  exact (ιq O P).injective

theorem ιq_mk (P : Pl D Unit n R') (x : PlainUniversalRing O D Unit n) :
    ιq O P (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker (P.hom O)) x)) = algebraMap R' (FractionRing R') (P.hom O x) := by
  simp only [ιq, IsFractionRing.map, IsLocalization.map_eq]
  rfl

theorem ιq_atP_r (P : Pl D Unit n R') (hev : ∀ i, P.hom O (Ser.X O i) = P.co i) (g : 𝔾 p) (i k : Fin (n + 1)) :
    ιq O P ((atP (RingHom.ker (P.hom O))).r g i k) = algebraMap R' (FractionRing R') (P.r g i k) := by
  rw [← hom_uP_r P hev g i k, ← ιq_mk]; rfl

theorem atP_ker_l_eq_zero (P : Pl D Unit n R') (hev : ∀ i, P.hom O (Ser.X O i) = P.co i) (hl : P.l () = 0) :
    (atP (RingHom.ker (P.hom O))).l () = 0 := by
  apply ιq_injective P
  have : ιq O P ((atP (RingHom.ker (P.hom O))).l ()) = algebraMap R' (FractionRing R') (P.hom O ((uP O D Unit n).l ())) :=
    ιq_mk P _
  rw [this, hom_uP_l P hev, hl, map_zero, map_zero]

theorem atP_ker_t_eq_zero (P : Pl D Unit n R') (hev : ∀ i, P.hom O (Ser.X O i) = P.co i) (ht : P.t = 0) :
    (atP (RingHom.ker (P.hom O))).t = 0 := by
  funext j
  apply ιq_injective P
  have : ιq O P ((atP (RingHom.ker (P.hom O))).t j) = algebraMap R' (FractionRing R') (P.hom O ((uP O D Unit n).t j)) :=
    ιq_mk P _
  rw [this, hom_uP_t P hev, ht, Pi.zero_apply, Pi.zero_apply, map_zero, map_zero]
end

theorem charpoly_disc {n : ℕ} {K : Type} [CommRing K] (Q : Pl D Unit n K) (hl : Q.l () = 0) (g : 𝔾 p) :
    Q.charpoly (disc n) g = ∏ i, (Polynomial.X - Polynomial.C (Q.r g i i)) := by
  have e : toMat Q.t (scale (disc n) Q.l (Q.r g)) = Matrix.diagonal fun i => Q.r g i i := by
    ext i k
    rw [toMat_apply, Matrix.diagonal_apply]
    by_cases hik : i = k
    · subst hik; simp [scale, disc]
    · simp [scale, disc, hik, hl]
  rw [Pl.charpoly, e, Matrix.charpoly_diagonal]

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

theorem map_dmul_apply {n : ℕ} {J : Type} [Fintype J] {R R₂ : Type} [CommRing R] [CommRing R₂] (f : R →+* R₂) (d : Exp J n)
    (t : Fin n → R) (l : J → R) (y z : Mat n R) (i k : Fin (n + 1)) :
    f (scaledMul d t l y z i k) = scaledMul d (f ∘ t) (f ∘ l) (y.map f) (z.map f) i k := by
  simp [scaledMul, cst, map_sum, map_mul, map_prod, map_pow, apply_ite f]

theorem root_mul {s : Seeds D} {a n : ℕ} {R' : Type} [CommRing R'] [Algebra O R'] [Algebra (R0 O n) R']
    {P : Pl D Unit n R'} (hP : IsRootPre O s A a n P) {g h : 𝔾 p} (hg : g ∈ D.F) (hh : h ∈ D.F) (hgE : g ∈ D.E.E)
    (i k : Fin (n + 1)) : P.r (g * h) i k = scaledMul (disc n) P.t P.l (P.r g) (P.r h) i k := by
  obtain ⟨S, hS⟩ := hP.sol
  have hmem : (uP O D Unit n).r (g * h) i k - scaledMul (disc n) (uP O D Unit n).t (uP O D Unit n).l ((uP O D Unit n).r g)
      ((uP O D Unit n).r h) i k ∈ RingHom.ker (P.hom O) := by
    refine hS (Ideal.mem_sup_left (Ideal.mem_sup_left ?_))
    apply JetLifting.mem_plainSolutionIdeal
    intro B _ _ f hf
    have e0 := hf.mul g hg h hh
    simp only [LocalAtP.star, hgE, if_true] at e0
    have e := congrArg (fun m : Mat n B => m i k) e0
    rw [map_sub, show f (scaledMul (disc n) (uP O D Unit n).t (uP O D Unit n).l ((uP O D Unit n).r g) ((uP O D Unit n).r h) i k) =
      scaledMul (disc n) (f ∘ (uP O D Unit n).t) (f ∘ (uP O D Unit n).l) (((uP O D Unit n).r g).map f) (((uP O D Unit n).r h).map f) i k
      from map_dmul_apply f.toRingHom _ _ _ _ _ i k]
    exact sub_eq_zero.2 e
  rw [RingHom.mem_ker, map_sub, hom_uP_r P hP.ev, sub_eq_zero] at hmem
  rw [hmem]
  refine (map_dmul_apply (P.hom O).toRingHom _ _ _ _ _ i k).trans ?_
  congr 1
  · funext j; exact hom_uP_t P hP.ev j
  · funext u; cases u; exact hom_uP_l P hP.ev
  · ext a b; exact hom_uP_r P hP.ev g a b
  · ext a b; exact hom_uP_r P hP.ev h a b

theorem dmul_disc_zero_apply_character {n : ℕ} {R : Type} [CommRing R] (y z : Mat n R) (i k : Fin (n + 1)) :
    scaledMul (disc n) (0 : Fin n → R) (fun _ : Unit => (0 : R)) y z i k =
      if i = k then y i i * z i i else y i i * z i k + y i k * z k k := by
  simp only [scaledMul, Matrix.of_apply, Fintype.prod_unique, disc]
  split_ifs with hik
  · subst hik
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hm
      simp [hm, Ne.symm hm]
    · simp
  · rw [Fintype.sum_eq_add i k hik]
    · simp [hik, Ne.symm hik]
    · intro m hm
      simp [hm.1, hm.2, Ne.symm hm.1, Ne.symm hm.2]

theorem root_mul_diag {s : Seeds D} {a n : ℕ} {R' : Type} [CommRing R'] [Algebra O R'] [Algebra (R0 O n) R']
    {P : Pl D Unit n R'} (hP : IsRootPre O s A a n P) {g h : 𝔾 p} (hg : g ∈ D.F) (hh : h ∈ D.F) (hgE : g ∈ D.E.E)
    (i : Fin (n + 1)) : P.r (g * h) i i = P.r g i i * P.r h i i := by
  have hl : P.l = fun _ => 0 := funext fun u => by cases u; exact hP.l
  rw [root_mul hP hg hh hgE, hP.t, hl, dmul_disc_zero_apply_character, if_pos rfl]

theorem root_mul_off {s : Seeds D} {a n : ℕ} {R' : Type} [CommRing R'] [Algebra O R'] [Algebra (R0 O n) R']
    {P : Pl D Unit n R'} (hP : IsRootPre O s A a n P) {g h : 𝔾 p} (hg : g ∈ D.F) (hh : h ∈ D.F) (hgE : g ∈ D.E.E)
    {i k : Fin (n + 1)} (hik : i ≠ k) : P.r (g * h) i k = P.r g i i * P.r h i k + P.r g i k * P.r h k k := by
  have hl : P.l = fun _ => 0 := funext fun u => by cases u; exact hP.l
  rw [root_mul hP hg hh hgE, hP.t, hl, dmul_disc_zero_apply_character, if_neg hik]

theorem root_one {s : Seeds D} {a n : ℕ} {R' : Type} [CommRing R'] [Algebra O R'] [Algebra (R0 O n) R']
    {P : Pl D Unit n R'} (hP : IsRootPre O s A a n P) (i k : Fin (n + 1)) : P.r 1 i k = (1 : Mat n R') i k := by
  obtain ⟨S, hS⟩ := hP.sol
  have hmem : (uP O D Unit n).r 1 i k - (1 : Mat n (PlainUniversalRing O D Unit n)) i k ∈ RingHom.ker (P.hom O) := by
    refine hS (Ideal.mem_sup_left (Ideal.mem_sup_left ?_))
    apply JetLifting.mem_plainSolutionIdeal
    intro B _ _ f hf
    have e := congrArg (fun m : Mat n B => m i k) (hf.junk 1 (Or.inr (Or.inl rfl)))
    rw [map_sub, sub_eq_zero]
    refine e.trans ?_
    by_cases hik : i = k
    · subst hik; simp
    · simp [Matrix.one_apply_ne hik]
  rw [RingHom.mem_ker, map_sub, hom_uP_r P hP.ev, sub_eq_zero] at hmem
  rw [hmem]
  by_cases hik : i = k
  · subst hik; simp
  · simp [Matrix.one_apply_ne hik]

theorem Γ_mem (g : 𝔾 p) (hg : g ∈ D.Γ) : g ∈ D.F ∧ g ∈ D.E.E := by
  have := D.K_le_k (D.Γ_le_K hg)
  exact ⟨this.1, this.2⟩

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

def mulAtOrigin {n : ℕ} {K : Type} [CommRing K] (y z : Mat n K) : Mat n K :=
  Matrix.of fun i k => if i = k then y i i * z i i else y i i * z i k + y i k * z k k

theorem mulAtOrigin_apply {n : ℕ} {K : Type} [CommRing K] (y z : Mat n K) (i k : Fin (n + 1)) :
    mulAtOrigin y z i k = if i = k then y i i * z i i else y i i * z i k + y i k * z k k := rfl

def mulAtOriginBilin (n : ℕ) (K : Type) [Field K] : Mat n K →ₗ[K] Mat n K →ₗ[K] Mat n K :=
  LinearMap.mk₂ K mulAtOrigin
    (fun a b c => by ext i k; simp only [mulAtOrigin_apply, Matrix.add_apply]; split_ifs <;> ring)
    (fun r a c => by ext i k; simp only [mulAtOrigin_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun a b c => by ext i k; simp only [mulAtOrigin_apply, Matrix.add_apply]; split_ifs <;> ring)
    (fun r a c => by ext i k; simp only [mulAtOrigin_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring)

theorem mulAtOrigin_mem_span {n : ℕ} {K G : Type} [Field K] [Monoid G] (Y : G → Mat n K)
    (mul : ∀ g h, Y (g * h) = mulAtOrigin (Y g) (Y h)) {u v : Mat n K} (hu : u ∈ Submodule.span K (Set.range Y))
    (hv : v ∈ Submodule.span K (Set.range Y)) : mulAtOrigin u v ∈ Submodule.span K (Set.range Y) := by
  have h := Submodule.apply_mem_map₂ (mulAtOriginBilin n K) hu hv
  rw [Submodule.map₂_span_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h', rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨g * h', (mul g h').symm ▸ rfl⟩

theorem diag_mem {n : ℕ} {K G : Type} [Field K] [Monoid G] (Y : G → Mat n K) (one : Y 1 = 1)
    (mul : ∀ g h, Y (g * h) = mulAtOrigin (Y g) (Y h)) (dist : ∀ x y : Fin (n + 1), x ≠ y → ∃ g, Y g x x ≠ Y g y y)
    (v : Fin (n + 1) → K) : ∃ w ∈ Submodule.span K (Set.range Y), ∀ i, w i i = v i := by
  classical
  let χ : Fin (n + 1) → (G →* K) := fun x =>
    { toFun := fun g => Y g x x
      map_one' := by simp [one]
      map_mul' := fun g h => by
        show Y (g * h) x x = Y g x x * Y h x x
        rw [mul, mulAtOrigin_apply, if_pos rfl] }
  have hinj : Function.Injective χ := by
    intro x y h
    by_contra hxy
    obtain ⟨g, hg⟩ := dist x y hxy
    exact hg (DFunLike.congr_fun h g)
  have li : LinearIndependent K (fun x => (χ x : G → K)) := (linearIndependent_monoidHom G K).comp χ hinj
  let δ : Mat n K →ₗ[K] (Fin (n + 1) → K) := Matrix.diagLinearMap (Fin (n + 1)) K K
  have htop : (Submodule.span K (Set.range Y)).map δ = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    apply hφ
    have hc : ∑ x, φ (fun j => if x = j then 1 else 0) • (χ x : G → K) = 0 := by
      funext g
      have h0 : φ (δ (Y g)) = 0 := hle (Submodule.mem_map_of_mem (Submodule.subset_span ⟨g, rfl⟩))
      rw [LinearMap.pi_apply_eq_sum_univ φ] at h0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h0
      simp [χ, δ, mul_comm]
    have hz := Fintype.linearIndependent_iff.1 li _ hc
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.pi_apply_eq_sum_univ φ w]
    simp [hz]
  have hv : v ∈ (Submodule.span K (Set.range Y)).map δ := htop ▸ Submodule.mem_top
  obtain ⟨w, hw, hδ⟩ := hv
  exact ⟨w, hw, fun i => congrFun hδ i⟩

theorem mulAtOrigin_eq_row {n : ℕ} {K : Type} [CommRing K] {u N : Mat n K} {x : Fin (n + 1)}
    (hu : ∀ i, u i i = if i = x then 1 else 0) (hN : ∀ i, N i i = 0) :
    mulAtOrigin u N = Matrix.of fun i k => if i = x then N i k else 0 := by
  ext i k
  rw [mulAtOrigin_apply, Matrix.of_apply]
  split_ifs with h1 h2 h2 <;> simp_all

theorem mulAtOrigin_eq_column {n : ℕ} {K : Type} [CommRing K] {u N : Mat n K} {y : Fin (n + 1)}
    (hu : ∀ i, u i i = if i = y then 1 else 0) (hN : ∀ i, N i i = 0) :
    mulAtOrigin N u = Matrix.of fun i k => if k = y then N i k else 0 := by
  ext i k
  rw [mulAtOrigin_apply, Matrix.of_apply]
  split_ifs with h1 h2 h2 <;> simp_all

theorem off_mem {n : ℕ} {K G : Type} [Field K] [Monoid G] (Y : G → Mat n K) (one : Y 1 = 1)
    (mul : ∀ g h, Y (g * h) = mulAtOrigin (Y g) (Y h)) (dist : ∀ x y : Fin (n + 1), x ≠ y → ∃ g, Y g x x ≠ Y g y y)
    (cls : ∀ x y : Fin (n + 1), x ≠ y → ∀ c : K, ∃ g, Y g x y ≠ c * (Y g x x - Y g y y)) (x y : Fin (n + 1)) (hxy : x ≠ y) :
    Matrix.single x y (1 : K) ∈ Submodule.span K (Set.range Y) := by
  classical
  obtain ⟨wx, hwx, hx⟩ := diag_mem Y one mul dist (fun i => if i = x then 1 else 0)
  obtain ⟨wy, hwy, hy⟩ := diag_mem Y one mul dist (fun i => if i = y then 1 else 0)
  have hM : ∀ g, ∀ i, (mulAtOrigin (mulAtOrigin wx (Y g)) wy) i i = 0 := by
    intro g i
    rw [mulAtOrigin_apply, if_pos rfl, mulAtOrigin_apply, if_pos rfl, hx, hy]
    split_ifs with h1 h2 <;> simp_all
  have hMxy : ∀ g, (mulAtOrigin (mulAtOrigin wx (Y g)) wy) x y = Y g x y + wy x y * Y g x x + wx x y * Y g y y := by
    intro g
    rw [mulAtOrigin_apply, if_neg hxy, mulAtOrigin_apply, if_pos rfl, mulAtOrigin_apply, if_neg hxy, hx, hy]
    simp only [eq_self_iff_true, if_true, one_mul, mul_one]
    ring
  have hN : ∀ g, mulAtOrigin wx (mulAtOrigin (mulAtOrigin (mulAtOrigin wx (Y g)) wy) wy) =
      (Y g x y + wy x y * Y g x x + wx x y * Y g y y) • Matrix.single x y (1 : K) := by
    intro g
    rw [mulAtOrigin_eq_column hy (hM g)]
    rw [mulAtOrigin_eq_row hx (fun i => by simp only [Matrix.of_apply]; split_ifs <;> simp [hM g])]
    ext i k
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hi : i = x <;> by_cases hk : k = y
    · subst hi; subst hk; simp [hMxy]
    · simp [hi, hk, Ne.symm hk]
    · simp [hi, Ne.symm hi]
    · simp [hi, Ne.symm hi]
  have hPow_mulVec_mem_graded_sub : ∀ g, mulAtOrigin wx (mulAtOrigin (mulAtOrigin (mulAtOrigin wx (Y g)) wy) wy) ∈ Submodule.span K (Set.range Y) := fun g =>
    mulAtOrigin_mem_span Y mul hwx (mulAtOrigin_mem_span Y mul (mulAtOrigin_mem_span Y mul (mulAtOrigin_mem_span Y mul hwx (Submodule.subset_span ⟨g, rfl⟩)) hwy) hwy)
  obtain ⟨g, hg⟩ : ∃ g, Y g x y + wy x y * Y g x x + wx x y * Y g y y ≠ 0 := by
    by_cases h1 : wy x y + wx x y = 0
    · obtain ⟨g, hg⟩ := cls x y hxy (-(wy x y))
      refine ⟨g, fun h => hg ?_⟩
      have : wx x y = -(wy x y) := by linear_combination h1
      rw [this] at h
      linear_combination h
    · refine ⟨1, ?_⟩
      rw [one]
      simpa [Matrix.one_apply_ne hxy, add_comm] using h1
  have := Submodule.smul_mem _ (Y g x y + wy x y * Y g x x + wx x y * Y g y y)⁻¹ (hPow_mulVec_mem_graded_sub g)
  rwa [hN g, smul_smul, inv_mul_cancel₀ hg, one_smul] at this

theorem span_top_of {n : ℕ} {K G : Type} [Field K] [Monoid G] (Y : G → Mat n K) (one : Y 1 = 1)
    (mul : ∀ g h, Y (g * h) = mulAtOrigin (Y g) (Y h)) (dist : ∀ x y : Fin (n + 1), x ≠ y → ∃ g, Y g x x ≠ Y g y y)
    (cls : ∀ x y : Fin (n + 1), x ≠ y → ∀ c : K, ∃ g, Y g x y ≠ c * (Y g x x - Y g y y)) :
    Submodule.span K (Set.range Y) = ⊤ := by
  classical
  have hE : ∀ i k, Matrix.single i k (1 : K) ∈ Submodule.span K (Set.range Y) := by
    intro x z
    by_cases hxz : x = z
    · subst hxz
      obtain ⟨wx, hwx, hx⟩ := diag_mem Y one mul dist (fun i => if i = x then 1 else 0)
      have e : Matrix.single x x (1 : K) =
          wx - ∑ i, ∑ k, (if i = k then (0 : K) else wx i k) • Matrix.single i k (1 : K) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          have hs : (∑ i, ∑ k, (if i = k then (0 : K) else wx i k) • Matrix.single i k (1 : K)) a a = 0 := by
            rw [Matrix.sum_apply]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [Matrix.sum_apply]
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hik : i = k
            · simp [hik]
            · have : ¬ (i = a ∧ k = a) := fun h => hik (h.1.trans h.2.symm)
              simp [Matrix.single_apply, this]
          rw [Matrix.sub_apply, hs, sub_zero, hx, Matrix.single_apply]
          by_cases hax : a = x
          · simp [hax]
          · simp [hax, Ne.symm hax]
        · have hs : (∑ i, ∑ k, (if i = k then (0 : K) else wx i k) • Matrix.single i k (1 : K)) a b = wx a b := by
            rw [Matrix.sum_apply, Finset.sum_eq_single a]
            · rw [Matrix.sum_apply, Finset.sum_eq_single b]
              · simp [hab]
              · intro k _ hk
                simp [Matrix.single_apply, hk]
              · simp
            · intro i _ hi
              rw [Matrix.sum_apply]
              refine Finset.sum_eq_zero fun k _ => ?_
              simp [Matrix.single_apply, hi]
            · simp
          rw [Matrix.sub_apply, hs, sub_self, Matrix.single_apply]
          simp only [ite_eq_right_iff, and_imp]
          intro h1 h2
          exact absurd (h1.symm.trans h2) hab
      rw [e]
      refine Submodule.sub_mem _ hwx (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_)
      split_ifs with hik
      · rw [zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (off_mem Y one mul dist cls i k hik)
    · exact off_mem Y one mul dist cls x z hxz
  refine eq_top_iff.2 fun M _ => ?_
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
  have := Submodule.smul_mem _ (M i k) (hE i k)
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at this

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

variable (O) in
theorem chr_add_3 {τ : Type} (c d : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O)) (hf : MvPowerSeries.constantCoeff f = 0) :
    chr O (c + d) f = chr O c f * chr O d f := by
  unfold chr
  rw [PowerSeries.binomialSeries_add, map_mul, PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero hf)]

variable (O) in
theorem chr_zero_4 {τ : Type} (f : MvPowerSeries τ (ResidueField O)) (hf : MvPowerSeries.constantCoeff f = 0) :
    chr O 0 f = 1 := by
  unfold chr
  rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero hf)]
  simp

variable (O) in
theorem chr_nat_mul_2 {τ : Type} (k : ℕ) (c : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O))
    (hf : MvPowerSeries.constantCoeff f = 0) : chr O ((k : ℤ_[p]) * c) f = chr O c f ^ k := by
  induction k with
  | zero => simp [chr_zero_4 O f hf]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, chr_add_3 O _ _ f hf, ih, pow_succ]

variable (O) in
theorem chr_mul_neg {τ : Type} (c : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O)) (hf : MvPowerSeries.constantCoeff f = 0) :
    chr O c f * chr O (-c) f = 1 := by
  rw [← chr_add_3 O _ _ f hf, add_neg_cancel, chr_zero_4 O f hf]

variable (O) in
theorem chr_subst {τ υ : Type} (c : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O)) (hf : MvPowerSeries.constantCoeff f = 0)
    (b : τ → MvPowerSeries υ (ResidueField O)) (hb : MvPowerSeries.HasSubst b) :
    MvPowerSeries.subst b (chr O c f) = chr O c (MvPowerSeries.subst b f) := by
  unfold chr
  have h1 : MvPowerSeries.HasSubst (fun _ : Unit => f) := PowerSeries.HasSubst.const (PowerSeries.HasSubst.of_constantCoeff_zero hf)
  simp only [PowerSeries.subst]
  rw [MvPowerSeries.subst_comp_subst_apply h1 hb]

end ArtinAllFieldsProofs.GrowthAtP
end
end
