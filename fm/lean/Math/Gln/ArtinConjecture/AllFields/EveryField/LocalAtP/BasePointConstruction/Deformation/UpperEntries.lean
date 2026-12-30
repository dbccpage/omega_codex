import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.LocalBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.Solution
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

section
variable {R : Type} [CommRing R] {n : ℕ} {S : D.K.Lev} {χ : Fin (n + 1) → 𝔾 p → R} {E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R}
  {η : TamePrime D.K → Fin (n + 1) → R} {z : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R}

theorem mkR_eq_rE_of_mem {g : 𝔾 p} (hF : g ∈ D.F) (hE : g ∈ D.E.E) : mkR D χ E g = rE χ E g := by
  simp [mkR, hF, hE]

theorem rE_diag (g : 𝔾 p) (x : Fin (n + 1)) : rE χ E g x x = χ x g := by simp [rE]

theorem rE_apply_of_lt (g : 𝔾 p) {x y : Fin (n + 1)} (hxy : x < y) : rE χ E g x y = E x y g := by
  simp [rE, hxy.ne, hxy]

theorem mem_k_of_K (g : D.K.G) : (g : 𝔾 p) ∈ D.F ∧ (g : 𝔾 p) ∈ D.E.E := by
  have := D.K_le_k g.2
  exact ⟨this.1, this.2⟩

theorem c_notMemE : complexConjugation p ∉ D.E.E := fun h => D.c_notMem ⟨D.c_mem, h⟩

theorem mkPt_t (t : Fin n → R) : (mkPt D χ E η z t).t = t := rfl
theorem mkPt_l (t : Fin n → R) : (mkPt D χ E η z t).l = fun _ => 0 := rfl
theorem mkPt_r (t : Fin n → R) : (mkPt D χ E η z t).r = mkR D χ E := rfl
theorem mkPt_η (t : Fin n → R) : (mkPt D χ E η z t).η = η := rfl
theorem mkPt_j_y (t : Fin n → R) (v : WildPrime D.K) : ((mkPt D χ E η z t).j v).y =
    scaledMul (disc n) t (fun _ => 0) (mkR D χ E (carry D v)) (star D (disc n) t (fun _ => 0) (carry D v) (frm (z (base D v)))) := rfl
theorem mkPt_c_y_eq_diagonal (t : Fin n → R) (v : WildPrime D.K) (g : Dec v.1) : ((mkPt D χ E η z t).c v g).y = Matrix.diagonal fun i => χ i g.1.1 := rfl

variable (s : IsPlainSolution (disc n) D.F R S (mkPt D χ E η z (0 : Fin n → R)))
include s

theorem hyp_r1 : mkR D χ E 1 = 1 := s.junk 1 (.inr (.inl rfl))

theorem hyp_one (x : Fin (n + 1)) : χ x 1 = 1 := by
  have := congrFun₂ (hyp_r1 s) x x
  rwa [mkR_eq_rE_of_mem (one_mem _) (one_mem _), rE_diag, Matrix.one_apply_eq] at this

theorem hyp_e1 {x y : Fin (n + 1)} (hxy : x < y) : E x y 1 = 0 := by
  have := congrFun₂ (hyp_r1 s) x y
  rwa [mkR_eq_rE_of_mem (one_mem _) (one_mem _), rE_apply_of_lt _ hxy, Matrix.one_apply_ne hxy.ne] at this

theorem hyp_mulR {g h : 𝔾 p} (hg : g ∈ D.F ⊓ D.E.E) (hh : h ∈ D.F ⊓ D.E.E) :
    rE χ E (g * h) = scaledMul (disc n) (0 : Fin n → R) (fun _ : Unit => (0 : R)) (rE χ E g) (rE χ E h) := by
  obtain ⟨hgF, hgE⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨hhF, hhE⟩ := Subgroup.mem_inf.1 hh
  have := s.mul g hgF h hhF
  rw [star_of_mem hgE] at this
  have e1 : (mkPt D χ E η z (0 : Fin n → R)).r = mkR D χ E := rfl
  rw [e1, mkR_eq_rE_of_mem (mul_mem hgF hhF) (mul_mem hgE hhE), mkR_eq_rE_of_mem hgF hgE, mkR_eq_rE_of_mem hhF hhE] at this
  exact this

theorem hyp_mul (x : Fin (n + 1)) {g h : 𝔾 p} (hg : g ∈ D.F ⊓ D.E.E) (hh : h ∈ D.F ⊓ D.E.E) :
    χ x (g * h) = χ x g * χ x h := by
  have := congrFun₂ (hyp_mulR s hg hh) x x
  rwa [dmul_disc_zero_apply, if_pos rfl, rE_diag, rE_diag, rE_diag] at this

theorem upper_entry_mul_cocycle {x y : Fin (n + 1)} (hxy : x < y) {g h : 𝔾 p} (hg : g ∈ D.F ⊓ D.E.E) (hh : h ∈ D.F ⊓ D.E.E) :
    E x y (g * h) = χ x g * E x y h + E x y g * χ y h := by
  have := congrFun₂ (hyp_mulR s hg hh) x y
  rwa [dmul_disc_zero_apply, if_neg hxy.ne, rE_diag, rE_diag, rE_apply_of_lt _ hxy, rE_apply_of_lt _ hxy, rE_apply_of_lt _ hxy] at this

theorem hyp_anti (x : Fin (n + 1)) {g : 𝔾 p} (hg : g ∈ D.F ⊓ D.E.E) :
    χ x (complexConjugation p * g * (complexConjugation p)⁻¹) * χ x g = 1 := by
  obtain ⟨hgF, hgE⟩ := Subgroup.mem_inf.1 hg
  have e1 : (mkPt D χ E η z (0 : Fin n → R)).r = mkR D χ E := rfl
  have hc := s.mul (complexConjugation p) D.c_mem g hgF
  have rc : mkR D χ E (complexConjugation p) = 1 := s.junk _ (.inr (.inr rfl))
  unfold Pl.mul at hc
  rw [e1, rc, mkPt_t, mkPt_l, disc_ok.one_mul] at hc
  have u := s.unit_r disc_ok g
  rw [e1, mkPt_t, mkPt_l] at u
  have ms := disc_ok.mul_star (D := D) (g := complexConjugation p) (c_notMemE (D := D)) u
  change mkR D χ E (complexConjugation p * g) = _ at hc
  rw [← hc] at ms
  have hnE : complexConjugation p * g ∉ D.E.E := fun m => c_notMemE ((Subgroup.mul_mem_cancel_right _ hgE).1 m)
  have e2 : mkR D χ E (complexConjugation p * g) = rE χ E (complexConjugation p * g * (complexConjugation p)⁻¹) := by
    simp [mkR, mul_mem D.c_mem hgF, hnE]
  rw [e2, mkR_eq_rE_of_mem hgF hgE] at ms
  have := congrFun₂ ms x x
  rw [dmul_disc_zero_apply, if_pos rfl, Matrix.transpose_apply, rE_diag, rE_diag, Matrix.one_apply_eq] at this
  rw [mul_comm]; exact this

theorem hyp_cont (x y : Fin (n + 1)) : IsCont R fun g : D.F.toSubgroup => mkR D χ E g.1 x y := s.cont x y

theorem isCont_character_decomposition (v : WildPrime D.K) (x : Fin (n + 1)) : IsCont R fun g : Dec v.1 => χ x g.1.1 := s.δ_cont v x

theorem hyp_tors (v : WildPrime D.K) (g : Dec v.1) (x : Fin (n + 1)) (hg : ↑g ∈ Tors v.1) : χ x g.1.1 = 1 := s.δ_tors v g x hg

theorem hyp_unr {g : D.K.G} (hg : g ∈ inertiaOff D.K.G S.set) : mkR D χ E g = 1 := s.unr g hg

theorem hyp_ηz (v : TamePrime D.K) (hv : v.1 ∉ S.primes) : η v = 0 := s.η_zero v hv

theorem hyp_triv (v : WildPrime D.K) (hb : base D v = v) (g : Dec v.1) {x y : Fin (n + 1)} (hxy : x ≠ y) :
    mkR D χ E g.1.1 x y = z v x y * (χ y g.1.1 - χ x g.1.1) := by
  have fr := s.frame v g
  have hc : carry D v = 1 := by simp [carry, hb]
  have ej : ((mkPt D χ E η z (0 : Fin n → R)).j v).y = frm (z v) := by
    rw [mkPt_j_y, hc, hyp_r1 s, star_of_mem (one_mem D.E.E), disc_ok.one_mul, hb]
  unfold Pl.mul at fr
  rw [mkPt_r, ej, mkPt_c_y_eq_diagonal, mkPt_t, mkPt_l] at fr
  have := congrFun₂ fr x y
  obtain ⟨hF, hE⟩ := mem_k_of_K g.1
  rw [dmul_disc_zero_apply, dmul_disc_zero_apply, if_neg hxy, if_neg hxy] at this
  simp only [frm, Matrix.of_apply, if_neg hxy, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ hxy,
    mkR_eq_rE_of_mem hF hE, rE_diag, if_true, ↓reduceIte, mul_one, mul_zero, zero_add] at this
  rw [mkR_eq_rE_of_mem hF hE]
  linear_combination this

theorem hyp_chartD (v : TamePrime D.K) (x : Fin (n + 1)) :
    χ x (tau v.1) = 1 + ∑ i, η v i * (χ x (frob v.1) - 1) ^ i.1 := by
  have ch := s.chart v
  unfold Pl.mul at ch
  rw [mkPt_r, mkPt_η, mkPt_t, mkPt_l] at ch
  have ch := congrFun₂ ch x x
  obtain ⟨hF, hE⟩ := mem_k_of_K (tau v.1)
  obtain ⟨hF', hE'⟩ := mem_k_of_K (frob v.1)
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, iterate_dmul_one_diag, Matrix.sub_apply,
    Matrix.one_apply_eq, mkR_eq_rE_of_mem hF hE, mkR_eq_rE_of_mem hF' hE', rE_diag] at ch
  exact ch

theorem hyp_comm (v : TamePrime D.K) :
    scaledMul (disc n) (0 : Fin n → R) (fun _ => 0) (mkR D χ E (tau v.1)) (mkR D χ E (frob v.1)) =
      scaledMul (disc n) (0 : Fin n → R) (fun _ => 0) (mkR D χ E (frob v.1)) (mkR D χ E (tau v.1)) := by
  have ch := s.chart v
  unfold Pl.mul at ch
  rw [mkPt_r, mkPt_η, mkPt_t, mkPt_l] at ch
  apply (ScaledMatrixAlgebra.of disc_ok (0 : Fin n → R) (fun _ : Unit => (0 : R))).injective
  rw [ScaledMatrixAlgebra.of_mul, ScaledMatrixAlgebra.of_mul, ch]
  simp only [map_add, map_sum, map_smul, ScaledMatrixAlgebra.of_one, ScaledMatrixAlgebra.of_iterate, map_sub]
  refine Commute.eq ?_
  refine (Commute.one_left _).add_left (Commute.sum_left _ _ _ fun i _ => Commute.smul_left ?_ _)
  exact ((Commute.refl _).sub_left (Commute.one_left _)).pow_left _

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
variable {R : Type} [CommRing R] {n : ℕ} {χ : Fin (n + 1) → 𝔾 p → R}

def addE (E₁ E₂ : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R :=
  fun x y g => if x < y then E₁ x y g + E₂ x y g else 0

theorem mkR_diag_congr (E E' : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (g : 𝔾 p) (x : Fin (n + 1)) :
    mkR D χ E g x x = mkR D χ E' g x x := by
  unfold mkR; split_ifs <;> simp [rE]

theorem mkR_addE {E₁ E₂ : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R} (g : 𝔾 p) {x y : Fin (n + 1)} (hxy : x ≠ y) :
    mkR D χ (addE E₁ E₂) g x y = mkR D χ E₁ g x y + mkR D χ E₂ g x y := by
  unfold mkR
  split_ifs
  · rcases lt_or_gt_of_ne hxy with h | h
    · simp [rE, addE, hxy, h]
    · simp [rE, addE, hxy, h, not_lt.2 h.le]; ring
  · rcases lt_or_gt_of_ne hxy with h | h
    · simp [rE, addE, hxy, h]
    · simp [rE, addE, hxy, h, not_lt.2 h.le]; ring
  · simp [Matrix.one_apply_ne hxy]

variable [IsDomain R] {S : D.K.Lev} {E₁ E₂ : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R}
  {η : TamePrime D.K → Fin (n + 1) → R} {z₁ z₂ : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R}

theorem isPl_mkPt_addE (s₁ : IsPlainSolution (disc n) D.F R S (mkPt D χ E₁ η z₁ (0 : Fin n → R)))
    (s₂ : IsPlainSolution (disc n) D.F R S (mkPt D χ E₂ η z₂ (0 : Fin n → R)))
    (sep : ∀ v : TamePrime D.K, v.1 ∈ S.primes → ∀ x y, x ≠ y → χ x (frob v.1) ≠ χ y (frob v.1)) :
    IsPlainSolution (disc n) D.F R S (mkPt D χ (addE E₁ E₂) η (fun v x y => z₁ v x y + z₂ v x y) (0 : Fin n → R)) := by
  refine isPl_mkPt S χ (addE E₁ E₂) η _ 0 (hyp_one s₁) (fun x y => ?_) (fun x g hg h hh => hyp_mul s₁ x hg hh)
    (fun x g hg => hyp_anti s₁ x hg) (fun x y hxy g hg h hh => ?_) (fun x y => ?_) (isCont_character_decomposition s₁) (hyp_tors s₁)
    (fun g hg => ?_) (fun v hb g x y hxy => ?_) (hyp_chartD s₁) (fun v _ => ?_) sep (fun v hv => hyp_ηz s₁ v hv)
  · by_cases h : x < y
    · simp [addE, h, hyp_e1 s₁ h, hyp_e1 s₂ h]
    · simp [addE, h]
  · simp only [addE, if_pos hxy]
    rw [upper_entry_mul_cocycle s₁ hxy hg hh, upper_entry_mul_cocycle s₂ hxy hg hh]; ring
  · by_cases hxy : x = y
    · subst hxy
      have e : (fun g : D.F.toSubgroup => mkR D χ (addE E₁ E₂) g.1 x x) = fun g => mkR D χ E₁ g.1 x x :=
        funext fun g => mkR_diag_congr _ _ _ _
      rw [e]; exact hyp_cont s₁ x x
    · have e : (fun g : D.F.toSubgroup => mkR D χ (addE E₁ E₂) g.1 x y) =
          fun g => mkR D χ E₁ g.1 x y + mkR D χ E₂ g.1 x y := funext fun g => mkR_addE _ hxy
      rw [e]; exact (hyp_cont s₁ x y).add (hyp_cont s₂ x y)
  · ext x y
    by_cases hxy : x = y
    · subst hxy; rw [mkR_diag_congr _ E₁, hyp_unr s₁ hg]
    · rw [mkR_addE _ hxy, hyp_unr s₁ hg, hyp_unr s₂ hg]; simp [Matrix.one_apply_ne hxy]
  · rw [mkR_addE _ hxy, hyp_triv s₁ v hb g hxy, hyp_triv s₂ v hb g hxy]; ring
  · ext a b
    have c₁ := congrFun₂ (hyp_comm s₁ v) a b
    have c₂ := congrFun₂ (hyp_comm s₂ v) a b
    rw [dmul_disc_zero_apply, dmul_disc_zero_apply] at c₁ c₂ ⊢
    by_cases hab : a = b
    · subst hab; simp only [if_pos rfl] at c₁ ⊢
      rw [mkR_diag_congr _ E₁ (tau v.1), mkR_diag_congr _ E₁ (frob v.1)]; exact c₁
    · simp only [if_neg hab] at c₁ c₂ ⊢
      rw [mkR_addE _ hab, mkR_addE _ hab, mkR_diag_congr _ E₁ (tau v.1) a, mkR_diag_congr _ E₁ (tau v.1) b,
        mkR_diag_congr _ E₁ (frob v.1) a, mkR_diag_congr _ E₁ (frob v.1) b]
      rw [mkR_diag_congr (χ := χ) E₂ E₁ (tau v.1) a, mkR_diag_congr (χ := χ) E₂ E₁ (tau v.1) b,
        mkR_diag_congr (χ := χ) E₂ E₁ (frob v.1) a, mkR_diag_congr (χ := χ) E₂ E₁ (frob v.1) b] at c₂
      linear_combination c₁ + c₂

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
variable {Q σ : Type} [CommRing Q]

def pi0 : MvPowerSeries σ (MvPowerSeries Unit Q) →+* MvPowerSeries σ (MvPowerSeries Unit Q) :=
  MvPowerSeries.map ((MvPowerSeries.C (σ := Unit)).comp MvPowerSeries.constantCoeff)

theorem pi0_map {A : Type} [CommRing A] (f : A →+* Q) (x : MvPowerSeries σ A) :
    pi0 (MvPowerSeries.map ((MvPowerSeries.C (σ := Unit)).comp f) x) = MvPowerSeries.map ((MvPowerSeries.C (σ := Unit)).comp f) x := by
  ext d; simp [pi0, MvPowerSeries.coeff_map]

theorem pi0_C (q : Q) : pi0 (MvPowerSeries.C (σ := σ) (MvPowerSeries.X () * MvPowerSeries.C q)) = 0 := by
  simp [pi0]

theorem map_C_injective {A : Type} [CommRing A] {f : A →+* Q} (hf : Function.Injective f) :
    Function.Injective (MvPowerSeries.map (σ := σ) ((MvPowerSeries.C (σ := Unit)).comp f)) := by
  intro x y e
  ext d
  have := congrArg (MvPowerSeries.coeff d) e
  simp only [MvPowerSeries.coeff_map, RingHom.comp_apply] at this
  exact hf (MvPowerSeries.C_injective this)

theorem isUnit_B {b : MvPowerSeries σ (MvPowerSeries Unit Q)} :
    IsUnit b ↔ IsUnit (MvPowerSeries.constantCoeff (MvPowerSeries.constantCoeff b)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.isUnit_iff_constantCoeff]

variable [IsLocalRing Q]

theorem mem_max_B {b : MvPowerSeries σ (MvPowerSeries Unit Q)}
    (h : MvPowerSeries.constantCoeff (MvPowerSeries.constantCoeff b) ∈ maximalIdeal Q) :
    b ∈ maximalIdeal (MvPowerSeries σ (MvPowerSeries Unit Q)) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_B]; exact h

theorem mem_maximalIdeal_of_constantCoeff_mem {b : MvPowerSeries Unit Q} (h : MvPowerSeries.constantCoeff b ∈ maximalIdeal Q) :
    b ∈ maximalIdeal (MvPowerSeries Unit Q) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]; exact h

theorem cc_mem_max {b : MvPowerSeries σ (MvPowerSeries Unit Q)} (h : b ∈ maximalIdeal (MvPowerSeries σ (MvPowerSeries Unit Q))) :
    MvPowerSeries.constantCoeff (MvPowerSeries.constantCoeff b) ∈ maximalIdeal Q := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_B] at h; exact h

end

end ArtinAllFieldsProofs.GrowthAtP
end
end
