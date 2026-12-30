import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.HurwitzSeries

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E.Je
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LU
open MvPowerSeries (coeff constantCoeff)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {n M m : ℕ} {R R' S α β γ : Type} [CommRing R] [CommRing R'] [Fintype β] [DecidableEq β]
abbrev TruncationIdeal₄ (n M : ℕ) (R : Type) [CommRing R] : Ideal (PS n R) := Ideal.span (Set.range fun i => .X i ^ M)
theorem van_iff {F : PS n R} : Van M F ↔ F ∈ TruncationIdeal₄ n M R := (series_vanishing_holds n M R F).1
def VanishesToOrder₅ (M : ℕ) (X : Matrix α γ (PS n R)) : Prop := ∀ y x, X y x ∈ TruncationIdeal₄ n M R
theorem VanishesToOrder₅.left {X : Matrix β γ (PS n R)} (h : VanishesToOrder₅ M X) (A : Matrix α β _) : VanishesToOrder₅ M (A * X) := fun _ _ => Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_left _ _ (h _ _)
theorem VanishesToOrder₅.right {X : Matrix α β (PS n R)} (h : VanishesToOrder₅ M X) (A : Matrix β γ _) : VanishesToOrder₅ M (X * A) := fun _ _ => Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_right _ _ (h _ _)
theorem VanishesToOrder₅.sub {X Y : Matrix α γ (PS n R)} (h : VanishesToOrder₅ M X) (h' : VanishesToOrder₅ M Y) : VanishesToOrder₅ M (X - Y) := fun _ _ => sub_mem (h _ _) (h' _ _)
theorem VanishesToOrder₅.of_smul {X : Matrix α γ (PS n R)} {s : ℕ} (u : IsUnit (m : R)) (h : VanishesToOrder₅ M (m ^ s • X)) : VanishesToOrder₅ M X := fun y x => by
  have := h y x
  rw [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow] at this
  exact (Ideal.unit_mul_mem_iff_mem _ ((map_natCast (MvPowerSeries.C (σ := Fin n) (R := R)) m ▸ u.map MvPowerSeries.C).pow _)).1 this
theorem lt_deg (d : Fin n →₀ ℕ) (i) : d i < d.degree + 1 := Nat.lt_succ_of_le (Finsupp.le_degree i d)
theorem VanishesToOrder₅.zero {X Y : Matrix α γ (PS n R)} (h : ∀ M, VanishesToOrder₅ M (X - Y)) : X = Y :=
  sub_eq_zero.1 (Matrix.ext fun y x => MvPowerSeries.ext fun d => van_iff.2 (h _ y x) d (lt_deg d))
theorem VanishesToOrder₅.map {X : Matrix α γ (PS n R)} (h : VanishesToOrder₅ M X) (F : PS n R →+* PS n R') (e : ∀ i, .X i ∣ F (.X i)) : VanishesToOrder₅ M (X.map F) := fun y x =>
  (Ideal.span_le (I := (TruncationIdeal₄ n M R').comap F)).2 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, e⟩ := e i
    show F _ ∈ TruncationIdeal₄ n M R'
    rw [map_pow, e, mul_pow]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)) (h y x)
theorem VanishesToOrder₅.pow {X Y : Matrix β β (PS n R)} (h : VanishesToOrder₅ M (X - Y)) (q : ℕ) : VanishesToOrder₅ M (X ^ q - Y ^ q) := by
  induction q with
  | zero => intro y x; simp
  | succ q a => have := (a.right X).sub ((h.left (Y ^ q)).left (-1)); convert this using 1; rw [pow_succ, pow_succ]; noncomm_ring
def App (φ : S → Matrix α γ (PS n R)) (m : ℕ) (X : Matrix α γ (PS n R)) : Prop := ∀ M, ∃ (s : ℕ) (f : S), VanishesToOrder₅ M (φ f - m ^ s • X)
theorem App.conj {φ : S → Matrix β β (PS n R)} {X} (h : App φ m X) (A : Matrix α β (PS n R)) (B : Matrix β γ (PS n R)) : App (fun f => A * φ f * B) m (A * X * B) := fun M =>
  let ⟨s, f, a⟩ := h M; ⟨s, f, by simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] using (a.left A).right B⟩
theorem App.rel {φ : S → Matrix β β (PS n R)} {X} (h : App φ m X) (u : IsUnit (m : R)) {A A' : Matrix α β (PS n R)} {B B' : Matrix β γ (PS n R)}
    (e : ∀ f, A * φ f * B = A' * φ f * B') : A * X * B = A' * X * B' := VanishesToOrder₅.zero fun M => by
  obtain ⟨s, f, a⟩ := h M
  refine .of_smul (s := s) u ?_
  convert ((a.left A').right B').sub ((a.left A).right B) using 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e, smul_sub]; abel
theorem up_inj {f : R →+* R'} (i : Function.Injective f) : Function.Injective (MvPowerSeries.map (σ := Fin n) f) :=
  fun _ _ h => MvPowerSeries.ext fun d => i (by simpa using congrArg (coeff d) h)
theorem App.int (O : Subring R) (u : IsUnit (m : O)) {Λ : S → Matrix α γ (PS n O)} {X} (h : App (fun f => (Λ f).map (MvPowerSeries.map O.subtype)) m X) :
    ∃ Y : Matrix α γ (PS n O), Y.map (MvPowerSeries.map O.subtype) = X ∧ App Λ m Y := by
  have a : ∀ y x d, coeff d (X y x) ∈ O := fun y x d => by
    obtain ⟨s, f, a⟩ := h (d.degree + 1)
    have := van_iff.2 (a y x) d (lt_deg d)
    obtain ⟨w, e⟩ := (u.pow s).exists_left_inv
    have e : (w : R) * m ^ s = 1 := by simpa using congrArg O.subtype e
    simp only [Matrix.sub_apply, map_apply, Matrix.smul_apply, map_sub, map_nsmul, MvPowerSeries.coeff_map, sub_eq_zero] at this
    rw [nsmul_eq_mul, Nat.cast_pow] at this
    rw [← one_mul (coeff d _), ← e, mul_assoc, ← this]; exact mul_mem w.2 (Subtype.prop _)
  refine ⟨fun y x d => ⟨_, a y x d⟩, Matrix.ext fun _ _ => MvPowerSeries.ext fun _ => rfl, fun M => ?_⟩
  obtain ⟨s, f, b⟩ := h M
  refine ⟨s, f, fun y x => van_iff.1 fun d l => Subtype.ext ?_⟩
  have := van_iff.2 (b y x) d l
  simp only [Matrix.sub_apply, map_apply, Matrix.smul_apply, map_sub, map_nsmul, MvPowerSeries.coeff_map] at this ⊢
  exact this
theorem App.frob {Λ : S → Matrix β β (PS n R)} {X} (h : App Λ m X) (i : X * X = X) (un : IsUnit (m : R)) (ρ : R →+* R') {q : ℕ} (q0 : q ≠ 0) {F : PS n R →+* PS n R'}
    (hF : ∀ x, F x = MvPowerSeries.map ρ x ^ q) {u : Matrix β β (PS n R')} (e : ∀ f, u * (Λ f).map F = (Λ f).map (MvPowerSeries.map ρ) ^ q * u) :
    u * X.map F = X.map (MvPowerSeries.map ρ) * u := VanishesToOrder₅.zero fun M => by
  obtain ⟨s, f, a⟩ := h M
  refine .of_smul (s := s) (map_natCast ρ m ▸ un.map ρ) ?_
  have t : ∀ G : PS n R →+* PS n R', (Λ f - m ^ s • X).map G = (Λ f).map G - m ^ s • X.map G := fun G =>
    (map_sub G.mapMatrix _ _).trans (congrArg _ (map_nsmul G.mapMatrix _ _))
  have b := a.map F fun i => by rw [hF, MvPowerSeries.map_X]; exact dvd_pow_self _ q0
  have c := a.map (MvPowerSeries.map ρ) fun i => by rw [MvPowerSeries.map_X]
  rw [t] at b c
  have w : (m ^ s • X.map (MvPowerSeries.map ρ)) ^ q = m ^ s • X.map (MvPowerSeries.map ρ) := by
    have z := hF (m ^ s : ℕ)
    rw [map_natCast, map_natCast] at z
    rw [← Nat.cast_smul_eq_nsmul (PS n R'), _root_.smul_pow, ← z, (show IsIdempotentElem (X.map (MvPowerSeries.map ρ)) from by
      rw [IsIdempotentElem, ← Matrix.map_mul, i]).pow_eq q0]
  convert ((c.pow q).right u).sub (b.left u) using 1
  simp only [w, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e, smul_sub]; abel

variable (E : β → Prop)
def pj (R : Type) [CommRing R] : Matrix β β R := diagonal fun x => if E x then 1 else 0
variable {E} {X Y : Matrix β β R}
theorem projector_map₃ (f : R →+* R') : (pj E R).map f = pj E R' := by
  rw [pj, diagonal_map f.map_zero]; congr 1; funext x; split_ifs <;> simp
theorem projector_mul_self₂ : pj E R * pj E R = pj E R := by rw [pj, diagonal_mul_diagonal]; congr 1; funext x; split_ifs <;> simp
theorem blk_iff : (∀ x x', ¬(E x ↔ E x') → X x x' = 0) ↔ pj E R * X = X * pj E R := by
  simp only [← Matrix.ext_iff, pj, diagonal_mul, mul_diagonal]
  refine forall₂_congr fun x x' => ?_
  by_cases a : E x <;> by_cases b : E x' <;> simp [a, b, eq_comm]
variable [Fintype α] [DecidableEq α] {ι : α ↪ β} (hι : ∀ x, E x ↔ x ∈ Set.range ι)
include hι
theorem ext_blk (e : X.submatrix ι ι = Y.submatrix ι ι) : pj E R * X * pj E R = pj E R * Y * pj E R := by
  ext x x'
  simp only [pj, diagonal_mul, mul_diagonal]
  split_ifs with a b
  · obtain ⟨⟨y, rfl⟩, y', rfl⟩ := And.intro ((hι _).1 a) ((hι _).1 b)
    rw [show X _ _ = Y _ _ from congrFun₂ e y y']
  all_goals simp
theorem proj_eq {A : Matrix β α R} {B : Matrix α β R} (c : pj E R * (A * B) = A * B * pj E R) (e : (A * B).submatrix ι ι = 1) : A * B = pj E R := by
  have a : B * pj E R * A = 1 := by
    rw [← mul_eq_one_comm.1 (show A.submatrix ι id * B.submatrix id ι = 1 from e)]
    ext y x
    simp only [mul_apply (N := A), pj, mul_diagonal, mul_apply (M := B.submatrix id ι), submatrix_apply, id]
    exact (Fintype.sum_of_injective ι ι.injective _ _ (fun z h => by rw [if_neg (mt (hι z).1 h), mul_zero, zero_mul])
      fun z => by rw [if_pos ((hι _).2 ⟨z, rfl⟩), mul_one]).symm
  have b := ext_blk hι (Y := 1) (e.trans (submatrix_one _ ι.injective).symm)
  rw [c, mul_assoc, mul_one, projector_mul_self₂] at b
  calc A * B = A * (B * pj E R * A) * B := by rw [a, Matrix.mul_one]
    _ = A * B * pj E R * (A * B) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [b, c, b]
omit hι
theorem map_inv_mul_map_eq_one₄ (F : R →+* R') (V : (Matrix β β R)ˣ) : V⁻¹.1.map F * V.1.map F = 1 := by rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
theorem map_conj_mul_eq_mul (F : R →+* R') (V : (Matrix β β R)ˣ) {Z} (e : X.map F * Y.map F = Y.map F * Z) : (V.1 * X * V⁻¹.1).map F * (V.1 * Y).map F = (V.1 * Y).map F * Z := by
  rw [← Matrix.map_mul, mul_assoc, Units.inv_mul_cancel_left, mul_assoc, Matrix.map_mul, Matrix.map_mul, e, Matrix.map_mul, mul_assoc]
theorem map_conj_mul_eq_pow_mul (F G : R →+* R') (V : (Matrix β β R)ˣ) {u : Matrix β β R'} {q : ℕ} (e : u * X.map F = X.map G ^ q * u) :
    V.1.map G * u * V⁻¹.1.map F * (V.1 * X * V⁻¹.1).map F = (V.1 * X * V⁻¹.1).map G ^ q * (V.1.map G * u * V⁻¹.1.map F) := by
  rw [← Matrix.map_pow, Units.conj_pow, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, Units.inv_mul_cancel_right, mul_assoc, ← Matrix.map_mul, mul_assoc V.1,
    Units.inv_mul_cancel_left, Matrix.map_mul, Matrix.map_mul, Matrix.map_pow, mul_assoc _ _ u, ← e]
  simp only [mul_assoc]
theorem map_conj_mulVec (F G : R →+* R') (V : (Matrix β β R)ˣ) {u : Matrix β β R'} {ω : β → R} (e : u *ᵥ (F ∘ ω) = G ∘ ω) :
    (V.1.map G * u * V⁻¹.1.map F) *ᵥ (F ∘ (V.1 *ᵥ ω)) = G ∘ (V.1 *ᵥ ω) := by
  have o : ∀ F : R →+* R', F ∘ (V.1 *ᵥ ω) = V.1.map F *ᵥ (F ∘ ω) := fun F => funext fun x => F.map_mulVec _ _ x
  rw [o, o, mulVec_mulVec, mul_assoc, map_inv_mul_map_eq_one₄, mul_one, ← mulVec_mulVec, e]
def cjH (V : (Matrix β β R)ˣ) : Matrix β β R →+* Matrix β β R :=
  ⟨⟨⟨fun f => V.1 * f * V⁻¹.1, by simp⟩, fun _ _ => by simp [mul_assoc]⟩, by simp, fun _ _ => by simp [mul_add, add_mul]⟩
theorem adapt [IsLocalRing R] [CharZero R] (i : X * X = X) (t : X.trace = (pj E R).trace) : ∃ W : (Matrix β β R)ˣ, W.1 * X = pj E R * W.1 := by
  have i' : IsIdempotentElem (toLin' X) := by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul, i]
  have p : LinearMap.IsProj (LinearMap.range (toLin' X)) (toLin' X) := ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun i' x⟩
  have c := p.isCompl
  have fr : ∀ U V : Submodule R (β → R), IsCompl U V → Module.Finite R U ∧ Module.Free R U := fun U V c =>
    have := Module.Finite.of_surjective _ (Submodule.linearProjOfIsCompl_surjective c)
    have := Module.Projective.of_split U.subtype _ (Submodule.linearProjOfIsCompl_comp_subtype c)
    ⟨‹_›, Module.free_of_flat_of_isLocalRing⟩
  obtain ⟨_, _⟩ := fr _ _ c
  obtain ⟨_, _⟩ := fr _ _ c.symm
  have r : Module.finrank R (LinearMap.range (toLin' X)) = card {x // E x} := Nat.cast_injective (R := R) (by
    rw [← p.trace, trace_toLin'_eq, t, pj, trace_diagonal, Finset.sum_boole, card_subtype])
  have r' : Module.finrank R (LinearMap.ker (toLin' X)) = card {x // ¬E x} := by
    have := (Submodule.prodEquivOfIsCompl _ _ c).finrank_eq
    rw [Module.finrank_prod, r, Module.finrank_fintype_fun_eq_card] at this
    rw [card_subtype_compl]; omega
  let b₁ := (Module.finBasisOfFinrankEq R _ r).reindex (equivFin _).symm
  let b₂ := (Module.finBasisOfFinrankEq R _ r').reindex (equivFin _).symm
  let b := ((b₁.prod b₂).map (Submodule.prodEquivOfIsCompl _ _ c)).reindex (Equiv.sumCompl E)
  have hb : ∀ x, X *ᵥ b x = (if E x then (1 : R) else 0) • b x := fun x => by
    obtain ⟨y | y, rfl⟩ := (Equiv.sumCompl E).surjective x
    · have : b (Equiv.sumCompl E (.inl y)) = b₁ y := by simp [b]
      rw [this, if_pos (by exact y.2), one_smul]; exact p.map_id _ (b₁ y).2
    · have : b (Equiv.sumCompl E (.inr y)) = b₂ y := by simp [b]
      rw [this, if_neg (by exact y.2), zero_smul]; exact (b₂ y).2
  have := (Pi.basisFun R β).invertibleToMatrix b
  refine ⟨(unitOfInvertible ((Pi.basisFun R β).toMatrix b))⁻¹, ?_⟩
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, Units.eq_mul_inv_iff_mul_eq]
  ext y x
  have := congrFun (hb x) y
  simp only [val_unitOfInvertible, pj, mul_diagonal, Module.Basis.toMatrix_apply, Pi.basisFun_repr, mul_apply (M := X)]
  rw [mul_comm]; exact this

end TranscendenceDegreeOne.E.Je
