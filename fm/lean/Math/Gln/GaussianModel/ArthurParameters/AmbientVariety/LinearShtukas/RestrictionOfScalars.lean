import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.WittDisc
import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.CokernelDeterminant

noncomputable section

namespace ArthurParameters.Ground

open RamanujanBound Ambient Matrix Module

variable {𝔊 : Ground} {n R S : Type} [Fintype n] [DecidableEq n] [CommRing R] [Algebra 𝔊.k R] [CommRing S] [Algebra 𝔊.k S]

variable (𝔊 n) in
def N : ℕ := Fintype.card n * 𝔊.r

@[irreducible] def idx : n × Fin 𝔊.r ≃ Fin (𝔊.N n) := Fintype.equivFinOfCardEq (by simp [N])

variable (𝔊 n) in
abbrev Big (A : Type) : Type := Matrix (Fin (𝔊.N n)) (Fin (𝔊.N n)) A

section
variable {A E A' E' : Type} [CommRing A] [CommRing E] [Algebra A E] [CommRing A'] [CommRing E'] [Algebra A' E'] (B : Basis (Fin 𝔊.r) A E) (M : Matrix n n E)

variable (n) in
def big : Basis (Fin (𝔊.N n)) A (n → E) := (B.smulTower' (Pi.basisFun E n)).reindex idx

def flat : Matrix n n E →ₐ[A] 𝔊.Big n A := (LinearMap.toMatrixAlgEquiv (big n B)).toAlgHom.comp <|
  .ofLinearMap ⟨⟨fun M => M.mulVecLin.restrictScalars A, by simp⟩, fun _ _ => LinearMap.ext (smul_mulVec _ _)⟩ (LinearMap.ext one_mulVec)
    fun _ _ => LinearMap.ext fun _ => (mulVec_mulVec ..).symm

theorem flat_eq : flat B M = (M.mulVecLin.restrictScalars A).toMatrix (big n B) (big n B) := rfl

attribute [irreducible] flat

theorem flat_apply (p p' : n × Fin 𝔊.r) : flat B M (idx p) (idx p') = B.repr (M p.1 p'.1 * B p'.2) p.2 := by
  simp [flat_eq, LinearMap.toMatrix_apply, big, Basis.smulTower'_repr, Basis.smulTower'_apply, mul_comm]

theorem ext_idx {M M' : 𝔊.Big n A} (h : ∀ p p', M (idx p) (idx p') = M' (idx p) (idx p')) : M = M' := Matrix.ext (idx.surjective.forall₂.2 h)

theorem det_flat : (flat B M).det = Algebra.norm A M.det := by
  have := Free.of_basis B
  rw [flat_eq, LinearMap.det_toMatrix, LinearMap.det_restrictScalars, ← LinearMap.det_toLin']; rfl

theorem flat_map (B' : Basis (Fin 𝔊.r) A' E') (f : A →+* A') (g : E →+* E') (c : ∀ a, g (algebraMap _ _ a) = algebraMap _ _ (f a)) (b : ∀ i, g (B i) = B' i) :
    (flat B M).map f = flat B' (M.map g) := ext_idx fun p p' => by
  have (x : E) : g x = ∑ i, f (B.repr x i) • B' i := by (conv_lhs => rw [← B.sum_repr x]); simp only [map_sum, Algebra.smul_def, map_mul, b, c]
  rw [map_apply, flat_apply, flat_apply, map_apply, ← b, ← map_mul, this, B'.repr_sum_self]

end

variable (𝔊 R S) in
structure Hom extends R →+* S where
  comm (c) : toRingHom (𝔊.ι R c) = 𝔊.ι S c

@[simps toRingHom] def Hom.of (a : R →ₐ[𝔊.k] S) : 𝔊.Hom R S := ⟨a, fun _ => a.commutes _⟩

variable (𝔊 R) in
def frob : 𝔊.Hom R R := ⟨Witt.frob (𝔊.ι R) 𝔊.F₀.f, fun c => by rw [Witt.frob_apply, ← map_pow, 𝔊.F₀.pow_p_pow dvd_rfl]⟩

@[simp] theorem frob_apply (x : R) : (𝔊.frob R).toRingHom x = x ^ 𝔊.q := congrArg (x ^ ·) 𝔊.F₀.q_eq.symm

abbrev Hom.witt (f : 𝔊.Hom R S) : 𝔊.W R →ₐ[𝔊.F₀.O] 𝔊.W S := Witt.map f.toRingHom f.comm
def Hom.disc (f : 𝔊.Hom R S) : 𝔊.Δ R →+* 𝔊.Δ S := Δ.lift f.witt

variable (f : 𝔊.Hom R S) (M : Matrix n n (𝔊.Δ R)) (z : 𝔊.Δ R) {J : Ideal R}

@[simp] theorem Hom.disc_of (a : R →ₐ[𝔊.k] S) : (Hom.of a).disc = Δ.map a := rfl
@[simp] theorem Hom.disc_frob : (𝔊.frob R).disc = Δ.σ := rfl
@[simp] theorem Hom.disc_const (c : 𝔊.F.O) : f.disc (algebraMap _ _ c) = algebraMap _ _ c := Δ.lift_const ..
@[simp] theorem Hom.disc_t : f.disc (𝔊.t R) = 𝔊.t S := Δ.lift_const ..
@[simp] theorem Hom.digit (i) : (f.disc z).digit i = f.toRingHom (z.digit i) := congr(($(z.repr_lift f.witt i.1)).coeff i.2)
theorem Hom.disc_σ : f.disc (Δ.σ z) = Δ.σ (f.disc z) := Δ.ext (by simp)

variable (𝔊 J) in
def ideal : Ideal (𝔊.Δ R) := RingHom.ker (Δ.map (Ideal.Quotient.mkₐ 𝔊.k J))

theorem mem_ideal {z} : z ∈ 𝔊.ideal J ↔ ∀ i, z.digit i ∈ J := by
  simp [ideal, ← Δ.digit_bijective.1.eq_iff, funext_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem Hom.mem_ideal {z} {J'} (m : z ∈ 𝔊.ideal J) (l : J ≤ .comap f.toRingHom J') : f.disc z ∈ 𝔊.ideal J' :=
  Ground.mem_ideal.2 fun i => f.digit z i ▸ l (Ground.mem_ideal.1 m i)

abbrev toW : Matrix n n (𝔊.Δ R) →ₐ[𝔊.W R] 𝔊.Big n (𝔊.W R) := flat (𝔊.basis R)

theorem map_toW : (toW M).map f.witt = toW (M.map f.disc) := flat_map _ M _ f.witt.toRingHom _ (Δ.lift_witt · _) (by simp [basis_apply])
theorem σ_toW : (toW M).map Witt.σ = toW (M.map Δ.σ) := map_toW (𝔊.frob R) M

theorem toW_const (M : Matrix n n 𝔊.F.O) : (flat 𝔊.ramified.basis M).map (algebraMap _ (𝔊.W R)) = toW (M.map (algebraMap _ _)) :=
  flat_map _ M _ _ _ (fun _ => (algebraMap_comm _).symm) (by simp [basis_apply, Ramified.basis_apply])

theorem tiny_toW {M} (h : ∀ a b : n, M a b ∈ 𝔊.ideal J) : Witt.Tiny J (toW M) := idx.surjective.forall₂.2 fun p p' => by
  rw [flat_apply]; exact Witt.mem_ideal.2 fun i => mem_ideal.1 (Ideal.mul_mem_right _ _ (h _ _)) (p.2, i)

theorem res_toW (p p' : n × Fin 𝔊.r) : (toW M (idx p) (idx p')).res = if p'.2.1 ≤ p.2 then (M p.1 p'.1).series.coeff (p.2 - p'.2) else 0 := by
  rw [flat_apply, basis_apply, ← PowerSeries.coeff_mul_X_pow']
  exact (Δ.trunc_eq_iff _).1 (by simp [← Δ.trunc_eq]) _

theorem det_toW {M : Matrix n n (𝔊.Δ R)} {i : ℕ} (h : Associated (𝔊.t R ^ i) M.det) : Associated (Witt.ϖ _ ^ i) (toW M).det := by
  have := 𝔊.ramified.associated.map (Algebra.norm 𝔊.F₀.O)
  rw [map_pow, Algebra.norm_algebraMap_of_basis 𝔊.ramified.basis, Fintype.card_fin, Associated.pow_iff (NeZero.ne 𝔊.r)] at this
  have e := congr($(toW_const (R := R) (diagonal fun _ : Unit => 𝔊.F.ϖ)).det)
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_flat, det_flat] at e
  simp only [det_unique, map_apply, diagonal_apply_eq, algebraMap_ϖ] at e
  rw [det_flat]; refine .trans ?_ (h.map _); rw [map_pow, ← e]; exact (this.symm.map (algebraMap _ (𝔊.W R))).pow_pow

variable (𝔊 R) in
def diag (e : n → ℕ) : Matrix n n (𝔊.Δ R) := diagonal (𝔊.t R ^ e ·)

variable (e : n → ℕ)

theorem diag_const (w : ℕ) : (𝔊.diag R fun _ : n => w) = 𝔊.t R ^ w • 1 := (smul_one_eq_diagonal _).symm
@[simp] theorem map_diag : (𝔊.diag R e).map f.disc = 𝔊.diag S e := by simp [diag]

theorem res_diag (p p' : n × Fin 𝔊.r) : (toW (𝔊.diag R e) (idx p) (idx p')).res = if p.1 = p'.1 ∧ p.2 = e p.1 + p'.2 then 1 else 0 := by
  rw [flat_apply, basis_apply, diag, diagonal_apply, ite_and]; by_cases h : p.1 = p'.1
  · simp only [← h, reduceIte, ← PowerSeries.coeff_X_pow]; exact (Δ.trunc_eq_iff _).1 (by simp [pow_add]) _
  · simp [h]

variable (𝔊 R) in
def layers : Matrix (Fin (𝔊.N n)) (Σ a, Fin (e a)) R := .of fun i s => if (idx.symm i).1 = s.1 ∧ (idx.symm i).2 = s.2.1 then 1 else 0

@[simp] theorem map_layers (f : R →+* S) : (𝔊.layers R e).map f = 𝔊.layers S e := by ext; simp [layers]

theorem layers_mul {τ : Type} (X : Matrix (Fin (𝔊.N n)) τ R) {s : Σ a, Fin (e a)} (l : s.2 < 𝔊.r) (j) : ((𝔊.layers R e)ᵀ * X) s j = X (idx (s.1, ⟨s.2, l⟩)) j := by
  rw [mul_apply, ← idx.sum_comp, Fintype.sum_eq_single (s.1, ⟨s.2, l⟩)] <;> simp +contextual [layers, Fin.ext_iff]

theorem layers_mul_diag : (𝔊.layers R e)ᵀ * (toW (𝔊.diag R e)).map Witt.res = 0 := by
  ext s j; obtain ⟨j, rfl⟩ := idx.surjective j
  rw [mul_apply, ← idx.sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := s.2.2; simp [layers, res_diag]; grind

theorem exists_deep {τ : Type} {X : Matrix (Fin (𝔊.N n)) τ R} (h : ∀ p j, p.2.1 < e p.1 → X (idx p) j = 0) : ∃ Y : Matrix (Fin (𝔊.N n)) τ R, (toW (𝔊.diag R e)).map Witt.res * Y = X := by
  refine ⟨.of fun i j => if l : e (idx.symm i).1 + (idx.symm i).2 < 𝔊.r then X (idx ((idx.symm i).1, ⟨_, l⟩)) j else 0, ?_⟩
  ext i j; obtain ⟨⟨a, i⟩, rfl⟩ := idx.surjective i
  rw [mul_apply, ← idx.sum_comp, Fintype.sum_eq_single (a, ⟨i - e a, by omega⟩)]
  · obtain l | l := lt_or_ge i.1 (e a)
    · simp [res_diag, h (a, i) j l]; omega
    · simp [res_diag, l]
  · rintro ⟨b, l⟩ n; rw [map_apply, res_diag]; grind

variable (𝔊 R) in
@[simps b, reducible] def power : Inclusion (Fin (𝔊.N n)) (𝔊.ι R) where
  σ := Σ a, Fin (e a)
  b := toW (𝔊.diag R e)
  X := 𝔊.layers R e
  spans := ⟨(𝔊.layers R e)ᵀ, (exists_deep (𝔊 := 𝔊) (X := 1 - 𝔊.layers R e * (𝔊.layers R e)ᵀ) e fun p j l => by
    rw [Matrix.sub_apply, mul_apply, Fintype.sum_eq_single ⟨p.1, p.2, l⟩]
    · obtain ⟨j, rfl⟩ := idx.surjective j; simp [layers, one_apply, Prod.ext_iff, Fin.val_inj, eq_comm]
    · rintro ⟨a, i⟩ n; refine mul_eq_zero_of_left (ite_eq_right ?_) _; rw [idx.symm_apply_apply]; rintro ⟨rfl, h⟩; simp [h] at n).imp fun _ => add_eq_of_eq_sub'⟩
  det := det_toW (by simp [diag, Finset.prod_pow_eq_pow_sum])

theorem power_map : (𝔊.power R e).map f.toRingHom f.comm = 𝔊.power S e := by simp only [Inclusion.map, power, map_toW, map_diag, map_layers]

def top : Matrix (Σ a, Fin (e a)) (Σ a, Fin (e a)) R := (𝔊.layers R e)ᵀ * (toW M).map Witt.res * 𝔊.layers R e

theorem map_top : (top M e).map f.toRingHom = top (M.map f.disc) e := by simp only [top, Matrix.map_mul, transpose_map, map_layers, ← map_toW]; rfl

variable {e} (le : ∀ a, e a ≤ 𝔊.r) {M} {M' : Matrix n n (𝔊.Δ R)}
include le

theorem layers_mul_layers : (𝔊.layers R e)ᵀ * 𝔊.layers R e = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [layers_mul _ _ (i.2.trans_le (le _))]; obtain rfl | h := eq_or_ne a b <;> simp [layers, one_apply, Fin.ext_iff, *]

theorem top_apply (s s') : top M e s s' = if s'.2.1 ≤ s.2 then (M s.1 s'.1).series.coeff (s.2 - s'.2) else 0 := by
  rw [top, ← transpose_apply (_ * _), transpose_mul, layers_mul _ _ (s'.2.2.trans_le (le _)), transpose_apply, layers_mul _ _ (s.2.2.trans_le (le _))]
  exact res_toW ..

theorem exists_layers {τ : Type} (Z : Matrix (Fin (𝔊.N n)) τ R) : ∃ Y : Matrix (Fin (𝔊.N n)) τ R, Z = 𝔊.layers R e * ((𝔊.layers R e)ᵀ * Z) + (toW (𝔊.diag R e)).map Witt.res * Y := by
  obtain ⟨C, Y, rfl⟩ := (𝔊.power R e).exists_eq Z
  exact ⟨Y, by simp [Matrix.mul_add (𝔊.layers R e)ᵀ, ← Matrix.mul_assoc, layers_mul_layers le, layers_mul_diag]⟩

theorem square_power (h : M * 𝔊.diag R e = 𝔊.diag R e * M') : (𝔊.power R e).Square (toW M) (𝔊.power R e) (toW M') (top M e).det :=
  let ⟨Y, k⟩ := exists_layers le ((toW M).map Witt.res * 𝔊.layers R e)
  ⟨by simp only [← map_mul, h], .refl _, _, Y, rfl, by rwa [top, Matrix.mul_assoc]⟩

theorem layers_mul_toW (h : M * 𝔊.diag R e = 𝔊.diag R e * M') : (𝔊.layers R e)ᵀ * (toW M).map Witt.res = top M e * (𝔊.layers R e)ᵀ := by
  obtain ⟨Y, k⟩ := exists_layers le (1 : 𝔊.Big n R)
  rw [← Matrix.mul_one (_ * _), k, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← top, add_eq_left, Matrix.mul_assoc, ← mul_assoc,
    ← Matrix.map_mul, ← map_mul, h, map_mul, Matrix.map_mul]
  simp [← Matrix.mul_assoc, layers_mul_diag]

theorem det_top {α : Type} [LinearOrder α] (key : n → α) (h : ∀ a b, key a ≤ key b → a ≠ b → (M a b).res = 0) : (top M e).det = ∏ a, (M a a).res ^ e a := by
  have r (z : 𝔊.Δ R) : z.series.coeff 0 = z.res := (z.coeff_series 0).trans z.res_eq.symm
  let κ (s : Σ a, Fin (e a)) : ℕ ×ₗ α ×ₗ Fin _ := toLex (s.2.1, toLex (key s.1, Fintype.equivFin n s.1))
  let _ := LinearOrder.lift' κ fun ⟨a, i⟩ ⟨b, j⟩ h => by obtain ⟨h, -, rfl⟩ := (by simpa [κ] using h : _ ∧ _ ∧ a = b); rw [Fin.ext (a := i) (b := j) h]
  convert det_of_isLowerTriangular (top M e) fun s s' (l : κ s < κ s') => ?_ using 1
  · simp [-PowerSeries.coeff_zero_eq_constantCoeff, top_apply le, Fintype.prod_sigma, r]
  simp only [κ, Prod.Lex.toLex_lt_toLex] at l
  rw [top_apply le]; obtain l | ⟨e, l⟩ := l
  · exact ite_eq_right l.not_ge
  · rw [e, Nat.sub_self, r, h _ _ (by grind) (by grind), ite_self]

end ArthurParameters.Ground
