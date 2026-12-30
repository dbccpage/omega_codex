import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrix
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.DualNumbers
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability.LocalRingPoints
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FlagFilling.LinkContinuity
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A R k ι l m m' : Type} [CommRing A] [CommRing R] [Algebra A R]
  [Field k] [Algebra A k] [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {B : Matrix m m A} {x : m → R}

theorem mv (M : Matrix l m A) (x : m → R) : mvec M x = M.map (algebraMap A R) *ᵥ x := (Mx.map_mulVec M x).symm

theorem mvec_adjugate_mvec (B : Matrix m m A) (x : m → R) : mvec B.adjugate (mvec B x) = algebraMap A R B.det • x := by
  rw [← matVec_mul, adjugate_mul, algebraMap_smul]
  ext i
  simp [mvec, one_apply]

theorem der_mul (d : Derivation ℤ A R) {M N : Matrix m m A} {c : A} (h : M * N = c • 1) (x : m → R) :
    mvec M (N.map d *ᵥ x) + M.map d *ᵥ mvec N x = d c • x := by
  have : M.map (algebraMap A R) * N.map d + M.map d * N.map (algebraMap A R) = d c • 1 := by
    ext i j
    have := congr(d ($h i j))
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, apply_ite d, map_zero] at this ⊢
    rw [← this]
    simp [mul_apply, Finset.sum_add_distrib, Algebra.smul_def, mul_comm]
  rw [mv, mv, mulVec_mulVec, mulVec_mulVec, ← add_mulVec, this, smul_mulVec, one_mulVec]

theorem adj_der (d : Derivation ℤ A R) (h : mvec B x = 0) : mvec B.adjugate (B.map d *ᵥ x) = d B.det • x := by
  simpa [h] using der_mul d B.adjugate_mul x

theorem lifts (d d' : Derivation ℤ A R) (h : mvec B x = 0) : ∃ x', B.map (d' B.det • d - d B.det • d') *ᵥ x = mvec B x' := by
  have := der_mul d B.mul_adjugate (B.map d' *ᵥ x)
  rw [adj_der d' h, mulVec_smul] at this
  refine ⟨-(B.adjugate.map d *ᵥ B.map d' *ᵥ x), ?_⟩
  change (d' B.det • B.map d - d B.det • B.map d') *ᵥ x = _
  rw [sub_mulVec, smul_mulVec, smul_mulVec, ← this, mv, mv, mulVec_neg, sub_add_cancel_right]

theorem corank_le {B : Matrix m m k} (h : B.adjugate ≠ 0) : Module.finrank k (LinearMap.ker B.mulVecLin) ≤ 1 := by
  obtain ⟨i, j, ne⟩ : ∃ i j, B.adjugate i j ≠ 0 := by contrapose! h; exact Matrix.ext h
  rw [adjugate_apply] at ne
  refine (LinearMap.finrank_le_finrank_of_injective (f := LinearMap.proj i ∘ₗ (LinearMap.ker B.mulVecLin).subtype)
    ((injective_iff_map_eq_zero _).2 fun x e => Subtype.ext (eq_zero_of_mulVec_eq_zero ne (funext fun r => ?_)))).trans (by simp)
  obtain rfl | n := eq_or_ne r j
  · simpa [mulVec] using e
  · simpa [mulVec, n] using congrFun (show B *ᵥ x.1 = 0 from x.2) r

theorem proportional {B : Matrix m m k} (h : Module.finrank k (LinearMap.ker B.mulVecLin) ≤ 1) {x y : m → k} (hx : Bᵀ *ᵥ x = 0) (hy : Bᵀ *ᵥ y = 0)
    (ne : x ≠ 0) : ∃ c : k, c • x = y := by
  have a := B.mulVecLin.finrank_range_add_finrank_ker
  have b := Bᵀ.mulVecLin.finrank_range_add_finrank_ker
  have c := B.rank_transpose
  unfold Matrix.rank at c
  rw [← Submodule.mem_span_singleton, Submodule.eq_of_le_of_finrank_le (S₁ := k ∙ x) (S₂ := LinearMap.ker Bᵀ.mulVecLin)
    ((Submodule.span_singleton_le_iff_mem _ _).2 hx) (by rw [finrank_span_singleton ne]; omega)]
  exact hy

theorem mem_der (d : Derivation ℤ A R) : ⇑d ∈ Der (algebraMap A R) ∅ := ⟨d.map_add, by simp [Algebra.smul_def], by simp⟩

variable [IsCNL A] [PComplete p A] {ρ : MatRep F.G ι A} (hρ : ρ.IsRep A S.set) (hF : F.F1) (hS : S.L1) {u : F.G → Matrix ι m A}
  {t : F.Prime → Matrix ι m A}
include hρ hF hS

theorem coords (h : ArrowsBy S ρ false B u t) {B' : Matrix m' m' A} {u' t'} (h' : ArrowsBy S ρ.dual true B' u' t') :
    ∃ P : S.H → Matrix m' m A, ∀ (R : Type) [CommRing R] [Algebra A R] c s', IsArrow A S (ρ.base R).dual c s' true →
      ∃ y, mvec B' y = 0 ∧ (∀ g, ρ g = 1 → c g⁻¹ = mvec (u' g⁻¹) y) ∧ ∀ x e, mvec B x = 0 → IsCorner A S (fun g => mvec (u g) x) c e →
        ∀ a ∈ S.U, triple S (fun g => mvec (u g) x) c (fun v => mvec (t v) x) s' e a = y ⬝ᵥ mvec (P a) x := by
  obtain ⟨P, hP⟩ := exists_tripleMatrix hρ hF hS h h'
  refine ⟨P, fun R _ _ c s' hc => ?_⟩
  obtain ⟨⟨y, w⟩, ⟨hy, ec, es⟩, -⟩ := (h' R).2 c s' hc
  refine ⟨y, hy, fun g e => by simp [ec, e], fun x e hx he a ha => ?_⟩
  have hb := (h R).1 x hx
  replace hc := (h' R).1 y hy
  obtain ⟨e₀, he₀⟩ := hb.exists_corner (hρ.base R) hc hF hS
  obtain rfl := funext ec
  have := fun k => triple_congr (e' := e) (hρ.base R) hb hc he₀ 0 w (s₁ := fun v => mvec (t v) x) (s₁' := s')
    (fun v hv => by split_ifs with k; exacts [es v hv k, (add_zero _).symm]) k ha
  simp only [mulVec_zero, sub_zero, add_zero] at this
  exact (this he).trans (hP R x y e₀ hx hy he₀ a ha)

variable [PerfectField (ResidueField A)] [CharP R p]

theorem recip (h : ArrowsBy S ρ false B u t) {σ : Type} [Fintype σ] (r : σ → R) (a : σ → S.H) (ha : ∀ i, a i ∈ S.U) (d : Derivation ℤ A R)
    (hξ : ∀ g, (ρ g).map d = (∑ i, r i * (S.kummerClass (a i) g).val) • ρ.base R g) (hx : mvec B x = 0) (li : ∃ x', B.map d *ᵥ x = mvec B x') {c s' e}
    (hc : IsArrow A S (ρ.base R).dual c s' true) (he : IsCorner A S (fun g => mvec (u g) x) c e) :
    ∑ i, r i * triple S (fun g => mvec (u g) x) c (fun v => mvec (t v) x) s' e (a i) = 0 :=
  have : FFinite p A := .of_completeNoetherianLocal p A
  Mx.triple_of_lifts (BaseChange₃.hypU_of_full ⟨E.P_nonempty.imp fun w h => ⟨h, hF w (E.P_subset h)⟩, E.nonempty_Pbar.imp fun w h => ⟨h, hF w h.1⟩, hS⟩)
    r a ha hρ h ((Univ.der_fg (p := p) (by simp) d).imp fun _ k => ⟨k.1, k.2.1⟩) hξ hx li c s' e hc he

theorem core [IsLocalRing R] {ζ : A} (hζ : Ideal.span {ζ} = ρ.selmerDetIdeal A S.set (S.set \ E.P)) {b c s s' e} (hb : IsArrow A S (ρ.base R) b s false)
    (hc : IsArrow A S (ρ.base R).dual c s' true) (he : IsCorner A S b c e) (ub : ∃ g i, ρ g = 1 ∧ IsUnit (b g i))
    (uc : ∃ g i, ρ g = 1 ∧ IsUnit (c g⁻¹ i)) (d : S.H → Derivation ℤ A R)
    (hd : ∀ a ∈ S.U, ∀ g i j, d a (ρ g i j) = (S.kummerClass a g).val * algebraMap A R (ρ g i j)) (ud : ∃ a ∈ S.U, IsUnit (d a ζ)) :
    algebraMap A R ζ = 0 ∧ ∃ w : Rˣ, ∀ a ∈ S.U, triple S b c s s' e a = w * d a ζ := by
  obtain ⟨k, _, _, f, hf⟩ : ∃ (k : Type) (_ : Field k) (_ : Algebra A k) (f : R →ₐ[A] k), ∀ r, f r ≠ 0 ↔ IsUnit r :=
    ⟨_, _, _, IsScalarTower.toAlgHom A R (ResidueField R), residue_ne_zero_iff_isUnit⟩
  have pk : (p : k) = 0 := by rw [← map_natCast f, CharP.cast_eq_zero, map_zero]
  have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 pk
  have fm {l : Type} {n : ℕ} (M : Matrix l (Fin n) A) (x : Fin n → R) : mvec M (f ∘ x) = f ∘ mvec M x := by ext; simp [mvec]
  have nz {n : ℕ} {M : Matrix ι (Fin n) A} {x : Fin n → R} {i} (h : IsUnit (mvec M x i)) : f ∘ x ≠ 0 := fun e =>
    (hf _).2 h ((congrFun (fm M x) i).symm.trans (by rw [e, mv, mulVec_zero]; rfl))
  have f0 {n : ℕ} {M : Matrix (Fin n) (Fin n) A} {x : Fin n → R} (h : mvec M x = 0) : mvec M (f ∘ x) = 0 := by
    rw [fm, h]; exact funext fun _ => map_zero f
  obtain ⟨n, B, _, pB, eB⟩ := exists_selmerMatrix hρ
  obtain ⟨n', B', _, pB', -⟩ := exists_selmerMatrix (hρ.dual.tate S.isLevel.2)
  obtain ⟨u, t, h⟩ := exists_arrowsBy hρ pB
  obtain ⟨u', t', h'⟩ := exists_arrowsBy_dual hρ (fun g => by
    rw [MatRep.tate_apply, epsChar_eq hρ.p_mem (padicIntHom p A), MatRep.dual_apply, inv_inv]; rfl) pB'
  obtain ⟨P, hP⟩ := coords hρ hF hS h h'
  obtain ⟨⟨x, w⟩, ⟨hx : mvec B x = 0, eb, es⟩, -⟩ := (h R).2 b s hb
  obtain ⟨y, hy, ey, ty⟩ := hP R c s' hc
  have nx : f ∘ x ≠ 0 := let ⟨g, i, e, k⟩ := ub; nz (M := u g) (i := i) (by simpa [eb, e] using k)
  have ny : f ∘ y ≠ 0 := let ⟨g, i, e, k⟩ := uc; nz (ey g e ▸ k)
  have det : algebraMap A R B.det = 0 := by
    obtain ⟨i, k⟩ := Function.ne_iff.1 nx
    exact ((hf _).1 k).mul_left_eq_zero.1 ((congrFun (mvec_adjugate_mvec B x) i).symm.trans (by rw [hx, mv, mulVec_zero]; rfl))
  obtain ⟨v, rfl⟩ := Fitting.associated_of_span_eq (hζ.trans eB).symm
  have dv (a : S.H) : d a (B.det * v) = algebraMap A R v * d a B.det := by simp [Algebra.smul_def, det]
  simp only [dv] at ud ⊢
  obtain ⟨a₀, h₀, u₁⟩ := ud
  have u₀ := isUnit_of_mul_isUnit_right u₁
  obtain ⟨e₀, he₀⟩ := ((h R).1 x hx).exists_corner (hρ.base R) hc hF hS
  have unit : IsUnit (triple S (fun g => mvec (u g) x) c (fun v => mvec (t v) x) s' e₀ a₀) := by
    rw [ty x e₀ hx he₀ a₀ h₀, ← hf]
    intro z
    obtain ⟨δ, hδ⟩ : ∃ δ : Derivation ℤ A k, ∀ a, δ a = f (d a₀ a) := ⟨f.toLinearMap.compDer (d a₀), fun _ => rfl⟩
    have ne : mvec B.adjugate (B.map δ *ᵥ f ∘ x) ≠ 0 := by rw [adj_der δ (f0 hx), hδ]; exact smul_ne_zero ((hf _).2 u₀) nx
    have one := corank_le (B := B.map (algebraMap A k)) fun e => ne (by
      rw [mv, show B.adjugate.map (algebraMap A k) = 0 from ((algebraMap A k).map_adjugate B).trans e, zero_mulVec])
    have r' := (Mx.presAll pB' k).finrank
    rw [show (ρ.dual.tate A).base k = ρ.base k by rw [← MatRep.tate_base, MatRep.tate_eq_dual pk F.mu]; ext; simp] at r'
    rw [← (Mx.presAll pB k).finrank, r'] at one
    obtain ⟨x', e⟩ := (lifts_iff_triple hρ hF hS h (fun _ : Unit => (1 : k)) (fun _ => a₀) (fun _ => h₀) (mem_der δ)
      (fun g => by ext i j; rw [map_apply, hδ, hd a₀ h₀, _root_.map_mul, map_natCast, f.commutes, Fintype.sum_unique, one_mul]; rfl)
      (f0 hx)).2 fun c s' e hc he => by
        obtain ⟨y', hy', -, k⟩ := hP k c s' hc
        obtain ⟨r, rfl⟩ := proportional one ((mv _ _).symm.trans (f0 hy)) ((mv _ _).symm.trans hy') ny
        rw [Fintype.sum_unique, k _ e (f0 hx) he a₀ h₀, smul_dotProduct, fm, one_mul]
        exact smul_eq_zero_of_right _ ((f.toRingHom.map_dotProduct _ _).symm.trans z)
    exact ne (by rw [e, mvec_adjugate_mvec, ← f.commutes, det, map_zero, zero_smul])
  refine ⟨by rw [_root_.map_mul, det, zero_mul], unit.unit * u₁.unit⁻¹, fun a ha => ?_⟩
  have := fun k => triple_congr (e' := e) (hρ.base R) ((h R).1 x hx) hc he₀ w 0 (s₁ := s) (s₁' := s')
    (fun v hv => by split_ifs with k; exacts [(add_zero _).symm, es v hv (by simpa using k)]) k ha
  simp only [mulVec_zero, sub_zero, add_zero] at this
  obtain rfl := funext eb
  have r := recip hρ hF hS h ![d a₀ B.det, -d a B.det] ![a, a₀] (Fin.forall_fin_two.2 ⟨ha, h₀⟩) (d a₀ B.det • d a - d a B.det • d a₀) (fun g => by
    ext i j
    change d a₀ B.det * d a (ρ g i j) - d a B.det * d a₀ (ρ g i j) = _ * algebraMap A R (ρ g i j)
    simp only [hd a ha, hd a₀ h₀, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    ring) hx (lifts (d a) (d a₀) hx) hc he₀
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one] at r
  rw [this he, Units.val_mul, mul_right_comm, Units.eq_mul_inv_iff_mul_eq, IsUnit.unit_spec, IsUnit.unit_spec]
  linear_combination algebraMap A R v * r

theorem core' [IsLocalRing R] {ζ : A} (hζ : Ideal.span {ζ} = ρ.selmerDetIdeal A S.set (S.set \ E.P)) {b c s s' e} (hb : IsArrow A S (ρ.base R) b s false)
    (hc : IsArrow A S (ρ.base R).dual c s' true) (he : IsCorner A S b c e) (ub : ∃ g i, ρ g = 1 ∧ IsUnit (b g i))
    (uc : ∃ g i, ρ g = 1 ∧ IsUnit (c g⁻¹ i)) (d : S.H → A → R) (der : ∀ a ∈ S.U, d a ∈ Der (algebraMap A R) ∅)
    (hd : ∀ a ∈ S.U, ∀ g i j, d a (ρ g i j) = (S.kummerClass a g).val * algebraMap A R (ρ g i j)) (ud : ∃ a ∈ S.U, IsUnit (d a ζ)) :
    algebraMap A R ζ = 0 ∧ ∃ w : Rˣ, ∀ a ∈ S.U, triple S b c s s' e a = w * d a ζ := by
  choose! δ k using show ∀ a ∈ S.U, ∃ δ : Derivation ℤ A R, d a = δ from fun a ha => ⟨Univ.toDer (der a ha), rfl⟩
  exact (core hρ hF hS hζ hb hc he ub uc δ (fun a ha => k a ha ▸ hd a ha) (let ⟨a, ha, h⟩ := ud; ⟨a, ha, k a ha ▸ h⟩)).imp_right
    (.imp fun w h a ha => k a ha ▸ h a ha)

end ArtinAllFields.EisensteinLadder.FlagFilling.LinkContinuity
