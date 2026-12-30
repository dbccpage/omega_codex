import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.Basic
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Law.Adjugate
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing SelmerMatrixPencil Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {Λ D ι : Type} [CommRing Λ] [CommRing D]
  [Fintype ι] [DecidableEq ι] {𝓔 : Eis Λ S.U₀} {m : ℕ}

theorem SelmerMatrixPencil.range_iff {k : Type} [Field k] (B : Matrix ι ι k) (v : ι → k) : (∃ x, v = B *ᵥ x) ↔ ∀ y, y ᵥ* B = 0 → y ⬝ᵥ v = 0 := by
  refine ⟨fun ⟨x, h⟩ y hy => by rw [h, dotProduct_mulVec, hy, zero_dotProduct], fun h => ?_⟩
  suffices v ∈ LinearMap.range B.mulVecLin from this.imp fun _ => Eq.symm
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l hl => ?_
  obtain ⟨y, rfl⟩ := (dotProductEquiv k ι).surjective l
  exact h y (dotProduct_eq_zero _ fun x => (dotProduct_mulVec ..).symm.trans ((Submodule.mem_dualAnnihilator _).1 hl _ ⟨x, rfl⟩))

theorem SelmerMatrixPencil.exists_dL_notMem_of_good_ideal {𝔤 : Ideal Λ} (h : 𝓔.Good 𝔤) : ∃ a, 𝓔.dL a ∉ 𝔤 := by
  by_contra! H
  obtain ⟨a, b, h⟩ := h.indep
  exact h (sub_mem (𝔤.mul_mem_right _ (H a)) (𝔤.mul_mem_right _ (H b)))

namespace Pencil
variable (Pn : Pencil 𝓔 m)

structure Model (B B' : Matrix ι ι Λ) (P : S.U₀ → Matrix ι ι Λ) : Prop where
  det₂ : Associated B.det 𝓔.L
  det₁ : Associated (B + 𝓔.q • B').det 𝓔.L₁
  triple : ∀ {D : Type} [CommRing D] {ψ : Λ →+* D} {γ}, Pn.IsTriple ψ γ ↔ (∃ a, IsUnit (γ a)) ∧
    ∃ x y, B.map ψ *ᵥ x = 0 ∧ y ᵥ* (B + 𝓔.q • B').map ψ = 0 ∧ ∀ a, γ a = y ⬝ᵥ (P a).map ψ *ᵥ x
  lifts : ∀ {k : Type} [Field k] (z : Λ →+* k), (p : k) = 0 → ∀ {σ : Type} [Fintype σ] (r : σ → k) (a : σ → S.U₀) x, B.map z *ᵥ x = 0 →
    ((∀ y, y ᵥ* B.map z = 0 → ∑ i, r i * y ⬝ᵥ (B.map (𝓔.der (a i))).map z *ᵥ x = 0) ↔
      ∀ y, y ᵥ* B.map z = 0 → ∑ i, r i * y ⬝ᵥ (P (a i)).map z *ᵥ x = 0)

section
variable {B B' : Matrix ι ι (Iwasawa Pn.A S.LevelClassGroup)} {v v' : Place p × Place p → Matrix (Fin m) ι (Iwasawa Pn.A S.LevelClassGroup)}
  (h₂ : Presents (Pn.M.H1 (Iwasawa Pn.A S.LevelClassGroup) S.set (S.set \ E.P)) B v)
  (h₁ : Presents (Pn.M₁.H1 (Iwasawa Pn.A S.LevelClassGroup) S.set (S.set \ E.P)) (B + F.q • B') v')
include h₂ h₁

theorem model {u s u' s'} (a₂ : ArrowsBy S Pn.M false B u s) (a₁ : ArrowsBy S Pn.M.dual true (B + F.q • B')ᵀ u' s')
    {P : S.H → Matrix ι ι (Iwasawa Pn.A S.LevelClassGroup)}
    (hP : ∀ (R : Type) [CommRing R] [Algebra (Iwasawa Pn.A S.LevelClassGroup) R] (x y : ι → R) e, mvec B x = 0 → mvec (B + F.q • B')ᵀ y = 0 →
      IsCorner (Iwasawa Pn.A S.LevelClassGroup) S (fun g => mvec (u g) x) (fun g => mvec (u' g) y) e → ∀ a ∈ S.U,
      triple S (fun g => mvec (u g) x) (fun g => mvec (u' g) y) (fun v => mvec (s v) x) (fun v => mvec (s' v) y) e a = y ⬝ᵥ mvec (P a) x) :
    Pn.Model (B.map Pn.f) (B'.map Pn.f) fun a => (P a).map Pn.f := by
  have corner := fun (R : Type) [CommRing R] [Algebra (Iwasawa Pn.A S.LevelClassGroup) R] x y hx hy =>
    IsArrow.exists_corner (Pn.isRep.base R) ((a₂ R).1 x hx) ((a₁ R).1 y hy) Pn.f1 Pn.l1
  have any : ∀ (R : Type) [CommRing R] [Algebra (Iwasawa Pn.A S.LevelClassGroup) R] (x : ι → R) (x₀ : Fin m → R) (b : F.G → Fin m → R)
      (t : F.Prime → Fin m → R) c t' e, mvec B x = 0 →
      (∀ g, b g = mvec (u g) x + (Pn.M.base R g *ᵥ x₀ - x₀)) → (∀ v ∈ S.primes, up v = false → t v = mvec (s v) x + x₀) →
      IsArrow (Iwasawa Pn.A S.LevelClassGroup) S (Pn.M.base R).dual c t' true → IsCorner (Iwasawa Pn.A S.LevelClassGroup) S b c e →
      ∃ y, mvec (B + F.q • B')ᵀ y = 0 ∧ ∀ a : S.U₀, triple S b c t t' e a = y ⬝ᵥ mvec (P a) x := by
    intro R _ _ x x₀ b t c t' e hx hb ht hc he
    obtain ⟨⟨y, y₀⟩, ⟨hy, hc, ht'⟩, -⟩ := (a₁ R).2 c t' hc
    obtain rfl := funext hb
    obtain rfl := funext hc
    obtain ⟨e₀, h₀⟩ := corner R x y hx hy
    refine ⟨y, hy, fun a => (triple_congr (Pn.isRep.base R) ((a₂ R).1 x hx) ((a₁ R).1 y hy) h₀ x₀ y₀ (fun v hv => ?_) he a.2.1).trans
      (hP R x y e₀ hx hy h₀ a a.2.1)⟩
    split_ifs with h
    exacts [ht' v hv h, ht v hv (by simpa using h)]
  refine ⟨Pn.det₂ h₂, by rw [Pn.map_add_smul]; exact Pn.det₁ h₁, fun {D} _ ψ γ => and_congr_right fun _ => ?_,
    fun {k} _ z hp σ _ r a x hx => ?_⟩
  · let := (ψ.comp Pn.f).toAlgebra
    have null : ∀ y : ι → D, y ᵥ* (B.map Pn.f + 𝓔.q • B'.map Pn.f).map ψ = mvec (B + F.q • B')ᵀ y := fun y => by
      rw [Pn.map_add_smul, ← mulVec_transpose]; rfl
    simp only [null]
    constructor
    · rintro ⟨b, c, t, t', e, hb, hc, he, h⟩
      obtain ⟨⟨x, x₀⟩, ⟨hx, hb, ht⟩, -⟩ := (a₂ D).2 b t hb
      obtain ⟨y, hy, e⟩ := any D x x₀ b t c t' e hx hb ht hc he
      exact ⟨x, y, hx, hy, fun a => (h a).trans (e a)⟩
    · rintro ⟨x, y, hx, hy, h⟩
      obtain ⟨e, he⟩ := corner D x y hx hy
      exact ⟨_, _, _, _, e, (a₂ D).1 x hx, (a₁ D).1 y hy, he, fun a => (h a).trans (hP D x y e hx hy he a a.2.1).symm⟩
  let := (z.comp Pn.f).toAlgebra
  have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  have null : ∀ y : ι → k, y ᵥ* (B.map Pn.f).map z = mvec (B + F.q • B')ᵀ y := fun y => by
    rw [← ContinuationLaws.map_twist (S := 𝓔) (B' := B'.map Pn.f) (by rw [map_natCast, Pn.p_eq, hp]), Pn.map_add_smul, ← mulVec_transpose]; rfl
  have tw := fun i => Pn.isTw_eis (a i) z hp
  have L := lifts_iff_triple Pn.isRep Pn.f1 Pn.l1 a₂ r (fun i => a i) (fun i => (a i).2.1)
    (d := ∑ i, r i • fun x => z (𝓔.der (a i) (Pn.f x))) (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (tw i).der)
    (fun g => Matrix.ext fun j l => by
      simp only [map_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc,
        fun i => Pn.tw_M (tw i)]; rfl) (x := x) hx
  have e : B.map (∑ i, r i • fun x => z (𝓔.der (a i) (Pn.f x))) = ∑ i, r i • ((B.map Pn.f).map (𝓔.der (a i))).map z := by
    ext; simp [Matrix.sum_apply]
  refine Iff.trans ?_ (((range_iff ((B.map Pn.f).map z) _).symm.trans L).trans ⟨fun h y hy => ?_, fun h c t' e hc he => ?_⟩)
  · simp only [e, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
  · rw [null] at hy
    obtain ⟨e, he⟩ := corner k x y hx hy
    have := h _ _ e ((a₁ k).1 y hy) he
    simp only [fun a : S.U₀ => hP k x y e hx hy he a a.2.1] at this
    exact this
  · obtain ⟨y, hy, e⟩ := any k x 0 _ (fun v => mvec (s v) x) c t' e hx (by simp) (by simp) hc he
    simp only [e]
    exact h y ((null y).trans hy)

theorem exists_model : ∃ P, Pn.Model (B.map Pn.f) (B'.map Pn.f) P := by
  obtain ⟨u, s, a₂⟩ := exists_arrowsBy Pn.isRep h₂
  obtain ⟨u', s', a₁⟩ := exists_arrowsBy_dual Pn.isRep Pn.M₁_eq_smul h₁
  obtain ⟨P, hP⟩ := exists_tripleMatrix Pn.isRep Pn.f1 Pn.l1 a₂ a₁
  exact ⟨_, Pn.model h₂ h₁ a₂ a₁ hP⟩

end

theorem exists_some_model : ∃ (k : ℕ) (B B' : Matrix (Fin k) (Fin k) Λ) (P : _), Pn.Model B B' P :=
  let ⟨k, _, _, h⟩ := Pn.exists_matrix; ⟨k, _, _, Pn.exists_model h (Pn.presents₁ h)⟩

namespace Model
variable {Pn} {B B' : Matrix ι ι Λ} {P : S.U₀ → Matrix ι ι Λ} {ψ : Λ →+* D} {𝔭 : Ideal Λ} {a₀ : S.U₀} {γ γ' : S.U₀ → D}

theorem null_adj {L : Λ} (h : Associated B.det L) (hL : ψ L = 0) (i j : ι) :
    B.map ψ *ᵥ (fun k => ψ (B.adjugate k j)) = 0 ∧ (fun k => ψ (B.adjugate i k)) ᵥ* B.map ψ = 0 := by
  have : ψ B.det = 0 := (h.map ψ).eq_zero_iff.2 hL
  constructor <;> ext l
  · simpa [mul_apply, mulVec, dotProduct, this] using congrArg ψ (congrFun₂ B.mul_adjugate l j)
  · simpa [mul_apply, vecMul, dotProduct, this] using congrArg ψ (congrFun₂ B.adjugate_mul i l)

variable (M : Pn.Model B B' P)
include M

theorem trace_der_mul_adjugate_eq_unit_mul_dL (hL : ψ 𝓔.L = 0) : ∃ c, IsUnit c ∧ ∀ a, ψ (trace (B.map (𝓔.der a) * B.adjugate)) = c * ψ (𝓔.dL a) := by
  obtain ⟨c, hc⟩ := M.det₂.symm
  exact ⟨_, c.isUnit.map ψ, fun a => by rw [trace_mul_comm, ← ConeAux.der_det, ← hc]; simp [hL, Eis.dL]⟩

theorem exists_adj (hL : 𝓔.L ∈ 𝔭) (h₀ : 𝓔.dL a₀ ∉ 𝔭) : ∃ i j, B.adjugate i j ∉ 𝔭 := by
  simp only [← Ideal.Quotient.eq_zero_iff_mem] at *
  obtain ⟨c, u, h⟩ := M.trace_der_mul_adjugate_eq_unit_mul_dL hL
  by_contra! H
  exact h₀ (u.mul_right_eq_zero.1 (by rw [← h]; simp [trace, mul_apply, H]))

theorem at_prime [𝔭.IsPrime] (hp : (p : Λ) ∈ 𝔭) (hL : 𝓔.L ∈ 𝔭) (h₀ : 𝓔.dL a₀ ∉ 𝔭) :
    trace (P a₀ * B.adjugate) ∉ 𝔭 ∧ ∀ a, 𝓔.dL a₀ * trace (P a * B.adjugate) - 𝓔.dL a * trace (P a₀ * B.adjugate) ∈ 𝔭 := by
  obtain ⟨i, j, ne⟩ := M.exists_adj hL h₀
  obtain ⟨k, _, z, hz⟩ : ∃ (k : Type) (_ : Field k) (z : Λ →+* k), ∀ x, x ∈ 𝔭 ↔ z x = 0 :=
    ⟨𝔭.ResidueField, inferInstance, algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero.symm⟩
  simp only [hz, map_natCast] at hp hL h₀ ne ⊢
  obtain ⟨hx, hy⟩ := null_adj M.det₂ hL i j
  have red : ∀ (r : Fin 2 → k) (Q : Fin 2 → Matrix ι ι Λ),
      (∀ y, y ᵥ* B.map z = 0 → ∑ l, r l * y ⬝ᵥ (Q l).map z *ᵥ (fun k => z (B.adjugate k j)) = 0) ↔
        ∑ l, r l * z (trace (Q l * B.adjugate)) = 0 := fun r Q => by
    have e : ∀ y, y ᵥ* B.map z = 0 → ∑ l, r l * y ⬝ᵥ (Q l).map z *ᵥ (fun k => z (B.adjugate k j)) =
        y j * ∑ l, r l * z (trace (Q l * B.adjugate)) := fun y hy => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => mul_left_cancel₀ ne (by linear_combination r l * ContinuationLaws.adj_form hx hy (Q l) i j)
    exact ⟨fun h => (mul_eq_zero.1 ((e _ hy).symm.trans (h _ hy))).resolve_left ne, fun h y hy => by rw [e y hy, h, mul_zero]⟩
  obtain ⟨c, u, hc⟩ := M.trace_der_mul_adjugate_eq_unit_mul_dL hL
  have key := fun r s a => (red _ _).symm.trans ((M.lifts z hp ![r, s] ![a, a₀] _ hx).trans (red _ _))
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, hc] at key
  refine ⟨fun h => mul_ne_zero u.ne_zero h₀ (by linear_combination (key 0 1 a₀).2 (by linear_combination h)), fun a => ?_⟩
  rw [map_sub, map_mul, map_mul]
  linear_combination (key (z (𝓔.dL a₀)) (-z (𝓔.dL a)) a).1 (by ring)

theorem memAt [𝔭.IsPrime] (hp : (p : Λ) ∈ 𝔭) (hL : 𝓔.L ∈ 𝔭) (h₀ : 𝓔.dL a₀ ∉ 𝔭) (a) :
    MemAt 𝔭 (ideal ![(p : Λ), 𝓔.L]) (𝓔.dL a₀ * trace (P a * B.adjugate) - 𝓔.dL a * trace (P a₀ * B.adjugate)) := by
  have ind : ConeAux.Ind 𝓔.der 𝔭 ![𝓔.L] := ⟨by simpa, fun c h => by
    simpa [Ideal.Quotient.eq_zero_iff_mem, show 𝓔.der a₀ 𝓔.L ∉ 𝔭 from h₀] using h a₀⟩
  have pr := ConeAux.coordAt_prime (ind.coordAt (coordAt_of_isCoord Pn.smooth hp))
  have mem := fun i => ConeAux.le_loc (𝔶 := 𝔭) (ConeAux.mem_ideal ![(p : Λ), 𝓔.L] i)
  exact ConeAux.mem_loc.1 ((M.at_prime (mem 0) (mem 1) fun h => h₀ (ConeAux.loc_le_self pr h)).2 a)

theorem map_L (h : Pn.IsTriple ψ γ) : ψ 𝓔.L = 0 := by
  obtain ⟨⟨a, u⟩, x, y, hx, -, e⟩ := M.triple.1 h
  have := congrArg ((B.map ψ).adjugate *ᵥ ·) hx
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
  refine (M.det₂.map ψ).eq_zero_iff.1 (u.mul_left_eq_zero.1 ?_)
  rw [e, ψ.map_det, ← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul, RingHom.mapMatrix_apply, this]; simp

theorem map (h : Pn.IsTriple ψ γ) {D' : Type} [CommRing D'] (g : D →+* D') : Pn.IsTriple (g.comp ψ) (g ∘ γ) := by
  obtain ⟨⟨a, u⟩, x, y, hx, hy, e⟩ := M.triple.1 h
  refine M.triple.2 ⟨⟨a, u.map g⟩, g ∘ x, g ∘ y, funext fun i => ?_, funext fun i => ?_, fun a => by simp [e, mulVec, dotProduct]⟩
  · exact (g.map_mulVec (B.map ψ) x i).symm.trans (by rw [hx]; exact g.map_zero)
  · exact (g.map_vecMul ((B + 𝓔.q • B').map ψ) y i).symm.trans (by rw [hy]; exact g.map_zero)

variable [IsLocalRing D] (hp : (p : Λ) ∈ (maximalIdeal D).comap ψ) (h₀ : 𝓔.dL a₀ ∉ (maximalIdeal D).comap ψ)
include hp h₀

theorem exists_pivot (hL : ψ 𝓔.L = 0) : ∃ i j, IsUnit (ψ (B.adjugate i j)) ∧ IsUnit (ψ ((B + 𝓔.q • B').adjugate i j)) := by
  obtain ⟨i, j, h⟩ := M.exists_adj (by simp [hL]) h₀
  refine ⟨i, j, not_not.1 h, isUnit_of_map_unit (residue D) _ ?_⟩
  rw [← RingHom.comp_apply, ← ContinuationLaws.adj_map, ContinuationLaws.map_twist (by rw [Pn.p_eq]; exact (residue_eq_zero_iff _).2 hp), ContinuationLaws.adj_map]
  exact (not_not.1 h).map (residue D)

theorem exists_triple (hL : ψ 𝓔.L = 0) (hL₁ : ψ 𝓔.L₁ = 0) : ∃ γ, Pn.IsTriple ψ γ := by
  obtain ⟨i, j, u, u₁⟩ := M.exists_pivot hp h₀ hL
  have hx := (null_adj M.det₂ hL i j).1
  have hy := (null_adj M.det₁ hL₁ i j).2
  refine ⟨_, M.triple.2 ⟨⟨a₀, not_not.1 fun h => ?_⟩, _, _, hx, hy, fun _ => rfl⟩⟩
  have := (maximalIdeal D).mem_of_dvd (ContinuationLaws.adj_form_mod hx hy (P a₀) i j) (by rw [Pn.p_eq, ← map_natCast ψ]; exact hp)
  exact (Submodule.sub_mem_iff_right _ ((maximalIdeal D).mul_mem_left _ h)).1 this
    ((u.mul u₁).mul (not_not.1 (M.at_prime hp (by simp [hL]) h₀).1))

theorem unique (h : Pn.IsTriple ψ γ) (h' : Pn.IsTriple ψ γ') : ∃ c : Dˣ, ∀ a, γ' a = c * γ a := by
  obtain ⟨i, j, ⟨u, hu⟩, u₁, hu₁⟩ := M.exists_pivot hp h₀ (M.map_L h)
  have key : ∀ γ, Pn.IsTriple ψ γ → ∃ c : Dˣ, ∀ a,
      γ a = c * (fun k => ψ ((B + 𝓔.q • B').adjugate i k)) ⬝ᵥ (P a).map ψ *ᵥ fun k => ψ (B.adjugate k j) := fun γ h => by
    obtain ⟨⟨a, ua⟩, x, y, hx, hy, e⟩ := M.triple.1 h
    obtain ⟨s, rfl⟩ : ∃ s : D, x = s • fun k => ψ (B.adjugate k j) := ⟨u⁻¹ * x i, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq, hu, ContinuationLaws.adj_right hx, mul_comm]⟩
    obtain ⟨t, rfl⟩ : ∃ t : D, y = t • fun k => ψ ((B + 𝓔.q • B').adjugate i k) := ⟨u₁⁻¹ * y j, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq, hu₁, ContinuationLaws.adj_left hy, mul_comm]⟩
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc] at e
    rw [e] at ua
    exact ⟨(isUnit_of_mul_isUnit_left ua).unit, e⟩
  obtain ⟨c, e⟩ := key γ h
  obtain ⟨c', e'⟩ := key γ' h'
  exact ⟨c' * c⁻¹, fun a => by rw [e, e', Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]⟩

theorem mod_p (h : Pn.IsTriple ψ γ) : ∃ c : Dˣ, ∀ a, (p : D) ∣ γ a - c * ψ (𝓔.dL a) := by
  have hL := M.map_L h
  obtain ⟨i, j, u, -⟩ := M.exists_pivot hp h₀ hL
  obtain ⟨⟨a₁, u₁⟩, x, y, hx, hy, e⟩ := M.triple.1 h
  have u₀ : IsUnit (ψ (𝓔.dL a₀)) := not_not.1 h₀
  obtain ⟨c, hc⟩ := (u.mul u₀).dvd (a := x i * y j * ψ (trace (P a₀ * B.adjugate)))
  have key : ∀ a, (p : D) ∣ γ a - c * ψ (𝓔.dL a) := fun a => by
    obtain ⟨s, hs, mem⟩ := M.memAt hp (by simp [hL]) h₀ a
    have le : ideal ![(p : Λ), 𝓔.L] ≤ (Ideal.span {(p : D)}).comap ψ := ConeAux.ideal_le.2 (by simp [hL])
    have d := Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 (le mem))
    rw [map_mul, IsUnit.dvd_mul_left (not_not.1 hs), map_sub, map_mul, map_mul] at d
    obtain ⟨r, hr⟩ := d
    obtain ⟨t, ht⟩ := ContinuationLaws.adj_form_mod hx hy (P a) i j
    rw [← e, Pn.p_eq] at ht
    exact (u.mul u₀).dvd_mul_left.1 ⟨ψ (𝓔.dL a₀) * t + x i * y j * r, by
      linear_combination ψ (𝓔.dL a₀) * ht + x i * y j * hr + ψ (𝓔.dL a) * hc⟩
  have uc : IsUnit c := not_not.1 fun h => (Submodule.sub_mem_iff_left _ ((maximalIdeal D).mul_mem_right _ h)).1
    ((maximalIdeal D).mem_of_dvd (key a₁) (by rw [← map_natCast ψ]; exact hp)) u₁
  exact ⟨uc.unit, key⟩

end Model
end Pencil
end ArtinAllFields.EisensteinContinuation₃
