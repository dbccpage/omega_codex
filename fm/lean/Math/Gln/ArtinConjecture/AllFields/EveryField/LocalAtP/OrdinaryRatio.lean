import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Statement
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ProductRatio
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
open scoped TensorProduct Polynomial
variable {𝔜 : Chain O A} {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} {B B' : Type} [CommRing B] [Algebra O B] [CommRing B'] [Algebra O B'] {α : E.Λ}

namespace NearRatio
scoped instance : Algebra O E.pt := E.algO E.pt
scoped instance : IsScalarTower O E.Λ E.pt := .of_algebraMap_eq' rfl
variable (q : TamePrime D.K)

theorem map_subSolutionHom {c k} (h : c + k ≤ n) : (uP O D Empty k).map (subSolutionHom O D n c k) = (uP O D Empty n).sub c k := by
  rw [subSolutionHom, Pl.map_hom]
  have m := Pl.uP_mem' (O := O) (D := D) (J := Empty) (n := n)
  generalize uP O D Empty n = P at m
  rintro (a | a | ⟨g, i, j⟩)
  · exact Summands₂.sub_mem (P := P.toSol) (fun a => m (.inl a)) h a
  · exact a.elim
  · rw [Pl.co, ← Summands₂.submatrix_block_one h]; exact m (.inr (.inr (g, sh c i, sh c j)))

def tQ (f : 𝕋 O D.K n →ₐ[O] B) : B[X] := ((uT O D.K n).map f).Q q
abbrev hQ (h : NormalisedHeckeRing 𝔜 S n →ₐ[O] B) : B[X] := tQ q (h.comp (Algebra.algHom O (𝕋 O D.K n) _))
abbrev xQ (x : PlainUniversalRingEmpty O D n →ₐ[O] B) : B[X] := tQ q (x.comp (plainDataHom O D n))

theorem map_tQ_eq {f : 𝕋 O D.K n →ₐ[O] B} {f' : 𝕋 O D.K n →ₐ[O] B'} (g : B →+* B') (e : ∀ a, g (f a) = f' a) : (tQ q f).map g = tQ q f' := by
  rw [tQ, ← Summands₂.Q_map, tQ, show ⇑f' = g ∘ f from (funext e).symm]; rfl

theorem xQ_eq_map_dat_Q (x : PlainUniversalRingEmpty O D n →ₐ[O] B) : xQ q x = ((uP O D Empty n).map x).dat.Q q := by
  have : (uT O D.K n).map (plainDataHom O D n) = (uP O D Empty n).dat := Dat.map_hom (Rep.dat_mem fun a => Pl.uP_mem' (O := O) (D := D) (J := Empty) (n := n) (.inl a))
  exact congrArg (Dat.Q · q) ((congrArg (Dat.map x) this).trans (Sol.dat_map _ x.toRingHom).symm)

theorem above_eq {h : NormalisedHeckeRing 𝔜 S n →ₐ[O] B} {x} (a : Above h x) : h.comp (Algebra.algHom O (𝕋 O D.K n) _) = x.comp (plainDataHom O D n) := by
  ext s
  obtain ⟨u, v, r, e, m⟩ := a.2 (algebraMap _ _ s)
  have := RingHom.mem_ker.1 (a.1 (Ideal.mem_comap.2 (m s 1 (one_smul _ _))))
  rw [map_one, one_mul, map_sub, sub_eq_zero, map_mul, mul_comm] at this
  exact r.left (e.trans this)

theorem above_Q {h : NormalisedHeckeRing 𝔜 S n →ₐ[O] B} {x} (a : Above h x) : hQ q h = xQ q x := by rw [hQ, above_eq a]

theorem above_pt {h : Tay E (NormalisedHeckeRing 𝔜 S n) R} {x : Tay E _ R} (a : Above h.f x.f) :
    h.pt.comp (Algebra.algHom O (𝕋 O D.K n) _) = x.pt.comp (plainDataHom O D n) := AlgHom.ext fun s => FaithfulSMul.algebraMap_injective _ E.κ <|
  (h.res _).symm.trans ((congrArg R.r (DFunLike.congr_fun (above_eq a) s)).trans (x.res _))

theorem loc_comp [IsCNL O] {σ σ' : Type} {f : Ser O σ →ₐ[O] B} (l : IsLocalHom f) (g : Ser O σ' →ₐ[O] Ser O σ) : IsLocalHom (f.comp g) :=
  ⟨fun a u => (Ser.isLocalHom_ser g).1 _ (l.1 (g a) u)⟩

theorem map_comp_toK (x : PlainUniversalRingEmpty O D n →ₐ[O] B) : (uP O D Empty n).map (x.comp (toK O D Empty n)) = (uP O D Empty n).toK.map x :=
  congrArg (Pl.map x) (Pl.map_hom (O := O) (Pl.plain_mem (fun a => Pl.uP_mem' (O := O) (D := D) (J := Empty) (n := n) (.inl a)) (·.elim)) : _ = (uP O D Empty n).toK)

theorem xQ_comp_toK (x : PlainUniversalRingEmpty O D n →ₐ[O] B) : xQ q (x.comp (toK O D Empty n)) = xQ q x := by rw [xQ_eq_map_dat_Q, xQ_eq_map_dat_Q, map_comp_toK]; rfl

theorem toK_comp_subSolutionHom {c k} (le : c + k ≤ n) : (toK O D Empty n).comp (subSolutionHom O D n c k) = (subSolutionHom O D n c k).comp (toK O D Empty k) := by
  have e : (uP O D Empty k).map (subSolutionHom O D n c k).toRingHom = (uP O D Empty n).sub c k := map_subSolutionHom le
  have t : (uP O D Empty n).map (toK O D Empty n).toRingHom = (uP O D Empty n).toK := map_comp_toK (.id O _)
  have a : (uP O D Empty k).map ((toK O D Empty n).comp (subSolutionHom O D n c k)) = (uP O D Empty n).toK.sub c k := by
    rw [← t, ← Pl.sub_map _ ⟨(Ser.isLocalHom_ser (toK O D Empty n)).1⟩, ← e]; rfl
  have b : (uP O D Empty k).map ((subSolutionHom O D n c k).comp (toK O D Empty k)) = ((uP O D Empty n).sub c k).toK := by
    rw [map_comp_toK, ← e]; exact Pl.plain_map (subSolutionHom O D n c k).toRingHom _ _
  rw [← Pl.hom_map ((toK O D Empty n).comp _), ← Pl.hom_map ((subSolutionHom O D n c k).comp _), a, b]
  generalize uP O D Empty n = P
  have z (y) : submatrixElement c k P.t ⟨y, 0⟩ = ⟨y.submatrix (sh c) (sh c), 0⟩ := by simp [submatrixElement, blockParameter₂, Pi.zero_def]
  have r : (P.toK.sub c k).r = (P.sub c k).toK.r := by
    funext g
    simp only [Pl.sub, plain, Pl.push, Function.comp, id]
    split_ifs
    exacts [rfl, Summands₂.submatrix_block_one le]
  refine congrArg _ (Pl.ext rfl rfl rfl ?_ ?_ rfl ?_ rfl ?_)
  exacts [funext₂ fun _ _ => z _, funext fun _ => z _, funext fun _ => z _, r]

theorem small_root {f : 𝕋 O D.K n →ₐ[O] E.Λ} (l : IsLocalHom f) (r : (tQ q f).IsRoot α) : α ∈ maximalIdeal _ := by
  have e : (tQ q f).map (residue _) = .X ^ (n + 1) := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow, tQ, Dat.Q, Polynomial.coeff_add, map_add, Polynomial.coeff_X_pow]
    have z (j) : residue _ (f ((uT O D.K n).a q j)) = 0 := (residue_eq_zero_iff _).2 fun u => Ser.X_mem (O := O) (TCo.a q j) (l.1 _ u)
    simp [poly, apply_ite (residue E.Λ), Polynomial.coeff_monomial, z]
  simpa [e] using r.map (f := residue _)

theorem xQ_comp_subP (x : PlainUniversalRingEmpty O D n →ₐ[O] B) {c k} (le : c + k ≤ n) :
    xQ q (x.comp (subSolutionHom O D n c k)) = (((uP O D Empty n).map x).toSol.sub c k).dat.Q q := by
  have e := map_subSolutionHom (O := O) (D := D) le
  have t := (congrArg (fun P => (P.map x).t) e).trans (Summands₂.map_blockParameter x.toRingHom _)
  rw [xQ_eq_map_dat_Q, Summands₂.Q_dat, Summands₂.Q_dat]
  exact congrArg₂ (fun t y => (toMat t y - 1).charpoly) t (congrArg (fun P => ((P.map x).x (frob q.1)).y) e)

theorem xQ_eq_mul_of_edge_eq_zero (c : Cut n) (x : PlainUniversalRingEmpty O D n →ₐ[O] B) (t : ∀ j : Fin n, j.1 = c.edge → x ((uP O D Empty n).t j) = 0) :
    xQ q x = xQ q (x.comp (subSolutionHom O D n c.c c.k)) * xQ q (x.comp (subSolutionHom O D n c.c' c.k')) := by
  have := c.sum
  rw [xQ_comp_subP q x (by unfold Cut.c; cases c.first <;> simp <;> omega), xQ_comp_subP q x (by unfold Cut.c'; cases c.first <;> simp <;> omega),
    xQ_eq_map_dat_Q, ← sub_eq_zero]
  ext i
  exact Summands₂.eqn_zero (C := c) (P := ((uP O D Empty n).map x).toSol) (w := 0) t (.Q q i)

theorem t_mem {ζ : OrdinaryEigenvalueData 𝔜} (pr : ζ.IsProd S) (lt : n < 3 * D.N) {e} {j : Fin n} (h : j.1 = e) :
    (uP O D Empty n).t j ∈ (Cond.locus { zero := {e} } (𝔜.pt 0 n) S).comap (plainToLadder O D n) := by
  have : plainToLadder O D n ((uP O D Empty n).t j) = (uS O D.K n).t j :=
    congrArg (·.t j) (Pl.map_hom (O := O) (Pl.plain_mem (P := uS O D.K n) (l := Empty.elim) (fun a => by
      rw [uS, Rep.sol_co_of]; exact Ser.X_mem _) (·.elim)))
  rw [Ideal.mem_comap, this]
  exact h ▸ pr.t_mem n lt j

def Thin (Q : E.Λ[X]) (α : E.Λ) : Prop := Q.IsRoot (α - 1) → Q.derivative.eval (α - 1) ≠ 0

theorem thin_mul {Q Q' : E.Λ[X]} (h : ¬ Q'.IsRoot (α - 1)) : ((Q * Q').IsRoot (α - 1) ↔ Q.IsRoot (α - 1)) ∧ (Thin (Q * Q') α ↔ Thin Q α) := by
  rw [Polynomial.IsRoot.def] at h
  simp +contextual [Thin, h]

variable {q} in
theorem simple {U : Type} [CommRing U] [Algebra O U] (y : Tay E U R) {g : 𝕋 O D.K n →ₐ[O] U} (s : α - 1 ∈ maximalIdeal _)
    (r : (tQ q (y.pt.comp g)).IsRoot (α - 1)) (t : Thin (tQ q (y.pt.comp g)) α) : Simple (tQ q (y.f.comp g)) α := by
  have e : (tQ q (y.f.comp g)).map R.r.toRingHom = (tQ q (y.pt.comp g)).map (algebraMap _ E.κ) := by
    rw [← map_tQ_eq q (f := g) y.f.toRingHom fun _ => rfl, ← map_tQ_eq q (f := g) (f' := y.pt.comp g) y.pt.toRingHom fun _ => rfl,
      Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Polynomial.map · _) (RingHom.ext y.res)
  have k {P : R[X]} {P₀ : E.Λ[X]} (e : P.map R.r.toRingHom = P₀.map (algebraMap _ E.κ)) :
      R.r (P.eval (algebraMap _ R α - 1)) = algebraMap _ _ (P₀.eval (α - 1)) := by
    rw [← Polynomial.eval_map_apply (algebraMap E.Λ E.κ), ← e]
    exact (Polynomial.eval_map_apply R.r.toRingHom _).symm.trans (by simp [Lat.r_const])
  refine ⟨s, by rw [k e, r.eq_zero, map_zero], ?_⟩
  rw [k (P₀ := (tQ q (y.pt.comp g)).derivative) (by simp only [← Polynomial.derivative_map, e])]
  simpa using t r

theorem cancel {a b a' b' w : B} (e : a' = a * w) (e' : b' = b * w) (u : IsUnit w) : a' * Ring.inverse b' = a * Ring.inverse b := by
  rw [e, e', Ring.mul_inverse_rev, mul_assoc, Ring.mul_inverse_cancel_left _ _ u]

def lin (α : E.Λ) : E.pt[X] := .X - .C (algebraMap _ E.pt α - 1)
theorem simple_lin (s : α - 1 ∈ maximalIdeal _) : Simple (lin α) α :=
  ⟨s, by simp only [lin, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; exact sub_self _, by simp [lin]⟩

variable {ζ : OrdinaryEigenvalueData 𝔜} (τ : Line ζ.toKind S) {χ : τ.T.LevelClassGroup →* Oˣ}

theorem twist_dvd (sm : Line.IsSmall χ) {Q Q' : R[X]} (s : Simple Q α) (s' : Simple Q' α) (d : Q' ∣ Q) : τ.twist χ Q α = τ.twist χ Q' α :=
  let ⟨a, b, c, e⟩ := (τ.twist_eq_iff sm s' _).1 rfl
  (τ.twist_eq_iff sm s _).2 ⟨a, b, c.dvd d, e⟩

abbrev res {U : Type} [CommRing U] [Algebra O U] (y : Tay E U R) : Tay E U E.pt := y.map (R' := E.pt) R.r
def θ₀ (z : NormalisedHeckeRing 𝔜 S n →ₐ[O] E.Λ) : Meas E.pt τ.T'.LevelClassGroup := fun c => algebraMap E.Λ E.κ (z (ζ.ord S n τ.T' c))
theorem θ₀_eq (h : Tay E (NormalisedHeckeRing 𝔜 S n) R) : θ₀ τ h.pt = (res h).f ∘ ζ.ord S n τ.T' := funext fun _ => (h.res _).symm

variable (χ α) in
def Reg (z : NormalisedHeckeRing 𝔜 S n →ₐ[O] E.Λ) : Prop := Thin (hQ τ.q z) α ∧
  IsUnit (if (hQ τ.q z).IsRoot (α - 1) then τ.der χ (θ₀ τ z) (lin α) α τ.lam else integ (θ₀ τ z) (τ.twist χ (lin α) α))

def Ok (z : NormalisedHeckeRing 𝔜 S n →ₐ[O] E.Λ) : Prop := n < 3 * D.N ∧ D.N ∣ n + 1 ∧ IsLocalHom (z.comp (Algebra.algHom O (𝕋 O D.K n) _))

variable {τ} {h : Tay E (NormalisedHeckeRing 𝔜 S n) R} (sm : Line.IsSmall χ) (s : α - 1 ∈ maximalIdeal _)

theorem face_Q (pr : ζ.IsProd S) (lt : n < 3 * D.N) {c h₁ h₂} (f : OnFace c h h₁ h₂) : hQ q h.f = hQ q h₁.f * hQ q h₂.f ∧ hQ q h.pt = hQ q h₁.pt * hQ q h₂.pt := by
  obtain ⟨B, _, _, _, x, y, k, k₁, k₂, -, -, e, a, a₁, a₂, rfl, rfl, rfl⟩ := f
  have := xQ_eq_mul_of_edge_eq_zero q c x fun j hj => e.ge (t_mem pr lt hj)
  rw [← above_Q q a, ← above_Q q a₁, ← above_Q q a₂] at this
  have m {B' : Type} [CommRing B'] [Algebra O B'] (g : B →ₐ[O] B') {n} (k : NormalisedHeckeRing 𝔜 S n →ₐ[O] B) : hQ q (g.comp k) = (hQ q k).map g.toRingHom :=
    (map_tQ_eq q _ fun _ => rfl).symm
  simp only [Tay.comp_f, Tay.comp_pt, m, this, Polynomial.map_mul, and_self]

include sm s
theorem twist_res (r : (hQ τ.q h.pt).IsRoot (α - 1)) (t : Thin (hQ τ.q h.pt) α) : τ.twist χ (hQ τ.q (res h).f) α = τ.twist χ (lin α) α :=
  twist_dvd τ sm (simple (res h) s r t) (simple_lin s) (Polynomial.dvd_iff_isRoot.2 (simple (res h) s r t).root)

variable (pr : ζ.IsProd S)
include pr
theorem reg_iff (o : Ok h.pt) (r : (hQ τ.q h.pt).IsRoot (α - 1)) (t : Thin (hQ τ.q h.pt) α) :
    Reg α τ χ h.pt ↔ IsUnit (τ.der χ (h.f ∘ ζ.ord S n τ.T') (hQ τ.q h.f) α τ.lam) := by
  rw [← (τ.ratio_map (R' := E.pt) sm (simple h s r t) (pr.meas τ h o.1 o.2.1 o.2.2) R.r).2, Reg, if_pos r, and_iff_right t, θ₀_eq,
    map_tQ_eq τ.q (f' := (res h).f.comp (Algebra.algHom O (𝕋 O D.K n) _)) _ fun _ => rfl, Line.der, Line.der, twist_res sm s r t]
  rfl

set_option maxHeartbeats 400000 in
theorem face {c h₁ h₂} (f : OnFace c h h₁ h₂) (o : Ok h.pt) (o₁ : Ok h₁.pt) (o₂ : Ok h₂.pt) (nr : ¬ (hQ τ.q h₂.pt).IsRoot (α - 1)) :
    (Reg α τ χ h.pt ↔ Reg α τ χ h₁.pt ∧ Reg α τ χ h₂.pt) ∧ (Reg α τ χ h.pt → (hQ τ.q h₁.pt).IsRoot (α - 1) →
      τ.ratio χ (h.f ∘ ζ.ord S n τ.T') (hQ τ.q h.f) α = τ.ratio χ (h₁.f ∘ ζ.ord S _ τ.T') (hQ τ.q h₁.f) α) := by
  obtain ⟨ro, th⟩ := thin_mul (Q := hQ τ.q h₁.pt) nr
  rw [← (face_Q τ.q pr o.1 f).2] at ro th
  constructor
  · have f' : OnFace c (res h) (res h₁) (res h₂) := by
      obtain ⟨B, i, j, l, x, y, k, k₁, k₂, u, v, e, a, a₁, a₂, rfl, rfl, rfl⟩ := f
      exact ⟨B, i, j, l, x, res y, k, k₁, k₂, u, v, e, a, a₁, a₂, rfl, rfl, rfl⟩
    obtain ⟨u, hu, v, d⟩ := pr.face τ c _ _ _ o.1 o₁.2.1 o₂.2.1 f' _ ((τ.twist_eq_iff sm (simple_lin s) _).1 rfl).1
    have t₂ : Thin (hQ τ.q h₂.pt) α := fun r => (nr r).elim
    rw [Reg, Reg, Reg, th, and_iff_right t₂, if_neg nr, and_assoc, θ₀_eq, θ₀_eq, θ₀_eq]
    refine and_congr_right fun t => ?_
    by_cases r : (hQ τ.q h₁.pt).IsRoot (α - 1)
    · have z : integ ((res h₁).f ∘ ζ.ord S _ τ.T') (τ.twist χ (hQ τ.q (res h₁).f) α) = 0 :=
        pr.norm τ (res h₁) o₁.1 o₁.2.1 o₁.2.2 χ α sm (simple (res h₁) s r t)
      rw [twist_res sm s r t] at z
      rw [if_pos r, if_pos (ro.2 r), Line.der, d _ ⟨τ.tame.triv, by simp⟩, z, zero_mul, add_zero, IsUnit.mul_iff, IsUnit.mul_iff, and_iff_right hu]
      rfl
    · rw [if_neg r, if_neg (mt ro.1 r), v, IsUnit.mul_iff, IsUnit.mul_iff, and_iff_right hu]
  · intro g r
    have s₁ := simple h₁ s r (th.1 g.1)
    obtain ⟨u, -, -, d⟩ := pr.face τ c _ _ _ o.1 o₁.2.1 o₂.2.1 f _ ((τ.twist_eq_iff sm s₁ _).1 rfl).1
    have z : integ (h₁.f ∘ ζ.ord S _ τ.T') (τ.twist χ (hQ τ.q h₁.f) α) = 0 := pr.norm τ h₁ o₁.1 o₁.2.1 o₁.2.2 χ α sm s₁
    obtain ⟨w, e⟩ : ∃ w, ∀ ξ : _ →ₜ* Multiplicative ℤ_[p], MC.Tame ζ.X.set ∅ ξ →
        τ.der χ (h.f ∘ ζ.ord S n τ.T') (hQ τ.q h.f) α ξ = τ.der χ (h₁.f ∘ ζ.ord S _ τ.T') (hQ τ.q h₁.f) α ξ * w :=
      ⟨u * integ (h₂.f ∘ ζ.ord S _ τ.T') (τ.twist χ (hQ τ.q h₁.f) α), fun ξ t => by
        rw [Line.der, twist_dvd τ sm (simple h s (ro.2 r) g.1) s₁ ⟨_, (face_Q τ.q pr o.1 f).1⟩, d ξ t, z, zero_mul, add_zero, mul_left_comm]; rfl⟩
    have un := (reg_iff sm s pr o (ro.2 r) g.1).1 g
    have el := e _ ⟨τ.tame.triv, by simp⟩
    rw [el, IsUnit.mul_iff] at un
    exact cancel (e τ.ξ τ.tame') el un.2

omit sm in
theorem exists_ord {I : Type} {χ : I → τ.T.LevelClassGroup →* Oˣ} (sm : ∀ i, Line.IsSmall (χ i)) (ℓ : (I → E.W) →ₗ[E.κ] E.κ) :
    ∃ ρ : OrdRatio E 𝔜 S, ρ.q = τ.q ∧ ρ.α = α ∧ ∀ {n} (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ), n < 3 * D.N → D.N ∣ n + 1 → IsLocalHom z →
      (xQ τ.q z).IsRoot (α - 1) → Thin (xQ τ.q z) α → ∀ {R} (x : Tay E _ R) (h : Tay E (NormalisedHeckeRing 𝔜 S n) R) (g : I → _), x.pt = z → Above h.f x.f →
      (∀ i, τ.Has (χ i) x α (h.f ∘ ζ.ord S n τ.T') (g i)) → ρ.Reg h.pt ∧ ρ.G h = TensorProduct.rid _ _ (ℓ.lTensor R (pack g)) := by
  refine ⟨⟨τ.q, α, fun z => ∀ i, Reg α τ (χ i) z, fun {n R} h => if Ok h.pt ∧ (hQ τ.q h.pt).IsRoot (α - 1) ∧ Thin (hQ τ.q h.pt) α then
    TensorProduct.rid _ _ (ℓ.lTensor R (pack fun i => τ.ratio (χ i) (h.f ∘ ζ.ord S n τ.T') (hQ τ.q h.f) α)) else 0, ?_, ?_⟩, rfl, rfl, ?_⟩
  · intro n R R' f h
    rw [Tay.map_pt]
    split_ifs with c
    · rw [pack_map f.toLinearMap (g := fun i => τ.ratio (χ i) (h.f ∘ ζ.ord S n τ.T') (hQ τ.q h.f) α)]
      · generalize pack (κ := E.κ) (R := R) (I := I) (M := E.W) _ = x
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul r m => exact (map_smul f (ℓ m) r).symm
        | add x y a b => simp only [map_add, a, b]
      · intro i
        rw [← (τ.ratio_map (sm i) (simple h s c.2.1 c.2.2) (pr.meas τ h c.1.1 c.1.2.1 c.1.2.2) f).1,
          map_tQ_eq τ.q (f' := (h.map f).f.comp (Algebra.algHom O (𝕋 O D.K n) _)) _ fun _ => rfl]; rfl
    · exact (map_zero f).symm
  · intro n R c h h₁ h₂ lt d₁ d₂ f nr
    obtain ⟨o, o₁, o₂⟩ : Ok h.pt ∧ Ok h₁.pt ∧ Ok h₂.pt := by
      obtain ⟨B, _, _, _, x, y, k, k₁, k₂, -, l, -, a, a₁, a₂, rfl, rfl, rfl⟩ := f
      have := c.sum
      simp only [Ok, Tay.comp_pt, AlgHom.comp_assoc y.pt, above_eq a, above_eq a₁, above_eq a₂]
      exact ⟨⟨lt, (d₁.add d₂).trans (dvd_of_eq (by omega)), loc_comp l _⟩, ⟨by omega, d₁, loc_comp (loc_comp l _) _⟩, by omega, d₂, loc_comp (loc_comp l _) _⟩
    have F (i) := face (sm i) s pr f o o₁ o₂ nr
    refine ⟨(forall_congr' fun i => (F i).1).trans forall_and, fun g r => ?_⟩
    obtain ⟨ro, th⟩ := thin_mul (Q := hQ τ.q h₁.pt) (Q' := hQ τ.q h₂.pt) nr
    rw [← (face_Q τ.q pr o.1 f).2] at ro th
    simp only [o, o₁, ro, th, fun i => (F i).2 (g i) r]
  · rintro n _ lt d l r t R x h g rfl a H
    have o : Ok h.pt := ⟨lt, d, above_pt a ▸ loc_comp l _⟩
    rw [xQ, ← above_pt a] at r t
    simp only [Line.Has, ← xQ_eq_map_dat_Q, ← above_Q _ a] at H
    exact ⟨fun i => (reg_iff (sm i) s pr o r t).2 (H i).1, (if_pos ⟨o, r, t⟩).trans (by simp only [fun i => (H i).2])⟩

omit sm s pr
theorem thin_fits {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} (f : τ.Fits χ z α) : Thin (xQ τ.q z) α := by
  have k (M : Mat n E.pt) (s : M.charpoly.Separable) : (M - 1).charpoly.Separable := by
    rw [← map_one (Matrix.scalar _), Matrix.charpoly_sub_scalar]
    simpa [Polynomial.Separable, Polynomial.derivative_comp] using IsCoprime.map s (Polynomial.compRingHom (.X + 1))
  have : ((xQ τ.q z).map (algebraMap _ E.pt)).Separable := by
    rw [map_tQ_eq τ.q (f' := ((Algebra.algHom O E.Λ E.pt).comp z).comp (plainDataHom O D n)) _ fun _ => rfl, ← xQ, xQ_eq_map_dat_Q, Summands₂.Q_dat]
    exact k _ f.out.1
  intro r d
  refine this.eval₂_derivative_ne_zero (.id _) (x := algebraMap _ E.pt (α - 1)) ?_ ?_
  · exact r.map
  · rw [Polynomial.derivative_map]; exact Polynomial.IsRoot.map d

theorem par_const {x : Tay E (PlainUniversalRingEmpty O D n) R} (P : Par D.K n E.Λ) (e : x.sol.toPar = P.map (algebraMap _ _)) : x.sol.toPar = x.const.toPar := by
  have a : x.sol.toPar.map (algebraMap _ R ∘ R.r) = x.const.toPar :=
    congrArg (Par.map · (uP O D Empty n).toPar) (funext fun a => congrArg (algebraMap E.κ R) (x.res a))
  rw [← a, e]
  exact congrArg (Par.map · P) (funext fun a => congrArg (algebraMap E.κ R) (Lat.r_const (R := R) a).symm)

theorem twin_const {X z} {x₁ x₂ : Tay E (PlainUniversalRingEmpty O D (n + n + 1)) R} (t : Twin S X z x₁ x₂) : ∀ x ∈ [x₁, x₂], x.pt = z ∧ x.sol.toPar = x.const.toPar := by
  obtain ⟨R', x, c, o, f, g, t, ζ, ζ', y, pt, -, -, -, e, -, -, -, -, -, -, -, -, rfl, pt', e'⟩ := t
  have k (f : R' →ₐ[E.κ] R) : (x.map f).sol.toPar = ((uP O D Empty _).map x.pt).toPar.map (algebraMap _ _) :=
    (congrArg (Par.map f) e).trans (congrArg (Par.map · ((uP O D Empty _).map x.pt).toPar) (funext (f.restrictScalars E.Λ).commutes))
  refine List.forall_mem_cons.2 ⟨⟨pt, par_const _ (k f)⟩, List.forall_mem_singleton.2 ⟨pt', par_const (((uP O D Empty _).map x.pt).toPar.swap D) ?_⟩⟩
  rw [e']; exact congrArg (Par.swap D) (k g)

def cst {U : Type} [CommRing U] [Algebra O U] (z : U →ₐ[O] E.Λ) : Tay E U E.pt :=
  (fun R : ArtinLocalAlgebra E.κ => (⟨(Algebra.algHom O E.Λ R).comp z, z, fun _ => Lat.r_const _, _, Submodule.fg_range (Algebra.linearMap E.Λ R),
    fun a => ⟨z a, rfl⟩⟩ : Tay E U R)) _

theorem above_cst {h : NormalisedHeckeRing 𝔜 S n →ₐ[O] E.Λ} {x} (a : Above h x) : Above (cst h).f (cst x).f := by
  refine ⟨fun r m => by simp [cst, RingHom.mem_ker.1 (a.1 m)], fun θ => ?_⟩
  obtain ⟨u, v, r, e, m⟩ := a.2 θ
  refine ⟨u, v, IsUnit.isRegular (Ne.isUnit (a := algebraMap _ E.κ (x v)) (by simpa using r.ne_zero)), ?_, m⟩
  simp only [cst, AlgHom.comp_apply, ← e, map_mul]

theorem twin (pr : ζ.IsProd S) {u j c z'} {z : PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1) →ₐ[O] E.Λ} [loc : IsLocalHom z]
    (f : conditionSolutionIdeal O 0 D.F (tied₀ D 0 (2 * D.b)) S ≤ RingHom.ker z) (l : Linked 𝔜 S u j c (z.comp (toK O D Empty _)) z') {I : Type}
    {χ : I → τ.T.LevelClassGroup →* Oˣ} {𝓡 : Submodule E.κ (I → E.W)} {G : I → Line.Fun O D} (sm : ∀ i, Line.IsSmall (χ i)) (fit : ∀ i, τ.Fits (χ i) z α)
    (r : (xQ τ.q (z.comp (subSolutionHom O D _ 0 (2 * D.b)))).IsRoot (α - 1)) (nr : ¬ (xQ τ.q (z'.comp (subSolutionHom O D _ D.N (2 * D.b)))).IsRoot (α - 1))
    (o : ∀ i, ζ.IsOrd τ (χ i) (G i) z α) (g' : OrdinaryEigenvalueData.GoodOrd τ χ 𝓡 z' α)
    (g : OrdinaryEigenvalueData.GoodOrd τ χ 𝓡 ((z.comp (subSolutionHom O D _ 0 (2 * D.b))).comp (toK O D Empty _)) α)
    {x₁ x₂ : Tay E _ R} (t : Twin S (DistinguishedWildPrimes D \ {u}) (z.comp (toK O D Empty _)) x₁ x₂) :
    OrdinaryEigenvalueData.CoordinatesMem 𝓡 fun i => G i _ 0 E R x₁ α - G i _ 0 E R x₂ α := by
  obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty I
  · exact fun l => (Subsingleton.elim ⊤ 𝓡).le Submodule.mem_top
  have hN : D.N = 2 * D.b + 1 := rfl
  have comm (c) (le : c ≤ D.N) : (z.comp (toK O D Empty _)).comp (subSolutionHom O D _ c (2 * D.b)) = (z.comp (subSolutionHom O D _ c _)).comp (toK O D Empty _) :=
    congrArg z.comp (toK_comp_subSolutionHom (by omega))
  have mul (z : PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1) →ₐ[O] E.Λ) (t) :
    xQ τ.q z = xQ τ.q (z.comp (subSolutionHom O D _ 0 (2 * D.b))) * xQ τ.q (z.comp (subSolutionHom O D _ D.N (2 * D.b))) := xQ_eq_mul_of_edge_eq_zero τ.q (.half _ true) z t
  have m := mul z fun j h => f (Ideal.mem_sup_right (Ideal.subset_span (Cond.Eqn.zero j h)))
  have m' := mul z' fun j h => l.mem (t_mem pr (by omega) h)
  rw [l.first, comm 0 (by omega), xQ_comp_toK] at m'
  have th := thin_fits (fit i₀)
  have nB : ¬ (xQ τ.q (z.comp (subSolutionHom O D _ D.N (2 * D.b)))).IsRoot (α - 1) := fun b => th (fit i₀).root (by
    rw [m]; simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, b.eq_zero, r.eq_zero, mul_zero, zero_mul, add_zero])
  have thA := (thin_mul nB).2.1 (m ▸ th)
  refine (pack_mem 𝓡 _).2 fun ℓ hℓ => ?_
  obtain ⟨ρ, q, a, H⟩ := exists_ord (small_root τ.q (loc_comp loc _) (fit i₀).root) pr sm ℓ
  have zero {n} (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ) (lt : n < 3 * D.N) (d : D.N ∣ n + 1) (l : IsLocalHom z) (r : (xQ τ.q z).IsRoot (α - 1))
      (t : Thin (xQ τ.q z) α) (g : OrdinaryEigenvalueData.GoodOrd τ χ 𝓡 z α) : ρ.Zero z := by
    intro R x h e ab δ
    obtain ⟨v, m, hv⟩ := g x h e ab δ
    have := H z lt d l r t x h v e ab hv
    rwa [(pack_mem 𝓡 v).1 m ℓ hℓ, map_zero] at this
  have at_ {R} (x : Tay E _ R) (h : Tay E (NormalisedHeckeRing 𝔜 S _) R) (ab : Above h.f x.f) (e : x.pt = z.comp (toK O D Empty _) ∧ x.sol.toPar = x.const.toPar) :=
    H (z.comp (toK O D Empty _)) (by omega) ⟨2, by omega⟩ (loc_comp loc _) (by rw [xQ_comp_toK]; exact (fit i₀).root) (by rwa [xQ_comp_toK]) x h _ e.1 ab
      fun i => o i x h e.1 ab e.2
  have rt (y : PlainUniversalRingEmpty O D (2 * D.b) →ₐ[O] E.Λ) : IsRoot ρ.q (y.comp (plainDataHom O D _)) ρ.α ↔ (xQ τ.q y).IsRoot (α - 1) := by rw [q, a]; rfl
  obtain ⟨h₁, h₂, a₁, a₂, e⟩ := l.flat ρ (by rw [rt, comm 0 (by omega), xQ_comp_toK]; exact r)
    (List.forall_mem_cons.2 ⟨mt (rt _).1 (by rw [comm _ le_rfl, xQ_comp_toK]; exact nB), List.forall_mem_singleton.2 (mt (rt _).1 nr)⟩)
    (fun h ab => (at_ _ _ (above_cst ab) ⟨rfl, rfl⟩).1)
    (zero z' (by omega) ⟨2, by omega⟩ l.loc (m' ▸ (thin_mul nr).1.2 r) (m' ▸ (thin_mul nr).2.2 thA) g')
    (by rw [comm 0 (by omega)]; exact zero _ (by omega) dvd_rfl (loc_comp (loc_comp loc _) _) (by rw [xQ_comp_toK]; exact r) (by rw [xQ_comp_toK]; exact thA) g) x₁ x₂ t
  rw [(at_ _ _ a₁ (twin_const t _ (by simp))).2, (at_ _ _ a₂ (twin_const t _ (by simp))).2] at e
  rw [pack_sub, map_sub, LinearEquiv.injective _ e, sub_self]
end NearRatio

end ArtinAllFields.EF.LocalAtP
