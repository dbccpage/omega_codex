import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.PositionSections.DualExponentials
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.PositionSections.Bockstein
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable [HasQuad K] {t : Bool} {G : Germ K C t} {V : ContinuousWeilRep K C ν} {U : ContinuousWeilRep K C n} {U' : ContinuousWeilRep K C n'} {X : Matrix n ν C}
  {Y : Matrix n' n C} {δ γ η : Kˣ →ₜ* Cˣ} (F : Frame K) (hp : p ≠ 2)
variable {m : Emb p K → ℤ} {k : Emb p K → ℕ}
include hp

theorem Germ.extend_polar (G : Germ K C t) (hk : ∀ σ ∉ cmType K t, k σ = 0) {x c}
    (e : cob (twist U (Sen.xz C (k ·))⁻¹) x = Sen.lk C F k • c) : ∃ z, G.InPos U z ∧ G.ev G.centre z = c := open Kinds in by
  obtain ⟨s, d, v⟩ := exists_unit G F hp hk
  choose b d using d
  have z (w) : dn G G.centre (b w) = 0 := (Sen.eigen_ellMonomial C F k hp).2.injective <| by
    have : dn G G.centre (Sen.dd G.χ w s) = Sen.dd 1 w (dn G G.centre s) := map_aux_naturality ⟨hom_dn G _, centre_χ G⟩ w s
    rw [d, v] at this; simpa [Sen.characterCoboundary_apply] using this
  refine ⟨fun w i => up G (c w i) * s + up G (Sen.lk C F k * c w i + x i) * b w, Germ.inPos_polar (x := fun i => up G (x i) * s) hp F hk ?_,
    by ext; simp [Kinds.ev_apply, v, z]⟩
  ext w i
  rw [← cst_xz, ← cst_inv, ← Kinds.rep_twist, cob_up (δ := G.χ) G (twist U (Sen.xz C (k ·))⁻¹) fun _ _ _ => rfl, e, d]
  simp; ring

theorem Germ.Lead.bockstein (d : G.dir ≠ 0) {o y v} (l : G.Lead (ofChar γ) o y v)
    (h : ∀ f ∈ G.far, cls (G.fib (ofChar γ) f) (G.ev f y) = 0) :
    ∃ z x, ∀ w, Sen.dd γ w z = 0 ∧ v w () = G.dir (recip w) • z + Sen.dd γ w x := Kinds.bockstein hp d l h

theorem Germ.Lead.first (d : G.dir ≠ 0) (ty : OfType γ m) (pos : ∀ σ ∈ cmType K t, 0 < m σ ∧ m σ ≤ k σ) (s : Shift k γ η) {o y v}
    (h : G.InPos (ofChar γ) y) (l : G.Lead (ofChar γ) o y v) :
    ∃ z x, ∀ w, Sen.dd η w z = 0 ∧ Sen.lk C F k * v w () = G.dir (recip w) • z + Sen.dd η w x := open Kinds in by
  simpa [Matrix.mulVec, dotProduct, Sen.lk] using Kinds.bockstein hp d (lead_mul (F.isPeriod s) l) fun f far => by
    have s' : Shift k (γ * pt G f) (η * pt G f) := by rw [Sen.shift_iff, Sen.shift_iff.1 s, mul_right_comm]
    have W (σ) (h : σ ∈ cmType K t) : wt ⇑(γ * pt G f) σ = (m σ).toNat := by
      rw [(Kinds.spec G f γ).wt_eq (G.isLin f), wt_cst, G.rigid σ h, ty.wt_eq, ← Int.cast_natCast, Int.toNat_of_nonneg (pos σ h).1.le]; simp
    have a := Kinds.ev_mem f h.1
    have b := h.2 f far
    rw [fib_char] at a b
    rw [← span_exp (χ := pt G f) F hp (G.isFar f far) ty fun σ h => ⟨_, by simpa using (pos σ h).1, W σ h⟩] at b
    rw [ev_mulVec, fib_char, ← (F.isPeriod s').mul_cls a]
    exact (Submodule.span_le (p := LinearMap.ker (F.shift s'))).2
      (Set.image_subset_iff.2 fun σ h => Sen.shift_exp_zero F hp s' (W σ h) (by simpa using (pos σ h).2)) b

theorem bockstein_independent {G' : Germ K C t} (d : LinearIndependent C ![G.dir, G'.dir]) {z z' x}
    (h : ∀ w, Sen.dd η w z = 0 ∧ Sen.dd η w z' = 0 ∧ G.dir (recip w) • z - G'.dir (recip w) • z' = Sen.dd η w x) : z = 0 := by
  by_contra ne
  obtain ⟨c, c', n, e⟩ := Kinds.exists_smul_eq_smul_of_dd hp ne h
  exact n (d.eq_zero_of_pair' e).1

end ArtinAllFields.EF.LocalAtP
