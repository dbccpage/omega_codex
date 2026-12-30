import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.PositionSections.DualExponentials
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable [HasQuad K] {t : Bool} {G : Germ K C t} {V : ContinuousWeilRep K C ν} {U : ContinuousWeilRep K C n} {U' : ContinuousWeilRep K C n'} {X : Matrix n ν C}
  {Y : Matrix n' n C} {δ γ η : Kˣ →ₜ* Cˣ} (F : Frame K) (hp : p ≠ 2)
variable {σ ς : Emb p K} {m : Emb p K → ℤ}
include hp

theorem dvd_of_collision (ne : ς ≠ σ) (e : ∀ u, (γ u : C) = algebraMap _ C (mono m u * absK u)) (neg : m σ ≤ 0)
    (pos : ∀ x, x ≠ σ → x ≠ ς → 0 < m x) {c} (hc : c ∈ Z1 (ofChar γ))
    (h : ∀ k : ℕ, ∃ z, ∀ w, F.ell C σ ^ k ∣ c w () - Sen.dd γ w z) (k : ℕ) : ∃ z, ∀ w, F.ell C ς ^ k ∣ c w () - Sen.dd γ w z := by
  obtain rfl : γ = BlockBundleRank.X C m * BlockBundleRank.Abs K C := by ext u; rw [e, BlockBundleRank.mul_val, BlockBundleRank.X_val, BlockBundleRank.Abs_val, map_mul]
  exact Kinds.triv_col F hp ne neg pos hc h k

theorem Germ.InPos.dvd (ty : OfType γ m) (mov : σ ∉ cmType K t) (fix : wt G.χ σ = 0) {c} (h : G.InPos (ofChar γ) c) (k : ℕ) :
    ∃ z, ∀ w, F.ell C σ ^ k ∣ G.ev G.centre c w () - Sen.dd γ w z := Kinds.triv_of_inPos F hp ty mov fix h k

theorem second (s : IsShortExactSequence V U U' X Y) (a : IsAlg V) (a' : IsAlg U') {e c} (he : cob (twist U η⁻¹) e = app X c)
    {φ} (hφ : IsPeriod φ V (ofChar γ)) (ty : ∃ j, OfType δ j) (onto : G.Onto (twist U δ) (twist U' δ) Y)
    (mov : σ ∉ cmType K t) (fix : wt G.χ σ = 0) (rig : ς ∈ cmType K t) {k : ℕ} (hk : wt ⇑(η * δ) ς = (k : C))
    (col : ∀ u, ((γ * δ) u : C) = algebraMap _ C (mono m u * absK u)) (neg : m σ ≤ 0) (pos : ∀ x ≠ σ, 0 < m x) :
    ∃ z, ∀ w, F.ell C ς ^ k ∣ (φ *ᵥ c w) () - Sen.dd (γ / η) w z := open Kinds in by
  classical
  have ne : ς ≠ σ := fun e => mov (e ▸ rig)
  obtain ⟨κ, hκ⟩ : ∃ κ : Emb p K → ℕ, ∀ x, κ x = if x = ς then k else 0 := ⟨_, fun _ => rfl⟩
  have L : Sen.lk G.R F κ = F.ell G.R ς ^ k := by simp [Sen.lk, hκ]
  obtain ⟨δ₀, e₀⟩ : ∃ δ₀, δ * Sen.xz C (-κ ·) = δ₀ := ⟨_, rfl⟩
  obtain ⟨j, ty⟩ := ty
  have W : wt ⇑(η * δ₀) ς = 0 := by rw [← e₀, ← mul_assoc, BlockBundleRank.wt_mul', hk, Sen.wt_xz]; simp [hκ]
  have col' (u) : ((γ * δ₀) u : C) = algebraMap _ C (mono (fun x => m x + -κ x) u * absK u) := by
    rw [← e₀, ← mul_assoc, BlockBundleRank.mul_val, col, map_mul, map_mul, ← Sen.xz_apply, ← Sen.xz_apply, Sen.xz_add, BlockBundleRank.mul_val, mul_right_comm]
  obtain ⟨u, d, v⟩ := Sen.exists_polar (δ := cst G (η * δ₀) * G.χ) (σ := ς) F hp (by rw [wt_cst, W, G.rigid ς rig]; simp) k
  obtain ⟨b, y, b0, hy, cong⟩ := exists_section (G := G) (k := κ) (δ := δ₀) (s := u) F hp s a a' he (e₀ ▸ type_mul ty _)
    (fun x h => (hκ x).trans (if_neg (by rintro rfl; exact h rig))) (by rwa [← e₀, Sen.xz_neg, inv_mul_cancel_right]) (L ▸ d)
  have P := inPos_mul (period_twist hφ δ₀) hy
  rw [Kinds.twist_ofChar] at P
  have T : Triv F (γ * δ₀) ς k _ := dvd_of_collision F hp ne col' (by omega) (fun x h n => by simpa [hκ, n] using pos x h) (centre_mem P.1)
    (P.dvd (m := fun x => m x + -κ x) F hp (fun u h => by rw [col', absK, ← BlockBundleRank.ord, BlockBundleRank.ord_eq_zero.2 h]; simp) mov fix) k
  rw [← mul_div_mul_right_eq_div γ η δ₀, div_eq_mul_inv]
  refine Triv.cancel (s := dn G G.centre u) hp ((T.smul (-(G.centre b)⁻¹)).congr fun w => ?_) W (fun w => ?_) (by rw [val_dn, v, map_one])
  · obtain ⟨x, e⟩ := cong w
    have : dn G G.centre ((φ.map (up G) *ᵥ (up G ∘ c w)) ()) = (φ *ᵥ c w) () := by simp [Matrix.mulVec, dotProduct]
    refine ⟨(G.centre b)⁻¹ • dn G G.centre ((φ.map (up G) *ᵥ x) ()), ?_⟩
    rw [ev_apply, e, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, L]
    simp [this, smul_sub, b0]; ring
  · have := map_dvd (dn G G.centre) (d w)
    rwa [map_pow, dn_ell, dn, map_aux_naturality (spec_centre G _)] at this

end ArtinAllFields.EF.LocalAtP
