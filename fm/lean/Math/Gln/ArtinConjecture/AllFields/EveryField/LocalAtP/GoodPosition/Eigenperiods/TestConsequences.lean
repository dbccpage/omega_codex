import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.PositionExactness
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.FirstKindCurves
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.SecondKindTwists
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Eigenperiods.ScalarChange
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C R S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable [HasQuad K] {t : Bool} (G : Germ K C t) {V : ContinuousWeilRep K C ν} {U : ContinuousWeilRep K C n} {φ : Matrix n ν (Per p C)} {γ δ η : Kˣ →ₜ* Cˣ}

theorem twist_twist : twist (twist V γ) δ = twist V (γ * δ) := by ext; simp [BlockBundleRank.mul_val]; ring
theorem twist_char : twist (ofChar γ) δ = ofChar (γ * δ) := by ext; simp [BlockBundleRank.mul_val]; ring

theorem period_twist {V : ContinuousWeilRep K R ν} {U : ContinuousWeilRep K R n} {φ} (h : IsPeriod φ V U) (δ) : IsPeriod φ (twist V δ) (twist U δ) := fun w i k => by
  simp only [twist_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, h w i k]

theorem isHom : IsHom p (algebraMap C G.R) :=
  IsLin.isHom (fun _ => (IsScalarTower.algebraMap_apply ..).symm) (continuous_algebraMap _ _)

theorem period_rep (h : IsPeriod φ V U) : IsPeriod (φ.map (Per.map (isHom G))) (G.rep V) (G.rep U) :=
  period_twist (fun w i k => by simpa using congrArg (Per.map (isHom G)) (h w i k)) _

theorem ev_period (f c) : G.ev f (fun w => φ.map (Per.map (isHom G)) *ᵥ c w) = fun w => φ *ᵥ G.ev f c w := by
  have (g : C →+* C) (h : IsHom p g) (e : g = .id C) (x) : Per.map h x = x := by subst e; simp
  ext; simp only [Germ.ev, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, Per.map_map]
  exact Finset.sum_congr rfl fun _ _ => congrArg (· * _) (this _ _ (RingHom.ext f.commutes) _)

variable (V) in
theorem over_fib (f : G.R →A[C] C) : Over f.toRingHom (G.rep V) (G.fib V f) :=
  ⟨(G.isLin f).isHom f.continuous, fun _ _ _ => (map_mul f _ _).trans (congrArg (_ * ·) (f.commutes _))⟩

theorem centre_mem {c} (h : c ∈ Z1 (G.rep V)) : G.ev G.centre c ∈ Z1 V := by
  have : G.fib V G.centre = V := DFunLike.ext _ _ fun w => (congrArg (· • V w) (G.one (recip w))).trans (one_smul _ _)
  exact this ▸ (over_fib G V G.centre).mem h

variable {G}
theorem inPos_period (h : IsPeriod φ V U) {c} (k : G.InPos V c) : G.InPos U fun w => φ.map (Per.map (isHom G)) *ᵥ c w :=
  ⟨(period_rep G h).mem k.1, fun f hf => by
    have a : IsPeriod φ (G.fib V f) (G.fib U f) := period_twist h _
    rw [ev_period, ← a.mul_cls (c := G.ev f c) ((over_fib G V f).mem k.1)]; exact a.mul_pos (k.2 f hf)⟩

theorem lead_period (h : IsPeriod φ V U) {o c v} (k : G.Lead V o c v) :
    v ∈ Z1 V ∧ G.Lead U o (fun w => φ.map (Per.map (isHom G)) *ᵥ c w) fun w => φ *ᵥ v w := by
  refine AddSubmonoid.closure_induction (motive := fun x _ => x.2 ∈ Z1 V ∧
    G.Lead U o (fun w => φ.map (Per.map (isHom G)) *ᵥ x.1 w) fun w => φ *ᵥ x.2 w) ?_ ⟨zero_mem _, ?_⟩
    (fun _ _ _ _ a b => ⟨add_mem a.1 b.1, ?_⟩) k
  · rintro _ ⟨r, d, y, hy, rfl⟩
    refine ⟨Submodule.smul_mem _ _ (centre_mem G hy), AddSubmonoid.subset_closure ⟨r, d, _, (period_rep G h).mem hy, ?_⟩⟩
    simp only [ev_period, Pi.smul_apply, Matrix.mulVec_smul]; rfl
  · simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Matrix.mulVec_zero]; exact AddSubmonoid.zero_mem _
  · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mulVec_add]; exact AddSubmonoid.add_mem _ a.2 b.2

variable (F : Frame K) (hp : p ≠ 2)
include hp

theorem chinese_remainder_coboundary {c : weil K → Per p C} {k : Emb p K → ℕ} (h : ∀ σ, ∃ z, ∀ w, F.ell C σ ^ k σ ∣ c w - dd γ w z) :
    ∃ z, ∀ w, lk C F k ∣ c w - dd γ w z := by
  classical
  unfold lk
  induction (Finset.univ : Finset (Emb p K)) using Finset.induction with
  | empty => simp
  | insert σ T no ih =>
    obtain ⟨x, hx⟩ := h σ
    obtain ⟨y, hy⟩ := ih
    have co : IsCoprime (F.ell C σ ^ k σ) (∏ τ ∈ T, F.ell C τ ^ k τ) :=
      .prod_right fun τ m => (F.isCoprime_ell hp σ (by rintro rfl; exact no m)).pow
    have ⟨a, b, e⟩ := co
    refine ⟨x + F.ell C σ ^ k σ * (a * (y - x)), fun w => ?_⟩
    rw [Finset.prod_insert no]
    refine co.mul_dvd ?_ ?_
    · rw [map_add, ((eig_ell C F σ hp).pow _).characterCoboundary_eigen_mul, ← sub_sub]; exact (hx w).sub (dvd_mul_right ..)
    · rw [show x + F.ell C σ ^ k σ * (a * (y - x)) = y + (∏ τ ∈ T, F.ell C τ ^ k τ) * (b * (x - y)) by linear_combination (y - x) * e,
        map_add, (eig_prod C F k hp T).characterCoboundary_eigen_mul, ← sub_sub]
      exact (hy w).sub (dvd_mul_right ..)

theorem first {G' : Germ K C t} (d : LinearIndependent C ![G.dir, G'.dir]) {c} (hc : c ∈ Z1 V)
    (a : ∃ o y v, G.InPos V y ∧ G.Lead V o y v ∧ cls V v = cls V c) (b : ∃ o y v, G'.InPos V y ∧ G'.Lead V o y v ∧ cls V v = cls V c)
    {φ} (h : IsPeriod φ V (ofChar γ)) {m : Emb p K → ℤ} {k : Emb p K → ℕ} (ty : OfType γ m) (pos : ∀ σ ∈ cmType K t, 0 < m σ ∧ m σ ≤ k σ)
    (s : Shift k γ η) : ∃ x, ∀ w, lk C F k * (φ *ᵥ c w) () = dd η w x := by
  have key {G : Germ K C t} (d : G.dir ≠ 0) : (∃ o y v, G.InPos V y ∧ G.Lead V o y v ∧ cls V v = cls V c) →
      ∃ z x, ∀ w, dd η w z = 0 ∧ lk C F k * (φ *ᵥ c w) () = G.dir (recip w) • z + dd η w x := by
    rintro ⟨o, y, v, i, l, e⟩
    obtain ⟨hv, l⟩ := lead_period h l
    obtain ⟨z, x, H⟩ := l.first F hp d ty pos s (inPos_period h i)
    obtain ⟨u, hu⟩ := (shift_eq_zero F hp s (h.mem (sub_mem hc hv))).1 (by rw [← h.mul_cls (sub_mem hc hv), cls_sub hc hv, e]; simp)
    refine ⟨z, x + u, fun w => ⟨(H w).1, ?_⟩⟩
    rw [map_add, ← add_assoc, ← (H w).2, hu]; simp only [Pi.sub_apply, Matrix.mulVec_sub]; ring
  obtain ⟨z, x, H⟩ := key (d.ne_zero 0) a
  obtain ⟨z', x', H'⟩ := key (d.ne_zero 1) b
  obtain rfl : z = 0 := bockstein_independent hp d (η := η) (z' := z') (x := x' - x) fun w => ⟨(H w).1, (H' w).1, by
    rw [map_sub]; linear_combination (H' w).2 - (H w).2⟩
  exact ⟨x, fun w => by simpa using (H w).2⟩

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂
