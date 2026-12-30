import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.NilpotentSums
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open Matrix
namespace ArtinGaloisProofs.FiniteLevelHomotopy

variable {L : Type} [Field L] {n0 n1 n2 k τ : Type} [Fintype n0] [Fintype n1] [Fintype n2] [Fintype k]
  [DecidableEq n1] [DecidableEq k]

lemma pT_comm {d0 : Matrix n1 n0 L} {d1 : Matrix n2 n1 L} (T : τ → Matrix n1 n1 L) (hT : ∀ t, Gd d0 d1 (T t))
    (hTc : ∀ s t, IsMiddleHomotopic d0 d1 (T s * T t) (T t * T s)) (s t : τ) :
    Commute (pe (T s) (hT s)) (pe (T t) (hT t)) := by
  show pe (T s) (hT s) * pe (T t) (hT t) = pe (T t) (hT t) * pe (T s) (hT s)
  rw [← homologyEnd_mul (hT s) (hT t) ((hT s).mul (hT t)), ← homologyEnd_mul (hT t) (hT s) ((hT t).mul (hT s))]
  exact pe_eq_of_isMiddleHomotopic _ _ (hTc s t)

lemma mul_mul_mul_eq_smul_of_sandwich_scalar {F : Matrix n1 k L} {G : Matrix k n1 L} {X : Matrix n1 n1 L} {c : L} (h : G * X * F = c • 1) :
    F * G * X * (F * G) = c • (F * G) := by
  calc F * G * X * (F * G) = F * (G * X * F) * G := by simp only [Matrix.mul_assoc]
    _ = c • (F * G) := by rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

theorem core_lim (d0 : Matrix n1 n0 L) (d1 : Matrix n2 n1 L) (T : τ → Matrix n1 n1 L) (lam : τ → L)
    (hT : ∀ t, Gd d0 d1 (T t)) (hTc : ∀ s t, IsMiddleHomotopic d0 d1 (T s * T t) (T t * T s))
    (l : List (τ × L)) (hl : (l.map fun p => p.2 * lam p.1).sum = 1)
    (F : Matrix n1 k L) (G : Matrix k n1 L) (hF : d1 * F = 0) (hG : G * d0 = 0)
    (hFG : IsMiddleHomotopic d0 d1 (F * G) (l.map fun p => p.2 • T p.1).sum)
    (hEE : IsMiddleHomotopic d0 d1 ((l.map fun p => p.2 • T p.1).sum * (l.map fun p => p.2 • T p.1).sum)
      (l.map fun p => p.2 • T p.1).sum)
    (u : Matrix n1 n1 L) (hu : Gd d0 d1 u) (w : L) (huw : G * u * F = w • 1)
    (x : n1 → L) (hx : d1 *ᵥ x = 0)
    (hxe : ∀ t, ∃ j, ((T t - lam t • (1 : Matrix n1 n1 L)) ^ j) *ᵥ x ∈ LinearMap.range d0.mulVecLin) :
    (l.map fun p => p.2 • T p.1).sum *ᵥ (u *ᵥ x - w • x) ∈ LinearMap.range d0.mulVecLin := by
  have hE : Gd d0 d1 (l.map fun p => p.2 • T p.1).sum := Gd.lsum T hT l
  have hFGd : Gd d0 d1 (F * G) := Gd.good_mul_of_differential_mul_eq_zero hF hG
  have hx' : x ∈ MiddleCycles d1 := LinearMap.mem_ker.mpr hx
  have hN : ∀ s t, Commute (pe (T s) (hT s) - lam s • (1 : Module.End L (MiddleHomologyQuotient d0 d1)))
      (pe (T t) (hT t) - lam t • (1 : Module.End L (MiddleHomologyQuotient d0 d1))) := fun s t =>
    (((pT_comm T hT hTc s t).sub_right ((Commute.one_right _).smul_right _))).sub_left
      ((Commute.one_left _).smul_left _)
  have hP : pe _ hE = 1 + (l.map fun p => p.2 • (fun t => pe (T t) (hT t) - lam t • (1 : Module.End L (MiddleHomologyQuotient d0 d1))) p.1).sum := by
    rw [pe_map_list_sum_smul T hT l hE, lsum_sub (fun t => pe (T t) (hT t)) lam l, hl, one_smul]; abel
  have hPP : pe _ hE * pe _ hE = pe _ hE := by
    rw [← homologyEnd_mul hE hE (hE.mul hE)]; exact pe_eq_of_isMiddleHomotopic _ _ hEE
  have hxb : ∀ t, ∃ j, ((fun t => pe (T t) (hT t) - lam t • (1 : Module.End L (MiddleHomologyQuotient d0 d1))) t ^ j)
      (Submodule.Quotient.mk (⟨x, hx'⟩ : MiddleCycles d1)) = 0 := by
    intro t
    obtain ⟨j, y, hy⟩ := hxe t
    refine ⟨j, ?_⟩
    have hg1 : Gd d0 d1 (T t - lam t • (1 : Matrix n1 n1 L)) := (hT t).sub (Gd.one.smul _)
    have hg : Gd d0 d1 ((T t - lam t • (1 : Matrix n1 n1 L)) ^ j) := hg1.pow j
    have e : (pe (T t) (hT t) - lam t • (1 : Module.End L (MiddleHomologyQuotient d0 d1))) ^ j = pe _ hg := by
      rw [pe_map_pow hg1 j hg, pe_map_sub (hT t) (Gd.one.smul _) hg1, homologyEnd_smul _ Gd.one, homologyEnd_one]
    show ((pe (T t) (hT t) - lam t • (1 : Module.End L (MiddleHomologyQuotient d0 d1))) ^ j) _ = 0
    rw [e, homologyEnd_mk, mk_eq_zero]
    exact ⟨y, hy⟩
  have hPx := unip _ hN l _ hP hPP _ hxb
  have hFGP : pe _ hFGd = pe _ hE := pe_eq_of_isMiddleHomotopic _ _ hFG
  have hG3 : Gd d0 d1 (F * G * u * (F * G)) := (hFGd.mul hu).mul hFGd
  have e3 : pe _ hE * pe u hu * pe _ hE = w • pe _ hE := by
    rw [← hFGP, ← homologyEnd_mul hFGd hu (hFGd.mul hu), ← homologyEnd_mul (hFGd.mul hu) hFGd hG3,
      homologyEnd_congr (mul_mul_mul_eq_smul_of_sandwich_scalar huw) hG3 (hFGd.smul w), homologyEnd_smul w hFGd]
  have h1 : pe _ hE (pe u hu (Submodule.Quotient.mk (⟨x, hx'⟩ : MiddleCycles d1))) =
      w • Submodule.Quotient.mk (⟨x, hx'⟩ : MiddleCycles d1) := by
    conv_lhs => rw [← hPx]
    have := congrArg (fun M => M (Submodule.Quotient.mk (⟨x, hx'⟩ : MiddleCycles d1))) e3
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at this
    rw [this, hPx]
  have h0 : (Submodule.Quotient.mk (rz _ hE (rz u hu ⟨x, hx'⟩ - w • ⟨x, hx'⟩)) : MiddleHomologyQuotient d0 d1) = 0 := by
    rw [← homologyEnd_mk, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, ← homologyEnd_mk, map_sub, map_smul, h1, hPx, sub_self]
  obtain ⟨y, hy⟩ := (mk_eq_zero _).mp h0
  exact ⟨y, hy⟩

theorem core_lvl (d0 : Matrix n1 n0 L) (d1 : Matrix n2 n1 L) (T : τ → Matrix n1 n1 L) (lam : τ → L)
    (hT : ∀ t, Gd d0 d1 (T t)) (hTc : ∀ s t, IsMiddleHomotopic d0 d1 (T s * T t) (T t * T s))
    (l : List (τ × L))
    (F : Matrix n1 k L) (G : Matrix k n1 L) (hF : d1 * F = 0) (hG : G * d0 = 0) (hGF : G * F = 1)
    (hFG : IsMiddleHomotopic d0 d1 (F * G) (l.map fun p => p.2 • T p.1).sum)
    (hGTF : ∀ t, G * T t * F = lam t • 1)
    (u : Matrix n1 n1 L) (z : L)
    (hu : ∀ x, d1 *ᵥ x = 0 →
      (∀ t, ∃ j, ((T t - lam t • (1 : Matrix n1 n1 L)) ^ j) *ᵥ x ∈ LinearMap.range d0.mulVecLin) →
      u *ᵥ x - z • x ∈ LinearMap.range d0.mulVecLin) :
    G * u * F = z • 1 := by
  have hE : Gd d0 d1 (l.map fun p => p.2 • T p.1).sum := Gd.lsum T hT l
  have hFGd : Gd d0 d1 (F * G) := Gd.good_mul_of_differential_mul_eq_zero hF hG
  have hFGP : pe _ hFGd = pe _ hE := pe_eq_of_isMiddleHomotopic _ _ hFG
  apply Matrix.toLin'.injective
  apply LinearMap.ext; intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  have hx : d1 *ᵥ (F *ᵥ v) = 0 := by rw [Matrix.mulVec_mulVec, hF, Matrix.zero_mulVec]
  have hx' : F *ᵥ v ∈ MiddleCycles d1 := LinearMap.mem_ker.mpr hx
  have hfix : pe _ hFGd (Submodule.Quotient.mk (⟨F *ᵥ v, hx'⟩ : MiddleCycles d1)) = Submodule.Quotient.mk (⟨F *ᵥ v, hx'⟩ : MiddleCycles d1) := by
    rw [homologyEnd_mk]; congr 1; apply Subtype.ext
    rw [coe_rz_eq_mulVec]; show (F * G) *ᵥ (F *ᵥ v) = F *ᵥ v
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hGF, Matrix.mul_one]
  have heig : ∀ t, ∃ j, ((T t - lam t • (1 : Matrix n1 n1 L)) ^ j) *ᵥ (F *ᵥ v) ∈ LinearMap.range d0.mulVecLin := by
    intro t; refine ⟨1, ?_⟩
    rw [pow_one]
    have hg1 : Gd d0 d1 (T t - lam t • (1 : Matrix n1 n1 L)) := (hT t).sub (Gd.one.smul _)
    have hcP : Commute (pe (T t) (hT t)) (pe _ hE) := by
      rw [pe_map_list_sum_smul T hT l hE]; apply Commute.list_sum_right; intro b hb
      simp only [List.mem_map] at hb; obtain ⟨q, -, rfl⟩ := hb
      exact (pT_comm T hT hTc t q.1).smul_right q.2
    have hG3 : Gd d0 d1 (F * G * T t * (F * G)) := ((hFGd.mul (hT t))).mul hFGd
    have e3 : pe _ hFGd * pe (T t) (hT t) * pe _ hFGd = lam t • pe _ hFGd := by
      rw [← homologyEnd_mul hFGd (hT t) (hFGd.mul (hT t)), ← homologyEnd_mul (hFGd.mul (hT t)) hFGd hG3,
        homologyEnd_congr (mul_mul_mul_eq_smul_of_sandwich_scalar (hGTF t)) hG3 (hFGd.smul _), homologyEnd_smul _ hFGd]
    have key : pe (T t) (hT t) (Submodule.Quotient.mk (⟨F *ᵥ v, hx'⟩ : MiddleCycles d1)) =
        lam t • Submodule.Quotient.mk (⟨F *ᵥ v, hx'⟩ : MiddleCycles d1) := by
      have := congrArg (fun M => M (Submodule.Quotient.mk (⟨F *ᵥ v, hx'⟩ : MiddleCycles d1))) e3
      simp only [Module.End.mul_apply, LinearMap.smul_apply, hfix] at this
      rw [← this]
      conv_lhs => rw [← hfix]
      rw [hFGP, ← Module.End.mul_apply, hcP.eq, Module.End.mul_apply]
    have h0 : pe _ hg1 (Submodule.Quotient.mk (⟨F *ᵥ v, hx'⟩ : MiddleCycles d1)) = 0 := by
      rw [pe_map_sub (hT t) (Gd.one.smul _), homologyEnd_smul _ Gd.one, homologyEnd_one, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, key, sub_self]
    rw [homologyEnd_mk, mk_eq_zero] at h0
    obtain ⟨y, hy⟩ := h0
    exact ⟨y, hy⟩
  obtain ⟨y, hy⟩ := hu (F *ᵥ v) hx heig
  have h2 := congrArg (fun q => G *ᵥ q) hy
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hG, Matrix.zero_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_smul, hGF, Matrix.one_mulVec] at h2
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mul_assoc]
  exact (sub_eq_zero.mp h2.symm)

end ArtinGaloisProofs.FiniteLevelHomotopy
