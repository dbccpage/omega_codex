import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.TransportedVisibility
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements


namespace AbsoluteGrothendieck.LevelTower.Vt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl
variable {X X1 : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} {M1 : L0.ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1)

def transportFormMatrix₃AtEveryPrime : Matrix (Fin (M1.d + 1)) (Fin (M.d + 1)) z1.G.CC := t.N.map z1.G.io

def transportLatticeMatrix₄AtEveryPrime : Matrix (Fin M1.h) (Fin M.h) z1.G.CC := Matrix.of fun i i0 => z1.G.zp (t.y.q (Pi.single i0 1) i)

theorem transport_io_chi_ne_zero_atEveryPrime : z1.G.io (chi p t.y.σ) ≠ 0 := (map_ne_zero _).2 (chi_absGalois_ne_zero _)

theorem exists_leftInverse_transportFormMatrix_atEveryPrime : ∃ N' : Matrix (Fin (M.d + 1)) (Fin (M1.d + 1)) z1.G.CC, N' * transportFormMatrix₃AtEveryPrime t = 1 := by
  obtain ⟨N', -, -, h⟩ := t.lat.2.1
  exact ⟨N'.map z1.G.io, by rw [transportFormMatrix₃AtEveryPrime, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]⟩

theorem exists_leftInverse_transportLatticeMatrix₂_atEveryPrime : ∃ Q' : Matrix (Fin M.h) (Fin M1.h) z1.G.CC, Q' * transportLatticeMatrix₄AtEveryPrime t = 1 := by
  refine ⟨(LinearMap.toMatrix' t.y.q.symm.toLinearMap).map z1.G.zp, ?_⟩
  have : transportLatticeMatrix₄AtEveryPrime t = (LinearMap.toMatrix' t.y.q.toLinearMap).map z1.G.zp := by
    ext i j
    simp [transportLatticeMatrix₄AtEveryPrime, LinearMap.toMatrix'_apply]
  rw [this, ← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
  simp

theorem transport_beta_q_atEveryPrime (a : M.B) : z1.β (t.y.q a) = z1.G.io (chi p t.y.σ) * t.γ (z.β a) := by
  simp only [PtAtEveryPrime.β, t.lat.2.2, map_sum, map_mul, t.γ_θ, t.mapEmbeddingEqSmul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem transport_map_add_beta₇_atEveryPrime (x : z.G.CC) (a : M.B) : t.map (x + z.β a) = t.map x + z1.β (t.y.q a) := by
  simp only [TrAtEveryPrime.map, transport_beta_q_atEveryPrime, map_add]
  ring

theorem transport_map_injective₄_atEveryPrime : Function.Injective t.map := fun x y h =>
  add_right_cancel (t.γ.injective (mul_left_cancel₀ (transport_io_chi_ne_zero_atEveryPrime t) h))

theorem transport_map_surjective₄_atEveryPrime : Function.Surjective t.map := fun y =>
  ⟨t.γ.symm ((z1.G.io (chi p t.y.σ))⁻¹ * y) - ∑ j, z.G.θ j * z.G.io (t.a j), by
    rw [TrAtEveryPrime.map, sub_add_cancel, RingEquiv.apply_symm_apply, mul_inv_cancel_left₀ (transport_io_chi_ne_zero_atEveryPrime t)]⟩

theorem eqv_transport_map_iff₄_atEveryPrime (x x' : z.G.CC) : Eqv z1.β (t.map x) (t.map x') ↔ Eqv z.β x x' :=
  ⟨fun ⟨b, h⟩ => ⟨t.y.q.symm b, transport_map_injective₄_atEveryPrime t (by rw [transport_map_add_beta₇_atEveryPrime, LinearEquiv.apply_symm_apply, h])⟩,
    fun ⟨a, h⟩ => ⟨t.y.q a, by rw [h, transport_map_add_beta₇_atEveryPrime]⟩⟩

theorem frm_transportLatticeMatrix_mulVec₃_atEveryPrime (η : Fin M.h → z.G.CC) (j : Fin (M1.d + 1)) :
    z1.G.frm (z1.c j) (transportLatticeMatrix₄AtEveryPrime t *ᵥ fun i => t.γ (η i)) =
      z1.G.io (chi p t.y.σ) * (transportFormMatrix₃AtEveryPrime t *ᵥ fun j' => t.γ (z.G.frm (z.c j') η)) j := by
  have h : ∀ i0, ∑ i, z1.G.io (z1.c j i) * z1.G.zp (t.y.q (Pi.single i0 1) i) =
      z1.G.io (chi p t.y.σ) * ∑ j', z1.G.io (t.N j j') * t.γ (z.G.io (z.c j' i0)) := fun i0 => by
    have := congrArg z1.G.io (t.lat.2.2 j (Pi.single i0 1))
    simp only [form_single_one₇, map_mul, map_sum, ← t.mapEmbeddingEqSmul] at this
    rw [← this, form, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_comm]; rfl
  simp only [GaussField₂.frm, Matrix.mulVec, dotProduct, transportLatticeMatrix₄AtEveryPrime, transportFormMatrix₃AtEveryPrime, Matrix.of_apply, Matrix.map_apply, Finset.mul_sum,
    map_sum, map_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i0 _ => ?_
  have := congrArg (· * t.γ (η i0)) (h i0)
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc] at this
  exact this
variable (hT : TransportPreservesMultiplicityAtEveryPrime p)
include hT

theorem levelClassesAtPoint_transport_map_iff_atEveryPrime (x : z.G.CC) : z1.Cl (t.map x) ↔ z.Cl x := by
  unfold PtAtEveryPrime.Cl
  rw [(hT X X1 M M1 z z1 t x).1]

theorem chi_smul_eta_transport_map₃_atEveryPrime {x : z.G.CC} (hx : z.Cl x) : z1.G.io (chi p t.y.σ) • Matrix.of (z1.eta (t.map x)) =
    transportLatticeMatrix₄AtEveryPrime t * (Matrix.of (z.eta x)).map t.γ * (transportFormMatrix₃AtEveryPrime t)ᵀ := by
  ext i l
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, (hT X X1 M M1 z z1 t x).2 hx, Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rfl

theorem etaFormMatrix_transport_map_atEveryPrime {x : z.G.CC} (hx : z.Cl x) :
    Matrix.of (z1.E (t.map x)) = transportFormMatrix₃AtEveryPrime t * (Matrix.of (z.E x)).map t.γ * (transportFormMatrix₃AtEveryPrime t)ᵀ := by
  ext j l
  apply mul_left_cancel₀ (transport_io_chi_ne_zero_atEveryPrime t)
  have h1 : ∀ i, z1.G.io (chi p t.y.σ) * z1.eta (t.map x) i l =
      ∑ k, (transportLatticeMatrix₄AtEveryPrime t *ᵥ fun i => t.γ (z.eta x i k)) i * transportFormMatrix₃AtEveryPrime t l k := fun i =>
    congrFun (congrFun (chi_smul_eta_transport_map₃_atEveryPrime t hT hx) i) l
  have h2 : z1.G.io (chi p t.y.σ) * z1.E (t.map x) j l =
      ∑ k, z1.G.frm (z1.c j) (transportLatticeMatrix₄AtEveryPrime t *ᵥ fun i => t.γ (z.eta x i k)) * transportFormMatrix₃AtEveryPrime t l k := by
    simp only [PtAtEveryPrime.E, GaussField₂.frm, Finset.mul_sum, Finset.sum_mul, mul_left_comm (z1.G.io (chi p t.y.σ)), h1, mul_assoc]
    exact Finset.sum_comm
  rw [Matrix.of_apply, h2, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [frm_transportLatticeMatrix_mulVec₃_atEveryPrime, mul_assoc]; rfl

omit hT in
theorem eq_zero_of_transport_matrix_eq_zero_atEveryPrime (η : Matrix (Fin M.h) (Fin (M.d + 1)) z.G.CC) (h : transportLatticeMatrix₄AtEveryPrime t * η.map t.γ * (transportFormMatrix₃AtEveryPrime t)ᵀ = 0) : η = 0 := by
  obtain ⟨N', h1⟩ := exists_leftInverse_transportFormMatrix_atEveryPrime t
  obtain ⟨Q', h2⟩ := exists_leftInverse_transportLatticeMatrix₂_atEveryPrime t
  have := congrArg (fun m => Q' * m * N'ᵀ) h
  simp only [← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul] at this
  rw [Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.mul_one] at this
  ext i k
  exact (map_eq_zero t.γ).1 (congrFun (congrFun this i) k)

theorem at_transport_map_iff₄_atEveryPrime {x : z.G.CC} (hx : z.Cl x) (y : Fin (M.d + 1) → z.G.CC) :
    z1.HasBlockPointAt (t.map x) (transportFormMatrix₃AtEveryPrime t *ᵥ fun j => t.γ (y j)) ↔ z.HasBlockPointAt x y := by
  have hE := etaFormMatrix_transport_map_atEveryPrime t hT hx
  refine and_congr (not_congr ⟨fun h => eq_zero_of_transport_matrix_eq_zero_atEveryPrime t (Matrix.of (z.eta x)) ?_, fun h => ?_⟩) ⟨fun h k => ?_, fun h l => ?_⟩
  · rw [← chi_smul_eta_transport_map₃_atEveryPrime t hT hx, h]
    exact smul_zero _
  · have := chi_smul_eta_transport_map₃_atEveryPrime t hT hx
    rw [h, show (Matrix.of (0 : Fin M.h → Fin (M.d + 1) → z.G.CC)).map t.γ = 0 from Matrix.map_zero _ (map_zero _),
      Matrix.mul_zero, Matrix.zero_mul] at this
    exact (smul_eq_zero.1 this).resolve_left (transport_io_chi_ne_zero_atEveryPrime t)
  · obtain ⟨N', h1⟩ := exists_leftInverse_transportFormMatrix_atEveryPrime t
    choose la hla using h
    have e1 : Matrix.of (z1.E (t.map x)) = vecMulVec (transportFormMatrix₃AtEveryPrime t *ᵥ fun j => t.γ (y j)) la :=
      Matrix.ext fun j l => (hla l j).trans (mul_comm _ _)
    have e2 := congrArg (fun m => N' * m * N'ᵀ) (hE.symm.trans e1)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at e2
    rw [Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_vecMulVec,
      Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.vecMulVec_mul] at e2
    refine ⟨t.γ.symm ((la ᵥ* N'ᵀ) k), fun j => t.γ.injective ?_⟩
    rw [map_mul, RingEquiv.apply_symm_apply, mul_comm]
    exact congrFun (congrFun e2 j) k
  · choose la hla using h
    have e1 : (Matrix.of (z.E x)).map t.γ = vecMulVec (fun j => t.γ (y j)) fun k => t.γ (la k) :=
      Matrix.ext fun j l => by rw [Matrix.map_apply, Matrix.of_apply, hla, map_mul, mul_comm]; rfl
    rw [e1, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul] at hE
    exact ⟨_, fun j => (congrFun (congrFun hE j) l).trans (mul_comm _ _)⟩

theorem vis_transportFormMatrix_mulVec_atEveryPrime {y : Fin (M.d + 1) → z.G.CC} (hy : z.IsVisible₂ y) : z1.IsVisible₂ (transportFormMatrix₃AtEveryPrime t *ᵥ fun j => t.γ (y j)) := by
  classical
  obtain ⟨h0, XX, hX, hne⟩ := hy
  refine ⟨fun h => h0 ?_, XX.image t.map, ⟨fun x hx => ?_, fun x hx x' hx' e => ?_, fun x hx => ?_⟩, fun h => hne ?_⟩
  · obtain ⟨N', h1⟩ := exists_leftInverse_transportFormMatrix_atEveryPrime t
    have := congrArg (N' *ᵥ ·) h
    simp only [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact funext fun j => (map_eq_zero t.γ).1 (congrFun this j)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    exact (levelClassesAtPoint_transport_map_iff_atEveryPrime t hT u).2 (hX.1 u hu)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hx'
    rw [hX.2.1 u hu u' hu' ((eqv_transport_map_iff₄_atEveryPrime t _ _).1 e)]
  · obtain ⟨u, rfl⟩ := transport_map_surjective₄_atEveryPrime t x
    obtain ⟨u0, h1, h2⟩ := hX.2.2 u ((levelClassesAtPoint_transport_map_iff_atEveryPrime t hT u).1 hx)
    exact ⟨_, Finset.mem_image_of_mem _ h1, (eqv_transport_map_iff₄_atEveryPrime t _ _).2 h2⟩
  · refine eq_zero_of_transport_matrix_eq_zero_atEveryPrime t (Matrix.of (z.etaAt XX y)) (Matrix.ext fun i l => ?_)
    have h1 := congrArg (z1.G.io (chi p t.y.σ) * ·) (congrFun (congrFun h i) l)
    simp only [Pi.zero_apply, mul_zero, PtAtEveryPrime.etaAt, Finset.sum_filter] at h1
    rw [Finset.sum_image fun a _ b _ e => transport_map_injective₄_atEveryPrime t e, Finset.mul_sum] at h1
    have h2 : (Matrix.of (z.etaAt XX y)).map t.γ =
        ∑ x ∈ XX, (if z.HasBlockPointAt x y then (z.m x : z1.G.CC) else 0) • (Matrix.of (z.eta x)).map t.γ := by
      ext i k
      simp only [Matrix.map_apply, Matrix.of_apply, PtAtEveryPrime.etaAt, Finset.sum_filter, map_sum, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [h2, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Matrix.zero_apply]
    refine (Finset.sum_congr rfl fun x hx => ?_).trans h1
    rw [Matrix.mul_smul, Matrix.smul_mul, ← chi_smul_eta_transport_map₃_atEveryPrime t hT (hX.1 x hx), (hT X X1 M M1 z z1 t x).1]
    by_cases hc : z.HasBlockPointAt x y
    · rw [if_pos hc, if_pos ((at_transport_map_iff₄_atEveryPrime t hT (hX.1 x hx) y).2 hc)]
      simp [mul_left_comm]
    · rw [if_neg hc, if_neg (mt (at_transport_map_iff₄_atEveryPrime t hT (hX.1 x hx) y).1 hc)]
      simp

end

end AbsoluteGrothendieck.LevelTower.Vt
