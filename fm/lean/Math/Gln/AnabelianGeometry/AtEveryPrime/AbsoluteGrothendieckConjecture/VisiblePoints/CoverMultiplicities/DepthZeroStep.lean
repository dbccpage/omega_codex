import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.CoverMultiplicities.DepthZeroStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.Convergence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.CoverMultiplicities.ScaledModule


namespace AbsoluteGrothendieck.W80.Mu
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Eta AbsoluteGrothendieck.W72.Step AbsoluteGrothendieck.W72.Th

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {MA M M1 : ModAtEveryPrime X} {k : ℕ}

open Classical in
theorem product_image_represents_classes_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime MA) (β : MA.B → z.G.CC) (m : z.G.CC → ℕ)
    (hβ : ∀ a, β a = z.β ((p : ℤ_[p]) ^ k • a)) (hm : ∀ x, m x = z.m x) {XX : Finset z.G.CC} (hX : z.Reps XX)
    {Ξ : Finset MA.B} (h1 : ∀ a, ∃ ξ ∈ Ξ, Cong k a ξ) (h2 : ∀ ξ ∈ Ξ, ∀ ξ' ∈ Ξ, Cong k ξ ξ' → ξ = ξ') :
    (∀ x ∈ (XX ×ˢ Ξ).image fun u => u.1 + z.β u.2, 0 < m x) ∧
    (∀ x ∈ (XX ×ˢ Ξ).image fun u => u.1 + z.β u.2, ∀ y ∈ (XX ×ˢ Ξ).image fun u => u.1 + z.β u.2,
      Eqv β x y → x = y) ∧ ∀ y, 0 < m y → ∃ x ∈ (XX ×ˢ Ξ).image fun u => u.1 + z.β u.2, Eqv β x y := by
  obtain ⟨c, hc, hc'⟩ := (hC X MA z).2.1
  refine ⟨fun x hx => ?_, fun x hx y hy ⟨t, ht⟩ => ?_, fun y hy => ?_⟩
  · obtain ⟨⟨x, a⟩, h, rfl⟩ := Finset.mem_image.mp hx
    rw [hm]
    exact st_cl_atEveryPrime hC z ⟨a, rfl⟩ (hX.1 x (Finset.mem_product.mp h).1)
  · obtain ⟨⟨x, a⟩, h, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨y, b⟩, h', rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h3, h4⟩ := Finset.mem_product.mp h
    obtain ⟨h5, h6⟩ := Finset.mem_product.mp h'
    rw [hβ] at ht
    obtain rfl : x = y := hX.2.1 x h3 y h5 ⟨a + (p : ℤ_[p]) ^ k • t - b, by
      rw [et_sub_atEveryPrime, et_add_atEveryPrime]; linear_combination ht⟩
    rw [add_assoc, ← et_add_atEveryPrime] at ht
    rw [h2 b h6 a h4 (cong_iff_exists_add_prime_pow_smul.mpr ⟨t, et_inj_atEveryPrime z hc hc' (add_left_cancel ht)⟩)]
  · rw [hm] at hy
    obtain ⟨x, hx, a, rfl⟩ := hX.2.2 y hy
    obtain ⟨ξ, hξ, e⟩ := h1 a
    obtain ⟨t, rfl⟩ := cong_iff_exists_add_prime_pow_smul.mp e
    exact ⟨_, Finset.mem_image.mpr ⟨(x, ξ), Finset.mem_product.mpr ⟨hx, hξ⟩, rfl⟩, t, by
      rw [hβ, et_add_atEveryPrime, add_assoc]⟩

def scaledDepthZeroStepAtEveryPrime {z : PtAtEveryPrime M} {zA : PtAtEveryPrime MA} (s : StepAtEveryPrime z zA) {ab : X.F → MA.B} {D : X.F → Fin M1.R → padicIntMvPowerSeries p MA.h}
    {T : Matrix (Fin M1.R) (Fin M1.R) (padicComplexPowerSeries p MA.h)} {D0 : X.F → Fin M1.R → padicIntMvPowerSeries p M.h}
    {T0 : Matrix (Fin M1.R) (Fin M1.R) (padicComplexPowerSeries p M.h)} (h : IsModAtEveryPrime X M1.V MA.d MA.e M1.R M1.b ab D T)
    (h0 : IsModAtEveryPrime X M1.V M.d M.e M1.R M1.b (fun v => s.π (ab v)) D0 T0) (hle : M1.V ≤ MA.V) (hle0 : M1.V ≤ M.V)
    (hab : ∀ v ∈ M1.V, (p : ℤ_[p]) ^ k • ab v = MA.ab v)
    (hab0 : ∀ v ∈ M1.V, (p : ℤ_[p]) ^ k • s.π (ab v) = M.ab v) :
    StepAtEveryPrime (scaledLatticeModulePointAtEveryPrime h0 z hle0 hab0) (scaledLatticeModulePointAtEveryPrime h zA hle hab) where
  k := 0
  hV := fun v => ⟨fun hv => ⟨hv, fun i => by simp⟩, fun hv => hv.1⟩
  π := s.π
  hπ := fun _ _ => rfl
  ι := s.ι
  hc := fun j a => by
    show form ((p : ℂ_[p]) ^ k • zA.c (s.ι j)) a = form ((p : ℂ_[p]) ^ k • z.c j) (s.π a)
    rw [th_form_smul, th_form_smul, s.hc, map_smul]
  φ := s.φ
  φ_norm := s.φ_norm
  mapCompEmbedding := s.mapCompEmbedding
  φ_θ := s.φ_θ

theorem scaledLatticePoint_scale_beta_atEveryPrime {z : PtAtEveryPrime M} {zA : PtAtEveryPrime MA} (s : StepAtEveryPrime z zA) {ab : X.F → MA.B} {D : X.F → Fin M1.R → padicIntMvPowerSeries p MA.h}
    {T : Matrix (Fin M1.R) (Fin M1.R) (padicComplexPowerSeries p MA.h)} (h : IsModAtEveryPrime X M1.V MA.d MA.e M1.R M1.b ab D T)
    (hle : M1.V ≤ MA.V) (hab : ∀ v ∈ M1.V, (p : ℤ_[p]) ^ k • ab v = MA.ab v) (N : ℕ) (a : MA.B) :
    ((scaledLatticeModulePointAtEveryPrime h zA hle hab).scale (Set.range s.ι) N).β a = (s.pt N).β ((p : ℤ_[p]) ^ k • a) := by
  refine Finset.sum_congr rfl fun j _ => congrArg (fun t => zA.G.θ j * zA.G.io t) ?_
  rw [← th_form_smul]
  exact congrArg (fun c => form c a) (smul_comm _ _ _)

end

end AbsoluteGrothendieck.W80.Mu
