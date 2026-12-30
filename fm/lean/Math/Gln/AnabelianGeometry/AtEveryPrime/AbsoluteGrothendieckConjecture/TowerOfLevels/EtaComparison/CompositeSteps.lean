import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.CompositeSteps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

def ppιAtEveryPrime (i : ℕ) : ∀ n, Φ.J i → Φ.J (i + n)
  | 0 => id
  | n + 1 => fun j => (Φ.s (i + n)).ι (ppιAtEveryPrime i n j)

def ppπAtEveryPrime (i : ℕ) : ∀ n, (Φ.M (i + n)).B →ₗ[ℤ_[p]] (Φ.M i).B
  | 0 => LinearMap.id
  | n + 1 => (ppπAtEveryPrime i n).comp (Φ.s (i + n)).π

def ppφAtEveryPrime (i : ℕ) : ∀ n, Φ.C i →+* Φ.C (i + n)
  | 0 => RingHom.id _
  | n + 1 => (Φ.s (i + n)).φ.comp (ppφAtEveryPrime i n)

def ppAAtEveryPrime (i : ℕ) : ∀ n, Φ.I (i + n) → Φ.I i
  | 0 => id
  | n + 1 => fun x => ppAAtEveryPrime i n (Φ.par (i + n) x)
variable {Φ}

theorem form_compositeStep_iota_atEveryPrime (i : ℕ) : ∀ n j a, form ((Φ.z (i + n)).c (ppιAtEveryPrime Φ i n j)) a = form ((Φ.z i).c j) (ppπAtEveryPrime Φ i n a)
  | 0, _, _ => rfl
  | n + 1, j, a => by
    change form ((Φ.z (i + n + 1)).c ((Φ.s (i + n)).ι (ppιAtEveryPrime Φ i n j))) a = _
    rw [(Φ.s (i + n)).hc, form_compositeStep_iota_atEveryPrime i n j]
    rfl

theorem ab_eq_compositeStep_projection_atEveryPrime (i : ℕ) : ∀ n, ∀ v ∈ Φ.V (i + n), (Φ.M i).ab v = ppπAtEveryPrime Φ i n ((Φ.M (i + n)).ab v)
  | 0, _, _ => rfl
  | n + 1, v, hv => by
    have hv' : v ∈ Φ.V (i + n) := (((Φ.s (i + n)).hV v).1 hv).1
    rw [ab_eq_compositeStep_projection_atEveryPrime i n v hv', (Φ.s (i + n)).hπ v hv]
    rfl

theorem norm_compositeStep_embedding_atEveryPrime (i : ℕ) : ∀ n a, ‖ppφAtEveryPrime Φ i n a‖ = ‖a‖
  | 0, _ => rfl
  | n + 1, a => by
    change ‖(Φ.s (i + n)).φ (ppφAtEveryPrime Φ i n a)‖ = _
    rw [(Φ.s (i + n)).φ_norm, norm_compositeStep_embedding_atEveryPrime i n a]

theorem compositeStep_embedding_phi0_atEveryPrime (i : ℕ) : ∀ n a, ppφAtEveryPrime Φ i n (Φ.φ0 i a) = Φ.φ0 (i + n) a
  | 0, _ => rfl
  | n + 1, a => by
    change (Φ.s (i + n)).φ (ppφAtEveryPrime Φ i n (Φ.φ0 i a)) = (Φ.s (i + n)).φ (Φ.φ0 (i + n) a)
    rw [compositeStep_embedding_phi0_atEveryPrime i n a]

theorem phi0_apply_io₂_atEveryPrime : ∀ l c, Φ.φ0 l ((Φ.z 0).G.io c) = (Φ.z l).G.io c
  | 0, _ => rfl
  | l + 1, c => by
    change (Φ.s l).φ (Φ.φ0 l ((Φ.z 0).G.io c)) = _
    rw [phi0_apply_io₂_atEveryPrime l c, (Φ.s l).mapCompEmbedding]

theorem norm_phi0_apply_atEveryPrime : ∀ l a, ‖Φ.φ0 l a‖ = ‖a‖
  | 0, _ => rfl
  | l + 1, a => by
    change ‖(Φ.s l).φ (Φ.φ0 l a)‖ = _
    rw [(Φ.s l).φ_norm, norm_phi0_apply_atEveryPrime l a]

theorem pp_ancestorZero_A_atEveryPrime (i : ℕ) : ∀ n (x : Φ.I (i + n)), Φ.ancestorZero (i + n) x = Φ.ancestorZero i (ppAAtEveryPrime Φ i n x)
  | 0, _ => rfl
  | n + 1, x => by
    change Φ.ancestorZero (i + n) (Φ.par (i + n) x) = _
    rw [pp_ancestorZero_A_atEveryPrime i n]
    rfl

theorem chain_apply_compositeStep_iota_atEveryPrime {a : Φ.J 0} {y : ∀ l, Φ.J l → Φ.C 0} (hy : Φ.Chain a y) (i : ℕ) :
    ∀ n j, y (i + n) (ppιAtEveryPrime Φ i n j) = y i j
  | 0, _ => rfl
  | n + 1, j => by
    change y (i + n + 1) ((Φ.s (i + n)).ι (ppιAtEveryPrime Φ i n j)) = _
    rw [(hy (i + n)).2, chain_apply_compositeStep_iota_atEveryPrime hy i n j]

theorem at_compositeAncestor_of_at_atEveryPrime (hb0 : AncestorLimitsBaseLevelAtEveryPrime p) (i : ℕ) : ∀ n (x : Φ.I (i + n)) (y : Φ.J (i + n) → Φ.C 0),
    Φ.PointTendsToClass (i + n) x y → Φ.PointTendsToClass i (ppAAtEveryPrime Φ i n x) fun j => y (ppιAtEveryPrime Φ i n j)
  | 0, _, _, h => h
  | n + 1, x, y, h => by
    obtain ⟨-, -, hS, -⟩ := hb0 X A Φ
    exact at_compositeAncestor_of_at_atEveryPrime hb0 i n (Φ.par (i + n) x) _ ((hS (i + n) x).2.1 y h)

theorem tendsto_Y_sub_compositeAncestor_zero_atEveryPrime (hb0 : AncestorLimitsBaseLevelAtEveryPrime p) (i : ℕ) : ∀ n (x : Φ.I (i + n)) j b,
    Tendsto (fun t => Φ.Y (i + n) x t (ppιAtEveryPrime Φ i n j) b - ppφAtEveryPrime Φ i n (Φ.Y i (ppAAtEveryPrime Φ i n x) t j b)) NonprincipalUltrafilter (𝓝 0)
  | 0, x, j, b => by simp [ppιAtEveryPrime, ppφAtEveryPrime, ppAAtEveryPrime]
  | n + 1, x, j, b => by
    obtain ⟨-, -, hS, -⟩ := hb0 X A Φ
    have h1 := (hS (i + n) x).1 (ppιAtEveryPrime Φ i n j) b
    have h2 := tendsto_Y_sub_compositeAncestor_zero_atEveryPrime hb0 i n (Φ.par (i + n) x) j b
    rw [tendsto_zero_iff_norm_tendsto_zero] at h2
    have h2' : Tendsto (fun t => (Φ.s (i + n)).φ (Φ.Y (i + n) (Φ.par (i + n) x) t (ppιAtEveryPrime Φ i n j) b -
        ppφAtEveryPrime Φ i n (Φ.Y i (ppAAtEveryPrime Φ i n (Φ.par (i + n) x)) t j b))) NonprincipalUltrafilter (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [(Φ.s (i + n)).φ_norm] using h2
    have := h1.add h2'
    rw [add_zero] at this
    refine this.congr fun t => ?_
    simp only [map_sub]
    change _ = Φ.Y (i + n + 1) x t ((Φ.s (i + n)).ι (ppιAtEveryPrime Φ i n j)) b -
      (Φ.s (i + n)).φ (ppφAtEveryPrime Φ i n (Φ.Y i (ppAAtEveryPrime Φ i n (Φ.par (i + n) x)) t j b))
    ring

end

end AbsoluteGrothendieck.LevelTower.Pp
