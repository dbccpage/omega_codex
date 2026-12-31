import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.EtaBoundRestriction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eta_restrict_comp_atEveryPrime (hI : InAtEveryPrime p) {g g' : ℕ} (G : GaussField₂ p g) (G' : GaussField₂ p g') (ι : Fin g → Fin g') (hι : Function.Injective ι)
    (φ : G.CC →+* G'.CC) (hn : ∀ a, ‖φ a‖ = ‖a‖) (hio : ∀ a, φ (G.io a) = G'.io a)
    (hθ : ∀ j, φ (G.θ j) = G'.θ (ι j)) : ∃ π : G'.De →* G.De, (∀ τ a, φ ((π τ).1 a) = τ.1 (φ a)) ∧
      (∀ W : Subgroup G.De, G.HoldsOnOpenGaussSubgroup (· ∈ W) → G'.HoldsOnOpenGaussSubgroup (· ∈ W.comap π) ∧ (W.comap π).index ≤ W.index) ∧
      ∀ (h : ℕ) (P : G.De → Fin h → ℤ_[p]), G.IsContinuousHomOnOpenSubgroup P → G'.IsContinuousHomOnOpenSubgroup (fun τ => P (π τ)) ∧
        ∀ i b, G'.hy (fun τ => P (π τ)) i (ι b) = φ (G.hy P i b) := by
  have H := fun h => hI.hyN g g' h G G' 1 (fun l k => if l = ι k then 1 else 0) φ hn
    (fun a => (hio a).trans (congrArg G'.io (one_smul (padicAbsGaloisGroup p) a).symm))
    fun k => by rw [hθ, Finset.sum_eq_single (ι k) (fun l _ hl => by simp [hl]) (by simp)]; simp
  obtain ⟨π, hπ⟩ := (H 0).1
  have hmul : ∀ τ τ', π (τ * τ') = π τ * π τ' := fun τ τ' => Subtype.ext (RingEquiv.ext fun a => φ.injective (by
    change _ = φ ((π τ).1 ((π τ').1 a))
    rw [hπ, hπ, hπ]; rfl))
  refine ⟨MonoidHom.mk' π hmul, hπ, fun W hW => ⟨PointsSpecialisationsForms.Xr.gaussField_ev_comap G G' φ
    (PointsSpecialisationsForms.Xr.map_mem_FF_of_isometric G G' ⟨ι, hι⟩ φ hn hio hθ) π hπ hW, ?_⟩, fun h P hP => ⟨((H h).2 π hπ P hP).1, fun i b => ?_⟩⟩
  · rw [Subgroup.index_comap]
    exact (Subgroup.relIndex_le_of_le_right le_top (by
      rw [Subgroup.relIndex_top_right]; exact (hI.fld.1 g G W hW).1)).trans (by rw [Subgroup.relIndex_top_right])
  · have h1 := ((H h).2 π hπ P hP).2 i (ι b)
    have h2 : chi p 1 = 1 := by simp [chi]
    rw [h2, map_one, one_mul, Finset.sum_eq_single b (fun k _ hk => by simp [hι.eq_iff, Ne.symm hk]) (by simp)] at h1
    simpa using h1

theorem norm_eta_le_of_pow_dvd₃_atEveryPrime (hI : InAtEveryPrime p) {g h : ℕ} (G : GaussField₂ p g) (W : Subgroup G.De) (P : G.De → Fin h → ℤ_[p]) (k N : ℕ)
    (hN : 0 < N) (hW : G.HoldsOnOpenGaussSubgroup (· ∈ W)) (hP : G.IsContinuousHomOnOpenSubgroup P) (ha : ∀ σ ∈ W, ∀ τ ∈ W, P (σ * τ) = P σ + P τ)
    (hd : ∀ σ ∈ W, ∀ i, (p : ℤ_[p]) ^ k ∣ (N : ℤ_[p]) * P σ i) (i : Fin h) (l : Fin g) :
    ‖G.hy P i l‖ ≤ (p : ℝ) ^ (9 * ((W.index : ℝ) - 1) - k + N) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  let π : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p]) := (N : ℤ_[p]) • LinearMap.id
  have hl := ((hI.hy g h G).2.1 P hP).2.2.2.1 h π
  have h1 := hI.fld.2 g h G W _ k hW hl.1 (fun σ hσ τ hτ => by simp only [ha σ hσ τ hτ, map_add])
    (fun σ hσ i => hd σ hσ i) i l
  have h2 : G.hy (fun σ => π (P σ)) i l = G.zp (N : ℤ_[p]) * G.hy P i l := by
    rw [hl.2, Finset.sum_eq_single i (fun k _ hk => by simp [π, Ne.symm hk]) (by simp)]
    simp [π]
  have h3 : (p : ℝ) ^ (-(N : ℝ)) ≤ ‖G.zp (N : ℤ_[p])‖ := by
    have e : ‖G.zp (N : ℤ_[p])‖ = ‖((N : ℤ) : ℤ_[p])‖ := by
      rw [GF.zp, RingHom.comp_apply, G.io_norm, GaussFieldAbelConverse.GaloisRestriction.norm_zc₂, Int.cast_natCast]
    rw [e, Real.rpow_neg hp0.le, Real.rpow_natCast, ← zpow_natCast, ← _root_.zpow_neg]
    by_contra hc
    have h4 := PadicInt.norm_int_le_pow_iff_dvd.1 (not_le.1 hc).le
    have h5 : p ^ N ∣ N := by exact_mod_cast h4
    exact absurd (Nat.le_of_dvd hN h5) (not_le.2 (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))
  rw [h2, norm_mul] at h1
  have h6 := (mul_le_mul_of_nonneg_right h3 (norm_nonneg (G.hy P i l))).trans h1
  rw [Real.rpow_neg hp0.le, inv_mul_le_iff₀ (by positivity), ← Real.rpow_add hp0] at h6
  rwa [add_comm]

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def WeightZeroFormsKillEta₅AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : Pre0AtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F),
    Φ.IsGeneratedByLevelFunctions T f → Φ.MapsGeneratorsToChain₅ a T f τ → Φ.IsDeckElementOver T τ q → ∀ (i : ℕ) {ι : Type} [Fintype ι] (μ : ι → ℂ_[p])
    (l : ι → X.F → ℤ_[p]), (∀ r, IsHom p (Φ.V i) (l r)) →
    (fun v : Φ.V i => ∑ r, μ r * GaussFieldAbelConverse.zc p (l r v)) ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ (Φ.V i) 0) →
    ∀ b, ∑ r, (Φ.z 0).G.io (μ r) * (Φ.z 0).G.hy (fun δ => ![l r (q δ)]) 0 b = 0

def EtaFormsAtAllLevelsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∀ Φ : FamAtEveryPrime A, Φ.Big (ppKAtEveryPrime p) →
    ∀ (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F),
    Φ.IsGeneratedByLevelFunctions T f → Φ.MapsGeneratorsToChain₅ a T f τ → Φ.IsDeckElementOver T τ q → ∃ m1, ∀ m, m1 ≤ m → ∀ x : Φ.I m, Φ.PointTendsTo₅ m x (fun j => τ (f m j)) →
      ∀ i j b, (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) =
        - Φ.EtaCoordinateLevelZero (Φ.ancestorZero m x) a b * τ (f i j)

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem chain_apply_baseIndex₂_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A) (a : Φ.J 0) (y : ∀ l, Φ.J l → Φ.C 0)
    (hy : Φ.Chain a y) : ∀ (m : ℕ) (j : Φ.J 0), y m (Φ.ι0 m j) = y 0 j := by
  intro m
  induction m with
  | zero => intro j; rfl
  | succ m ih =>
    intro j
    change y (m + 1) ((Φ.s m).ι (Φ.ι0 m j)) = y 0 j
    rw [(hy m).2, ih]

theorem germHom_abelianisation_comp_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (hqw : TowerStabiliserGroupAtEveryPrime p) (hG : G0AtEveryPrime X) (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : Pre0AtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) (hT : Φ.IsGeneratedByLevelFunctions T f)
    (hP : Φ.MapsGeneratorsToChain₅ a T f τ) (hQ : Φ.IsDeckElementOver T τ q) (i : ℕ) : (Φ.z 0).G.IsContinuousHomOnOpenSubgroup fun σ => (Φ.M i).ab (q σ) := by
  obtain ⟨-, -, hW, -⟩ := hqw X A hG Φ a T f τ hT hP
  obtain ⟨W, -, -, -, -, hg⟩ := hW q hQ i
  exact hg _ (Φ.M i).ab fun r => isHom_mod_ab_apply₂_atEveryPrime _ r

theorem eta_coordinate_proj_atEveryPrime (hI : InAtEveryPrime p) {g h : ℕ} (G : GaussField₂ p g) (P : G.De → Fin h → ℤ_[p]) (hP : G.IsContinuousHomOnOpenSubgroup P) (r : Fin h)
    (b : Fin g) : G.hy (fun δ => ![P δ r]) 0 b = G.hy P r b := by
  let π : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 1 → ℤ_[p]) := LinearMap.pi fun _ => LinearMap.proj r
  have e : (fun δ => ![P δ r]) = fun δ => π (P δ) := by
    funext δ k
    rw [Fin.fin_one_eq_zero k]
    rfl
  rw [e, (((hI.hy g h G).2.1 P hP).2.2.2.1 1 π).2 0 b]
  rw [Finset.sum_eq_single r]
  · simp [π]
  · intro i' _ hi'
    simp [π, Ne.symm hi']
  · intro h'; exact absurd (Finset.mem_univ r) h'

theorem eta_level_zero_eq_mul₂_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (hb0 : AncestorLimitsBaseLevelAtEveryPrime p) (Φ : FamAtEveryPrime A) (a : Φ.J 0) (u : Φ.I 0)
    (y : Φ.J 0 → Φ.C 0) (hat : Φ.PointTendsTo₅ 0 u y) (h1 : y a = 1) (j b : Φ.J 0) :
    Φ.EtaCoordinateLevelZero u j b = Φ.EtaCoordinateLevelZero u a b * y j := by
  obtain ⟨hA, -, -, -, -, -, h0⟩ := hb0 X A Φ
  have ht := ((hA 0 u).2.2.1 a y hat h1).2.1 j b
  have e : (fun t => Φ.Y 0 u t j b) = fun _ => Φ.EtaCoordinateLevelZero u j b := funext fun t => (h0 u).2.1 t j b
  rw [e] at ht
  exact tendsto_const_nhds_iff.1 ht

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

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

theorem form_iterated_inclusion_atEveryPrime (i : ℕ) : ∀ n j a, form ((Φ.z (i + n)).c (ppιAtEveryPrime Φ i n j)) a = form ((Φ.z i).c j) (ppπAtEveryPrime Φ i n a)
  | 0, _, _ => rfl
  | n + 1, j, a => by
    change form ((Φ.z (i + n + 1)).c ((Φ.s (i + n)).ι (ppιAtEveryPrime Φ i n j))) a = _
    rw [(Φ.s (i + n)).hc, form_iterated_inclusion_atEveryPrime i n j]
    rfl

theorem abelianisation_eq_iterated_proj_atEveryPrime (i : ℕ) : ∀ n, ∀ v ∈ Φ.V (i + n), (Φ.M i).ab v = ppπAtEveryPrime Φ i n ((Φ.M (i + n)).ab v)
  | 0, _, _ => rfl
  | n + 1, v, hv => by
    have hv' : v ∈ Φ.V (i + n) := (((Φ.s (i + n)).hV v).1 hv).1
    rw [abelianisation_eq_iterated_proj_atEveryPrime i n v hv', (Φ.s (i + n)).hπ v hv]
    rfl

theorem norm_iterated_fieldMap_atEveryPrime (i : ℕ) : ∀ n a, ‖ppφAtEveryPrime Φ i n a‖ = ‖a‖
  | 0, _ => rfl
  | n + 1, a => by
    change ‖(Φ.s (i + n)).φ (ppφAtEveryPrime Φ i n a)‖ = _
    rw [(Φ.s (i + n)).φ_norm, norm_iterated_fieldMap_atEveryPrime i n a]

theorem iterated_fieldMap_baseFieldMap_atEveryPrime (i : ℕ) : ∀ n a, ppφAtEveryPrime Φ i n (Φ.φ0 i a) = Φ.φ0 (i + n) a
  | 0, _ => rfl
  | n + 1, a => by
    change (Φ.s (i + n)).φ (ppφAtEveryPrime Φ i n (Φ.φ0 i a)) = (Φ.s (i + n)).φ (Φ.φ0 (i + n) a)
    rw [iterated_fieldMap_baseFieldMap_atEveryPrime i n a]

theorem baseFieldMap_apply_constant_atEveryPrime : ∀ l c, Φ.φ0 l ((Φ.z 0).G.io c) = (Φ.z l).G.io c
  | 0, _ => rfl
  | l + 1, c => by
    change (Φ.s l).φ (Φ.φ0 l ((Φ.z 0).G.io c)) = _
    rw [baseFieldMap_apply_constant_atEveryPrime l c, (Φ.s l).mapCompEmbedding]

theorem norm_baseFieldMap_atEveryPrime : ∀ l a, ‖Φ.φ0 l a‖ = ‖a‖
  | 0, _ => rfl
  | l + 1, a => by
    change ‖(Φ.s l).φ (Φ.φ0 l a)‖ = _
    rw [(Φ.s l).φ_norm, norm_baseFieldMap_atEveryPrime l a]

theorem pp_ancestorZero_A_atEveryPrime (i : ℕ) : ∀ n (x : Φ.I (i + n)), Φ.ancestorZero (i + n) x = Φ.ancestorZero i (ppAAtEveryPrime Φ i n x)
  | 0, _ => rfl
  | n + 1, x => by
    change Φ.ancestorZero (i + n) (Φ.par (i + n) x) = _
    rw [pp_ancestorZero_A_atEveryPrime i n]
    rfl

theorem chain_iterated_inclusion_atEveryPrime {a : Φ.J 0} {y : ∀ l, Φ.J l → Φ.C 0} (hy : Φ.Chain a y) (i : ℕ) :
    ∀ n j, y (i + n) (ppιAtEveryPrime Φ i n j) = y i j
  | 0, _ => rfl
  | n + 1, j => by
    change y (i + n + 1) ((Φ.s (i + n)).ι (ppιAtEveryPrime Φ i n j)) = _
    rw [(hy (i + n)).2, chain_iterated_inclusion_atEveryPrime hy i n j]

theorem at_iterated_parent_atEveryPrime (hb0 : AncestorLimitsBaseLevelAtEveryPrime p) (i : ℕ) : ∀ n (x : Φ.I (i + n)) (y : Φ.J (i + n) → Φ.C 0),
    Φ.PointTendsTo₅ (i + n) x y → Φ.PointTendsTo₅ i (ppAAtEveryPrime Φ i n x) fun j => y (ppιAtEveryPrime Φ i n j)
  | 0, _, _, h => h
  | n + 1, x, y, h => by
    obtain ⟨-, -, hS, -⟩ := hb0 X A Φ
    exact at_iterated_parent_atEveryPrime hb0 i n (Φ.par (i + n) x) _ ((hS (i + n) x).2.1 y h)

theorem tendsto_eta_sub_iterated_parent_atEveryPrime (hb0 : AncestorLimitsBaseLevelAtEveryPrime p) (i : ℕ) : ∀ n (x : Φ.I (i + n)) j b,
    Tendsto (fun t => Φ.Y (i + n) x t (ppιAtEveryPrime Φ i n j) b - ppφAtEveryPrime Φ i n (Φ.Y i (ppAAtEveryPrime Φ i n x) t j b)) NonprincipalUltrafilter (𝓝 0)
  | 0, x, j, b => by simp [ppιAtEveryPrime, ppφAtEveryPrime, ppAAtEveryPrime]
  | n + 1, x, j, b => by
    obtain ⟨-, -, hS, -⟩ := hb0 X A Φ
    have h1 := (hS (i + n) x).1 (ppιAtEveryPrime Φ i n j) b
    have h2 := tendsto_eta_sub_iterated_parent_atEveryPrime hb0 i n (Φ.par (i + n) x) j b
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

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Classical in
theorem etaBoundProperty_of_etaFormsAtAllLevels_atEveryPrime (hI : InAtEveryPrime p) (hdec : WeightZeroOneDecompositionAtEveryPrime p) (hb0 : AncestorLimitsBaseLevelAtEveryPrime p) (hqw : TowerStabiliserGroupAtEveryPrime p) (hx1 : WeightZeroFormsKillEta₅AtEveryPrime p)
    (hc : EtaFormsAtAllLevelsAtEveryPrime p) : EtaBoundPropertyAtEveryPrime p := by
  intro X A hG
  refine ⟨ppKAtEveryPrime p, fun Φ hB a T f τ q hT hP hQ => ?_⟩
  obtain ⟨m1, hm1⟩ := hc X A hG Φ hB a T f τ q hT hP hQ
  have hch := hP.2.2
  obtain ⟨hA, -, -, -, hreps, -, -⟩ := hb0 X A Φ
  have hw : ∀ (i : ℕ) (c : Fin (Φ.M i).h → ℂ_[p]), (Φ.M i).FormHasWeight 0 c → ∀ b,
      (Φ.z 0).G.frm c (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) = 0 := by
    intro i c hc b
    have hg := germHom_abelianisation_comp_atEveryPrime hqw hG Φ a T f τ q hT hP hQ i
    have h := hx1 X A hG Φ a T f τ q hT hP hQ i c (fun r v => (Φ.M i).ab v r) (fun r => isHom_mod_ab_apply₂_atEveryPrime _ r)
      (Submodule.subset_span (by
        have hc' : (fun v : (Φ.M i).V => form c ((Φ.M i).ab v)) ∈ HomsOfWeight₂ p X.ρ (Φ.M i).V 0 := hc
        convert hc' using 2 with v
        simp only [form]
        exact Finset.sum_congr rfl fun r _ => mul_comm _ _)) b
    rw [← h]
    simp only [GF.frm]
    exact Finset.sum_congr rfl fun r _ =>
      congrArg ((Φ.z 0).G.io (c r) * ·) (eta_coordinate_proj_atEveryPrime hI (Φ.z 0).G (fun σ => (Φ.M i).ab (q σ)) hg r b).symm
  refine ⟨⟨m1, fun m hm x hx => ?_⟩, ?_⟩
  · have hy1 : τ (f m (Φ.ι0 m a)) = 1 := (hch m).1.1
    have e0 : (fun j => τ (f m (Φ.ι0 m j))) = fun j => τ (f 0 j) :=
      funext (chain_apply_baseIndex₂_atEveryPrime Φ a (fun l j => τ (f l j)) hch m)
    have hat0 : Φ.PointTendsTo₅ 0 (Φ.ancestorZero m x) (fun j => τ (f 0 j)) :=
      (congrArg (Φ.PointTendsTo₅ 0 (Φ.ancestorZero m x)) e0).mp ((hA m x).2.2.1 a _ hx hy1).2.2.2
    have hE := eta_level_zero_eq_mul₂_atEveryPrime hb0 Φ a (Φ.ancestorZero m x) _ hat0 (hch 0).1.1
    funext i b
    obtain ⟨L, hL⟩ := (hdec.1 X (Φ.M 0) (Φ.z 0) (Φ.full 0)).2.2
    have hcl : (Φ.z 0).Cl (Φ.x0 (Φ.ancestorZero m x)) :=
      hreps.1 _ (Finset.mem_image_of_mem Φ.x0 (Finset.mem_univ _))
    obtain ⟨-, -, -, -, -, -, -, -, hx2⟩ := hI.cl X (Φ.M 0) (Φ.z 0)
    have h1 := hL _ (Φ.z 0).G (fun i => (Φ.z 0).eta (Φ.x0 (Φ.ancestorZero m x)) i b)
      (fun c hc => (hx2 _ hcl).2.2.1 c hc b) i
    have hneg : ∀ (c : Fin (Φ.M 0).h → ℂ_[p]), (Φ.z 0).G.frm c
        (fun i => - (Φ.z 0).G.hy (fun δ => (Φ.M 0).ab (q δ)) i b) =
        - (Φ.z 0).G.frm c (fun i => (Φ.z 0).G.hy (fun δ => (Φ.M 0).ab (q δ)) i b) := fun c => by
      simp only [GF.frm, mul_neg, Finset.sum_neg_distrib]
    have h2 := hL _ (Φ.z 0).G (fun i => - (Φ.z 0).G.hy (fun δ => (Φ.M 0).ab (q δ)) i b)
      (fun c hc => by rw [hneg, hw 0 c hc b, neg_zero]) i
    show _ = - (Φ.z 0).G.hy (fun δ => (Φ.M 0).ab (q δ)) i b
    rw [h1, h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hneg, hm1 m hm x hx 0 j b, neg_mul, neg_neg, ← hE j b]
    rfl
  · obtain ⟨h1, x', -, hx'⟩ := (hch m1).1
    have hE := ((hA m1 x').2.2.1 a _ hx' h1).1
    refine ⟨Φ.ancestorZero m1 x', hE, fun i => ⟨fun j b => hm1 m1 le_rfl x' hx' i j b, ?_⟩⟩
    intro 𝒴 hEv l φ hl hφ b
    obtain ⟨la, hla⟩ := (hdec.1 X (Φ.M i) (Φ.z i) (Φ.full i)).1 (φ : Φ.V i → ℂ_[p]) φ.2
    let φj : Fin ((Φ.M i).d + 1) → ContinuousPadicComplexHoms p (Φ.V i) := fun j =>
      ⟨fun v => form ((Φ.z i).c j) ((Φ.M i).ab v), by
        obtain ⟨H, -, -, he⟩ := (Φ.z i).c_wt j
        exact he.1⟩
    have hY : 𝒴 φ = ∑ j, la j • τ (f i j) := by
      have hk := eq_zero_on_span_weightZero_atEveryPrime 𝒴 hEv.1 (φ - ∑ j, la j • φj j) (by
        convert hla using 1
        funext v
        simp [φj])
      rw [map_sub, map_sum, sub_eq_zero] at hk
      rw [hk]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hEv.2 j (φj j) fun v => rfl]
    have hg := germHom_abelianisation_comp_atEveryPrime hqw hG Φ a T f τ q hT hP hQ i
    have hx := hx1 X A hG Φ a T f τ q hT hP hQ i (ι := Option (Fin ((Φ.M i).d + 1) × Fin (Φ.M i).h))
      (fun o => o.elim 1 fun jr => -(la jr.1 * (Φ.z i).c jr.1 jr.2))
      (fun o => o.elim l fun jr v => (Φ.M i).ab v jr.2)
      (fun o => by
        cases o with
        | none => exact hl
        | some jr => exact isHom_mod_ab_apply₂_atEveryPrime _ jr.2)
      (by
        convert hla using 1
        funext v
        simp only [Fintype.sum_option, Option.elim, Fintype.sum_prod_type, one_mul, form, hφ,
          Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
        congr 1
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring) b
    simp only [Fintype.sum_option, Option.elim, Fintype.sum_prod_type, map_one, one_mul] at hx
    have e1 : (Φ.z 0).G.hy (fun δ => ![l (q δ)]) 0 b = ∑ j, (Φ.z 0).G.io (la j) *
        (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) := by
      rw [eq_neg_of_add_eq_zero_left hx]
      simp only [GF.frm, map_neg, map_mul, neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      rw [eta_coordinate_proj_atEveryPrime hI (Φ.z 0).G (fun σ => (Φ.M i).ab (q σ)) hg r b]
      ring
    rw [e1, hY, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hm1 m1 le_rfl x' hx' i j b, Algebra.smul_def]
    show _ = _ * ((Φ.z 0).G.io (la j) * _)
    ring

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {Φ : FamAtEveryPrime A}

theorem coeff_iterated_inclusion_eq_sum₂_atEveryPrime (i n : ℕ) (j : Φ.J i) (r : Fin (Φ.M (i + n)).h) :
    (Φ.z (i + n)).c (ppιAtEveryPrime Φ i n j) r = ∑ r', GaussFieldAbelConverse.zc p (ppπAtEveryPrime Φ i n (Pi.single r 1) r') * (Φ.z i).c j r' := by
  rw [← form_pi_single_one₃ ((Φ.z (i + n)).c (ppιAtEveryPrime Φ i n j)) r, form_iterated_inclusion_atEveryPrime]
  rfl

theorem norm_coeff_iterated_inclusion_le_atEveryPrime (i n : ℕ) (j : Φ.J i) (r : Fin (Φ.M (i + n)).h) :
    ‖(Φ.z (i + n)).c (ppιAtEveryPrime Φ i n j) r‖ ≤ ∑ r', ‖(Φ.z i).c j r'‖ := by
  rw [coeff_iterated_inclusion_eq_sum₂_atEveryPrime]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r' _ => ?_)
  rw [norm_mul, AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂]
  exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)

theorem form_eta_iterated_eq_baseFieldMap_atEveryPrime (hI : InAtEveryPrime p) (hqw : TowerStabiliserGroupAtEveryPrime p) (hG : G0AtEveryPrime X) (a : Φ.J 0) (T : Pre0AtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) (hT : Φ.IsGeneratedByLevelFunctions T f)
    (hP : Φ.MapsGeneratorsToChain₅ a T f τ) (hQ : Φ.IsDeckElementOver T τ q) (i k : ℕ) (j : Φ.J i) (b : Φ.J 0) :
    (Φ.z (i + k)).G.frm ((Φ.z (i + k)).c (ppιAtEveryPrime Φ i k j))
      (fun r => Φ.φ0 (i + k) ((Φ.z 0).G.hy (fun δ => (Φ.M (i + k)).ab (q δ)) r b)) =
    Φ.φ0 (i + k) ((Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b)) := by
  have hg := germHom_abelianisation_comp_atEveryPrime hqw hG Φ a T f τ q hT hP hQ (i + k)
  have hlin := ((hI.hy _ _ (Φ.z 0).G).2.1 _ hg).2.2.2.1 _ (ppπAtEveryPrime Φ i k)
  obtain ⟨-, -, hW, -⟩ := hqw X A hG Φ a T f τ hT hP
  obtain ⟨W, hW1, ⟨S, hS, hS'⟩, -⟩ := hW q hQ (i + k)
  have hgerm := ((hI.hy _ _ (Φ.z 0).G).2.1 _ hlin.1).2.1 (fun δ => (Φ.M i).ab (q δ))
    ⟨S, hS, fun σ hσ => abelianisation_eq_iterated_proj_atEveryPrime i k _ ((hW1 σ).1 (hS' σ hσ)).2⟩
  rw [hgerm.2]
  simp only [GF.frm, map_sum, map_mul, baseFieldMap_apply_constant_atEveryPrime, hlin.2, Finset.mul_sum, GF.zp, RingHom.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_iterated_inclusion_eq_sum₂_atEveryPrime, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [map_mul]
  ring

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {Φ : FamAtEveryPrime A}

theorem ancestor_of_parent_ancestor_atEveryPrime {m l : ℕ} {x : Φ.I (m + 1)} {x' : Φ.I l} (h : Φ.IsAncestor₅ (Φ.par m x) l x') : Φ.IsAncestor₅ x l x' := by
  induction h with
  | refl => exact FamAtEveryPrime.IsAncestor₅.step m x FamAtEveryPrime.IsAncestor₅.refl
  | step l x' _ ih => exact FamAtEveryPrime.IsAncestor₅.step l x' ih

theorem ancestor_iterated_parent₂_atEveryPrime (l : ℕ) : ∀ n (x : Φ.I (l + n)), Φ.IsAncestor₅ x l (ppAAtEveryPrime Φ l n x)
  | 0, _ => FamAtEveryPrime.IsAncestor₅.refl
  | n + 1, x => ancestor_of_parent_ancestor_atEveryPrime (m := l + n) (x := x) (ancestor_iterated_parent₂_atEveryPrime l n _)

theorem exists_ancestor_succ_parent_eq₄_atEveryPrime {m l : ℕ} {x : Φ.I m} {x' : Φ.I l} (h : Φ.IsAncestor₅ x l x') (hl : l < m) :
    ∃ x'', Φ.IsAncestor₅ x (l + 1) x'' ∧ Φ.par l x'' = x' := by
  cases h with
  | refl => exact absurd hl (lt_irrefl _)
  | step _ x'' h => exact ⟨x'', h, rfl⟩

theorem ancestor_map_of_parent_comm₃_atEveryPrime {i m l : ℕ} {T : ∀ l, Φ.I l → Φ.I l}
    (hT : ∀ l, i ≤ l → ∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x')) {x : Φ.I m} {x' : Φ.I l}
    (h : Φ.IsAncestor₅ x l x') : i ≤ l → Φ.IsAncestor₅ (T m x) l (T l x') := by
  induction h with
  | refl => exact fun _ => FamAtEveryPrime.IsAncestor₅.refl
  | step l x' _ ih =>
    intro hl
    rw [← hT l hl]
    exact FamAtEveryPrime.IsAncestor₅.step l _ (ih (by omega))

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Pp

end
