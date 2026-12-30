import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GlobalRankOne
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Characters.Global.Measure
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))}

variable (P t) in
theorem Places.exists_vectors (hK : Ground B K) (hz : IsStd B z) :
    ∃ (L : P.Legs t) (E : PField p) (_ : FiniteDimensional ℚ_[p] E) (u : WeightSign B), (∀ v, P.F v ≤ E) ∧ L.HasVectors z u E := by
  obtain ⟨𝔰, hΩ⟩ : ∃ 𝔰 : Fam.Source B, ∀ g ∈ half B t, (halfSystemType B t).Ω g = -𝔰.𝔭.Ω t := by
    obtain ⟨𝔰⟩ := Fam.nonempty_source B
    exact ⟨𝔰, fun g => period_eq_neg 𝔰.ι_eq ⟨⟨B.root, IntermediateField.mem_adjoin_simple_self ℚ B.root⟩, Subtype.ext B.root_sq⟩ (𝔰.param t)⟩
  obtain rfl : z = 𝔰.𝔈.toRoots := (exists_isStd B).unique hz fun n => by rw [𝔰.Q.ζ_eq, ← 𝔰.ι_eq]; rfl
  obtain ⟨N, _, hN : N.fixingSubgroup = _⟩ := Zeta.exists_field (GlobalRankOne.fixed_open hK)
  have le : B.F₀ ≤ N := fun x h => (InfiniteGalois.fixedField_fixingSubgroup N).le fun g => (GlobalRankOne.fixed_le hK (hN.le g.2)).2 ⟨x, h⟩
  obtain ⟨_, _⟩ : ∃ _ : Algebra B.F₀ N, IsScalarTower B.F₀ N Qb := letI := (IntermediateField.inclusion le).toAlgebra; ⟨this, .of_algebraMap_eq' rfl⟩
  obtain ⟨X, hX⟩ := Op.exists_along (K := N) (𝒦 := P.F) (g := fun v => toAbsoluteGalois p (P.g v)) 𝔰 P.mem
    (fun v s => by rw [hN, GlobalRankOne.decompositionEmbedding_toAbsoluteGalois, GlobalRankOne.mem_fixed hK, P.fld]) (hN ▸ GlobalRankOne.rep hK P)
  obtain ⟨ζ, hζ⟩ := GlobalRankOne.exists_root hK hN
  choose 𝒢 _ _ _ A using fun v => Rec.exists_ab (K := P.F v) (by have := B.seven_le; omega) ⟨_, hζ.map_of_injective ((X.π v).comp (algebraMap N _)).injective⟩
  have F v := have := (P.list v).quad; 𝔰.F (P.F v)
  have c v := (nonempty_cover (F v) B.seven_le (P.list v)).some
  have U v := (Rec.LF.nonempty_unif (p := p) (K := P.F v)).some
  replace A v := (A v).some
  obtain ⟨u, hu⟩ := GlobalRankOne.exists_meas F hX hN (GlobalRankOne.fixed_le hK) hΩ
  refine ⟨⟨𝒢, A, U, fun v => (c v).G, fun v => (c v).v t, fun v => (c v).base t, fun v => let ⟨r, b, h, k⟩ := (c v).ind; ⟨2, r, b, _, h, k t⟩⟩,
    ⨆ v, P.F v, inferInstance, u, le_iSup _, 0, fun S hS q q' φ φ' _ lt off fr fr' => ?_⟩
  obtain ⟨μ, hμ⟩ := hu S hS q q' φ φ' (fun h => (off _ h).1 rfl) (fun h => (off _ h).2 rfl) lt.ne fr fr'
  let e : Rec.Pole p (Op.Idx F 1) ≃ ∀ v, Rec.Pole p (Fin (P.a v)) := .trans
    ⟨fun α v => Loc.subPole (fun i => (⟨v, i⟩ : Op.Idx F 1)) α, fun a => ⟨fun i => (a i.1).e i.2, fun i => (a i.1).pos i.2⟩, fun _ => rfl, fun _ => rfl⟩
    (.piCongrRight fun v => (c v).e)
  let ε : Op.Witt p := ∏ v, (((c v).sign t : ℤ) : Op.Witt p)
  refine ⟨fun a => (μ (e.symm a)).sum fun y m => (ε * m).1 • LinearMap.proj (Op.recip N y).1, fun a f _ => ?_, fun χ k ψ l j hχ sm alg cr hψ hl => ?_⟩
  · have m (x : Op.Witt p) := GlobalRankOne.witt_le (⨆ v, P.F v) x.2
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    exact ⟨fun r h => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (h 1 (one_mem _))) fun y _ =>
      (norm_mul_le_of_le (m _).2 (h _ (hN.le (Op.recip N y).2))).trans_eq (one_mul _), fun h => sum_mem fun y _ => mul_mem (m _) (h _ (hN.le (Op.recip N y).2))⟩
  obtain ⟨pos, H⟩ := hμ χ k hχ sm alg cr
  let b v := Units.mk0 _ (zpow_ne_zero (j v) (U v).ne)
  have V v := GlobalRankOne.vec_eq (c v) (pos v) (GlobalRankOne.eq_on_art (A := A v) (ψ := ψ v) fun x =>
    (hX.idelic_inc (χ := χ) (by rw [hN]; exact { hχ with unr := by simp }) v x).trans ((congrArg χ (GlobalRankOne.decompositionEmbedding_toAbsoluteGalois _ _)).trans (hψ v _).symm)) (hl v).1 (hl v).2 (b v)
  refine (e.hasSum_iff.1 (GlobalRankOne.hs_congr (H fun v => Matrix.GeneralLinearGroup.scalar _ (b v)) (fun α => .symm ?_) rfl)).tsum_eq
  refine (congrArg₂ (· * ·) (Finset.prod_congr rfl fun v _ => V v _) (?_ : _ = (∏ v, (((c v).sign t : ℤ) : ℂ_[p])) * (μ α).sum fun y m => m * χ (Op.recip N y))).trans ?_
  · simp [Finsupp.sum, Finset.mul_sum, ε, mul_assoc]
  rw [← mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
  refine congrArg _ (Finset.prod_congr rfl fun v _ => ?_)
  rw [mul_right_comm, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]; rfl

end ArtinSoluble.L.CharacterCase
