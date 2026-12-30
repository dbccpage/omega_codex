import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.WeightCount
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.FlippedTypes
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.DeepTwists
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.InducedCriticalValue

noncomputable section
namespace ArtinSoluble.C.Crit
open scoped Mix.SpreadingBranches
open Mix Wt0 Iwasawa System Filter Topology Lines
open Z (Twist Coords)
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {fr : Frame t K} {z : P.Roots p} {k : GQ → ℤ} {χ : Twist K} {σ : Type} [Fintype σ]
  {F : Z.Flip B} {γ : Coords K σ}

theorem Data.torus (D : Data fr z) (ht : t.Good) (hK : t.Over K) (fixed : IsFixedField K.toSubgroup) (hT : IsLevel K T)
    (et : ∀ {T}, IsLevel K.toSubgroup T → (etale t T).Nonempty) (crit : t.Crit k) (wt : k 1 + k Qb.conj ≠ 0) {c : fr.Vec (IntegersOfPadicAlgCl p)} {l : Fin fr.n → 𝕌 p}
    (star : fr.IsStar z χ fun i => l i • (c i).mapRange integersEmbedding (map_zero _)) (bk : fr.BK .univ χ fun i => l i • (c i).mapRange integersEmbedding (map_zero _))
    (le : K ≤ L) {γ : Coords L σ} (tame : IsTame T γ) (hw : w ∈ etale t T) {ρ : MatRep K.toSubgroup Unit (IntegersOfPadicAlgCl p)} (eρ : ∀ g, (ρ g () ()).1 = χ g)
    {a} (ha : ∀ ξ, IsOfFinOrder ξ → ∃ v, (a, v) ∈ graph ξ ∧ HasVal t T k (χ * ξ.comp (γ.comp (Z.incl le))) t.conn v) :
    ∃ b q, C.IsTwistedSelmerDeterminant ρ T (etale t T) w c γ b ∧ a = q * b.map integersEmbedding ∧ ‖q.constantCoeff‖ = ‖∏ i, l i * (-k (embOf fr i)).toNat.factorial‖ := by
  have := zpFinite hT
  replace tame : IsTame T (γ.comp (Z.incl le)) := ⟨tame.unr.incl le, fun w hw _ hg => tame.triv w hw _ hg⟩
  obtain ⟨_, -, X, al, lv, -⟩ := ha 1 .one
  rw [show χ * (1 : P.Chars p σ).comp (γ.comp (Z.incl le)) = χ from mul_one χ] at al
  have pt := al.isPt fixed hT lv
  obtain ⟨g, g1, g2⟩ := exists_eps_eq_one_not_isOfFinOrder ht hK fixed al crit
  obtain ⟨W, _, _, _, _, _, _, _, fr', u, u', T₀, T₀', I, I', onto, avoid⟩ := D T χ g hT pt g1 g2
  choose α αD α1 αi using exists_nondeg (fr := fr) ht hK fixed al crit
  replace αi : ∀ i, χ (α i) ≠ 1 := fun i e => αi i (e ▸ .one)
  have H := critEq I I' ⟨I.zeta.level, et I.zeta.level, onto⟩ avoid (fun i => ⟨αD i, αD i⟩)
    (fun i => ⟨αi i, by rw [α1, Units.val_one, map_one]; exact mt up_one.1 (αi i)⟩) hT pt
  obtain ⟨Δ, hΔ⟩ := Gal.exists_isGal (fr.defect ht hK hT hw) (isRep_universalChar ℤ_[p] hT)
  obtain ⟨y, ey, yχ⟩ := exists_point hT pt
  obtain ⟨s, cs, hs⟩ := exists_comul ℤ_[p] hT tame.unr
  let f := (MvPowerSeries.mapAlgHom y).comp s
  obtain ⟨q, e, n⟩ := H.torus I.zeta.unit ht hK hT pt crit wt star bk tame ⟨w, hw, hΔ⟩ ha
    (b := (∏ i, l i) • (Gal.app (f ∘ Δ) fun i => (c i).mapRange MvPowerSeries.C (map_zero _)).map integersEmbedding) fun ξ => by
      rw [val, Gal.app_eq_sum (f ∘ Δ) _ fun _ => Finsupp.support_mapRange, Gal.app_eq_sum _ _ fun _ => Finsupp.support_smul.trans Finsupp.support_mapRange,
        map_sum, Finset.smul_sum, prod_mk_sum]
      refine sum_mem fun g _ => ?_
      convert (graph ξ).smul_mem (hs χ pt ξ (Δ g)) (∏ i, l i * integersEmbedding (c i (g i))) using 1
      refine Prod.ext (MvPowerSeries.ext fun m => ?_) rfl
      simp only [Finsupp.mapRange_apply, ← map_prod, Prod.smul_fst, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_map, MvPowerSeries.coeff_C_mul]
      simp [f, MvPowerSeries.mapAlgHom_apply, ey, Finset.prod_mul_distrib, mul_assoc]
  refine ⟨_, (∏ i, l i) • q, ⟨⟨_, univ K T, isRep_universalChar ℤ_[p] hT⟩, Δ, f, hΔ, fun g m => ?_, rfl⟩, by rw [e, mul_smul_comm, smul_mul_assoc], ?_⟩
  · rw [Subtype.ext ((eρ g).trans (yχ g).symm), show inK L.toSubgroup g = Z.incl le g from dif_pos (le g.2)]; simp [f, MvPowerSeries.mapAlgHom_apply, cs]
  · rw [MvPowerSeries.constantCoeff_smul, norm_smul, n, ← norm_mul, Finset.prod_mul_distrib]

theorem size_aux (n e : ℕ) (a : ℤ) (x : ℝ) : ‖(p : 𝕌 p) ^ (n * e)‖ / √p ^ (-n * (a + 2 * e)) * x = x / √p ^ (-n * a) := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  have : ‖(p : 𝕌 p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast emb, PointsOnArcs.norm_emb, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
  rw [show -n * (a + 2 * e) = -n * a + 2 * -(n * e : ℕ) by push_cast; ring, zpow_add₀ (by positivity), zpow_mul _ 2, zpow_two, Real.mul_self_sqrt p0.le,
    zpow_neg, zpow_natCast, norm_pow, this, inv_pow]
  field_simp

end ArtinSoluble.C.Crit
