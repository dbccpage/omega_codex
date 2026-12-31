import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CentreOrder.GeneralTwists
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.WeightSum
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.Lw
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.L.Op (Witt)
open Gal (wildLev frob tau)
open Pat (OO)
open scoped An

open RankInduction₂ (DistinguishedWildPrimes WildPrime 𝕋 high epow uT)
open Gal (Dec)
open EF.Companions₂ (HasOrderLEAlong CompleteFieldOverPadicComplex restrictToBase)
variable {p n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W]
  [Ints p W] [Fits p W] {X : Rat.Ctx W A} {𝔨 : GlobalChoices₂ D.B} {𝔬 : FieldChoices 𝔨 X.𝔱.𝔫} {k : Kind (OO W) D} {u : DistinguishedWildPrimes D} (σ : Site k u) {C : CompleteFieldOverPadicComplex p}
  [CommRing R] [IsCNL R] [IsDomain R] [PComplete p R] [Algebra (OO W) R] [Module.Finite (OO W) R]
variable [CharZero C] [Algebra (OO W) C] {N : Num (OO W) C} {σ} {P : Pt S N X.B} {i : Fin D.N} {b e j : ℤ}

scoped instance (priority := high) z2 : Algebra (Z2 p) N.Λ := (((MC.const W N.Λ).comp (algebraMap (Witt p) W)).comp (algebraMap _ _)).toAlgebra

theorem gauss (H : Real C X 𝔬 k) (P : Pt S N X.B) : Gauss W P.ι :=
  ⟨fun _ => rfl, P.point, fun a => (P.ι_eq _).trans (H.const a), fun a b h => Subtype.ext ((P.ι_eq a).symm.trans (h.trans (P.ι_eq b)))⟩

theorem vals (H : Real C X 𝔬 k) (n) : ∀ᶠ S in high A, ∀ (N : Num (OO W) C) (x : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] N.Λ),
    RegAt ((sheet X.𝔜 S n).comap (plainToLadder _ D n)) (RingHom.ker x) → Nonempty (Val S 𝔬 k x) := by
  filter_upwards [TrivialZeroProductFormula.simple H.inp H.ctx.under n, exists_above_pt X.𝔜 n, ((X.𝔜.base 0 n).eventually_isUnobstructed.and JetLifting.far_based).filter_mono (inf_le_left : high A ≤ _)] with S a ab U N x r
  obtain ⟨h, ab⟩ := ab N.E x N.normal (isLocal x) r
  exact exists_val (a ..) U.1 U.2 ab

theorem collisionCount_eq (c : Test σ P i b) (hb : D.h 0 + 2 ≤ b) (e0 : 0 ≤ e) (h : c.first → 2 * D.h 0 + 2 ≤ e) : EF.Companions₂.collisionCount k.t (c.m · + e) D.h = 0 := by
  refine Finset.sum_eq_zero fun a _ => if_neg fun ⟨s, m⟩ => ?_
  obtain ⟨j, -, t⟩ := c.sum
  have := abs_le.1 (abs_h a)
  have := abs_le.1 (abs_h j)
  have mv := c.moving
  split_ifs at mv t with f
  · have := h f
    exact (t.trans s.symm).not_lt (Finset.sum_lt_sum_of_nonempty ⟨σ.v.K.val, Finset.mem_univ _⟩ fun _ _ => by dsimp only; omega)
  · obtain ⟨x, n, _⟩ := mv
    have : c.m x + e + D.h a ≤ 0 := m x n
    omega

theorem collisionCount_le (c : Test σ P i b) (hb : D.h 0 + 2 ≤ b) : EF.Companions₂.collisionCount k.t (c.m · + 0) D.h ≤ c.first.toNat := by
  cases f : c.first
  · exact (collisionCount_eq c hb le_rfl (by simp [f])).le
  · exact EF.Companions₂.collisionCount_le_one (StrictAnti.injective fun a b l => by have := h_gap (D := D) 0 a b l; omega)

theorem isTest {d j Q} {σ : Site (⟨d, 𝔨.s, j, Q⟩ : Kind (OO W) D) u} (c : Test σ P i b) (hb : D.h 0 + 2 ≤ b) (hb' : An.bound D.h ≤ b) (e0 : 0 ≤ e) {o}
    (h : EF.Companions₂.collisionCount 𝔨.s (c.m · + e) D.h ≤ o) : IsTest σ P.ι P.a e c.γ o :=
  ⟨fun s m => by have := c.rigid s m; omega, c.np hb, h, c.centre.imp fun j h => ⟨if c.first then 0 else 1, fun w => by
    rw [RingHom.comp_apply, P.ι_eq, h.2, pow_ite, zpow_zero, zpow_one]⟩⟩

theorem twists_self (y : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] R) : Twists W u (OrdinaryZero.sgn k 0) ((uP (OO W) D Empty n).map (y.comp (toK _ D Empty n))) ((uP (OO W) D Empty n).map y) := by
  rw [NearRatio.map_comp_toK]
  exact ⟨rfl, fun _ => ⟨1, (one_smul R _).symm⟩, fun _ => ⟨1, (one_smul R _).symm⟩, fun _ _ => by
    simp only [OrdinaryZero.sgn, neg_zero, ite_self, epow_eq, zpow_zero, Units.val_one, RingHom.map_one, one_smul]; rfl⟩

variable (𝔬) in
def Low (c : Test σ P i b) (j : ℤ) (x : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] N.Λ) : Prop := ∃ V : Val S 𝔬 k x, EF.Companions₂.Often σ.𝒯 (wildLev D.K) (𝔬.X ⊔ S) fun T r =>
  HasOrderLEAlong (𝔬.M σ.v) (twistedWeights₂ D n j) (EF.Companions₂.determinantAtP σ.v V.ρ) (r.edge k.t (𝔬.M σ.v) (twistedWeights₂ D n j) (V.Θ T)) P.ι c.γ c.first.toNat

theorem Low.centre {c : Test σ P i b} {x : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] N.Λ} (h : Low 𝔬 c j x) (H : Real C X 𝔬 k) (f) :
    Nonempty (Centre (X.zeta (EF.Companions₂.zetaOfOperator 𝔬 k.dual) k f) (σ := σ) (𝔬.M σ.v) c j x) := by
  obtain ⟨d, t, _, Q⟩ := k
  obtain rfl : Q = _ := H.X_eq
  obtain ⟨V, h⟩ := h
  exact ⟨{ z2 := fun a => (P.ι_eq _).symm.trans (((gauss H P).pt.z2 a).trans (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C _).symm)
           Θ := V.Θ, val := ⟨V.h, V.ab, fun T l => TrivialZeroProductFormula.meas_eq X V.sys (by rw [TrivialZeroProductFormula.zetaOfOperator_X]; exact l.le)⟩, ρ := V.ρ, ρ_eq := V.ρ_eq
           norm := fun T T' l d _ => V.norm T d.le T' l, ω := V.ω σ, ω_eq := rfl, low := h }⟩

theorem low (H : Real C X 𝔬 k) (σ : Site k u) : ∀ᶠ S in high A, ∃ Y : Set _, Y.Countable ∧ ∀ (N : Num (OO W) C) (P : Pt S N X.B), IsGen S X.B Y P.a →
    ∀ᶠ b in atTop, ∀ i (c : Test σ P i b), Low 𝔬 c 0 (P.a.comp (toK _ D Empty _)) := by
  obtain ⟨_⟩ := H.big
  have fx := H.X_eq ▸ H.fixed
  obtain ⟨d, t, _, Q⟩ := k
  obtain rfl : t = _ := H.t
  filter_upwards [leg σ C H.inp H.ctx.under fx σ.dirs, vals H (2 * D.b)] with S h val
  refine h.imp fun Y => .imp_right fun h N P g => ?_
  have L := h N.Λ P.ι P.a (gauss H P) g.le g.out
  obtain ⟨V⟩ := val N _ L.reg
  filter_upwards [eventually_ge_atTop (D.h 0 + 2), eventually_ge_atTop (An.bound D.h)] with b hb hb' i c
  rw [Low, show twistedWeights₂ D (2 * D.b) 0 = (D.h · + 0) by ext; simp [twistedWeights₂]]
  exact ⟨V, (L.low V V 0 (twists_self _)).2 c.dir (isTest c hb hb' le_rfl (collisionCount_le c hb))⟩

theorem map_sub' (x : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] R) {c m} (l : c + m ≤ n) : (uP (OO W) D Empty m).map (x.comp (subSolutionHom _ D n c m)) = ((uP (OO W) D Empty n).map x).sub c m := by
  rw [JetLifting.map_comp, NearRatio.map_subSolutionHom l]; exact Pl.sub_map x.toRingHom ⟨(isLocal x).1⟩ _

theorem ω_mul {a c} (e : a + 1 + (c + 1) = n + 1) {x : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] R} (V : Val S 𝔬 k x) (V₁ : Val S 𝔬 k (x.comp (subSolutionHom _ D n 0 a)))
    (V₂ : Val S 𝔬 k (x.comp (subSolutionHom _ D n (a + 1) c))) : EF.Companions₂.determinantAtP σ.v V.ρ = algebraMap R (𝕆 R) (V₂.ω σ * V₁.ω σ).1 := by
  obtain ⟨s, hs⟩ := Blk.recip_surjective (primeUnit₂ : σ.v.Kˣ)
  refine congrArg (algebraMap R (𝕆 R)) ((V.ω_eq σ hs).trans ?_)
  have key {c m} (l : c + m ≤ n) (g) (f : Fin (m + 1) → Fin (n + 1)) (h : ∀ i, (f i).1 = c + i) :
      ∏ i, x ((uP (OO W) D Empty n).δ u g (f i)) = ∏ i, x.comp (subSolutionHom _ D n c m) ((uP (OO W) D Empty m).δ u g i) := by
    obtain rfl : f = RankInduction₂.sh c := funext fun i => Fin.ext ((h i).trans (RankInduction₂.Summands₂.sh_val l i).symm)
    exact congrArg (fun P : Pl D Empty m R => ∏ i, P.δ u g i) (map_sub' x l).symm
  rw [Units.val_mul, V₁.ω_eq σ hs, V₂.ω_eq σ hs, ← Fin.prod_congr' _ e, Fin.prod_univ_add, mul_comm]
  exact congrArg₂ (· * ·) (key (by omega) _ _ fun _ => rfl) (key (by omega) _ _ fun _ => by simp)

theorem wts_cast_append (i) : twistedWeights₂ D (2 * D.b + 2 * D.b + 1) j (Fin.cast (n := 2 * D.b + 1 + (2 * D.b + 1)) (by omega) i) = Fin.append (D.h · + |j|) (D.h · + 0) i := by
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left, OrdinaryZero.twistedWeights_eq_ite]; exact if_pos i.is_le
  | right i => rw [Fin.append_right, OrdinaryZero.twistedWeights_eq_ite, Fin.val_cast, Fin.val_natAdd, if_neg (by omega), Const.h]; push_cast; ring

theorem witt_local (f : Witt p →+* R) : IsLocalHom f := let _ := f.toAlgebra; inferInstanceAs (IsLocalHom (algebraMap (Witt p) R))

theorem low₂ (H : Real C X 𝔬 k) (σ : Site k u) : ∀ᶠ S in high A, ∃ Y : Set _, Y.Countable ∧ ∀ (N : Num (OO W) C) (P : Pt S N X.B) (y),
    IsGen S X.B Y P.a → IsGen S X.B Y y → y.comp (comps _ D _) = P.a.comp (comps _ D _) → ∀ (j : ℤ) (z'), 2 * D.h 0 + 2 ≤ OrdinaryZero.sgn k j →
    Linked (E := N.E) X.𝔜 S u j y (P.z.comp (toK _ D Empty _)) z' → ∀ᶠ b in atTop, ∀ i (c : Test σ P i b), Low 𝔬 c j z' := by
  obtain ⟨_⟩ := H.big
  have fx := H.X_eq ▸ H.fixed
  have l₁ : 0 + 2 * D.b ≤ 2 * D.b + 2 * D.b + 1 := by omega
  have l₂ : 2 * D.b + 1 + 2 * D.b ≤ 2 * D.b + 2 * D.b + 1 := by omega
  have rk : 2 * D.b + 1 + (2 * D.b + 1) = 2 * D.b + 2 * D.b + 1 + 1 := by omega
  have sg (j) : OrdinaryZero.sgn k (OrdinaryZero.sgn k j) = j := by unfold OrdinaryZero.sgn; split_ifs <;> simp
  have pr := TrivialZeroProductFormula.product H.inp H.ctx.under (n := 2 * D.b + 2 * D.b + 1) (by unfold Const.N; omega) 𝔬 k.dual rfl
  obtain ⟨d, t, _, Q⟩ := k
  obtain rfl : t = _ := H.t
  filter_upwards [leg σ C H.inp H.ctx.under fx σ.dirs, vals H (2 * D.b), vals H (2 * D.b + 2 * D.b + 1), pr] with S h val val' pr
  obtain ⟨c₀, pr⟩ := pr
  refine h.imp fun Y => .imp_right fun h N P y g₁ g₂ cp j z hj L => ?_
  have G := gauss H P
  have L₁ := h N.Λ P.ι P.a G g₁.le g₁.out
  have L₂ := h N.Λ P.ι y G g₂.le g₂.out
  have fs : z.comp (subSolutionHom _ D _ 0 (2 * D.b)) = P.a.comp (toK _ D Empty _) := L.first.trans (congrArg P.z.comp (NearRatio.toK_comp_subSolutionHom l₁))
  obtain ⟨V⟩ := val' N z L.reg
  obtain ⟨V₁⟩ := val N (z.comp (subSolutionHom _ D _ 0 _)) (by rw [fs]; exact L₁.reg)
  obtain ⟨V₂⟩ := val N _ L.reg₂
  obtain ⟨w₁, o₁⟩ := L₁.low (val N _ L₁.reg).some V₁ 0 (by rw [fs]; exact twists_self _)
  obtain ⟨w₂, o₂⟩ := L₂.low (val N _ L₂.reg).some V₂ |j| (by rw [map_sub' z l₂, OrdinaryZero.abs_eq_sgn hj, sg]; exact L.twist)
  have ch (i s) : y (σ.chr i s) = P.a (σ.chr i s) := by
    rw [Site.chr, ← diag_eq L₁.sol, ← diag_eq L₂.sol, ← OrdinaryZero.comps_c]; exact DFunLike.congr_fun cp _
  filter_upwards [eventually_ge_atTop (D.h 0 + 2), eventually_ge_atTop (An.bound D.h), eventually_ge_atTop (An.bound (D.h · + 0)),
    eventually_ge_atTop (An.bound (D.h · + |j|))] with b hb hb' b₁ b₂ i c
  have t := isTest c hb hb' (abs_nonneg j) (collisionCount_eq c hb (abs_nonneg j) fun _ => hj.trans (OrdinaryZero.abs_eq_sgn hj).ge).le
  use V
  filter_upwards [o₁ c.dir (isTest c hb hb' le_rfl (collisionCount_le c hb)), o₂ c.dir ⟨t.1, t.2, t.3, by simp only [ch]; exact t.4⟩, EF.Companions₂.eventually_deepLE_mods] with T o₁ o₂ dp
  filter_upwards [o₁, o₂] with r o₁ o₂
  obtain ⟨f₁, c₁⟩ := V₁.cont σ G w₁ (h_gap _) T dp.le _ _ r.1.isAt
  obtain ⟨f₂, c₂⟩ := V₂.cont σ G w₂ (h_gap _) T dp.le _ _ r.1.isAt
  have := witt_local ((MC.const W N.Λ).comp (algebraMap (Witt p) W))
  rw [pr N.Λ _ z _ _ _ rfl L.loc L.mem V.sysAt V₁.sysAt V₂.sysAt T dp.le, mul_right_comm _ (V₁.Θ T), ω_mul rk V V₁ V₂]
  refine order_le_add_of_mul c.rigid ((MC.const W N.Λ).comp (algebraMap (Witt p) W)) G.z2 G.witt (V₂.hasWt σ w₂) (V₁.hasWt σ w₁) rk wts_cast_append
    (fun a b l => (lt_add_of_pos_right _ two_pos).trans_le (OrdinaryZero.twistedWeights_add_two_le hj a b l)) (fun i => (one_le_bound (D.h · + 0) i).trans (add_le_add le_rfl b₁))
    (c₂.mono b₂) (c₁.mono b₁) ?_ (c₀.isUnit.map _) o₂ o₁
  rw [map_sub' z l₁, map_sub' z l₂]
  cases d; exacts [.inr rfl, .inl rfl]

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.Lw
