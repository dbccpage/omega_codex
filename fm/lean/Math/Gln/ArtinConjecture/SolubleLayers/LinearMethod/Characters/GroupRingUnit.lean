import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Primitivity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.IntegralRatio
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.UnitEquation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Density
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GaloisDataExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.CriticalPoints
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))}

theorem IsFar.isPrimitive {g : K.toSubgroup} (h : IsFar B g) (hK : Ground B K) (hT : IsLevel K T) :
    Iwasawa.IsPrimitive (Iwasawa.of W (toCl _ T g) - 1) := by
  have := System.zpFinite hT
  obtain ⟨χ, hχ⟩ := exists_crit true hK hT
  obtain ⟨f, hf⟩ := PointsOnArcs.descend hχ.toIsPt
  obtain ⟨n, q, -, -, tor⟩ := IsFiniteZpModule.exists_torus (Cl K.toSubgroup T)
  obtain ⟨i, hi⟩ : ∃ i, (q (toCl _ T g)).toAdd i ≠ 0 := Function.ne_iff.1 fun e =>
    h.inf _ _ _ _ hχ (hf g ▸ f.toMonoidHom.isOfFinOrder ((tor _).2 e))
  rw [← neg_sub, ← neg_one_mul]
  exact Iwasawa.isPrimitive_mul.2 ⟨.of_isUnit isUnit_one.neg, isPrimitive_euler W
    (l := .comp ⟨(Pi.evalAddMonoidHom (fun _ => ℤ_[p]) i).toMultiplicative, continuous_apply (A := fun _ => ℤ_[p]) i⟩ q) hi⟩

namespace Places

theorem exists_onComm (F : P.Form W T) : ∃ f : MultilinearMap ℤ (fun i : P.EmbeddingIndex => commutator (P.G i.1) →₀ ℤ) (Iwasawa W (Cl K.toSubgroup T)),
    (∀ c, f c = Gal.app F fun i => (P.glue (fun v j => (c ⟨v, j⟩).mapDomain Subtype.val) i).mapRange Int.cast Int.cast_zero) ∧
    ∀ x (h : P.IsComm x), f (fun i => .single ⟨x i, h i⟩ 1) = F (P.tup x) := by
  obtain ⟨f, e, s⟩ := Gal.exists_multilinear F
  refine ⟨(f.restrictScalars ℤ).compLinearMap fun i => Finsupp.mapRange.linearMap (Int.castAddHom _).toIntLinearMap ∘ₗ
    Finsupp.lmapDomain ℤ ℤ (fun s : P.G i.1 => B.dec (P.g i.1) s.1) ∘ₗ Finsupp.lmapDomain ℤ ℤ Subtype.val, fun c => by rw [e]; rfl, fun x h => ?_⟩
  rw [← s]; simp [tup]

theorem exists_holds (hK : Ground B K) (hW : ∀ v, Big (P.F v) W) (sm : Small B W) {u : Bool → WeightSign B} (h : ∀ t, P.HasForms W z t (u t)) (t : Bool) :
    ∃ U, IsLevel K.toSubgroup U ∧ ∀ T, Wide (halfSystemType B t) K T → U ⊆ T → P.Prim T W → P.Holds W T z t (u t) 1 := by
  classical
  obtain ⟨U, hU, r⟩ := exists_root hK hW sm h t
  refine ⟨U, hU, fun T hT sub pr d Δ hd hΔ => ?_⟩
  have := System.zpFinite hT.level
  have := Mix.Coef.dvr (p := p) (W := W)
  have := (algebraMap W (𝕌 p)).charZero
  obtain ⟨a, b, N, F, ha, hb, hF, val, μ, mon, un, van⟩ := r T hT sub d Δ hd hΔ
  have hG := (hΔ.isForm hK hT.level isBranch_one fun _ _ _ _ => rfl).mul (P.den W T a b ^ N)
  obtain ⟨f, ef, sf⟩ := exists_onComm F
  obtain ⟨g, eg, sg⟩ := exists_onComm (P := P) fun g => P.den W T a b ^ N * Δ g
  obtain ⟨x, hx, px⟩ := pr Δ hΔ
  let M : Submonoid (Iwasawa W (Cl K.toSubgroup T)) :=
    ⟨⟨{x | Iwasawa.IsPrimitive x}, fun a b => Iwasawa.isPrimitive_mul.2 ⟨a, b⟩⟩, Iwasawa.IsPrimitive.of_isUnit isUnit_one⟩
  have pd : P.den W T a b ∈ M := M.prod_mem fun v _ => M.mul_mem ((ha v).isPrimitive hK hT.level)
    (by rw [(hb v).eps, Units.val_one, map_one, map_one]; exact (hb v).isPrimitive hK hT.level)
  obtain ⟨c, hc, e⟩ := Up.exists_unit f g mon un (x := fun i => .single ⟨x i, hx i⟩ 1) (fun c => by
    rw [← van.eq_zero hK hT hd (Fin.forall_fin_two.2 ⟨hF, hG⟩) μ.isHomogeneous_homogenize (fun v j => (c ⟨v, j⟩).mapDomain Subtype.val)
      fun v i g m => by obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m); exact y.2]
    exact congrArg (MvPolynomial.eval · _) (funext (Fin.forall_fin_two.2 ⟨ef c, eg c⟩))) (by rw [sg x hx]; exact M.mul_mem (M.pow_mem pd N) px)
  refine ⟨c, hc, fun χ ψ k S ψ' y pt eq cr alg hy _ => ?_⟩
  have hχ := (crit_iff hK hT.level isBranch_one (fun _ _ _ _ => rfl) eq).2 ⟨pt, cr, S, ψ', alg⟩
  have ne : Mix.ev T W χ (P.den W T a b ^ N) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ (den_ne_zero hK hT.level ha hb hχ)
  have z := (hF.sub (hG.mul c)).app_eq_zero (fun x hx => sub_eq_zero.2 (by rw [← sf x hx, e, sg x hx])) (Mix.ev T W χ).toRingHom
    (fun v => ⟨a v, (sub_ne_zero.2 fun e => (ha v).inf _ _ _ _ hχ (by
      rw [show χ _ = 1 from Units.ext (Mix.emb.injective (((pt.ev_of (W := W) hT.level _).symm.trans e).trans (map_one _).symm))]
      exact .one)).isUnit⟩) (c := y) fun v i => by
    obtain ⟨_, -, k, -⟩ := hy v
    exact (congrArg _ (funext fun g => congrArg (· - 1) (pt.ev_of (W := W) hT.level _))).trans (k i)
  convert val χ ψ k S ψ' y pt eq cr alg hy ne using 1
  rw [map_one, div_one, eq_div_iff ne, mul_assoc]
  congr 1
  rw [eq_comm, ← sub_eq_zero, ← z, Gal.app, Gal.app, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun g _ => by simp; ring

end Places

end ArtinSoluble.L.CharacterCase
