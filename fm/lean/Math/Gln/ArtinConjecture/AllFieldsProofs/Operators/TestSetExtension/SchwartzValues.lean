import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.FiniteOrderCharacter
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.LocallyConstantShift
import Gln.ArtinConjecture.AllFieldsProofs.Operators.TwistedMapValue.Lemmas
import Gln.ArtinConjecture.AllFieldsProofs.Operators.UnitDeterminantTranslation.Main
import Gln.ArtinConjecture.AllFieldsProofs.Operators.OverconvergentIndicators.Lemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.IndicatorTwistValues
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op ArtinAllFieldsProofs.CentralActionTwist
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
open ArtinAllFields.Cx.Lc (IsSch)
open scoped Weak

section Sums
variable {R C A : Type} [CommRing R] [NormedField C] [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A]
  {I : Ideal R} {T : R} [Bdry.Regular I T] {c m : ℕ} {e : R → A} {t : C}

theorem conv_hasSum {α : Type} (hc : Bdry.Conv I T c e t) {x : α → Bdry I T} {y : Bdry I T} (hx : ∀ a, Bdry.Over c m (x a))
    (hy : Bdry.Over c m y) (h : Vec.Sums c x y) : HasSum (fun a => Bdry.val e t (x a)) (Bdry.val e t y) := by
  obtain ⟨M, hM⟩ := hc.exists_bound
  have t1 := hc.norm_lt
  have t0 := hc.pos
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  have lim : Tendsto (fun j : ℕ => |M| * ‖t‖ ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg t) t1).const_mul |M|
  obtain ⟨j, hj⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  filter_upwards [h j] with s hs
  have oz : Bdry.Over c m (y - ∑ a ∈ s, x a) := hy.sub (Bdry.Over.sum s fun a _ => hx a)
  have e1 := hc.val_inv_pow_mul oz j
  have e2 : Bdry.val e t (y - ∑ a ∈ s, x a) = Bdry.val e t y - ∑ a ∈ s, Bdry.val e t (x a) := by
    rw [hc.val_sub hy (Bdry.Over.sum s fun a _ => hx a), hc.val_sum s fun a _ => hx a]
  have b := hM 0 _ hs
  rw [e1, pow_zero, inv_one, mul_one, norm_smul, norm_inv, norm_pow] at b
  rw [dist_eq_norm, ← norm_neg, neg_sub, ← e2]
  have : ‖Bdry.val e t (y - ∑ a ∈ s, x a)‖ ≤ |M| * ‖t‖ ^ j := by
    have p0 : 0 < ‖t‖ ^ j := pow_pos t0 j
    rw [inv_mul_le_iff₀ p0] at b
    calc _ ≤ ‖t‖ ^ j * M := b
      _ ≤ ‖t‖ ^ j * |M| := by gcongr; exact le_abs_self M
      _ = _ := mul_comm _ _
  exact this.trans_lt hj

end Sums

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)
  {N : ℕ} [NeZero N]
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

theorem mu_lat {h : GL (Fin N) K → Λ} (hs : Cx.Lc.IsSch (cpt K N) h) :
    (fun α => mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (h k)) α) = (vecs F N).a S Λ s ⟨h, LocalMeasure.mem_lat_triv.2 hs⟩ := by
  funext α
  have m := isMeas F s N S Λ
  rw [mu, adic_eq_integ (m.dist α) (hs.comp (algebraMap Λ (E.𝔸 Λ)) (map_zero _))]
  exact m.eq ⟨h, LocalMeasure.mem_lat_triv.2 hs⟩ α

theorem mu_translate {h : GL (Fin N) K → Λ} (hs : Cx.Lc.IsSch (cpt K N) h) (g : GL (Fin N) K) (β) :
    mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (h (g * k))) β =
      ↑(E.univ Λ (S.π g.det)) * F.act g 1 ((vecs F N).a S Λ s ⟨h, LocalMeasure.mem_lat_triv.2 hs⟩) β := by
  have cc : IsCont (E.𝕀 Λ) fun k => algebraMap Λ (E.𝔸 Λ) (h k) :=
    IsCont.of_cc ⟨(hs.comp (algebraMap Λ (E.𝔸 Λ)) (map_zero _)).1, (hs.comp (algebraMap Λ (E.𝔸 Λ)) (map_zero _)).2⟩
  have w := mu_act F s S Λ cc g 1 β
  have ml := congrFun (mu_lat F s S Λ hs)
  simp only [ml] at w
  have n := ((vecs F N).isVectors S Λ).null s ⟨h, LocalMeasure.mem_lat_triv.2 hs⟩
  have hs2 := LocalMeasure.hasSum_act F (Weak.of_null n.choose_spec) g 1 β
  have e := w.hasSum.unique hs2
  simp only [mul_one] at e
  rw [← e, ← mul_assoc, ← Units.val_mul]; simp

variable {Λ}

def vl (ι : Λ →+* ℂ_[p]) (h : GL (Fin N) K → Λ) (δ : Chars G ℂ_[p]) (α : Pole p (F.Idx N)) : ℂ_[p] :=
  E.val ι (mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (h k)) α) δ

theorem null_mu {h : GL (Fin N) K → Λ} (hs : IsSch .univ h) :
    (fun α => mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (h k)) α) ∈ CoefficientExtension₂.nulls (Pole p (F.Idx N)) Λ E := by
  have d := (isMeas F s N S Λ).dist
  refine LocalMeasure.isSchwartz_induction₂ hs (P := fun f => (fun α => mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (f k)) α) ∈
    CoefficientExtension₂.nulls (Pole p (F.Idx N)) Λ E) ?_ ?_
  · intro f g hf hg a b
    have cf : IsCont (E.𝕀 Λ) fun x => algebraMap Λ (E.𝔸 Λ) (f x) := .of_isSchwartz (hf.comp _ (map_zero _))
    have cg : IsCont (E.𝕀 Λ) fun x => algebraMap Λ (E.𝔸 Λ) (g x) := .of_isSchwartz (hg.comp _ (map_zero _))
    have e : (fun α => mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (f k + g k)) α) =
        (fun α => mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (f k)) α) + (fun α => mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (g k)) α) := by
      funext α
      simp only [Pi.add_apply, mu, map_add]
      exact adic_add (d α) cf cg
    show (fun α => mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (f k + g k)) α) ∈ _
    rw [e]; exact add_mem a b
  · intro U w t
    have e : (fun α => mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (if k ∈ U then w else 0)) α) =
        w • (fun α => meas F s S Λ α U) := by
      funext α
      have e1 : (fun y => algebraMap Λ (E.𝔸 Λ) (if y ∈ U then w else 0)) = fun y => if y ∈ U then algebraMap Λ (E.𝔸 Λ) w else 0 :=
        funext fun y => by split_ifs <;> simp
      simp only [mu, e1, Pi.smul_apply]
      rw [adic_ite (d α) t, Algebra.smul_def]
      exact mul_comm _ _
    show (fun α => mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (if k ∈ U then w else 0)) α) ∈ _
    rw [e]
    obtain ⟨c, hc⟩ := (isMeas F s N S Λ).null U
    exact Submodule.smul_mem _ w ⟨c, hc⟩

variable {ι : Λ →+* ℂ_[p]} (hι : IsPoint ι)
include hι

theorem measureValue_add {h h' : GL (Fin N) K → Λ} (a : IsSch .univ h) (b : IsSch .univ h') :
    ∀ᶠ δ in E.near ℂ_[p], ∀ α, vl F s S ι (fun k => h k + h' k) δ α = vl F s S ι h δ α + vl F s S ι h' δ α := by
  have d := (isMeas F s N S Λ).dist
  have cf : IsCont (E.𝕀 Λ) fun x => algebraMap Λ (E.𝔸 Λ) (h x) := .of_isSchwartz (a.comp _ (map_zero _))
  have cg : IsCont (E.𝕀 Λ) fun x => algebraMap Λ (E.𝔸 Λ) (h' x) := .of_isSchwartz (b.comp _ (map_zero _))
  filter_upwards [CoefficientExtension₂.val_add hι (null_mu F s S a) (null_mu F s S b)] with δ hδ α
  have e : mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (h k + h' k)) α =
      mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (h k)) α + mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (h' k)) α := by
    simp only [mu, map_add]; exact adic_add (d α) cf cg
  simp only [vl]; rw [e]; exact hδ α

theorem measureValue_mul (t : Λ) {h : GL (Fin N) K → Λ} (a : IsSch .univ h) :
    ∀ᶠ δ in E.near ℂ_[p], ∀ α, vl F s S ι (fun k => t * h k) δ α = ι t * vl F s S ι h δ α := by
  have cf : IsCont (E.𝕀 Λ) fun x => algebraMap Λ (E.𝔸 Λ) (h x) := .of_isSchwartz (a.comp _ (map_zero _))
  filter_upwards [CoefficientExtension₂.val_smul hι (null_mu F s S a)] with δ hδ α
  have e : mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (t * h k)) α = t • mu F s S Λ (fun k => algebraMap Λ (E.𝔸 Λ) (h k)) α := by
    simp only [map_mul]
    rw [ArtinAllFieldsProofs.UnitDeterminantTranslate.mu_const_mul F s S Λ cf (algebraMap Λ (E.𝔸 Λ) t) α, Algebra.smul_def]
  simp only [vl]; rw [e]; exact hδ t α

theorem measureValue_translate {h : GL (Fin N) K → Λ} (hs : IsSch (cpt K N) h) (g : GL (Fin N) K) :
    ∀ᶠ δ in E.near ℂ_[p], ∀ β, HasSum (fun α => (δ (S.π g.det) : ℂ_[p]) *
      (ι (algebraMap (Z2 p) Λ (𝔈.mat (F.mulMat g.1 (1 : GL (Fin N) K).1) α β)) * vl F s S ι h δ α))
      (vl F s S ι (fun k => h (g * k)) δ β) := by
  obtain ⟨c, hc⟩ := ((vecs F N).isVectors S Λ).null s ⟨h, LocalMeasure.mem_lat_triv.2 hs⟩
  obtain ⟨ao, sums⟩ := LocalMeasure.act_over F hc g 1
  obtain ⟨m1, hm1⟩ := hc.1
  obtain ⟨m2, hm2⟩ := ao.1
  have nA : F.act g 1 ((vecs F N).a S Λ s ⟨h, LocalMeasure.mem_lat_triv.2 hs⟩) ∈ CoefficientExtension₂.nulls (Pole p (F.Idx N)) Λ E := ⟨_, ao⟩
  have nf : (vecs F N).a S Λ s ⟨h, LocalMeasure.mem_lat_triv.2 hs⟩ ∈ CoefficientExtension₂.nulls (Pole p (F.Idx N)) Λ E := ⟨_, hc⟩
  have ml := congrFun (mu_lat F s S Λ hs)
  filter_upwards [E.eventually_conv hι (c + 1), CoefficientExtension₂.val_mul hι nA, CoefficientExtension₂.val_smul hι nf] with δ hcv hmul hsm β
  have H0 : HasSum (fun α => E.val ι (algebraMap (Z2 p) Λ (𝔈.mat (F.mulMat g.1 (1 : GL (Fin N) K).1) α β) •
      (vecs F N).a S Λ s ⟨h, LocalMeasure.mem_lat_triv.2 hs⟩ α) δ)
      (E.val ι (F.act g 1 ((vecs F N).a S Λ s ⟨h, LocalMeasure.mem_lat_triv.2 hs⟩) β) δ) :=
    conv_hasSum (m := max m1 m2) hcv (fun α => CoefficientExtension₂.over_smul _ ((hm1 α).mono c.le_succ (le_max_left _ _)))
      ((hm2 β).mono le_rfl (le_max_right _ _)) (sums β)
  simp only [hsm] at H0
  have e2 : vl F s S ι (fun k => h (g * k)) δ β =
      (δ (S.π g.det) : ℂ_[p]) * E.val ι (F.act g 1 ((vecs F N).a S Λ s ⟨h, LocalMeasure.mem_lat_triv.2 hs⟩) β) δ := by
    simp only [vl]
    rw [mu_translate F s S Λ hs g β, Edge.coe_univ, hmul, ev_of, Algebra.algebraMap_self_apply]
  have e1 : ∀ α, vl F s S ι h δ α = E.val ι ((vecs F N).a S Λ s ⟨h, LocalMeasure.mem_lat_triv.2 hs⟩ α) δ := fun α => by
    simp only [vl]; rw [ml α]
  simp only [e1, e2]
  exact H0.mul_left _

end ArtinAllFieldsProofs.IndicatorTwistValues
