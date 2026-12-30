import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.CrossRatios
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.FunctionalEquation.DeepLevel
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.FunctionalEquation.Dual
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.FunctionalEquation.Toral
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.FamilyFunctionalEquation
open Filter Topology
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k l : GQ → ℤ}
  {L : LimitField p} [B.Over L.toSubgroup] {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {X : Z.Family B.toZ L A} {S T : Set (Place p)} [lev : Fact (IsLevel L.toSubgroup S)]
  [lev' : Fact (IsLevel L.toSubgroup T)] {ν χ ψ : Ch L} {c : 𝔾 p} {χ' : ℕ → GQ → ℂ_[p]} {o : ℕ → Form}
open Ultra
open C.Mix.MixedFunctionalEquation renaming sq → sets
open C.Mix.MixedFunctionalEquation (sq_spec sq_eq)

variable {V : Values B W} (hV : V.Laws)
include hV

variable (t L S) in
theorem exists_base : ∃ δ : Chars (Cl L.toSubgroup S) ℂ_[p], IsCrit B W t (δ.comp (toCl _ S)) ∧ ∀ π S₀ C ν ξ, IsLim B W L π S₀ C → IsFix ν →
    IsOfFinOrder ξ → ∀ᶠ n in atTop, Even n → ∀ χ, χ = tw ν ((edge B L S).θ V.z n * (δ * ξ)) →
      IsCrit B W t χ ∧ (∃ n : ℕ, Z.UnrOut (pPlaces p) ⇑(χ ^ p ^ n)) ∧ ∃ y, HasL B π (V.per t) (pPlaces p) χ y := by
  have := Fact.mk (isLevel_pPlaces L.toSubgroup)
  obtain ⟨δ, cr⟩ : ∃ δ : Chars (Cl L.toSubgroup (pPlaces p)) ℂ_[p], IsCrit B W t (tw 1 δ) := by
    obtain ⟨δ, _, -, _, _, -, h⟩ := exists_isCriticalTwistSequence B W L (pPlaces p)
    obtain ⟨_, _, a, b, -⟩ := h t 0
    exact ⟨_, _, _, a, b⟩
  rw [tw, one_mul] at cr
  have eδ (g) : δ.comp (Cl.map le_rfl lev.1.2) (toCl _ S g) = δ (toCl _ _ g) :=
    congrArg δ (by simpa only [cl, dif_pos g.2] using Cl.map_cl le_rfl lev.1.2 g.2 : Cl.map le_rfl lev.1.2 (toCl _ S g) = _)
  refine ⟨δ.comp (Cl.map le_rfl lev.1.2), Eq.mpr (congrArg _ (ContinuousMonoidHom.ext (by exact eδ))) cr, fun π S₀ C ν ξ hπ hν f => ?_⟩
  have fx := hν.tw f
  obtain ⟨C', le, m⟩ := exists_coef C fx.fin
  filter_upwards [((hV.hasΘ_lim (S := pPlaces p) (hπ.mono hπ.level le_rfl le) fx m).out _ rfl t).val.at δ] with n h even χ e
  obtain rfl : χ = tw (tw ν ξ) ((edge B L _).θ V.z n * δ) := ContinuousMonoidHom.ext fun g => by
    rw [e, ← mul_rotate' ξ, tw_mul]
    simp only [tw_apply, ContinuousMonoidHom.mul_apply, θ_congr ((ell_toCl (B := B) (S := S) g).trans (ell_toCl (S := pPlaces p) g).symm), eδ]
  have cr : IsCrit B W t (tw (tw ν ξ) ((edge B L _).θ V.z n * δ)) := by
    rw [tw_mul, tw, mul_comm]; exact cr.mul (fx.tw (Edge.isOfFinOrder_θ _ _ _)).fin
  refine ⟨cr, fx.inertia.imp fun e h w n g I => ?_, _, h even V.z cr⟩
  rw [ContinuousMonoidHom.pow_apply, tw_apply, toCl_inertia n I, map_one, mul_one, h w g I]

theorem cross (hX : AllLims W X) (hc : X.Polarised c) (h₀ : c ∉ B.E₀) (hS : ∀ w, c • w ∈ S ↔ w ∈ T) (le : X.S₀ ⊆ S) (fx : IsFix ν)
    (unr : Z.UnrOut (pPlaces p) ν) (dp : ∀ w ∈ S, w ∉ pPlaces p → w.IsDeep L) {φ} (hom : (edge B L T).IsHom (edge B L S) φ)
    (ell : ∀ g, ((edge B L S).ℓ (φ g)).toAdd = ((edge B L T).ℓ g).toAdd) {ε : Chars (Cl L.toSubgroup T) ℂ_[p]}
    (du : ∀ χ, Dual (tw ν χ) (tw ν (ε * χ.comp φ)) hc.conj_mem) (t) :
    ∃ (δ : _) (g : ℕ → Cl L.toSubgroup S) (v : (Iwasawa A (Cl L.toSubgroup S))ˣ), ∀ x ∈ X.pts, ∀ Θ F, V.IsTheta x (X.π x) ν S t Θ → V.IsTheta x (X.π x) ν T t F →
      ∀ ξ μ : Chars (Cl L.toSubgroup S) ℂ_[p], IsOfFinOrder ξ → IsOfFinOrder μ → (∀ d ∈ (edge B L S).D, μ d = 1) →
      ∀ᶠ n in atTop, Even n → ∀ χ, χ = (edge B L S).θ V.z n * (δ * ξ) → valAt _ x Θ (χ * μ) * (ev x v χ * valAt _ x F (ε * χ.comp φ)) =
        algebraMap ℂ_[p] _ (μ (g n)) * valAt _ x Θ χ * (ev x v (χ * μ) * valAt _ x F (ε * (χ * μ).comp φ)) := by
  obtain ⟨δ, ⟨_, _, li, cr⟩, bs⟩ := exists_base t L S hV
  obtain ⟨o, ho, -⟩ := exists_trivial B L ⊥
  obtain ⟨g, _, ⟨v, rfl⟩, H⟩ := lim_cross (o := o) ho.field hX hc h₀ hS (V.per_ne t)
    (deep hX unr fun w a b => (em _).elim (hc.toral w · b) (toral hX (dp w a b))) cr le li (fun n => comp_fin ((edge B L S).isOfFinOrder_θ V.z n))
    fun g h M => θ_ne V.z ((ell_toCl g).trans_ne h)
  choose a ha using exists_scal L S hV
  choose b hb using exists_scal L T hV
  refine ⟨δ, fun n => toCl _ S (g n) * φ (b n) / a n, v, fun x hx Θ F h k ξ μ fξ fμ hμ => ?_⟩
  obtain ⟨_, -, hπ⟩ := hX x hx
  have key {ξ} (f : IsOfFinOrder ξ) : ∀ᶠ n in atTop, Even n → ∀ χ, χ = (edge B L S).θ V.z n * (δ * ξ) →
      V.scal t (cen B L (X.π x)) n (tw ν χ) * V.scal t (cen B L (X.π x)) n (tw ν (ε * χ.comp φ)) ≠ 0 ∧
      Pair B S T (X.π x) (V.per t) hc.conj_mem (tw ν χ) (V.scal t (cen B L (X.π x)) n (tw ν χ) • valAt _ x Θ χ)
        (V.scal t (cen B L (X.π x)) n (tw ν (ε * χ.comp φ)) • valAt _ x F (ε * χ.comp φ)) := by
    filter_upwards [bs _ _ _ ν ξ hπ fx f, h.val.at (δ * ξ), k.val.at (ε * (δ * ξ).comp φ), (hV.isU.scal_ne_zero (S := S) t hπ.isFix_cen fx).at (δ * ξ),
      (hV.isU.scal_ne_zero (S := T) t hπ.isFix_cen fx).at (ε * (δ * ξ).comp φ)] with n bs h k n1 n2 even χ e
    obtain ⟨cr, un, bd⟩ := bs even _ (congrArg _ e)
    have e' : ε * χ.comp φ = (edge B L T).θ V.z n * (ε * (δ * ξ).comp φ) := by
      rw [mul_left_comm, e]; exact congrArg _ (ContinuousMonoidHom.ext fun g => congrArg (· * _) (θ_congr (ell g) _ _))
    have cr' : IsCrit B W t _ := let ⟨_, _, a, b⟩ := cr; ⟨_, _, (du χ).lift a (exists_near L c).choose_spec, crit_dual h₀ b⟩
    have d := du χ
    rw [e'] at cr' d ⊢
    subst e
    exact ⟨mul_ne_zero (n1 even _ cr) (n2 even _ cr'), un, bd, h even _ cr, _, d, k even _ cr'⟩
  filter_upwards [key fξ, key (fξ.mul fμ), H x hx _ _ (fx.tw fξ).fin (comp_fin fμ)
    (fun w n g I => by rw [tw_apply, toCl_inertia n I, map_one, mul_one, unr w (mt (@lev.1.2 w) n) g I])
    fun w n g I => hμ _ ((em (w ∈ pPlaces p)).elim (fun m => Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem m ⟨g, I, rfl⟩))
      fun m => (toCl_inertia (S := S) (n ⟨·, m⟩) I).symm.subst (motive := (· ∈ _)) (one_mem _))] with n k1 k2 H even χ e
  obtain ⟨ne, p1⟩ := k1 even χ e
  have e1 : tw ν χ = ((edge B L S).θ V.z n).comp (toCl _ S) * δ.comp (toCl _ S) * tw ν ξ := by rw [e, ← mul_rotate' ξ, tw_mul]; exact mul_comm ..
  have H := H χ (χ * μ) _ _ _ _ e1 (by rw [tw_mul, e1, tw, mul_assoc]) p1 (k2 even _ (by rw [e, mul_assoc, mul_assoc])).2
  generalize valAt _ x F (ε * (χ * μ).comp φ) = F2 at H ⊢
  rw [ha n _ _ _ _ _ hμ, show ε * (χ * μ).comp φ = ε * χ.comp φ * μ.comp φ by rw [mul_assoc]; rfl,
    hb n _ _ _ _ (μ.comp φ) fun d h => hμ _ (hom.mem d h)] at H
  have : algebraMap ℂ_[p] (Ultra ℂ_[p]) (μ (toCl _ S (g n) * φ (b n) / a n)) * algebraMap ℂ_[p] _ (μ (a n)) =
      algebraMap ℂ_[p] _ (μ.comp (toCl _ S) (g n)) * algebraMap ℂ_[p] _ (μ.comp φ (b n)) := by
    rw [← RingHom.map_mul, ← RingHom.map_mul, ← Units.val_mul, ← map_mul μ, div_mul_cancel, map_mul μ]; rfl
  refine mul_left_cancel₀ ((map_ne_zero (algebraMap ℂ_[p] (Ultra ℂ_[p]))).2 (mul_ne_zero ne (μ (a n)).ne_zero)) ?_
  generalize V.scal t _ n (tw ν χ) = s at H ⊢
  generalize V.scal t _ n (tw ν (ε * χ.comp φ)) = s' at H ⊢
  simp only [Algebra.smul_def, RingHom.map_mul] at H ⊢
  linear_combination H - algebraMap ℂ_[p] _ s * algebraMap ℂ_[p] _ s' * valAt _ x Θ χ * ev x v (χ * μ) * F2 * this

end ArtinSoluble.L.Fam.FamilyFunctionalEquation
