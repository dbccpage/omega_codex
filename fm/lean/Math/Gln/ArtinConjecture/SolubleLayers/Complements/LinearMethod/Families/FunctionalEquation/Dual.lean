import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.LimitValues
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.FunctionalEquation.Equation
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.FunctionalEquation.RootNumber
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

variable (ho : IsFieldSeq L.toSubgroup fun m => grp (o m).K)
include ho

variable (hX : AllLims W X) (hc : X.Polarised c) (h₀ : c ∉ B.E₀) (hS : ∀ w, c • w ∈ S ↔ w ∈ T) {per : ℤ → ℂ_[p]} (ne : ∀ k, per k ≠ 0)
  (D : Deep W t X S S ν per) (cr : Crit B W t k)
include hX h₀ hS ne D cr

open Pointwise in
theorem limit_functional_equation : ∃ v : Iwasawa A (Cl L.toSubgroup S), IsUnit v ∧ ∀ x ∈ X.pts, ∃ κ : ℕ → ℂ_[p], ∀ χ χ' a b, IsLift B (tw ν χ) χ' k →
    Pair B S T (X.π x) per hc.conj_mem (tw ν χ) a b → ∃ a' b', HasLim a' a ∧ HasLim b' (ev x v χ * b) ∧ ∀ᶠ m in NatHyperfilter,
      (∀ v : QPlace, v.char = p → (twist B (X.π x m) (χ' m)).gamma (Z.Form.pl _ v) = epsF (twist B (X.π x m) (χ' m)) (Z.Form.pl _ v)) →
      ∃ r, HasRoot B (o m).K (twist B (X.π x m) (χ' m)) {v ∈ sets S m | v.char ≠ p} r ∧ a' m = κ m * r * b' m := by
  obtain ⟨v, hv, D⟩ := D
  refine ⟨v, hv, fun x hx => ?_⟩
  obtain ⟨κ, D⟩ := D x hx
  obtain ⟨_, -, hπ⟩ := hX x hx
  obtain ⟨c', e⟩ := exists_near L c
  have sS := sq_spec lev.1.1
  have sT := sq_spec lev'.1.1
  have cS : ∀ᶠ m in NatHyperfilter, ∀ v, v ∈ sets T m ↔ c' m • v ∈ sets S m := los fun v => by
    have : Place.ofSeq p v ∈ T ↔ Place.ofSeq p (c' • v) ∈ S := by
      rw [← lev'.1.stable.smul_mem_iff e, ← hS, smul_smul, mul_inv_cancel_left, show ofSeq p c' • Place.ofSeq p v = Place.ofSeq p (c' • v) by first | exact (Place.ofSeq_smul ..).symm | exact Place.ofSeq_smul .. | exact Place.smul_ofSeq ..]
    rw [sS, sT] at this
    exact ((Z.los_eventually_imp this.1).and (Z.los_eventually_imp this.2)).mono fun _ h => ⟨h.1, h.2⟩
  obtain ⟨κ', F⟩ := (((ho.unique hπ.field).and (hπ.basic.and ((hc.forms c' e x hx).and ((isLev_seq lev.1 hπ.field sS).and
    ((isLev_seq lev'.1 hπ.field sT).and cS))))).mono fun m h => exists_twist_functional_equation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      (Set.ext fun v => by rw [Set.mem_smul_set_iff_inv_smul_mem, h.2.2.2.2.2, smul_inv_smul]) cr (crit_dual h₀ cr) ne).choice
  refine ⟨κ' * κ, fun χ χ' a b li ⟨un, bd, ha, ψ, d, hb⟩ => ?_⟩
  obtain ⟨y, a', u, h1, h2, h3, h4⟩ := D χ χ' k li cr un bd
  have li' := d.lift li e
  refine ⟨a', _, h1.unique (ha _ _ _ li sS) ▸ h2, h3.mul (hb _ _ _ li' sT), ?_⟩
  filter_upwards [F, h4, li.alg _ hπ.field, li'.alg _ hπ.field] with m F r w w' g
  exact (F _ _ _ _ w w' (fun _ => rfl) r g).imp fun r h => ⟨h.1, by rw [h.2, Pi.mul_apply]; ring⟩

theorem lim_cross (le : X.S₀ ⊆ S) (li : IsLift B χ χ' k) {θ : ℕ → Ch L} (f : ∀ n, IsOfFinOrder (θ n))
    (far : ∀ g : L.toSubgroup, B.ell g ≠ 0 → ∀ M ≠ 0, ∀ᶠ n in atTop, θ n g ^ M ≠ 1) :
    ∃ (g : ℕ → L.toSubgroup) (v : Iwasawa A (Cl L.toSubgroup S)), IsUnit v ∧ ∀ x ∈ X.pts, ∀ ξ μ : Ch L, IsOfFinOrder ξ → IsOfFinOrder μ →
      Z.UnrOut S ξ → Z.UnrOut (S \ pPlaces p) μ → ∀ᶠ n in atTop, ∀ χ₁ χ₂ a₁ b₁ a₂ b₂, tw ν χ₁ = θ n * χ * ξ → tw ν χ₂ = θ n * χ * (ξ * μ) →
        Pair B S T (X.π x) per hc.conj_mem (tw ν χ₁) a₁ b₁ → Pair B S T (X.π x) per hc.conj_mem (tw ν χ₂) a₂ b₂ →
        a₂ * (ev x v χ₁ * b₁) = algebraMap ℂ_[p] _ (μ (g n)) * a₁ * (ev x v χ₂ * b₂) := by
  obtain ⟨v, hv, F⟩ := limit_functional_equation ho hX hc h₀ hS ne D cr
  choose θ' hθ using fun n => exists_isLift B (f n)
  choose g hg using fun n => ((((hθ n).mul li).alg _ ho).mono fun m h => exists_root h {v ∈ sets S m | v.char ≠ p}).choice
  have mem (n) := (ho (g n)).2 ((hg n).mono fun _ h => h.1)
  refine ⟨fun n => ⟨_, mem n⟩ ^ W.N, v, hv, fun x hx ξ μ fξ fμ uξ uμ => ?_⟩
  obtain ⟨κ, F⟩ := F x hx
  obtain ⟨_, -, hπ⟩ := hX x hx
  obtain ⟨ξ', hξ⟩ := exists_isLift B fξ
  obtain ⟨μ', hμ⟩ := exists_isLift B fμ
  obtain ⟨_, M1, s1⟩ := exists_stable ho hπ le hξ fξ uξ
  obtain ⟨_, M2, s2⟩ := exists_stable ho hπ le (hξ.mul hμ) (fξ.mul fμ) fun w n g h => by
    rw [ContinuousMonoidHom.mul_apply, uξ w n g h, uμ w (n ·.1) g h, one_mul]
  filter_upwards [not_flat ho li hθ f far M1, not_flat ho li hθ f far M2] with n f1 f2 χ₁ χ₂ a₁ b₁ a₂ b₂ e1 e2 p1 p2
  have b := (hθ n).mul li
  obtain ⟨_, _, a1, b1, r1⟩ := F χ₁ (θ' n * χ' * ξ') _ _ (by simpa only [e1, zero_add, add_zero] using b.mul hξ) p1
  obtain ⟨_, _, a2, b2, r2⟩ := F χ₂ (θ' n * χ' * (ξ' * μ')) _ _ (by simpa only [e2, zero_add, add_zero] using b.mul (hξ.mul hμ)) p2
  rw [map_pow, Units.val_pow_eq_pow_val]
  refine (a2.mul b1).unique ((((hasLim_const_iff.2 ((hμ.lim _ (mem n)).pow W.N)).mul a1).mul b2).congr ?_)
  filter_upwards [hg n, r1, r2, f1, f2, s1, s2, ho.unique hπ.field, hπ.basic, b.alg _ ho, hξ.alg _ ho, hμ.alg _ ho, (hξ.mul hμ).alg _ ho,
    lift_unr (U' := fun m => {v ∈ sets S m | v.char ≠ p}) hμ fμ ho (fun v => ((sq_spec lev.1.1 v).and (setSeq_p.not_mem v)).trans eventually_and.symm) uμ]
    with m hg r1 r2 f1 f2 s1 s2 eG bs w w1 w2 w3 un
  obtain ⟨_, _, -, av⟩ := exists_hecke w
  obtain ⟨r, h1, e1⟩ := r1 fun v h => ((s1 _ f1 v (·.2 h)).spec eG bs.le_E w w1 av).1 h
  obtain ⟨r', h2, e2⟩ := r2 fun v h => ((s2 _ f2 v (·.2 h)).spec eG bs.le_E w w3 av).1 h
  rw [← mul_assoc] at h2
  rw [e1, e2, hg.2 _ _ _ r r' eG bs.le_E w1 w2 (s1 _ f1) un h1 h2, bs.rank]; ring

end ArtinSoluble.L.Fam.FamilyFunctionalEquation
