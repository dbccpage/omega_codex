import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.Global
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.UnramifiedCharacter
noncomputable section
namespace ArtinSoluble
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T : Set (Place p)} {w : Place p} {g x φ τ : 𝔾 p}

theorem finite_pExt (hS : IsPrimeSet K S) (d : ℕ) :
    {L : LimitField p | IsGalPExt p K.toSubgroup L ∧ UnramOutside K L S ∧ L.toSubgroup.relIndex K ≤ d}.Finite :=
  Cheb.finite_pExt hS d

theorem exists_generators (hS : IsPrimeSet K S) : ∃ s : Finset (𝔾 p), (∀ g ∈ s, g ∈ K) ∧
    ∀ L : LimitField p, IsGalPExt p K.toSubgroup L → UnramOutside K L S →
      Subgroup.closure (s : Set (𝔾 p)) ⊔ L.toSubgroup = K :=
  Cheb.exists_generators hS

theorem Cl.fg (hS : IsPrimeSet K S) :
    ∃ s : Finset (Cl K S), (Subgroup.closure (s : Set (Cl K S))).topologicalClosure = ⊤ :=
  Cheb.cl_fg hS

theorem countable_unramOutside (hS : IsPrimeSet K S) :
    {L : LimitField p | L ≤ K ∧ UnramOutside K L S}.Countable :=
  (Cheb.countable_unramOutside hS).mono fun _ h => h.2

theorem isFixedField_of_unramOutside (hK : IsFixedField K.toSubgroup) (hS : IsPrimeSet K S)
    (hf : ∀ w ∈ S, w.IsFixed) {L : LimitField p} (h : UnramOutside K L S) : IsFixedField L.toSubgroup :=
  Cheb.isFixedField_of_unramOutside hK hS hf h

theorem chebotarevQ (g : 𝔾 p) {𝓜 : Set (LimitField p)} (h𝓜 : 𝓜.Countable)
    {X : Set (Germ (NatHyperfilter : Filter ℕ) ℕ)} (hX : X.Countable) :
    ∃ (w : Place p) (φ : 𝔾 p), w.IsMoving ∧ w.char ∉ X ∧ w.IsFrobQ φ ∧ toAbsoluteGalois p φ = toAbsoluteGalois p g ∧
      ∀ M ∈ 𝓜, w.I ≤ M ∧ g⁻¹ * φ ∈ M :=
  let ⟨w, φ, a, b, c, d, e⟩ := Cheb.chebotarevQ g h𝓜 hX
  ⟨w, φ, a, b, c, d, fun M hM => (e M hM).2⟩

theorem chebotarev (hS : IsPrimeSet K S) (hg : g ∈ K) {𝓜 : Set (LimitField p)} (h𝓜 : 𝓜.Countable) :
    ∃ q : Marked p, q.IsOver K ∧ q.w.D ≤ K ∧ q.w.tame q.τ = 1 ∧ (∀ h : 𝔾 p, h • q.w ∉ S) ∧
      g⁻¹ * q.φ ∈ ramKer K S ∧ eps p q.φ = eps p g ∧ toAbsoluteGalois p q.φ = toAbsoluteGalois p g ∧
      ∀ M ∈ 𝓜, (∀ h : 𝔾 p, (h • q.w).I ≤ M) ∧ g⁻¹ * q.φ ∈ M :=
  Cheb.chebotarev hS hg h𝓜

theorem exists_mem_I_eps_eq (hw : w ∈ pPlaces p) (a : ℤ_[p]ˣ) : ∃ g ∈ w.I, eps p g = a :=
  Cheb.exists_mem_I_eps_eq hw a
theorem eps_surjective : Function.Surjective (eps p) :=
  Cheb.padicCyclotomicCharacter_surjective.comp toAbsGaloisRat_surjective

namespace Place
theorem IsFixed.exists_qPlace (h : w.IsFixed) : ∃ v : QPlace, w.char = Germ.const v.char ∧
    (∃ g, toAbsoluteGalois p g = 1 ∧ w = g • ofQ p v) ∧ Set.BijOn (toAbsoluteGalois p) w.D v.D ∧ Set.BijOn (toAbsoluteGalois p) w.I v.I ∧
    ∀ φ, w.IsFrobQ φ → v.IsFrob (toAbsoluteGalois p φ) :=
  Cheb.exists_qPlace h
theorem eps_eq_one_of_mem_I (hw : w ∉ pPlaces p) (hg : g ∈ w.I) : eps p g = 1 :=
  Cheb.eps_I hw hg
theorem IsFrob.eps_mul_norm (hw : w ∉ pPlaces p) (h : w.IsFrob K φ) : eps p φ * w.norm K = 1 :=
  Cheb.eps_mul_norm hw h
theorem IsFrob.isDeep_iff (hw : w ∉ pPlaces p) (h : w.IsFrob K φ) : w.IsDeep K ↔ eps p φ = 1 :=
  Cheb.isDeep_iff hw h
theorem IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia (h : w.IsMoving) (hg : g ∈ w.I) : toAbsoluteGalois p g = 1 :=
  Cheb.toAbsoluteGalois_eq_one_of_isMoving h hg
theorem tame_surjOn (hw : w ∉ pPlaces p) (a : ℤ_[p]) : ∃ τ ∈ w.I, w.tame τ = a :=
  Cheb.tame_surjOn hw a
theorem IsMoving.tame_injOn (h : w.IsMoving) : Set.InjOn w.tame w.I :=
  Cheb.tame_injOn h
theorem exists_unramChar (K : LimitField p) (w : Place p) : ∃ f : ↥(w.D ⊓ K) →ₜ* Multiplicative ℤ_[p],
    (∀ x : ↥(w.D ⊓ K), ↑x ∈ w.I → f x = 1) ∧ ∀ x : ↥(w.D ⊓ K), w.IsFrob K x → f x = .ofAdd 1 :=
  Cheb.exists_unramChar K w
theorem exists_isTau (K : LimitField p) (hw : w ∉ pPlaces p) : ∃ τ, w.IsTau K τ :=
  Cheb.exists_isTau K w
theorem IsTau.tame_ne_zero (hw : w ∉ pPlaces p) (h : w.IsTau K τ) : w.tame τ ≠ 0 :=
  Cheb.tame_ne_zero hw h
theorem IsTau.I_le (hw : w.IsMoving) (h : w.IsTau K τ) {H : Subgroup (𝔾 p)}
    (hH : IsClosed (H : Set (𝔾 p))) (hτ : τ ∈ H) : w.I ⊓ K ≤ H :=
  Cheb.I_le hw h hH hτ
theorem IsDeep.commute (h : w.IsDeep K) (hg : g ∈ w.D ⊓ K) (hx : x ∈ w.D ⊓ K) : Commute g x :=
  Cheb.commute h hg hx
theorem IsMoving.exists_marked (h : w.IsMoving) (K : LimitField p) : ∃ q : Marked p, q.w = w ∧ q.IsOver K :=
  let ⟨τ, hτ⟩ := Cheb.exists_isTau K w
  let ⟨φ, hφ⟩ := w.exists_isFrob K
  ⟨⟨w, τ, φ⟩, rfl, h, hτ, hφ⟩
end Place

namespace Marked
variable {q : Marked p}
theorem IsOver.conj {K L : Subgroup (𝔾 p)} (h : q.IsOver K) (hg : ∀ x, g * x * g⁻¹ ∈ L ↔ x ∈ K) : (g • q).IsOver L :=
  Cheb.isOver_conj h hg
theorem IsDeep.conj {K L : Subgroup (𝔾 p)} (h : q.IsDeep K) (hg : ∀ x, g * x * g⁻¹ ∈ L ↔ x ∈ K) : (g • q).IsDeep L :=
  ⟨h.toIsOver.conj hg, h.deep.conj hg⟩
theorem IsOver.of_split {K L : Subgroup (𝔾 p)} (h : q.IsOver K) (hL : L ≤ K) (hs : q.w.Split K L) : q.IsOver L :=
  ⟨h.moving, ⟨⟨h.isTau.1.1, hs ⟨q.w.I_le_D h.isTau.1.1, h.isTau.1.2⟩⟩,
    fun σ hσ => h.isTau.2 σ ⟨hσ.1, hL hσ.2⟩⟩, (hs.isFrob_iff hL).2 h.isFrob⟩
theorem IsDeep.of_split {K L : Subgroup (𝔾 p)} (h : q.IsDeep K) (hL : L ≤ K) (hs : q.w.Split K L) : q.IsDeep L :=
  ⟨h.toIsOver.of_split hL hs, h.deep.mono hL⟩
theorem IsOver.D_le (h : q.IsOver K) {H : Subgroup (𝔾 p)} (hH : IsClosed (H : Set (𝔾 p)))
    (hτ : q.τ ∈ H) (hφ : q.φ ∈ H) : q.w.D ⊓ K ≤ H :=
  h.isFrob.D_le hH (h.isTau.I_le h.moving hH hτ) hφ
theorem IsDeep.exists_coords (h : q.IsDeep K) : ∃ f : ↥(q.w.D ⊓ K) →ₜ* Multiplicative (ℤ_[p] × ℤ_[p]),
    (∀ x : ↥(q.w.D ⊓ K), ↑x = q.τ → f x = .ofAdd (1, 0)) ∧ (∀ x : ↥(q.w.D ⊓ K), ↑x = q.φ → f x = .ofAdd (0, 1)) ∧
    ∀ x, f x = 1 → ∀ M : LimitField p, ∃ n : ℕ, ¬ p ∣ n ∧ (x : 𝔾 p) ^ n ∈ M :=
  Cheb.exists_coords h
end Marked
end ArtinSoluble
