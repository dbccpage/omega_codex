import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.ValuesAtPlaces
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.NormCriterion
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ShapiroThroughQuotient

open FiniteCoefficientResidues InducedModuleAugmentationCriterion

variable {E De : Type} [Group E] [Group De] {N : Subgroup De} [N.Normal] (π : E →* De)
  {B : Type} [AddCommGroup B] (σ : De ⧸ N → E)

theorem section_cocycle_mem_comap (hσ : ∀ y, ((π (σ y) : De) : De ⧸ N) = y) (g : E) (y : De ⧸ N) :
    (σ y)⁻¹ * g * σ ((π g)⁻¹ • y) ∈ N.comap π := by
  rw [Subgroup.mem_comap, ← QuotientGroup.eq_one_iff, map_mul, map_mul, map_inv,
    QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hσ, hσ, smul_quotient_eq_mul₂,
    QuotientGroup.mk_inv]
  group

def shapiroCrossedHom (hσ : ∀ y, ((π (σ y) : De) : De ⧸ N) = y) (χ : N.comap π →* Multiplicative B) (g : E) :
    InducedCosetFunctions De N B :=
  mkI fun y => Multiplicative.toAdd (χ ⟨_, section_cocycle_mem_comap π σ hσ g y⟩)

variable {π σ}

theorem ev_shap_of_inv_smul_eq (hσ : ∀ y, ((π (σ y) : De) : De ⧸ N) = y) (χ : N.comap π →* Multiplicative B)
    (g : E) (y z : De ⧸ N) (h : (π g)⁻¹ • y = z) (hm : (σ y)⁻¹ * g * σ z ∈ N.comap π) :
    ev y (shapiroCrossedHom π σ hσ χ g) = Multiplicative.toAdd (χ ⟨_, hm⟩) := by
  subst h; rfl

theorem isCrossedHomThrough_shap (hσ : ∀ y, ((π (σ y) : De) : De ⧸ N) = y) (χ : N.comap π →* Multiplicative B) :
    IsCrossedHomThrough π (shapiroCrossedHom π σ hσ χ) := by
  intro g h
  apply ext_ev; intro y
  rw [map_add, ev_smul]
  have e1 : (π (g * h))⁻¹ • y = (π h)⁻¹ • (π g)⁻¹ • y := by rw [map_mul, mul_inv_rev, mul_smul]
  rw [ev_shap_of_inv_smul_eq hσ χ (g * h) y _ e1 (by rw [← e1]; exact section_cocycle_mem_comap π σ hσ _ _)]
  show _ = Multiplicative.toAdd (χ ⟨_, section_cocycle_mem_comap π σ hσ g y⟩) +
    Multiplicative.toAdd (χ ⟨_, section_cocycle_mem_comap π σ hσ h _⟩)
  rw [← toAdd_mul, ← map_mul]
  congr 2
  apply Subtype.ext
  simp only [Subgroup.coe_mul]
  group

theorem inv_smul_eq_self_of_mk_eq_one {a : E} (ha : ((π a : De) : De ⧸ N) = 1) (y : De ⧸ N) : (π a)⁻¹ • y = y := by
  rw [smul_quotient_eq_mul₂, QuotientGroup.mk_inv, ha, inv_one, one_mul]

theorem continuous_shap [TopologicalSpace E] [IsTopologicalGroup E] [Finite (De ⧸ N)]
    (hσ : ∀ y, ((π (σ y) : De) : De ⧸ N) = y) (hNp : IsOpen ((N.comap π : Subgroup E) : Set E))
    (χ : N.comap π →* Multiplicative B) (hχ : IsOpen (χ.ker : Set (N.comap π))) :
    Continuous (shapiroCrossedHom π σ hσ χ) := by
  classical
  set K : Set E := Subtype.val '' (χ.ker : Set (N.comap π))
  have hK : IsOpen K := hNp.isOpenMap_subtype_val _ hχ
  set V : Set E := ⋂ y : De ⧸ N, (fun k => (σ y)⁻¹ * k * σ y) ⁻¹' K
  have hV : IsOpen V := isOpen_iInter_of_finite fun y =>
    hK.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have h1V : (1 : E) ∈ V := by
    simp only [V, Set.mem_iInter, Set.mem_preimage, mul_one, inv_mul_cancel]
    intro y; exact ⟨1, by simp, rfl⟩
  have hkV : ∀ k ∈ V, ∀ g, shapiroCrossedHom π σ hσ χ (k * g) = shapiroCrossedHom π σ hσ χ g := by
    intro k hk g
    have hk' : ∀ y, ∃ hm : (σ y)⁻¹ * k * σ y ∈ N.comap π, χ ⟨_, hm⟩ = 1 := by
      intro y
      obtain ⟨x, hx, hxe⟩ := Set.mem_iInter.1 hk y
      have hxe' : (x : E) = (σ y)⁻¹ * k * σ y := hxe
      refine ⟨hxe' ▸ x.2, ?_⟩
      have : x = ⟨_, hxe' ▸ x.2⟩ := Subtype.ext hxe'
      rw [← this]; exact hx
    have hkN : ((π k : De) : De ⧸ N) = 1 := by
      obtain ⟨hm, -⟩ := hk' 1
      rw [Subgroup.mem_comap, ← QuotientGroup.eq_one_iff, map_mul, map_mul, map_inv,
        QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hσ] at hm
      simpa using hm
    rw [isCrossedHomThrough_shap hσ χ k g]
    rw [smul_triv _ hkN]
    have : shapiroCrossedHom π σ hσ χ k = 0 := by
      apply ext_ev; intro y
      obtain ⟨hm, h1⟩ := hk' y
      rw [ev_shap_of_inv_smul_eq hσ χ k y y (inv_smul_eq_self_of_mk_eq_one hkN y) hm, h1, map_zero]
      rfl
    rw [this, zero_add]
  rw [continuous_discrete_rng]
  intro b
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun x => x * g⁻¹) ⁻¹' V, ?_, hV.preimage (continuous_id.mul continuous_const), ?_⟩
  · intro x hx
    have := hkV _ hx g
    rw [inv_mul_cancel_right] at this
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg ⊢
    rw [this, hg]
  · simp only [Set.mem_preimage, mul_inv_cancel]; exact h1V

theorem ev_shap_of_mk_eq_one (hσ : ∀ y, ((π (σ y) : De) : De ⧸ N) = y) (χ : N.comap π →* Multiplicative B)
    {a : E} (ha : ((π a : De) : De ⧸ N) = 1) (y : De ⧸ N) :
    ∃ hm : (σ y)⁻¹ * a * σ y ∈ N.comap π,
      ev y (shapiroCrossedHom π σ hσ χ a) = Multiplicative.toAdd (χ ⟨_, hm⟩) := by
  have hm : (σ y)⁻¹ * a * σ y ∈ N.comap π := by
    have := section_cocycle_mem_comap π σ hσ a y; rwa [inv_smul_eq_self_of_mk_eq_one ha] at this
  exact ⟨hm, ev_shap_of_inv_smul_eq hσ χ a y y (inv_smul_eq_self_of_mk_eq_one ha y) hm⟩

theorem cross_one {f : E → InducedCosetFunctions De N B} (hf : IsCrossedHomThrough π f) : f 1 = 0 := by
  have := hf 1 1
  rw [mul_one, map_one, one_smul, left_eq_add] at this
  exact this

theorem cross_pow {f : E → InducedCosetFunctions De N B} (hf : IsCrossedHomThrough π f) (c : E) (j : ℕ) :
    f (c ^ j) = ∑ t ∈ Finset.range j, π c ^ t • f c := by
  induction j with
  | zero => rw [pow_zero, cross_one hf, Finset.sum_range_zero]
  | succ j ih => rw [pow_succ, hf, ih, Finset.sum_range_succ, map_pow]

theorem cross_nOp {f : E → InducedCosetFunctions De N B} (hf : IsCrossedHomThrough π f) (c : E) :
    f (c ^ orderOf ((π c : De) : De ⧸ N)) = nOp (π c) (f c) := cross_pow hf c _

theorem cross_conj {f : E → InducedCosetFunctions De N B} (hf : IsCrossedHomThrough π f) {a : E}
    (ha : ((π a : De) : De ⧸ N) = 1) (w : E) : f (w⁻¹ * a * w) = (π w)⁻¹ • f a := by
  have h0 : f w⁻¹ + π w⁻¹ • f w = 0 := by rw [← hf, inv_mul_cancel, cross_one hf]
  rw [hf, hf, map_mul, mul_smul, smul_triv _ ha, add_right_comm, h0, zero_add, map_inv]

theorem cross_conj_ev (hσ : ∀ y, ((π (σ y) : De) : De ⧸ N) = y) {f : E → InducedCosetFunctions De N B}
    (hf : IsCrossedHomThrough π f) {a : E} (ha : ((π a : De) : De ⧸ N) = 1) (y : De ⧸ N) :
    ev 1 (f ((σ y)⁻¹ * a * σ y)) = ev y (f a) := by
  rw [cross_conj hf ha, ev_smul, inv_inv, smul_quotient_eq_mul₂, hσ, mul_one]

def shapiroCharacter {f : E → InducedCosetFunctions De N B} (hf : IsCrossedHomThrough π f) : N.comap π →* Multiplicative B where
  toFun h := Multiplicative.ofAdd (ev 1 (f h))
  map_one' := by simp only [OneMemClass.coe_one, cross_one hf, map_zero, ofAdd_zero]
  map_mul' a b := by
    have hb : ((π (a : E) : De) : De ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 a.2
    show Multiplicative.ofAdd (ev 1 (f ((a : E) * b))) = _
    rw [hf, map_add, ev_smul, inv_smul_eq_self_of_mk_eq_one hb, ofAdd_add]

theorem shapiroCharacter_apply {f : E → InducedCosetFunctions De N B} (hf : IsCrossedHomThrough π f) (h : N.comap π) :
    Multiplicative.toAdd (shapiroCharacter hf h) = ev 1 (f h) := rfl

theorem isOpen_ker_chOf [TopologicalSpace E] {f : E → InducedCosetFunctions De N B} (hf : IsCrossedHomThrough π f)
    (hc : Continuous f) : IsOpen ((shapiroCharacter hf).ker : Set (N.comap π)) := by
  have : ((shapiroCharacter hf).ker : Set (N.comap π)) =
      (fun h : N.comap π => f h) ⁻¹' {φ | ev 1 φ = 0} := by
    ext h
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [← shapiroCharacter_apply hf h, toAdd_eq_zero]
  rw [this]
  exact (isOpen_discrete _).preimage (hc.comp continuous_subtype_val)

theorem placeElement_comap_eq_conj_pow_orderOf [Finite (De ⧸ N)] (g w : E) :
    placeElement₂ (N.comap π) g w = w * g ^ orderOf ((π g : De) : De ⧸ N) * w⁻¹ := by
  unfold placeElement₂
  congr 3
  set n := orderOf ((π g : De) : De ⧸ N)
  have hn0 : 0 < n := orderOf_pos _
  have hmem : ∀ e : ℕ, w * g ^ e * w⁻¹ ∈ N.comap π ↔ n ∣ e := by
    intro e
    rw [orderOf_dvd_iff_pow_eq_one, Subgroup.mem_comap, ← QuotientGroup.eq_one_iff, map_mul,
      map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_pow,
      QuotientGroup.mk_pow]
    constructor
    · intro h
      have := congrArg (fun x => ((π w : De) : De ⧸ N)⁻¹ * x * ((π w : De) : De ⧸ N)) h
      simpa [mul_assoc] using this
    · intro h; rw [h]; group
  apply le_antisymm
  · exact Nat.sInf_le ⟨hn0, (hmem n).2 dvd_rfl⟩
  · exact le_csInf ⟨n, hn0, (hmem n).2 dvd_rfl⟩ fun e ⟨h1, hd⟩ =>
      Nat.le_of_dvd h1 ((hmem e).1 hd)

end ShapiroThroughQuotient
end G
end PadicSections

end
