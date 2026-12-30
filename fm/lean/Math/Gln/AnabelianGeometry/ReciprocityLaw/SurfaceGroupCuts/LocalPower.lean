import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.LocalDefs
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalBasic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
open Filter Topology Weights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup padicCyclotomicChar)

variable {p : ℕ} [Fact p.Prime]

def IsExponent (σ : padicAbsGaloisGroup p) (m a : ℕ) : Prop := ∀ ζ : PadicAlgCl p, ζ ^ m = 1 → σ ζ = ζ ^ a

section exponents
variable {σ : padicAbsGaloisGroup p} {m m' a a' : ℕ}

theorem isExponent_ex (σ : padicAbsGaloisGroup p) (m : ℕ+) : IsExponent σ m (AbsoluteGrothendieck.NodalCurveGraphOfGroups.ex (AbsoluteGrothendieck.NodalCurveGraphOfGroups.chA p σ) m) :=
  ((AbsoluteGrothendieck.NodalCurveGraphOfGroups.cyclotomicCharacterLaws_holds₂ p).1 σ _).2 rfl m

theorem exists_isExponent (σ : padicAbsGaloisGroup p) (hm : 0 < m) : ∃ a, IsExponent σ m a :=
  ⟨_, isExponent_ex σ ⟨m, hm⟩⟩

theorem isExponent_appr (σ : padicAbsGaloisGroup p) (k : ℕ) : IsExponent σ (p ^ k) ((padicCyclotomicChar σ).val.appr k) := by
  intro ζ hζ
  refine (cyclotomicCharacter.spec p σ.toRingEquiv ζ hζ).trans (pow_eq_pow_of_modEq ?_ hζ)
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  rfl

theorem IsExponent.of_dvd (h : IsExponent σ m' a) (hm : m ∣ m') : IsExponent σ m a := fun ζ hζ =>
  h ζ (by obtain ⟨k, rfl⟩ := hm; rw [pow_mul, hζ, one_pow])

theorem IsExponent.modEq (h : IsExponent σ m a) (h' : IsExponent σ m a') (hm : 0 < m) :
    a ≡ a' [MOD m] := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) m
  rw [hζ.eq_orderOf, ← (hζ.isOfFinOrder hm.ne').pow_eq_pow_iff_modEq, ← h ζ hζ.1, h' ζ hζ.1]

end exponents

section powers
variable {G H Q : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [Group Q]

def IsCyclotomicPower (σ : padicAbsGaloisGroup p) (x w : G) : Prop :=
  ∀ m, 0 < m → ∀ U ∈ 𝓝 w, ∃ a, IsExponent σ m a ∧ x ^ a ∈ U

namespace IsCyclotomicPower
variable {σ : padicAbsGaloisGroup p} {x y w : G} {m a : ℕ}

theorem map (h : IsCyclotomicPower σ x w) (φ : G →* H) (hφ : Continuous φ) :
    IsCyclotomicPower σ (φ x) (φ w) := fun m hm U hU => by
  simpa using h m hm _ (hφ.tendsto w hU)

theorem of_coe {D : Subgroup G} {x w : D} (h : IsCyclotomicPower σ (x : G) w) :
    IsCyclotomicPower σ x w := fun m hm U hU => by
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 hU
  exact (h m hm V hV).imp fun a ha => ⟨ha.1, hVU ha.2⟩

theorem apply_eq (h : IsCyclotomicPower σ x w) {φ : G →* Q} (hφ : IsLocallyConstant φ) (hm : 0 < m)
    (hx : φ x ^ m = 1) (ha : IsExponent σ m a) : φ w = φ x ^ a := by
  obtain ⟨b, hb, e⟩ := h m hm _ (hφ.eventually_eq w)
  rw [← pow_eq_pow_of_modEq (hb.modEq ha hm) hx, ← map_pow]
  exact e.symm

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem of_quotients (h : ∀ (N : OpenNormalSubgroup G) (m : ℕ), 0 < m → N.toSubgroup.index ∣ m →
    ∃ a, IsExponent σ m a ∧ (w : G ⧸ N.toSubgroup) = (x : G ⧸ N.toSubgroup) ^ a) :
    IsCyclotomicPower σ x w := by
  intro m hm U hU
  obtain ⟨N, hN⟩ := exists_openNormal (P := (w * · ∈ U))
    ((continuous_const.mul continuous_id).tendsto' 1 w (mul_one w) hU)
  obtain ⟨a, ha, e⟩ := h N (N.toSubgroup.index * m) (mul_pos Nat.card_pos hm) (dvd_mul_right _ _)
  exact ⟨a, ha.of_dvd (dvd_mul_left _ _), by simpa using hN _ (QuotientGroup.eq.1 e)⟩

theorem of_library [T2Space G] (h : AbsoluteGrothendieck.NodalCurveGraphOfGroups.PwA x (AbsoluteGrothendieck.NodalCurveGraphOfGroups.chA p σ) w) : IsCyclotomicPower σ x w := by
  refine of_quotients fun N m hm ⟨k, hk⟩ => ⟨_, isExponent_ex σ ⟨m, hm⟩, mul_inv_eq_one.1 ?_⟩
  refine (QuotientGroup.eq_one_iff _).2 (((AbsoluteGrothendieck.NodalCurveGraphOfGroups.padicPowers_holds G x).2.2 _ _).1 h N.toSubgroup ⟨m, hm⟩
    inferInstance N.isOpen ?_)
  simpa [hk, pow_mul] using pow_mem (N.toSubgroup.pow_index_mem x) k

theorem of_mem {φ : G →* G} (hφ : Continuous φ) (h : IsCyclotomicPower σ x (φ x))
    (hy : y ∈ procyclicClosure x) : IsCyclotomicPower σ y (φ y) := by
  refine of_quotients fun N m hm hN => (exists_isExponent σ hm).imp fun a ha => ⟨ha, ?_⟩
  have hq := isLocallyConstant_mk N
  have hx := h.apply_eq hq Nat.card_pos pow_card_eq_one' (ha.of_dvd hN)
  obtain ⟨k, hk⟩ := map_mem_zpowers (φ := (QuotientGroup.mk' N.toSubgroup).prod
    ((QuotientGroup.mk' N.toSubgroup).comp φ)) (hq.prodMk (hq.comp_continuous hφ)) hy
  simp only [MonoidHom.prod_apply, MonoidHom.comp_apply, hx, Prod.pow_mk, Prod.mk.injEq] at hk
  simp only [← QuotientGroup.mk'_apply, ← hk.1, ← hk.2]
  group

theorem tendsto (h : IsCyclotomicPower σ x w) (hx : IsProP p x) :
    Tendsto (fun k => x ^ (padicCyclotomicChar σ).val.appr k) atTop (𝓝 w) := by
  intro U hU
  obtain ⟨N, hN⟩ := exists_openNormal (P := (w * · ∈ U))
    ((continuous_const.mul continuous_id).tendsto' 1 w (mul_one w) hU)
  refine mem_map.2 ((hx.eventually (N.isOpen.mem_nhds N.one_mem)).mono fun k hk => ?_)
  have e := h.apply_eq (isLocallyConstant_mk N) (NeZero.pos (p ^ k))
    ((QuotientGroup.eq_one_iff _).2 hk) (isExponent_appr σ k)
  simpa using hN _ (QuotientGroup.eq.1 e)

end IsCyclotomicPower
end powers

variable {K : Type} [Field K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p)

def IsCyclotomicClass (x : X.Δ) : Prop :=
  ∀ᶠ z : localGroup X ι in 𝓝 1, ∃ d : X.Δ, IsCyclotomicPower z.1.2 x (MulAut.conjNormal (d * z.1.1) x)

def HasCyclotomicCusps : Prop := ∀ x : X.Δ, (x : X.E) ∈ X.cuspidal → IsCyclotomicClass X ι x

def CuspsCyclotomic : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure K →+* PadicAlgCl p) (v : Place K), X.IsHyperbolic → p ≠ 2 → Induces ι v →
    X.HodgeTateAt p → X.WeightsAt v → HasCyclotomicCusps X ι

variable {X ι}

theorem hasCyclotomicCusps_of_empty (h : X.cuspGroups = ∅) : HasCyclotomicCusps X ι := by
  simp [HasCyclotomicCusps, Extension.cuspidal, h]

theorem IsCyclotomicClass.of_mem {x y t : X.Δ} (h : IsCyclotomicClass X ι x)
    (hy : y ∈ procyclicClosure (t * x * t⁻¹)) : IsCyclotomicClass X ι y := by
  refine h.mono fun z ⟨d, hd⟩ => ⟨t * d * MulAut.conjNormal z.1.1 t⁻¹, ?_⟩
  refine IsCyclotomicPower.of_mem (σ := z.1.2)
    (φ := (MulAut.conjNormal (H := X.Δ) _).toMonoidHom) (continuous_conjNormal _) ?_ hy
  convert hd.map (MulAut.conj t).toMonoidHom (IsTopologicalGroup.continuous_conj t) using 1
  · rfl
  ext
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conjNormal_apply, MulAut.conj_apply, Subgroup.coe_mul,
    Subgroup.coe_inv]
  group

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
