import Gln.AnabelianGeometry.TeichmullerForms.Prym.OpenSubgroups
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Characters.Chains

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Rigidity Function Multiplicative Filter Topology
open AnabelianReciprocityLaw (surfaceWord)
open scoped commutatorElement

namespace Unitriangular

section algebra
variable {g : ℕ} {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

def foxFormula (a b : Fin g → G) (u v : Fin g → V) : V :=
  ∑ i, ρ (Fin.partialProd (fun i => ⁅a i, b i⁆) i.castSucc)
    (u i + ρ (a i) (v i) - ρ (a i * b i * (a i)⁻¹) (u i) - ρ ⁅a i, b i⁆ (v i))

theorem foxDerivative_succ (a b : Fin (g + 1) → G) (u v : Fin (g + 1) → V) :
    foxFormula ρ a b u v = u 0 + ρ (a 0) (v 0) - ρ (a 0 * b 0 * (a 0)⁻¹) (u 0) - ρ ⁅a 0, b 0⁆ (v 0) +
      ρ ⁅a 0, b 0⁆ (foxFormula ρ (Fin.tail a) (Fin.tail b) (Fin.tail u) (Fin.tail v)) := by
  rw [foxFormula, Fin.sum_univ_succ, foxFormula, map_sum]
  simp [Fin.partialProd_succ', Fin.tail_def]

def imageAction : G ⧸ ρ.ker →* MulAut (Multiplicative V) :=
  letI := DistribMulAction.compHom V ρ
  QuotientGroup.lift _ (.mk' (fun γ => (DistribMulAction.toAddEquiv V γ).toMultiplicative)
    fun γ δ => MulEquiv.ext fun v => mul_smul γ δ v.toAdd)
    fun _ h => MulEquiv.ext fun v => LinearMap.congr_fun (ρ.mem_ker.1 h) v.toAdd

def affine (v : V) (γ : G) : Multiplicative V ⋊[imageAction ρ] (G ⧸ ρ.ker) := ⟨ofAdd v, γ⟩

theorem affine_mul (u v : V) (γ δ : G) : affine ρ u γ * affine ρ v δ = affine ρ (u + ρ γ v) (γ * δ) := rfl

theorem affine_inv (v : V) (γ : G) : (affine ρ v γ)⁻¹ = affine ρ (ρ γ⁻¹ (-v)) γ⁻¹ := rfl

theorem surfaceWord_affine (a b : Fin g → G) (u v : Fin g → V) :
    surfaceWord (fun i => affine ρ (u i) (a i)) (fun i => affine ρ (v i) (b i)) ![] =
      affine ρ (foxFormula ρ a b u v) (surfaceWord a b ![]) := by
  induction g with
  | zero => simp [surfaceWord, foxFormula]; rfl
  | succ g ih =>
    simp [surfaceWord_succ, foxDerivative_succ, Fin.tail_def, ih, commutatorElement_def, affine_inv, affine_mul,
      sub_eq_add_neg]

variable {ρ} {c : G → V} (hc : ∀ γ δ, c (γ * δ) = c γ + ρ γ (c δ))

def addColumn : Representation k G (V × k) where
  toFun γ := ((ρ γ).coprod (.toSpanSingleton k V (c γ))).prod (.snd k V k)
  map_one' := by
    have : c 1 = 0 := by simpa using hc 1 1
    ext <;> simp [this]
  map_mul' γ δ := by ext <;> simp [hc, add_comm]

@[simp] theorem addColumn_apply (γ : G) (v : V × k) : addColumn hc γ v = (ρ γ v.1 + v.2 • c γ, v.2) := rfl

theorem addColumn_sub_one_pow (γ : G) (m : ℕ) (v : V × k) :
    ((addColumn hc γ - 1) ^ (m + 1)) v = (((ρ γ - 1) ^ m) (ρ γ v.1 + v.2 • c γ - v.1), 0) := by
  induction m generalizing v with
  | zero => ext <;> simp
  | succ m ih => rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]; simp

theorem foxDerivative_addColumn (a b : Fin g → G) (u v : Fin g → V) (l : Fin g → k × k) :
    foxFormula (addColumn hc) a b (fun i => (u i, (l i).1)) (fun i => (v i, (l i).2)) =
      (foxFormula ρ a b u v + (foxFormula (addColumn hc) a b (fun i => (0, (l i).1)) fun i => (0, (l i).2)).1, 0) := by
  ext <;> simp only [foxFormula, addColumn_apply, Prod.fst_sum, Prod.snd_sum, ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun i _ => by simp; abel
  · simp

end algebra

variable {p g m : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} {a b : Fin g → P}

theorem exists_cocycle (hP : IsProPGroup p P) (h : IsProPresentation p a b) {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] {ρ : Representation (ZMod p) P V} (hρ : IsLocallyConstant ρ)
    {u v : Fin g → V} (huv : foxFormula ρ a b u v = 0) :
    ∃ c : P → V, IsLocallyConstant c ∧ (∀ γ δ, c (γ * δ) = c γ + ρ γ (c δ)) ∧ c ∘ a = u ∧ c ∘ b = v := by
  let N : OpenNormalSubgroup P := ⟨⟨ρ.ker, hρ.isOpen_fiber 1⟩, ρ.normal_ker⟩
  have := ρ.ker.quotient_finite_of_isOpen N.isOpen
  have := Finite.of_equiv _ (SemidirectProduct.equivProd (φ := imageAction ρ)).symm
  have hN : IsPGroup p (P ⧸ ρ.ker) := hP N
  obtain ⟨i, hi⟩ := (ZModModule.isPGroup_multiplicative (n := p) (G := V)).exists_card_eq
  obtain ⟨j, hj⟩ := hN.exists_card_eq
  obtain ⟨f, ⟨hf, ha, hb⟩, -⟩ := h.existsUnique _ (fun i => affine ρ (u i) (a i))
    (fun i => affine ρ (v i) (b i)) (.of_card (by rw [SemidirectProduct.card, hi, hj, ← pow_add]))
    (by rw [surfaceWord_affine, huv, h.1]; rfl)
  have right : ∀ γ, (f γ).right = γ := DFunLike.congr_fun <|
    h.hom_ext (f := SemidirectProduct.rightHom.comp f) hN (hf.comp (·.right)) (isLocallyConstant_mk N)
      (congrArg (SemidirectProduct.right ∘ ·) ha) (congrArg (SemidirectProduct.right ∘ ·) hb)
  refine ⟨fun γ => (f γ).left.toAdd, hf.comp (·.left.toAdd), fun γ δ => ?_,
    congrArg (SemidirectProduct.left ∘ ·) ha, congrArg (SemidirectProduct.left ∘ ·) hb⟩
  simp only [map_mul, SemidirectProduct.mul_left, right]
  rfl

variable (a b) in
def IsDualClass (η : P → Fin g → ZMod p × ZMod p) : Prop :=
  ∀ ψ : P →* Multiplicative (ZMod p), IsLocallyConstant ψ → ∀ γ,
    (ψ γ).toAdd = cupForm _ g (fun i => ((ψ (a i)).toAdd, (ψ (b i)).toAdd)) (η γ)

theorem exists_isDualClass (h : IsProPresentation p a b) :
    ∃ η : P → Fin g → ZMod p × ZMod p, IsDualClass a b η := by
  obtain ⟨η, ⟨hη, ha, hb⟩, -⟩ := h.existsUnique (Multiplicative (Fin g → ZMod p × ZMod p))
    (fun i => ofAdd (Pi.single i (0, 1))) (fun i => ofAdd (Pi.single i (-1, 0)))
    ZModModule.isPGroup_multiplicative (by simp [surfaceWord])
  simp only [funext_iff, comp_apply] at ha hb
  refine ⟨fun γ => (η γ).toAdd, fun ψ hψ => ?_⟩
  let l := (cupForm _ g fun i => ((ψ (a i)).toAdd, (ψ (b i)).toAdd)).toAddMonoidHom.toMultiplicative
  exact DFunLike.congr_fun <| h.hom_ext (f' := l.comp η) isPGroup_zmod hψ (hη.comp l)
    (by ext; simp [l, ha]) (by ext; simp [l, hb])

variable (a b m) in
structure Stage (l : Fin g → ZMod p × ZMod p) (φ : P → ZMod p) where
  V : Type
  [group : AddCommGroup V]
  [module : Module (ZMod p) V]
  [finite : Finite V]
  ρ : Representation (ZMod p) P V
  isLocallyConstant : IsLocallyConstant ρ
  first : V →ₗ[ZMod p] ZMod p
  last : V →ₗ[ZMod p] ZMod p
  last_surjective : Surjective last
  last_apply (γ v) : last (ρ γ v) = last v
  corner (δ γ v) : first (ρ δ (((ρ γ - 1) ^ m) v)) = φ γ * last v
  existsFoxFormulaEq (z) : last z = 0 → ∃ u v, foxFormula ρ a b u v = z
  exists_lift (l') : cupForm _ g l l' = 0 →
    ∃ u v, foxFormula ρ a b u v = 0 ∧ (fun i => (last (u i), last (v i))) = l'

attribute [instance] Stage.group Stage.module Stage.finite

theorem nonempty_stage (hP : IsProPGroup p P) (h : IsProPresentation p a b)
    {η : P → Fin g → ZMod p × ZMod p} (hη : IsDualClass a b η) {l φ}
    (hφ : IsChainProduct (cupForm (ZMod p) g) m l φ) : Nonempty (Stage m a b l (φ ∘ η)) := by
  induction hφ with
  | nil l =>
    exact ⟨ZMod p, 1, .const _, .id, .id, surjective_id, fun _ _ => rfl, by simp,
      fun z hz => ⟨0, 0, by simpa [foxFormula] using hz.symm⟩,
      fun l' _ => ⟨fun i => (l' i).1, fun i => (l' i).2, by simp [foxFormula]⟩⟩
  | @snoc m l₀ l φ _ ne orth ih =>
  obtain ⟨S⟩ := ih
  obtain ⟨u, v, huv, hl⟩ := S.exists_lift l orth
  obtain ⟨c, const, hc, rfl, rfl⟩ := exists_cocycle hP h S.isLocallyConstant huv
  let ψ : P →* Multiplicative (ZMod p) := .mk' (fun γ => ofAdd (S.last (c γ))) (by simp [hc, S.last_apply])
  have hψ (γ) : S.last (c γ) = (ψ γ).toAdd := rfl
  have value (γ) : S.last (c γ) = cupForm _ g l (η γ) := hl ▸ hη ψ (const.comp S.last) γ
  have solve (l') (z : S.V) (hz : cupForm _ g l l' = S.last z) :
      ∃ u v, foxFormula (addColumn hc) a b u v = (z, 0) ∧ (fun i => ((u i).2, (v i).2)) = l' := by
    obtain ⟨u, v, e⟩ := S.existsFoxFormulaEq
        (z - (foxFormula (addColumn hc) a b (fun i => (0, (l' i).1)) fun i => (0, (l' i).2)).1) <| by
      simp only [foxFormula, addColumn_apply, Prod.fst_sum]
      simp [← hz, ← hl, cupForm_apply, S.last_apply, hψ, commutatorElement_def, mul_comm (l' _).1,
        mul_comm (l' _).2]
    exact ⟨_, _, (foxDerivative_addColumn hc a b u v l').trans (by rw [e, sub_add_cancel]), rfl⟩
  refine ⟨S.V × ZMod p, addColumn hc, ?_, S.first ∘ₗ .fst .., .snd .., Prod.snd_surjective, fun _ _ => rfl,
    fun δ γ v => ?_, ?_, fun l' hl' => solve l' 0 (by simpa)⟩
  · exact S.isLocallyConstant.comp₂ const fun f v => (f.coprod (.toSpanSingleton _ _ v)).prod (.snd ..)
  · simp [addColumn_sub_one_pow, S.corner, S.last_apply, value, mul_comm]
  · rintro ⟨z, s⟩ (rfl : s = 0)
    obtain ⟨l', hl'⟩ := exists_pairing_eq nondegenerate_cupForm ne (S.last z)
    obtain ⟨u, v, e, -⟩ := solve l' z hl'
    exact ⟨u, v, e⟩

variable (p m P) in
def increments : AddSubmonoid (P → ZMod p) where
  carrier := {φ | ∃ f : P → ZMod p, (∀ᶠ γ in 𝓝 1, ∀ δ, f (δ * γ) = f δ) ∧ ∀ δ γ, f (δ * γ ^ m) = f δ + φ γ}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨f, hf, e⟩ ⟨f', hf', e'⟩ =>
    ⟨f + f', (hf.and hf').mono fun _ h => by simp [h], by simp [e, e', add_add_add_comm]⟩

theorem Stage.mem_increments {r : ℕ} {l φ} (S : Stage (p ^ r) a b l φ) : φ ∈ increments p (p ^ r) P := by
  obtain ⟨v, hv⟩ := S.last_surjective 1
  refine ⟨fun δ => S.first (S.ρ δ v), (S.isLocallyConstant.eventually_eq 1).mono fun _ h => by simp [h],
    fun δ γ => ?_⟩
  have : (S.ρ γ - 1) ^ p ^ r = S.ρ γ ^ p ^ r - 1 := by
    simpa using congrArg (Polynomial.aeval (R := ZMod p) (S.ρ γ)) (sub_pow_char_pow (p := p) .X 1 r)
  simpa [this, hv, sub_eq_iff_eq_add'] using S.corner δ γ v

end Unitriangular

open Unitriangular in
theorem exists_character_pow_ne_one {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} (hg : 2 ≤ g)
    (hP : IsProSurfaceGroup p g P) :
    ∃ (m : ℕ) (H : OpenSubgroup P) (hH : ∀ γ, γ ^ m ∈ H) (χ : H.toSubgroup →* Multiplicative (ZMod p)),
      IsLocallyConstant χ ∧
        ∀ ψ : P →* Multiplicative (ZMod p), IsLocallyConstant ψ → ∀ γ, ψ γ ≠ 1 → χ ⟨γ ^ m, hH γ⟩ ≠ 1 := by
  obtain ⟨a, b, h⟩ := hP.exists_presentation
  obtain ⟨η, hη⟩ := exists_isDualClass h
  obtain ⟨r, φ, hφ, ne⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt).eventually <|
    eventually_exists_sum_ne_zero (B := cupForm (ZMod p) g) nondegenerate_cupForm isAlt_cupForm
      (by simp [Module.finrank_pi_fintype]; lia)).exists
  obtain ⟨f, const, hf⟩ : φ ∘ η ∈ increments p (p ^ r) P := by
    clear ne
    induction hφ using AddSubmonoid.closure_induction with
    | mem _ hφ => exact (nonempty_stage hP.1 h hη hφ.choose_spec).some.mem_increments
    | zero => exact zero_mem _
    | add _ _ _ _ h h' => exact add_mem h h'
  let H : Subgroup P :=
    { carrier := {γ | ∃ z, ∀ δ, f (δ * γ) = f δ + z}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun ⟨z, e⟩ ⟨z', e'⟩ => ⟨z + z', by simp [← mul_assoc, e, e', add_assoc]⟩
      inv_mem' := fun ⟨z, e⟩ => ⟨-z, fun δ => eq_add_neg_of_add_eq (by simp [← e])⟩ }
  have isOpen : IsOpen (H : Set P) := H.isOpen_of_mem_nhds (const.mono fun _ h => ⟨0, by simpa⟩)
  have locally : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun δ => by
    rw [← map_mul_left_nhds_one]
    exact const.mono fun _ h => h δ
  refine ⟨p ^ r, ⟨H, isOpen⟩, fun γ => ⟨_, (hf · γ)⟩, .mk' (fun γ => ofAdd (f γ - f 1)) ?_,
    (locally.comp_continuous continuous_subtype_val).comp (· - f 1), fun ψ hψ γ hγ => ?_⟩
  · rintro ⟨γ, _⟩ ⟨δ, z, e⟩
    change f (γ * δ) - f 1 = f γ - f 1 + (f δ - f 1)
    linear_combination (norm := (rw [one_mul]; ring)) e γ - e 1
  · change f (γ ^ p ^ r) - f 1 ≠ 0
    rw [← one_mul (γ ^ _), hf, add_sub_cancel_left]
    exact ne _ fun zero => hγ (by simpa [zero] using hη ψ hψ γ)

end MainClauses.AnabelianReciprocity.Forms.Prym
