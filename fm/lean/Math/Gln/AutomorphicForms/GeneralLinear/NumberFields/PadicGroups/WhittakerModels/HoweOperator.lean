import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.InvariantInnerProduct
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.ParabolicSubgroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.SmoothRepresentations

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace RegularSpaceTempered
open GeneralLinearForms.Pairs GeneralLinearForms.Main.Top
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {L : Place v} {n : ℕ} {π σ : Adm v n} {A B : Space L n} {Λ Λ' : Module.Dual ℂ π.V}

theorem level (x : π.V) : ∃ e : Level v, Fixed π.ρ (e.grp n) x := by
  obtain ⟨ε, ε0, h⟩ := Level.exists_subset ((π.adm.1 x).mem_nhds (show π.ρ 1 x = x by simp))
  obtain ⟨e, he⟩ := Level.exists_lt (v := v) ε0
  exact ⟨e, h e he⟩
section
variable (b : InnerProductSpace.Core ℂ π.V) (hb : ∀ g x y, b.inner (π.ρ g x) (π.ρ g y) = b.inner x y)
include hb
theorem riesz (e : Level v) (l : Module.Dual ℂ π.V) : ∃ y, ∀ x, l (mean π.ρ (e.sub n) x) = b.inner y x := by
  have := π.adm.2 (e.opn n)
  obtain ⟨y, hy, hl⟩ := Coeffs.riesz0 b (Submodule.span ℂ {x | ∀ h ∈ e.opn n, π.ρ h x = x}) l
  have fix : Fixed π.ρ (e.grp n) y := (Submodule.span_le (p := fixedBy π.ρ (e.grp n))).2 (fun _ hx => hx) hy
  obtain ⟨l', hl'⟩ := Coeffs.lin b y
  refine ⟨y, fun x => ?_⟩
  rw [hl _ (Submodule.subset_span (mean_fixed (C := e.sub n) π.adm.1 (e.isCompact n) x)), ← hl', ← hl', apply_mean π.adm.1 (e.isCompact n) l' fun κ hκ => ?_]
  rw [hl', hl', ← hb κ y x, fix κ hκ]
theorem pairing (l : σ.V → Module.Dual ℂ π.V) (add : ∀ (a : ℂ) y y' x, l (a • y + y') x = conj a * l y x + l y' x) (inv : ∀ g y x, l (σ.ρ g y) (π.ρ g x) = l y x) :
    ∃ E : σ.ρ.IntertwiningMap π.ρ, ∀ y x, l y x = b.inner (E y) x := by
  have l0 x : l 0 x = 0 := by simpa using add 1 0 0 x
  have this y : ∃ z, ∀ x, l y x = b.inner z x := by
    obtain ⟨e, he⟩ := level y
    exact (riesz b hb e (l y)).imp fun z h x => (apply_mean π.adm.1 (e.isCompact n) _ fun κ hκ => by rw [← inv κ y x, he κ hκ]).symm.trans (h x)
  choose T hT using this
  exact ⟨⟨⟨⟨T, fun y y' => Coeffs.eq_of_forall_inner_eq b fun x => by rw [b.add_left, ← hT, ← hT, ← hT]; simpa using add 1 y y' x⟩, fun a y => Coeffs.eq_of_forall_inner_eq b fun x => by
    rw [RingHom.id_apply, b.smul_left, ← hT, ← hT]; simpa [l0] using add a y 0 x⟩, fun g => LinearMap.ext fun y => Coeffs.eq_of_forall_inner_eq b (y := T (σ.ρ g y)) (y' := π.ρ g (T y)) fun x => by
    rw [← π.ρ.self_inv_apply g x, hb, ← hT, ← hT, inv]⟩, hT⟩
theorem complement {S : Subrepresentation π.ρ} (h : S ≠ ⊤) : ∃ S' : Subrepresentation π.ρ, S' ≠ ⊥ ∧ ∀ x ∈ S.toSubmodule, x ∈ S'.toSubmodule → x = 0 := by
  obtain ⟨x, hx⟩ := not_forall.1 (mt sub_eq_top.2 h)
  obtain ⟨l, l1, l0⟩ := S.toSubmodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  obtain ⟨e, he⟩ := level x
  obtain ⟨y, hy⟩ := riesz b hb e l
  have z s : b.inner 0 s = 0 := by simpa using b.smul_left 0 s 0
  refine ⟨⟨⟨⟨⟨{y | ∀ s ∈ S.toSubmodule, b.inner y s = 0}, fun a a' s m => by rw [b.add_left, a s m, a' s m, add_zero]⟩, fun s _ => z s⟩, fun c _ a s m => by rw [b.smul_left, a s m, mul_zero]⟩,
    fun g y a s m => by rw [← π.ρ.self_inv_apply g s, hb, a _ (S.apply_mem_toSubmodule _ m)]⟩, sub_ne_bot.2 ⟨y, fun s m => ?_, fun y0 => l1 ?_⟩, fun x m m' => b.definite x (m' x m)⟩
  · exact (hy s).symm.trans (l0.le ⟨_, mean_mem_sub π.adm.1 (e.isCompact n) m, rfl⟩)
  · rw [← mean_of_fixed π.adm.1 (e.isCompact n) (C := e.sub n) he, hy, y0, z]
end

variable (π Λ) in
def coefMap : π.V →ₗ[ℂ] GLv v n → ℂ := LinearMap.pi fun g => Λ ∘ₗ π.ρ g
theorem coef_one (x) : π.coef Λ x 1 = Λ x := by simp [Adm.coef]
theorem coef_move (x y) : π.coef Λ (π.ρ y x) = fun g => π.coef Λ x (g * y) := funext fun g => by simp [Adm.coef]
theorem coef_smul (a : ℂ) (x) : π.coef (a • Λ) x = π.coef Λ (a • x) := funext fun g => by simp [Adm.coef]
theorem left (h : π.Whittaker L Λ) (x) : Left L.ψ (π.coef Λ x) := fun u g hu => by rw [Adm.coef, rep_mul]; exact h u _ hu
theorem sml {e : Level v} {x} (h : Fixed π.ρ (e.grp n) x) : IsCongruenceRightInvariant v e.1 (π.coef Λ x) := smoothOfLevel_iff.2 fun k hk g => by rw [Adm.coef, rep_mul, h k hk, Adm.coef]

variable [AdeleTopologyProperties K]
variable (L n) in
theorem howe (e : Level v) : ∃ ν, ∀ w : GLv v n → ℂ, Left L.ψ w → IsCongruenceRightInvariant v e.1 w → act ν w 1 = w 1 ∧ ∀ A : Space L n, A.Regular → w ∈ A.W → w 1 = 0 → act ν w = 0 := by
  obtain ⟨ε, ε0, H⟩ := s_howe K v L n e.1 e.2.1
  obtain ⟨c, d, S, le⟩ := L.exists_scale ε0
  refine (H c d S le).imp fun ν H w l s => ⟨(H w l s).1, fun A R m h => (s_form L).kirillov n A R _ (A.move w m ν) fun g hg => by_contra fun ne => ?_⟩
  obtain ⟨a1, a2⟩ := H w l s
  have Q := (reductionTheory_matrix_holds (kv v) n).qs (n - 1)
  have t : RankinSelbergDefinitions.IsUnipotentFromRow (n - 1) (torus n c) := fun a b ha _ => by simp [torus, dg, diagonal_apply, Nat.sub_eq_zero_of_le ha]
  rw [show g = torus n c * ((torus n c)⁻¹ * g * torus n c) * (torus n c)⁻¹ by group] at ne
  obtain ⟨u, hu, k, hk, e2⟩ := (s_mirabolic K v L _ c d _ S a2).1 _ (.inl (Q.2.1 _ _ (Q.2.1 _ _ (Q.2.2 _ t) hg) t)) ne
  have r := a2.right (u * 1) k hk
  have l := a2.left u 1 hu
  beta_reduce at l
  rw [← e2, l, mul_one, mul_inv_cancel, a1, h] at r
  exact ne (by simpa only [mul_zero] using r)

section
variable (h : Set.BijOn (π.coef Λ) Set.univ A.W)
include h
theorem mem (x) : π.coef Λ x ∈ A.W := h.mapsTo trivial
theorem inj : Function.Injective (coefMap π Λ) := Set.injOn_univ.1 h.injOn
theorem whittaker : π.Whittaker L Λ := fun u x hu => by simpa [Adm.coef] using Space.left (mem h x) u 1 hu
theorem exists_one {S : Subrepresentation π.ρ} (hS : S ≠ ⊥) : ∃ x ∈ S.toSubmodule, Λ x = 1 := by
  obtain ⟨x, m, x0⟩ := sub_ne_bot.1 hS
  obtain ⟨g, hg⟩ := Function.ne_iff.1 ((map_ne_zero_iff _ (inj h)).2 x0)
  exact ⟨(Λ (π.ρ g x))⁻¹ • π.ρ g x, S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule g m), by rw [map_smul]; exact inv_mul_cancel₀ hg⟩
theorem exists_one' : ∃ x, Λ x = 1 := by
  obtain ⟨w, m, e⟩ := A.exists_one
  obtain ⟨x, -, rfl⟩ := h.surjOn m
  exact ⟨x, (coef_one x).symm.trans e⟩
variable (R : A.Regular)
include R
theorem unitary : ∃ b : InnerProductSpace.Core ℂ π.V, (∀ g x y, b.inner (π.ρ g x) (π.ρ g y) = b.inner x y) ∧ ∀ x y, b.inner y x = form L (π.coef Λ x) (π.coef Λ y) :=
  (RegularInnerProduct.core _ (inj h) (mem h)).imp fun b hb => ⟨fun g x y => by
    rw [hb, hb]; exact (congrArg₂ (form L) (coef_move y g) (coef_move x g)).trans ((s_form L).invariant n A g R _ (mem h y) _ (mem h x)), hb⟩
theorem kill (e : Level v) : ∃ ν, ∀ x, Fixed π.ρ (e.grp n) x → (∀ Λ', π.Whittaker L Λ' → Λ' (comb π.ρ ν x) = Λ' x) ∧ (Λ x = 0 → comb π.ρ ν x = 0) :=
  (howe L n e).imp fun ν H x hx => ⟨fun Λ' w => (coef_one _).symm.trans ((congrFun (coef_comb Λ' ν x) 1).trans ((H _ (left w x) (sml hx)).1.trans (coef_one x))),
    fun z => (map_eq_zero_iff _ (inj h)).1 ((coef_comb Λ ν x).trans ((H _ (left (whittaker h) x) (sml hx)).2 A R (mem h x) ((coef_one x).trans z)))⟩
theorem one : π.OneWhittaker L Λ := fun Λ' => by
  refine ⟨fun w => ?_, fun ⟨a, e⟩ u x hu => by simp [e, whittaker h u x hu, mul_left_comm]⟩
  obtain ⟨y, hy⟩ := exists_one' h
  refine ⟨Λ' y, LinearMap.ext fun x => ?_⟩
  obtain ⟨e, he⟩ := level (x - Λ x • y)
  obtain ⟨ν, H⟩ := kill h R e
  have := (H _ he).1 Λ' w
  rw [(H _ he).2 (by simp [hy])] at this
  simpa [sub_eq_zero, mul_comm] using this.symm
theorem irreducible : π.ρ.IsIrreducible := by
  obtain ⟨y, hy⟩ := exists_one' h
  obtain ⟨b, hb, -⟩ := unitary h R
  refine isIrreducible_iff.2 ⟨⟨y, 0, fun e => by simp [e] at hy⟩, fun S hS => by_contra fun ne => ?_⟩
  obtain ⟨S', hS', dis⟩ := complement b hb ne
  obtain ⟨x, m, e1⟩ := exists_one h hS
  obtain ⟨x', m', e1'⟩ := exists_one h hS'
  obtain ⟨d, hd⟩ := level x
  obtain ⟨d', hd'⟩ := level (x - x')
  obtain ⟨e, a, a'⟩ := d.exists_le d'
  obtain ⟨ν, H⟩ := kill h R e
  have := (H _ (hd'.mono (Level.mono a'))).2 (by rw [map_sub, e1, e1', sub_self])
  rw [map_sub, sub_eq_zero] at this
  simpa [dis _ (comb_mem_sub m ν) (this ▸ comb_mem_sub m' ν), e1] using (H _ (hd.mono (Level.mono a))).1 Λ (whittaker h)
end
end RegularSpaceTempered

end GeneralLinearForms.LocalBijection
