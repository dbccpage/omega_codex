import Gln.AnabelianGeometry.CoveringTowers.Algebra.Charpoly
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Characters
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Block
import Gln.AnabelianGeometry.CoveringTowers.Traces.Pseudocharacter

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

open Matrix

variable {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p (n + 1) G} {T : Type}
  [CommGroup T] [TopologicalSpace T]

theorem multiplier_eq_one_of_mem {γ : G} (h : ρ.hom γ ∈ symplecticGroup (Fin (n + 1)) ℤ_[p]) :
    ρ.multiplier γ = 1 := by
  have := congrFun₂ ((ρ.similitude γ).symm.trans (SymplecticGroup.mem_iff.1 h)) (.inr 0) (.inl 0)
  simpa [J] using this

theorem hom_kernel (ν : kernel ρ) : ρ.hom ν = 1 := ν.2

theorem multiplier_kernel (ν : kernel ρ) : ρ.multiplier ν = 1 :=
  multiplier_eq_one_of_mem (hom_kernel ν ▸ one_mem _)

namespace TraceFamily

variable (F : TraceFamily ρ T)

include F in
theorem isFree : IsFree p T := .of_equiv_pi F.equiv

include F in
theorem nontrivial : Nontrivial T := F.equiv.toEquiv.nontrivial

include F in
theorem isUnit_natCast {a : ℕ} (h₀ : 0 < a) (h : a ≤ 4 * n + 2) : IsUnit (a : ℤ_[p]) := by
  have := F.prime
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact Nat.coprime_of_lt_prime h₀.ne' (by omega) Fact.out

include F in
theorem isUnit_two : IsUnit (2 : ℤ_[p]) := by simpa using F.isUnit_natCast two_pos (by omega)

include F in
theorem isUnit_card : IsUnit (Fintype.card (Index n) : ℤ_[p]) :=
  have := F.genus
  F.isUnit_natCast (by simp; omega) (by simp; omega)

theorem ext_equiv {x y : T} (h : (F.equiv x).toAdd = (F.equiv y).toAdd) : x = y := F.equiv.injective h

theorem act_mul (γ δ : G) (x : T) : F.act (γ * δ) x = F.act γ (F.act δ x) :=
  F.ext_equiv (by simp only [F.equiv_act, map_mul, mulVec_mulVec])

theorem act_kernel (ν : kernel ρ) (x : T) : F.act ν x = x :=
  F.ext_equiv (by rw [F.equiv_act, hom_kernel, one_mulVec])

theorem act_one (x : T) : F.act 1 x = x := F.act_kernel 1 x

theorem act_inv_act (γ : G) (x : T) : F.act γ⁻¹ (F.act γ x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (γ : G) (x : T) : F.act γ (F.act γ⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem continuous_act : Continuous fun a : G × T => F.act a.1 a.2 := by
  have : Continuous fun a : G × T => ρ.hom a.1 *ᵥ (F.equiv a.2).toAdd :=
    (ρ.hom.continuous.comp continuous_fst).matrix_mulVec
      (continuous_toAdd.comp (F.equiv.continuous.comp continuous_snd))
  exact (F.equiv.symm.continuous.comp (continuous_ofAdd.comp this)).congr fun a => by
    simp only [Function.comp_apply, ← F.equiv_act, ofAdd_toAdd]
    exact F.equiv.symm_apply_apply _

theorem map_act_mul (γ δ : G) (a : Iwasawa p T) :
    Iwasawa.map p (F.act (γ * δ)) a = Iwasawa.map p (F.act γ) (Iwasawa.map p (F.act δ) a) := by
  rw [Iwasawa.map_map, show F.act (γ * δ) = (F.act γ).comp (F.act δ) from
    ContinuousMonoidHom.ext (F.act_mul γ δ)]

theorem map_act_kernel (ν : kernel ρ) (a : Iwasawa p T) : Iwasawa.map p (F.act ν) a = a :=
  Iwasawa.map_eq_self (F.act_kernel ν) a

theorem map_act_one (a : Iwasawa p T) : Iwasawa.map p (F.act 1) a = a := F.map_act_kernel 1 a

theorem toPlane_eq {x : T} {s : Fin 2 → ℤ_[p]} {w : Index n → ℤ_[p]}
    (h : (F.equiv x).toAdd = blockVector s w) : F.toPlane x = .ofAdd s := by
  change Multiplicative.ofAdd (fun i => (F.equiv x).toAdd ((splitIndex n).symm (.inl i))) = _
  simp [h, blockVector]

theorem toPlane_surjective : Function.Surjective F.toPlane := fun s =>
  ⟨F.equiv.symm (.ofAdd (blockVector s.toAdd 0)), F.toPlane_eq (s := s.toAdd) (w := 0) (by simp)⟩

theorem toPlane_act {γ : G} {B : Matrix (Fin 2) (Fin 2) ℤ_[p]} {A : Matrix (Index n) (Index n) ℤ_[p]}
    (h : ρ.hom γ = block B A) (x : T) : F.toPlane (F.act γ x) = planeMap B (F.toPlane x) := by
  obtain ⟨s, w, e⟩ := exists_eq_blockVector (F.equiv x).toAdd
  rw [F.toPlane_eq e]
  exact F.toPlane_eq (s := B *ᵥ s) (w := A *ᵥ w) (by rw [F.equiv_act, h, e, block_mulVec])

theorem toPlane_act_of_block_one {γ : G} {A : Matrix (Index n) (Index n) ℤ_[p]}
    (h : ρ.hom γ = block 1 A) (x : T) : F.toPlane (F.act γ x) = F.toPlane x :=
  (F.toPlane_act h x).trans (congrArg Multiplicative.ofAdd (one_mulVec _))

theorem augmentation_trace_of_block {γ : G} {A : Matrix (Index n) (Index n) ℤ_[p]}
    (hA : A ∈ symplecticGroup (Fin n) ℤ_[p]) (h : ρ.hom γ = block 1 A) :
    Iwasawa.augmentation p T (F.trace γ) = A.trace := by
  rw [F.augmentation_trace, multiplier_eq_one_of_mem (h ▸ block_mem det_one hA), h, trace_block,
    trace_one, Fintype.card_fin]
  ring

theorem augmentation_trace_kernel (ν : kernel ρ) :
    Iwasawa.augmentation p T (F.trace ν) = Fintype.card (Index n) := by
  rw [F.augmentation_trace_of_block (one_mem _) ((hom_kernel ν).trans block_one.symm), trace_one]

def stabilizer (χ : T →* PadicAlgCl p) : Subgroup G where
  carrier := {γ | ∀ x, χ (F.act γ x) = χ x}
  one_mem' x := by rw [act_one]
  mul_mem' {γ δ} hγ hδ x := by rw [act_mul, hγ, hδ]
  inv_mem' {γ} hγ x := by rw [← hγ, act_act_inv]

theorem kernel_le_stabilizer (χ : T →* PadicAlgCl p) : kernel ρ ≤ F.stabilizer χ :=
  fun ν h x => congrArg χ (F.act_kernel ⟨ν, h⟩ x)

theorem det_eq {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T)) (h : χ ≠ 1) {H : Subgroup G}
    (hH : H ≤ F.stabilizer χ) (r : H →* Matrix (Index n) (Index n) (PadicAlgCl p))
    (hr : ∀ γ, (r γ).trace = Iwasawa.eval p χ hχ (F.trace γ)) (γ : H) :
    (r γ).det = algebraMap ℤ_[p] _ (ρ.multiplier γ) ^ n := by
  obtain ⟨r', hr'⟩ := F.member χ hχ H h fun _ h => hH h
  rw [← (hr' γ).2, det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff,
    Charpoly.eq_of_trace_pow_eq (B := r' γ) fun k => by rw [← map_pow, ← map_pow, hr, (hr' _).1]]

section Quotient

variable {T' : Type} [CommGroup T'] [TopologicalSpace T'] {π : T →ₜ* T'} {H : Subgroup G}

theorem exists_representation (hπ : Function.Surjective π) (hH : ∀ γ ∈ H, ∀ x, π (F.act γ x) = π x)
    (χ : T' →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T')) (h : χ ≠ 1) :
    ∃ r : H →ₜ* Matrix (Index n) (Index n) (PadicAlgCl p),
      ∀ γ, (r γ).trace = Iwasawa.eval p χ hχ (Iwasawa.map p π (F.trace γ)) := by
  obtain ⟨r, hr⟩ := F.member _ (Iwasawa.isOpen_ker_comp hχ π) H
    (fun e => h (MonoidHom.ext (hπ.forall.2 fun x => DFunLike.congr_fun e x)))
    fun γ hγ x => congrArg χ (hH γ hγ x)
  exact ⟨r, fun γ => by rw [Iwasawa.eval_map, (hr γ).1]⟩

variable [IsFree p T'] [Nontrivial T']

theorem isTrace_map (hπ : Function.Surjective π) (hH : ∀ γ ∈ H, ∀ x, π (F.act γ x) = π x) :
    IsTrace (Index n) fun γ : H => Iwasawa.map p π (F.trace γ) := by
  have key {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Field K] (e : ι ≃ κ)
      (r : H →* Matrix ι ι K) : ∃ r' : H →* Matrix κ κ K, ∀ γ, (r' γ).trace = (r γ).trace :=
    ⟨(reindexAlgEquiv K K e).toMonoidHom.comp r, fun γ => e.symm.sum_comp fun i => r γ i i⟩
  obtain ⟨Ω, _, i, r, hi, hr⟩ := IsPseudocharacter.of_forall (n := n + n)
    (τ := fun γ : H => Iwasawa.map p π (F.trace γ))
    (fun χ : {χ : T' →* PadicAlgCl p // IsOpen (χ.ker : Set T') ∧ χ ≠ 1} =>
      (Iwasawa.eval p χ.1 χ.2.1).toRingHom)
    (fun a ha => Iwasawa.ext_eval_ne_one fun χ hχ h => (ha ⟨χ, hχ, h⟩).trans (map_zero _).symm)
    fun χ => by
      obtain ⟨r, hr⟩ := F.exists_representation hπ hH χ.1 χ.2.1 χ.2.2
      obtain ⟨r', hr'⟩ := key finSumFinEquiv r.toMonoidHom
      exact ⟨r', fun γ => (hr' γ).trans (hr γ)⟩
  obtain ⟨r', hr'⟩ := key finSumFinEquiv.symm r
  exact ⟨Ω, _, i, r', hi, fun γ => (hr' γ).trans (hr γ)⟩

theorem continuous_map_trace (hπ : Function.Surjective π) (hH : ∀ γ ∈ H, ∀ x, π (F.act γ x) = π x) :
    Continuous fun γ : H => Iwasawa.map p π (F.trace γ) := by
  obtain ⟨_, _, _⟩ := IsFree.profinite p T'
  have : Continuous fun (a : Iwasawa p T')
      (χ : {χ : T' →* PadicAlgCl p // IsOpen (χ.ker : Set T') ∧ χ ≠ 1}) => Iwasawa.eval p χ.1 χ.2.1 a :=
    continuous_pi fun χ => Iwasawa.continuous_eval_character χ.2.1
  refine (this.isClosedEmbedding fun a b e => Iwasawa.ext_eval_ne_one fun χ hχ h =>
    congrFun e ⟨χ, hχ, h⟩).continuous_iff.2 (continuous_pi fun χ => ?_)
  obtain ⟨r, hr⟩ := F.exists_representation hπ hH χ.1 χ.2.1 χ.2.2
  exact r.continuous.matrix_trace.congr hr

theorem map_trace_conj {γ h : G} (hh : ∀ x, π (F.act (γ * h * γ⁻¹) x) = π x) :
    Iwasawa.map p π (F.trace (γ * h * γ⁻¹)) = Iwasawa.map p π (Iwasawa.map p (F.act γ) (F.trace h)) :=
  Iwasawa.ext_eval_ne_one fun χ hχ _ => by
    rw [Iwasawa.eval_map, Iwasawa.eval_map χ]
    exact F.eval_conj _ _ γ h fun x => congrArg χ (hh x)

end Quotient

theorem isTrace_kernel : IsTrace (Index n) fun ν : kernel ρ => F.trace ν := by
  have := F.isFree
  have := F.nontrivial
  simpa only [Iwasawa.map_id, AlgHom.id_apply] using
    F.isTrace_map (π := .id T) Function.surjective_id fun ν h => F.act_kernel ⟨ν, h⟩

theorem continuous_trace_kernel : Continuous fun ν : kernel ρ => F.trace ν := by
  have := F.isFree
  have := F.nontrivial
  simpa only [Iwasawa.map_id, AlgHom.id_apply] using
    F.continuous_map_trace (π := .id T) Function.surjective_id fun ν h => F.act_kernel ⟨ν, h⟩

theorem trace_conjNormal (γ : G) (ν : kernel ρ) :
    F.trace (MulAut.conjNormal γ ν) = Iwasawa.map p (F.act γ) (F.trace ν) := by
  have := F.isFree
  have := F.nontrivial
  simpa only [Iwasawa.map_id, AlgHom.id_apply, MulAut.conjNormal_apply] using
    F.map_trace_conj (π := .id T) (γ := γ) (h := ν) (F.act_kernel (MulAut.conjNormal γ ν))

end TraceFamily

end MainClauses.AnabelianReciprocity.Tower.Metabelian
