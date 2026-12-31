import Gln.AnabelianGeometry.CoveringTowers.Crowell.Rigidity
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.BrauerCharts
import Gln.AnabelianGeometry.CoveringTowers.First.Main
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Main
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Cocycle
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Irreducible
import Gln.AnabelianGeometry.CoveringTowers.Surface.Main
import Gln.AnabelianGeometry.CoveringTowers.Unique.Uniqueness

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

variable {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p (n + 1) G}

namespace Uniqueness

variable {T : Type} [CommGroup T] [TopologicalSpace T] {F : TraceFamily ρ T} {K K' : Crowell p T}

def HasMembers (A : K.Action F.act) : Prop :=
  ∀ (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T)), χ ≠ 1 → ∀ γ ∈ F.stabilizer χ,
    K.HasFibreTrace (A.rep γ) χ hχ (Iwasawa.eval p χ hχ (F.trace γ))

def linear (A : K.Action F.act) : kernel ρ →* Module.End (Iwasawa p T) K.module where
  toFun ν := ⟨(A.rep ν).toAddHom, fun a v => (A.semilinear ν a v).trans (by rw [F.map_act_kernel]; rfl)⟩
  map_one' := LinearMap.ext fun v => LinearMap.congr_fun (map_one A.rep) v
  map_mul' ν ν' := LinearMap.ext fun v => LinearMap.congr_fun (map_mul A.rep ν.1 ν'.1) v

theorem linear_apply (A : K.Action F.act) (ν : kernel ρ) (v : K.module) : linear A ν v = A.rep ν v := rfl

theorem rep_linear (A : K.Action F.act) (γ : G) (ν : kernel ρ) (v : K.module) :
    A.rep γ (linear A ν v) = linear A (MulAut.conjNormal γ ν) (A.rep γ v) := by
  simp [linear_apply]

variable {A : K.Action F.act} {A' : K'.Action F.act}

theorem HasMembers.trace_linear (h : HasMembers A) (ν : kernel ρ) : K.trace (linear A ν) = F.trace ν :=
  have := F.isFree
  have := F.nontrivial
  Iwasawa.ext_eval_ne_one fun χ hχ hne => (Crowell.hasFibreTrace_trace _ hχ hne).unique
    (h χ hχ hne ν (F.kernel_le_stabilizer χ ν.2)) hne

variable [IsTopologicalGroup T]

theorem isGood_linear (A : K.Action F.act) : K.IsGood (Set.range (linear A)) :=
  (firstLayerStep p (n + 1) G ρ T F.equiv F.act K A (Nat.succ_le_succ F.genus) F.prime F.equiv_act _
    (Large.ker_mem ρ.hom)).mono fun _ ⟨ν, hν, h⟩ => ⟨⟨ν, hν⟩, LinearMap.ext fun v => (h v).symm⟩

omit [IsTopologicalGroup T] in
theorem exists_trace_ne_zero {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T)) (hne : χ ≠ 1) {γ : G}
    (hγ : γ ∈ F.stabilizer χ) : ∃ ν : kernel ρ, Iwasawa.eval p χ hχ (F.trace (γ * ν)) ≠ 0 := by
  obtain ⟨r, hr⟩ := F.member χ hχ (F.stabilizer χ) hne fun _ h => h
  have span := F.isIrreducible χ hχ hne
    (r.toMonoidHom.comp (Subgroup.inclusion (F.kernel_le_stabilizer χ))) fun ν => (hr _).1
  by_contra! h
  have : Matrix.traceLinearMap _ _ _ ∘ₗ LinearMap.mulLeft (PadicAlgCl p) (r ⟨γ, hγ⟩) = 0 :=
    LinearMap.ext_on_range span fun ν =>
      (congrArg Matrix.trace (map_mul r _ _)).symm.trans ((hr _).1.trans (h ν))
  have e : (r ⟨γ, hγ⟩ * r ⟨γ, hγ⟩⁻¹).trace = 0 := LinearMap.congr_fun this _
  rw [← map_mul, mul_inv_cancel, map_one, Matrix.trace_one, Nat.cast_eq_zero] at e
  exact Nat.ne_of_gt F.genus (by simpa using e)

theorem HasMembers.exists_linearEquiv (h : HasMembers A) (h' : HasMembers A') :
    ∃ (f : K.module ≃ₗ[Iwasawa p T] K'.module) (ψ : G →ₜ* ℤ_[p]),
      ∀ γ v, f (A.rep γ v) = ψ γ • A'.rep γ (f v) := by
  obtain ⟨f, hf⟩ := (isGood_linear A).exists_linearEquiv (linear A')
    fun ν => by rw [h.trace_linear, h'.trace_linear]
  have bij (γ) : Function.Bijective fun v => A'.rep γ (f v) := (A'.rep.apply_bijective γ).comp f.bijective
  have (γ : G) : ∃ a : Iwasawa p T, ∀ v, f (A.rep γ v) = a • A'.rep γ (f v) :=
    (isGood_linear A).exists_eq_smul_of_isSemilinear (A.base_bijective γ)
      ⟨by simp, by simp [A'.semilinear]⟩ (bij γ) ⟨by simp, by simp [A.semilinear]⟩ <|
        Set.forall_mem_range.2 fun ν =>
          ⟨linear A' (MulAut.conjNormal γ ν), fun v => by simp only [hf, rep_linear, and_self]⟩
  choose δ hδ using this
  have unique {γ a} (e : ∀ v, f (A.rep γ v) = a • A'.rep γ (f v)) : δ γ = a :=
    eq_of_smul_eq_smul ((bij γ).2.forall.2 fun v => (hδ γ v).symm.trans (e v))
  have mul (γ γ') : δ (γ * γ') = δ γ * Iwasawa.map p (F.act γ) (δ γ') :=
    unique fun v => by simp only [map_mul, Module.End.mul_apply, hδ, A'.semilinear, mul_smul]
  have ker (γ) (e : ρ.hom γ = 1) : δ γ = 1 := unique fun v => (hf ⟨γ, e⟩ v).trans (one_smul ..).symm
  have fixed (γ χ hχ) (hne : χ ≠ 1) (hγ : γ ∈ F.stabilizer χ) : Iwasawa.eval p χ hχ (δ γ) = 1 := by
    obtain ⟨ν, hν⟩ := exists_trace_ne_zero hχ hne hγ
    have mem := mul_mem hγ (F.kernel_le_stabilizer χ ν.2)
    refine (mul_eq_right₀ hν).1 (((h' χ hχ hne _ mem).smul (δ γ)).unique
      ((h χ hχ hne _ mem).of_linearEquiv f fun v => ?_) hne)
    rw [hδ, mul, ker ν ν.2, map_one, mul_one]
  obtain ⟨ψ, _, ⟨u, rfl⟩, e⟩ := Cocycle.exists_character_mul_coboundary F.equiv_act
    (by have := F.prime; omega) mul ker fixed
  refine ⟨f.trans (.smulOfUnit u), ψ, fun γ v => ?_⟩
  change u.1 • f _ = ψ γ • A'.rep γ (u.1 • f v)
  rw [hδ, smul_smul, e, A'.semilinear, smul_assoc]

theorem exists_action {X : Level p (n + 1) 1 G} {V : Family p X.group} (h : Standing ρ X)
    {F : TraceFamily ρ (Layer X.kernel)} {s : G →ₜ* X.group} (hF : F.Represents V s) {L : Lift X}
    (hL : Agree X V L.family) {S : System X} (hS : S.IsAlexander L) (ho : IsOpenIn X.kernel X.kernel) :
    ∃ A : (S.complex ⟨X.kernel, ho, le_rfl⟩).Action F.act, HasMembers A ∧
      ∀ e (x : X.kernel) v, e.1 = x * s (X.proj e.1) → (S.action ⟨X.kernel, ho, le_rfl⟩).rep e v =
        Iwasawa.of p (Layer.mk _ x) • A.rep (X.proj e.1) v := by
  let U : Cover X := ⟨X.kernel, ho, le_rfl⟩
  have mem (e : X.group) : e ∈ U.normalizer := (Subgroup.normalizer_eq_top X.kernel).ge trivial
  let t : G →* U.normalizer := s.toMonoidHom.codRestrict _ fun _ => mem _
  have act (γ) : Layer.act X.kernel (t γ) = F.act γ :=
    DFunLike.ext _ _ <| (Layer.mk_surjective _).forall.2 fun x =>
      (hF.act_mk (s γ) x).symm.trans (by rw [hF.proj_apply])
  refine ⟨⟨(S.action U).rep.comp t, fun γ => act γ ▸ (S.action U).semilinear (t γ),
    fun v => ((S.action U).continuous v).comp (s.continuous.subtype_mk _)⟩,
    fun χ hχ hne γ hγ => ?_, fun e x v he => ?_⟩
  · have fix : s γ ∈ characterStabilizer (χ.comp (Layer.mk X.kernel).toMonoidHom) :=
      mem_characterStabilizer_layer_iff.2
        ⟨mem _, fun x => (congrArg (fun f : _ →ₜ* _ => χ (f x)) (act γ)).trans (hγ x)⟩
    have e := (hF.interpolates γ χ hχ hne fix).trans (congrFun
      (hL.member_eq (χ := χ.comp (Layer.mk X.kernel).toMonoidHom) ho
        (hχ.preimage (Layer.mk X.kernel).continuous)) (s γ))
    exact (congrArg _ e).mpr ((memberStep h L S hS).2 U χ hχ (t γ) hne fix)
  · have : e = (⟨x, mem _⟩ * t (X.proj e.1) : U.normalizer) := Subtype.ext he
    conv_lhs => rw [this, map_mul]
    exact S.inner U x _

end Uniqueness

variable {X : Level p (n + 1) 1 G} {V : Family p X.group}

theorem isomorphic_of_agree (h : Standing ρ X)
    {F : TraceFamily ρ (Layer X.kernel)} {s : G →ₜ* X.group} (hF : F.Represents V s) {L L' : Lift X}
    (hL : Agree X V L.family) (hL' : Agree X V L'.family) : L.Isomorphic L' := by
  obtain ⟨S, hS⟩ := alexanderStep h L
  obtain ⟨S', hS'⟩ := alexanderStep h L'
  refine uniquenessStep h L L' S S' hS hS' ?_
  rintro ⟨U, ho, hU⟩
  obtain rfl : U = X.kernel := le_antisymm ho.le hU
  obtain ⟨A, hA, eA⟩ := Uniqueness.exists_action h hF hL hS ho
  obtain ⟨A', hA', eA'⟩ := Uniqueness.exists_action h hF hL' hS' ho
  obtain ⟨f, ψ, hf⟩ := hA.exists_linearEquiv hA'
  refine ⟨f, (ψ.comp X.proj).comp ⟨Subgroup.subtype _, continuous_subtype_val⟩, fun e v => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : X.kernel, e.1 = x * s (X.proj e.1) :=
    ⟨⟨e.1 * (s (X.proj e.1))⁻¹, by simp [hF.proj_apply]⟩, by simp⟩
  rw [eA e x _ hx, eA' e x _ hx, map_smul, hf, smul_comm]
  rfl

end MainClauses.AnabelianReciprocity.Tower.Metabelian
