import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Schur
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Span
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Taylor
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Cosets

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist

open Matrix

variable {p g n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} {V : Family p Φ.group}
  {θ : Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p)} {χ χ' : Φ.kernel →* PadicAlgCl p}

namespace Scalar

theorem inf_le_fixer_twistBy : fixer χ ⊓ fixer θ ≤ fixer (twistBy χ θ) :=
  fun _ hc x => congrArg₂ (· • ·) (hc.1 x) (hc.2 x)

theorem conj_mem_fixer (a : intertwiners θ) {c : Φ.group} (hc : c ∈ fixer θ) :
    a.1.1⁻¹ * c * a.1.1 ∈ fixer θ := fun x => by
  have : θ (MulAut.conjNormal (a.1.1⁻¹ * c * a.1.1) x) * (a.1.2⁻¹ * 1 * a.1.2).1 =
    (a.1.2⁻¹ * 1 * a.1.2).1 * θ x := (a⁻¹ * fixerToIntertwiners θ ⟨c, hc⟩ * a).2 x
  rwa [mul_one, inv_mul_cancel, Units.val_one, mul_one, one_mul] at this

theorem memberTrace_twistBy_conj (hV : IsIntegralOn ρ Φ V) (hθ : IsOpen (θ.ker : Set Φ.kernel))
    (hχ : IsOpen (χ.ker : Set Φ.kernel)) (a : intertwiners θ)
    (h : ∀ x, χ (MulAut.conjNormal a.1.1 x) = χ' x) (c : Φ.group) :
    memberTrace V (twistBy χ θ) 1 c = memberTrace V (twistBy χ' θ) 1 (a.1.1⁻¹ * c * a.1.1) := by
  let θ' := (twistBy χ θ).comp (MulAut.conjNormal a.1.1).toMonoidHom
  have hθ' x : θ' x * a.1.2.1 = a.1.2.1 * twistBy χ' θ x := by
    change χ (MulAut.conjNormal a.1.1 x) • θ (MulAut.conjNormal a.1.1 x) * _ = _ * χ' x • θ x
    rw [smul_mul_assoc, mul_smul_comm, h, a.2 x]
  rw [← memberTrace_eq_of_intertwines a.1.2.isUnit hθ' (Commute.one_left _).eq,
    ← hV.memberTrace_conj (θ' := θ') (a := a.1.1) (isOpen_ker_twistBy hχ hθ) fun _ => rfl]
  congr 1
  group

theorem isIwasawaFunction_memberTrace {T : Type} [CommGroup T] [TopologicalSpace T]
    (hV : IsIntegralOn ρ Φ V) (hθ : IsRegularType ρ θ) (f : Φ.kernel →ₜ* T) {c : Φ.group}
    (hf : c ∈ fixer f) (hc : c ∈ fixer θ) :
    Taylor.IsIwasawaFunction fun χ => memberTrace V (twistBy (χ.comp f.toMonoidHom) θ) 1 c := by
  obtain ⟨a, ha⟩ := hV.exists_isClassMeasure c
  have : CompactSpace θ.ker := isCompact_iff_compactSpace.1 (θ.ker.isClosed_of_isOpen hθ.isOpen).isCompact
  let j : θ.ker →ₜ* Φ.kernel := ⟨θ.ker.subtype, continuous_subtype_val⟩
  obtain ⟨m, t, ht⟩ := Iwasawa.exists_right_transversal j hθ.isOpen.isOpenMap_subtype_val.isOpen_range
  obtain ⟨b, rfl⟩ := Iwasawa.exists_sum_map_mul_of j (fun x => (ht x).exists) a
  refine ⟨∑ i, (θ (t i)).trace ⊗ₜ Iwasawa.map p f (Iwasawa.map p j (b i) * Iwasawa.of p (t i)),
    fun χ hχ => ?_⟩
  have hχf := Iwasawa.isOpen_ker_comp hχ f
  have ho := isOpen_ker_twistBy hχf hθ.isOpen
  have hs := span_twistBy (χ.comp f.toMonoidHom) hθ.span
  refine .trans ?_ (hV.trace_eval ha ho hs (ne_one_of_one_lt hθ.one_lt hs)
    (fixerToIntertwiners _ ⟨c, inf_le_fixer_twistBy ⟨fun x => congrArg χ (hf x), hc⟩⟩).2)
  rw [mul_one, map_sum, map_sum, trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Taylor.value_tmul, Iwasawa.eval_map, map_mul, map_mul, Iwasawa.eval_of, Iwasawa.eval_of,
    Iwasawa.eval_map, Iwasawa.eval_map, ← Iwasawa.algHom_eval (IsScalarTower.toAlgHom ℤ_[p] (PadicAlgCl p) _)
      (Iwasawa.isOpen_ker_comp hχf j) (Iwasawa.isOpen_ker_comp ho j) fun x =>
        (Algebra.algebraMap_eq_smul_one _).trans (congrArg _ (MonoidHom.mem_ker.1 x.2).symm),
    IsScalarTower.toAlgHom_apply, ← Algebra.smul_def]
  change _ = trace (_ • χ.comp f.toMonoidHom (t i) • θ (t i))
  rw [smul_smul, trace_smul, smul_eq_mul, mul_comm]

theorem exists_character_of_eqOn [NeZero ((2 * g - 2) * n)] {W : Family p Φ.group}
    (hV : IsIntegralOn ρ Φ V) (hW : IsIntegralOn ρ Φ W) (hθ : IsOpen (θ.ker : Set Φ.kernel)) (hn : 1 < n)
    (hs : Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤) {L C : Subgroup Φ.group} [L.Normal]
    (hL : L ≤ C) (hC : C ≤ fixer θ) (hirr : IsIrreducibleCharacter L ((2 * g - 2) * n) (memberTrace W θ 1))
    (h : ∀ l ∈ L, memberTrace V θ 1 l = memberTrace W θ 1 l) :
    (∀ c : C, ∃ l ∈ L.subgroupOf C, memberTrace W θ 1 (c * l).1 ≠ 0) ∧
      ∃ ψ : C →* PadicAlgCl p, (∀ l ∈ L.subgroupOf C, ψ l = 1) ∧
        ∀ c : C, memberTrace V θ 1 c = ψ c * memberTrace W θ 1 c := by
  have {U} (hU : IsIntegralOn ρ Φ U) : ∃ r : C →* Matrix (Fin ((2 * g - 2) * n)) _ (PadicAlgCl p),
      ∀ c : C, memberTrace U θ 1 c = (r c).trace :=
    (hU.exists_representation_fixer hθ hs (ne_one_of_one_lt hn hs)).elim fun r hr =>
      ⟨r.toMonoidHom.comp (Subgroup.inclusion hC), fun c => hr (Subgroup.inclusion hC c)⟩
  obtain ⟨r, hr⟩ := this hW
  obtain ⟨r', hr'⟩ := this hV
  obtain ⟨r₀, hs₀, hr₀⟩ := hirr
  have hspan := Burnside.span_eq_top_of_trace_eq r₀.toMonoidHom (r.comp (Subgroup.inclusion hL)) hs₀
    fun l => (hr _).symm.trans (hr₀ l)
  obtain ⟨ψ, hψ, ht⟩ := Schur.exists_twist _ r r' hspan 1
    (fun l => by rw [← hr, ← hr', MonoidHom.one_apply, one_mul]; exact h l l.2)
    fun a l => ⟨⟨_, Subgroup.Normal.conj_mem' ‹_› _ l.2 a.1⟩, rfl, rfl⟩
  refine ⟨fun c => ?_, ψ, fun l hl => hψ ⟨l, hl⟩, fun c => by rw [hr, hr', ht]⟩
  obtain ⟨l, hl⟩ := Schur.exists_trace_mul_ne_zero hspan ((Group.isUnit c).map r)
  exact ⟨Subgroup.inclusion hL l, l.2, by rwa [hr, map_mul]⟩

theorem exists_invariant_character [NeZero ((2 * g - 2) * n)] (h : Setting ρ Φ) (hV : IsTwist ρ Φ V)
    (hθ : IsRegularType ρ θ) :
    ∃ κ : ↥(fixer θ ⊓ (ρ.hom.comp Φ.proj).toMonoidHom.ker) →* PadicAlgCl p,
      (∀ c, κ c * memberTrace (homologyTrace p) θ 1 c = memberTrace V θ 1 c) ∧
        ∀ (a : intertwiners θ) c, ∃ c', κ c' = κ c ∧ c'.1 = a.1.1⁻¹ * c.1 * a.1.1 := by
  let C := fixer θ ⊓ (ρ.hom.comp Φ.proj).toMonoidHom.ker
  have hW := isIntegralOn_homologyTrace h
  have : NeZero g := ⟨by have := h.genus; omega⟩
  obtain ⟨f, hsurj, hf⟩ := h.liesOver
  have hCf : C ≤ fixer f := fun c hc x => Multiplicative.toAdd.injective <| by
    rw [hf, show ρ.hom (Φ.proj c) = 1 from hc.2, one_mulVec]
  have hone : twistBy (MonoidHom.comp 1 f.toMonoidHom) θ = θ := MonoidHom.ext fun _ => one_smul ..
  obtain ⟨N, _, hN, hNθ⟩ := exists_normal_le hθ.isOpen
  obtain ⟨L, hL, -, -, hLs, hLθ, -, hirr⟩ := eventually_isIrreducibleCharacter h hθ.isOpen hθ.span
    (Filter.inter_mem (hV.eventually_memberTrace_twistBy hN) (Large.ker_mem (ρ.hom.comp Φ.proj)))
  have hinj : Function.Injective fun χ : _ →* PadicAlgCl p => χ.comp f.toMonoidHom :=
    fun _ _ => (MonoidHom.cancel_right hsurj).1
  obtain ⟨r, -, hr⟩ := hθ.irreducible
  obtain ⟨κ, hκ, hinv⟩ := Taylor.exists_character (L := L.subgroupOf C)
    (fun c : C => isIwasawaFunction_memberTrace hV.toIsIntegralOn hθ f (hCf c.2) c.2.1)
    (fun c : C => isIwasawaFunction_memberTrace hW hθ f (hCf c.2) c.2.1)
    (fun c => by
      simpa only [hone, hr, map_pow] using Schur.exists_trace_pow_ne_zero ((Group.isUnit c).map r))
    ((hinj.tendsto_cofinite.eventually hirr).mono fun χ hirr hχ =>
      have hχ := Iwasawa.isOpen_ker_comp hχ f
      exists_character_of_eqOn hV.toIsIntegralOn hW (isOpen_ker_twistBy hχ hθ.isOpen) hθ.one_lt
        (span_twistBy _ hθ.span) (fun l hl => ⟨hLθ hl, (hLs hl).2⟩)
        (fun c hc => inf_le_fixer_twistBy ⟨fun x => congrArg χ (hCf hc x), hc.1⟩) (hirr hχ)
        fun l hl => (hLs hl).1 n θ hNθ _ hχ 1)
  refine ⟨κ, fun c => by simpa only [hone] using (hκ c).symm, fun a c => ?_⟩
  let α : C →* C := .mk' (fun c => ⟨a.1.1⁻¹ * c * a.1.1, conj_mem_fixer a c.2.1,
    (MonoidHom.normal_ker _).conj_mem' _ c.2.2 _⟩) fun _ _ => Subtype.ext (by simp [mul_assoc])
  let σ : Multiplicative (Fin g ⊕ Fin g → ℤ_[p]) →ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]) :=
    ⟨(ρ.hom (Φ.proj a.1.1)).mulVecLin.toAddMonoidHom.toMultiplicative,
      (ρ.hom (Φ.proj a.1.1)).mulVecLin.continuous_on_pi⟩
  refine ⟨α c, hinv α σ (fun l hl => hL.conj_mem' _ hl _) (fun c χ hχ => ?_) c, rfl⟩
  have {U} (hU : IsIntegralOn ρ Φ U) :=
    memberTrace_twistBy_conj (χ' := (χ.comp σ.toMonoidHom).comp f.toMonoidHom) hU hθ.isOpen
      (Iwasawa.isOpen_ker_comp hχ f) a (fun x => congrArg χ (hf a.1.1 x)) c
  exact ⟨this hV.toIsIntegralOn, this hW⟩

end Scalar

theorem scalarStep (h : Setting ρ Φ) : ScalarStep ρ Φ := by
  intro V hV n θ hθ
  have : NeZero ((2 * g - 2) * n) := ⟨mul_ne_zero (by have := h.genus; omega) hθ.one_lt.ne_bot⟩
  have h₁ := ne_one_of_one_lt hθ.one_lt hθ.span
  obtain ⟨r, -, hr⟩ := (isIntegralOn_homologyTrace h).exists_representation hθ.isOpen hθ.span h₁
  obtain ⟨r', -, hr'⟩ := hV.toIsIntegralOn.exists_representation hθ.isOpen hθ.span h₁
  obtain ⟨r₀, hs₀, hr₀⟩ := hθ.irreducible
  obtain ⟨κ, hκ, hinv⟩ := Scalar.exists_invariant_character h hV hθ
  let i : ↥(fixer θ ⊓ (ρ.hom.comp Φ.proj).toMonoidHom.ker) →* intertwiners θ :=
    (fixerToIntertwiners θ).toMonoidHom.comp (Subgroup.inclusion inf_le_left)
  obtain ⟨ω, -, hω⟩ := Schur.exists_twist i r.toMonoidHom r'.toMonoidHom
    (Burnside.span_eq_top_of_trace_eq r₀.toMonoidHom _ hs₀ fun c => (hr (i c)).symm.trans (hr₀ c)) κ
    (fun c => (hr' (i c)).symm.trans ((hκ c).symm.trans (congrArg _ (hr (i c)))))
    fun a c => (hinv a c).imp fun c' hc' =>
      ⟨Subtype.ext (Prod.ext hc'.2 (by simp : 1 = a.1.2⁻¹ * 1 * a.1.2)), hc'.1⟩
  exact ⟨ω, fun a => by rw [hr, hr']; exact hω a⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist
