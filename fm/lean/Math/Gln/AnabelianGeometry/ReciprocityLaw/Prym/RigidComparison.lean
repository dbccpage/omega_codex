import Gln.AnabelianGeometry.ReciprocityLaw.Prym.RigidAction
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Rigid
open Filter Topology IntermediateField Module

variable {K : Type} [Field K] {X : Extension K} {p : ℕ} [Fact p.Prime] {O : Subgroup X.E}
  {θ : X.E → ℂ_[p]}

variable (θ) in
def symmetries : Subgroup (MulAut X.Δ) where
  carrier := {α | Continuous α ∧ ∀ x, θ (α x) = θ x}
  one_mem' := ⟨continuous_id, fun _ => rfl⟩
  mul_mem' hα hβ := ⟨hα.1.comp hβ.1, fun x => (hα.2 _).trans (hβ.2 x)⟩
  inv_mem' {α} hα := ⟨Continuous.continuous_symm_of_equiv_compact_to_t2 (f := α.toEquiv) hα.1,
    fun x => by simpa using (hα.2 (α⁻¹ x)).symm⟩

variable (θ) in
def stabiliser : Subgroup X.E := (symmetries θ).comap MulAut.conjNormal

theorem continuous_conjNormal (e : X.E) : Continuous (MulAut.conjNormal e : MulAut X.Δ) :=
  continuous_induced_rng.2 (by fun_prop : Continuous fun x : X.Δ => e * x * e⁻¹)

theorem mem_symmetries (hθ : IsCharacter O θ) {α : MulAut X.Δ} (hc : Continuous α)
    (h : ∀ x : X.Δ, x.1 ∈ O → θ (α x) = θ x) (hinv : ∀ x : X.Δ, x.1 ∈ O → θ (α⁻¹ x) = θ x) :
    α ∈ symmetries θ := by
  refine ⟨hc, fun x => ?_⟩
  by_cases hx : x.1 ∈ O
  · exact h x hx
  by_cases hαx : (α x).1 ∈ O
  · simpa using (hinv _ hαx).symm
  · rw [hθ.eq_zero hx, hθ.eq_zero hαx]

theorem mem_stabiliser (hO : X.IsCover O) (hθ : IsCharacter O θ) (e : X.E) :
    e ∈ stabiliser θ ↔ conj e θ = θ := by
  rw [conj_eq_self_iff]
  refine ⟨fun he x => ?_, fun he => ⟨continuous_conjNormal e, fun x => he x⟩⟩
  by_cases hx : x ∈ X.Δ
  · exact he.2 ⟨x, hx⟩
  · rw [hθ.eq_zero fun h => hx (by simpa using hO.le_Δ h), hθ.eq_zero fun h => hx (hO.le_Δ h)]

theorem eventually_mem_symmetries (hO : X.IsCover O) (hθ : IsCharacter O θ) {A : Type} [Group A]
    [TopologicalSpace A] (ρ : A →* MulAut X.Δ) (hρ : Continuous fun z : A × X.Δ => ρ z.1 z.2) :
    ∀ᶠ a in 𝓝 1, ρ a ∈ symmetries θ := by
  have hopen := (Extension.isCover_iff.1 (hθ.isCover_ker hO)).2
  have : ∀ᶠ a in 𝓝 1, ∀ x ∈ Set.univ, ρ a x * x⁻¹ ∈ hθ.ker.subgroupOf X.Δ :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
      (hopen.preimage (hρ.mul continuous_snd.inv)).mem_nhds (by simp)
  filter_upwards [this] with a ha
  refine ⟨hρ.comp (Continuous.prodMk_right a), fun x => ?_⟩
  have hx : θ ((ρ a x).1 * x.1⁻¹) = 1 := ha x trivial
  simpa [hx] using hθ.map_mul_left (hθ.mem_of_eq_one hx) x

theorem exists_restriction (hO : X.IsCover O) (hθ : IsCharacter O θ) (ψ : O.subgroupOf X.Δ →* ℂ_[p])
    (hψ : ∀ x, ψ x = θ x.1) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p]))
    (hH : ∀ l, l ∈ H ↔ l ∈ ProPGrothendieck.AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ d x, l (MulAut.conjNormal d x) = ψ d * l x) :
    ∃ β : part θ ≃ₗ[ℂ_[p]] H, ∀ l x, (β l).1 x = l.1 x.1.1 := by
  classical
  have hker (x : ψ.ker) : θ x.1.1 = 1 := (hψ _).symm.trans x.2
  let lift (x : X.E) (hx : θ x = 1) : ψ.ker :=
    ⟨⟨⟨x, hO.le_Δ (hθ.mem_of_eq_one hx)⟩, hθ.mem_of_eq_one hx⟩, (hψ _).trans hx⟩
  let res : part θ →ₗ[ℂ_[p]] H :=
    (LinearMap.funLeft _ _ fun x : ψ.ker => x.1.1.1).restrict fun l hl => (hH _).2
      ⟨⟨hl.2.1.continuousOn.comp_continuous (by fun_prop) hker,
        fun x y => hl.2.1.map_mul _ (hker x) _ (hker y), by simp⟩,
        fun d x => hψ d ▸ hl.2.2 d.1 x.1.1 (hθ.ne_zero d.2)⟩
  refine ⟨.ofBijective res ⟨fun l l' h => ?_, fun ⟨l, hl⟩ => ?_⟩, fun _ _ => rfl⟩
  · ext x
    by_cases hx : θ x = 1
    · exact congrArg (·.1 (lift x hx)) h
    · rw [l.2.1 x hx, l'.2.1 x hx]
  obtain ⟨⟨hcont, hadd, -⟩, hconj⟩ := (hH l).1 hl
  obtain ⟨f, hf, hzero⟩ : ∃ f : X.E → ℂ_[p], (∀ x hx, f x = l (lift x hx)) ∧ ∀ x, θ x ≠ 1 → f x = 0 :=
    ⟨fun x => if hx : θ x = 1 then l (lift x hx) else 0, fun x hx => by simp [hx],
      fun x hx => by simp [hx]⟩
  refine ⟨⟨f, hzero, ⟨?_, fun x hx y hy => ?_⟩, fun d x hd => ?_⟩,
    Subtype.ext (funext fun x => hf _ (hker x))⟩
  · refine continuousOn_iff_continuous_domRestrict.2 (.congr ?_ fun x => (hf x.1 x.2).symm)
    exact hcont.comp (((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _)
  · rw [hf x hx, hf y hy, ← hadd]
    exact hf _ (hθ.ker.mul_mem hx hy)
  · rw [hθ.ne_zero_iff] at hd
    by_cases hx : θ x = 1
    · rw [hf x hx, ← hψ ⟨⟨d, hO.le_Δ hd⟩, hd⟩, ← hconj]
      exact hf _ ((hθ.map_conj hd x).trans hx)
    · rw [hzero x hx, hzero _ (by rwa [hθ.map_conj hd]), mul_zero]

structure Comparison (Y : LocalCurve X p) (θ : X.E → ℂ_[p])
    (C : IntermediateField (PadicAlgCl p) Y.Ω) (d : X.Δ) where
  onPart : symmetries θ →* End ℂ_[p] (part θ)
  onCurve : symmetries θ → End ℂ_[p] (ProPGrothendieck.AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => C)
  map : part θ →ₗ[ℂ_[p]] ProPGrothendieck.AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => C
  isCurve : ProPGrothendieck.Cv C ∅
  onPart_apply : ∀ α l x, (onPart α l).1 (α.1 x) = l.1 x
  injective : Function.Injective map
  map_onPart : ∀ α l, map (onPart α l) = onCurve α (map l)
  range_eq : ∀ δ : symmetries θ, (∀ x, δ.1 x = d * x * d⁻¹) →
    map.range = (onCurve δ).eigenspace (θ d)⁻¹
  induced : ∀ (α : symmetries θ) (γ : RingAut Y.Ω) (g : PadicAlgCl p → PadicAlgCl p),
    (∀ c, γ (algebraMap _ Y.Ω c) = algebraMap _ Y.Ω (g c)) → Induces Y γ α.1 → Induces Y γ⁻¹ α.1⁻¹ →
    ProPGrothendieck.AbsoluteGenusZero.IsCurvePermutingAction (fun _ : Fin 1 => C) g 1 (fun _ => γ) (onCurve α)

variable {Y : LocalCurve X p} {C : IntermediateField (PadicAlgCl p) Y.Ω} {d : X.Δ}

theorem nonempty_comparison (hO : X.IsCover O) (hθ : IsCharacter O θ) (hle : Y.M ≤ C)
    (hC : ∀ u, θ (Y.h u) = 1 ↔ ∀ z ∈ C, u.1 z = z) (hd : d.1 ∈ O)
    (hgen : ∀ x ∈ O, ∃ n : ℕ, θ x = (θ d)⁻¹ ^ n) : Nonempty (Comparison Y θ C d) := by
  let ψ : O.subgroupOf X.Δ →* ℂ_[p] :=
    ⟨⟨fun x => θ x.1, hθ.map_one⟩, fun x y => hθ.map_mul _ x.2 _ y.2⟩
  have hopen : IsOpen (ψ.ker : Set (O.subgroupOf X.Δ)) :=
    (Extension.isCover_iff.1 (hθ.isCover_ker hO)).2.preimage continuous_subtype_val
  have hker (x : X.Δ) : x ∈ ψ.ker.map (Subgroup.subtype _) ↔ θ x = 1 :=
    ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨⟨x, hθ.mem_of_eq_one h⟩, h, rfl⟩⟩
  obtain ⟨T, hT⟩ := Y.group.1.1
  have hlibrary := fun h => ProPGrothendieck.MotivicMarkedExtensions.T1.E.part_cut_out_by_character_on_group_and_curve (p := p) (Q := X.Δ) (B := T) (h := h) (𝓘 := {{1}})
  rw [hT] at hlibrary
  obtain ⟨hcurve, S, H, η, τ, Φ, hS, hH, hη, hinj, hΦ, hrange, hinduced⟩ :=
    hlibrary Y.h Y.group ⟨O.subgroupOf X.Δ, (Extension.isCover_iff.1 hO).2⟩ ψ hopen C hle
      (fun u => (hker _).trans (hC u)) (θ d)⁻¹ ⟨d, hd⟩ (inv_mul_cancel₀ (hθ.ne_zero hd))
      fun x => hgen _ x.2
  have hsub : symmetries θ ≤ S := fun α hα => (hS α).2 ⟨hα.1, fun x =>
    ⟨⟨α x, (hθ.ne_zero_iff _).1 ((hα.2 x).trans_ne (hθ.ne_zero x.2))⟩, rfl, hα.2 x⟩⟩
  obtain ⟨β, hβ⟩ := exists_restriction hO hθ ψ (fun _ => rfl) H hH
  obtain ⟨η', hη', -⟩ := ProPGrothendieck.AbsoluteGenusZero.conj_action_intertwines_and_adjoin_eq_top β.symm (η.comp (Subgroup.inclusion hsub)) (.id _)
  replace hη' (α l) : β (η' α l) = η ⟨α, hsub α.2⟩ (β l) := hη' α l
  refine ⟨η', fun α => τ ⟨α, hsub α.2⟩, Φ ∘ₗ β.toLinearMap, hcurve, fun α l x => ?_,
    hinj.comp β.injective, fun α l => (congrArg Φ (hη' α l)).trans (hΦ _ _),
    fun δ hδ => (β.range_comp Φ).trans (hrange ⟨δ, hsub δ.2⟩ hδ), fun α => hinduced ⟨α, hsub α.2⟩⟩
  by_cases hx : θ x = 1
  · have hαx := (α.2.2 x).trans hx
    have := hη ⟨α, hsub α.2⟩ (β l) ⟨⟨x, hθ.mem_of_eq_one hx⟩, hx⟩
      ⟨⟨α.1 x, hθ.mem_of_eq_one hαx⟩, hαx⟩ rfl
    rw [← hη'] at this
    exact (hβ _ _).symm.trans (this.trans (hβ _ _))
  · rw [l.2.1 _ hx, (η' α l).2.1 _ ((α.2.2 x).trans_ne hx)]

namespace Comparison
variable (R : Comparison Y θ C d)

def rep : stabiliser θ →* End ℂ_[p] (part θ) :=
  R.onPart.comp (MulAut.conjNormal.subgroupComap (symmetries θ))

theorem rep_apply (hO : X.IsCover O) (hθ : IsCharacter O θ) (e : stabiliser θ) (l : part θ) :
    (R.rep e l).1 = conj e.1 l.1 := by
  ext x
  by_cases hx : θ x = 1
  · obtain ⟨y, hy⟩ := (MulAut.conjNormal e.1).surjective (⟨x, hO.le_Δ (hθ.mem_of_eq_one hx)⟩ : X.Δ)
    obtain rfl : e.1 * y * e.1⁻¹ = x := congrArg Subtype.val hy
    exact (R.onPart_apply ⟨_, e.2⟩ l y).trans (by simp [mul_assoc])
  · rw [(R.rep e l).2.1 x hx, (conj_mem_part ((mem_stabiliser hO hθ e).1 e.2) l l.2).1 x hx]

def ActionsAgree : Prop :=
  ∀ (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] (e : A →* stabiliser θ)
    (g : A →* RingAut (PadicAlgCl p)) (φ : A → RingAut Y.Ω), Continuous e →
    (∀ c, IsOpen {a | g a c = c}) → (∀ a z, Y.ι (X.proj (e a) z) = g a (Y.ι z)) →
    (∀ z, ∀ᶠ a in 𝓝 1, φ a z = z) →
    ∀ᶠ a in 𝓝 1, ∀ ρ, ProPGrothendieck.AbsoluteGenusZero.IsCurvePermutingAction (fun _ : Fin 1 => C) (g a) 1 (fun _ => φ a) ρ →
      ∀ l l', R.map l' = ρ (R.map l) → l' = R.rep (e a) l

theorem isRigid (hO : X.IsCover O) (hθ : IsCharacter O θ) (hR : R.ActionsAgree) : Y.IsRigid θ := by
  classical
  obtain ⟨T, hT⟩ := exists_isForm Y
  obtain ⟨_, _, hbasis⟩ := ProPGrothendieck.CurveTowers.e1_top Y.Ω
  let A := pairs Y T (stabiliser θ)
  let φ : A →* RingAut Y.Ω := (MonoidHom.fst _ _).comp A.subtype
  have hφ (z : Y.Ω) : IsLocallyConstant (φ · z) :=
    (ProPGrothendieck.CurveTowers.e1_loc z (hbasis.eventually_iff.2 ⟨{z}, trivial, fun γ hγ => hγ z (by simp)⟩)).comp_continuous
      continuous_subtype_val.fst
  obtain ⟨g, ρ, hg, hopen, hι, hcont, hρ⟩ :=
    hT.exists_action φ (·.1.2) (fun a => a.2.1) (fun a => a.2.2) hφ
  have hnear : ∀ᶠ a : A in 𝓝 1, ∀ (x : X.Δ) (l : part θ),
      l.1 (ρ a x) = l.1 (a.1.2.1 * x * a.1.2.1⁻¹) := by
    filter_upwards [eventually_mem_symmetries hO hθ ρ hcont,
      hR A ((MonoidHom.snd _ _).comp A.subtype) g φ continuous_subtype_val.snd hopen hι
        fun z => (hφ z).eventually_eq 1] with a ha hagree x l
    obtain ⟨l, rfl⟩ := (Representation.apply_bijective R.rep a.1.2).2 l
    have : R.onPart ⟨_, ha⟩ l = R.rep a.1.2 l :=
      hagree _ (R.induced ⟨_, ha⟩ _ _ (hg a) (hρ a) (by simpa only [map_inv] using hρ a⁻¹)) l _
        (R.map_onPart _ l)
    exact (this ▸ R.onPart_apply ⟨_, ha⟩ l x).trans (R.onPart_apply ⟨_, a.1.2.2⟩ l x).symm
  obtain ⟨V, hV, hVA⟩ := (mem_nhds_induced _ _ _).1 hnear
  obtain ⟨V₁, hV₁, V₂, hV₂, hprod⟩ := mem_nhds_prod_iff.1 hV
  obtain ⟨S, -, hS⟩ := hbasis.mem_iff.1 hV₁
  obtain ⟨W, hW, hWV⟩ := (mem_nhds_induced _ _ _).1 hV₂
  refine ⟨S ∪ T, ?_⟩
  filter_upwards [hW, hθ.eventually_conj_eq hO] with e heW he γ hγ hpair u
  rw [Finset.forall_mem_union] at hγ
  let a : A := ⟨(γ, ⟨e, (mem_stabiliser hO hθ e).2 he⟩), hγ.2, hpair⟩
  obtain ⟨v, hv, hρv⟩ := hρ a u
  refine ⟨v, hv, fun _ l hl => ?_⟩
  rw [hρv]
  exact hVA (a := a) (hprod ⟨hS hγ.1, hWV heW⟩) (Y.h u) ⟨l, hl⟩

end Comparison
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Rigid
