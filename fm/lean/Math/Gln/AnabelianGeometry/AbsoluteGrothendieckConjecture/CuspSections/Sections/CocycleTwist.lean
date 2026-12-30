import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Sections.SemidirectProduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.CompatiblePairsTopology
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.CuspSections₃
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences AbsoluteGrothendieck.TruncatedMagnusSeries
  Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def sec_tw {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F) (f : H0 → F)
    (hcoc : ∀ σ τ, f (σ * τ) = f σ * ρ σ (f τ)) : H0 →* MulAut F where
  toFun σ := MulAut.conj (f σ) * ρ σ
  map_one' := by ext z; simp [crossedHom_cocycle_apply_one p ρ f hcoc]
  map_mul' σ τ := by
    ext z
    simp only [MulAut.mul_apply, MulAut.conj_apply, hcoc, map_mul, map_inv]

theorem sec_tw_apply {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F)
    (f : H0 → F) (hcoc : ∀ σ τ, f (σ * τ) = f σ * ρ σ (f τ)) (σ : H0) (z : F) :
    sec_tw p ρ f hcoc σ z = f σ * ρ σ z * (f σ)⁻¹ := by
  simp [sec_tw]

theorem sectionAtConjugateCusp_holds : SectionAtConjugateCusp p := by
  intro H F _ _ _ _ _ _ ρ n x hH hP hA hMk c v
  have := AbsoluteGrothendieck.InertiaProjectiveLifting.Lift.compactSpace_of_isOpen_inertia_subgroup p hH
  have := sec_topGrp ρ hA
  have := sec_compact ρ
  have := sec_t2 ρ
  have := totallyDisconnectedSpace_semidirectProduct ρ
  let π : F ⋊[ρ] H →* H := SemidirectProduct.rightHom
  have hπ : Continuous π := sec_right_cont ρ
  have hsurj : Function.Surjective π := fun σ => ⟨SemidirectProduct.inr σ, by simp [π]⟩
  have hrk : ∀ k : π.ker, (k : F ⋊[ρ] H).right = 1 := fun k => k.2
  let j : π.ker →* F :=
    { toFun := fun k => (k : F ⋊[ρ] H).left
      map_one' := rfl
      map_mul' := fun a b => by
        show ((a : F ⋊[ρ] H) * b).left = _
        rw [SemidirectProduct.mul_left, hrk a, map_one, MulAut.one_apply] }
  have hjc : Continuous j := (sec_left_cont ρ).comp continuous_subtype_val
  have hj : IsInducing j := by
    refine IsInducing.of_comp hjc (continuous_id.prodMk continuous_const : Continuous fun y : F => (y, (1 : H))) ?_
    have e : ((fun y : F => (y, (1 : H))) ∘ j) =
        (SemidirectProduct.equivProd ∘ (Subtype.val : π.ker → F ⋊[ρ] H)) := by
      funext k
      show ((k : F ⋊[ρ] H).left, 1) = ((k : F ⋊[ρ] H).left, (k : F ⋊[ρ] H).right)
      rw [hrk k]
    show IsInducing ((fun y : F => (y, (1 : H))) ∘ j)
    rw [e]
    exact (sec_ind ρ).comp IsInducing.subtypeVal
  have hPK : ProP p π.ker := proP_ind p j hj hP
  let inlK : F →* π.ker := (SemidirectProduct.inl : F →* F ⋊[ρ] H).codRestrict π.ker
    (fun y => by simp [π])
  have hinlK : Continuous inlK := (sec_inl_cont ρ).subtype_mk _
  set z : F := v * x c * v⁻¹ with hz
  obtain ⟨ec, hec, hec1, hect⟩ := hMk c
  let ez : Multiplicative ℤ_[p] →* F :=
    { toFun := fun u => v * ec u * v⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp only [map_mul]; group }
  have hez : Continuous ez := (continuous_const.mul hec).mul continuous_const
  let x' : Fin 1 → π.ker := fun _ => inlK z
  have hME : MarkedE p π x' := by
    intro c'
    refine ⟨inlK.comp ez, hinlK.comp hez, ?_, fun g => ?_⟩
    · show inlK (v * ec (Multiplicative.ofAdd 1) * v⁻¹) = inlK z
      rw [hec1]
    · obtain ⟨t, ht⟩ := hect g.right
      refine ⟨inlK (g.left * ρ g.right v * t * v⁻¹), ?_⟩
      show g * SemidirectProduct.inl z * g⁻¹ =
        SemidirectProduct.inl (g.left * ρ g.right v * t * v⁻¹) *
          SemidirectProduct.inl (v * ec (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (g.right : padicInertiaSubgroup p))) * v⁻¹) *
          (SemidirectProduct.inl (g.left * ρ g.right v * t * v⁻¹))⁻¹
      rw [sec_conj_inl, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      rw [hz, map_mul, map_mul, map_inv, ht]
      group
  obtain ⟨ρE, ⟨s, hs, hsπ, hρE⟩, -, -, ⟨e0, he0, overlapIso_one_tmul, he0σ⟩⟩ :=
    marked_extension_has_section_at_cusp p H (F ⋊[ρ] H) π 1 x' hH hπ hsurj hPK hME 0
  have hr : ∀ σ, (s σ).right = σ := hsπ
  let f : H → F := fun σ => (s σ).left
  have hf : Continuous f := (sec_left_cont ρ).comp hs
  have hcoc : ∀ σ τ, f (σ * τ) = f σ * ρ σ (f τ) := fun σ τ => by
    show (s (σ * τ)).left = (s σ).left * ρ σ (s τ).left
    rw [map_mul, SemidirectProduct.mul_left, hr σ]
  let eF : Multiplicative ℤ_[p] →* F := j.comp e0
  have heF : Continuous eF := hjc.comp he0
  have heF1 : eF (Multiplicative.ofAdd 1) = z := by
    show j (e0 (Multiplicative.ofAdd 1)) = z
    rw [overlapIso_one_tmul]; rfl
  have hat : ∀ σ : H, f σ * ρ σ z * (f σ)⁻¹ = eF (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) := by
    intro σ
    have h1 : ((ρE σ (x' 0) : π.ker) : F ⋊[ρ] H).left =
        ((e0 (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) : π.ker) : F ⋊[ρ] H).left := by
      rw [he0σ σ]
    rw [hρE] at h1
    have h2 : ((x' 0 : π.ker) : F ⋊[ρ] H) = SemidirectProduct.inl z := rfl
    rw [h2, sec_conj_inl, hr σ] at h1
    exact h1
  refine ⟨f, sec_tw p ρ f hcoc, hf, hcoc, sec_tw_apply p ρ f hcoc,
    ⟨eF, heF, heF1, fun σ => by rw [sec_tw_apply]; exact hat σ⟩,
    ⟨H, hH, le_rfl, hf.continuousOn, fun σ τ _ _ => hcoc σ τ⟩,
    ⟨eF, heF, heF1, H, hH, le_rfl, fun σ _ => hat σ⟩⟩

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.CuspSections₃
