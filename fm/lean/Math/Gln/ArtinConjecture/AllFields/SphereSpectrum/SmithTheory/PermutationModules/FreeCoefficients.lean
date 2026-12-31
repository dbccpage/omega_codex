import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.LatticeSpace
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.InducedSpace.Basic
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.PermutationModules.SchwartzFunctions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.OrdinarySystems
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory.PermutationModules
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc Topology Function
variable {p N : ℕ} [Fact p.Prime] {K L R Q Q₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R]
  {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {θ₀ : Torus N K →* Equiv.Perm Q₀}
  {θ : Torus N L →* Equiv.Perm Q} {m : Q₀ → Q} {χ χ' : Torus N L →* Rˣ} {χ₀ : Torus N K →* Rˣ} {f : GA L N → Q → R} {w : GA L N → Rˣ}

theorem flag_iff : (∀ x, (fun a => f (x * part S a)) ∈ ind Y S (permRep θ χ)) ↔
    ∀ b t, Y.IsTri b t → ∀ a q, χ (part S ∘ t) * f (a * part S b) q = f a (θ (part S ∘ t) q) :=
  ⟨fun h b t k a q => by simpa [part_part] using congrFun (h a b t k 1) (θ (part S ∘ t) q),
    fun h x b t k a => funext fun q => by simp [part_part, ← mul_assoc, h b t k]⟩

theorem tendsto_adelicGeneralLinearMap (i : K →+* L) : Filter.Tendsto (adelicGeneralLinearMap (N := N) i) (𝓝 1) (𝓝 1) :=
  (isClosedEmbedding_adelicGeneralLinearMap i).continuous.tendsto' _ _ (map_one _)

theorem pull_mem (h : IsOver X T θ₀ Y S θ i m) (res : ∀ t, χ (part S ∘ ideleMap i ∘ t) = χ₀ (part T ∘ t)) (g) (hf : f ∈ inducedCoefficientModule Y S θ χ) :
    pullFn g i m f ∈ inducedCoefficientModule X T θ₀ χ₀ := by
  obtain ⟨-, h₂, h₃, C, c, h₄⟩ := BorelIwasawa.coef_left hf g
  refine ⟨flag_iff.2 fun b t k a q => ?_, fun u hu a => funext fun q => ?_, ((tendsto_adelicGeneralLinearMap i).eventually h₃).mono fun x hx a => funext fun q => ?_,
    _, (isClosedEmbedding_adelicGeneralLinearMap i).isCompact_preimage c, fun a ha => funext fun q => congrFun (h₄ _ ?_) _⟩
  · rw [pullFn_apply, pullFn_apply, map_mul, adelicGeneralLinearMap_part, h.lev, ← res, ← mul_assoc, h.eqv]
    exact flag_iff.1 hf.1 _ _ ((isTri_adelicGeneralLinearMap h.side).2 k) _ _
  · rw [pullFn_apply, map_mul, adelicGeneralLinearMap_part, Set.preimage_compl, h.lev]
    exact congrFun (h₂ _ ((adelicGeneralLinearMap_mem_cong i).2 hu) _) _
  · rw [pullFn_apply, map_mul]; exact congrFun (hx _) _
  · rwa [Set.mem_preimage, adelicGeneralLinearMap_part, Set.preimage_compl, h.lev] at ha

variable (Y S χ w) in
structure IsTriv : Prop where
  flag : ∀ b t, Y.IsTri b t → ∀ a, χ (part S ∘ t) * w (a * part S b) = w a
  off : ∀ a u, w (a * part Sᶜ u) = w a
  smooth : ∀ᶠ x in 𝓝 1, ∀ a, w (x * a) = w a

variable (Y) in
theorem exists_triv (sm : Smooth S χ) : ∃ w, IsTriv Y S χ w := by
  obtain ⟨σ, hσ⟩ := BorelIwasawa.tower.exists_sec (BorelIwasawa.isClosed_stb_coe (p := p) (N := N) (S := S))
  obtain ⟨u, lc, hu, -⟩ := hσ.exists_unit (χ := (χ.comp (InducedSpace₂.stabilizerDiagonal Y S))⁻¹) (InducedSpace₂.isLocallyConstant_comp_dia Y sm).inv
  refine ⟨fun a => u (part S a), fun b t k a => ?_, by simp [part_part], ?_⟩
  · rw [map_mul, part_part, Set.inter_self, hu _ ⟨part S b, BorelIwasawa.part_mem_stb_of_mem_borel ((BorelIwasawa.isTri_iff Y).1 k).1⟩]
    simp [InducedSpace₂.dia_part_of_isTri k]
  · have : ∀ᶠ x in 𝓝 1, ∀ k ∈ cong 1 L N, u (part S x * k) = u k := isCompact_cong.eventually_forall_of_forall_eventually fun k _ => by
      filter_upwards [(lc.comp_continuous (f := fun z : GA L N × GA L N => part S z.1 * z.2) (by fun_prop)).eventually_eq (1, k),
        (lc.comp_continuous continuous_snd).eventually_eq ((1 : GA L N), k)] with z a b
      exact a.trans (by simpa using b.symm)
    filter_upwards [this] with x hx a
    obtain ⟨b, hb, k⟩ := BorelIwasawa.iwasawa a
    simpa only [map_mul, ← mul_assoc, hu _ ⟨part S b, BorelIwasawa.part_mem_stb_of_mem_borel hb⟩, mul_right_inj] using hx _ (part_mem_cong S k)

namespace IsTriv
variable (h : IsTriv Y S χ w)
include h

theorem inv : IsTriv Y S χ⁻¹ w⁻¹ :=
  ⟨fun b t k a => (mul_inv _ _).symm.trans (congrArg _ (h.flag b t k a)), by simp [h.off], by simpa using h.smooth⟩

theorem pull (o : IsOver X T θ₀ Y S θ i m) (res : ∀ t, χ (part S ∘ ideleMap i ∘ t) = χ₀ (part T ∘ t)) : IsTriv X T χ₀ fun a => w (adelicGeneralLinearMap i a) :=
  ⟨fun b t k a => by rw [map_mul, adelicGeneralLinearMap_part, o.lev, ← res, h.flag _ _ ((isTri_adelicGeneralLinearMap o.side).2 k)],
    fun a u => by rw [map_mul, adelicGeneralLinearMap_part, Set.preimage_compl, o.lev, h.off],
    ((tendsto_adelicGeneralLinearMap i).eventually h.smooth).mono fun x hx a => by rw [map_mul, hx]⟩

theorem mem {ψ : Torus N L →* Rˣ} (hf : f ∈ inducedCoefficientModule Y S θ χ') (e : ∀ t, χ t * χ' t = ψ t) : (fun a q => w a * f a q) ∈ inducedCoefficientModule Y S θ ψ := by
  obtain ⟨h₁, h₂, h₃, C, c, h₄⟩ := hf
  refine ⟨(flag_iff (f := fun a q => w a * f a q)).2 fun b t k a q => ?_, fun u hu a => by simp only [h.off, h₂ u hu],
    (h₃.and h.smooth).mono fun x hx a => by simp only [hx.1, hx.2], C, c, fun a ha => funext (by simp [h₄ a ha])⟩
  rw [← flag_iff.1 h₁ b t k, ← h.flag b t k a, ← e]; push_cast; ring

theorem mem_iff [Finite Q] (lev : IsLev p S) (sm : Smooth S θ) :
    f ∈ inducedCoefficientModule Y S θ χ ↔ ∃ φ ∈ OrientedSphereDiagram.schwartzFunctions₃ R (Space Y S θ), (fun a q => w a * φ (.mk Y S θ a q)) = f := by
  refine ⟨fun hf => ?_, ?_⟩
  · obtain ⟨φ, a, b, e⟩ := (mem_sch_one_iff_schwartz lev sm).1 (h.inv.mem hf (by simp))
    exact ⟨φ, ⟨a, b⟩, by simp [e]⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact h.mem ((mem_sch_one_iff_schwartz lev sm).2 ⟨φ, hφ.1, hφ.2, fun _ _ => rfl⟩) (by simp)

end IsTriv

variable (Y) in
theorem free_coef [Finite Q] (lev : IsLev p S) (sm : Smooth S θ) (sm' : Smooth S χ) : Module.Free R (inducedCoefficientModule Y S θ χ) := by
  obtain ⟨w, h⟩ := exists_triv Y sm'
  have := InducedSpace₂.separated Y sm
  have := InducedSpace₂.second Y sm
  have := schwartz_free_inducedCoefficientModule R Space.isLocallyConstant_lat (Space.isCompact_lat Y lev sm)
  let E : OrientedSphereDiagram.schwartzFunctions₃ R (Space Y S θ) →ₗ[R] inducedCoefficientModule Y S θ χ := ⟨⟨fun φ => ⟨_, (h.mem_iff lev sm).2 ⟨φ, φ.2, rfl⟩⟩,
    fun _ _ => Subtype.ext (funext₂ fun _ _ => mul_add _ _ _)⟩, fun _ _ => Subtype.ext (funext₂ fun _ _ => mul_left_comm _ _ _)⟩
  refine .of_equiv (LinearEquiv.ofBijective E ⟨fun φ ψ e => Subtype.ext (funext fun z => ?_), fun f => ?_⟩)
  · obtain ⟨a, q, rfl⟩ := z.mk_surjective
    exact (w a).mul_right_inj.1 (congrFun₂ (congrArg Subtype.val e) a q)
  · obtain ⟨φ, hφ, e⟩ := (h.mem_iff lev sm).1 f.2
    exact ⟨⟨φ, hφ⟩, Subtype.ext e⟩

variable {G : Type} [Group G] [MulSemiringAction G L] {σ : G} {n : Equiv.Perm Q} (h : IsFix X T Y S i σ θ₀ θ m n) (res : IsRes T S i σ χ₀ χ)

include res in
theorem smooth_res : Smooth T χ₀ := by
  simp only [Smooth, ← res.res]
  exact res.smooth.comp_continuous (f := fun t : Torus N K => ideleMap i ∘ t)
    (continuous_pi fun k => (Continuous.units_map _ (continuous_finiteAdeleEmbeddingMap i)).comp (continuous_apply k))

include h res in
theorem exists_pull {f₀} (hf : f₀ ∈ inducedCoefficientModule X T θ₀ χ₀) : ∃ f ∈ inducedCoefficientModule Y S θ χ, pullFn 1 i m f = f₀ := by
  obtain ⟨w, t⟩ := exists_triv Y res.smooth
  have := h.finite
  have := Finite.of_injective m h.inj
  have := InducedSpace₂.separated Y h.smooth
  obtain ⟨φ₀, m₀, rfl⟩ := ((t.pull h.emb res.res).mem_iff h.layer.lev h.smooth₀).1 hf
  obtain ⟨φ, hφ, e⟩ := exists_extend h.isClosedEmbedding.isInducing m₀
  refine ⟨_, (t.mem_iff h.layer.up.toIsLev h.smooth).2 ⟨φ, hφ, rfl⟩, funext₂ fun a q => ?_⟩
  rw [pullFn_apply, ← e, h.emb.map_mk, one_mul]

end ArtinAllFields.SphereSpectrum.SmithTheory.PermutationModules
