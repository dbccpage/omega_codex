import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Forms
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionZeroLocus.ContPush
open ArtinSoluble IsLocalRing Filter Topology

section General
variable {A G H : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]

theorem proj_push_eq {p : ℕ} [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] (U : OpenSubgroup H) (φ φ' : G →ₜ* H)
    (h : ∀ g, φ' g * (φ g)⁻¹ ∈ U) (x : Iwasawa A G) :
    Iwasawa.proj U (Iwasawa.push A φ' x) = Iwasawa.proj U (Iwasawa.push A φ x) := by
  let F : Iwasawa A G →+* Iwasawa.Level A U := (Iwasawa.proj U).toRingHom.comp (Iwasawa.push A φ').toRingHom
  let F' : Iwasawa A G →+* Iwasawa.Level A U := (Iwasawa.proj U).toRingHom.comp (Iwasawa.push A φ).toRingHom
  have hq : ∀ g, ((φ' g : H) : H ⧸ (U : Subgroup H)) = ((φ g : H) : H ⧸ (U : Subgroup H)) := fun g => by
    rw [QuotientGroup.eq]
    have := (U : Subgroup H).inv_mem (h g)
    simpa [mul_comm] using this
  have hG : ∀ g, F (Iwasawa.of A g) = F' (Iwasawa.of A g) := fun g => by
    simp only [F, F', RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Iwasawa.push_of,
      Iwasawa.proj_of, hq]
  have hA : ∀ a, F (algebraMap A _ a) = F' (algebraMap A _ a) := fun a => by
    simp only [F, F', RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  have hO : IsOpen (((Units.map (F : Iwasawa A G →* Iwasawa.Level A U)).comp (Iwasawa.univChar A G)).ker : Set G) := by
    have hc : Continuous φ'.toMonoidHom := map_continuous φ'
    refine Subgroup.isOpen_mono (H₁ := ((OpenSubgroup.comap φ'.toMonoidHom hc U : OpenSubgroup G) : Subgroup G)) ?_
      (OpenSubgroup.comap φ'.toMonoidHom hc U).isOpen
    intro g hg
    have hg' : φ' g ∈ U := hg
    have h1 : ((φ' g : H) : H ⧸ (U : Subgroup H)) = 1 := (QuotientGroup.eq_one_iff _).2 hg'
    rw [MonoidHom.mem_ker]
    refine Units.ext ?_
    simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coe_map, Units.val_one, Iwasawa.coe_univChar]
    show F (Iwasawa.of A g) = 1
    simp only [F, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Iwasawa.push_of, Iwasawa.proj_of, h1]
    exact MonoidAlgebra.one_def.symm
  have hFF : F = F' := Iwasawa.ringHom_ext (p := p) ⊥ (Iwasawa.AdicCont.of_isOpen_ker ⊥ hO) hA hG
  exact congrArg (fun k => k x) hFF

theorem exists_proj_ker_le {p : ℕ} [IsFiniteZpModule p H] [PComplete p A] [IsLocalRing A] (n : ℕ) :
    ∃ U : OpenSubgroup H, ∀ y : Iwasawa A H, Iwasawa.proj U y = 0 → y ∈ maximalIdeal (Iwasawa A H) ^ n := by
  obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar H (maximalIdeal A) (PComplete.mem_maximalIdeal p A) n
  refine ⟨U, fun y hy => ?_⟩
  have hk : y ∈ RingHom.ker (Iwasawa.proj (A := A) U) := (RingHom.mem_ker).2 hy
  rw [Iwasawa.ker_proj] at hk
  rw [Iwasawa.maximalIdeal_eq]
  exact (Iwasawa.augIdeal_le.2 fun g hg => by simpa using hU g hg) hk

theorem eventually_mod {p : ℕ} [IsFiniteZpModule p G] [IsFiniteZpModule p H] {Y : Type} [TopologicalSpace Y] (Φ : Y → G →ₜ* H)
    (hΦ : ∀ g, Continuous fun y => Φ y g) (U : OpenSubgroup H) (y₀ : Y) :
    ∀ᶠ y in 𝓝 y₀, ∀ g, Φ y g * (Φ y₀ g)⁻¹ ∈ U := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (p := p) (G := G)
  have h1 : ∀ g, ∀ᶠ y in 𝓝 y₀, Φ y g * (Φ y₀ g)⁻¹ ∈ U := fun g => by
    have hc : Continuous fun y => Φ y g * (Φ y₀ g)⁻¹ := (hΦ g).mul continuous_const
    have h0 : (fun y => Φ y g * (Φ y₀ g)⁻¹) y₀ ∈ (U : Set H) := by simp
    exact hc.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds h0)
  filter_upwards [(s.eventually_all).2 fun g _ => h1 g] with y hy
  intro g
  let ψ : G →* H :=
    { toFun := fun g => Φ y g * (Φ y₀ g)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp only [map_mul, mul_inv]; exact mul_mul_mul_comm _ _ _ _ }
  have hψ : Continuous ψ := (map_continuous (Φ y)).mul (map_continuous (Φ y₀)).inv
  let K : Subgroup G := (U : Subgroup H).comap ψ
  have hK : IsClosed (K : Set G) := U.isClosed.preimage hψ
  have hsK : Subgroup.closure (s : Set G) ≤ K := (Subgroup.closure_le K).2 fun g hg => hy g hg
  have hmem : g ∈ (K : Set G) :=
    closure_minimal (fun x hx => hsK hx) hK (by rw [hs.closure_eq]; trivial)
  exact hmem

theorem eventually_push_sub_mem {p : ℕ} [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] [IsLocalRing A] {Y : Type}
    [TopologicalSpace Y] (Φ : Y → G →ₜ* H) (hΦ : ∀ g, Continuous fun y => Φ y g) (x : Iwasawa A G) (n : ℕ) (y₀ : Y) :
    ∀ᶠ y in 𝓝 y₀, Iwasawa.push A (Φ y) x - Iwasawa.push A (Φ y₀) x ∈ maximalIdeal (Iwasawa A H) ^ n := by
  obtain ⟨U, hU⟩ := exists_proj_ker_le (A := A) (H := H) n
  filter_upwards [eventually_mod Φ hΦ U y₀] with y hy
  exact hU _ (by rw [map_sub, proj_push_eq U (Φ y₀) (Φ y) hy x, sub_self])

theorem isCont_push {p : ℕ} [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] [IsLocalRing A] {Y : Type}
    [TopologicalSpace Y] (Φ : Y → G →ₜ* H) (hΦ : ∀ g, Continuous fun y => Φ y g) (x : Iwasawa A G) :
    IsCont (Iwasawa A H) fun y => Iwasawa.push A (Φ y) x := by
  have hJ : Ring.jacobson (Iwasawa A H) = maximalIdeal (Iwasawa A H) := by
    exact Ideal.jacobson_bot.symm.trans (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top)
  refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun n y₀ => ?_⟩
  filter_upwards [eventually_push_sub_mem Φ hΦ x n y₀] with y hy
  rw [hJ, Ideal.smul_eq_mul, Ideal.mul_top]
  exact hy
end General

section Retr
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble.L ArtinSoluble.CA
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev}

theorem continuous_apply_retr (g : T.LevelClassGroup) : Continuous fun r : Retr 𝒯 X T => r.φ g :=
  (continuous_apply g).comp continuous_induced_dom

theorem eventually_pushforward_sub_mem (l : 𝕀 R T.LevelClassGroup) (n : ℕ) (r : Retr 𝒯 X T) :
    ∀ᶠ r' in 𝓝 r, Det.pu (PowerSeries R) r'.φ l - Det.pu (PowerSeries R) r.φ l ∈ maximalIdeal (𝕀 R 𝒯.G) ^ n :=
  eventually_push_sub_mem (A := PowerSeries R) (fun r : Retr 𝒯 X T => r.φ) continuous_apply_retr l n r

theorem eventually_pushforward_sub_mem_uRetr (l : 𝕀 R T.LevelClassGroup) (n : ℕ) (r : TameUnramifiedRetraction 𝒯 X S T) :
    ∀ᶠ r' in 𝓝 r, Det.pu (PowerSeries R) r'.1.φ l - Det.pu (PowerSeries R) r.1.φ l ∈ maximalIdeal (𝕀 R 𝒯.G) ^ n :=
  eventually_push_sub_mem (A := PowerSeries R) (fun r : TameUnramifiedRetraction 𝒯 X S T => r.1.φ)
    (fun g => (continuous_apply_retr g).comp continuous_subtype_val) l n r

theorem eventually_pushforward_sub_mem_dRetr (l : 𝕀 R T.LevelClassGroup) (n : ℕ) (r : CyclotomicRetraction 𝒯 X S T) :
    ∀ᶠ r' in 𝓝 r, Det.pu (PowerSeries R) r'.1.φ l - Det.pu (PowerSeries R) r.1.φ l ∈ maximalIdeal (𝕀 R 𝒯.G) ^ n :=
  eventually_push_sub_mem (A := PowerSeries R) (fun r : CyclotomicRetraction 𝒯 X S T => r.1.φ)
    (fun g => (continuous_apply_retr g).comp continuous_subtype_val) l n r

theorem isCont_pushforward (l : 𝕀 R T.LevelClassGroup) : IsCont (𝕀 R 𝒯.G) fun r : Retr 𝒯 X T => Det.pu (PowerSeries R) r.φ l :=
  isCont_push (A := PowerSeries R) (fun r : Retr 𝒯 X T => r.φ) continuous_apply_retr l

theorem isCont_pushforward_uRetr (l : 𝕀 R T.LevelClassGroup) : IsCont (𝕀 R 𝒯.G) fun r : TameUnramifiedRetraction 𝒯 X S T => Det.pu (PowerSeries R) r.1.φ l :=
  isCont_push (A := PowerSeries R) (fun r : TameUnramifiedRetraction 𝒯 X S T => r.1.φ)
    (fun g => (continuous_apply_retr g).comp continuous_subtype_val) l

theorem isCont_pushforward_dRetr (l : 𝕀 R T.LevelClassGroup) : IsCont (𝕀 R 𝒯.G) fun r : CyclotomicRetraction 𝒯 X S T => Det.pu (PowerSeries R) r.1.φ l :=
  isCont_push (A := PowerSeries R) (fun r : CyclotomicRetraction 𝒯 X S T => r.1.φ)
    (fun g => (continuous_apply_retr g).comp continuous_subtype_val) l
theorem eventually_inc_pushforward_sub_mem {Y : Type} [TopologicalSpace Y] (Φ : Y → T.LevelClassGroup →ₜ* 𝒯.G)
    (hΦ : ∀ g, Continuous fun y => Φ y g) (l : 𝕀 R T.LevelClassGroup) (n : ℕ) (y : Y) :
    ∀ᶠ y' in 𝓝 y, inc R _ (Det.pu (PowerSeries R) (Φ y') l) - inc R _ (Det.pu (PowerSeries R) (Φ y) l) ∈
      maximalIdeal (Iwasawa (𝕆 R) 𝒯.G) ^ n := by
  have e : ∀ ψ : T.LevelClassGroup →ₜ* 𝒯.G, inc R _ (Det.pu (PowerSeries R) ψ l) = Iwasawa.push (𝕆 R) ψ (inc R _ l) := fun ψ =>
    (RingHom.congr_fun (Det.pu_comp_inc_eq_inc_comp_pu ψ) l).symm
  simp only [e]
  exact eventually_push_sub_mem (A := 𝕆 R) Φ hΦ (inc R _ l) n y

theorem eventually_inc_pushforward_sub_mem_retr (l : 𝕀 R T.LevelClassGroup) (n : ℕ) (r : Retr 𝒯 X T) :
    ∀ᶠ r' in 𝓝 r, inc R _ (Det.pu (PowerSeries R) r'.φ l) - inc R _ (Det.pu (PowerSeries R) r.φ l) ∈
      maximalIdeal (Iwasawa (𝕆 R) 𝒯.G) ^ n :=
  eventually_inc_pushforward_sub_mem (fun r : Retr 𝒯 X T => r.φ) continuous_apply_retr l n r

theorem eventually_inc_pushforward_sub_mem_uRetr (l : 𝕀 R T.LevelClassGroup) (n : ℕ) (r : TameUnramifiedRetraction 𝒯 X S T) :
    ∀ᶠ r' in 𝓝 r, inc R _ (Det.pu (PowerSeries R) r'.1.φ l) - inc R _ (Det.pu (PowerSeries R) r.1.φ l) ∈
      maximalIdeal (Iwasawa (𝕆 R) 𝒯.G) ^ n :=
  eventually_inc_pushforward_sub_mem (fun r : TameUnramifiedRetraction 𝒯 X S T => r.1.φ)
    (fun g => (continuous_apply_retr g).comp continuous_subtype_val) l n r

theorem eventually_inc_pushforward_sub_mem_dRetr (l : 𝕀 R T.LevelClassGroup) (n : ℕ) (r : CyclotomicRetraction 𝒯 X S T) :
    ∀ᶠ r' in 𝓝 r, inc R _ (Det.pu (PowerSeries R) r'.1.φ l) - inc R _ (Det.pu (PowerSeries R) r.1.φ l) ∈
      maximalIdeal (Iwasawa (𝕆 R) 𝒯.G) ^ n :=
  eventually_inc_pushforward_sub_mem (fun r : CyclotomicRetraction 𝒯 X S T => r.1.φ)
    (fun g => (continuous_apply_retr g).comp continuous_subtype_val) l n r
end Retr

end ArtinAllFieldsProofs.RetractionZeroLocus.ContPush
