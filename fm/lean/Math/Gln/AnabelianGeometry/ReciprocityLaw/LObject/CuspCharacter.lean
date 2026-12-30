import Gln.AnabelianGeometry.ReciprocityLaw.LObject.CuspLoops
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Levels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
open Set Topology

namespace Cusp
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_character {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [Group E] [TopologicalSpace E] {g n : ℕ}
    {a b : Fin g → G} {c : Fin n → G} (h : IsSurfacePresentation a b c) (hgn : 2 < 2 * g + n)
    (i₀ : Fin n) (α : E →* MulAut G) (hα : Continuous fun w : E × G => α w.1 w.2)
    (hc : ∀ e i, ∃ (j : Fin n) (d : G) (t : ℤ_[ℓ]), IsPower (α e (c i)) (d⁻¹ * c j * d) t) :
    ∃ ε : E →* ℤ_[ℓ], Continuous ε ∧ ∀ e i, ∃ j d, IsPower (α e (c i)) (d⁻¹ * c j * d) (ε e) := by
  choose σ d t ht using hc
  have hexp (e i) : HasExponent c (α e (c i)) (t e i) := (ht e i).hasExponent ⟨_, _, rfl⟩
  have hcomp (e e' i) : ∃ d' : G, ∀ ψ : G → ℚ_[ℓ], IsHomogeneous ψ → ψ (α (e * e') (c i)) =
      ↑(t e (σ e' i) * t e' i) * ψ (d'⁻¹ * c (σ e (σ e' i)) * d') := by
    refine ⟨d e (σ e' i) * α e (d e' i), fun ψ hψ => ?_⟩
    have h₁ := (ht e' i).apply (hψ.comp (α e).toMonoidHom (hα.comp (.prodMk_right e)))
    have h₂ := ((ht e (σ e' i)).conj (α e (d e' i))⁻¹).apply hψ
    simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, inv_inv, mul_assoc, mul_inv_rev,
      MulAut.mul_apply, PadicInt.coe_mul] at h₁ h₂ ⊢
    rw [h₁, h₂, mul_left_comm]
  have hmul (e e' i) : t (e * e') i = t e (σ e' i) * t e' i :=
    let ⟨_, hd⟩ := hcomp e e' i
    (hexp _ i).unique h hgn ⟨_, ⟨_, _, rfl⟩, hd⟩
  have hone (i) : t 1 i = 1 := (hexp 1 i).unique h hgn (by simpa using hasExponent_one (mem_loops i))
  have hsep (i j : Fin n) := exists_isAdditiveOn_top (ℓ := ℓ) h
    (fun k => (if k = i then 1 else 0) - if k = j then 1 else 0) (by simp)
  have hinv (e) : Function.LeftInverse (σ e⁻¹) (σ e) := fun i => by
    by_contra hne
    obtain ⟨ψ, hψ, hv⟩ := hsep i (σ e⁻¹ (σ e i))
    obtain ⟨d', hd⟩ := hcomp e⁻¹ e i
    have h₁ : ψ (c i) = 1 := by simpa [Ne.symm hne] using hv i 1
    have h₂ := hd ψ hψ.1
    rw [← hmul, inv_mul_cancel, hone, hv, map_one, MulAut.one_apply, h₁] at h₂
    norm_num [hne] at h₂
  have hconst (e i) : t e i = t e i₀ := by
    obtain ⟨ψ, hψ, hv⟩ := hsep (σ e i) (σ e i₀)
    have := sum_eq_zero_of_map_mul h.1 (φ := fun x => ψ (α e x)) fun x y => by
      rw [map_mul, hψ.map_mul _ trivial _ trivial]
    simp only [fun k => (ht e k).apply hψ.1, hv, (hinv e).injective.eq_iff] at this
    exact PadicInt.ext (by simpa [mul_sub, sub_eq_zero] using this)
  refine ⟨⟨⟨(t · i₀), hone i₀⟩, fun e e' => (hmul e e' i₀).trans (by rw [hconst])⟩,
    continuous_iff_isClosed.2 fun S hS => ?_,
    fun e i => ⟨σ e i, d e i, by simpa [hconst e i] using ht e i⟩⟩
  have hgraph : IsClosed {w : E × ℤ_[ℓ] | HasExponent c (α w.1 (c i₀)) w.2} :=
    isClosed_hasExponent.preimage ((hα.comp (.prodMk_left (c i₀))).prodMap continuous_id)
  convert isClosedMap_fst_of_compactSpace _ (hgraph.inter (hS.preimage continuous_snd))
  refine Set.ext fun e => ⟨fun he => ⟨(e, t e i₀), ⟨hexp e i₀, he⟩, rfl⟩, ?_⟩
  rintro ⟨w, ⟨hw, hwS⟩, rfl⟩
  exact mem_of_eq_of_mem (s := S) ((hexp w.1 i₀).unique h hgn hw) hwS

variable {K : Type} [Field K] {X : Extension K}

def procyclicClosure (x : X.Δ) : Subgroup X.E := (Subgroup.zpowers (x : X.E)).topologicalClosure

theorem isPower_coe {z y : X.Δ} {t : ℤ_[ℓ]} : IsPower (z : X.E) y t ↔ IsPower z y t :=
  isPower_map_iff X.Δ.subtype .subtypeVal

variable (ℓ) in
theorem mem_procyclicClosure {z y : X.Δ} : (z : X.E) ∈ procyclicClosure y ↔ ∃ t : ℤ_[ℓ], IsPower z y t :=
  (mem_closure_iff_isPower ℓ).trans (exists_congr fun _ => isPower_coe)

theorem exponent_unique (p : Presentation X) {z : X.E} {x y : X.Δ} (hx : x ∈ loops p.c)
    (hy : y ∈ loops p.c) {u v : ℤ_[ℓ]} (hu : IsPower z x u) (hv : IsPower z y v) : u = v := by
  lift z to X.Δ using
    Layers.Cusps.closure_zpowers_le X.isClosed_Δ x.2 ((mem_closure_iff_isPower ℓ).2 ⟨u, hu⟩)
  exact ((isPower_coe.1 hu).hasExponent hx).unique p.isPresentation p.hyperbolic
    ((isPower_coe.1 hv).hasExponent hy)

theorem cuspGroups_eq (p : Presentation X) : X.cuspGroups = procyclicClosure '' loops p.c := by
  refine p.cuspGroups.trans (Set.ext fun I => ⟨?_, ?_⟩)
  · rintro ⟨i, d, rfl⟩
    exact ⟨_, conj_mem_loops (mem_loops i) d, rfl⟩
  · rintro ⟨_, ⟨i, d, rfl⟩, rfl⟩
    exact ⟨i, d⁻¹, by rw [inv_inv, procyclicClosure]⟩

variable (ℓ) in
theorem mem_cuspidal (p : Presentation X) {z : X.Δ} :
    (z : X.E) ∈ X.cuspidal ↔ ∃ y ∈ loops p.c, ∃ t : ℤ_[ℓ], IsPower z y t := by
  simp only [Extension.cuspidal, cuspGroups_eq p, exists_mem_image, ← mem_procyclicClosure]
  rfl

end Cusp

open Cusp in
theorem cuspCharacter : CuspCharacter := by
  intro K _ _ X hX p ℓ _ hn
  let i₀ : Fin p.n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hα : Continuous fun w : X.E × X.Δ => w.1 * w.2.1 * w.1⁻¹ := by fun_prop
  obtain ⟨ε, hc, hε⟩ := exists_character (ℓ := ℓ) p.isPresentation p.hyperbolic i₀ MulAut.conjNormal
    (continuous_induced_rng.2 hα) fun e i => by
      obtain ⟨_, ⟨j, d, rfl⟩, h⟩ := (mem_cuspidal ℓ p (z := MulAut.conjNormal e (p.c i))).1 <|
        hX.conj_mem e _ ⟨_, (cuspGroups_eq p).ge ⟨_, mem_loops i, rfl⟩,
          Layers.Cusps.mem_closure_zpowers _⟩
      exact ⟨j, d, h⟩
  have hΔ (e : X.Δ) : ε e = 1 := by
    obtain ⟨j, d, h⟩ := hε e i₀
    exact (h.hasExponent ⟨j, d, rfl⟩).unique p.isPresentation p.hyperbolic
      (hasExponent_one (conj_mem_loops (mem_loops i₀) e))
  let χ := X.proj.liftOfSurjective X.surjective ⟨ε.toHomUnits, fun e he => Units.ext (hΔ ⟨e, he⟩)⟩
  have hχ (e : X.E) : (χ (X.proj e)).val = ε e :=
    congrArg Units.val (X.proj.liftOfRightInverse_comp_apply _ _ _ e)
  have hχc : Continuous fun σ => (χ σ).val :=
    (X.isOpenMap_proj.isQuotientMap X.continuous X.surjective).continuous_iff.2
      (hc.congr fun e => (hχ e).symm)
  refine ⟨⟨χ, Units.isOpenEmbedding_val.continuous_iff.2 hχc⟩, fun e i => ?_⟩
  obtain ⟨j, d, h⟩ := hε e i
  rw [← hχ, ← isPower_coe] at h
  exact ⟨j, d⁻¹, by rwa [inv_inv]⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
