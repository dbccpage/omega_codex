import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Twists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.AdicBoundaryRing
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
open Filter Topology IsLocalRing
noncomputable section
namespace ArtinSoluble.L
open Iwasawa
variable {p : ℕ} [Fact p.Prime] {G H Λ Λ' C A : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H]
  [TopologicalSpace H] [CommRing Λ] [CommRing Λ'] [NormedField C] [NormedCommRing A] [NormedAlgebra C A]

def ev (ι : Λ →+* A) (x : Iwasawa Λ G) (χ : Chars G C) : A :=
  limUnder atBot fun U : OpenSubgroup G => (proj U x).coeff.sum fun g a => (χ g.out : C) • ι a

variable [IsLocalRing Λ] [IsLocalRing Λ']

def IsPoint (ι : Λ →+* A) : Prop :=
  ∃ M ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k, ∀ a ∈ maximalIdeal Λ ^ k, ‖ι a‖ ≤ M * ρ ^ k

namespace Edge
variable (E : Edge p G) (Λ)

def T : Iwasawa Λ G := Iwasawa.of Λ E.γ - 1

def I : Ideal (Iwasawa Λ G) := (maximalIdeal Λ).map (algebraMap Λ _) ⊔ augIdeal Λ {d | d ∈ E.D ∧ E.ℓ d = 1}

abbrev 𝔸 : Type := Bdry (E.I Λ) (E.T Λ)

abbrev 𝕀 : Ideal (E.𝔸 Λ) := Bdry.ideal (E.I Λ) (E.T Λ)

def univ : G →* (E.𝔸 Λ)ˣ := (Units.map (algebraMap (Iwasawa Λ G) (E.𝔸 Λ)).toMonoidHom).comp (univChar Λ G)

@[simp] theorem coe_univ (g : G) : (E.univ Λ g : E.𝔸 Λ) = algebraMap (Iwasawa Λ G) _ (Iwasawa.of Λ g) := rfl

variable {Λ}

def val (ι : Λ →+* A) (x : E.𝔸 Λ) (χ : Chars G C) : A := Bdry.val (fun a => ev ι a χ) (E.t χ) x

theorem algebraMap_mem_I {a : Λ} (h : a ∈ maximalIdeal Λ) : algebraMap Λ _ a ∈ E.I Λ :=
  Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h)

variable (Λ) in
theorem of_sub_one_mem_I {d : G} (h : d ∈ E.D) (k : E.ℓ d = 1) : Iwasawa.of Λ d - 1 ∈ E.I Λ :=
  Ideal.mem_sup_right (of_sub_one_mem_augIdeal ⟨h, k⟩)

variable (Λ) in
theorem natCast_mem_I [PComplete p Λ] : (p : Iwasawa Λ G) ∈ E.I Λ := by
  simpa using E.algebraMap_mem_I (PComplete.mem_maximalIdeal p Λ)

theorem I_le {J : Ideal (Iwasawa Λ G)} (h : ∀ a ∈ maximalIdeal Λ, algebraMap Λ _ a ∈ J)
    (k : ∀ d ∈ E.D, E.ℓ d = 1 → Iwasawa.of Λ d - 1 ∈ J) : E.I Λ ≤ J :=
  sup_le (Ideal.map_le_iff_le_comap.2 h) (augIdeal_le.2 fun d hd => k d hd.1 hd.2)

theorem mem_of_norm_le {d g : G} (hd : d ∈ E.D) (hg : g ∈ E.D) (h : ‖(E.ℓ g).toAdd‖ ≤ ‖(E.ℓ d).toAdd‖)
    {U : Subgroup G} (hU : IsClosed (U : Set G)) (h1 : d ∈ U) (h0 : ∀ x ∈ E.D, E.ℓ x = 1 → x ∈ U) : g ∈ U := by
  by_cases e : (E.ℓ d).toAdd = 0
  · exact h0 g hg (by simpa [e] using h)
  obtain ⟨f, hf⟩ := IsFiniteZpModule.exists_zpow (p := p) (⟨d, hd⟩ : E.D)
  have hc : Continuous fun a : ℤ_[p] => (f (.ofAdd a) : G) :=
    continuous_subtype_val.comp (f.continuous.comp continuous_ofAdd)
  have key : ∀ a : ℤ_[p], (f (.ofAdd a) : G) ∈ U ∧ (E.ℓ (f (.ofAdd a))).toAdd = (a : ℚ_[p]) * (E.ℓ d).toAdd := by
    refine fun a => PadicInt.denseRange_natCast.induction_on a ?_ fun n => ?_
    · exact (hU.preimage hc).inter (isClosed_eq (continuous_toAdd.comp (E.ℓ.continuous.comp hc))
        (continuous_subtype_val.mul continuous_const))
    · have : (f (.ofAdd (n : ℤ_[p])) : G) = d ^ n := by
        rw [← nsmul_one, ofAdd_nsmul, map_pow, hf]; rfl
      rw [this]; exact ⟨pow_mem h1 n, by simp⟩
  let a : ℤ_[p] := ⟨(E.ℓ g).toAdd / (E.ℓ d).toAdd, by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)⟩
  have := h0 (g / f (.ofAdd a)) (div_mem hg (f _).2) (by
    rw [map_div, div_eq_one]
    exact Multiplicative.toAdd.injective ((key a).2.trans (div_mul_cancel₀ _ e)).symm)
  simpa using mul_mem this (key a).1

theorem exists_norm_pow_le {d : G} (h : E.ℓ d ≠ 1) (g : G) : ∃ k : ℕ, ‖(E.ℓ (g ^ p ^ k)).toAdd‖ ≤ ‖(E.ℓ d).toAdd‖ := by
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const (E.ℓ g).toAdd).norm
  rw [zero_mul, norm_zero] at this
  obtain ⟨k, hk⟩ := (this.eventually_le_const (norm_pos_iff.2 (show (E.ℓ d).toAdd ≠ 0 from h))).exists
  exact ⟨k, by rwa [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]⟩

variable (Λ) in
theorem T_mem_radical [IsFiniteZpModule p G] [PComplete p Λ] {d : G} (hd : d ∈ E.D) (h : E.ℓ d ≠ 1) :
    E.T Λ ∈ (Ideal.span {Iwasawa.of Λ d - 1} ⊔ E.I Λ).radical := by
  obtain ⟨k, hk⟩ := E.exists_norm_pow_le h E.γ
  refine sub_one_mem_radical_of_pow (p := p) Fact.out (Ideal.mem_sup_right (E.natCast_mem_I Λ)) (n := k) ?_
  have h1 : augIdeal Λ (insert d {d | d ∈ E.D ∧ E.ℓ d = 1}) ≤ Ideal.span {Iwasawa.of Λ d - 1} ⊔ E.I Λ := by
    refine augIdeal_le.2 ?_
    rintro g (rfl | hg)
    exacts [Ideal.mem_sup_left (Ideal.mem_span_singleton_self _), Ideal.mem_sup_right (E.of_sub_one_mem_I Λ hg.1 hg.2)]
  rw [← augIdeal_topologicalClosure (p := p)] at h1
  rw [← map_pow]
  exact h1 (of_sub_one_mem_augIdeal (E.mem_of_norm_le hd (pow_mem E.γ_mem _) hk (Subgroup.isClosed_topologicalClosure _)
    (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inl rfl)))
    fun x a b => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inr ⟨a, b⟩))))

theorem isUnit_of_sub_mem [IsFiniteZpModule p G] [PComplete p Λ] [IsNoetherianRing Λ] {d : G} (hd : d ∈ E.D) (h : E.ℓ d ≠ 1)
    {x : Iwasawa Λ G} (hx : x - (Iwasawa.of Λ d - 1) ∈ E.I Λ) : IsUnit (algebraMap _ (E.𝔸 Λ) x) := by
  by_contra hu
  obtain ⟨M, hM, hm⟩ := exists_max_ideal_of_mem_nonunits hu
  have hI : E.I Λ ≤ M.comap (algebraMap _ _) := Ideal.map_le_iff_le_comap.1
    ((IsAdicComplete.le_jacobson_bot (E.𝕀 Λ)).trans (sInf_le ⟨bot_le, hM⟩))
  have h1 : Iwasawa.of Λ d - 1 ∈ M.comap (algebraMap _ _) := (Submodule.sub_mem_iff_right _ (Ideal.mem_comap.2 hm)).1 (hI hx)
  have := (hM.isPrime.comap _).radical_le_iff.2 (sup_le ((Ideal.span_singleton_le_iff_mem _).2 h1) hI)
    (E.T_mem_radical Λ hd h)
  exact hM.ne_top (M.eq_top_of_isUnit_mem this (Bdry.isUnit_T _ _))

section Map
variable {E} {E' : Edge p H} [IsFiniteZpModule p H] [PComplete p Λ'] [IsNoetherianRing Λ'] {φ : G →ₜ* H}

omit [IsFiniteZpModule p H] [PComplete p Λ'] [IsNoetherianRing Λ'] in
theorem IsHom.I_le (h : E.IsHom E' φ) (f : Λ →+* Λ') [IsLocalHom f] :
    E.I Λ ≤ (E'.I Λ').comap ((push Λ' φ).toRingHom.comp (mapCoeff G f)) :=
  E.I_le (fun a ha => by simpa using E'.algebraMap_mem_I (map_nonunit f a ha))
    fun d hd e => by simpa using E'.of_sub_one_mem_I Λ' (h.mem d hd) ((h.ker d hd).2 e)

def map (h : E.IsHom E' φ) (f : Λ →+* Λ') [IsLocalHom f] : E.𝔸 Λ →+* E'.𝔸 Λ' :=
  Bdry.lift (E'.𝕀 Λ') ((algebraMap _ _).comp ((push Λ' φ).toRingHom.comp (mapCoeff G f)))
    (Ideal.map_le_iff_le_comap.2 fun _ ha => Ideal.mem_map_of_mem (algebraMap _ _) (h.I_le f ha))
    (E'.isUnit_of_sub_mem (h.mem _ E.γ_mem) (mt (h.ker _ E.γ_mem).1 E.ℓ_γ) (by simp [T]))

@[simp] theorem map_algebraMap (h : E.IsHom E' φ) (f : Λ →+* Λ') [IsLocalHom f] (a : Iwasawa Λ G) :
    map h f (algebraMap _ _ a) = algebraMap _ _ (push Λ' φ (mapCoeff G f a)) := Bdry.lift_algebraMap ..

end Map

variable [IsFiniteZpModule p G]

abbrev spec [PComplete p Λ'] [IsNoetherianRing Λ'] (f : Λ →+* Λ') [IsLocalHom f] : E.𝔸 Λ →+* E.𝔸 Λ' := map E.isHom_id f

variable [PComplete p Λ] [IsNoetherianRing Λ]

variable (Λ) in
abbrev ofD : E.units.𝔸 Λ →+* E.𝔸 Λ := map E.isHom_incl (.id Λ)

def twist [IsAdicComplete (maximalIdeal Λ) Λ] (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) :
    E.𝔸 Λ →+* E.𝔸 Λ :=
  have hp := PComplete.mem_maximalIdeal p Λ
  have key (g : G) : algebraMap Λ _ (η g : Λ) * Iwasawa.of Λ g - Iwasawa.of Λ g ∈ E.I Λ := by
    simpa [sub_mul] using Ideal.mul_mem_right (Iwasawa.of Λ g) _ (E.algebraMap_mem_I (hη g))
  Bdry.lift (E.𝕀 Λ) ((algebraMap _ _).comp (Iwasawa.twist _ hp η (.of_sub_one_mem hp hη)).toRingHom)
    (Ideal.map_le_iff_le_comap.2 <| E.I_le
      (fun a ha => Ideal.mem_map_of_mem (algebraMap (Iwasawa Λ G) _) (by simpa using E.algebraMap_mem_I ha))
      fun d hd e => Ideal.mem_map_of_mem (algebraMap (Iwasawa Λ G) _)
        (by simpa using add_mem (key d) (E.of_sub_one_mem_I Λ hd e)))
    (E.isUnit_of_sub_mem E.γ_mem E.ℓ_γ (by simpa [T] using key E.γ))

@[simp] theorem twist_algebraMap [IsAdicComplete (maximalIdeal Λ) Λ] (η : G →* Λˣ)
    (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (a : Iwasawa Λ G) :
    E.twist η hη (algebraMap _ _ a) = algebraMap _ _ (Iwasawa.twist _ (PComplete.mem_maximalIdeal p Λ) η
      (.of_sub_one_mem (PComplete.mem_maximalIdeal p Λ) hη) a) := by
  unfold twist; exact Bdry.lift_algebraMap (E.𝕀 Λ) _ _ _ a

end Edge

def Edge.OverFun (E : Edge p G) {V : Type} [NormedAddCommGroup V] [NormedSpace C V] (f : Chars G C → V) : Prop :=
  E.HolNear f ∧ ∃ M : ℝ, ∀ᶠ χ in E.near C, ‖f χ‖ ≤ M

end ArtinSoluble.L
