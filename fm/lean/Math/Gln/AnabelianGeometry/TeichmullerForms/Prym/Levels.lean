import Gln.AnabelianGeometry.TeichmullerForms.Prym.Statement
import Gln.AnabelianGeometry.TeichmullerForms.Prym.CyclicLevels
import Gln.AnabelianGeometry.TeichmullerForms.Prym.LocalTorelli
import Gln.AnabelianGeometry.TeichmullerForms.Prym.SmoothTorelli
import Gln.AnabelianGeometry.TeichmullerForms.Prym.VanishingCycles
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.ChartTangent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Rigidity Moduli Nodal Series MulAction LocalTorelli

section curve
variable {k E G : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing E] [Algebra k E] [IsFunctionRing k E]
  [Group G] [MulSemiringAction G E] [SMulCommClass G k E] {X : Gluing k E} {Λ H H₁ : Subgroup G} {m n g : ℕ}

omit [IsAlgClosed k] [CharZero k] in
theorem IsDeep.exists_notMem (h : IsDeep X H₁ m) (hm : 2 ≤ m) (hΛ : Λ ≤ H₁) :
    ∀ b ∈ X.branches, ∃ γ ∉ Λ, γ • b = b := fun b hb => by
  by_contra! hn
  have := h.le_relIndex b hb
  rw [Subgroup.relIndex_eq_one.2 fun γ hγ => hΛ (by_contra fun h => hn γ h hγ)] at this
  omega

omit [IsAlgClosed k] [CharZero k] in
theorem IsDeep.isTorelliCharacter (h : IsDeep X H₁ (3 * m)) (hm : 4 ≤ m) (hX : X.IsAdmissible G)
    (hc : X.IsConnected) (hb : X.branches.Nonempty) (hΛ : Λ ≤ H₁) (hH : H ≤ H₁) (hpow : ∀ γ ∈ H, γ ^ m = 1)
    {χ : H →* Multiplicative (ZMod m)} (hχ : IsRamifiedOutside Λ χ) : IsTorelliCharacter X Λ χ := by
  refine ⟨hX, hm, hpow, hχ, h.exists_notMem (by omega) hΛ, fun b hb γ hγ => h.smul_component_ne b hb γ (hH hγ),
    fun c => ?_⟩
  obtain ⟨b, hb, rfl⟩ := Set.eq_univ_iff_forall.1 (hc.2 (Point.component '' X.branches) (hb.to_set.image _)
    fun P hP => by
      by_cases e : X.partner P = P
      · rwa [e]
      · exact ⟨_, (X.mem_branches _).2 (by simpa using Ne.symm e), rfl⟩) c
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := h.exists_branches b hb
  exact ⟨s, h₁, h₂, h₃, fun P hP γ hγ => h₄ P hP γ (hH hγ)⟩

variable [Fintype G] {W : Cover G n k} {Δ : Polynomial k}

theorem exists_nodalCurve (h : W.IsStable g Δ) :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra k E) (_ : IsFunctionRing k E) (_ : MulSemiringAction G E)
      (_ : SMulCommClass G k E) (j : Coordinate k G n E) (X : Gluing k E), X.Models j W Δ ∧ X.IsStable G g := by
  obtain ⟨j, hj⟩ := W.exists_coordinate W.fractions.val Subtype.val_injective (fun _ _ => rfl)
    W.fractions.range_val
  exact ⟨W.fractions, _, _, _, _, inferInstance, j, h.exists_models j (hj ▸ W.fractions.range_val)⟩

theorem quadratic_le_of_isSmooth (hW : W.IsSmooth g)
    (h : ∀ (C : GaloisCurve k g G) (x : C.F), Transcendental k x → (∀ γ : G, γ • x = x) →
      ∀ q ∈ sections (2 • canonicalDivisor k x), (∀ γ : G, γ • q = q) →
        q ∈ (sections (canonicalDivisor k x) ⊓ prymPart Λ k C.F) ^ 2) :
    W.quadratic ≤ prymDifferentials Λ W ^ 2 := by
  obtain ⟨C, ⟨i⟩⟩ := hW.exists_galoisCurve
  have : Nonempty (Fin n) := ⟨⟨0, hW.choose_spec.1.pos⟩⟩
  have : Nontrivial (Series G n k) := inferInstanceAs (Nontrivial (G × Fin n → LaurentSeries k))
  obtain ⟨j, hj⟩ := W.exists_coordinate i.expand i.expand.toRingHom.injective i.expand_smul i.range_eq
  have e {m : ℕ} (hm : 1 ≤ m) := hW.differentials_eq i (hj ▸ j.expand_x) hm
  rw [← hj] at e
  rintro _ ⟨hq, hG⟩
  obtain ⟨q, hq', rfl⟩ := (e one_le_two).le hq
  have hx : Transcendental k j.x := fun h =>
    j.isNonconstant (.ofHom (.id k C.F) Function.surjective_id) (h.algHom _)
  have := Submodule.mem_map_of_mem (f := j.expand.toLinearMap)
    (h C j.x hx j.smul_x q hq' fun γ => j.injective ((j.expand_smul ..).trans (mem_invariants.1 hG γ)))
  rw [Submodule.map_pow] at this
  refine SetLike.le_def.1 (pow_le_pow_left' ?_ 2) this
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨(e le_rfl).ge ⟨u, by simpa using hu.1, rfl⟩, expand_mem_prymPart_iff.2 hu.2⟩

end curve

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} [RiemannExistence]

theorem torelliLevels (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) : TorelliLevels g P := by
  intro N₀
  have hp : 4 ≤ p ^ 2 := by nlinarith [(Fact.out : p.Prime).two_le]
  obtain ⟨H₁, hdeep⟩ := exists_isDeep hg hP (3 * p ^ 2)
  obtain ⟨H₂, γ, hγ⟩ := exists_sq_notMem (by omega) hP
  obtain ⟨Λ, h₀, h₁, h₂⟩ : ∃ Λ, Λ ≤ N₀ ∧ Λ ≤ H₁ ∧ Λ ≤ H₂ :=
    ⟨N₀ ⊓ (H₁ ⊓ H₂), inf_le_left, inf_le_right.trans inf_le_left, inf_le_right.trans inf_le_right⟩
  obtain ⟨N₁, hN₁, hsmooth⟩ := SmoothTorelli.eventually_quadratic_le hg hP Λ
  obtain ⟨N, hN, hchar, H, hH, hpow, χ, hχ⟩ := exists_cyclic_level hg hP N₁ 2
  have hNΛ := hN.trans hN₁
  replace hdeep := hdeep N (hNΛ.trans h₁) ℂ
  have hΛ : Λ.toSubgroup.map (Deck.mk N) ≤ H₁.toSubgroup.map (Deck.mk N) := Subgroup.map_mono h₁
  have hΛ' : N₁.toSubgroup.map (Deck.mk N) ≤ Λ.toSubgroup.map (Deck.mk N) := Subgroup.map_mono hN₁
  have hnormal : (Λ.toSubgroup.map (Deck.mk N)).Normal := Λ.isNormal'.map _ (deck_mk_surjective N)
  refine ⟨N, hNΛ.trans h₀, hchar, Λ.toSubgroup.map (Deck.mk N), ⟨hnormal, fun n W Δ hW => ?_,
    fun n U ι δ hδ hs => ?_⟩, Deck.mk N γ, fun h => hγ (h₂ ((deck_mk_mem_map hNΛ).1 (by rwa [map_pow])))⟩
  · obtain ⟨E, _, _, _, _, _, j, X, hX, hst⟩ := exists_nodalCurve hW
    exact residue_mul_eq_zero_of_isIntegral hX.toPresents
      ((hdeep E X hX.admissible hst).exists_notMem (by omega) hΛ)
  let : Algebra ℚ U.A := ((algebraMap Qbar U.A).comp (algebraMap ℚ Qbar)).toAlgebra
  set t := ι.comp (U.centre : U.A →+* Qbar)
  set δ' := ι.toAddMonoidHom.comp δ.toAddMonoidHom
  have hδ' (a b) : δ' (a * b) = δ' a * t b + t a * δ' b := by simp [δ', t, hδ]
  have hW := U.isStable.map t
  obtain ⟨c, hc, hcδ⟩ := U.cover.exists_isDeformation hδ'
  replace hs := le_stationary U.isStable hδ' hcδ hs
  obtain ⟨E, _, _, _, _, _, j, X, hX, hst⟩ := exists_nodalCurve hW
  have hd := hdeep E X hX.admissible hst
  have hb := hd.exists_notMem (by omega) hΛ
  suffices ∃ ξ ∈ degreeLE (Deck N) n ℂ 2, ∀ w ∈ (U.cover.map t).ring,
      c w + ξ * Series.deriv w ∈ (U.cover.map t).ring by
    obtain ⟨ξ, hξ, h⟩ := this
    refine ⟨ξ, hξ, fun w hw => ?_⟩
    convert add_mem (h _ (U.cover.map_mem t hw)) (hcδ w hw) using 1
    ring
  rcases X.branches.eq_empty_or_nonempty with he | he
  · exact exists_trivialization hX hb (fun q hq hG =>
      quadratic_le_of_isSmooth ⟨_, hW, hX.separable_iff.2 he⟩ (hsmooth N hN)
        ⟨expand_mem_differentials hX.toPresents one_le_two hq,
          mem_invariants.2 fun γ => by rw [← j.expand_smul, hG]⟩) hc hs
      fun b => LinearMap.congr_fun (hX.smoothing_of_notMem (P := b) (by simp [he])) c
  · have ht := hd.isTorelliCharacter hp hX.admissible hst.connected he hΛ (hH.trans (hΛ'.trans hΛ)) hpow
      (hχ.mono hΛ')
    refine exists_trivialization hX hb (fun q hq hG => ?_) hc hs (smoothing_eq_zero hX ht hc hs)
    rw [prymDifferentials_eq_map hX.toPresents hb, ← Submodule.map_pow]
    exact ⟨q, ht.mem_sq j.isNonconstant j.smul_x hq hG, rfl⟩

theorem largeRamification (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) : LargeRamification g P := by
  intro m
  obtain ⟨H, hdeep⟩ := exists_isDeep hg hP m
  refine ⟨H, fun N hN n U e => ?_⟩
  let : Algebra ℚ U.A := ((algebraMap Qbar U.A).comp (algebraMap ℚ Qbar)).toAlgebra
  obtain ⟨E, _, _, _, _, _, j, X, hX, hst⟩ := exists_nodalCurve (U.isStable.map (U.centre : U.A →+* Qbar))
  obtain ⟨b, hb, hx⟩ := U.exists_branch hX (U.centre_parameter e)
  rw [← U.card_stabilizer hX (U.centre_parameter e) hb hx]
  exact ((hdeep N hN Qbar E X hX.admissible hst).le_relIndex b hb).trans
    (Nat.le_of_dvd Nat.card_pos (Subgroup.relIndex_dvd_card ..))

end MainClauses.AnabelianReciprocity.Forms.Prym
