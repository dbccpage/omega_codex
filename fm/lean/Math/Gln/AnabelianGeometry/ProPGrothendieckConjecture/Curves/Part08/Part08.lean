import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.EquivariantMapsBound

noncomputable section
namespace ProPGrothendieck.CurveTowers.N
open Module Function Polynomial ProPGrothendieck.AbsoluteGenusZero.N
def curveTowerFirstStatement : Prop := N.ForAllModuleConfigurations fun p _ _ E M _ _ _ _ _ C g L S d r => ∀ D, D = Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E)) → finrank ℚ_[p] M = r ∧ finrank ℚ_[p] D = 2 * r ∧ ↑D = C.EquivariantMaps₂ g ∧ C.AttainsHomBound g ∧
  (∀ x, (∀ j ∈ L, j x = 0) → x = 0) ∧ (∀ N ≤ D, C.IsStableMapSet g S N → N = ⊥ ∨ N = D) ∧ ∀ h : End ℚ_[p] (M →ₗ[ℚ_[p]] E), (∀ j ∈ D, h j ∈ D ∧ (∀ i, h (C.q i ∘ₗ j) = C.q i ∘ₗ h j) ∧
    ∀ σ ∈ S, h (C.t σ⁻¹ ∘ₗ j ∘ₗ g σ) = C.t σ⁻¹ ∘ₗ h j ∘ₗ g σ) → ∃ c : ℚ_[p][X], ∀ j ∈ D, h j = j ∘ₗ aeval (g d) c
def curveTowerSecondStatement : Prop := N.ForAllModuleConfigurations fun p _ _ _ M _ _ _ _ _ C g _ _ _ _ => ∀ W : Submodule ℚ_[p] M, (∀ σ ∈ (C.H : Set _) ∪ C.I, ∀ x ∈ W, g σ x ∈ W) → W = ⊥ ∨ W = ⊤
theorem t1_s1 : curveTowerFirstStatement := by
  intro p hp G E M _ _ _ _ _ C g L S d m N _ h D hD
  obtain ⟨⟨fd, hbij, g1, gm⟩, ⟨hSI, hdS, td, hΦ, hgd⟩, rk, ⟨-, hLE, hKp⟩, j, hjL, hj0, γ, tl⟩ := h
  obtain ⟨fW, hW⟩ := s1_bound C g hbij
  have hDW : D ≤ equivariantMapSubmodule C g := hD ▸ Submodule.span_le.2 hLE
  have fD : FiniteDimensional ℚ_[p] D := Submodule.finiteDimensional_of_le hDW
  have hDW' := Submodule.finrank_mono hDW
  have hLD : ∀ x ∈ L, x ∈ D := fun x hx => hD ▸ Submodule.subset_span hx
  have hst : ∀ f : End ℚ_[p] (M →ₗ[ℚ_[p]] E), (∀ x ∈ L, f x ∈ L) → ∀ x ∈ D, f x ∈ D := by
    intro f hf
    have : Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E)) ≤ D.comap f :=
      Submodule.span_le.2 fun x hx => hLD _ (hf x hx)
    intro x hx
    exact this (hD ▸ hx)
  let T : S → End ℚ_[p] D := fun σ => (twistedActionOnMaps C g σ).restrict
    (hst _ fun x hx => (hKp x hx).2 σ (hSI σ.2))
  let Q : Fin 2 → End ℚ_[p] D := fun i => (LinearMap.llcomp ℚ_[p] M E E (C.q i)).restrict
    (hst _ fun x hx => (hKp x hx).1 i)
  have hT : ∀ σ x, (T σ x).1 = twistedActionOnMaps C g σ x := fun _ _ => rfl
  have hdI := hSI hdS
  have td' : C.t d⁻¹ = 1 := by
    have := C.mul.2 _ hdI _ (inv_mem hdI)
    rw [mul_inv_cancel, C.mul.1, td, one_mul] at this
    exact this.symm
  have hR0 : ∀ x, twistedActionOnMaps C g d x = x ∘ₗ g d := fun x => by rw [twistedActionOnMaps_apply, td']; rfl
  have hR : ∀ x, (T ⟨d, hdS⟩ x).1 = x.1 ∘ₗ g d := fun x => hR0 x
  have hinv : ∀ σ ∈ C.I, ∀ x, twistedActionOnMaps C g σ⁻¹ (twistedActionOnMaps C g σ x) = x := fun σ hσ x => by
    rw [← twistedActionOnMaps_mul C g gm hσ (inv_mem hσ), mul_inv_cancel, twistedActionOnMaps_one C g g1]
  have hTd : ∀ σ, Commute (T σ) (T ⟨d, hdS⟩) := fun σ => by
    ext x y
    have := LinearMap.congr_fun (hgd σ (hSI σ.2)).eq y
    simp only [End.mul_apply] at this
    simp only [End.mul_apply, hT, twistedActionOnMaps_apply, td', LinearMap.comp_apply, End.one_apply, this]
  have hpow : ∀ (a : ℕ) (x : D), ((T ⟨d, hdS⟩ ^ a) x).1 = twistedActionOnMaps C g (d ^ a) x := by
    intro a
    induction a with
    | zero => intro x; rw [pow_zero, pow_zero, twistedActionOnMaps_one C g g1]; rfl
    | succ a ih =>
      intro x
      rw [pow_succ', End.mul_apply, hT, ih, pow_succ, twistedActionOnMaps_mul C g gm (pow_mem hdI _) hdI]
  have htot : (p ^ (m + 1)).totient = p ^ m * (p - 1) := Nat.totient_prime_pow_succ hp.out m
  obtain ⟨h1, h2, h3⟩ := s1_mid (p ^ (m + 1)) N (pow_pos hp.out.pos _) (s1_irr p m) T ⟨d, hdS⟩ Q
    (by
      ext x : 2
      rw [s1_aeval D _ _ hR, ← map_cyclotomic _ (algebraMap ℤ ℚ_[p]), aeval_map_algebraMap, hΦ]
      simp) hTd
    (fun i x y e => Subtype.ext (LinearMap.ext fun z =>
      ((End.isUnit_iff _).1 (C.anticommutingUnits.1 i).1).1 (LinearMap.congr_fun (congrArg Subtype.val e) z)))
    (by ext x y; exact LinearMap.congr_fun C.anticommutingUnits.2 (x.1 y))
    (fun σ x y e => Subtype.ext (by
      rw [← hinv σ (hSI σ.2) x, ← hT, e, hT, hinv σ (hSI σ.2)]))
    (fun i σ => by
      ext x y
      exact (LinearMap.congr_fun ((C.anticommutingUnits.1 i).2 _ (inv_mem (hSI σ.2))).eq (x.1 (g σ y))).symm)
    (by rw [htot]; omega) ⟨j, hLD j hjL⟩ (fun e => hj0 (congrArg Subtype.val e)) γ
    (fun i i' hi => by
      obtain ⟨σ, hσ, a, ha, hs⟩ := tl i i' hi
      refine ⟨⟨_, hσ⟩, a, ha, fun s => Subtype.ext ?_⟩
      have c1 := hSI (γ s).2
      have c2 := hSI hσ
      have c3 : d ^ a s * (γ s * σ * (γ s).1⁻¹) ∈ C.I :=
        mul_mem (pow_mem hdI _) (mul_mem (mul_mem c1 c2) (inv_mem c1))
      have e1 : twistedActionOnMaps C g (d ^ a s * (γ s * σ * (γ s).1⁻¹)) j = j := by
        rw [twistedActionOnMaps_apply, hs s _ rfl, ← LinearMap.comp_assoc, ← End.mul_eq_comp,
          ← C.mul.2 _ (inv_mem c3) _ c3, inv_mul_cancel, C.mul.1]
        rfl
      have e2 := LinearMap.congr_fun ((hTd (γ s)).pow_right (a s)).eq ⟨j, hLD j hjL⟩
      rw [End.mul_apply, End.mul_apply] at e2
      rw [← e2, hT, hT, hpow, hT]
      dsimp only
      conv_rhs => rw [← e1]
      rw [← twistedActionOnMaps_mul C g gm c3 c1, ← twistedActionOnMaps_mul C g gm c1 c2,
        ← twistedActionOnMaps_mul C g gm (pow_mem hdI _) (mul_mem c1 c2)]
      congr 2
      group)
  rw [htot] at h1
  have hM : finrank ℚ_[p] M = N * (p ^ m * (p - 1)) := by omega
  have hDE : D = equivariantMapSubmodule C g := Submodule.eq_of_le_of_finrank_le hDW (by omega)
  have hFu : C.AttainsHomBound g := by
    let b := Module.finBasisOfFinrankEq ℚ_[p] D (n := 2 * finrank ℚ_[p] M) (by omega)
    exact ⟨hbij, fun i => (b i).1, fun i => hDW (b i).2,
      b.linearIndependent.map' D.subtype (Submodule.ker_subtype _)⟩
  refine ⟨hM, h1, by rw [hDE]; rfl, hFu, fun x hx => s1_sep C g hFu x fun y hy => ?_,
    fun U hU hK => ?_, fun h hh => ?_⟩
  · have : Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E)) ≤ LinearMap.ker (LinearMap.applyₗ x) :=
      Submodule.span_le.2 fun z hz => hx z hz
    rw [← hD, hDE] at this
    exact this hy
  · rcases h2 (U.comap D.subtype) (fun x hx => ⟨fun i => (hK x hx).1 i, fun σ => (hK x hx).2 σ σ.2⟩)
      with e | e
    · left
      rw [eq_bot_iff]
      intro x hx
      exact congrArg Subtype.val (e.le (show (⟨x, hU hx⟩ : D) ∈ U.comap D.subtype from hx))
    · right
      exact le_antisymm hU fun x hx => e.ge (Submodule.mem_top (x := (⟨x, hx⟩ : D)))
  · obtain ⟨c, hc⟩ := h3 (h.restrict fun x hx => (hh x hx).1)
      (fun i => LinearMap.ext fun x => Subtype.ext ((hh x x.2).2.1 i).symm)
      (fun σ => LinearMap.ext fun x => Subtype.ext ((hh x x.2).2.2 σ σ.2).symm)
    refine ⟨c, fun x hx => ?_⟩
    rw [← s1_aeval D _ _ hR c ⟨x, hx⟩, ← hc]
    rfl
theorem t1_s2 : curveTowerSecondStatement := by
  intro p _ G E M _ _ _ _ _ C g L S d m N o so W hW
  classical
  obtain ⟨-, -, hD, ⟨hb, j, hj, hli⟩, hz, hs, -⟩ := t1_s1 p G E M C g L S d m N o so _ rfl
  set D := Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E)) with hDdef
  have := so.ac.1
  have hSI := so.dk.1
  let ρ : (M →ₗ[ℚ_[p]] E) →ₗ[ℚ_[p]] (W →ₗ[ℚ_[p]] E) := LinearMap.lcomp ℚ_[p] E W.subtype
  have hρ : ∀ x, ρ x = x ∘ₗ W.subtype := fun _ => rfl
  have hDk : ∀ (a : End ℚ_[p] E) (b : End ℚ_[p] M), (∀ x ∈ L, a ∘ₗ x ∘ₗ b ∈ L) → ∀ x ∈ D, a ∘ₗ x ∘ₗ b ∈ D := by
    intro a b h x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (h x hx)
    | zero => simp
    | add x y _ _ hx hy => rw [LinearMap.add_comp, LinearMap.comp_add]; exact D.add_mem hx hy
    | smul c x _ hx => rw [LinearMap.smul_comp, LinearMap.comp_smul]; exact D.smul_mem c hx
  have hk : C.IsStableMapSet g S (D ⊓ ρ.ker : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] E)) := by
    rintro x ⟨hx, hx0⟩
    have hx1 : ∀ w ∈ W, x w = 0 := fun w hw => LinearMap.congr_fun (show ρ x = 0 from hx0) ⟨w, hw⟩
    refine ⟨fun i => ⟨?_, ?_⟩, fun σ hσ => ⟨?_, ?_⟩⟩
    · exact hDk (C.q i) LinearMap.id (fun y hy => (so.la.2.2 y hy).1 i) x hx
    · show ρ _ = 0
      ext w
      simp [hρ, hx1 w.1 w.2]
    · exact hDk _ _ (fun y hy => (so.la.2.2 y hy).2 σ (hSI hσ)) x hx
    · show ρ _ = 0
      ext w
      simp [hρ, hx1 _ (hW σ (Or.inr (hSI hσ)) w.1 w.2)]
  rcases hs _ inf_le_left hk with h | h
  · right
    have hjD : ∀ i, j i ∈ D := fun i => by
      have := hj i
      rw [← hD] at this
      exact this
    have hli' : LinearIndependent ℚ_[p] (ρ ∘ j) := by
      refine hli.map (Disjoint.mono_left ?_ (disjoint_iff.2 h))
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hjD i
    let g' : G → End ℚ_[p] W := fun σ =>
      if hσ : σ ∈ C.H then (g σ).restrict (fun x hx => hW σ (Or.inl hσ) x hx) else 0
    have hle := C.rb W g' _ (ρ ∘ j) (fun σ hσ => ⟨?_, fun i => ?_⟩) hli'
    · apply Submodule.eq_top_of_finrank_eq
      have := W.finrank_le
      omega
    · have hi : Injective (g' σ) := by
        intro a b hab
        simp only [g', dif_pos hσ] at hab
        exact Subtype.ext ((hb σ hσ).1 (congrArg Subtype.val hab))
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
    · ext w
      simp only [g', dif_pos hσ]
      exact LinearMap.congr_fun (hj i σ hσ) w.1
  · left
    rw [eq_bot_iff]
    intro w hw
    refine hz w fun x hx => ?_
    have hx' : x ∈ D ⊓ ρ.ker := by rw [h]; exact Submodule.subset_span hx
    exact LinearMap.congr_fun (show ρ x = 0 from hx'.2) ⟨w, hw⟩
end ProPGrothendieck.CurveTowers.N
