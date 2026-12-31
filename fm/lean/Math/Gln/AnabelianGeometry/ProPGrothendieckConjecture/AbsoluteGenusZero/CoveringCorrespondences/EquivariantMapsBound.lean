import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountRootOfUnity

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function Polynomial

section
variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E]
  (C : Cy p G E) {M : Type} [AddCommGroup M] [Module ℚ_[p] M] (g : G → End ℚ_[p] M)

def equivariantMapSubmodule : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] E) where
  carrier := C.EquivariantMaps₂ g
  add_mem' := fun hx hy σ hσ => by rw [LinearMap.add_comp, LinearMap.comp_add, hx σ hσ, hy σ hσ]
  zero_mem' := fun σ _ => by simp
  smul_mem' := fun a x hx σ hσ => by rw [LinearMap.smul_comp, LinearMap.comp_smul, hx σ hσ]

theorem s1_bound [FiniteDimensional ℚ_[p] M] (hb : ∀ σ ∈ C.H, Bijective (g σ)) :
    FiniteDimensional ℚ_[p] (equivariantMapSubmodule C g) ∧ finrank ℚ_[p] (equivariantMapSubmodule C g) ≤ 2 * finrank ℚ_[p] M := by
  have h : Module.rank ℚ_[p] (equivariantMapSubmodule C g) < (2 * finrank ℚ_[p] M + 1 : ℕ) := by
    by_contra hn
    obtain ⟨v, hv⟩ := Module.le_rank_iff.1 (not_lt.1 hn)
    have := C.rb M g _ (fun i => (v i).1) (fun σ hσ => ⟨hb σ hσ, fun i => (v i).2 σ hσ⟩)
      (hv.map' (equivariantMapSubmodule C g).subtype (Submodule.ker_subtype _))
    omega
  have hf : FiniteDimensional ℚ_[p] (equivariantMapSubmodule C g) :=
    Module.rank_lt_aleph0_iff.1 (h.trans (Cardinal.natCast_lt_aleph0))
  refine ⟨hf, ?_⟩
  rw [← finrank_eq_rank] at h
  exact Nat.lt_succ_iff.1 (by exact_mod_cast h)

theorem s1_sep [FiniteDimensional ℚ_[p] M] (hF : C.AttainsHomBound g) (x : M) (hx : ∀ j ∈ C.EquivariantMaps₂ g, j x = 0) :
    x = 0 := by
  classical
  obtain ⟨hb, j, hj, hli⟩ := hF
  let M0 : Submodule ℚ_[p] M := ⨅ i, LinearMap.ker (j i)
  have hle : ∀ i, M0 ≤ LinearMap.ker (j i) := fun i => iInf_le _ i
  have hst : ∀ σ ∈ C.H, M0 ≤ M0.comap (g σ) := fun σ hσ y hy => by
    simp only [M0, Submodule.mem_comap, Submodule.mem_iInf, LinearMap.mem_ker] at hy ⊢
    intro i
    have := LinearMap.congr_fun (hj i σ hσ) y
    simpa [hy i] using this
  have := C.rb (M ⧸ M0) (fun σ => if h : σ ∈ C.H then M0.mapQ M0 (g σ) (hst σ h) else 0) _
    (fun i => M0.liftQ (j i) (hle i)) (fun σ hσ => by
      simp only [dif_pos hσ]
      have hs : Surjective (M0.mapQ M0 (g σ) (hst σ hσ)) := by
        intro y
        obtain ⟨y, rfl⟩ := M0.mkQ_surjective y
        obtain ⟨z, rfl⟩ := (hb σ hσ).2 y
        exact ⟨M0.mkQ z, rfl⟩
      refine ⟨⟨LinearMap.injective_iff_surjective.2 hs, hs⟩, fun i => ?_⟩
      ext y
      exact LinearMap.congr_fun (hj i σ hσ) y)
    (LinearIndependent.of_comp (LinearMap.lcomp ℚ_[p] E M0.mkQ) hli)
  have h2 := M0.finrank_quotient_add_finrank
  have h0 : M0 = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  rw [← Submodule.mem_bot ℚ_[p], ← h0]
  exact (Submodule.mem_iInf _).2 fun i => hx _ (hj i)

def twistedActionOnMaps (σ : G) : End ℚ_[p] (M →ₗ[ℚ_[p]] E) :=
  LinearMap.llcomp ℚ_[p] M E E (C.t σ⁻¹) ∘ₗ LinearMap.lcomp ℚ_[p] E (g σ)

theorem twistedActionOnMaps_apply (σ : G) (j : M →ₗ[ℚ_[p]] E) : twistedActionOnMaps C g σ j = C.t σ⁻¹ ∘ₗ j ∘ₗ g σ := rfl

theorem twistedActionOnMaps_mul (gm : ∀ σ ∈ C.I, ∀ σ' ∈ C.I, g (σ * σ') = g σ * g σ') {σ τ : G} (hσ : σ ∈ C.I)
    (hτ : τ ∈ C.I) (j : M →ₗ[ℚ_[p]] E) : twistedActionOnMaps C g (σ * τ) j = twistedActionOnMaps C g τ (twistedActionOnMaps C g σ j) := by
  simp only [twistedActionOnMaps_apply]
  rw [mul_inv_rev, C.mul.2 _ (inv_mem hτ) _ (inv_mem hσ), gm σ hσ τ hτ]
  rfl

theorem twistedActionOnMaps_one (g1 : g 1 = 1) (j : M →ₗ[ℚ_[p]] E) : twistedActionOnMaps C g 1 j = j := by
  rw [twistedActionOnMaps_apply, inv_one, C.mul.1, g1]; rfl

theorem s1_aeval (D : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] E)) (R : End ℚ_[p] D) (f : End ℚ_[p] M)
    (h : ∀ j, (R j).1 = j.1 ∘ₗ f) (c : ℚ_[p][X]) (j : D) : (aeval R c j).1 = j.1 ∘ₗ aeval f c := by
  have hp : ∀ n (j : D), ((R ^ n) j).1 = j.1 ∘ₗ f ^ n := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih => intro j; rw [pow_succ, End.mul_apply, ih, h, pow_succ']; rfl
  induction c using Polynomial.induction_on' with
  | add a b h1 h2 => simp [h1, h2, LinearMap.comp_add]
  | monomial e a =>
    simp only [aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, Submodule.coe_smul, hp,
      LinearMap.comp_smul]
end

theorem s1_holds : S1 := by
  intro p hp G E M _ _ _ _ _ C g L S d m N h D hD
  obtain ⟨-, ⟨fd, hbij, g1, gm⟩, ⟨hSI, hdS, td, hΦ, hgd⟩, rk, ⟨-, hLE, hKp⟩, j, hjL, hj0, γ, tl⟩ := h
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
      obtain ⟨σ, -, hσ, a, ha, hs⟩ := tl i i' hi
      refine ⟨⟨_, hσ⟩, a, ha, fun s => Subtype.ext ?_⟩
      have c1 := hSI (γ s).2
      have c2 := hSI hσ
      have c3 : d ^ a s * (γ s * σ ^ N * (γ s).1⁻¹) ∈ C.I :=
        mul_mem (pow_mem hdI _) (mul_mem (mul_mem c1 c2) (inv_mem c1))
      have e1 : twistedActionOnMaps C g (d ^ a s * (γ s * σ ^ N * (γ s).1⁻¹)) j = j := by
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
end ProPGrothendieck.AbsoluteGenusZero.N
