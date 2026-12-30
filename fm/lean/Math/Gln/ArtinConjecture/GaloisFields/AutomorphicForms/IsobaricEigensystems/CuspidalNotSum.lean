import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.CuspidalModel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.EulerFactorMultisets
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.l1b
variable {K : Type} [Field K] [NumberField K]

theorem pair {n m : ℕ} (n0 : 0 < n) (m0 : 0 < m) {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {τ : AutomorphicRepresentationsGL.Cusp K (Fin m)} (u : π.Unitary) (u' : τ.Unitary)
    {S : Finset (RankinSelbergTheory.Pl K)} {α : RankinSelbergTheory.Pl K → Fin n → ℂ} {β : RankinSelbergTheory.Pl K → Fin m → ℂ}
    (hα : RankinSelbergTheory.Sat π S α) (hβ : RankinSelbergTheory.Sat τ S β) :
    ∃ p F L : ℂ → ℂ, Differentiable ℂ p ∧ Differentiable ℂ F ∧ RankinSelbergTheory.IsPartialRankinSelbergL S α β L ∧
      (∀ s : ℂ, 1 ≤ s.re → F s ≠ 0) ∧ (∀ s : ℂ, 1 < s.re → F s = p s * L s) ∧
      (RankinSelbergTheory.Du π τ 0 → p 1 = 0) := by
  obtain ⟨h1, h2⟩ := RankinSelbergTheory.Main.all.2.1 K n m π τ S α β n0 m0 u u' hα hβ
  by_cases h : ∃ t, RankinSelbergTheory.Du π τ t
  · obtain ⟨t, ht⟩ := h
    by_cases h0 : RankinSelbergTheory.Du π τ 0
    · obtain ⟨f, L, hf, -, hL, hnz, hrel⟩ := h2 0 h0
      exact ⟨fun s => s - 1, f, L, differentiable_id.sub_const 1, hf, hL, hnz,
        fun s hs => by simpa using hrel s hs, fun _ => sub_self 1⟩
    · obtain ⟨f, L, hf, -, hL, hnz, hrel⟩ := h2 t ht
      exact ⟨fun s => s - 1 - (t : ℂ) * Complex.I, f, L,
        (differentiable_id.sub_const 1).sub_const _, hf, hL, hnz,
        fun s hs => hrel s hs, fun z => (h0 z).elim⟩
  · push Not at h
    obtain ⟨L, hL, -, hLS, hnz⟩ := h1 h
    exact ⟨fun _ => 1, L, L, differentiable_const 1, hL, hLS, hnz, fun s _ => (one_mul _).symm,
      fun z => (h 0 z).elim⟩

theorem shift (v : RamanujanSelberg.Pl K) (x : ℝ) (s : ℂ) :
    ((RamanujanSelberg.q v ^ (-x) : ℝ) : ℂ) * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-s) = ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-(s + x)) := by
  have e : (SymplecticTransfer.qv v : ℝ) = RamanujanSelberg.q v := rfl
  have h0 : 0 < RamanujanSelberg.q v := by
    have : Ideal.absNorm v.asIdeal ≠ 0 := by
      simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot
    simpa [RamanujanSelberg.q, pos_iff_ne_zero] using Nat.pos_of_ne_zero this
  rw [e, Complex.ofReal_cpow h0.le, ← Complex.cpow_add _ _ (by exact_mod_cast h0.ne')]
  congr 1
  push_cast
  ring

theorem main (f : RamanujanSelberg.Form K) (Sb : RamanujanSelberg.RealIsobaricSum K) (hf : ArtinGalois.Aut.Sph f.φ) (hS : ∀ j, ArtinGalois.Aut.Sph (Sb.f j).φ)
    (hr : 2 ≤ Sb.r) (hev : ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w f.φ a → Sb.HasIsobaricSatakeParameters w a) : False := by
  obtain ⟨π, hu, hπ⟩ := model f
  choose πj huj hπj using fun j => model (Sb.f j)
  have good : ∀ᶠ v in cofinite, (∃ a, RamanujanSelberg.Sat v f.φ a) ∧ (∀ j, ∃ b, RamanujanSelberg.Sat v (Sb.f j).φ b) ∧
      ∀ a, RamanujanSelberg.Sat v f.φ a → Sb.HasIsobaricSatakeParameters v a := hf.and ((eventually_all.2 hS).and hev)
  let S : Finset (RankinSelbergTheory.Pl K) := (eventually_cofinite.1 good).toFinset
  have hg : ∀ v ∉ S, (∃ a, RamanujanSelberg.Sat v f.φ a) ∧ (∀ j, ∃ b, RamanujanSelberg.Sat v (Sb.f j).φ b) ∧
      ∀ a, RamanujanSelberg.Sat v f.φ a → Sb.HasIsobaricSatakeParameters v a := fun v hv => by
    by_contra c
    exact hv ((Set.Finite.mem_toFinset _).2 c)
  have ex : ∀ v, ∃ α : Fin f.n → ℂ, v ∉ S → AutomorphicRepresentationsGL.HeckeM (π.loc v) α ∧ AutomorphicRepresentationsGL.ms α = RamanujanSelberg.satR π v := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨fun _ => 0, fun h => (h hv).elim⟩
    · obtain ⟨a, ha⟩ := (hg v hv).1
      obtain ⟨e, α, h1, h2⟩ := hπ v a ha
      exact ⟨α, fun _ => ⟨h1, h2.trans e.symm⟩⟩
  choose α hα using ex
  have exj : ∀ j v, ∃ α : Fin (Sb.f j).n → ℂ, v ∉ S →
      AutomorphicRepresentationsGL.HeckeM ((πj j).loc v) α ∧ AutomorphicRepresentationsGL.ms α = RamanujanSelberg.satR (πj j) v := fun j v => by
    by_cases hv : v ∈ S
    · exact ⟨fun _ => 0, fun h => (h hv).elim⟩
    · obtain ⟨a, ha⟩ := (hg v hv).2.1 j
      obtain ⟨e, α, h1, h2⟩ := hπj j v a ha
      exact ⟨α, fun _ => ⟨h1, h2.trans e.symm⟩⟩
  choose αj hαj using exj
  have key : ∀ v ∉ S, AutomorphicRepresentationsGL.ms (α v) =
      ∑ j, (AutomorphicRepresentationsGL.ms (αj j v)).map (· * ((RamanujanSelberg.q v ^ (-Sb.x j) : ℝ) : ℂ)) := fun v hv => by
    obtain ⟨⟨a, ha⟩, -, h3⟩ := hg v hv
    obtain ⟨b, hb, e⟩ := h3 a ha
    rw [(hα v hv).2, (hπ v a ha).1, e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hαj j v hv).2, (hπj j v _ (hb j)).1]
  obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset S
  have hn : f.n = ∑ j, (Sb.f j).n := by
    have := congrArg Multiset.card (key v₀ hv₀)
    simpa [AutomorphicRepresentationsGL.ms] using this
  obtain ⟨j₀, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin Sb.r)) Sb.x
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hlt : (Sb.f j₀).n < f.n := by
    rw [hn, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have h2 : (Finset.univ.erase j₀).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
    have : 0 < ∑ j ∈ Finset.univ.erase j₀, (Sb.f j).n := Finset.sum_pos (fun j _ => (Sb.f j).pos) h2
    omega
  obtain ⟨γ, hγ, -⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual (π := πj j₀) (S := S) (α := αj j₀) fun v hv => (hαj j₀ v hv).1
  have hud := (huj j₀).dual
  obtain ⟨Lf, hLf, -, hLfS, -⟩ :=
    (RankinSelbergTheory.Main.all.2.1 K _ _ π (πj j₀).dual S α γ f.pos (Sb.f j₀).pos hu hud (fun v hv => (hα v hv).1) hγ).1
      fun t h => hlt.ne' h.choose
  choose p F L hp hF hLS h0 hrel hp0 using fun j =>
    pair (Sb.f j).pos (Sb.f j₀).pos (huj j) hud (S := S) (α := αj j) (β := γ) (fun v hv => (hαj j v hv).1) hγ
  have du : RankinSelbergTheory.Du (πj j₀) (πj j₀).dual 0 := by
    refine ⟨rfl, ?_⟩
    simp [RankinSelbergTheory.GammaVerticalStrips.tw_zero]
  refine core L p F Sb.x j₀ (fun j => hmin j (Finset.mem_univ j)) hLf hp hF h0 hrel (hp0 j₀ du)
    (1 + ∑ j, |Sb.x j|) fun s hs => ?_
  have h1 : ∀ j, 1 < (s + (Sb.x j : ℂ)).re := fun j => by
    have := Finset.single_le_sum (f := fun j => |Sb.x j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    have := neg_abs_le (Sb.x j)
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  refine ⟨h1, ?_⟩
  have hs1 : 1 < s.re := by
    have : 0 ≤ ∑ j, |Sb.x j| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  refine (hLfS s hs1).unique ?_
  have hprod := hasProd_prod (s := (Finset.univ : Finset (Fin Sb.r))) fun j _ => hLS j _ (h1 j)
  refine hprod.congr_fun fun v => ?_
  rw [Finset.prod_inv_distrib, eul_eq, key v.1 v.2, E_sum]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [E_map, eul_eq]
  congr 1
  exact shift v.1 (Sb.x j) s

end ArtinGaloisProofs.l1b

theorem ArtinGalois.CuspidalCohomologyInputs.cuspidal_eigensystem_not_sum : ArtinGalois.CuspidalCohomologyInputs.L1b := fun _ _ _ f Sb hf hS hr h => ArtinGaloisProofs.l1b.main f Sb hf hS hr h
