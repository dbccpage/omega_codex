import Gln.GaussianModel.FormsAsCovers.Correspondence.Hermite.Inertia
import Gln.GaussianModel.FormsAsCovers.Correspondence.Hermite.FiniteCover

namespace FormsAsCovers.Close.Hermite
open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory Polynomial FormsAsCovers.Close.Span
open GaussianFoundations.Ideles (Place DegOne primeClass)
open Maass.Legs (primesAbove CoverPoint Factors)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Y' Z : Flow} {N : Integers.Cover Θ Z}
  {Λ : Labels N F} {Fr : DegOne F → flow Λ}

theorem unramified_of_ae [Sheaves L] [Places L] {div} (f : Factors Θ.primes div) (t : Λ.IsTrue div) : ∀ᶠ p in cofinite, ∀ U : Subgroup (flow Λ),
    (∀ᵐ v ∂placesOver Θ.primes p, ∀ w, (flowEquiv Λ w).1 ∈ N.act.periods v → (flow Λ).pos w = 0 → w ∈ U) → ∀ 𝔭 ∈ primesAbove F p, Unramified 𝔭 U := by
  filter_upwards [f.exists_selects ((LanglandsGroupTheory.likely_hasLength N).and t)] with p h U ae 𝔭 m
  obtain ⟨v, k, s, l, t⟩ := h 𝔭 m _ ((MeasureTheory.ae_iff.1 ae).trans_le bot_le)
  obtain ⟨θ, a, pos⟩ := l.mem
  obtain ⟨u, e, fr⟩ := t 𝔭 s θ a pos
  exact ⟨p, _, _, .place N v, m, l, ⟨u, e ▸ pow_mem a _, fr⟩, not_not.1 k⟩

theorem exists_comp {Y : Flow} {X : Type} {π : Z.Hom Y} {f : Z → X} (h : ker π ≤ kernel f) : ∃ g, f = g ∘ π :=
  ⟨f ∘ Function.surjInv π.surjective, funext fun z => by
    simpa using (@h (z⁻¹ * Function.surjInv π.surjective (π z)) (by simp [Function.surjInv_eq]) z 1).symm⟩

theorem Carries.mem_space {R S d} {ρ : flow Λ →ₜ* Matrix.unitaryGroup (Fin d) ℂ} (h : Carries R Fr S ρ) (l : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ) :
    (fun z => l (ρ z)) ∈ space R Fr :=
  ⟨l.continuous_of_finiteDimensional.comp (continuous_subtype_val.comp ρ.2), h.recurrence.mono fun v e a b => by
    simpa [aeval_eq_smeval, smeval_eq_sum, Polynomial.smul_pow, Polynomial.sum, Finset.mul_sum, Finset.sum_mul] using congr(l ((ρ a).1 * $e * (ρ b).1))⟩

theorem finite_traces {H : ℂ[X]} (ne : H ≠ 0) (d : ℕ) : (Matrix.trace '' {A : Matrix (Fin d) (Fin d) ℂ | aeval A H = 0}).Finite := by
  refine ((d • H.roots).powerset.finite_toSet.image Multiset.sum).subset ?_
  rintro _ ⟨A, e : _ = _, rfl⟩
  refine ⟨_, Multiset.mem_powerset.2 ?_, A.trace_eq_sum_roots_charpoly.symm⟩
  have sub : A.charpoly.roots ⊆ H.roots := fun r m => (mem_roots ne).2 <| by_contra fun n =>
    spectrum.subset_polynomial_aeval A H ⟨r, Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots m), rfl⟩
      (by simpa only [spectrum.mem_resolventSet_iff, e, sub_zero] using (Ne.isUnit n).map (algebraMap ℂ _))
  simpa [IsAlgClosed.card_roots_eq_natDegree] using Multiset.le_card_smul_iff_subset.2 sub

variable (eq : Equipped L) (abs : IsAbsolute N) (c : IsChebotarev Fr) (R : Recurrence F) (S : Finset (Place F))
include eq abs c

theorem exists_ker_le_on {H : Subgroup (flow Λ)} (large : ∀ᶠ T in tiny (flow Λ), T ≤ H) (d : ℕ) : ∃ (Y : Flow) (π : (flow Λ).Hom Y), Y.Lie ∧
    ∀ f ∈ space R Fr, HasRankOn H d f → (∀ 𝔭 ∉ S, Unramified 𝔭 (kernel f)) → ker π ≤ kernel f := by
  obtain ⟨Y, π, lie, n, ne, h⟩ := exists_open_on R c large d
  have : Lie.IsLie Y := ⟨lie⟩
  obtain ⟨Y', π', lie', le, near⟩ := exists_lie ((eventually_le_ker π.1.1 π.1.2).and ((eventually_smallSets_forall.2
    (eventually_mem Λ eq abs (S.eventually_cofinite_notMem.and (eventually_inf Λ π.1 lie)) ne)).comap _))
  refine ⟨Y', π', lie', fun f m rank un z k => ?_⟩
  obtain ⟨V, normal, o, dvd, e⟩ := h f m rank
  exact (e.le ⟨near z k V normal o dvd fun 𝔭 a => (a.2 _ (un 𝔭 a.1)).mono (e.ge.trans inf_le_left), le k⟩).1

theorem exists_ker_le (d : ℕ) : ∃ (Y : Flow) (π : (flow Λ).Hom Y), Y.Lie ∧
    ∀ f ∈ space R Fr, HasRank d f → (∀ 𝔭 ∉ S, Unramified 𝔭 (kernel f)) → ker π ≤ kernel f :=
  have ⟨Y, π, lie, h⟩ := exists_ker_le_on eq abs c R S eventually_pos d
  ⟨Y, π, lie, fun f m k => h f m k.on⟩

theorem exists_flow (d : ℕ) : ∃ (Y : Flow) (π : (flow Λ).Hom Y), Y.Lie ∧
    ∀ f, R.Holds Fr f → HasRank d f → (∀ 𝔭 ∉ S, Unramified 𝔭 (kernel f)) → ∃ g, f = g ∘ π := by
  obtain ⟨Y, π, lie, h⟩ := exists_ker_le eq abs c R S d
  refine ⟨Y, π, lie, fun f m rank un => exists_comp ?_⟩
  have e : kernel f = kernel fun z => (f z : ℂ) := by ext; simp [mem_kernel]
  simp only [HasRank, e] at rank un ⊢
  exact h _ (holds_iff.1 m) rank un

theorem exists_flow_of_lie (lie : Y'.Lie) : ∃ (Y : Flow) (π : (flow Λ).Hom Y), Y.Lie ∧
    ∀ (q : (flow Λ).Hom Y') f, R.Holds Fr (f ∘ q) → (∀ 𝔭 ∉ S, Unramified 𝔭 (kernel (f ∘ q))) → ∃ g, f ∘ q = g ∘ π := by
  have : Lie.IsLie Y' := ⟨lie⟩
  obtain ⟨d, ρ, cont, unit, inj⟩ := Lie.exists_faithful Y'.ker
  let σ : Y' →ₜ* Matrix.unitaryGroup (Fin d) ℂ :=
    ⟨(ρ.codRestrict _ fun g => Matrix.mem_unitaryGroup_iff.2 (by simp [unit, ← map_mul])).comp (Y'.phase.codRestrict _ Y'.pos_phase),
      (cont.comp (Y'.continuous_phase.subtype_mk _)).subtype_mk _⟩
  obtain ⟨Y, π, lie, h⟩ := exists_flow eq abs c R S d
  refine ⟨Y, π, lie, fun q f m => h _ m ⟨σ.comp q.1, fun g z e a b => ?_⟩⟩
  have : Y'.phase (q g) = 1 := congrArg Subtype.val (inj ((congrArg Subtype.val e).trans ρ.map_one.symm))
  simp [show q g = 1 by simpa [Flow.phase_apply, z] using this]

theorem finite_characters (d : ℕ) :
    {χ | ∃ ρ : flow Λ →ₜ* Matrix.unitaryGroup (Fin d) ℂ, Carries R Fr S ρ ∧ χ = fun z => (ρ z).1.trace}.Finite := by
  obtain ⟨Y, π, lie, h⟩ := exists_ker_le eq abs c R S d
  set X := {χ | ∃ ρ : flow Λ →ₜ* Matrix.unitaryGroup (Fin d) ℂ, Carries R Fr S ρ ∧ χ = fun z => (ρ z).1.trace}
  have mem : ∀ χ : X, χ.1 ∈ space R Fr := fun ⟨_, _, k, e⟩ => by subst e; exact k.mem_space (Matrix.traceLinearMap ..)
  obtain ⟨P, _, -, sample⟩ := exists_sample (fun χ : X => χ.1) (fun χ => (mem χ).1)
    ((Module.Finite.iff_fg.1 (Span.finiteDimensional R (c.map π) lie)).map (LinearMap.funLeft ℂ ℂ π)) fun χ => by
      obtain ⟨ρ, k, e⟩ := χ.2
      have le : ρ.ker ≤ kernel χ.1 := fun g (one : ρ g = 1) a b => by simp [e, one]
      obtain ⟨g, e⟩ := exists_comp (h _ (mem χ) ⟨ρ, fun g _ => @le g⟩ fun 𝔭 n => (k.unramified 𝔭 n).mono le)
      obtain ⟨cont, kills⟩ := e ▸ mem χ
      exact ⟨g, ⟨π.isOpenQuotientMap.continuous_comp_iff.1 cont, kills.mono fun v => by simp [Kills, π.surjective.forall]⟩, e.symm⟩
  choose H ne _ kills using exists_kills R c
  refine .of_injOn (f := fun χ (z : P) => χ z) ?_ (fun χ a ψ b e => funext fun z => ?_) (.pi fun z : P => finite_traces (ne z) d)
  · rintro _ ⟨ρ, k, rfl⟩ z -
    exact ⟨ρ z, (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => by
      simpa [aeval_eq_smeval, smeval_eq_sum, Polynomial.smul_pow, Polynomial.sum] using kills z _ (k.mem_space l) 1 1, rfl⟩
  · exact (sample ⟨χ, a⟩ z).trans (.trans (by simp only [funext_iff.1 e]) (sample ⟨ψ, b⟩ z).symm)

theorem eventually_constant {ι : Type*} (𝒰 : Ultrafilter ι) {d : ℕ} {ρ : ι → flow Λ →ₜ* Matrix.unitaryGroup (Fin d) ℂ}
    (h : ∀ᶠ i in 𝒰, Carries R Fr S (ρ i)) : ∃ j, Carries R Fr S (ρ j) ∧ ∀ᶠ i in 𝒰, ∀ z, (ρ i z).1.trace = (ρ j z).1.trace := by
  obtain ⟨_, -, e⟩ := (Ultrafilter.eventually_exists_mem_iff (P := fun χ i => ∀ z, (ρ i z).1.trace = χ z) (finite_characters eq abs c R S d)).1
    (h.mono fun i k => ⟨_, ⟨_, k, rfl⟩, fun _ => rfl⟩)
  obtain ⟨j, k, t⟩ := (h.and e).exists
  exact ⟨j, k, by simpa only [t]⟩

end FormsAsCovers.Close.Hermite
