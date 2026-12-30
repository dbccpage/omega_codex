import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Conjunction.FivePartsTheorem

open NumberField Filter RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Link
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
namespace V
variable {K : Type} [Field K] [NumberField K]

def IsSumOfCuspidalSatake (a : Pl K → Multiset ℂ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (f : ι → Form K), ∀ᶠ v in cofinite, ∃ b : ι → Multiset ℂ, (∀ i, Sat v (f i).φ (b i)) ∧ a v = ∑ i, b i

theorem IsSumOfCuspidalSatake.auto {a : Pl K → Multiset ℂ} (F : Frame) (ev : Main.Everywhere K) (c1 : C1 ℚ K) : IsSumOfCuspidalSatake a → IsAutomorphic a := by
  rintro ⟨ι, _, f, h⟩
  let e := (Fintype.equivFin ι).symm
  let Y : RealIsobaricSum K := ⟨_, f ∘ e, 0⟩
  have y : ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (a v) ∧ ∀ z ∈ a v, ‖z‖ = 1 := h.mono fun v ⟨b, h, k⟩ => ⟨⟨b ∘ e, fun i => h _, by simp [Y, k, e.sum_comp]⟩, fun z hz => by
    obtain ⟨i, -, hz⟩ := Multiset.mem_sum.1 (k ▸ hz)
    exact G.ur ev _ v _ (h i) z hz⟩
  have s : ∀ v ∉ (eventually_cofinite.1 y).toFinset, Y.HasIsobaricSatakeParameters v (a v) ∧ ∀ z ∈ a v, ‖z‖ = 1 := fun v hv => not_not.1 fun z => hv ((Set.Finite.mem_toFinset _).2 z)
  exact ⟨Y, _, fun _ => rfl, fun _ => ev.1 _, fun v hv => (s v hv).1, G.isob' F ev c1 (fun _ => rfl) (fun v hv => (s v hv).2) (y.mono fun _ h => h.1)⟩

theorem IsSumOfCuspidalSatake.base {a : Pl ℚ → Multiset ℂ} (c6 : BaseChangeExists ℚ K) : IsSumOfCuspidalSatake a → IsSumOfCuspidalSatake fun w : Pl K => (a (w.under (𝓞 ℚ))).map (· ^ w.asIdeal.inertiaDeg (𝓞 ℚ)) := by
  rintro ⟨ι, _, f, h⟩
  choose Y _ yU hY _ using fun i => c6 (f i)
  obtain ⟨S, o⟩ := (numberFieldPlaces_aux_holds ℚ K).1 (eventually_cofinite.1 h).toFinset
  refine ⟨Σ i, Fin (Y i).r, inferInstance, fun x => (Y x.1).f x.2, S.eventually_cofinite_notMem.mono fun w hw => ?_⟩
  obtain ⟨b, h, k⟩ := not_not.1 fun z => hw ((o w).2 ((Set.Finite.mem_toFinset _).2 z))
  choose c hc e using fun i => (SelbergMembership_prod.sat_iff_exists_sum_of_unitary _ (yU i) w _).1 (hY i w _ (h i))
  exact ⟨fun x => c x.1 x.2, fun x => hc _ _, by beta_reduce; rw [k, Fintype.sum_sigma]; exact (map_sum (Multiset.mapAddMonoidHom _) ..).trans (Finset.sum_congr rfl fun i _ => e i)⟩

theorem IsSumOfCuspidalSatake.bind {P : Type} {c : P → Pl ℚ → Multiset ℂ} {l : Multiset P} (h : ∀ π ∈ l, R.Eig (c π)) : IsSumOfCuspidalSatake fun v => l.bind (c · v) := by
  induction l using Multiset.induction_on with
  | empty => exact ⟨Empty, inferInstance, nofun, .of_forall fun _ => ⟨nofun, nofun, by simp⟩⟩
  | cons π l ih =>
    obtain ⟨ι, _, f, k⟩ := ih fun π m => h π (Multiset.mem_cons_of_mem m)
    obtain ⟨n, hn, E, hE⟩ := h π (Multiset.mem_cons_self ..)
    obtain ⟨g, hg⟩ := formOfEigenformImplication_holds (s_cen s_den) cuspConstantTermsVanish_holds n hn (ofRelease E)
    refine ⟨Option ι, inferInstance, fun o => o.elim g f, ?_⟩
    filter_upwards [k, hE, E.S.eventually_cofinite_notMem] with v ⟨b, h1, h2⟩ h3 h4
    exact ⟨fun o => o.elim (c π v) b, fun o => by cases o; exacts [h3 ▸ hg v h4, h1 _], by simp [h2]⟩

theorem AllVarieties.mono {P Q : (ℕ → Multiset ℂ) → Prop} (h : AllVarieties P) (k : ∀ a, P a → Q a) : AllVarieties Q :=
  fun d c S s => ⟨(h d c S s).1, fun N α x j l => k _ ((h d c S s).2 N α x j l)⟩

section
variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {a : ℕ → Multiset ℂ}

theorem IsRep.represents (Λ : LanglandsGroupTheory.Labels N ℚ) : IsRep N a → LanglandsGroupTheory.Represents Θ fun v : Pl ℚ => a (Ideal.absNorm v.asIdeal) := by
  rintro ⟨m, π, h⟩
  obtain ⟨e, he⟩ := rational_places_aux_one
  refine ⟨Z, N, Λ, m, π.comp ⟨Λ.group.subtype, continuous_subtype_val⟩, (e.symm.injective.tendsto_cofinite.eventually h).mono fun v h u ⟨_, p, θ, hp, hθ, hu⟩ => ?_⟩
  obtain ⟨p', rfl⟩ := e.surjective v
  obtain rfl : p' = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p'.2 p.2).1 (((he p').2 p).1.1 (Maass.Legs.mem_primesAbove.1 hp)))
  rw [show LanglandsGroupTheory.primeDegree (e p') = primeDegree (e p') from rfl, primeDegree, (he p').1, ArithmeticFunction.cardFactors_apply_prime p'.2, pow_one] at hu
  rw [e.symm_apply_apply] at h
  change (π u).val.charpoly.roots = a _
  rw [(he p').1, ← h θ hθ, ← hu]

theorem IsRep.completion {ι} (hι : FiniteCoverTheory.IsInfinite N ι) : IsRep N a → HasCompletion a := by
  rintro ⟨m, π, h⟩
  obtain ⟨Fr, hFr, hc⟩ := hι
  obtain ⟨μ, s, ⟨c⟩⟩ := hc.out π
  refine ⟨_, _, μ, h.mono fun p h => h _ (hFr p), fun p => ⟨?_, s_uni _ _⟩, hasShifts s, ⟨Link.completion c⟩⟩
  rw [uni_card]
  change (π (ι 1)).val.trace = _
  simp

end

theorem completions (C : Core) : AllVarieties HasCompletion := by
  obtain ⟨L, _, _, Θ, Z, N, hE, -, h⟩ := C
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  exact AllVarieties.mono h fun _ => IsRep.completion hι

theorem au (C : Core) (hI : FormsAsCovers.Summit.Tempered.KnownAtInfinity) {Q : AutomorphicGLn.Statement.RationalCuspForms} {F : AutomorphicGLn.Statement.AllForms} (hK : AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F)
    (hC : FormsAsCovers.Statement.Complete Q) : AllVarieties fun a => IsSumOfCuspidalSatake fun v : Pl ℚ => a (Ideal.absNorm v.asIdeal) := by
  obtain ⟨L, _, _, Θ, Z, N, hE, hA, h⟩ := C
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  have Λ (E : Type) [Field E] [NumberField E] : LanglandsGroupTheory.Labels N E := (FiniteCoverTheory.Main.setting.labels hE hA hι E).1.some
  refine AllVarieties.mono h fun a r => ?_
  obtain ⟨l, hl, e⟩ := FormsAsCovers.Close.exists_rational hE hK (r.represents (Λ ℚ))
  obtain ⟨ι, _, f, k⟩ := IsSumOfCuspidalSatake.bind fun π m => R.real hI Q F hK hC hE (Λ GaussianRationalField) π (hl π m)
  exact ⟨ι, _, f, (k.and e).mono fun v ⟨⟨b, h1, h2⟩, h3⟩ => ⟨b, h1, h3.trans h2⟩⟩

end V

theorem joinVarieties_of (C : V.Core) (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : JoinVarieties := ⟨V.completions C, fun hI Q F hK hC hB => by
  obtain ⟨X⟩ : Nonempty Frame := (R.frame3_of H hI hK hC hB).map fun Y => Y.toFrame
  obtain ⟨-, t1, t2, t3⟩ := join_of H hI Q F hK hC hB
  have h := V.au C hI hK hC
  have up (K : Type) [Field K] [NumberField K] (t : EndsOver K) : VarietiesOver K := V.AllVarieties.mono h fun _ r => (r.base t.2.2.2).auto X t.1 t.2.2.1
  exact ⟨V.AllVarieties.mono h fun _ r => r.auto X (rationalFieldConclusion_holds X).2.1
    (s_ExactTransfers_St_c16 ℚ ℚ (Proofs₂.ExactTransfers_ends.wi satake_uniqueness (s_SphericalVectors_St_hI1 ℚ ℚ (Module.finrank_self ℚ)))).1,
    up _ t1, fun K _ _ _ i b => up K (t2 K i b), fun p K _ _ t => up K (t3 p K t).1⟩⟩

end GeneralLinearForms.Link
