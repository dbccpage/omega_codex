import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.Statements
import Gln.ArtinConjecture.GaloisFields.Families.Approximation.SimpleRoots
set_option autoImplicit false
open Filter Topology Polynomial
noncomputable section
namespace ArtinGaloisProofs.HenselianPointLifting
open DworkFamily.St (Ql)
open ArtinGalois.Fam (NatHyperfilter₂)
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

theorem tendsto_eval {ev : ℕ → A →+* Ql p} {lim : A →+* Ql p}
    (hev : ∀ a, Tendsto (fun n => ev n a) NatHyperfilter₂ (𝓝 (lim a))) (P : A[X]) {β : ℕ → Ql p} {α : Ql p}
    (hβ : Tendsto β NatHyperfilter₂ (𝓝 α)) :
    Tendsto (fun n => P.eval₂ (ev n) (β n)) NatHyperfilter₂ (𝓝 (P.eval₂ lim α)) := by
  simp only [eval₂_eq_sum_range]
  exact tendsto_finsetSum _ fun i _ => (hev _).mul (hβ.pow i)

theorem points {S : Type} [CommRing S] [Algebra A S] (P : StandardEtalePresentation A S)
    {ev : ℕ → A →+* Ql p} {lim : A →+* Ql p}
    (hev : ∀ a, Tendsto (fun n => ev n a) NatHyperfilter₂ (𝓝 (lim a)))
    (r0 : S →+* Ql p) (h0 : r0.comp (algebraMap A S) = lim) :
    ∃ r : ℕ → (S →+* Ql p), (∀ᶠ n in NatHyperfilter₂, (r n).comp (algebraMap A S) = ev n) ∧
      ∀ s, Tendsto (fun n => r n s) NatHyperfilter₂ (𝓝 (r0 s)) := by
  have haev : ∀ F : A[X], r0 (aeval P.x F) = F.eval₂ lim (r0 P.x) := fun F => by
    rw [aeval_def, hom_eval₂, h0]
  set α := r0 P.x with hα
  have hroot : (P.f.map lim).IsRoot α := by
    rw [IsRoot.def, eval_map, ← haev, P.hasMap.1, map_zero]
  have hd : ¬ (derivative (P.f.map lim)).IsRoot α := by
    rw [derivative_map, IsRoot.def, eval_map, ← haev]
    exact (P.hasMap.isUnit_derivative_f.map r0).ne_zero
  have hpl : ArtinGalois.Fam.PolynomialTendsto (fun n => P.f.map (ev n)) (P.f.map lim) := by
    intro i
    simp only [coeff_map]
    exact hev _
  obtain ⟨β, hβr, hβt, -⟩ := ArtinGalois.Fam.boundedSeqSimpleRootLift_holds p P.f.natDegree (fun n => P.f.map (ev n)) _ α
    (fun n => ⟨P.monic_f.map _, P.monic_f.natDegree_map _⟩) hpl hroot hd
  have hg : P.g.eval₂ lim α ≠ 0 := by
    rw [← haev]
    exact (P.hasMap.2.map r0).ne_zero
  have hex : ∀ n, ∃ r : S →+* Ql p, P.f.eval₂ (ev n) (β n) = 0 ∧ P.g.eval₂ (ev n) (β n) ≠ 0 →
      r.comp (algebraMap A S) = ev n ∧ r P.x = β n := by
    intro n
    by_cases h : P.f.eval₂ (ev n) (β n) = 0 ∧ P.g.eval₂ (ev n) (β n) ≠ 0
    · let _ : Algebra A (Ql p) := (ev n).toAlgebra
      have hm : P.HasMap (β n) := ⟨h.1, isUnit_iff_ne_zero.2 h.2⟩
      let φ : S →ₐ[A] Ql p := (P.lift (β n) hm).comp P.equivRing.toAlgHom
      refine ⟨φ.toRingHom, fun _ => ⟨φ.comp_algebraMap, ?_⟩⟩
      simp [φ]
    · exact ⟨r0, fun h' => absurd h' h⟩
  choose r hr using hex
  have hgood : ∀ᶠ n in NatHyperfilter₂, P.f.eval₂ (ev n) (β n) = 0 ∧ P.g.eval₂ (ev n) (β n) ≠ 0 := by
    filter_upwards [hβr, (tendsto_eval hev P.g hβt).eventually_ne hg] with n h1 h2
    exact ⟨by simpa [IsRoot.def, eval_map] using h1, h2⟩
  refine ⟨r, hgood.mono fun n hn => (hr n hn).1, fun s => ?_⟩
  obtain ⟨q, k, hqk⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x s
  have hs : r0 s = q.eval₂ lim α / P.g.eval₂ lim α ^ k := by
    rw [eq_div_iff (pow_ne_zero k hg), ← haev, ← haev, ← hqk, map_mul, map_pow]
  rw [hs]
  refine ((tendsto_eval hev q hβt).div ((tendsto_eval hev P.g hβt).pow k) (pow_ne_zero k hg)).congr' ?_
  filter_upwards [hgood] with n hn
  obtain ⟨e1, e2⟩ := hr n hn
  have haev' : ∀ F : A[X], r n (aeval P.x F) = F.eval₂ (ev n) (β n) := fun F => by
    rw [aeval_def, hom_eval₂, e1, e2]
  show q.eval₂ (ev n) (β n) / P.g.eval₂ (ev n) (β n) ^ k = r n s
  rw [div_eq_iff (pow_ne_zero k hn.2), ← haev', ← haev', ← hqk, map_mul, map_pow]

theorem main : ArtinGalois.Fam.F8t_cl.ConvergentSequencesHensel := by
  unfold ArtinGalois.Fam.F8t_cl.ConvergentSequencesHensel
  intro p _ A _ ev lim hev _ _ 𝔯 _ h𝔯 A' _ _ _ ρ hρ
  subst h𝔯
  let j : (RingHom.ker lim).ResidueField →+* Ql p := Ideal.ResidueField.lift _ lim le_rfl
    (fun x hx => isUnit_iff_ne_zero.2 fun h => hx h)
  have hj : ∀ a, j (algebraMap A _ a) = lim a := fun a => Ideal.ResidueField.lift_algebraMap _ lim _ _ a
  have : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  obtain ⟨f, hf, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) (RingHom.ker ρ)
  have hu : IsUnit (ρ f) := isUnit_iff_ne_zero.2 hf
  let ρ' : Localization.Away f →+* (RingHom.ker lim).ResidueField := IsLocalization.Away.lift f hu
  have hρ' : ∀ a', ρ' (algebraMap A' _ a') = ρ a' := fun a' => IsLocalization.Away.lift_eq f hu a'
  obtain ⟨r, hr, ht⟩ := points (Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := A)
      (S := Localization.Away f)).some hev (j.comp ρ') (RingHom.ext fun a => by
    rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply A A' (Localization.Away f),
      hρ', ← RingHom.comp_apply ρ, hρ, hj])
  refine ⟨fun n => (r n).comp (algebraMap A' (Localization.Away f)), hr.mono fun n hn => ?_,
    fun a' a h => ?_⟩
  · rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hn]
  · have := ht (algebraMap A' _ a')
    rw [RingHom.comp_apply, hρ', h, hj] at this
    exact this

end ArtinGaloisProofs.HenselianPointLifting

theorem ArtinGalois.Fam.F8t_cl.pHens_holds : ArtinGalois.Fam.F8t_cl.ConvergentSequencesHensel := ArtinGaloisProofs.HenselianPointLifting.main
