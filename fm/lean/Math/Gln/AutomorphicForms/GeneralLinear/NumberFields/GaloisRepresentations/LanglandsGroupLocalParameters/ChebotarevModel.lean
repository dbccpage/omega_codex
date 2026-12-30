import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.RealPlace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.InducedCharacterMeans
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.Lemmas

open NumberField Filter RamanujanSelberg
open GaussianFoundations LanglandsGroupTheory
open GaussianFoundations.Motives (Qbar)
open Automorphic (ind)
open Automorphic.Curve (extend)

noncomputable section
namespace GeneralLinearForms.Langlands
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top

def Weak (M : Model) : Prop := ∀ (K : Type) [Field K] [NumberField K] φ ψ (γ : Sys K), M.Tr φ γ → M.Tr ψ γ → ind φ = ind ψ

theorem ind_eq_of {L : Lin} [World L] [Integers.Large L] {Z : Flow} {K : Type} [Field K] [NumberField K] {Θ : Integers.Theta L} {N : Integers.Cover Θ Z}
    (Λ : Labels N K) {φ ψ : C(Λ.group, ℂ)} {γ : Sys K} (a : TraceMatchesFrobenius Λ.IsFrob φ γ) (b : TraceMatchesFrobenius Λ.IsFrob ψ γ) : ind φ = ind ψ := by
  obtain ⟨φ', e, ⟨n, hn⟩, fr⟩ := Mod.induce Λ a
  obtain ⟨ψ', e', ⟨n', hn'⟩, fr'⟩ := Mod.induce Λ b
  obtain ⟨π, c, eπ⟩ := Automorphic.isChar_iff.1 hn
  obtain ⟨π', c', eπ'⟩ := Automorphic.isChar_iff.1 hn'
  have := GeneralLinearForms.Link.Artin.compactSpace (d := n)
  have := GeneralLinearForms.Link.Artin.compactSpace (d := n')
  rw [← e, ← e']
  funext z
  rw [← eπ, ← eπ']
  refine mem_of_frobenius N (ContinuousMonoidHom.prod ⟨π, c⟩ ⟨π', c'⟩) (C := {U | U.1.val.trace = U.2.val.trace}) (isClosed_eq (by fun_prop) (by fun_prop)) ?_ z
  filter_upwards [fr, fr', eventually_conj N ⟨π, c⟩ (FiniteCoverTheory.Join.lie_unitary n), eventually_conj N ⟨π', c'⟩ (FiniteCoverTheory.Join.lie_unitary n')] with p f f' k k' u hu
  obtain ⟨g, hg⟩ := k _ u (isFrobenius_frob N p) hu
  obtain ⟨g', hg'⟩ := k' _ u (isFrobenius_frob N p) hu
  change π u = π _ at hg
  change π' u = π' _ at hg'
  change (π u).val.trace = (π' u).val.trace
  rw [hg, hg', eπ, eπ', hn.map_conj, hn'.map_conj]
  simpa using (f 1).trans (f' 1).symm

theorem unique (M : Model) (h : Weak M) : Unique M := fun K _ _ φ ψ γ hφ hψ => by
  have := Automorphic.Curve.finite_cosets (M.isOpen K)
  let := Fintype.ofFinite (M.Z ⧸ M.H K)
  have T := (s_rules M K).2.2.1
  have key (z : M.Z) (c : M.Z ⧸ M.H K) : extend φ (c.out⁻¹ * z * c.out) = extend ψ (c.out⁻¹ * z * c.out) := by
    have four (a b) (ha : M.Tr a γ) (hb : M.Tr b γ) :
        ∑ c : M.Z ⧸ M.H K, extend a (c.out⁻¹ * z * c.out) * star (extend b (c.out⁻¹ * z * c.out)) = ind (φ * star φ) z := by
      refine Eq.trans ?_ (congrFun (h K _ _ _ (T.mul _ _ _ _ ha (T.star _ _ hb)) (T.mul _ _ _ _ hφ (T.star _ _ hφ))) z)
      rw [Automorphic.Curve.ind_eq]
      exact Finset.sum_congr rfl fun c _ => by unfold extend; split_ifs <;> simp
    have s : ∑ c : M.Z ⧸ M.H K, Complex.normSq (extend φ (c.out⁻¹ * z * c.out) - extend ψ (c.out⁻¹ * z * c.out)) = 0 := by
      rw [← Complex.ofReal_eq_zero, Complex.ofReal_sum]
      simp only [← Complex.mul_conj, starRingEnd_apply, star_sub, mul_sub, sub_mul, Finset.sum_sub_distrib, four, hφ, hψ, sub_self]
    exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).1 s c (Finset.mem_univ c)))
  ext u
  let c : M.Z ⧸ M.H K := (1 : M.Z)
  have := key (c.out * u * c.out⁻¹) c
  rw [show c.out⁻¹ * (c.out * u * c.out⁻¹) * c.out = (u : M.Z) by group] at this
  simpa [extend] using this

theorem s_real' : St_real := by
  intro us me wt h np
  obtain ⟨L₀, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L₀ Θ).2
  obtain ⟨L, _, _, _, S, hE, -, nm⟩ := FiniteCoverTheory.Join.exists_stage hE hA
  have := S.ground.large
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite S.E.toCover hE
  obtain ⟨_, j, e, je, pos_j_eq_deg_mul_log, jfr, eqn⟩ := us L Z S hE
  choose X XT X1 XF using fun p : Nat.Primes => s_one p
  have lab (K : Type) [Field K] [NumberField K] : ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (ε : k ≃+* K) (Λ : Labels S.E.toCover K), S.FrobeniusCompatibleLabels ε Λ :=
    let ε : K ≃+* (IsAlgClosed.lift : K →ₐ[ℚ] Qbar).fieldRange := (AlgEquiv.ofInjectiveField _).toRingEquiv
    have := NumberField.of_ringEquiv _ _ ε
    ⟨_, this, ε.symm, nm K _ _⟩
  choose k _ ε Λ hΛ using lab
  have api (K : Type) [Field K] [NumberField K] := s_lr K fun g => ((h K).1.1 g).2.2.2.1
  have aut (K : Type) [Field K] [NumberField K] (γ : Sys K) : IsWeaklyAutomorphic γ ↔ ∃ φ, TraceMatchesFrobenius (Λ K).IsFrob φ γ := by
    rw [← (h K).2 L S.Θ hE]
    refine ⟨fun r => ?_, fun ⟨φ, ⟨d, hd⟩, hγ⟩ => ?_⟩
    · obtain ⟨d, ρ, hρ⟩ := (r.absolute S.absolute).2 (Λ K)
      exact ((s_tr K _ (Link.level S.absolute (Λ K))).par d ρ γ hρ).imp fun _ => And.left
    · obtain ⟨α, r, hα⟩ := FormsAsCovers.Close.exists_represents (Λ K) hd
      exact r.congr <| (((Λ K).eventually_exists.and hα).and hγ).mono fun v ⟨⟨⟨u, hu⟩, a⟩, b⟩ => Mod.ps_inj fun j => (a u hu j).symm.trans (b u hu j)
  choose b hb using fun (K : Type) [Field K] [NumberField K] => np K hE S.absolute hι (Λ K)
  refine Exists.imp (fun M (a : Nonempty (RealPlace M) ∧ Weak M) => ⟨a.1, unique M a.2⟩) ⟨⟨Z, S.T.galois, S.T.toFrobenius.5, j, e, je, fun K _ _ => (algebraMap (k K) Qbar).comp (ε K).symm.toRingHom, fun K _ _ => (Λ K).group,
    fun K _ _ z => ((hΛ K).1 z).trans (ε K).symm.surjective.forall, fun K _ _ => (Λ K).2, fun K _ _ => (Λ K).IsFrob, fun K _ _ => (Λ K).eventually_exists,
    fun K _ _ => Mod.frobenius (hΛ K), fun K _ _ φ d hd => (FormsAsCovers.Close.exists_represents (Λ K) hd).imp fun _ a => ⟨⟨d, hd⟩, a.2⟩, aut,
    fun K _ _ φ γ t p w hw => ?_, fun K _ _ => (h K).1, wt⟩, ⟨ι, b, fun K _ _ φ γ l t hl x ζ => ?_, fun K _ _ φ γ t => ?_⟩,
    fun K _ _ _ _ _ a b => ind_eq_of (Λ K) a b⟩
  rotate_left
  · obtain ⟨⟨d, hd⟩, hγ⟩ := t
    obtain ⟨ρ, c, eρ⟩ := Automorphic.isChar_iff.1 hd
    have m : x⁻¹ * ι (eW ζ) * x ∈ (Λ K).group := by simpa using FiniteCoverTheory.Join.conj_mem (Λ K).2 (ι.comp FiniteCoverTheory.toWeil) x⁻¹ (expUnit₃ ζ)
    have := hb K d ⟨ρ, c⟩ γ l (hγ.mono fun v a u hu => Mod.ps_inj fun j => (uni_pow _ j).trans <| by
      rw [← a u hu j, ← eρ, map_pow]; rfl) hl x ζ ⟨_, m⟩ rfl
    rw [tx, ← this, Automorphic.Curve.extend, dite_eq_left m, ← eρ]
    exact (by simpa using (uni_pow (ρ ⟨_, m⟩) 1).symm : (ρ ⟨_, m⟩).val.trace = (ρ ⟨_, m⟩).val.charpoly.roots.sum)
  · obtain ⟨ψ, eψ, ⟨n, hn⟩, fr⟩ := Mod.induce (Λ K) t
    obtain ⟨π, c, eπ⟩ := Automorphic.isChar_iff.1 hn
    obtain ⟨μ, hμ, cp⟩ := (hι.completes (.of_forall (isFrobenius_frob _))).out ⟨π, c⟩
    obtain ⟨wa, -⟩ := ((inverseRootsTwistInduction_holds K).2 (api K)).2 (api ℚ) (wt ℚ K).1 γ ((aut K γ).2 ⟨φ, t⟩)
    obtain ⟨_, u⟩ := (cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr ℚ).tm _ wa
    refine ⟨μ, by rw [← eψ]; exact (funext fun w => eπ (ι w)) ▸ hμ, hμ.re_nonneg, _, cp, ?_⟩
    filter_upwards [fr, (s_deg (dirichletMeanRulesImplication_holds s_chr) ℚ).evP _ u] with p a u v hv
    refine vandermonde_moment_uniqueness.2 _ _ (fun h => (Multiset.mem_add.1 h).elim (fun h => by simpa using s_uni _ _ 0 h) fun h => by simpa using (u v hv).2 0 h) fun j hj => ?_
    refine (uni_pow _ j).trans (Eq.trans ?_ ((a ⟨j, hj⟩).trans (((inverseRootsTwistInduction_holds K).1 γ p ⟨j, hj⟩).symm.trans (Mod.sm_eq_ps_of_mem_asIdeal _ hv j))))
    rw [← eπ, map_pow]; rfl
  obtain ⟨ψ, eψ, ⟨n, hn⟩, fr⟩ := Mod.induce (Λ K) t
  obtain ⟨tr, fr'⟩ := Mod.isLogDerivTerms_and_eventually_eq_frobenius pos_j_eq_deg_mul_log jfr eqn XT X1 XF hn
  obtain ⟨wa, li⟩ := ((inverseRootsTwistInduction_holds K).2 (api K)).2 (api ℚ) (wt ℚ K).1 γ ((aut K γ).2 ⟨φ, t⟩)
  rw [← eψ, ← li]
  refine me p (X p) (XF p) (ψ.comp (j p)) n _ (hn.comp (j p).toMonoidHom (j p).continuous) ?_ fun m => ?_
  · obtain ⟨_, _, -, -, po⟩ := (api ℚ).ex _ wa w
    simpa using po 0
  · exact (s_cmp s_refl (api ℚ) _ _ wa tr ((fr.and fr').mono fun p a m => ((a.2 m).trans (a.1 m)).trans ((inverseRootsTwistInduction_holds K).1 γ p m).symm) p m).trans (Mod.sm_eq_ps_of_mem_asIdeal _ hw m)

end GeneralLinearForms.Langlands
