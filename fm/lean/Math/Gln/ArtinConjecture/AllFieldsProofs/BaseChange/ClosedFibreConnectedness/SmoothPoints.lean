import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.Defs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.RegularSequences
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ClosedFibreConnectedness.ClosedFibreRing
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ClosedFibreConnectedness.TwoEquations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.HartshorneTwoEquationConnectedness
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.Fld

noncomputable section

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {S : F.Lev}

instance charP_residue : CharP (ResidueField O) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (residue O), residue_eq_zero_iff, IsCoef.maximalIdeal_eq (p := p)]
    exact Ideal.mem_span_singleton_self _)

instance pComplete_residue : PComplete p (ResidueField O) := .of_isNilpotent ⟨1, by rw [pow_one]; exact CharP.cast_eq_zero _ _⟩

section derivation
variable {k Γ : Type} [Field k] [CharP k p] [PComplete p k] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

def iwasawaMomentDerivation (c : Γ →ₜ* Multiplicative ℤ_[p]) : Derivation ℤ (Iwasawa k Γ) (Iwasawa k Γ) :=
  have hc : Continuous fun a => (c a).toAdd := c.continuous
  Derivation.mk' (AddMonoidHom.mk' (fun μ => measureIntegral ((Pt.univ k Γ).taylor μ) fun a => (c a).toAdd)
    (fun a b => by rw [map_add, moment_add_left _ _ hc])).toIntLinearMap fun a b => by
    show measureIntegral ((Pt.univ k Γ).taylor (a * b)) _ = a • measureIntegral ((Pt.univ k Γ).taylor b) _ + b • measureIntegral ((Pt.univ k Γ).taylor a) _
    have := dvd_moment_mul_sub_sum ((Pt.univ k Γ).taylor a) ((Pt.univ k Γ).taylor b) (u := ![fun x => (c x).toAdd, 1]) (v := ![1, fun x => (c x).toAdd]) hc
      (fun i => by fin_cases i; exacts [hc, continuous_const]) (fun i => by fin_cases i; exacts [continuous_const, hc]) (c := 0)
      (fun x y => by simp)
    rw [map_zero, zero_dvd_iff, sub_eq_zero, Fin.sum_univ_two] at this
    rw [map_mul, this]
    simp [smul_eq_mul, Pt.univ, mul_comm]
    ring

theorem iwasawaMomentDerivation_apply (c : Γ →ₜ* Multiplicative ℤ_[p]) (μ : Iwasawa k Γ) :
    iwasawaMomentDerivation c μ = measureIntegral ((Pt.univ k Γ).taylor μ) fun a => (c a).toAdd := rfl

theorem iwasawaMomentDerivation_of (c : Γ →ₜ* Multiplicative ℤ_[p]) (a : Γ) :
    iwasawaMomentDerivation c (of k a) = algebraMap k _ (padicIntHom p k (c a).toAdd) * of k a := by
  have := moment_taylor_dirac (f := fun a => (c a).toAdd) c.continuous (1 : k) a
  rw [map_one, one_mul, one_mul] at this
  rw [iwasawaMomentDerivation_apply, this]

end derivation

variable (O) in
abbrev Fib (S : F.Lev) : Type := Iwasawa (ResidueField O) (Tq S.LevelClassGroup)

variable (O S) in
def red : Iwasawa O S.LevelClassGroup →+* Fib O S := redHom S.LevelClassGroup (residue O)

variable (O S) in
def closedFibreReduction : Pt ℤ_[p] S.LevelClassGroup (Fib O S) := redHom S.LevelClassGroup ((residue O).comp (padicIntHom p O))

theorem red_comp : (red O S).comp (mapCoeff S.LevelClassGroup (padicIntHom p O)) = closedFibreReduction O S := redHom_comp (residue O) (padicIntHom p O)

theorem ker_residue : RingHom.ker (residue O) = Ideal.span {(p : O)} := by
  rw [ker_residue', IsCoef.maximalIdeal_eq (p := p)]
where ker_residue' : RingHom.ker (residue O) = maximalIdeal O := Ideal.mk_ker

theorem red_surjective : Function.Surjective (red O S) := redHom_surjective (residue O) residue_surjective

theorem p_mem_comap (Q : Ideal (Fib O S)) : (p : Iwasawa O S.LevelClassGroup) ∈ Q.comap (red O S) := by
  rw [Ideal.mem_comap, red, redHom_natCast]; exact Q.zero_mem

theorem height_comap_red (Q : Ideal (Fib O S)) [Q.IsPrime] : (Q.comap (red O S)).height = Q.height + 1 :=
  height_comap_redHom (residue O) residue_surjective ker_residue
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne p))) Q

theorem height_comap_closedFibreReduction_le (Q : Ideal (Fib O S)) [Q.IsPrime] : (Q.comap (closedFibreReduction O S)).height ≤ Q.height + 1 :=
  height_comap_redHom_le _ Q

theorem closedFibreReduction_algebraMap (a : ℤ_[p]) : closedFibreReduction O S (algebraMap ℤ_[p] S.Λ a) = padicIntHom p (Fib O S) a :=
  RingHom.congr_fun (padicIntHom_unique ((closedFibreReduction O S).comp (algebraMap ℤ_[p] S.Λ))) a

theorem exists_cls {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) :
    ∃ c : Tq S.LevelClassGroup →ₜ* Multiplicative ℤ_[p], ∀ g, η g = (c (tq S.LevelClassGroup (S.toCl g))).toAdd := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h
  have hk : CommGroup.torsion S.LevelClassGroup ≤ f.ker := fun g hg => by
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
    have : (n : ℕ) • (f g).toAdd = 0 := by rw [← toAdd_pow, ← map_pow, e, map_one, toAdd_one]
    exact (smul_eq_zero.1 this).resolve_left hn.ne'
  exact ⟨⟨QuotientGroup.lift _ f hk, IsFiniteZpModule.continuous (p := p) _⟩, hf⟩

theorem comp_mem_homs (c : Tq S.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) : (fun g => (c (tq S.LevelClassGroup (S.toCl g))).toAdd) ∈ S.homs ℤ_[p] :=
  S.mem_homs_iff.2 ⟨c.toMonoidHom.comp (tq S.LevelClassGroup).toMonoidHom, fun _ => rfl⟩

section
variable {η : F.G → ℤ_[p]} (c : Tq S.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) (hc : ∀ g, η g = (c (tq S.LevelClassGroup (S.toCl g))).toAdd)
include hc

theorem iwasawaMomentDerivation_closedFibreReduction (μ : S.Λ) : iwasawaMomentDerivation c (closedFibreReduction O S μ) = S.int ((closedFibreReduction O S).taylor μ) η := by
  have hcc : Continuous fun a => (c a).toAdd := c.continuous
  set j : ℤ_[p] →+* ResidueField O := (residue O).comp (padicIntHom p O) with hj
  have e : closedFibreReduction O S = Pt.pull ((Pt.univ (ResidueField O) (Tq S.LevelClassGroup)).comp (mapCoeff (Tq S.LevelClassGroup) j) : Pt ℤ_[p] (Tq S.LevelClassGroup) (Fib O S)) (tq S.LevelClassGroup) := by
    refine RingHom.ext fun x => ?_
    simp [closedFibreReduction, redHom, Pt.pull, Pt.univ, hj, push_mapCoeff]
  have e2 : η ∘ S.out = (fun a => (c a).toAdd) ∘ tq S.LevelClassGroup := funext fun a => by simp [hc]
  have h1 : closedFibreReduction O S μ = mapCoeff (Tq S.LevelClassGroup) j (push ℤ_[p] (tq S.LevelClassGroup) μ) := by
    rw [e]; rfl
  rw [iwasawaMomentDerivation_apply, h1, Pt.taylor_mapCoeff, Lev.int, e2, ← moment_push hcc]
  congr 1
  rw [e]
  exact RingHom.congr_fun (Pt.taylor_pull _ (tq S.LevelClassGroup)) μ

theorem iwasawaMomentDerivation_zeta (hη : η ∈ S.homs ℤ_[p]) : iwasawaMomentDerivation c (closedFibreReduction O S S.zeta) = closedFibreReduction O S (S.zetaMul η) := by
  rw [iwasawaMomentDerivation_closedFibreReduction c hc, Lev.apply_zetaMul (Lev.isFn_of_mem hη)]

theorem iwasawaMomentDerivation_zeta' (hη : η ∈ S.homs ℤ_[p]) : iwasawaMomentDerivation c (closedFibreReduction O S S.zeta') = closedFibreReduction O S (S.zetaMul (F.dε * η)) := by
  rw [iwasawaMomentDerivation_closedFibreReduction c hc, Lev.apply_zetaMul (Lev.isFn_dε.mul (Lev.isFn_of_mem hη))]
  exact moment_moment_taylor₂ _ Lev.isFn_dε.continuous (Lev.isFn_of_mem hη).continuous (closedFibreReduction O S)

end

variable (O S) in
def eqs : Fin 2 → Fib O S := ![closedFibreReduction O S S.zeta, closedFibreReduction O S S.zeta']

theorem forall_eqs_mem_iff_zeta_mem_comap (Q : Ideal (Fib O S)) : (∀ i, eqs O S i ∈ Q) ↔ S.zeta ∈ Q.comap (closedFibreReduction O S) ∧ S.zeta' ∈ Q.comap (closedFibreReduction O S) := by
  simp [eqs, Fin.forall_fin_two]

variable (S) in
abbrev Dir : Type := Tq S.LevelClassGroup →ₜ* Multiplicative ℤ_[p]

theorem linearIndependent_residue_link {Q : Ideal (Fib O S)} [Q.IsPrime] {q : Ideal S.Λ} [q.IsPrime] (hq : Q.comap (closedFibreReduction O S) = q)
    {ι σ : Type} [Fintype ι] (M : ι → σ → S.Λ) (h : ∀ a : ι → S.Λ, (∀ s, ∑ i, a i * M i s ∈ q) → ∀ i, a i ∈ q) :
    LinearIndependent Q.ResidueField fun i s => algebraMap (Fib O S) Q.ResidueField (closedFibreReduction O S (M i s)) := by
  refine ArtinAllFields.BaseChange₃.linearIndependent_of_ker_le (x := algebraMap S.Λ q.ResidueField)
    (y := (algebraMap (Fib O S) Q.ResidueField).comp (closedFibreReduction O S)) ?_ (linearIndependent_residue M h)
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.algebraMap_residueField_eq_zero, ← Ideal.mem_comap, hq] at hx
  rwa [RingHom.mem_ker, Ideal.algebraMap_residueField_eq_zero]

theorem smooth_of_isLink {Q : Ideal (Fib O S)} [Q.IsPrime] (h : S.IsLink (Q.comap (closedFibreReduction O S))) : Smooth (eqs O S) Q := by
  choose c hc using fun s : {η // η ∈ S.homs ℤ_[p]} => exists_cls s.2
  refine smooth_of_indep (σ := {η // η ∈ S.homs ℤ_[p]}) (fun s => iwasawaMomentDerivation (c s)) ((forall_eqs_mem_iff_zeta_mem_comap Q).2 ⟨h.zeta_mem, h.zeta'_mem⟩) ?_
  have li := linearIndependent_residue_link (Q := Q) rfl
    (fun (i : Fin 2) (s : {η // η ∈ S.homs ℤ_[p]}) => ![S.zetaMul s.1, S.zetaMul (F.dε * s.1)] i) (fun a ha i => by
      have := h.smooth (a 0) (a 1) 0 1 fun η hη => by simpa [Fin.sum_univ_two] using ha ⟨η, hη⟩
      fin_cases i
      exacts [this.1, this.2])
  convert li using 3 with i s
  fin_cases i
  · exact congrArg _ (iwasawaMomentDerivation_zeta (c s) (hc s) s.2)
  · exact congrArg _ (iwasawaMomentDerivation_zeta' (c s) (hc s) s.2)

theorem not_mem_of_infinite {G : Ideal (Fib O S)} [G.IsPrime] (hl : S.IsLink (G.comap (closedFibreReduction O S)))
    (hG : ∀ a ∈ G, ∃ s ∉ G, s * a ∈ Ideal.span (Set.range (eqs O S))) {g : S.LevelClassGroup} (hg : of (ResidueField O) (tq S.LevelClassGroup g) - 1 ∈ G) :
    IsOfFinOrder g := by
  classical
  by_contra hinf
  obtain ⟨r, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) (Tq S.LevelClassGroup)
  set v := (e (tq S.LevelClassGroup g)).toAdd with hv
  have hv0 : ∃ i, v i ≠ 0 := by
    by_contra k
    push Not at k
    have : e (tq S.LevelClassGroup g) = e 1 := by
      rw [map_one]
      exact Multiplicative.toAdd.injective (funext k)
    exact hinf ((QuotientGroup.eq_one_iff g).1 (e.injective this))
  obtain ⟨i, hi, mn⟩ := Finset.exists_min_image ({i | v i ≠ 0} : Finset (Fin r)) (fun i => (v i).valuation)
    (hv0.imp fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  have hi : v i ≠ 0 := (Finset.mem_filter.1 hi).2
  set m := (v i).valuation with hm
  have hdvd : ∀ j, (p : ℤ_[p]) ^ m ∣ v j := fun j => by
    by_cases hj : v j = 0
    · simp [hj]
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation (v j) hj]
    exact mn j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  choose w hw using hdvd
  have hwi : IsUnit (w i) := by
    have h1 := PadicInt.unitCoeff_spec hi
    rw [← hm, mul_comm] at h1
    rw [show w i = _ from mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))) ((hw i).symm.trans h1)]
    exact Units.isUnit _
  set h := e.symm (.ofAdd w) with hh
  have hpow : h ^ p ^ m = tq S.LevelClassGroup g := e.injective (by
    rw [map_pow, hh, ContinuousMulEquiv.apply_symm_apply]
    refine Multiplicative.toAdd.injective (funext fun j => ?_)
    rw [toAdd_pow, toAdd_ofAdd, ← hv, hw j]
    simp)
  have hmem : of (ResidueField O) h - 1 ∈ G := by
    refine ‹G.IsPrime›.mem_of_pow_mem (p ^ m) ?_
    rwa [sub_pow_char_pow, one_pow, ← map_pow, hpow]
  obtain ⟨g1, hg1⟩ : ∃ g1 : F.G, tq S.LevelClassGroup (S.toCl g1) = h := by
    obtain ⟨y, hy⟩ := torsionQuotient_surjective (Γ := S.LevelClassGroup) h
    obtain ⟨g1, rfl⟩ := toCl_surjective F.G S.set y
    exact ⟨g1, hy⟩
  let c0 : Dir S := ⟨((AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin r => ℤ_[p]) i)).comp e.toMonoidHom),
    IsFiniteZpModule.continuous (p := p) _⟩
  have hη0 := comp_mem_homs c0
  have hunit : IsUnit ((fun g => (c0 (tq S.LevelClassGroup (S.toCl g))).toAdd) g1) := by
    show IsUnit (c0 (tq S.LevelClassGroup (S.toCl g1))).toAdd
    rw [hg1]
    show IsUnit ((e h).toAdd i)
    rwa [hh, ContinuousMulEquiv.apply_symm_apply]
  obtain ⟨s, hs, hsa⟩ := hG _ hmem
  obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hsa
  choose c hc using fun s : {η // η ∈ S.homs ℤ_[p]} => exists_cls s.2
  have li := linearIndependent_residue_link (Q := G) rfl
    (fun (i : Fin 3) (s : {η // η ∈ S.homs ℤ_[p]}) => ![S.zetaMul s.1, S.zetaMul (F.dε * s.1), algebraMap ℤ_[p] S.Λ (s.1 g1)] i)
    (fun a ha => by
      have key := hl.smooth (a 0) (a 1) (a 2) g1 fun η hη => by simpa [Fin.sum_univ_three] using ha ⟨η, hη⟩
      have h2 : a 2 ∈ G.comap (closedFibreReduction O S) := by
        have := ha ⟨_, hη0⟩
        simp only [Fin.sum_univ_three] at this
        have h3 : a 2 * algebraMap ℤ_[p] S.Λ ((c0 (tq S.LevelClassGroup (S.toCl g1))).toAdd) ∈ G.comap (closedFibreReduction O S) := by
          have h4 := Ideal.add_mem _ (Ideal.mul_mem_right (S.zetaMul fun g => (c0 (tq S.LevelClassGroup (S.toCl g))).toAdd) _ key.1)
            (Ideal.mul_mem_right (S.zetaMul (F.dε * fun g => (c0 (tq S.LevelClassGroup (S.toCl g))).toAdd)) _ key.2)
          exact (Ideal.add_mem_iff_right _ h4).1 (by simpa using this)
        exact (Ideal.mul_unit_mem_iff_mem _ (hunit.map (algebraMap ℤ_[p] S.Λ))).1 h3
      intro i
      fin_cases i
      exacts [key.1, key.2, h2])
  have := Fintype.linearIndependent_iff.1 li
    (fun i => algebraMap (Fib O S) G.ResidueField (![a 0, a 1, -(s * of (ResidueField O) h)] i)) (funext fun t => by
      have hD : iwasawaMomentDerivation (c t) (s * (of (ResidueField O) h - 1)) = iwasawaMomentDerivation (c t) (∑ i, a i * eqs O S i) := by rw [← ha]
      simp only [Derivation.leibniz, map_add, map_sum, map_sub, Derivation.map_one_eq_zero, sub_zero, smul_eq_mul,
        Fin.sum_univ_two, eqs, Matrix.cons_val_zero, Matrix.cons_val_one] at hD
      have hz : (algebraMap (ResidueField O) (Fib O S)) (padicIntHom p (ResidueField O) (c t h).toAdd) = closedFibreReduction O S (algebraMap ℤ_[p] S.Λ (t.1 g1)) := by
        rw [closedFibreReduction_algebraMap, map_padicIntHom₂, hc t g1, hg1]
      rw [iwasawaMomentDerivation_zeta (c t) (hc t) t.2, iwasawaMomentDerivation_zeta' (c t) (hc t) t.2, iwasawaMomentDerivation_of] at hD
      have z : ∀ x ∈ G, algebraMap (Fib O S) G.ResidueField x = 0 := fun x hx => Ideal.algebraMap_residueField_eq_zero.2 hx
      have := congrArg (algebraMap (Fib O S) G.ResidueField) hD
      simp only [map_add, map_mul, hz, z _ hmem, z _ hl.zeta_mem, z _ hl.zeta'_mem, zero_mul, add_zero] at this
      simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg, map_mul]
      linear_combination -this) 2
  have h3 : algebraMap (Fib O S) G.ResidueField (s * of (ResidueField O) h) = 0 := by simpa using this
  rw [Ideal.algebraMap_residueField_eq_zero] at h3
  exact hs ((Ideal.mul_unit_mem_iff_mem _ ((Group.isUnit h).map (of (ResidueField O)))).1 h3)

end

end ArtinAllFieldsProofs.HartshorneTwoEquationConnectedness
