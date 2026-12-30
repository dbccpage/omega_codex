import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.PoleArguments
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CharacterTwists
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.all false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CyclicPrimeBaseChange₂
open ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement
open ArtinGalois.Fam (IsCuspidalBaseChange₃ Tw IsGaloisConjugateForm IsWeakAutomorphicInduction₃ Lies)
open ArtinGaloisProofs.b1_b91 (dg pl exists_eq_place under_place₂)

theorem nth_card {d : ℕ} (hd : 0 < d) (z : ℂ) : (Polynomial.nthRoots d z).card = d := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq z hd
  rw [(Complex.isPrimitiveRoot_exp d hd.ne').nthRoots_eq hα]
  simp

theorem nth_rot {d : ℕ} (hd : 0 < d) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) (z : ℂ) :
    (Polynomial.nthRoots d z).map (· * ζ) = Polynomial.nthRoots d z := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq z hd
  by_cases h0 : z = 0
  · subst h0
    obtain rfl : α = 0 := (pow_eq_zero_iff hd.ne').1 hα
    rw [hζ.nthRoots_eq hα, Multiset.map_map]
    simp
  have inj : Function.Injective (· * ζ) := mul_left_injective₀ (hζ.ne_zero hd.ne')
  have nd := hζ.nthRoots_nodup (a := z) h0
  refine (Multiset.Nodup.ext (nd.map inj) nd).2 fun x => ?_
  rw [Multiset.mem_map, Polynomial.mem_nthRoots hd]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Polynomial.mem_nthRoots hd] at hy
    rw [mul_pow, hy, hζ.pow_eq_one, mul_one]
  · intro hx
    refine ⟨x / ζ, (Polynomial.mem_nthRoots hd).2 ?_, div_mul_cancel₀ x (hζ.ne_zero hd.ne')⟩
    rw [div_pow, hx, hζ.pow_eq_one, div_one]

theorem inv_iff {a : Multiset ℂ} {z : ℂ} (hz : z ≠ 0) : a.map (· * z⁻¹) = a ↔ a.map (· * z) = a := by
  constructor <;> intro h <;> conv_lhs => rw [← h, Multiset.map_map]
  all_goals simp [Function.comp_def, mul_assoc, hz]

variable {K K' : Fld} {l : ℕ} [NumberField K] [NumberField K']

section base

theorem all [IsTotallyComplex K] (he : l.Prime) (hc : CycExt l K K') : letI := ArtinGalois.alg hc.1;
    SolubleTowers.Criteria K K' ∧ SolubleTowers.Fibres K K' ∧ RamanujanSelberg.BaseChangeExists K K' := by
  letI := ArtinGalois.alg hc.1
  haveI := galois hc
  have h := CyclicBaseChange.baseChangeC K K'
  have hp : (Module.finrank K K').Prime := by rw [ArtinGaloisProofs.b1_b91.finrank_cyc hc]; exact he
  exact ⟨(h.2 (galois hc) hp).1, (h.2 (galois hc) hp).2, (h.1 (tower he hc)).2⟩

theorem isBaseChange_of_baseChange (hc : CycExt l K K') {n : ℕ} (hn : 0 < n) (φ : RamanujanSelberg.G K n → ℂ) (φ' : RamanujanSelberg.G K' n → ℂ) (c : RamanujanSelberg.IsCuspForm φ)
    (c' : RamanujanSelberg.IsCuspForm φ') (h : IsCuspidalBaseChange₃ φ φ') : letI := ArtinGalois.alg hc.1; SolubleTowers.IsWeakBaseChange (⟨n, hn, φ, c⟩ : RamanujanSelberg.Form K) ⟨n, hn, φ', c'⟩ := by
  letI := ArtinGalois.alg hc.1
  obtain ⟨-, -, hs, -, hb⟩ := h
  filter_upwards [hb, ev_up hc.1 hs] with w hw ⟨a, ha⟩
  exact ⟨a, ha, hw _ _ a ((place_liesOver_degree_iff hc.1 w _ _).2 ⟨rfl, rfl⟩) ha⟩

theorem baseChange_of_isBaseChange (hc : CycExt l K K') {n : ℕ} (hn : 0 < n) (φ : RamanujanSelberg.G K n → ℂ) (φ' : RamanujanSelberg.G K' n → ℂ) (c : RamanujanSelberg.IsCuspForm φ)
    (c' : RamanujanSelberg.IsCuspForm φ') (h : letI := ArtinGalois.alg hc.1; SolubleTowers.IsWeakBaseChange (⟨n, hn, φ, c⟩ : RamanujanSelberg.Form K) ⟨n, hn, φ', c'⟩) :
    IsCuspidalBaseChange₃ φ φ' := by
  letI := ArtinGalois.alg hc.1
  let f : RamanujanSelberg.Form K := ⟨n, hn, φ, c⟩
  let g : RamanujanSelberg.Form K' := ⟨n, hn, φ', c'⟩
  refine ⟨f.cusp, g.cusp, (ev_down hc.1 h).mono fun v hv => ?_, h.mono fun w ⟨a, _, hb⟩ => ⟨_, hb⟩,
    h.mono fun w ⟨a, ha, hb⟩ v' f' a' ho ha' => ?_⟩
  · obtain ⟨w, hw⟩ := over_ex hc.1 v
    obtain ⟨a, ha, -⟩ := hv w hw
    exact ⟨a, hw ▸ ha⟩
  · obtain ⟨rfl, rfl⟩ := (place_liesOver_degree_iff hc.1 w v' f').1 ho
    rwa [CyclicBaseChange.PartialLFunctionPoleOrder.sat_uniq f ha' ha]

theorem isBaseChange_aux (hc : CycExt l K K') (f : RamanujanSelberg.Form K) (g : RamanujanSelberg.Form K') (h : letI := ArtinGalois.alg hc.1; SolubleTowers.IsWeakBaseChange f g) :
    f.n = g.n := by
  letI := ArtinGalois.alg hc.1
  obtain ⟨w, a, ha, hb⟩ := h.exists
  have := hb.1
  rw [Multiset.card_map, ha.1] at this
  exact this

theorem val_inv (η : Gal K →* ℂˣ) (z : Gal K) : ((η z⁻¹ : ℂˣ) : ℂ) = ((η z : ℂ))⁻¹ := by
  rw [map_inv, Units.val_inv_eq_inv_val]

variable (η : Gal K →* ℂˣ) (hη : ∀ g : Gal K, η g = 1 ↔ g.1 ∈ Gal K')
include hη

theorem tw_inv (hc : CycExt l K K') (f : RamanujanSelberg.Form K) (hs : ArtinGalois.Aut.Sph f.φ) (h : Tw η f.φ f.φ) :
    ∀ᶠ v in cofinite, ∃ x, Fr K' v x ∧ ∀ a, RamanujanSelberg.Sat v f.φ a → a.map (· * (η x : ℂ)) = a := by
  filter_upwards [h, fr_ev (K := K) K'] with v hv ⟨x, hx⟩
  obtain ⟨P, hP, hf⟩ := hx.lies
  refine ⟨x, hx, fun a ha => (inv_iff (η x).ne_zero).1 ?_⟩
  exact (Multiset.map_congr rfl fun z _ => congrArg (z * ·) (val_inv η x).symm).trans
    (CyclicBaseChange.PartialLFunctionPoleOrder.sat_uniq f (hv P x a hP hf ha) ha)

theorem automorphicInduction_twist (he : l.Prime) (hc : CycExt l K K') (f : RamanujanSelberg.Form K) (g : RamanujanSelberg.Form K')
    (h : letI := ArtinGalois.alg hc.1; SolubleTowers.IsWeakAutomorphicInduction₂ g f) : Tw η f.φ f.φ := by
  letI := ArtinGalois.alg hc.1
  obtain ⟨b, hb, hf⟩ := h
  refine (hf.and (fr_ev (K := K) K')).mono fun v ⟨hv, x, hx⟩ P y a hP hy ha => ?_
  have inv : a.map (· * (η x : ℂ)) = a := by
    rw [CyclicBaseChange.PartialLFunctionPoleOrder.sat_uniq f ha hv, finsum_mem_eq_finite_toFinset_sum _ (NonSolubleDescent.CosetOrbitSums.finite_primes_over (K := K') v),
      ← Multiset.mapAddMonoidHom_apply, map_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw' : w.under (𝓞 K) = v := (mem_placesOver₃ hc v w).1 hw
    rw [Multiset.mapAddMonoidHom_apply, Multiset.map_bind, (hx.ov he hc w hw').2]
    refine Multiset.bind_congr fun z _ => nth_rot ?_ (isPrimitiveRoot_dg he hc η hη x) z
    have := hx.count he hc
    rcases Nat.eq_zero_or_pos (dg K' l x.1) with h | h
    · rw [h, mul_zero] at this; exact absurd this.symm he.ne_zero
    · exact h
  have e : a.map (fun z => z * ((η y⁻¹ : ℂˣ) : ℂ)) = a := (Multiset.map_congr rfl fun z _ =>
    congrArg (z * ·) ((val_inv η y).trans (by rw [hx.eta_eq hc η hη hP hy]))).trans ((inv_iff (η x).ne_zero).2 inv)
  exact Eq.subst (motive := fun s => RamanujanSelberg.Sat v f.φ s) e.symm ha

theorem part1 [IsTotallyComplex K] (he : l.Prime) (hc : CycExt l K K') (n : ℕ) (hn : 0 < n)
    (φ : RamanujanSelberg.G K n → ℂ) (hφ : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ) :
    (∃ φ' : RamanujanSelberg.G K' n → ℂ, IsCuspidalBaseChange₃ φ φ') ↔ ¬ Tw η φ φ := by
  letI := ArtinGalois.alg hc.1
  let f : RamanujanSelberg.Form K := ⟨n, hn, φ, hφ.1⟩
  constructor
  · rintro ⟨φ', h⟩ t
    exact self_twist he hc η hη f ⟨n, hn, φ', h.2.1⟩ (isBaseChange_of_baseChange hc hn φ φ' hφ.1 h.2.1 h) (tw_inv η hη hc f hφ.2 t)
  · intro t
    rcases (all he hc).1.1 f hφ.2 with ⟨⟨g, hg⟩, -⟩ | ⟨⟨g, hg⟩, -⟩
    · have e := isBaseChange_aux hc f g hg
      obtain ⟨m, hm, ψ, hψ⟩ := g
      obtain rfl : n = m := e
      exact ⟨ψ, baseChange_of_isBaseChange hc hn φ ψ hφ.1 hψ hg⟩
    · exact (t (automorphicInduction_twist η hη he hc f g hg)).elim

end base

theorem conj_invariant_mul (hc : CycExt l K K') {n : ℕ} (φ : RamanujanSelberg.G K' n → ℂ) {g h : G} (hg : g ∈ Gal K)
    (h1 : IsGaloisConjugateForm g φ φ) (h2 : IsGaloisConjugateForm h φ φ) : IsGaloisConjugateForm (h * g) φ φ := by
  letI := ArtinGalois.alg hc.1
  filter_upwards [h1, ev_up hc.1 (ev_down hc.1 h2)] with w hw hw2
  intro P w' a hP hP' ha
  have hQ : (g • P).IsMaximal := WeilDeligneTheory.A.max_smul hP.1 g
  have e : (pl K' (g • P) hQ).under (𝓞 K) = w.under (𝓞 K) := by
    rw [show w = pl K' P hP.1 from HeightOneSpectrum.ext hP.2.symm, under_place₂ hc.1 hQ, under_place₂ hc.1 hP.1]
    exact HeightOneSpectrum.ext (EllipticTateModule.TeichmullerQuadraticTwisting.under_smul hg)
  refine hw2 _ e (g • P) w' a ⟨hQ, rfl⟩ ?_ (hw P _ a hP ⟨hQ, rfl⟩ ha)
  rwa [← mul_smul]

theorem conj_invariant (he : l.Prime) (hc : CycExt l K K') {σ : G} (hs : σ ∈ Gal K) (hs' : σ ∉ Gal K')
    (g : RamanujanSelberg.Form K') : letI := ArtinGalois.alg hc.1; (IsGaloisConjugateForm σ g.φ g.φ ↔ SolubleTowers.Invariant K g) := by
  letI := ArtinGalois.alg hc.1
  constructor
  · intro h σ'
    obtain ⟨τ, hτ, hr⟩ := res_surj hc σ'
    obtain ⟨m, -, hm⟩ := zpow_gal he hc hs hs' hτ
    have hr' : Res hc (σ ^ m) σ' := fun x => (hm x.1 x.2).symm.trans (hr x)
    have hC : IsGaloisConjugateForm (σ ^ m) g.φ g.φ := by
      clear hm hr'
      induction m with
      | zero =>
        refine Eventually.of_forall fun w P w' a hP hP' ha => ?_
        rw [pow_zero, one_smul] at hP'
        rwa [← HeightOneSpectrum.ext (hP.2.symm.trans hP'.2)]
      | succ m ih => rw [pow_succ']; exact conj_invariant_mul hc g.φ (pow_mem hs m) ih h
    filter_upwards [hC] with w hw w' e a ha
    obtain ⟨P, hP, rfl⟩ := exists_eq_place w
    exact hw P w' a ⟨hP, rfl⟩ ⟨WeilDeligneTheory.A.max_smul hP _, (res_under hc hr' P).trans e.symm⟩ ha
  · intro h
    obtain ⟨σ', hr⟩ := res_ex hc hs
    filter_upwards [h σ'] with w hw P w' a hP hP' ha
    exact hw w' (by rw [← hP'.2, res_under hc hr P, hP.2]) a ha

theorem part2 [IsTotallyComplex K] (he : l.Prime) (hc : CycExt l K K') {σ : G} (hs : σ ∈ Gal K) (hs' : σ ∉ Gal K')
    (n : ℕ) (hn : 0 < n) (φ' : RamanujanSelberg.G K' n → ℂ) (hφ : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ') (h : IsGaloisConjugateForm σ φ' φ') :
    ∃ φ : RamanujanSelberg.G K n → ℂ, IsCuspidalBaseChange₃ φ φ' := by
  letI := ArtinGalois.alg hc.1
  let g : RamanujanSelberg.Form K' := ⟨n, hn, φ', hφ.1⟩
  obtain ⟨f, hf⟩ := ((all he hc).1.2 g hφ.2).1.1 ((conj_invariant he hc hs hs' g).1 h)
  have e := isBaseChange_aux hc f g hf
  obtain ⟨m, hm, ψ, hψ⟩ := f
  obtain rfl : n = m := e.symm
  exact ⟨ψ, baseChange_of_isBaseChange hc hn ψ φ' hψ hφ.1 hf⟩

theorem part4 [IsTotallyComplex K] (he : l.Prime) (hc : CycExt l K K') {σ : G} (hs : σ ∈ Gal K) (hs' : σ ∉ Gal K')
    (n : ℕ) (hn : 0 < n) (φ' : RamanujanSelberg.G K' n → ℂ) (hφ : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ') (h : ¬ IsGaloisConjugateForm σ φ' φ') :
    ∃ φ : RamanujanSelberg.G K (l * n) → ℂ, ArtinGalois.Fam.IsAlmostSphericalCuspForm φ ∧ IsWeakAutomorphicInduction₃ φ' φ := by
  letI := ArtinGalois.alg hc.1
  let g : RamanujanSelberg.Form K' := ⟨n, hn, φ', hφ.1⟩
  obtain ⟨f, b, hb, hf⟩ := ((all he hc).1.2 g hφ.2).2.1 fun i => h ((conj_invariant he hc hs hs' g).2 i)
  have good := hf.and ((ev_down hc.1 hb).and (fr_ev (K := K) K'))
  have e : f.n = l * n := by
    obtain ⟨v, hv, hbv, x, hx⟩ := good.exists
    have := hv.1
    rw [finsum_mem_eq_finite_toFinset_sum _ (NonSolubleDescent.CosetOrbitSums.finite_primes_over (K := K') v), Multiset.card_sum,
      Finset.sum_congr rfl (g := fun _ => n * dg K' l x.1) fun w hw => ?_, Finset.sum_const, smul_eq_mul] at this
    · rw [← this, show (NonSolubleDescent.CosetOrbitSums.finite_primes_over (K := K') v).toFinset = Ovs hc v from rfl, mul_left_comm, hx.count he hc, mul_comm]
    · have hw' : w.under (𝓞 K) = v := (mem_placesOver₃ hc v w).1 hw
      rw [(hx.ov he hc w hw').2, Multiset.card_bind,
        Multiset.map_congr rfl (f := Multiset.card ∘ Polynomial.nthRoots (dg K' l x.1)) (g := fun _ => dg K' l x.1)
          fun z _ => nth_card ?_ z, Multiset.map_const',
        Multiset.sum_replicate, smul_eq_mul, (hbv w hw').1]
      have := hx.count he hc
      rcases Nat.eq_zero_or_pos (dg K' l x.1) with h | h
      · rw [h, mul_zero] at this; exact absurd this.symm he.ne_zero
      · exact h
  have hAI : IsWeakAutomorphicInduction₃ φ' f.φ := good.mono fun v ⟨hv, hbv, _⟩ b' f' a hall ha => by
    rw [CyclicBaseChange.PartialLFunctionPoleOrder.sat_uniq f ha hv]
    refine finsum_mem_congr (Set.ext fun w => (place_liesOver_iff hc.1 w v).symm) fun w hw => ?_
    obtain ⟨ho, hs⟩ := hall w hw
    rw [((place_liesOver_degree_iff hc.1 w v _).1 ho).2, CyclicBaseChange.PartialLFunctionPoleOrder.sat_uniq g hs (hbv w ((place_liesOver_iff hc.1 w v).1 hw))]
  have hS : ArtinGalois.Aut.Sph f.φ := hf.mono fun v hv => ⟨_, hv⟩
  obtain ⟨m, hm, ψ, hψ⟩ := f
  dsimp only at e hAI hS
  subst e
  exact ⟨ψ, ⟨hψ, hS⟩, hAI⟩

theorem iso [IsTotallyComplex K] (he : l.Prime) (hc : CycExt l K K') (n : ℕ) (hn : 0 < n) (φ : RamanujanSelberg.G K n → ℂ)
    (hφ : ArtinGalois.Fam.IsAlmostSphericalCuspForm φ) : ∃ S : RamanujanSelberg.RealIsobaricSum K', S.Unitary ∧ S.rank = n ∧ (∀ i, ArtinGalois.Aut.Sph (S.f i).φ) ∧
      ∀ᶠ w' : RamanujanSelberg.Pl K' in cofinite, ∀ (w : RamanujanSelberg.Pl K) (f : ℕ) a, ArtinGalois.Fam.LiesOverWithResidueDegree w' w f → RamanujanSelberg.Sat w φ a → S.HasIsobaricSatakeParameters w' (a.map (· ^ f)) := by
  letI := ArtinGalois.alg hc.1
  obtain ⟨S, hr, hU, hS, -⟩ := (all he hc).2.2 ⟨n, hn, φ, hφ.1⟩
  refine ⟨S, hU, hr, ArtinGaloisProofs.b1_b91.sph_of_eventually_sat ((ev_up hc.1 hφ.2).mono fun w ⟨a, ha⟩ => ⟨_, hS w a ha⟩),
    Eventually.of_forall fun w' w f a ho ha => ?_⟩
  obtain ⟨rfl, rfl⟩ := (place_liesOver_degree_iff hc.1 w' w f).1 ho
  exact hS w' a ha

theorem pow_val (η : Gal K →* ℂˣ) (N : ℕ) {x y : Gal K} (e : η y = η x) :
    (((η ^ N) y⁻¹ : ℂˣ) : ℂ) = ((η x : ℂ) ^ N)⁻¹ := by
  rw [MonoidHom.pow_apply, map_inv, e, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow]

theorem part3 [IsTotallyComplex K] (he : l.Prime) (hc : CycExt l K K') {σ : G} (hs : σ ∈ Gal K) (hs' : σ ∉ Gal K')
    (η : Gal K →* ℂˣ) (hη : ∀ g : Gal K, η g = 1 ↔ g.1 ∈ Gal K') (n : ℕ) (hn : 0 < n)
    (φ₁ φ₂ : RamanujanSelberg.G K n → ℂ) (φ' : RamanujanSelberg.G K' n → ℂ) (h1 : IsCuspidalBaseChange₃ φ₁ φ') (h2 : IsCuspidalBaseChange₃ φ₂ φ') :
    ∃ i : ℕ, Tw (η ^ i) φ₁ φ₂ := by
  letI := ArtinGalois.alg hc.1
  let f₁ : RamanujanSelberg.Form K := ⟨n, hn, φ₁, h1.1⟩
  let f₂ : RamanujanSelberg.Form K := ⟨n, hn, φ₂, h2.1⟩
  let g : RamanujanSelberg.Form K' := ⟨n, hn, φ', h1.2.1⟩
  obtain ⟨ξ, hξn, hξw, hξ⟩ := (all he hc).2.1 f₁ f₂ g (isBaseChange_of_baseChange hc hn φ₁ φ' h1.1 h1.2.1 h1) (isBaseChange_of_baseChange hc hn φ₂ φ' h2.1 h1.2.1 h2)
  obtain ⟨χ, ψ, hχ, hχl, hH, hsat⟩ := ArtinGaloisProofs.b1_b91.exists_hecke he hc
  obtain ⟨j, hj⟩ := eta_char he hc hs hs' η hη χ hχ hχl
  have hk : ∀ k : ℕ, ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ (ψ ^ k) := fun k =>
    ⟨hH.1.pow k, fun y => by rw [MonoidHom.pow_apply, hH.2 y, one_pow]⟩
  let ψf : Fin l → RamanujanSelberg.Form K := fun k =>
    ⟨1, one_pos, ArtinGaloisProofs.HeckeCharacterOfForm.toG (ψ ^ (k : ℕ)), ArtinGaloisProofs.HeckeCharacterOfForm.isCuspForm_formOfCharacter (hk k)⟩
  let one : RamanujanSelberg.Form K' := ⟨1, one_pos, ArtinGaloisProofs.HeckeCharacterOfForm.toG 1, ArtinGaloisProofs.HeckeCharacterOfForm.isCuspForm_formOfCharacter ⟨continuous_const, fun _ => rfl⟩⟩
  have hψ : ∀ᶠ v in cofinite, ∃ x, Fr K' v x ∧ ∀ k, RamanujanSelberg.Sat v (ψf k).φ {((χ x : Circle) : ℂ) ^ (k : ℕ)} := by
    filter_upwards [fr_ev (K := K) K'] with v ⟨x, hx⟩
    refine ⟨x, hx, fun k => ?_⟩
    obtain ⟨P, hP, e, u, hf⟩ := hx
    exact hsat P v hP (congrArg HeightOneSpectrum.asIdeal e) u x.1 hf k
  have hone : ∀ w, RamanujanSelberg.Sat w one.φ {1} := fun w => by
    have e : one.φ = fun _ : RamanujanSelberg.G K' 1 => (1 : ℂ) := funext fun g => by simp [one, ArtinGaloisProofs.HeckeCharacterOfForm.toG]
    exact e ▸ ArtinGaloisProofs.e_tw.sat_one w
  have hξ' : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∃ c, RamanujanSelberg.Sat v ξ.φ {c} ∧
      ∀ w : RamanujanSelberg.Pl K', w.under (𝓞 K) = v → c ^ w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    filter_upwards [hξ, ev_down hc.1 hξw] with v ⟨a, c, _, hc', _⟩ hw
    refine ⟨c, hc', fun w e => ?_⟩
    obtain ⟨c', h, hp⟩ := hw w e
    rw [e] at h
    rwa [Multiset.singleton_inj.1 (CyclicBaseChange.PartialLFunctionPoleOrder.sat_uniq ξ hc' h)]
  obtain ⟨k, hk'⟩ := chars he hc ξ hξ' (fun g => ((χ g : Circle) : ℂ))
    (fun g => by rw [← hχ g]; exact ⟨fun e => Subtype.ext e, fun e => by simp [e]⟩)
    (fun g => by exact_mod_cast congrArg (Subtype.val : Circle → ℂ) (hχl g)) ψf hψ one hone
  refine ⟨(l - 1) * (j * k), ?_⟩
  filter_upwards [hξ, hψ, hk'] with v ⟨a₀, c, ha₀, hc', h₂⟩ ⟨x, hx, hk⟩ heq
  intro P y a hP hy ha
  have ec : c = (η x : ℂ) ^ (j * (k : ℕ)) := by
    have := Multiset.singleton_inj.1 (heq _ _ hc' (hk k))
    rw [this, hj, ← pow_mul]
  have el : (η x : ℂ) ^ l = 1 := by rw [← Units.val_pow_eq_pow_val, eta_pow he hc η hη, Units.val_one]
  rw [← CyclicBaseChange.PartialLFunctionPoleOrder.sat_uniq f₁ ha ha₀] at h₂
  convert h₂ using 1
  refine Multiset.map_congr rfl fun z _ => ?_
  rw [mul_comm c, ec]
  congr 1
  refine (pow_val η _ (hx.eta_eq hc η hη hP hy)).trans (inv_eq_of_mul_eq_one_right ?_)
  rw [← pow_add, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel he.one_lt.le, pow_mul, el, one_pow]

end ArtinGaloisProofs.CyclicPrimeBaseChange₂
