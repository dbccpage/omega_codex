import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.IwasawaCompatibility
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F9_one
open ArtinGalois.Fam

theorem off_of {B : Base} {D : Datum B} (w : RamanujanSelberg.Pl D.K) (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w) : Off D fun _ => w := by
  have hfin : {n : ℕ | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w}.Finite := by
    by_cases hv : ∃ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v
    · obtain ⟨v, hv⟩ := hv
      refine (((Set.finite_singleton v).preimage D.hq.injOn).image Prod.snd).subset fun n hn => ?_
      obtain ⟨v', hv', hov⟩ := hn
      obtain rfl := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hv
      rcases hv' with hv' | hv'
      · exact (hw ⟨v', hv', hov⟩).elim
      · unfold Datum.AuxiliaryPlaceSet₂ at hv'
        split_ifs at hv'
        · exact hv'.elim
        · obtain ⟨i, hi⟩ := hv'
          exact ⟨(i, n), hi, rfl⟩
    · refine Set.finite_empty.subset fun n hn => ?_
      obtain ⟨v', -, hov⟩ := hn
      exact hv ⟨v', hov⟩
  exact (hfin.compl_mem_hyperfilter : _)

theorem sph_of_form {B : Base} {D : Datum B} {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsForm n χ φ) :
    ArtinGalois.Aut.Sph φ := by
  obtain ⟨-, -, -, -, ⟨ψ, hψ, hne, -⟩, -, -⟩ := h
  by_contra hn
  apply hne
  have he : ArtinGalois.Aut.SatakeSpan φ = ⊥ := by
    rw [ArtinGalois.Aut.SatakeSpan, Submodule.span_eq_bot]
    rintro x ⟨hs, -⟩
    exact absurd hs hn
  rw [he] at hψ
  exact (Submodule.mem_bot ℂ).1 hψ

theorem sum_mono_coeff {R : Type} [Semiring R] (g : ℕ → R) (M i : ℕ) :
    (∑ j ∈ Finset.range M, monomial j (g j)).coeff i = if i < M then g i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]

theorem heckePolynomial_coeff_apply {B : Base} {D : Datum B} {c : Coef B} (w : ℕ → RamanujanSelberg.Pl D.K) (n i : ℕ)
    (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n)) : ((LimitHeckePolynomial₂ D c w).coeff i) n = (LevelHeckePolynomial D c n ⟨w n, h⟩).coeff i := by
  have key : (LimitHeckePolynomial₂ D c w).coeff i = if i < D.N + 1 then (show bT D c from fun n =>
      if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n) then (LevelHeckePolynomial D c n ⟨w n, h⟩).coeff i else if i = 0 then 1 else 0) else 0 :=
    sum_mono_coeff _ _ _
  rw [key]
  by_cases hi : i < D.N + 1
  · rw [if_pos hi]
    show (if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n) then _ else _) = _
    rw [dif_pos h]
  · rw [if_neg hi]
    show (0 : AbstractLevelHeckeAlgebra D c n) = _
    have key2 := sum_mono_coeff (R := AbstractLevelHeckeAlgebra D c n) (fun i => (-1) ^ i * ringZPow ((Ideal.absNorm (w n).asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n)
      (((i * (i - 1) / 2 : ℕ) : ℤ) - ((i * B.b : ℕ) : ℤ)) * T D c n ⟨w n, h⟩ i) (D.N + 1) i
    rw [if_neg hi] at key2
    exact key2.symm

theorem h_at_x0 [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    (𝓕 : FamilyThroughAnchor 𝔊 φ0) (w : RamanujanSelberg.Pl D.K) (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w) {a : Multiset ℂ} (ha : SatAt w φ0 a) :
    (𝓕.H fun _ => w).map 𝓕.x0 = hp B a := by
  obtain ⟨⟨-, f0, hf0, hl0⟩, -⟩ := 𝓕.hx0
  have hoff := off_of w hw
  ext i
  rw [Cmp.H, Polynomial.map_map, coeff_map]
  refine tendsto_nhds_unique (hl0 _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hf0, hoff] with n hn hnw
  rw [heckePolynomial_coeff_apply (fun _ => w) n i hnw, ← coeff_map, map_heckePolynomial_eq_eulerFactor hn.2 ⟨w, hnw⟩ ha]

theorem map_aeval_int {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) (v : ℕ → A) (p : MvPolynomial ℕ ℤ) :
    f (MvPolynomial.aeval v p) = MvPolynomial.aeval (fun i => f (v i)) p := by
  have := congrArg (fun φ : MvPolynomial ℕ ℤ →ₐ[ℤ] R => φ p) (MvPolynomial.comp_aeval (R := ℤ) v f.toIntAlgHom)
  simpa using this

theorem continuous_aeval_int {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (p : MvPolynomial ℕ ℤ) :
    Continuous fun v : ℕ → R => MvPolynomial.aeval v p := by
  have : (fun v : ℕ → R => MvPolynomial.aeval v p) = fun v => MvPolynomial.eval v (MvPolynomial.map (Int.castRingHom R) p) := by
    funext v
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    rfl
  rw [this]
  exact MvPolynomial.continuous_eval _

theorem exists_test_element_eventually_baseChange [CanP] (hUp : Up) (hFk : FamilyThroughAnchorTheorems) (hTow : BaseChangeTowerProperties) {B : Base} {D : Datum B} {c : Coef B}
    {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) {K' : DworkFamily.St.Fld} [NumberField K'] (hR : Reach D.K K')
    {φ0' : RamanujanSelberg.G K' D.N → ℂ} (hBC : IsCuspidalBaseChange₃ φ0 φ0') :
    ∃ h : 𝓕.A, 𝓕.x0 h ≠ 0 ∧ ∀ χ x Fs, 𝓕.Appr χ x Fs → x (algebraMap 𝓕.A 𝓕.TT h) ≠ 0 →
      ∀ᶠ n in NatHyperfilter₂, ∃ φ' : RamanujanSelberg.G K' D.N → ℂ, IsCuspidalBaseChange₃ (Fs n) φ' := by
  have := tcD D
  obtain ⟨H, C, hC, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  subst hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hPL, -⟩ := (hFk B D c H C 𝓕.can h0).2 φ0 𝓕
  have hfin : {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (↑D.S0) w}.Finite :=
    (ArtinGaloisProofs.F8E_7a.in_finite (D := D) 0).subset fun w hw => by
      obtain ⟨v, hv, hov⟩ := hw
      exact ⟨v, Or.inl hv, hov⟩
  obtain ⟨l, hl1, hl2⟩ := (hTow B D.K K' D.N B.fp.out.pos hR φ0 φ0' hBC).2.2.2 _ hfin
  let Hc : RamanujanSelberg.Pl D.K → ℕ → 𝓕.A := fun w i => (𝓕.H fun _ => w).coeff i
  let g : RamanujanSelberg.Pl D.K × MvPolynomial ℕ ℤ → 𝓕.A := fun e => MvPolynomial.aeval (Hc e.1) e.2
  have hx0 : ∀ e ∈ l, 𝓕.x0 (g e) ≠ 0 := by
    intro e he
    obtain ⟨he1, a, ha, hne⟩ := hl1 e he
    have hH := h_at_x0 𝓕 e.1 he1 ha
    rw [map_aeval_int]
    rwa [show (fun i => 𝓕.x0 (Hc e.1 i)) = fun i => (hp B a).coeff i from funext fun i => by
      rw [← hH, coeff_map]]
  refine ⟨(l.map g).prod, ?_, ?_⟩
  · rw [map_list_prod, List.map_map]
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨e, he, h⟩ := List.mem_map.1 h0
    exact hx0 e he h
  · intro χ x Fs hA hx
    have hx' : ∀ e ∈ l, x (algebraMap 𝓕.A 𝓕.TT (g e)) ≠ 0 := by
      intro e he h
      apply hx
      rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
      exact List.prod_eq_zero (List.mem_map.2 ⟨e, he, h⟩)
    have hP : ∀ e ∈ {e | e ∈ l}, ∀ᶠ n in NatHyperfilter₂, ∃ a, SatAt e.1 (Fs n) a ∧
        MvPolynomial.aeval (fun i => (hp B a).coeff i) e.2 ≠ 0 := by
      intro e he
      obtain ⟨he1, -⟩ := hl1 e he
      obtain ⟨a, ha, hlim⟩ := hPL χ x Fs (fun _ => e.1) hA (off_of e.1 he1)
      have hT : Tendsto (fun n => MvPolynomial.aeval (fun i => (hp B (a n)).coeff i) e.2) NatHyperfilter₂
          (𝓝 (MvPolynomial.aeval (fun i => ((𝓕.FamilyHeckePolynomial fun _ => e.1).map x).coeff i) e.2)) :=
        ((continuous_aeval_int e.2).tendsto _).comp (tendsto_pi_nhds.2 hlim)
      have hne : MvPolynomial.aeval (fun i => ((𝓕.FamilyHeckePolynomial fun _ => e.1).map x).coeff i) e.2 ≠ 0 := by
        have := hx' e he
        rw [map_aeval_int, map_aeval_int] at this
        rwa [show (fun i => ((𝓕.FamilyHeckePolynomial fun _ => e.1).map x).coeff i) = fun i => x (algebraMap 𝓕.A 𝓕.TT (Hc e.1 i)) from
          funext fun i => by simp [FamilyThroughAnchor.FamilyHeckePolynomial, Cmp.H, FamilyThroughAnchor.πT, Hc, coeff_map]]
      filter_upwards [ha, hT.eventually_ne hne] with n h1 h2
      exact ⟨a n, h1, h2⟩
    have hall := (Filter.eventually_all_finite (l.finite_toSet)).2 hP
    obtain ⟨-, ⟨f, hf, -⟩, -⟩ := hA
    filter_upwards [hall, hf] with n hn hfn
    exact hl2 (Fs n) ⟨hfn.1.1, sph_of_form hfn.1⟩ fun e he => hn e he

end ArtinGaloisProofs.F9_one
