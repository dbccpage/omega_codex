import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.SumOfExponents
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.TateFactorOrders
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.TensorPowers
section
open NumberField Filter Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.ExponentSumReal
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl ArchimedeanWhittakerTheory.TemperednessPoleOrders
variable {k : Fld} [NumberField k] [IsCMField k]
theorem co_of {χ : Hecke k} {e : RP k → ℕ} {u : RP k → ℂ} {l : CP k → ℤ} {z : CP k → ℂ} (h : ArchimedeanWhittakerTheory.HasHeckeInfinityType χ e u l z) (w : CP k) (y : ℂˣ) :
    (χ.co w y : ℂ) = chC (l w) (z w) y := by
  have := empty_case (k := k)
  refine (h _).trans ?_
  rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.prod_eq_single w (fun w' _ ne => ?_) (by simp)]
  · simp
  · simp [Pi.mulSingle_eq_of_ne ne, chC]
theorem exists_unitary_character_prescribed_type (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (w : CP k) (l : ℤ) (t : ℝ) (F : CP k → Finset ℝ) : ∃ χ : Hecke k, UH χ ∧
    (∀ y : ℂˣ, (χ.co w y : ℂ) = chC l (t * Complex.I) y) ∧
    ∀ w', w' ≠ w → ∃ r : ℝ, r ∉ F w' ∧ ∀ y : ℂˣ, (χ.co w' y : ℂ) = chC 0 (r * Complex.I) y := by
  have := empty_case (k := k)
  let G : Set ((RP k → ℝ) × (CP k → ℝ)) := ⋂ w', {p | w' ≠ w → p.2 w' + (t - p.2 w) ∉ (F w' : Set ℝ)}
  have oG : IsOpen G := isOpen_iInter_of_finite fun w' => by
    by_cases e : w' = w
    · simp [e]
    · simp only [ne_eq, e, not_false_eq_true, forall_true_left]
      exact ((F w').finite_toSet.isClosed.isOpen_compl).preimage (by fun_prop)
  have nG : G.Nonempty := by
    choose x hx using fun w' => Infinite.exists_notMem_finset (F w')
    refine ⟨(0, Function.update (fun w' => x w' - t) w 0), Set.mem_iInter.2 fun w' ne => ?_⟩
    simp only [Function.update_self, Function.update_of_ne ne]
    simpa using hx w'
  obtain ⟨r, ⟨χ, u, h⟩, hG⟩ := (hd k 0 (Pi.single w l)).exists_mem_open oG nG
  have co : ∀ w' (y : ℂˣ), ((χ.mul (Hecke.abs k ((t - r.2 w : ℝ) * Complex.I))).co w' y : ℂ) =
      chC ((Pi.single w l : CP k → ℤ) w') ((r.2 w' + (t - r.2 w) : ℝ) * Complex.I) y := fun w' y => by
    have e1 := co_of h w' y
    have e2 : ((Hecke.abs k ((t - r.2 w : ℝ) * Complex.I)).co w' y : ℂ) = chC 0 ((t - r.2 w : ℝ) * Complex.I) y := by
      rw [← hecke_det_complexInclusion]
      refine (abs_det_complexPlace_cpow w' _ (GeneralLinearGroup.scalar (Fin 1) y)).trans ?_
      simp
    refine Eq.trans (b := (χ.co w' y : ℂ) * ((Hecke.abs k ((t - r.2 w : ℝ) * Complex.I)).co w' y : ℂ)) rfl ?_
    rw [e1, e2, Loc.chC_mul _ _ _ _ y.ne_zero, add_zero]
    congr 1; push_cast; ring
  refine ⟨χ.mul (Hecke.abs k ((t - r.2 w : ℝ) * Complex.I)), fun a => ?_, fun y => ?_, fun w' ne => ⟨r.2 w' + (t - r.2 w), ?_, fun y => ?_⟩⟩
  · show ‖(χ.χ a : ℂ) * (abI a : ℂ) ^ (((t - r.2 w : ℝ) : ℂ) * Complex.I)‖ = 1
    rw [norm_mul, u a, Complex.norm_cpow_eq_rpow_re_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ a)]
    simp
  · rw [co w y, Pi.single_eq_same]
    congr 2; push_cast; ring
  · exact Set.mem_iInter.1 hG w' ne
  · rw [co w' y, Pi.single_eq_of_ne ne]
end CyclicBaseChange.ExponentSumReal
end
end
section
open NumberField Filter Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.ExponentSumReal
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl ArchimedeanWhittakerTheory.TemperednessPoleOrders
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open CyclicBaseChange.TwistShiftChains (bn IsUnitaryPartTensor tensor_sum_spherical_satake_key)
variable {k : Fld} [NumberField k] [IsCMField k]
theorem TG_cv_holds (C : Core) (Bk : Base k) : HasTensorProductsForInvolution (cv : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) := ⟨conjPlace_conjPlace₂, fun X Z uX uZ => finalT1 C k X Z Bk uX uZ⟩
theorem wTen_bn (I : In) {Bf} (hB : IsUnitaryPartTensor (cv : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) Bf) (X Z : Isob k) : IsWeakTensorProduct₂ X Z (bn Bf X Z) := by
  filter_upwards [sph_ev I X, sph_ev I Z, eventually_cofinite_comp_conj_place (sph_ev I X), eventually_cofinite_comp_conj_place (sph_ev I Z)] with v a b c d
  exact (tensor_sum_spherical_satake_key I hB a b c d).2
theorem mem_bn_of_mem_bn_singleton {Bf : CF k → CF k → Isob k} {X Z : Isob k} {x z : CF k} (mx : x ∈ X) (mz : z ∈ Z) {σ : CF k}
    (m : σ ∈ bn Bf {x} {z}) : σ ∈ bn Bf X Z := by
  obtain ⟨a, ma, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨b, mb, m⟩ := Multiset.mem_bind.1 m
  rw [Multiset.mem_singleton.1 ma, Multiset.mem_singleton.1 mb] at m
  exact Multiset.mem_bind.2 ⟨x, mx, Multiset.mem_bind.2 ⟨z, mz, m⟩⟩
theorem zero_mem_complexParameter_of_embedding {n : ℕ} (π : Cusp k (Fin n)) (φ : k →+* ℂ) {z : ℂ} (m : ((0 : ℤ), z) ∈ π.parameterAtEmbedding φ) :
    ((0 : ℤ), z) ∈ π.parC (BaseChangeAndInduction.Ar.wOf φ) := by
  rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ π φ (BaseChangeAndInduction.Ar.wOf φ) rfl] at m
  split_ifs at m
  · exact m
  · obtain ⟨b, mb, e⟩ := Multiset.mem_map.1 m
    have : b = (0, z) := Prod.ext (by simpa using congrArg Prod.fst e) (by simpa using congrArg Prod.snd e)
    exact this ▸ mb
theorem exists_complexParameter_snd_eq {n : ℕ} (π : Cusp k (Fin n)) (φ : k →+* ℂ) {c : ℤ × ℂ} (m : c ∈ π.parameterAtEmbedding φ) :
    ∃ d ∈ π.parC (BaseChangeAndInduction.Ar.wOf φ), d.2 = c.2 := by
  rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ π φ (BaseChangeAndInduction.Ar.wOf φ) rfl] at m
  split_ifs at m
  · exact ⟨c, m, rfl⟩
  · obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 m
    exact ⟨b, mb, rfl⟩
theorem step (C : Core) (s : ComplexExponentsAddSplit) (Bk : Base k) {p q : CF k} {X : Isob k} {w : CP k} {ν t : ℝ} (up : p.f.Unitary) (uq : q.f.Unitary)
    (W : IsWeakTensorProduct₂ {p} {q} X) (hν : 0 ≤ ν) (ht : 0 ≤ t) (mp : ((0 : ℤ), (-ν : ℂ)) ∈ p.f.parC w) (mq : ((0 : ℤ), (-t : ℂ)) ∈ q.f.parC w) :
    ∃ σ ∈ X, ∃ w', ∃ c ∈ σ.f.parC w', c.2.im = 0 ∧ c.2.re ≤ -(ν + t) := by
  have I := C.gl
  have fn : {v | ¬ SphI {p, q} v}.Finite := sph_ev I {p, q}
  have gk : GalOver k k := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨k₁, _, _, s', σ', ξ, D, ok, -, hB, -⟩ := fl.quad k k fn.toFinset ∅ Bk.1 inferInstance gk
  have T0 : Tower ∅ k k₁ := Tower.step k k k₁ 2 s' σ' ξ D (Tower.refl k) Nat.prime_two ok.1 fun v =>
    (ok.2 v).elim Or.inl fun u => Or.inr (Or.inr ⟨u, Set.disjoint_empty _⟩)
  have B₁ : Base k₁ := (fl.tower _ k k₁ T0).2.2.2.2 Bk
  have up1 := unit_one.2 up
  have uq1 := unit_one.2 uq
  obtain ⟨A, uA, WA, -⟩ := I.bc k k₁ 2 s' σ' ξ D Nat.prime_two Bk.1 ok.1 {p} up1
  obtain ⟨A', uA', WA', -⟩ := I.bc k k₁ 2 s' σ' ξ D Nat.prime_two Bk.1 ok.1 {q} uq1
  have ex : ∀ σ : CF k, ∃ Y : Isob k₁, Unit Y ∧ WBC D.le {U σ} Y := fun σ => by
    obtain ⟨Y, a, b, -⟩ := I.bc k k₁ 2 s' σ' ξ D Nat.prime_two Bk.1 ok.1 {U σ} (unit_one.2 (unitaryNormalisation_unitary σ))
    exact ⟨Y, a, b⟩
  choose Lf uL wL using ex
  let L : Isob k₁ := X.bind fun σ => twA (yy σ) (Lf σ)
  have wX : WBC D.le X L := by
    have H : ∀ σ ∈ X.toFinset, ∀ᶠ v in cofinite, satI (twA (yy σ) (Lf σ)) v = (satI {σ} (und D.le v)).map (· ^ fd D.le v) := fun σ _ => by
      have := isobaricSatake_absTwist_of_isWeakBaseChange I D.le (U σ) (yy σ) (wL σ)
      rwa [absTwist_unitaryPart] at this
    filter_upwards [(Filter.eventually_all_finset _).2 H] with v hv
    rw [isobaricSatake_bind, satI, Multiset.map_bind]
    refine Multiset.bind_congr fun σ m => ?_
    have := hv σ (Multiset.mem_toFinset.2 m)
    rwa [isobaric_satake_singleton] at this
  have wT : IsWeakTensorProduct₂ A A' L := wten_of_weak_base_change D.le W WA WA' wX
  obtain ⟨Bf, hBf⟩ := CyclicBaseChange.TwistShiftChains.pair (TG_cv_holds C B₁)
  have eL : bn Bf A A' = L := strongMultiplicityOneNonunitary_holds I k₁ _ _ (by
    filter_upwards [wTen_bn I hBf A A', wT] with v a b
    rw [a, b])
  obtain ⟨φ, hφ⟩ := ex_emb D.le w.1.embedding
  have E := I.arch.2 k k₁ 2 s' σ' ξ D Nat.prime_two ‹_› {p} A up1 uA WA φ
  have E' := I.arch.2 k k₁ 2 s' σ' ξ D Nat.prime_two ‹_› {q} A' uq1 uA' WA' φ
  rw [hφ, embeddingParameter_eq_bind_complexParameter, Multiset.singleton_bind] at E E'
  rw [← E] at mp
  rw [← E'] at mq
  obtain ⟨x, mx, hx⟩ := Multiset.mem_bind.1 mp
  obtain ⟨y, my, hy⟩ := Multiset.mem_bind.1 mq
  have loc := ((I.locS k k₁ 2 s' σ' ξ D Nat.prime_two Bk.1 ok.1 {p} A up1 uA).2 WA).2
  have loc' := ((I.locS k k₁ 2 s' σ' ξ D Nat.prime_two Bk.1 ok.1 {q} A' uq1 uA').2 WA').2
  obtain ⟨σ₁, m₁, w', c, mc, ci, cr⟩ := s k₁ B₁ x y (bn Bf {x} {y}) (BaseChangeAndInduction.Ar.wOf φ) ν t (uA x mx) (uA' y my) (wTen_bn I hBf _ _) (fun v => by
      by_cases m : SphI {p, q} (und D.le v)
      · refine .inr (sph_pair.2 ⟨isobaric_spherical_singleton_iff.2 (((loc v).1 (sph_pair.1 m).1).1 x mx), isobaric_spherical_singleton_iff.2 (((loc' v).1 (sph_pair.1 m).2).1 y my)⟩)
      · exact .inl ((hB _ (fn.mem_toFinset.2 m)).2 v rfl)) hν ht (zero_mem_complexParameter_of_embedding _ _ hx) (zero_mem_complexParameter_of_embedding _ _ hy)
  have mL : σ₁ ∈ L := eL ▸ mem_bn_of_mem_bn_singleton mx my m₁
  obtain ⟨σ, mσ, m₂⟩ := Multiset.mem_bind.1 mL
  obtain ⟨ξ', mξ, rfl⟩ := Multiset.mem_map.1 m₂
  have mc' : c ∈ (ξ'.f.twAbs (yy σ : ℂ)).parC w' := mc
  rw [CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalHarmonicAnalysis.locAll.2.1] at mc'
  obtain ⟨c0, m0, rfl⟩ := Multiset.mem_map.1 mc'
  have E3 := I.arch.2 k k₁ 2 s' σ' ξ D Nat.prime_two ‹_› {U σ} (Lf σ) (unit_one.2 (unitaryNormalisation_unitary σ)) (uL σ) (wL σ) w'.1.embedding
  rw [embeddingParameter_eq_bind_complexParameter, pE, Multiset.singleton_bind] at E3
  have m3 : c0 ∈ (U σ).f.parameterAtEmbedding (w'.1.embedding.comp (incl D.le)) := E3 ▸ Multiset.mem_bind.2 ⟨ξ', mξ, m0⟩
  obtain ⟨d, md, hd⟩ := exists_complexParameter_snd_eq _ _ m3
  refine ⟨σ, mσ, _, _, shift_mem_complexParameter_of_mem_unitary σ _ md, ?_, ?_⟩
  · simpa [hd] using ci
  · simpa [hd] using cr
end CyclicBaseChange.ExponentSumReal
end
end
section
open NumberField Filter Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl ArchimedeanWhittakerTheory.TemperednessPoleOrders ExponentSumReal
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
theorem complexExponentsAddSplit_holds (C : AutomorphicTensorProduct.Core) (hs : Sym) (h : Sh) (d : ExponentBelowHalfExists) (z : ZeroForcedByFormalParameter) (m : ZeroMirrorImage) (nv : NonvanishingEvenCM) : ComplexExponentsAddSplit :=
  ExponentSumReal.sumI0_of_zero_mirror_nonvanishing C hs h d z m nv
theorem complexExponentsAdd_of_split (C : AutomorphicTensorProduct.Core) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (s : ComplexExponentsAddSplit) : ComplexExponentsAdd := by
  intro k _ _ Bk π ρ B w uπ uρ W a ma b mb ha hb
  have I := C.gl
  obtain ⟨χ₂, u₂, h₂⟩ := ex_chi hd w (-b.1) (-b.2.im)
  let F : CP k → Finset ℝ := fun w' => ((B.bind fun σ => (σ.f.tw χ₂).parC w').map fun c => -c.2.im).toFinset
  obtain ⟨χ₁, u₁, h₁, h₁'⟩ := exists_unitary_character_prescribed_type hd w (-a.1) (-a.2.im) F
  have W' : IsWeakTensorProduct₂ {cf (π.f.tw χ₁) π.2} {cf (ρ.f.tw χ₂) ρ.2} (twI χ₁ (twI χ₂ B)) := by
    filter_upwards [W, AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I χ₁ {π}, AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I χ₂ {ρ}, AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I χ₁ (twI χ₂ B), AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I χ₂ B]
      with v e0 e1 e2 e3 e4
    have t1 : twI χ₁ {π} = {cf (π.f.tw χ₁) π.2} := rfl
    have t2 : twI χ₂ {ρ} = {cf (ρ.f.tw χ₂) ρ.2} := rfl
    rw [t1] at e1
    rw [t2] at e2
    rw [e3, e4, e0, e1, e2, CMBaseChange.tens_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp]; ring
  have m1 : ((0 : ℤ), ((-(-a.2.re : ℝ) : ℝ) : ℂ)) ∈ (cf (π.f.tw χ₁) π.2).f.parC w := by
    show _ ∈ (π.f.tw χ₁).parC w
    rw [complexParameter_twist π.f χ₁ w _ _ h₁]
    exact Multiset.mem_map.2 ⟨a, ma, Prod.ext (by simp) (Complex.ext (by simp) (by simp))⟩
  have m2 : ((0 : ℤ), ((-(-b.2.re : ℝ) : ℝ) : ℂ)) ∈ (cf (ρ.f.tw χ₂) ρ.2).f.parC w := by
    show _ ∈ (ρ.f.tw χ₂).parC w
    rw [complexParameter_twist ρ.f χ₂ w _ _ h₂]
    exact Multiset.mem_map.2 ⟨b, mb, Prod.ext (by simp) (Complex.ext (by simp) (by simp))⟩
  obtain ⟨σ', mσ', w'', e, me, ei, er⟩ := step C s Bk (p := cf (π.f.tw χ₁) π.2) (q := cf (ρ.f.tw χ₂) ρ.2)
    (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ₁ u₁ uπ) (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ₂ u₂ uρ) W' (ν := -a.2.re) (t := -b.2.re) (by linarith) (by linarith)
    (by simpa using m1) (by simpa using m2)
  obtain ⟨σ₂, mσ₂, rfl⟩ := Multiset.mem_map.1 mσ'
  obtain ⟨σ, mσ, rfl⟩ := Multiset.mem_map.1 mσ₂
  have me' : e ∈ ((σ.f.tw χ₂).tw χ₁).parC w'' := me
  by_cases ew : w'' = w
  · subst ew
    rw [complexParameter_twist _ χ₁ w'' _ _ h₁] at me'
    obtain ⟨e1, m1', rfl⟩ := Multiset.mem_map.1 me'
    rw [complexParameter_twist _ χ₂ w'' _ _ h₂] at m1'
    obtain ⟨e0, m0, rfl⟩ := Multiset.mem_map.1 m1'
    refine ⟨σ, mσ, e0, m0, ?_⟩
    simp at er
    linarith
  · obtain ⟨r, hr, hy⟩ := h₁' w'' ew
    rw [complexParameter_twist _ χ₁ w'' _ _ hy] at me'
    obtain ⟨e1, m1', rfl⟩ := Multiset.mem_map.1 me'
    refine (hr ?_).elim
    refine Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨e1, Multiset.mem_bind.2 ⟨σ, mσ, m1'⟩, ?_⟩)
    simp at ei
    linarith
end CyclicBaseChange
end
end
