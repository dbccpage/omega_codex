import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SplitInduction
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LFactorPolynomial
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SplitSatakeParameters
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace AutomorphyLifting.UnramifiedCharacterSupport₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct LocalLanglandsCorrespondence
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {x : Pt}

theorem support_eq_of_sum_map_wc_eq (h : SupercuspidalCorrespondenceExists) (RF' : ReciprocityFamilyProperties) (I : LocalLanglandsCorrespondence.Iso) {S T : Multiset (Cl x)} (hS : AllCuspidal S) (hT : AllCuspidal T)
    (e : (S.map (wc x)).sum = (T.map (wc x)).sum) : S = T := by
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  obtain ⟨f1, -, -⟩ := RF' h x ψ G
  have p : Sp (ReciprocityFamily x) (S, (S.map (wc x)).sum) := Sp.base _ ⟨hS, rfl⟩
  have q : Sp (ReciprocityFamily x) (T, (S.map (wc x)).sum) := Sp.base _ ⟨hT, e⟩
  have a := ((I x ψ _ f1 _ p).2.2 _ p).2
  have b := ((I x ψ _ f1 _ q).2.2 _ q).2
  have c := ((I x ψ _ f1 _ p).2.2 _ q).2
  simp only at a b c
  exact BaseChangeAndInduction.eq_of_classScalarProduct_add_le (by rw [a, b, c]; omega)

theorem wc_ch_nu_eq_ite_nrm (h : SupercuspidalCorrespondenceExists) (RI : SpanMemReciprocityFamily) (RF' : ReciprocityFamilyProperties) (z : ℂ) (g : G) :
    wc x (BaseChangeAndInduction.ch (nu x z)) g = if g ∈ x.W then nrm x.k x.P z g else 0 := by
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  obtain ⟨f1, f2, f3⟩ := RF' h x ψ G
  have ic := (f1.ok _ f1.one).2
  have := (RI h x ψ _ f1 f2 f3 _ (Sp.tw _ _ (BaseChangeAndInduction.nu_cont z) (Sp.base _ f1.one))).2
  simp only [twP, Multiset.map_singleton, Multiset.sum_singleton, twist_charClass] at this ic
  rw [show nu x z * 1 = nu x z from MonoidHom.ext fun _ => mul_one _, gb.mul_chQ_nu_eq_mul_nrm ic] at this
  rw [← this]
  split_ifs with hg
  · simp [chQ, subgroupExtendByZero_of_mem₂ _ hg]
  · simp [chQ, subgroupExtendByZero_of_not_mem _ hg]

theorem unr (h : SupercuspidalCorrespondenceExists) (RI : SpanMemReciprocityFamily) (RF' : ReciprocityFamilyProperties) (I : LocalLanglandsCorrespondence.Iso) {S : Multiset (Cl x)} (hS : AllCuspidal S) {m : ℕ}
    (ρ : x.W →* Mat m ℂ) (t : ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → ρ g = 1) (e : (S.map (wc x)).sum = WeilDeligneTheory.ch ρ) :
    UnrS S := by
  let u := ρ.toHomUnits ⟨_, (weil.phi x).1⟩
  have c : u.val.charpoly = GaloisRepresentationBasics.pol u.val.charpoly.roots :=
    ((IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _))
  have q1 : 1 < x.q := (weil.phi x).2.2.1
  have q0 : (x.q : ℂ) ≠ 0 := by exact_mod_cast (by omega : x.q ≠ 0)
  have l0 : Complex.log x.q ≠ 0 := by
    rw [← Complex.natCast_log]
    exact_mod_cast (Real.log_pos (by exact_mod_cast q1)).ne'
  let f : ℂ → ℂ := fun α => -Complex.log α / Complex.log x.q
  have hf : ∀ α ≠ 0, ∀ d : ℤ, (x.q : ℂ) ^ ((d : ℂ) * f α) = α ^ (-d) := fun α a d => by
    rw [Complex.cpow_def_of_ne_zero q0, show Complex.log x.q * ((d : ℂ) * f α) = ((-d : ℤ) : ℂ) * Complex.log α by
      simp only [f]; push_cast; field_simp, Complex.exp_int_mul, Complex.exp_log a]
  have ne : ∀ α ∈ u.val.charpoly.roots, α ≠ 0 := fun α hα e0 => by
    have := (Matrix.isUnit_iff_isUnit_det _).1 u.isUnit
    rw [Matrix.det_eq_prod_roots_charpoly, Multiset.prod_eq_zero (e0 ▸ hα)] at this
    exact not_isUnit_zero this
  have key : S = u.val.charpoly.roots.map fun α => BaseChangeAndInduction.ch (nu x (f α)) := by
    refine support_eq_of_sum_map_wc_eq h RF' I hS (fun a ha => ?_) (e.trans (funext fun g => ?_))
    · obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 ha
      exact cuspidal_charClass (BaseChangeAndInduction.nu_cont _)
    · have ev : ∀ M : Multiset (G → ℂ), M.sum g = (M.map (· g)).sum := fun M =>
        map_multiset_sum (Pi.evalAddMonoidHom (fun _ => ℂ) g) M
      rw [ev, Multiset.map_map, Multiset.map_map]
      simp only [Function.comp_def, wc_ch_nu_eq_ite_nrm h RI RF']
      by_cases hg : g ∈ x.W
      · rw [WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ hg, GaloisRepresentationBasics.rho_eq ρ t, GaloisRepresentationBasics.tr_zpow c]
        simp only [if_pos hg]
        exact congrArg Multiset.sum (Multiset.map_congr rfl fun α a => (hf α (ne α a) _).symm)
      · simp [WeilDeligneTheory.ch, subgroupExtendByZero_of_not_mem _ hg, hg]
  intro a ha
  rw [key] at ha
  obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 ha
  exact ⟨_, rfl⟩

theorem wI_restrict_tower (S : PolarisedDeformation.da.Sp) (B : CyclicBaseChangeOnSupports) {K K' : Fld} [NumberField K] [NumberField K'] (t : PolarisedDeformation.FieldTower₃ K K') (h : K ≤ K')
    (P : Ideal Zb) (hP : P.IsMaximal) (A' : Isob K') (u' : AutomorphicTensorProduct.Unit A') : ∀ A : Isob K, AutomorphicTensorProduct.Unit A → WBC h A A' →
    ∀ g ∈ WW K' P, wI (PolarisedDeformation.pt K' P hP) A' g = wI (PolarisedDeformation.pt K P hP) A g := by
  refine PolarisedDeformation.da.fieldTower_induction_bottom (Q := fun a _ h => ∀ A : Isob a, AutomorphicTensorProduct.Unit A → WBC h A A' →
    ∀ g ∈ WW K' P, wI (PolarisedDeformation.pt K' P hP) A' g = wI (PolarisedDeformation.pt a P hP) A g) (fun A u b g _ => ?_)
    (fun a a' _ _ _ _ d s σ η C h st v v' t ih A u b g hg => ?_) t h
  · rw [PolarisedDeformation.da.weakBaseChange_unique₃ S u' u b (PolarisedDeformation.da.weakBaseChange_refl _ _)]
  · obtain ⟨A₁, u₁, b₁, -⟩ := S.bc a a' d s σ η C st.2.2.1 v v' A u
    obtain ⟨A₂, u₂, b₂⟩ := PolarisedDeformation.da.exists_weakBaseChange_of_fieldTower S t h A₁ u₁
    obtain rfl := PolarisedDeformation.da.weakBaseChange_unique₃ S u' u₂ b (PolarisedDeformation.da.weakBaseChange_trans S b₁ b₂)
    obtain ⟨-, ⟨E₀, e1, e2, e3⟩, e4⟩ := st.1
    have m : g ∈ (PolarisedDeformation.pt a' P hP).W := by
      have := (weil.sub (PolarisedDeformation.pt a' P hP) (PolarisedDeformation.pt K' P hP) ⟨h, rfl⟩).1
      exact (Subgroup.mem_inf.1 (this.le hg)).1
    rw [ih A₁ u₁ b₂ g hg, (B a a' d s σ η C st.2.2.1 v v' ⟨v, E₀, e1, e2, e4, e3⟩ P hP A A₁ u u₁).1 b₁, restrictConjCharacter_of_mem m]
    simp
end AutomorphyLifting.UnramifiedCharacterSupport₂
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace AutomorphyLifting.UnramifiedCharacterSupport₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct LocalLanglandsCorrespondence
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

def IsCharacterTrivialOnInertiaOver (x : Pt) (θ : G → ℂ) (N : Fld) : Prop := ∃ (m : ℕ) (ρ : x.W →* Mat m ℂ), θ = WeilDeligneTheory.ch ρ ∧
  ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → (g : G) ∈ Gal N → ρ g = 1

theorem conj_mem_and_wI_eq (h : SupercuspidalCorrespondenceExists) (RT : ReciprocityTransport) (x : Pt) {s : G} (hs : s ∈ Gal x.k) (Q : Ideal Zb) (e : Q = s • x.P) hQ ho
    (A : Isob x.k) {g : G} (hg : g ∈ WW x.k Q) :
    s⁻¹ * g * s ∈ x.W ∧ wI ⟨x.k, x.fd, x.v, Q, hQ, ho⟩ A g = wI x A (s⁻¹ * g * s) := by
  subst e
  exact ⟨(weil.conj x s g hs).1.1 hg, by rw [(RT h).2 x s hQ ho A hs, restrictConjCharacter_of_mem hg]⟩
end AutomorphyLifting.UnramifiedCharacterSupport₂

namespace AutomorphyLifting
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct LocalLanglandsCorrespondence UnramifiedCharacterSupport₂
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem T.iwPot (h : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (B : LocalLanglandsCorrespondence.CyclicBaseChangeOnSupports) (RS : LocalLanglandsCorrespondence.RecS) (RF' : LocalLanglandsCorrespondence.ReciprocityFamilyProperties) (RI : LocalLanglandsCorrespondence.SpanMemReciprocityFamily) (RT : LocalLanglandsCorrespondence.ReciprocityTransport) (I : LocalLanglandsCorrespondence.Iso)
    (S : PolarisedDeformation.da.Sp) (hLo : PolarisedDeformation.K.Lo) (hUp : PolarisedDeformation.K.Up) : T.PotentiallyIwahoriLevel := by
  intro n K _ π hn hK u
  have fin : {v : AutomorphicTensorProduct.Pl K | ¬ (π.loc v).Sph}.Finite := by
    obtain ⟨v₀⟩ : Nonempty (AutomorphicTensorProduct.Pl K) := by
      obtain ⟨P, hP⟩ := Ideal.exists_maximal Zb
      exact ⟨(PolarisedDeformation.pt K P hP).v⟩
    exact (S.glob K n π v₀ hn).2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨N, fN, gN, hN⟩ := PolarisedDeformation.kb4.ex_big fin.toFinset (fun v N => IsCharacterTrivialOnInertiaOver (ptV K v) (wI (ptV K v) {cf π hn}) N)
    (fun v N N' l ⟨m, ρ, a, b⟩ => ⟨m, ρ, a, fun g g1 g2 => b g g1 (Gal_anti l g2)⟩) fun v _ => by
      obtain ⟨m, ρ, ⟨N, f, t⟩, e⟩ := bct.exists_ic_wI h RS (ptV K v) {cf π hn}
      obtain ⟨L, l, fL, gL⟩ := PolarisedDeformation.kb.gal_closure N
      exact ⟨L, fL, gL, m, ρ, e, fun g g1 g2 => t g g1 (Gal_anti l g2)⟩
  refine ⟨N, fN, fun K' _ π' t u' bc P hP l => ?_⟩
  by_cases sp : (π.loc (PolarisedDeformation.pt K P hP).v).Sph
  · exact ((hUp n K K' π π' hK t u u' bc).2.2.2.2.2.2 P).2.2.1 ((hLo n K π P hn hK u).2.2.2.2.1 ⟨hP, sp⟩)
  obtain ⟨le, _, b⟩ := bc
  obtain ⟨m, ρ, e, k⟩ := hN _ (fin.mem_toFinset.2 sp)
  obtain ⟨hs, eP⟩ := weil.mv (ptV K (PolarisedDeformation.pt K P hP).v) (PolarisedDeformation.pt K P hP) le_rfl rfl
  generalize mv _ _ = s at hs eP
  have sub : ∀ g ∈ WW K' P, g ∈ WW K P := fun g hg =>
    (Subgroup.mem_inf.1 ((weil.sub (PolarisedDeformation.pt K P hP) (PolarisedDeformation.pt K' P hP) ⟨le, rfl⟩).1.le hg)).1
  have mvv := fun g hg => conj_mem_and_wI_eq h RT (ptV K (PolarisedDeformation.pt K P hP).v) hs P eP hP rfl {cf π hn} (sub g hg)
  let c : (PolarisedDeformation.pt K' P hP).W →* (ptV K (PolarisedDeformation.pt K P hP).v).W :=
    { toFun := fun g => ⟨s⁻¹ * g * s, (mvv g g.2).1⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  have u1 : AutomorphicTensorProduct.Unit {cf π hn} := fun _ m => Multiset.mem_singleton.1 m ▸ u
  have u2 : AutomorphicTensorProduct.Unit {cf π' hn} := fun _ m => Multiset.mem_singleton.1 m ▸ u'
  have U : UnrS (x := PolarisedDeformation.pt K' P hP) (isobaricSupport {cf π' hn} (PolarisedDeformation.pt K' P hP).v) := by
    refine unr h RI RF' I (bct.supercuspidal_supI S.glob _ _) (ρ.comp c) (fun g hg => k _ ?_ ?_)
      ((bct.isobaricChar_eq_sum_map_support h S.glob RS (PolarisedDeformation.pt K' P hP) _).symm.trans (funext fun g => ?_))
    · obtain ⟨g1, g2⟩ := Subgroup.mem_inf.1 hg
      refine Subgroup.mem_inf.2 ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.1 (eP ▸ g1), mul_mem (mul_mem (inv_mem hs) (Gal_anti le g2)) hs⟩
    · obtain ⟨g1, g2⟩ := Subgroup.mem_inf.1 hg
      simpa [c] using gN.2 _ (PolarisedDeformation.kb4.mem_bot s⁻¹) _ (l (Subgroup.mem_inf.2 ⟨Ine_le_Dec _ g1, g2⟩))
    · by_cases hg : g ∈ (PolarisedDeformation.pt K' P hP).W
      · rw [wI_restrict_tower S B t le P hP _ u2 _ u1 b g hg, WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ hg]
        refine (mvv g hg).2.trans ?_
        rw [e, WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ (mvv g hg).1]
        rfl
      · exact (bct.wI_eq_zero_of_notMem h RS (PolarisedDeformation.pt K' P hP) _ hg).trans (subgroupExtendByZero_of_not_mem _ hg).symm
  refine ⟨hP, (S.glob K' n π' _ hn).2.2.2.2.2.2.2.2.2.2.2.1.1 ?_⟩
  simp only [isobaricSupport, Multiset.singleton_bind] at U
  intro a ha
  obtain ⟨z, e⟩ := U a ha
  have q : (PolarisedDeformation.pt K' P hP).q = (ptV K' (PolarisedDeformation.pt K' P hP).v).q :=
    (weil.phi _).2.2.2.trans (weil.phi (ptV K' (PolarisedDeformation.pt K' P hP).v)).2.2.2.symm
  have en : nu (PolarisedDeformation.pt K' P hP) z = nu (ptV K' (PolarisedDeformation.pt K' P hP).v) z := MonoidHom.ext fun b => Units.ext
    (congrArg (fun r : ℕ => (r : ℂ) ^ (-(F.od b : ℂ) * z)) q)
  rw [en] at e
  exact ⟨z, e⟩
end AutomorphyLifting
end
end
