import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CyclicBaseChange₃
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem sigma_ne (C : CycExt k k' d s σ η) (hd : d.Prime) : σ ≠ RingEquiv.refl k' := by
  intro e
  obtain ⟨ξ, h1, h2⟩ := C.hom
  have hs : s ∈ Gal k' := by
    show s ∈ (k' : IntermediateField ℚ Qb).fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro a ha
    have := C.res ⟨a, ha⟩
    rw [e] at this
    exact this.symm
  have := (h1 ⟨s, C.mem⟩).2 hs
  rw [h2] at this
  have h3 : ((1 : ZMod d) : ZMod d) = 0 := by
    have := congrArg Multiplicative.toAdd this
    simpa using this
  haveI : Fact d.Prime := ⟨hd⟩
  exact one_ne_zero h3

theorem completionEquiv_ne_refl {σ : k' ≃+* k'} (hσ : σ ≠ RingEquiv.refl k') {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k' w).K ≃+* (ptV k' w).K}
    (he : IsSplitCompletionIso σ.toRingHom w w e) : e ≠ RingEquiv.refl _ := by
  intro e1
  apply hσ
  ext a
  have h3 : σ a = a := by
    have := he.2 a
    rw [e1] at this
    simp only [RingEquiv.toRingHom_refl, RingHom.id_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at this
    exact ((algebraMap k' _).injective this).symm
  rw [h3]; rfl

variable {x : Pt}
theorem type_ex {e : x.K ≃+* x.K} (he : e ≠ RingEquiv.refl _) (hT : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e) {N : ℕ} (hN : 0 < N) {t0 : Cl x}
    (hc : Cu t0) (hd : dm t0 = N) : ∃ t, Cu t ∧ dm t = N ∧ cc (pull e.toRingHom t) ≠ cc t := by
  by_cases h : cc (pull e.toRingHom t0) = cc t0
  · obtain ⟨χ, hχ, hne⟩ := exists_chr_pow e he hN
    refine ⟨tw χ t0, hc.tw hχ, by rw [rank_class_twist hχ, hd], fun e2 => hne ?_⟩
    have p0 : 0 < dm t0 := hc.pos
    have p1 : 0 < dm (tw χ t0) := by rw [rank_class_twist hχ]; exact p0
    rw [cc_pull hT p1, cc_tw hχ p0, hd] at e2
    have e3 : cU e (χ ^ N * cc t0) = (χ.comp (Units.map e.toMonoidHom)) ^ N * cU e (cc t0) := by
      ext u; simp [cU]
    rw [e3, ← cc_pull hT p0, h] at e2
    exact mul_right_cancel e2
  · exact ⟨t0, hc, hd, h⟩

theorem supp_pull_ne {e : x.K ≃+* x.K} (hT : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e) {t : Cl x} (hc : Cu t) (ht : cc (pull e.toRingHom t) ≠ cc t)
    (z : ℂ) : supp (pull e.toRingHom (tw (nu x z) t)) ≠ {tw (nu x z) t} := by
  intro h
  have p0 : 0 < dm t := hc.pos
  have p1 : 0 < dm (tw (nu x z) t) := by rw [rank_class_twist (nu_cont z)]; exact p0
  have p2 : 0 < dm (pull e.toRingHom (tw (nu x z) t)) := by rw [rank_pull_class hT]; exact p1
  have := multisetCentralChar_support p2
  rw [h] at this
  simp only [ccM, Multiset.map_singleton, Multiset.prod_singleton] at this
  rw [cc_pull hT p1, cc_tw (nu_cont z) p0] at this
  have e3 : cU e (nu x z ^ dm t * cc t) = (cU e (nu x z)) ^ dm t * cU e (cc t) := by ext u; simp [cU]
  rw [e3, nu_pull hT, ← cc_pull hT p0] at this
  exact ht (mul_left_cancel this.symm)
end CyclicBaseChange₃
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CyclicBaseChange₃
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem bind_single {α β : Type*} {A : Multiset α} {f : α → Multiset β} {b : β} (h : A.bind f = {b})
    (hf : ∀ a ∈ A, f a ≠ 0) : ∃ a, A = {a} := by
  have hA : A ≠ 0 := by rintro rfl; simp at h
  have h1 : A.card ≤ 1 := by
    calc A.card = (A.map fun _ => (1 : ℕ)).sum := by simp
      _ ≤ (A.map (Multiset.card ∘ f)).sum := Multiset.sum_map_le_sum_map _ _ fun a ha =>
          Multiset.card_pos.2 (hf a ha)
      _ = (A.bind f).card := (Multiset.card_bind _ _).symm
      _ = 1 := by rw [h]; rfl
  have h0 : A.card ≠ 0 := fun e => hA (Multiset.card_eq_zero.1 e)
  exact Multiset.card_eq_one.1 (by omega)

theorem isobaricSupport_singleton₄ (π : CF k) (v : AutomorphicTensorProduct.Pl k) : isobaricSupport {π} v = supp (localComponentClass π.f v) := by simp [isobaricSupport]

theorem supp_ne_zero {x : Pt} {a : Cl x} (h : 0 < dm a) : supp a ≠ 0 := by
  intro e
  have := rk_supp h
  rw [e] at this
  simp [rk] at this; omega

theorem induction_eq_singleton_of_supercuspidal_moved (hL : WeakLiftNonSplitProperties) (C : CycExt k k' d s σ η) (hd : d.Prime) {u : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    (hw : ov C.le u = {w}) (τ : CF k') (A : Isob k) (hτ : τ.f.Unitary) (hA : AutomorphicTensorProduct.Unit A) (hW : IsWeakAutomorphicInduction C.le {τ} A)
    (hc : Cu (localComponentClass τ.f w)) (hne : supp (localComponentClass (τ.f.cj σ) w) ≠ {localComponentClass τ.f w}) (hG : ∀ π ∈ A, 0 < dm (localComponentClass π.f u)) :
    ∃ Sg, A = {Sg} := by
  have hU : AutomorphicTensorProduct.Unit ({τ} : Isob k') := fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact hτ
  have h1 : isobaricSupport {τ} w = {localComponentClass τ.f w} := by rw [isobaricSupport_singleton₄, hc.supp]
  have h2 : isobaricSupport (cjI σ {τ}) w ≠ {localComponentClass τ.f w} := by
    simp only [cjI, Multiset.map_singleton]
    rw [isobaricSupport_singleton₄]; exact hne
  obtain ⟨a, ha, -⟩ := (hL k k' d s σ η C hd u w hw).2 {τ} A hU hA hW |>.2.2.2 _ h1 h2
  exact bind_single ha fun π hπ => supp_ne_zero (hG π hπ)

theorem le_rank_of_mem_localSupport [IsCMField k] [IsCMField k'] (hB : LocalBaseChangeOfSupports) (hu : IsUnramifiedCMField k) (hu' : IsUnramifiedCMField k') (C : CycExt k k' d s σ η)
    (hd : d.Prime) {u : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le u = {w}) (A : Isob k) (A' : Isob k')
    (hA : AutomorphicTensorProduct.Unit A) (hA' : AutomorphicTensorProduct.Unit A') (hW : WBC C.le A A') {N : ℕ} (h' : ∀ b ∈ isobaricSupport A' w, N ≤ dm b)
    (hc : ∀ a ∈ isobaricSupport A u, Cu a) : ∀ a ∈ isobaricSupport A u, N ≤ dm a := by
  obtain ⟨B, hB1, hB2, -⟩ := hB k k' d s σ η C hd hu hu' u w hw
  have e := hB1 A A' hA hA' hW
  intro a ha
  obtain ⟨-, hr, -⟩ := hB2 a (hc a ha)
  have hp : 0 < dm a := (hc a ha).pos
  have hne : B a ≠ 0 := by
    intro e0; rw [e0] at hr; simp [rk] at hr; omega
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne
  have hbA : b ∈ isobaricSupport A' w := by rw [e]; exact Multiset.mem_bind.2 ⟨a, ha, hb⟩
  calc N ≤ dm b := h' b hbA
    _ ≤ rk (B a) := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem dm hb)
    _ = dm a := hr

theorem induction_support_unramified_twist (hL : WeakLiftNonSplitProperties) (C : CycExt k k' d s σ η) (hd : d.Prime) {u : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    (hw : ov C.le u = {w}) (τ τ' : CF k') (A A' : Isob k) (hτ : τ.f.Unitary) (hτ' : τ'.f.Unitary) (hA : AutomorphicTensorProduct.Unit A)
    (hA' : AutomorphicTensorProduct.Unit A') (hW : IsWeakAutomorphicInduction C.le {τ} A) (hW' : IsWeakAutomorphicInduction C.le {τ'} A') (z : ℂ)
    (he : localComponentClass τ'.f w = tw (nu _ z) (localComponentClass τ.f w)) (hc : 0 < dm (localComponentClass τ.f w)) :
    isobaricSupport A' u = (isobaricSupport A u).map (tw (nu _ z)) := by
  have hU : ∀ τ : CF k', τ.f.Unitary → AutomorphicTensorProduct.Unit ({τ} : Isob k') := fun τ hτ π hπ => by
    rw [Multiset.mem_singleton.1 hπ]; exact hτ
  have hwu : und C.le w = u := mem_placesOver₆.1 (by rw [hw]; exact Finset.mem_singleton_self w)
  refine ((hL k k' d s σ η C hd u w hw).2 {τ} A (hU τ hτ) hA hW).2.2.1 {τ'} A' (nu _ z) (hU τ' hτ') hA' (nu_cont z) hW' ?_
  rw [isobaricSupport_singleton₄, isobaricSupport_singleton₄, he, characterCompNorm_nu hwu, supp_tw (nu_cont z) hc]
end CyclicBaseChange₃
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CyclicBaseChange₃
variable {k k' : Fld} [NumberField k] [NumberField k']

def Zs (a : CF k) (u : AutomorphicTensorProduct.Pl k) : Multiset ℂ := Classical.epsilon fun Z : Multiset ℂ =>
  sat (a.f.loc u) = Z.map (fun z => (SymplecticTransfer.qv u : ℂ) ^ (-z)) ∧ supp (localComponentClass a.f u) = Z.map fun z => ch (nu _ z)

theorem formUnramifiedExponents_spec (hG : Glob) (a : CF k) (u : AutomorphicTensorProduct.Pl k) (hs : (a.f.loc u).Sph) :
    sat (a.f.loc u) = (Zs a u).map (fun z => (SymplecticTransfer.qv u : ℂ) ^ (-z)) ∧ supp (localComponentClass a.f u) = (Zs a u).map fun z => ch (nu _ z) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hG k a.rk a.f u a.2
  exact Classical.epsilon_spec (h hs).2

def BaseChangeLocalDatum (h : k ≤ k') (a : CF k) (w : AutomorphicTensorProduct.Pl k') : Multiset (Cl (ptV k' w)) :=
  if (a.f.loc (und h w)).Sph then (Zs a (und h w)).map (fun z => ch (nu _ z))
  else if hh : ∃ e, IsSplitCompletionIso (incl h) (und h w) w e then {pull hh.choose.symm.toRingHom (localComponentClass a.f (und h w))}
  else Multiset.replicate a.rk (ch 1)

theorem norm_lt_of {q : ℝ} (hq : 1 < q) {z : ℂ} (h1 : ‖(q : ℂ) ^ (-z)‖ ^ 2 < q) (h2 : ‖((q : ℂ) ^ (-z))⁻¹‖ ^ 2 < q) :
    |z.re| < 1 / 2 := by
  have hq0 : (0 : ℝ) < q := by linarith
  have e1 : ‖(q : ℂ) ^ (-z)‖ = q ^ (-z.re) := by rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp
  have e2 : ‖((q : ℂ) ^ (-z))⁻¹‖ = q ^ (z.re) := by rw [norm_inv, e1, ← Real.rpow_neg hq0.le, neg_neg]
  have sq : ∀ t : ℝ, (q ^ t) ^ 2 = q ^ (t * 2) := fun t => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  rw [e1, sq] at h1; rw [e2, sq] at h2
  have a1 := (Real.rpow_lt_rpow_left_iff hq).1 (h1.trans_eq (Real.rpow_one q).symm)
  have a2 := (Real.rpow_lt_rpow_left_iff hq).1 (h2.trans_eq (Real.rpow_one q).symm)
  rw [abs_lt]; constructor <;> linarith

theorem abs_re_formUnramifiedExponents_lt_half (hG : Glob) (hE : LocalExponentBounds) (a : CF k) (ha : a.f.Unitary) (u : AutomorphicTensorProduct.Pl k) (hs : (a.f.loc u).Sph) :
    ∀ z ∈ Zs a u, |z.re| < 1 / 2 := by
  intro z hz
  have hb := ((hE k a.rk a.f u a.2 ha).1 hs).1
  have hq : (1 : ℝ) < SymplecticTransfer.qv u := SymplecticTransfer.one_lt_residueCard₇ u
  refine norm_lt_of hq (hb _ ?_).1 (hb _ ?_).2
  all_goals rw [(formUnramifiedExponents_spec hG a u hs).1]; exact Multiset.mem_map_of_mem _ hz

theorem baseChangeLocalDatum_eventually_unramified (hG : Glob) (hE : LocalExponentBounds) (h : k ≤ k') (a : CF k) (ha : a.f.Unitary) :
    ∃ b : ℝ, ∀ᶠ w in cofinite, ∀ c ∈ BaseChangeLocalDatum h a w, ∃ z : ℂ, |z.re| ≤ b ∧ c = ch (nu _ z) := by
  refine ⟨1, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hev⟩ := hG k a.rk a.f (Classical.arbitrary _) a.2
  filter_upwards [eventually_placeUnder (h := h) hev] with w hw c hc
  rw [BaseChangeLocalDatum, if_pos hw] at hc
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hc
  exact ⟨z, (abs_re_formUnramifiedExponents_lt_half hG hE a ha _ hw z hz).le.trans (by norm_num), rfl⟩
theorem psi_pull_eq {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K}
    (hs : IsSplitCompletionIso (incl h) v w e) : AutomorphicRepresentationsGL.Ld.pψ e.symm (ψv v) = ψv w := by
  ext y
  show ((ψv v (e.symm y) : Circle) : ℂ) = ψv w y
  rw [← addChar_isSplitCompletionIso_incl hs (e.symm y), e.apply_symm_apply]

theorem rank_map_unramifiedChar {x : Pt} (Z : Multiset ℂ) : rk (Z.map fun z => ch (nu x z)) = Z.card := by
  simp only [rk, Multiset.map_map, Function.comp_def, dim_charClass (nu_cont _)]
  simp

variable {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem baseChangeLocalDatum_generic_and_rank (hG : Glob) (P : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) (a : CF k) (w : AutomorphicTensorProduct.Pl k')
    (hw : (a.f.loc (und C.le w)).Sph ∨ SplitIn C.le (und C.le w)) :
    (∀ c ∈ BaseChangeLocalDatum C.le a w, 0 < dm c ∧ IsGenericClass (ψv w) c) ∧ rk (BaseChangeLocalDatum C.le a w) = a.rk := by
  obtain ⟨-, -, -, hdm, hgp, -⟩ := hG k a.rk a.f (und C.le w) a.2
  by_cases hs : (a.f.loc (und C.le w)).Sph
  · rw [BaseChangeLocalDatum, if_pos hs]
    refine ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hc
      exact ⟨by rw [dim_charClass (nu_cont z)]; exact one_pos, LocalHarmonicAnalysis.LinkedSegments.Cu.gp (WeilDeligneTheory.F.psi_good _) (cuspidal_charClass (nu_cont z))⟩
    · rw [rank_map_unramifiedChar, ← rank_map_unramifiedChar (x := ptV k (und C.le w)), ← (formUnramifiedExponents_spec hG a _ hs).2, rk_supp (by rw [hdm]; exact a.2), hdm]
  · have hsp : SplitIn C.le (und C.le w) := hw.resolve_left hs
    have hh : ∃ e, IsSplitCompletionIso (incl C.le) (und C.le w) w e := exists_isSplitCompletionIso_of_splitIn P C hd rfl hsp
    rw [BaseChangeLocalDatum, if_neg hs, dif_pos hh]
    have hT := (splE_incl hh.choose_spec (fd_split P C hd rfl hsp)).symm
    have p0 : 0 < dm (localComponentClass a.f (und C.le w)) := by rw [hdm]; exact a.2
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [Multiset.mem_singleton.1 hc]
      refine ⟨by rw [rank_pull_class hT]; exact p0, ?_⟩
      have := generic_pull_class hT hgp
      rwa [psi_pull_eq hh.choose_spec] at this
    · simp only [rk, Multiset.map_singleton, Multiset.sum_singleton]
      exact (rank_pull_class hT _).trans hdm
end CyclicBaseChange₃
end BaseChangeAndInduction
end
end
