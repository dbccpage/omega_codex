import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Unramified.DistinguishedPureTensor
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.JointMeasurability.BoundedIntegrable
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
namespace ArtinSoluble.X.A12.Per.Vec
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
open ArtinGalois.AutomorphicHeckeAnalysis.Mz (IsVectorOfMember InMod2 WhittakerFactorsOverFinitePlaces IsKFiniteUnramifiedOff)
open ArtinSoluble.X.A12.Norm (above)
open RamanujanSelberg.AdelicModelIsomorphism (e)
variable {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L] {hS : Setting k k' L K} {Sg : Finset (places k).V} {n : ℕ} {Tw : Tower2 k}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i} {π : Form k} {ρ : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1))}
  {E : _root_.CMBaseChange.Emb (maximalRealSubfield k) k}

theorem cen_sat {a} (M : Tens.Model τ ρ g a) : AutomorphicRepresentationsGL.Cen ρ.1 0 ∧ ∀ w (hw : w ∉ Tw.S), ∃ α, AutomorphicRepresentationsGL.HeckeM (ρ.loc w) α ∧ τ.1 ⟨w, hw⟩ = AutomorphicRepresentationsGL.ms α := by
  obtain ⟨f, m⟩ := M.ex
  have l := M.link f m
  obtain ⟨cf, ⟨-, -, -, ra, conjSelfDual₂⟩, -, sat, -⟩ := m
  have s (w) (m : w ∉ Tw.S) := Tens.sat_eq l (sat ⟨w, m⟩)
  refine ⟨?_, fun w m => ?_⟩
  · obtain ⟨π, -, rc, t, -⟩ := AutomorphyLifting.AdequacyTraceCongruence.model _ ra conjSelfDual₂
    rw [RamanujanSelberg.CuspFormDictionary.eq_of_eventually_satake_eq (Nat.succ_pos _) (Tw.S.eventually_cofinite_notMem.mono fun w m => (s w m).2.trans (t w _ (sat ⟨w, m⟩)).2.symm)]
    exact UnitaryTraceComparison.Arc.central_exponent_zero_of_RACSDC rc
  obtain ⟨-, -, a, b⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k _ ρ w
  obtain ⟨α, p⟩ := a.1 (s w m).1
  exact ⟨α, p, (s w m).2.symm.trans (b α p)⟩

theorem sph_iff {W} : SphOff (N := n) Sg W ↔ Off (below Sg) W := forall_congr' fun w => by
  rw [← Norm.notMem_above, ← mem_below (CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq.2 rfl), RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]

theorem exists_off (Sg : Finset (places k).V) {W} (ae : RankinSelbergTheory.AeS (K := k) (n := n) W) : ∃ S ⊇ Sg, SphOff S W := by
  have cov (w : RamanujanSelberg.Pl k) : ∃ v : (places k).V, w = v.1 ∨ w = conjOf v.1 := by
    by_cases h : Chosen w
    · exact ⟨⟨w, h⟩, .inl rfl⟩
    · exact ⟨⟨conjOf w, by rw [Chosen, Norm.conjOf_conjOf]; exact asymm (not_not.1 h)⟩, .inr (Norm.conjOf_conjOf w).symm⟩
  choose pl hpl using cov
  exact ⟨Sg ∪ (eventually_cofinite.1 ae).toFinset.image pl, Finset.subset_union_left, fun w h => by
    rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact by_contra fun z => not_or.2 (h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 z)))) (hpl w)⟩

section
variable (H : Hyps) (hk : BaseField k) (hn : 1 ≤ n) (hN : Tw.N = 2 * n + 1) (ma : Match T gc Tw n i τ π) (sub : (W0 T Tw n gc).S ⊆ Sg) (unr : (g.Z 2).Unr (above Sg))
include H hk hn hN ma sub unr

theorem exists_pole {a} (M : Tens.Model τ ρ g a) (hE : Norm.chi (g.Z 2) = _root_.CMBaseChange.χa E.δ) : ∃ r ≠ 0, HasPole E (below Sg) ρ r := by
  have mem {w : RamanujanSelberg.Pl k} := mem_below (Sg := Sg) (w := w) (CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq.2 rfl)
  choose! β hβ eβ using (cen_sat M).2
  obtain ⟨α, Λ, hα, an, -, Λ0, hp⟩ := exists_asai H hk g hn hN sub ma
  have same (w) (hw : w ∉ above Sg) : AutomorphicRepresentationsGL.ms (β w) = AutomorphicRepresentationsGL.ms (α w) := let ⟨_, h, q⟩ := hα w hw; (eβ w h).symm.trans q
  refine ⟨_, Λ0, β, Λ, fun w hw => ?_, an, rfl, fun s hs => (hp s hs).congr_fun fun v => ?_⟩
  · have hw := mt mem.2 hw
    refine ⟨(congrArg (SymplecticTransfer.Unram w) (ψl_eq hE w)).mpr (Norm.unram_of_unr unr hw), hβ w (hα w hw).2.1, fun j => ?_⟩
    have : β w j ∈ AutomorphicRepresentationsGL.ms (α w) := same w hw ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ j)
    obtain ⟨l, -, q⟩ := Multiset.mem_map.1 this
    exact q ▸ (hα w hw).1 l
  · have q (w) (hw : w ∈ AutomorphicRepresentationsGL.placesOver₃ k v.1) := same w (mt (mem_below hw).2 v.2)
    unfold asai CMBaseChange.asaiEulerPolynomial; congr 2
    split_ifs with h
    · beta_reduce
      rw [q _ (h.choose_spec.2.ge (Finset.mem_insert_self ..)), q _ (h.choose_spec.2.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))]
    · exact Finset.prod_congr rfl fun w hw => congrArg _ (q w hw)

theorem exists_pure_tensor_period_ne_zero {d : UnfoldingMeasureData g (2 * n + 1)} (hd : d.IsAdmissibleMeasureData) : ∃ φ Wi Wf, IsVectorOfMember τ φ ∧ IsKFiniteUnramifiedOff Sg φ ∧ WhittakerFactorsOverFinitePlaces g φ Wi Wf ∧ InMod2 g Sg τ Wf ∧ globalPeriod d φ ≠ 0 := by
  obtain ⟨ρ, M⟩ := Tens.exists_model τ g hN
  generalize Tens.diag (g.Z (2 * n + 1)) = a at M
  obtain ⟨E, hE⟩ := exists_emb_chi H g
  have ch (w) : ψd E.δ w = (g.Z (2 * n + 1)).ψl w := (ψl_eq (hE 2) w).trans (DFunLike.ext _ _ fun _ => DFunLike.congr_fun ((g.hψ.1 2).trans (g.hψ.1 (2 * n + 1)).symm) _)
  have cen {φ} (m : φ ∈ ρ.1) (t : ℝ) (x) : φ (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * x) = φ x := by simpa using (cen_sat M).1 φ m t x
  have wk {φ} (m : φ ∈ ρ.1) (cb : RamanujanSelberg.Cb φ) : ∀ x, RankinSelbergTheory.PartialWhittakerCoefficient (_root_.CMBaseChange.χa E.δ) 1 φ x = RankinSelbergTheory.PartialWhittakerCoefficient (RankinSelbergTheory.χb k true) 1 φ (a * x) :=
    e.surjective.forall.2 fun x => by rw [← hE (2 * n + 1), ← Norm.whittakerCoefficient_eq _ cb.inv, M.wc φ m]
  obtain ⟨r, r0, P⟩ := exists_pole H hk hn hN ma sub unr M (hE 2)
  obtain ⟨μ, D, _, fd, w, V, φ, oc, adm, m, cb, eq, ne⟩ := exists_pure M.un (P.per r0 (cen_sat M).1)
  obtain ⟨W, ae, wh, eq⟩ : ∃ W, RankinSelbergTheory.AeS W ∧ (∀ v, W v ∈ AutomorphicRepresentationsGL.Wh (ρ.loc v) (ψd E.δ v)) ∧ ∀ x, RankinSelbergTheory.PartialWhittakerCoefficient (_root_.CMBaseChange.χa E.δ) 1 φ x = RankinSelbergTheory.pW (fun y => w (a.1 * y)) W x :=
    ⟨fun v x => V v (AutomorphicRepresentationsGL.Loc.cp v a.2 * x), by simpa only [map_one, mul_one] using RankinSelbergTheory.WhittakerModels.XArch.almostEverywhereSpherical_translate adm.2 a.2 1, fun v => by rw [ch]; exact (M.wh v _).1 (adm.1 v),
      fun x => by simp only [wk m cb, eq, RankinSelbergTheory.pW, Prod.fst_mul, Prod.snd_mul, map_mul]⟩
  obtain ⟨S, le, off⟩ := exists_off Sg ae
  obtain ⟨r', r0', P'⟩ := exists_pole (Sg := S) H hk hn hN ma (sub.trans le) (fun w h => unr w (Norm.notMem_above.2 fun v m => Norm.notMem_above.1 h v (le m))) M (hE 2)
  have dat := P'.data M.un (sharp M.un _) wh (sph_iff.1 off)
  have p := pure_of dat cb eq
  obtain ⟨W', d', z⟩ := P.exists_ne M.un dat.sharp (split_or_inert₂ g) wh p.ne
  have md : InMod2 g Sg τ W' := M.mod_iff.2 ⟨sph_iff.2 d'.sph, fun v => by rw [← ch]; exact d'.mem v⟩
  have dat' := P'.data M.un d'.sharp d'.mem (sph_iff.1 fun w h => md.1.1 w fun v m => h v (le m))
  obtain ⟨ψ, sp, good, eq'⟩ := M.realise oc md
  obtain ⟨Wi, hW⟩ : ∃ Wi, Wi ∘ Tens.ar = fun y => w (a.1 * y) := ⟨_, Function.extend_comp Tens.injective_ar _ 0⟩
  have fac := (M.fac_iff (Wi := Wi) (W := W') ψ.2).2 (by rwa [hW])
  have cb' : RamanujanSelberg.Cb ψ.1 := (exists_cusp_of_inSp sp fun h => by
    rw [h] at fac
    obtain h | ⟨v, -, h⟩ := Norm.factor_eq_zero_of_factorizable_zero fac md.1.1
    · exact p.toNorm.exists_ne.elim fun x k => k (mul_eq_zero_of_left (congrFun (hW.symm.trans h) _) _)
    · exact z _ (zeta_zero W' v h)).1
  obtain ⟨c₁, pos, h₁⟩ := ConjugationFixedPoints.slabPeriod_eq_const_mul_integral g E hd μ fd
  obtain ⟨c, hc⟩ := exists_ratio E fd (split_or_inert₂ g) (below S) fun y => w (a.1 * y)
  refine ⟨_, Wi, W', sp, good, fac, md, ?_⟩
  rw [h₁ _ cb'.inv (cen ψ.2), hc _ _ _ _ (pure_of dat' cb' fun x => (wk ψ.2 cb' x).trans (eq' x)) (cen ψ.2) dat' r0']
  rw [hc _ _ _ _ p (cen m) dat r0'] at ne
  exact mul_ne_zero (mod_cast pos.ne') (mul_ne_zero (left_ne_zero_of_mul ne) (mul_ne_zero r0' (Finset.prod_ne_zero_iff.2 fun v _ => z v)))
end

theorem globalPeriodNonvanishing_holds : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises.GlobalPeriodNonvanishing := by
  intro H k _ _ k' L K _ _ hS T gc hk g n O hn κ Tw hN S ⟨_, ex⟩
  obtain ⟨d, hd⟩ := ArtinGaloisProofs.AutomorphicVectorIntegrability.exists_admissible_measureDatum H.2.2.2.1 g (2 * n + 1)
  rw [ArtinGalois.AutomorphicHeckeAnalysis.L12.E0, dif_pos ex]
  exact ⟨d, hd, fun i τ π M => exists_pure_tensor_period_ne_zero H hk hn hN M ex.choose_spec.1 (Norm.unr_above (ex.choose_spec.2.2.2.2.2.1 _)) hd⟩

end ArtinSoluble.X.A12.Per.Vec
