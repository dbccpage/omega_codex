import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Module IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
theorem good_lines_span_ordinary_part (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (tl : LayersOverTameLayer) (tg : InertiaProPTameLayersGood) (om : ClassesAndPairing) (ml : FormsModP) (o3 : O3) (v0 : V0) (v1 : V1) (rc : CurvesPositiveChar.ReductionBasicStatement) (rf : CurvesPositiveChar.ReductionExists) (hs : CurvesPositiveChar.HS) (rp : CurvesPositiveChar.ReductionPointsAndForms) : V2 := by
  intro p _ X ζ U hζ hU k _ ρ hρ nt
  filter_upwards [v0 p X ζ U hζ hU k ρ hρ nt, v1 p X ζ U hζ hU k ρ hρ nt, eventually_gt_atTop p] with l a0 a1 lp pl
  obtain ⟨oV, ri, -⟩ := ly p X U.toOpenSubgroup l _ pl.ne_zero rfl
  have nV : (Lw U.toSubgroup l).Normal := normal_levelKernel
  have hVU : Lw U.toSubgroup l ≤ U.toSubgroup := Lw_le_self
  let V : OpenNormalSubgroup X.P := ⟨⟨Lw U.toSubgroup l, oV⟩, nV⟩
  have hV : ¬ p ∣ V.toSubgroup.index := by
    show ¬ p ∣ (Lw U.toSubgroup l).index
    rw [← Subgroup.relIndex_mul_index hVU]
    intro dv
    rcases (Nat.Prime.dvd_mul Fact.out).1 dv with dv | dv
    · rw [ri] at dv
      exact lp.ne ((Nat.prime_dvd_prime_iff_eq Fact.out pl).1 ((Fact.out : p.Prime).dvd_of_dvd_pow dv))
    · exact hU dv
  show IsOrdinaryPart X ζ V.toSubgroup (ClassSubmoduleOfSubgroups X U.toSubgroup V.toSubgroup l {H | NoNewExactForm X U.toSubgroup V.toSubgroup l H})
  obtain ⟨up, fin, ind, cl⟩ := a1 pl {H | NoNewExactForm X U.toSubgroup V.toSubgroup l H} fun H h => h.1
  generalize h𝓗 : {H | NoNewExactForm X U.toSubgroup V.toSubgroup l H} = 𝓗 at up fin ind cl ⊢
  have g𝓗 : ∀ {H}, H ∈ 𝓗 ↔ NoNewExactForm X U.toSubgroup V.toSubgroup l H := fun {H} => by rw [← h𝓗]; rfl
  have ab : ∀ u ∈ U.toSubgroup, ∀ w ∈ U.toSubgroup, u * w * u⁻¹ * w⁻¹ ∈ V.toSubgroup := fun u hu w hw => commutator_mem_levelKernel hu hw
  have ex : ∀ u ∈ U.toSubgroup, u ^ l ∈ V.toSubgroup := fun u hu => pow_mem_levelKernel hu
  have inV : X.TowerInertiaSet X.v ⊆ V := (tl p X ζ V hζ hV).1
  have m := fun E hE => ml p X ζ V hζ hV k ρ hρ V.toSubgroup le_rfl E hE
  have rep : ∀ g ∈ U.toSubgroup, ∃ g', g' * g⁻¹ ∈ V.toSubgroup ∧ g' ∈ X.DecompositionSet₂ X.v := fun g _ => by
    obtain ⟨δ, hδ, w⟩ := ((tg p X).2 V hV).2 g
    exact ⟨δ, by simpa using V.toSubgroup.inv_mem w, hδ⟩
  have c1 := cl (v2_S X V.toSubgroup) fun g hg => let ⟨δ, a, b⟩ := rep g hg; ⟨δ, a, fun E hE E' mv d hd => by
    rw [mv d ⟨δ * d * δ⁻¹, nV.conj_mem _ d.2 δ⟩ rfl]; exact hE _ (v2_in X b hd)⟩
  have lf : ∀ H ∈ 𝓗, finrank ℤ_[p] (ClassSubmoduleOfSubgroups X U.toSubgroup V.toSubgroup l {H}) ≤ 2 * finrank ℤ_[p] ↥(v2_S X V.toSubgroup ⊓ ClassSubmoduleOfSubgroups X U.toSubgroup V.toSubgroup l {H}) ∧
      ∀ E ∈ ClassSubmoduleOfSubgroups X U.toSubgroup V.toSubgroup l {H}, (∀ ξ, IsFormOfClassModP X ζ V.toSubgroup E ξ → X.v ξ < 1) → ∃ z ∈ v2_S X V.toSubgroup ⊓ ClassSubmoduleOfSubgroups X U.toSubgroup V.toSubgroup l {H}, ∀ d, (p : ℤ_[p]) ∣ E d - z d := fun H hH => by
    have gh := g𝓗.1 hH
    obtain ⟨s, sU, sH, h⟩ := good_line_ordinary X km tl tg o3 rc rf hs rp V hζ hV hρ pl ab ex (a0 pl) gh
    have i := gh.1.1
    have nr : ∀ u ∈ U.toSubgroup, ∀ h ∈ H, u * h * u⁻¹ ∈ H := fun u hu h hh => by simpa using H.mul_mem (i (ab u hu h (gh.1.2.1 hh))) hh
    obtain ⟨f1, f2⟩ := h (v2_N X H s l ⊓ v2_S X H) fun E => Submodule.mem_inf
    have eZ : v2_S X V.toSubgroup ⊓ (v2_N X H s l).map (v2_r X i) = (v2_N X H s l ⊓ v2_S X H).map (v2_r X i) := Submodule.ext fun E =>
      ⟨fun ⟨a, F, hF, e⟩ => ⟨F, ⟨hF, fun d hd => by have := a ⟨d.1, inV hd⟩ hd; rw [← e] at this; exact this⟩, e⟩, fun ⟨F, ⟨hF, a⟩, e⟩ => ⟨fun d hd => by rw [← e]; exact a _ hd, F, hF, e⟩⟩
    have exH : ∀ h ∈ H, h ^ l ∈ V.toSubgroup := fun h hh => ex h (gh.1.2.1 hh)
    have NH : v2_N X H s l ≤ HomClassModule p := fun F hF => hF.1
    rw [v2_to X pl gh.1.2.2 nr i sU sH, eZ, v2_fr X pl.ne_zero exH i _ NH, v2_fr X pl.ne_zero exH i _ (inf_le_left.trans NH)]
    refine ⟨f1, ?_⟩
    rintro _ ⟨F, hF, rfl⟩ sm
    obtain ⟨ξ, y, y0, hy, e⟩ := (ml p X ζ V hζ hV k ρ hρ H i F (NH hF)).1
    obtain ⟨z, hz, dv⟩ := f2 F hF ⟨ξ, ⟨y, y0, hy, e⟩, sm ξ ⟨y, y0, fun d => hy ⟨d, i d.2⟩, e⟩⟩
    exact ⟨v2_r X i z, ⟨z, hz, rfl⟩, fun d => dv ⟨d, i d.2⟩⟩
  intro Z hZ
  have eZ : Z = v2_S X V.toSubgroup ⊓ ClassSubmoduleOfSubgroups X U.toSubgroup V.toSubgroup l 𝓗 := Submodule.ext fun E => ⟨fun h => ⟨((hZ E).1 h).2, ((hZ E).1 h).1⟩, fun h => (hZ E).2 ⟨h.2, h.1⟩⟩
  refine ⟨?_, fun E hE => ⟨fun g E' mv => ?_, fun N θ c E' ti mv => ?_, fun ξ hξ sm => ?_⟩⟩
  · have := fin.to_subtype
    have fh := finite_homClassModule X om V.toOpenSubgroup
    rw [eZ, c1, iSup_subtype', v2_sup X 𝓗]
    exact v2_rk (fun H : 𝓗 => ClassSubmoduleOfSubgroups X U.toSubgroup V.toSubgroup l {H.1}) (fun H : 𝓗 => v2_S X V.toSubgroup ⊓ ClassSubmoduleOfSubgroups X U.toSubgroup V.toSubgroup l {H.1}) (fun _ => inf_le_right) ind
      (fun H => Module.Finite.of_injective (Submodule.inclusion ((v2_le X H.2).trans up.1)) (Submodule.inclusion_injective _)) fun H => (lf H.1 H.2).1
  · exact v2_st X (MulAut.conj g) (by show Continuous fun y => g * y * g⁻¹; fun_prop) (fun d => ⟨fun w => by simpa [mul_assoc] using U.isNormal'.conj_mem _ w g⁻¹, fun w => U.isNormal'.conj_mem d w g⟩)
      (fun d w => nV.conj_mem d w g) (fun H hH => g𝓗.2 (v2_gc X tg V hV g (g𝓗.1 hH))) hE mv
  · have cc : Continuous c := let ⟨_, _, _, ac⟩ := ti.1; ac.2.1
    have kp : ∀ H : Subgroup X.P, V.toSubgroup ≤ H → ∀ d, c d ∈ H ↔ d ∈ H := fun H i => by
      obtain ⟨ξ, hξ⟩ := (ml p X ζ V hζ hV k ρ hρ H i 0 (Submodule.zero_mem _)).1
      exact (((ml p X ζ V hζ hV k ρ hρ H i 0 (Submodule.zero_mem _)).2 ξ hξ).2.2.2.2.2.1 N θ c 0 ξ ti fun _ _ _ => rfl).1
    exact v2_st X c cc (kp _ hVU) (fun d w => (kp _ le_rfl d).2 w) (fun H hH => by rw [show H.comap c.toMonoidHom = H from Subgroup.ext (kp H (g𝓗.1 hH).1.1)]; exact hH) hE mv
  · obtain ⟨S, hS⟩ := v2_s2 X V hζ hV hρ ml
    have c2 := cl S fun g hg => let ⟨δ, a, b⟩ := rep g hg; ⟨δ, a, fun E hE E' mv => by
      obtain ⟨eh, es⟩ := (hS E).1 hE
      obtain ⟨ξ, hξ⟩ := (m E eh).1
      have e' : E' = fun x : V.toSubgroup => E ⟨MulAut.conj δ x, nV.conj_mem _ x.2 δ⟩ := funext fun d => mv d _ rfl
      have h' : E' ∈ HomClassModule p := e' ▸ comp_mem_homClassModule X (MulAut.conj δ) (by show Continuous fun y => δ * y * δ⁻¹; fun_prop) (fun d w => nV.conj_mem d w δ) eh
      have le' := ((m E eh).2 ξ hξ).2.2.2.2.1 δ⁻¹ E' (Subgroup.mem_normalizer_iff.2 fun h => ⟨fun w => nV.conj_mem h w _, fun w => by
        show h ∈ Lw U.toSubgroup l
        simpa [mul_assoc] using nV.conj_mem _ w δ⁻¹⁻¹⟩) (by rw [inv_inv]; exact mv)
      exact (hS E').2 ⟨h', fun ξ' w => v2_s3 X V hζ hV hρ ml h' le' (by rw [inv_mem_decomposition X b]; exact es ξ hξ) w⟩⟩
    have ES : E ∈ S ⊓ ClassSubmoduleOfSubgroups X U.toSubgroup V.toSubgroup l 𝓗 := ⟨(hS E).2 ⟨up.1 hE, fun ξ' w => v2_s3 X V hζ hV hρ ml (up.1 hE) hξ sm w⟩, hE⟩
    rw [c2] at ES
    have z0 : ∃ z ∈ Z, ∀ d, (p : ℤ_[p]) ∣ (0 : V.toSubgroup → ℤ_[p]) d - z d := ⟨0, Z.zero_mem, fun d => by simp⟩
    have za : ∀ x y : V.toSubgroup → ℤ_[p], (∃ z ∈ Z, ∀ d, (p : ℤ_[p]) ∣ x d - z d) → (∃ z ∈ Z, ∀ d, (p : ℤ_[p]) ∣ y d - z d) → ∃ z ∈ Z, ∀ d, (p : ℤ_[p]) ∣ (x + y) d - z d :=
      fun x y ⟨z, a, b⟩ ⟨z', a', b'⟩ => ⟨z + z', Z.add_mem a a', fun d => by
        have := dvd_add (b d) (b' d)
        rwa [show x d - z d + (y d - z' d) = (x + y) d - (z + z') d by simp only [Pi.add_apply]; ring] at this⟩
    refine Submodule.iSup_induction _ (motive := fun E => ∃ z ∈ Z, ∀ d, (p : ℤ_[p]) ∣ E d - z d) ES (fun H E h => ?_) z0 za
    refine Submodule.iSup_induction _ (motive := fun E => ∃ z ∈ Z, ∀ d, (p : ℤ_[p]) ∣ E d - z d) h (fun hH E h => ?_) z0 za
    obtain ⟨z, hz, dv⟩ := (lf H hH).2 E h.2 ((hS E).1 h.1).2
    exact ⟨z, eZ ▸ ⟨hz.1, v2_le X hH hz.2⟩, dv⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
