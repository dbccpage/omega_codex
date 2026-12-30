import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.Global.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.SatakeData
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.EllipticSupercuspidal
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.SatakeReciprocity
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalComponentExistence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField DworkFamily.St Polynomial Filter
open LocalCorrespondence (lf)
namespace ArtinAllFieldsProofs.FiniteOrderTwistMatching

theorem lent : ArtinGalois.AutomorphicParameterComparison.Lent ∧ ArtinGalois.LocalGlobalInputs.Lent2 := by
  obtain ⟨h1, h2, -⟩ := ArtinGalois.EJ.jLent_holds
  exact ⟨h1, h2⟩

theorem llc : LocalCorrespondence.LLC := LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal

theorem x2 : ArtinGalois.TopN2.X2 := ArtinGaloisProofs.locBddS.x2 llc lent.1

theorem satRec : ArtinGalois.TopN.SatRec := ArtinGalois.TopN3.nSatRec2_holds x2 lent.2

theorem locEx : ArtinGalois.TopN.LocExists := ArtinGalois.TopN3.nLocEx2_holds x2 lent.2

theorem char_form (K : Fld) [NumberField K] (c : AbsGaloisRat → GL (Fin 1) ℂ) (hc : ArtinGalois.Aut.ArtinRep K c) :
    ∃ χ : RamanujanSelberg.G K 1 → ℂ, RamanujanSelberg.IsCuspForm χ ∧ ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∀ (P : Ideal Zb) (g : AbsGaloisRat),
      P.IsMaximal → P.under (𝓞 K) = w.asIdeal → IsFrob K P g → RamanujanSelberg.Sat w χ {(c g⁻¹).val.trace} := by
  obtain ⟨f, hn, -, hA⟩ := (ArtinGalois.LocalGlobalCompatibilityInputs.globalClassFieldTheory_holds K).1 c hc
  obtain ⟨n, pos, φ, hφ⟩ := f
  dsimp only at hn
  subst hn
  obtain ⟨a', ε, r, hL⟩ := llc.2.2.1
  obtain ⟨A, ⟨hAn, hAfin, -, -⟩, hh, π, ψ, hπ, hrec, hX, -, -⟩ := hA a' ε r hL
  refine ⟨φ, hφ, ?_⟩
  obtain ⟨An, Afin, Are, Aco, dR, dC, Au⟩ := A
  dsimp only at hAn hh hAfin hX
  subst hAn
  filter_upwards [hπ.2.2]
  rintro w ⟨b, hb, hπb⟩ P g hP hPw hg
  have := hP
  obtain ⟨i, θ, hov, himg, hdeg, -⟩ := ArtinGaloisProofs.UnipotentCharpolySatake.model K w P hP hPw
  have hd : WeilDeligneTheory.IsDeg K P g ((1 : ℕ) : ℤ) := ArtinGaloisProofs.BaseChangeSatake.isDeg_of_frob le_rfl hg (pow_one _).symm
  have h2 : WeilDeligneTheory.IsDeg K P g⁻¹ (-((1 : ℕ) : ℤ)) := hd.inv
  have hW : g⁻¹ ∈ WeilDeligneTheory.WW K P := WeilDeligneTheory.mem_weilGroup_iff_exists_isDeg.2 ⟨_, h2⟩
  have hθ : (θ (θ.symm ⟨g⁻¹, hW⟩)).1 = g⁻¹ := by simp
  have hΦ : LocalCorrespondence.LF.deg (θ.symm ⟨g⁻¹, hW⟩) = -1 := by
    rw [← hdeg, hθ]; exact h2.deg_eq
  have hr := (x2.2.2.1.2.2.1 a' ε r hL K 1 π ψ hrec.1 w).2 b hπb _ hΦ
  obtain ⟨X, -, hX'⟩ := hX w
  have e := hX' (θ.symm ⟨g⁻¹, hW⟩)
  have hAt := (hAfin w i hov).2 _ g⁻¹ (hθ ▸ himg _)
  have htr : ((ψ.fin w).ρ (θ.symm ⟨g⁻¹, hW⟩)).trace = (c g⁻¹).val.trace := by
    rw [← hAt]
    have hU : (X.val : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ≠ 0 := by
      intro h0
      have h3 : X.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero
      exact h3 (by rw [Matrix.det_fin_one]; exact h0)
    have e0 := congrFun (congrFun e 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one] at e0
    show _ = Matrix.trace _
    rw [Matrix.trace_fin_one, Matrix.trace_fin_one]
    refine mul_right_cancel₀ hU ?_
    linear_combination e0
  have hbt : b = {(c g⁻¹).val.trace} := by
    obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 hb.1
    rw [← htr, Matrix.trace_eq_sum_roots_charpoly, hr]
    simp
  rw [← hbt]; exact hb

theorem contOn_iota {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {G : Type} [TopologicalSpace G] {s : Set G}
    {f : G → Ql p} (hf : ContinuousOn f s) {m : ℕ} (hm : 0 < m) (h : ∀ g ∈ s, f g ^ m = 1) :
    ContinuousOn (fun g => ι (f g)) s := by
  classical
  let T : Set (Ql p) := {x | x ^ m = 1}
  have hT : T.Finite := ((Polynomial.nthRoots m (1 : Ql p)).toFinset.finite_toSet).subset fun x hx => by
    simpa [T, Polynomial.mem_nthRoots hm] using hx
  have hι : ContinuousOn (fun x => ι x) T := hT.continuousOn _
  exact hι.comp hf h

theorem away (K : Fld) [NumberField K] {p : ℕ} (hp : p ≠ 0) :
    ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, (p : 𝓞 K) ∉ w.asIdeal :=
  Filter.eventually_cofinite.2 ((ArtinGaloisProofs.BaseChangeSatake.finite_places_over K {p} (Set.finite_singleton p)
    (fun l hl => by rw [Set.mem_singleton_iff.1 hl]; exact hp)).subset fun w hw => ⟨p, rfl, not_not.1 hw⟩)

theorem wbc {p : ℕ} [Fact p.Prime] {k K : Fld} [NumberField k] [NumberField K] (hk : k ≤ K) (ι : Ql p ≃+* ℂ)
    {f : RamanujanSelberg.Form k} {r : Rep p f.n} (hbel : ArtinGalois.Aut.Belongs ι f r) (χ : AbsGaloisRat → (Ql p)ˣ)
    (hmul : ∀ a ∈ Gal K, ∀ b ∈ Gal K, χ (a * b) = χ a * χ b) (hcont : ContinuousOn (fun g => (χ g : Ql p)) (Gal K))
    {m : ℕ} (hm : 0 < m) (hfin : ∀ g ∈ Gal K, χ g ^ m = 1) {n : ℕ} (r₂ : Rep p n)
    (htw : ∀ g ∈ Gal K, (r₂ g).val.charpoly.roots = (r g).val.charpoly.roots.map fun z => (χ g : Ql p) * z)
    (S : RamanujanSelberg.RealIsobaricSum K) (hU : S.Unitary)
    (hS : ∀ (P : Ideal Zb) (w : RamanujanSelberg.Pl K), P.IsMaximal → (p : Zb) ∉ P → w.asIdeal = P.under (𝓞 K) →
      ArtinGalois.Aut.Matches ι S r₂ P w) :
    letI := ArtinGalois.alg hk
    ∃ B : RamanujanSelberg.RealIsobaricSum K, B.Unitary ∧ ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∀ v : RamanujanSelberg.Pl k, w.under (𝓞 k) = v →
      ∀ a : Multiset ℂ, RamanujanSelberg.Sat v f.φ a → B.HasIsobaricSatakeParameters w (a.map fun z => z ^ w.asIdeal.inertiaDeg (𝓞 k)) := by
  letI := ArtinGalois.alg hk
  let z : AbsGaloisRat → ℂ := fun g => ι (↑(χ g)⁻¹ : Ql p)
  let c : AbsGaloisRat → GL (Fin 1) ℂ := fun g =>
    Units.map (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ)).toMonoidHom (Units.map ι.toRingHom.toMonoidHom (χ g)⁻¹)
  have hcz : ∀ g, (c g).val.trace = z g := fun g => by simp [c, z, Matrix.trace_fin_one, Matrix.algebraMap_matrix_apply]
  have hinv : ContinuousOn (fun g => ((χ g)⁻¹ : (Ql p)ˣ).val) (Gal K) := by
    refine (hcont.inv₀ fun g _ => (χ g).ne_zero).congr fun g _ => ?_
    simp
  have hzc : ContinuousOn z (Gal K) := contOn_iota ι hinv hm fun g hg => by
    rw [← Units.val_pow_eq_pow_val, inv_pow, hfin g hg]; simp
  have hc : ArtinGalois.Aut.ArtinRep K c := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · simp only [c]
      rw [hmul a ha b hb, mul_inv, map_mul, map_mul]
    · exact (continuous_algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ)).comp_continuousOn hzc
  obtain ⟨ψ, hψ, hψs⟩ := char_form K c hc
  let B : RamanujanSelberg.RealIsobaricSum K := ⟨S.r, fun i => ⟨(S.f i).n, (S.f i).pos, ArtinGaloisProofs.e_tw.twist hψ (S.f i).φ,
    ArtinGaloisProofs.e_tw.cusp_twist hψ (S.f i).cusp⟩, S.x⟩
  have hex : ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∃ P : Ideal Zb, ∃ g : AbsGaloisRat, P.IsMaximal ∧ P.under (𝓞 K) = w.asIdeal ∧
      (p : Zb) ∉ P ∧ IsFrob K P g ∧ ArtinGalois.Aut.Matches ι S r₂ P w := by
    filter_upwards [away K (Fact.out : p.Prime).ne_zero] with w hw
    obtain ⟨P, hP, hPw⟩ := ArtinGaloisProofs.BaseChangeSatake.exists_max_over K w
    have hp : (p : Zb) ∉ P := fun h => hw (by rw [← hPw, Ideal.under, Ideal.mem_comap, map_natCast]; exact h)
    obtain ⟨g, hg⟩ := ArtinGaloisProofs.SplitUltrafilterReindexing.frobEx K P hP
    exact ⟨P, g, hP, hPw, hp, hg, hS P w hP hp hPw.symm⟩
  have hSph : ∀ i, ArtinGalois.Aut.Sph (S.f i).φ := ArtinGaloisProofs.b1_b91.spherical_of_eventually_sumSatake (hex.mono fun w h => by
    obtain ⟨P, g, -, -, -, -, -, -, -, -, b, hb, -⟩ := h
    exact ⟨b, hb⟩)
  refine ⟨B, hU, ?_⟩
  filter_upwards [hex, hψs, eventually_all.2 hSph] with w ⟨P, g, hP, hPw, hp, hg, hM⟩ hw hSw
  intro v hv a hsat
  have hvP : P.under (𝓞 k) = v.asIdeal := by
    rw [← hv, ← ArtinGaloisProofs.BaseChangeSatake.under_under hk P, hPw]; rfl
  obtain ⟨a', ε, rec, hL⟩ := llc.2.2.1
  obtain ⟨hsph, -, -, hloc⟩ := hbel
  obtain ⟨σ, hσ⟩ := locEx k f.n f.φ v f.cusp hsph
  obtain ⟨hVU, hroots⟩ := satRec k f.n f.φ v a f.cusp hsph hsat a' ε rec hL (rec _ _ σ)
    ⟨σ, hσ, ArtinGaloisProofs.UnipotentCharpolySatake.iso_refl _⟩
  obtain ⟨i, θ, hov, himg, hdeg, -⟩ := ArtinGaloisProofs.UnipotentCharpolySatake.model k v P hP hvP
  have hpv : (p : 𝓞 k) ∉ v.asIdeal := by
    rw [← hvP, Ideal.under, Ideal.mem_comap, map_natCast]; exact hp
  have hb := (hloc a' ε rec hL v σ i hσ hov).1 hpv
  have hdg : WeilDeligneTheory.IsDeg k P g (w.asIdeal.inertiaDeg (𝓞 k)) :=
    ArtinGaloisProofs.BaseChangeSatake.isDeg_of_frob hk hg (ArtinGaloisProofs.BaseChangeSatake.residueCard_pow hk w hPw)
  have e1 := ArtinGaloisProofs.BaseChangeSatake.frob_pow hP θ himg hdeg hVU hroots hb hdg
  obtain ⟨-, -, -, -, b, hsb, hfr⟩ := hM
  have e2 := hfr g hg
  set af := a.map fun z => z ^ w.asIdeal.inertiaDeg (𝓞 k)
  have rootsOf : ∀ s : Multiset ℂ, (((s.map fun z => X - C z).prod).map ι.symm.toRingHom).roots = s.map ι.symm := by
    intro s
    have : ((s.map fun z => X - C z).prod).map ι.symm.toRingHom = ((s.map ι.symm).map fun z => X - C z).prod := by
      simp [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def]
    rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  have ea : (r g⁻¹).val.charpoly.roots = af.map ι.symm := by
    rw [e1, show (a.map fun z => X - C (z ^ w.asIdeal.inertiaDeg (𝓞 k))) = af.map fun z => X - C z by
      simp [af, Multiset.map_map, Function.comp_def], rootsOf]
  have eb : b.map ι.symm = (af.map ι.symm).map fun x => (χ g⁻¹ : Ql p) * x := by
    rw [← ea, ← htw _ ((Gal K).inv_mem hg.1), e2, rootsOf]
  have eb' : af = b.map fun x => z g⁻¹ * x := by
    have h0 := congrArg (fun s : Multiset (Ql p) => s.map fun x => z g⁻¹ * ι x) eb
    simp only [Multiset.map_map, Function.comp_def, RingEquiv.apply_symm_apply, map_mul] at h0
    rw [h0]
    conv_lhs => rw [← Multiset.map_id af]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [z, id_eq]
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  have hzs : RamanujanSelberg.Sat w ψ {z g⁻¹} := hcz g⁻¹ ▸ hw P g hP hPw hg
  obtain ⟨bi, hbi, hsum⟩ := ArtinGaloisProofs.BaseChangeSatake.sat_of_ssat_of_sph S hSph hSw hsb
  refine ⟨fun i => (bi i).map fun x => z g⁻¹ * x, fun i => ArtinGaloisProofs.e_tw.sat_twist hψ (hbi i) hzs, ?_⟩
  rw [eb', hsum]
  show Multiset.mapAddMonoidHom (fun x => z g⁻¹ * x) (∑ i, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Multiset.coe_mapAddMonoidHom, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun x _ => ?_
  ring

theorem roots_smul {p n : ℕ} [Fact p.Prime] (c : (Ql p)ˣ) (M : Matrix (Fin n) (Fin n) (Ql p)) :
    ((c : Ql p) • M).charpoly.roots = M.charpoly.roots.map fun z => (c : Ql p) * z := by
  have key : ((c : Ql p) • M).charpoly = ((M.charpoly.roots.map fun z => (c : Ql p) * z).map fun z => X - C z).prod := by
    refine Polynomial.funext fun x => ?_
    have hs : M.charpoly = (M.charpoly.roots.map fun z => X - C z).prod :=
      (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic
    have hcard : M.charpoly.roots.card = n := by
      rw [IsAlgClosed.card_roots_eq_natDegree (k := Ql p), Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have h1 : Matrix.scalar (Fin n) x - (c : Ql p) • M = (c : Ql p) • (Matrix.scalar (Fin n) (((c : Ql p))⁻¹ * x) - M) := by
      rw [smul_sub]
      congr 1
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    generalize M.charpoly.roots = s at hs hcard ⊢
    rw [Matrix.eval_charpoly, h1, Matrix.det_smul, ← Matrix.eval_charpoly, hs, Polynomial.eval_multiset_prod,
      Polynomial.eval_multiset_prod, Fintype.card_fin]
    subst hcard
    simp only [Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
    rw [← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ c.ne_zero, one_mul]
  rw [key, Polynomial.roots_multiset_prod_X_sub_C]

theorem scal_inj {n : Type} [Fintype n] [DecidableEq n] (i : n) {R : Type} [CommRing R] (g : GL n R) (c d : R)
    (h : c • g.val = d • g.val) : c = d := by
  have h1 := congrArg (fun M : Matrix n n R => (M * (g⁻¹).val) i i) h
  simpa using h1

end ArtinAllFieldsProofs.FiniteOrderTwistMatching
