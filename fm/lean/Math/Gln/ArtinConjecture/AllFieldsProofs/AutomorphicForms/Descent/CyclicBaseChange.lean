import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.MatchingRelations
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.ExactAlongTower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.BaseChange.DiagonalParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ComplexParameters.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalVector
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false
noncomputable section
namespace ThetaMeasures.Desc.BCStep
open DworkFamily.St ArtinGalois.Aut ArtinGalois.Data NumberField Filter
open ArtinSoluble.Z.Form.FC ArtinGaloisProofs.F8T_tower

theorem totallyComplex_of_totCx (F : Fld) [NumberField F] (hF : IsTotallyComplexField F) : IsTotallyComplex F := by
  refine ⟨fun w => InfinitePlace.isComplex_iff.2 fun hr => ?_⟩
  letI : Algebra F ℂ := w.embedding.toAlgebra
  let Φ : Qb →ₐ[F] ℂ := IsAlgClosed.lift
  letI : Algebra Qb ℂ := Φ.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let c : AbsGaloisRat := (Complex.conjAe.restrictScalars ℚ).restrictNormal Qb
  have hc : ∀ z, Φ (c z) = star (Φ z) := fun z =>
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) Qb z
  obtain ⟨x, hx, hne⟩ := hF c ⟨Φ.toRingHom, hc⟩
  refine hne (Φ.toRingHom.injective ?_)
  have e : Φ x = w.embedding ⟨x, hx⟩ := Φ.commutes ⟨x, hx⟩
  change Φ (c x) = Φ x
  rw [hc x, e]
  exact RingHom.congr_fun hr ⟨x, hx⟩

theorem galois_of_cycExt (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) {e : ℕ} (he : CycExt e F K) :
    letI := ArtinGalois.alg h
    IsGalois F K ∧ IsCyclic (K ≃ₐ[F] K) := by
  letI := ArtinGalois.alg h
  haveI : IsScalarTower F K Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Normal F Qb := Normal.tower_top_of_normal ℚ F Qb
  obtain ⟨-, -, -, hst, σ, hσ, hgen⟩ := he
  have mem : ∀ g : Qb ≃ₐ[F] Qb, g.restrictScalars ℚ ∈ DworkFamily.St.Gal F :=
    fun g x => g.commutes x
  haveI hn : Normal F K := by
    have hE : Normal F (IntermediateField.extendScalars h) := by
      refine IntermediateField.normal_iff_forall_map_le'.2 fun g y hy => ?_
      obtain ⟨x, hx, rfl⟩ := hy
      exact hst (g.restrictScalars ℚ) (mem g) x hx
    exact hE
  haveI : Algebra.IsSeparable F K := inferInstance
  haveI hg : IsGalois F K := ⟨⟩
  refine ⟨hg, ?_⟩
  let σ' : Qb ≃ₐ[F] Qb := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x => hσ x
  refine ⟨σ'.restrictNormal K, fun τ => ?_⟩
  obtain ⟨m, hm⟩ := hgen ((τ.liftNormal Qb).restrictScalars ℚ) (mem _)
  refine ⟨m, AlgEquiv.ext fun x => ?_⟩
  have pw : ∀ (i : ℕ) (y : K), (((σ'.restrictNormal K) ^ i) y : Qb) = (σ ^ i) (y : Qb) := by
    intro i
    induction i with
    | zero => intro y; simp
    | succ i ih =>
      intro y
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← ih y]
      exact AlgEquiv.restrictNormal_commutes σ' K _
  refine Subtype.ext ?_
  dsimp only
  rw [zpow_natCast, pw]
  exact (hm x x.2).symm.trans (AlgEquiv.liftNormal_commutes τ Qb x)

variable {F K : Fld} [NumberField F] [NumberField K]

theorem strong_multiplicity_one_input : ArtinGalois.Fam.StrongMultiplicityOneHypothesis :=
  have h := ArtinGalois.Fam.localParametersOfSameSpace_holds ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds
  ArtinGalois.Fam.strong_multiplicity_one_holds h.1 h.2 ArtinGalois.Fam.uniqueComplexParameter_holds (ArtinGalois.Fam.sphericalVectorOfLocalParameters_holds₂ ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds h.1 h.2)

theorem satAt_unique {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (pos : 0 < n) (cu : RamanujanSelberg.IsCuspForm φ) (sp : Sph φ) {v : RamanujanSelberg.Pl F}
    {ψ ψ' : RamanujanSelberg.G F n → ℂ} {a b : Multiset ℂ} (h : ψ ∈ SatakeSpan φ) (n0 : ψ ≠ 0) (s : RamanujanSelberg.Sat v ψ a) (h' : ψ' ∈ SatakeSpan φ)
    (n0' : ψ' ≠ 0) (s' : RamanujanSelberg.Sat v ψ' b) : a = b := by
  obtain ⟨-, -, ⟨ar, ε, r, L⟩, -⟩ := LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  obtain ⟨⟨V, par⟩, -, e⟩ := (strong_multiplicity_one_input F n φ pos ⟨cu, sp⟩).1 ar ε r L v
  obtain ⟨Φ, d⟩ := ArtinSoluble.Z.Form.FC.exists_frob (LocalCorrespondence.lf v)
  exact (((e V a par).1 ⟨ψ, h, n0, s⟩).2 Φ d).symm.trans (((e V b par).1 ⟨ψ', h', n0', s'⟩).2 Φ d)

theorem cuspForm_self_mem_span {E : Type} [Field E] [NumberField E] {n : ℕ} {φ : RamanujanSelberg.G E n → ℂ} (cu : RamanujanSelberg.IsCuspForm φ)
    (sp : Sph φ) : φ ∈ SatakeSpan φ :=
  Submodule.subset_span ⟨sp, cu, .of_forall fun _ _ h => h⟩

theorem tendsto_under {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] :
    Tendsto (fun w : RamanujanSelberg.Pl L => w.under (𝓞 E)) cofinite cofinite := by
  refine Filter.Tendsto.cofinite_of_finite_preimage_singleton fun v => ?_
  refine Set.Finite.subset (Set.Finite.preimage (fun _ _ _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h)
    (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L))) fun w hw => ?_
  have e : w.under (𝓞 E) = v := hw
  exact ⟨w.isPrime, ⟨by rw [← e]; rfl⟩⟩

theorem im_unique {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {w : y.W} {u u' : x.W} (h : e.Im w u) (h' : e.Im w u') : u = u' := by
  have g : u.1.1 = u'.1.1 := AlgEquiv.ext fun z => e.b.injective ((h z).trans (h' z).symm)
  have g1 : (u'⁻¹ * u : x.W).1.1 = 1 := by
    change u'.1.1⁻¹ * u.1.1 = 1
    rw [g, inv_mul_cancel]
  obtain ⟨_, _, _, ha, -⟩ := ArtinSoluble.Z.Form.FC.llc.2.2.1
  obtain ⟨p, -, hp⟩ := exists_weil_arithmeticFrobenius ha x
  have d : LocalCorrespondence.LF.deg (u'⁻¹ * u) = 0 := deg_inj hp _ fun m m0 ζ hζ => by
    rw [← w_act hp _ m m0 ζ hζ, g1, AlgEquiv.one_apply]
  have d2 : (u'⁻¹ * u : x.W).1.2 = 1 := Multiplicative.toAdd.injective d
  have : (u'⁻¹ * u : x.W) = 1 := Subtype.ext (Prod.ext g1 d2)
  exact (inv_mul_eq_one.1 this).symm

theorem nrm_im {x y : LocalCorrespondence.LF} {f : ℕ} (q : y.q = x.q ^ f) {w : y.W} {u : x.W}
    (d : LocalCorrespondence.LF.deg u = f * LocalCorrespondence.LF.deg w) (s : ℂ) : LocalCorrespondence.LF.nrm s u = LocalCorrespondence.LF.nrm s w := by
  unfold LocalCorrespondence.LF.nrm
  rw [d, q, Nat.cast_pow, Int.cast_mul, Int.cast_natCast, mul_assoc, Complex.natCast_cpow_natCast_mul]

theorem range_mul_le {n m l : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) (B : Matrix (Fin m) (Fin l) ℂ) :
    (A * B).mulVecLin.range ≤ A.mulVecLin.range := by
  rw [Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _

theorem exists_res_sum {x y : LocalCorrespondence.LF} {f : ℕ} (e : LocalCorrespondence.Ext x y) (q : y.q = x.q ^ f) (f0 : 0 < f) {r : ℕ} {n : Fin r → ℕ}
    {k : ℕ} {s : Fin r → ℂ} {m : Fin r → ℕ} {d : ∀ i, Fin (m i) → ℕ}
    {U : LocalCorrespondence.WD x k} {Uj : ∀ i, LocalCorrespondence.WD x (n i)} {Vj : ∀ i, LocalCorrespondence.WD y (n i)} {W : ∀ i l, LocalCorrespondence.WD y (d i l)}
    (hU : LocalCorrespondence.WD.IsSum Uj s U) (hres : ∀ i, LocalCorrespondence.WD.IsRes e (Uj i) (Vj i))
    (hV : ∀ i, LocalCorrespondence.WD.IsSum (W i) (fun _ => (0 : ℂ)) (Vj i)) :
    ∃ V : LocalCorrespondence.WD y k, (∀ w' w0, e.Im w' w0 → V.tr w' = U.tr w0) ∧ (V.N = 0 → U.N = 0) ∧
      LocalCorrespondence.WD.IsSum (fun a : Fin (∑ i, m i) => W (finSigmaFinEquiv.symm a).1 (finSigmaFinEquiv.symm a).2)
        (fun a => s (finSigmaFinEquiv.symm a).1) V := by
  obtain ⟨hk, jj, hjj, hint⟩ := hU
  choose X hXN hXρ using hres
  choose hn J hJ hJint using hV
  choose im hIm hdeg using ArtinSoluble.L.Fam.LimitFormBaseChange.DiagonalParameters.exists_im e q f0
  let φ : y.W →* x.W :=
    ⟨⟨im, im_unique e (hIm 1) (fun _ => rfl)⟩, fun a b =>
      im_unique e (hIm (a * b)) (fun z => (hIm a _).trans (congrArg a.1.1 (hIm b z)))⟩
  have key : ∀ i l,
      U.N * (jj i * (X i)⁻¹.val * J i l) = jj i * (X i)⁻¹.val * J i l * (W i l).N ∧
      ∀ w : y.W, U.ρ (φ w) * (jj i * (X i)⁻¹.val * J i l) =
        LocalCorrespondence.LF.nrm (s i) w • (jj i * (X i)⁻¹.val * J i l * (W i l).ρ w) := by
    intro i l
    constructor
    · have hx : (Uj i).N * (X i)⁻¹.val = (X i)⁻¹.val * (Vj i).N := by
        rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hXN i, mul_assoc, Units.mul_inv, mul_one]
      calc U.N * (jj i * (X i)⁻¹.val * J i l) = jj i * ((Uj i).N * (X i)⁻¹.val) * J i l := by
            simp only [← Matrix.mul_assoc, (hint i).1]
        _ = jj i * (X i)⁻¹.val * ((Vj i).N * J i l) := by rw [hx]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [(hJint i l).1]; simp only [Matrix.mul_assoc]
    · intro w
      have hx : (Uj i).ρ (φ w) * (X i)⁻¹.val = (X i)⁻¹.val * (Vj i).ρ w := by
        rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hXρ i w (φ w) (hIm w), mul_assoc, Units.mul_inv, mul_one]
      have h0 : LocalCorrespondence.LF.nrm (0 : ℂ) w = 1 := by simp [LocalCorrespondence.LF.nrm]
      calc U.ρ (φ w) * (jj i * (X i)⁻¹.val * J i l)
          = LocalCorrespondence.LF.nrm (s i) (φ w) • (jj i * ((Uj i).ρ (φ w) * (X i)⁻¹.val) * J i l) := by
            simp only [← Matrix.mul_assoc, (hint i).2, Matrix.smul_mul]
        _ = LocalCorrespondence.LF.nrm (s i) w • (jj i * (X i)⁻¹.val * ((Vj i).ρ w * J i l)) := by
            rw [hx, nrm_im q (show LocalCorrespondence.LF.deg (φ w) = _ from hdeg w)]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [(hJint i l).2 w, h0, one_smul]; simp only [Matrix.mul_assoc]
  have span : ⨆ (i : Fin r) (l : Fin (m i)), (jj i * (X i)⁻¹.val * J i l).mulVecLin.range = ⊤ := by
    refine top_unique (hjj ▸ iSup_le fun i => ?_)
    refine le_trans ?_ (le_iSup _ i)
    have h1 : (jj i).mulVecLin.range ≤ (jj i * (X i)⁻¹.val).mulVecLin.range := by
      have := range_mul_le (jj i * (X i)⁻¹.val) (X i).val
      rwa [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] at this
    refine h1.trans ?_
    rw [LinearMap.range_eq_map, ← hJ i, Submodule.map_iSup]
    refine iSup_mono fun l => ?_
    rw [Matrix.mulVecLin_mul (jj i * (X i)⁻¹.val) (J i l), LinearMap.range_comp]
  let ρ : y.W →* LocalCorrespondence.Mat k := U.ρ.comp φ
  have smooth : IsOpen {w : y.W | ρ w = 1} := by
    refine Subgroup.isOpen_mono (H₁ := (⨅ i, ⨅ l, (W i l).ρ.ker) ⊓
      (MonoidHom.ker ((MonoidHom.snd _ _).comp y.W.subtype))) (H₂ := ρ.ker) ?_ ?_
    · intro w hw
      obtain ⟨hw, hd⟩ := Subgroup.mem_inf.1 hw
      have d0 : LocalCorrespondence.LF.deg w = 0 := congrArg Multiplicative.toAdd hd
      refine Matrix.toLin'.injective (LinearMap.ext fun z => ?_)
      change (U.ρ (φ w)).mulVecLin z = (1 : LocalCorrespondence.Mat k).mulVecLin z
      have hz : z ∈ ⨆ (i : Fin r) (l : Fin (m i)), (jj i * (X i)⁻¹.val * J i l).mulVecLin.range := span ▸ trivial
      refine LinearMap.eqOn_span' (s := ⋃ (i : Fin r) (l : Fin (m i)),
        Set.range (jj i * (X i)⁻¹.val * J i l).mulVecLin) ?_ ?_
      · intro z hz
        simp only [Set.mem_iUnion, Set.mem_range] at hz
        obtain ⟨i, l, t, rfl⟩ := hz
        have h1 : (W i l).ρ w = 1 := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hw i) l
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, (key i l).2 w, h1, Matrix.mul_one, Matrix.one_mul]
        simp [LocalCorrespondence.LF.nrm, d0]
      · have le : (⨆ (i : Fin r) (l : Fin (m i)), (jj i * (X i)⁻¹.val * J i l).mulVecLin.range) ≤ Submodule.span ℂ
            (⋃ (i : Fin r) (l : Fin (m i)), Set.range (jj i * (X i)⁻¹.val * J i l).mulVecLin) :=
          iSup_le fun i => iSup_le fun l t ht => Submodule.subset_span (Set.mem_iUnion₂.2 ⟨i, l, ht⟩)
        exact le hz
    · rw [Subgroup.coe_inf]
      refine IsOpen.inter ?_ ?_
      · simp only [Subgroup.coe_iInf]
        exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l => (W i l).smooth
      · exact (isOpen_discrete {(1 : Multiplicative ℤ)}).preimage (continuous_snd.comp continuous_subtype_val)
  refine ⟨⟨ρ, U.N, smooth, U.nil, fun w => ?_, fun w => U.ss _⟩, ?_, id, ?_⟩
  · change U.ρ (φ w) * U.N = _
    rw [U.rel, nrm_im q (show LocalCorrespondence.LF.deg (φ w) = _ from hdeg w)]; rfl
  · intro w' w0 h
    obtain rfl := im_unique e (hIm w') h
    rfl
  · refine ⟨?_, fun a => jj (finSigmaFinEquiv.symm a).1 * (X (finSigmaFinEquiv.symm a).1)⁻¹.val *
      J (finSigmaFinEquiv.symm a).1 (finSigmaFinEquiv.symm a).2, ?_, fun a => key _ _⟩
    · rw [hk, Equiv.sum_comp finSigmaFinEquiv.symm fun t => d t.1 t.2, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ => hn i
    · rw [Equiv.iSup_comp finSigmaFinEquiv.symm
        (g := fun t : Σ i, Fin (m i) => (jj t.1 * (X t.1)⁻¹.val * J t.1 t.2).mulVecLin.range), iSup_sigma]
      exact span

def concat (Sd : RamanujanSelberg.RealIsobaricSum F) (T : Fin Sd.r → RamanujanSelberg.RealIsobaricSum K) : RamanujanSelberg.RealIsobaricSum K where
  r := ∑ j, (T j).r
  f a := (T (finSigmaFinEquiv.symm a).1).f (finSigmaFinEquiv.symm a).2
  x a := Sd.x (finSigmaFinEquiv.symm a).1

theorem sum_concat {M : Type} [AddCommMonoid M] {r : ℕ} {m : Fin r → ℕ} (g : ∀ j, Fin (m j) → M) :
    ∑ a : Fin (∑ j, m j), g (finSigmaFinEquiv.symm a).1 (finSigmaFinEquiv.symm a).2 = ∑ j, ∑ i, g j i :=
  (Equiv.sum_comp finSigmaFinEquiv.symm fun t : Σ j, Fin (m j) => g t.1 t.2).trans (Fintype.sum_sigma _)

theorem map_sum' {ι α β : Type} [Fintype ι] (g : α → β) (A : ι → Multiset α) :
    (∑ i, A i).map g = ∑ i, (A i).map g :=
  map_sum (Multiset.mapAddMonoidHom g) A Finset.univ

theorem isSatakeBaseChange_concat (h : F ≤ K) (Sd : RamanujanSelberg.RealIsobaricSum F) (T : Fin Sd.r → RamanujanSelberg.RealIsobaricSum K)
    (E : letI := ArtinGalois.alg h; ∀ j, IsExactBaseChange (Sd.f j) (T j)) : IsBaseChangeOfSum h Sd (concat Sd T) := by
  letI := ArtinGalois.alg h
  have sph : ∀ j, Sph (Sd.f j).φ := fun j => (E j).1.1
  have sphT : ∀ j i, Sph ((T j).f i).φ := fun j i => by
    filter_upwards [(E j).1.2.2.2, (tendsto_under (E := F) (L := K)).eventually (sph j)] with w hw ⟨a, ha⟩
    obtain ⟨c, hc, -⟩ := hw a ha
    exact ⟨c i, hc i⟩
  refine ⟨fun x hx a => hx _, fun a => sphT _ _, ?_, ?_, ?_, ?_, ?_⟩
  · exact (sum_concat (m := fun j => (T j).r) fun j i => ((T j).f i).n).trans
      (Finset.sum_congr rfl fun j _ => (E j).1.2.2.1)
  · have one : ∀ j, 1 ≤ (T j).r := fun j => by
      rcases Nat.eq_zero_or_pos (T j).r with h0 | h0
      · have hr : ∑ i, ((T j).f i).n = (Sd.f j).n := (E j).1.2.2.1
        have : IsEmpty (Fin (T j).r) := by rw [h0]; infer_instance
        rw [Fintype.sum_empty] at hr
        exact absurd hr (Sd.f j).pos.ne
      · exact h0
    calc Sd.r = ∑ _j : Fin Sd.r, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => one j
  · filter_upwards [eventually_all.2 fun j => (E j).1.2.2.2,
      eventually_all.2 fun j => (tendsto_under (E := F) (L := K)).eventually (sph j)] with w hw hs a ha
    obtain ⟨b, hb, rfl⟩ := ha
    have bb : ∀ j, ∃ c : Fin (T j).r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat w ((T j).f i).φ (c i)) ∧
        (b j).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) = ∑ i, c i := by
      intro j
      obtain ⟨a, ha⟩ := hs j
      obtain ⟨ψ, h1, h2, h3⟩ := hb j
      have eq := satAt_unique (Sd.f j).pos (Sd.f j).cusp (sph j) (cuspForm_self_mem_span (Sd.f j).cusp (sph j))
        (Sd.f j).cusp.ne ha h1 h2 h3
      rw [eq] at ha
      obtain ⟨c, hc, e⟩ := hw j _ ha
      exact ⟨c, hc, by simpa [show ∀ i, (T j).x i = 0 from (E j).1.2.1] using e⟩
    choose c hc ec using bb
    refine ⟨fun a => c (finSigmaFinEquiv.symm a).1 (finSigmaFinEquiv.symm a).2, fun a =>
      ⟨_, cuspForm_self_mem_span ((concat Sd T).f a).cusp (sphT _ _), ((concat Sd T).f a).cusp.ne, hc _ _⟩, ?_⟩
    refine Eq.trans ?_ (sum_concat (m := fun j => (T j).r)
      fun j i => (c j i).map fun z => z * (↑(RamanujanSelberg.q w ^ (-Sd.x j)) : ℂ)).symm
    rw [map_sum']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_sum', ← ec j, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    have hq : RamanujanSelberg.q w = RamanujanSelberg.q (w.under (𝓞 F)) ^ w.asIdeal.inertiaDeg (𝓞 F) := by
      simp only [RamanujanSelberg.q]
      rw [← Nat.cast_pow]
      haveI : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
      exact congrArg _ (Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 F)).asIdeal w.asIdeal).symm
    have q0 : 0 ≤ RamanujanSelberg.q (w.under (𝓞 F)) := by simp [RamanujanSelberg.q]
    simp only [Function.comp_apply, mul_pow]
    rw [hq, ← Complex.ofReal_pow, Real.rpow_pow_comm q0]
  · intro w hw hv P hP
    obtain ⟨Q, hQ, rfl⟩ := hP
    have hc := fun j => (E j).2.2.2.2 w hw hv (Q j) (hQ j)
    choose R hR eR using hc
    refine ⟨fun a => R (finSigmaFinEquiv.symm a).1 (finSigmaFinEquiv.symm a).2, fun a => hR _ _, ?_⟩
    refine Eq.trans ?_ (sum_concat (m := fun j => (T j).r)
      fun j i => (R j i).map fun a => (a.1, a.2 + (↑(Sd.x j) : ℂ))).symm
    have e1 : ∀ j, orient (w.comap (algebraMap F K)) w (Q j) = ∑ i, R j i := fun j => by
      simpa [show ∀ i, (T j).x i = 0 from (E j).1.2.1] using eR j
    simp only [← map_sum', ← e1, orient]
    split_ifs with c
    · rfl
    · rw [map_sum']
      exact Finset.sum_congr rfl fun j _ => by simp [Multiset.map_map]
  · intro a ε r L w e ov k U hU
    obtain ⟨Uj, hpar, hsum⟩ := hU
    have hj := fun j => (E j).2.1 a ε r L w e ov (Uj j) (hpar j)
    choose Vj hVj hres using hj
    choose W hW hDerivationWord_sum using hVj
    haveI : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
    obtain ⟨V, htr, hN, hS⟩ := exists_res_sum (f := w.asIdeal.inertiaDeg (𝓞 F)) e
      (Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 F)).asIdeal w.asIdeal).symm (Ideal.inertiaDeg_pos _ _)
      (W := W) hsum hres (fun j => by
        simpa [show ∀ i, (T j).x i = 0 from (E j).1.2.1] using hDerivationWord_sum j)
    exact ⟨V, ⟨fun a => W (finSigmaFinEquiv.symm a).1 (finSigmaFinEquiv.symm a).2, fun a => hW _ _, hS⟩, htr, hN⟩

theorem step (h : F ≤ K) (hF : IsTotallyComplexField F) {e : ℕ} (he : CycExt e F K) (Sd : RamanujanSelberg.RealIsobaricSum F)
    (hs : ∀ j, Sph (Sd.f j).φ) : ∃ S : RamanujanSelberg.RealIsobaricSum K, IsBaseChangeOfSum h Sd S := by
  letI := ArtinGalois.alg h
  obtain ⟨g, c⟩ := galois_of_cycExt F K h he
  choose T E using fun j => ArtinSoluble.X.CyclicBaseChange₂.CycExTC_holds F K (totallyComplex_of_totCx F hF) g c (Sd.f j) (hs j)
  exact ⟨concat Sd T, isSatakeBaseChange_concat h Sd T E⟩

end ThetaMeasures.Desc.BCStep
