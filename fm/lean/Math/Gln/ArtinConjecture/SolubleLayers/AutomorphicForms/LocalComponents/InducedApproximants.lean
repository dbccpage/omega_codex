import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.PadicHeckeCharacters
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.ArchimedeanParameter
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.InducedEulerFactor
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Induced
import Gln.ArtinConjecture.GaloisFields.Families.ZetaFamilies.Statement
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.X.D9.InducedApproximants
open Filter hiding mem_sup
open Polynomial NumberField Topology Main
open Main.LayerFamilies (mem_sup step_neg above pl tendsto_place_cofinite natCast_mem_place_iff satAt HasLog)
open ArtinGalois.Fam (Datum F0 SatAt)
open ArtinGalois.Data (stepWeights)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {D : Datum B} {A : F0 D} {Bz : Z.Base B.p}
open scoped Classical
variable {k : DworkFamily.St.Fld} [NumberField k] {n : ℕ} {φ : RamanujanSelberg.G k n → ℂ} {π : Z.Form}

theorem is_of (h : ArtinGalois.Fam.IsZForm φ π) : π.IsUnitaryFormOf φ := by
  obtain ⟨K, ⟨n, pos, ψ, cu⟩, x, odd, sp, k, inf⟩ := π
  obtain ⟨rfl, rfl, rfl, ⟨⟩⟩ := h
  exact ⟨_, _, _, _, _, _, rfl⟩

theorem euler_satAt (smo : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (h : π.IsUnitaryFormOf φ) :
    π.G = k.fixingSubgroup ∧ ArtinGalois.Aut.Sph φ ∧ ∀ v a, SatAt (pl k v) φ a → π.euler (π.pl v) = Z.ofRoots a := by
  have ev := @Z.Form.IsPar.eval_euler π
  have ex := π.exists_isPar
  obtain ⟨pos, cu, odd, sp, wt, inf, rfl⟩ := h
  refine ⟨rfl, sp, fun v a ha => Polynomial.funext fun t => ?_⟩
  obtain ⟨V, hV⟩ := ex (pl k v)
  obtain ⟨Φ, hΦ⟩ := Z.Form.FC.exists_frob (LocalCorrespondence.lf (pl k v))
  refine (ev hV hΦ t).trans ?_
  obtain ⟨ar, ε, r, σ, L, loc, iso⟩ := hV
  obtain ⟨u, e⟩ := (((smo k n φ pos ⟨cu, sp⟩).1 ar ε r L _).2.2 V a ⟨σ, ⟨sp, loc⟩, iso⟩).1 ha
  have top : V.inertiaInvariantsKerMonodromy = ⊤ := eq_top_iff.2 fun y _ => Z.Form.FC.mem_inertiaInvariants_ker_monodromy₂.2 ⟨Z.Form.FC.mem_inv.1 (u.2 ▸ trivial), by simp [u.1]⟩
  have k : (V.ρ Φ ^ 1).charpolyRev = Z.ofRoots ((V.ρ Φ).charpoly.roots.map (· ^ 1)) := Polynomial.map_id.symm.trans (ArtinSoluble.Z.charpolyRev_pow (.id ℂ) _ 1)
  simp only [pow_one, Multiset.map_id', e Φ hΦ] at k
  simp only [Complex.ofReal_zero, neg_zero, Complex.cpow_zero, mul_one]
  have d : (V.ρ Φ).charpolyRev.eval t = (1 - t • V.ρ Φ).det := (RingHom.map_det (evalRingHom t) _).trans (congrArg _ (by
    ext i j; by_cases h : i = j <;> simp [h, mul_comm t]))
  rw [← k, d, ← LinearMap.det_toLin', ← LinearMap.det_conj _ (.ofTop _ top), map_sub, map_smul, Matrix.toLin'_one]
  rfl

theorem wt_eq {χ : ArtinGalois.Fam.Arith D} (m : ∀ τ, χ.m τ = 0) {φ} (h : ArtinGalois.Fam.HasWt (ArtinGalois.Fam.lamOf χ) φ)
    {π : Z.Form} (is : π.IsUnitaryFormOf φ) : π.wt = weights B := by
  obtain ⟨P, hP⟩ := π.exists_isCusp
  obtain ⟨pos, cu, odd, sp, k, hk, rfl⟩ := is
  have par : ∀ τ, ArtinGalois.Fam.parOf (ArtinGalois.Fam.lamOf χ) τ = (stepWeights B.b B.κ).map fun a => (2 * a, 0) := fun τ => by
    have : D.N = _ := B.hp
    simp only [ArtinGalois.Fam.parOf, stepWeights, Multiset.map_map]
    refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.nodup _) (Finset.nodup _) (fun a _ => (B.b - a.1 : ℤ)) (by simp; omega) (by simp [Fin.ext_iff])
      (fun a h => ?_) (by simp [ArtinGalois.Fam.RegularWeightTuple.a, ArtinGalois.Fam.lamOf, ArtinGalois.Fam.basic, m, mul_comm])
    have := Finset.mem_Icc.1 (Finset.mem_def.2 h)
    exact ⟨⟨(B.b - a).toNat, by omega⟩, Finset.mem_univ_val _, by dsimp only; omega⟩
  have key : ∀ σ : D.K →+* ℂ, P.inf σ = (weights B 1).val.map fun k : ℤ => (k : ℂ) - (0 : ℝ) := fun σ => by
    have cx : (InfinitePlace.mk σ).IsComplex :=
      ⟨σ, fun r => IsTotallyComplex.complexEmbedding_not_isReal _ (r.comp (IntermediateField.inclusion D.hEK).toRingHom), rfl⟩
    have := (complexParameter_iff₂ (φ := φ) pos P hP.1 (by cases cu; assumption) hP.2 ⟨_, cx⟩ ((stepWeights B.b B.κ).map fun a => (2 * a, 0))).1 (by
      obtain ⟨τ, a | a⟩ := above (InfinitePlace.mk σ).embedding
      · exact par τ ▸ (h _ cx τ).1 a
      · rw [← step_neg]; simpa [par] using (h _ cx τ).2 a)
    rw [weights, Multiset.toFinset_val, Multiset.Nodup.dedup (s := stepWeights _ _) ((Finset.nodup _).map (mul_left_injective₀ (by have := B.hκ; omega))),
      AutomorphicRepresentationsGL.Cusp.inf, dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 cx), ← this]
    split_ifs
    · simp [AutomorphicRepresentationsGL.pz]
    · rw [← step_neg]; simp [AutomorphicRepresentationsGL.antiholomorphicExponents, neg_div]
  exact funext fun g => Finset.val_injective (Multiset.map_injective (f := fun k : ℤ => (k : ℂ) - (0 : ℝ)) (fun a b => by simp) ((hP.inf _).symm.trans (key _)))

theorem t_mem {g} (h : g ∈ Gal D.K) (a b) : (A.t a)⁻¹ * g * A.t b ∈ Gal D.K := mul_mem (mul_mem (inv_mem (A.cos.1 a)) h) (A.cos.1 b)

variable {η : A.Wax →* (Qp B.p)ˣ}

theorem hasLog (hη : ∀ g, η g ^ B.p ^ n = 1) (g : Gal D.K) : HasLog ((A.Pol η g).map (algebraMap _ ℂ_[B.p])) fun n =>
    ∑ b, Set.indicator (Gal (D.K ⊔ A.M)) (fun g => (psiEta η g : ℂ_[B.p])) ((A.t b)⁻¹ * g.1 ^ n * A.t b) := by
  obtain ⟨r, e⟩ : ∃ r : Gal D.K →* Matrix (Fin B.p) (Fin B.p) (Qp B.p), ∀ g a b,
      r g a b = if (A.t a)⁻¹ * g * A.t b ∈ Gal (D.K ⊔ A.M) then psiEta η ((A.t a)⁻¹ * g * A.t b) else 0 := by
    have ch : Z.IsChar (Gal (D.K ⊔ A.M)) _ _ := Z.PadicHeckeCharacter.char_res (psiEta_char hη) fun g h => (mem_M_iff (mem_sup.1 h).1).1 h
    have ht : IsCosetReps (Gal D.K) (Gal (D.K ⊔ A.M)) A.t := ⟨fun _ h => (mem_sup.1 h).1, A.cos.1, A.cos.2.2, A.cos.2.1⟩
    let σ : MatRep (Gal (D.K ⊔ A.M)) Unit (Qp B.p) := (Matrix.scalar Unit).toMonoidHom.comp ⟨⟨fun g => psiEta η g, ch.one⟩, fun a b => ch.mul _ a.2 _ b.2⟩
    refine ⟨(Matrix.reindexRingEquiv (Qp B.p) (Equiv.prodPUnit.{0, 0} (Fin B.p))).toMonoidHom.comp (σ.induce ht), fun g a b => ?_⟩
    change σ.induce ht g (a, ()) (b, ()) = _
    rw [mul_assoc, MatRep.induce_apply, MatRep.extZero]; split_ifs <;> rfl
  have k : ∀ M {_ : Decidable (IsUnit M)}, r g = M → (if h : IsUnit M then h.unit else 1).val = r g := by
    rintro _ _ rfl; rw [dif_pos ((Group.isUnit g).map r)]; rfl
  have pol : A.Pol η g = (r g).charpolyRev := congrArg Matrix.charpolyRev (k _ (Matrix.ext fun i j => (e g i j).trans
    (if_congr (mem_M_iff (t_mem g.2 i j)) (by simp [psiEta, psi, ArtinGalois.Fam.F0.psiEta]) rfl)))
  refine (congrArg₂ HasLog ?_ (funext fun n => ?_)).mp
    ((LayerFamilies.hasLog_iff (s := fun n => ((r g).map (algebraMap _ ℂ_[B.p]) ^ n).trace)).2 ⟨Newton.coeff_zero _, Newton.newton _⟩)
  · ext i
    rw [pol, coeff_map]
    simp only [← Matrix.reverse_charpoly, coeff_reverse, Matrix.charpoly_natDegree_eq_dim]
    rw [Matrix.charpoly_map, coeff_map]
  · rw [← Matrix.map_pow, ← map_pow]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.diag, Matrix.map_apply, e, apply_ite (algebraMap _ _), map_zero]; exact if_congr .rfl rfl rfl

theorem isInd (smo : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (hι : ∀ z, Bz.ι (B.iC z) = algebraMap _ ℂ_[B.p] z) (hη : ∀ g, η g ^ B.p ^ n = 1) {f : RamanujanSelberg.G D.K D.N → ℂ}
    (key : ∀ (w : RamanujanSelberg.Pl D.K) P g a, (B.p : 𝓞 D.K) ∉ w.asIdeal → ArtinGalois.Fam.Lies P w → DworkFamily.St.IsFrob D.K P g → SatAt w f a → ArtinGalois.Fam.hp B a = A.Pol η g⁻¹) :
    ∃ α : Z.Form, α.G = Gal (D.K ⊔ A.M) ∧ (α.IsPadicAvatar Bz.ι fun g => (psiEta η g : ℂ_[B.p])) ∧ ∀ (π : Z.Form) (φ : RamanujanSelberg.G D.K D.N → ℂ), π.IsUnitaryFormOf φ →
      π.wt = weights B → (∀ᶠ v in Z.almostAll, ∃ a, SatAt (pl _ v) φ a ∧ SatAt (pl _ v) f a) → π.IsInd α := by
  obtain ⟨α, aG, av, ew, -⟩ := exists_padicAvatar₂ Bz hη
  refine ⟨α, aG, av, fun π φ is w sat => ?_⟩
  obtain ⟨gr, -, eu⟩ := euler_satAt smo is
  have sub : α.G ≤ π.G := by rw [aG, gr]; exact fun _ h => (mem_sup.1 h).1
  refine ⟨sub, LayerFamilies.ind_frob sub av (t := A.t) ?_ ?_ ?_ ?_, ?_⟩ <;> simp only [aG, gr, w]
  exacts [A.cos.1, A.cos.2.1, A.cos.2.2, by
    filter_upwards [sat, LayerFamilies.eventually_unr ((FrobeniusInertiaGalois₂.isOpen_Gal D.K).mem_nhds (Gal D.K).one_mem),
      (eventually_ne_atTop B.p).comap QPlace.char] with v ⟨a, s, s'⟩ hI hp φ hφ
    have m := (LayerFamilies.frob_mem (k := D.K) hφ hI _).2 dvd_rfl
    have e := key _ v.ideal _ a (fun k => hp (QPlace.char_eq_of_mem B.fp.out (natCast_mem_place_iff.1 k))) ⟨inferInstance, rfl⟩
      ⟨inv_mem m, by rw [LayerFamilies.qN_eq_absNorm_pl, LayerFamilies.absNorm_place, ← inv_pow]; exact LayerFamilies.frob_pow (v := v) (q := v.char) (g := φ⁻¹) hφ _⟩ s'
    rw [inv_inv] at e
    refine (congrArg (HasLog · _) ?_).mp (hasLog hη ⟨_, m⟩)
    rw [Z.Form.H, eu v a s, ← e]
    simp only [ArtinGalois.Fam.hp, Z.ofRoots, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_mul, map_C, map_X, ← hι, RingEquiv.apply_symm_apply], ew]

variable [ArtinGalois.Fam.CanP] {c : ArtinGalois.Fam.Coef B} {𝔊 : ArtinGalois.Fam.Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0}

theorem appr_unique (up : ArtinGalois.Fam.Up) (aS : ArtinGalois.Fam.WeightRingProperties) (aF : ArtinGalois.Fam.FamilyThroughAnchorTheorems) {χ χ' y Fs Fs'} (h : 𝓕.Appr χ y Fs) (h' : 𝓕.Appr χ' y Fs')
    (sp : ∀ᶠ m in NatHyperfilter, ArtinGalois.Aut.Sph (Fs m)) (sp' : ∀ᶠ m in NatHyperfilter, ArtinGalois.Aut.Sph (Fs' m)) :
    ∀ᶠ m in NatHyperfilter, ∀ᶠ v in Z.almostAll, ∃ a, SatAt (pl _ v) (Fs m) a ∧ SatAt (pl _ v) (Fs' m) a := by
  have e := fun g => (h.1.2.2.2.1 g).symm.trans (h'.1.2.2.2.1 g)
  obtain rfl := (aS B D c).2.2.2.2.1 χ χ' (MonoidHom.ext fun g => Units.ext (by simpa using e (g, 1))) (MonoidHom.ext fun g => Units.ext (by simpa using e (1, g)))
  obtain ⟨H, C, rfl, h0, -⟩ := up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, _, -, -, -, un, -⟩ := ((aF B D c H C 𝓕.can h0).2 φ0 𝓕).1
  obtain ⟨f, a, -⟩ := h.2.1
  obtain ⟨f', a', -⟩ := h'.2.1
  filter_upwards [(un χ (y.comp (algebraMap 𝓕.A 𝓕.TT)) h.1).2 Fs Fs' ⟨h.2.1, sp.and h.2.2⟩ ⟨h'.2.1, sp'.and h'.2.2⟩, a, a', sp, sp'] with m un a a' sp sp'
  rw [← un _ _ a.2 a'.2] at a'
  have fin : (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ m).Finite := D.S0.finite_toSet.union (by unfold Datum.AuxiliaryPlaceSet₂; split_ifs <;> exact Set.toFinite _)
  filter_upwards [tendsto_place_cofinite _ sp, tendsto_place_cofinite _ sp', tendsto_place_cofinite _ fin.compl_mem_cofinite] with v ⟨b, s⟩ ⟨b', s'⟩ off
  have off : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ m) (pl _ v) := fun ⟨u, hu, P, _, e1, e2⟩ => off <| by
    rwa [show pl D.F v = u from IsDedekindDomain.HeightOneSpectrum.ext ((congrArg (Ideal.under (𝓞 D.F)) e1).symm.trans e2)]
  have t := satAt a.1.1 sp s
  have t' := satAt a'.1.1 sp' s'
  suffices b = b' from ⟨b, t, this ▸ t'⟩
  rw [← roots_multiset_prod_X_sub_C b, ← roots_multiset_prod_X_sub_C b', Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, s.1, s'.1]
  refine congrArg _ (Finset.sum_congr rfl fun i le => ?_)
  obtain rfl | pos := i.eq_zero_or_pos
  · simp [Multiset.esymm]
  have le := Finset.mem_range_succ_iff.1 le
  rw [mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ?_)))
    (B.iC.symm.injective ((a.2.2 ⟨_, off⟩ i b pos le t).symm.trans (a'.2.2 ⟨_, off⟩ i b' pos le t')))]
  exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (pl D.K v).ne_bot))

theorem axis_ind (up : ArtinGalois.Fam.Up) (smo : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (aS : ArtinGalois.Fam.WeightRingProperties) (aF : ArtinGalois.Fam.FamilyThroughAnchorTheorems) (f4 : ArtinGalois.Fam.AxisCharacterTheorem) (anc : ArtinGalois.Fam.TwistedFormsAreAnchors)
    (a : ArtinGalois.Fam.Axis A 𝓕) (sd : ArtinGalois.Fam.Seed A c φ0) (hι : ∀ z, Bz.ι (B.iC z) = algebraMap _ ℂ_[B.p] z) {X : Z.Family Bz _ 𝓕.HeckeRingScalarExtension} (hX : 𝓕.IsZFam X)
    (hη : ∀ g, η g ^ B.p ^ n = 1) {e} (ev : A.EvI (c := c) η e) {y} (ext : 𝓕.Ext (e.comp a.α) y) : y ∈ X.pts ∧
    ∃ α : Z.Form, α.G = Gal (D.K ⊔ A.M) ∧ (α.IsPadicAvatar Bz.ι fun g => (psiEta η g : ℂ_[B.p])) ∧ ∀ᶠ m in NatHyperfilter, (X.π y m).IsInd α := by
  have fin : IsOfFinOrder η := isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos (B.p ^ n), MonoidHom.ext hη⟩
  obtain ⟨φ, hφ, -⟩ := f4 B D A η sd.1.1 sd.1.2 sd.2.1 fin
  obtain ⟨χ₀, -, -, ap⟩ := a.cl η e φ fin ev hφ
  have hy : y ∈ X.pts := hX.1.ge ⟨χ₀, _, ap.1, ext⟩
  obtain ⟨α, aG, av, ind⟩ := isInd smo hι hη (anc B D A η φ sd.1 sd.2.1 fin hφ).2.1
  obtain ⟨χ, x, Fs, ap', ext', is⟩ := hX.2.2.2 y hy
  obtain rfl : x = e.comp a.α := RingHom.ext fun t => (ArtinGalois.Fam.cstQ B.p).injective ((ext'.1 t).symm.trans (ext.1 t))
  obtain ⟨-, -, -, ex, un, -⟩ := aS B D c
  obtain ⟨χ', u, v, m0, -⟩ := ex χ.μ χ.δ ap'.1.2.1 χ.fδ
  obtain rfl := un _ _ u v
  obtain ⟨f, hf, -⟩ := ap'.2.1
  refine ⟨hy, α, aG, av, ?_⟩
  filter_upwards [is, hf, appr_unique up aS aF ap' ap (is.mono fun _ h => (euler_satAt smo (is_of h)).2.1) (.of_forall fun _ => hφ.2.1.1)] with m is hf
  exact ind _ _ (is_of is) (wt_eq m0 hf.1.2.2.1 (is_of is))

end ArtinSoluble.X.D9.InducedApproximants
