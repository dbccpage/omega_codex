import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.InitialFormBaseChange
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
  {X : Z.Family Bz K G.fam.HeckeRingScalarExtension} {X' : Z.Family Bz K' G'.fam.HeckeRingScalarExtension}
variable (hF : FamilyTheorems) (hM : AuxiliaryFamilyStatements) {l : DatumLiesOver G.D G'.D} {f : G'.fam.TT →+* G.fam.TT} {j : G'.fam.HeckeRingScalarExtension →+* G.fam.HeckeRingScalarExtension}

include hM in
theorem euler_sat {k : DworkFamily.St.Fld} [NumberField k] {n} {φ : RamanujanSelberg.G k n → ℂ} {π : Z.Form} (h : π.IsUnitaryFormOf φ) :
    π.G = k.fixingSubgroup ∧ ArtinGalois.Aut.Sph φ ∧ ∀ v a, RamanujanSelberg.Sat (pl k v) φ a → π.euler (π.pl v) = Z.ofRoots a := by
  have ev := @Z.Form.IsPar.eval_euler π
  have ex := π.exists_isPar
  obtain ⟨pos, cu, odd, sp, wt, inf, rfl⟩ := h
  refine ⟨rfl, sp, fun v a ha => Polynomial.funext fun t => ?_⟩
  obtain ⟨V, hV⟩ := ex (pl k v)
  obtain ⟨Φ, hΦ⟩ := Z.Form.FC.exists_frob (LocalCorrespondence.lf (pl k v))
  refine (ev hV hΦ t).trans ?_
  obtain ⟨ar, ε, r, σ, L, loc, iso⟩ := hV
  obtain ⟨u, e⟩ := (((hM.ins.smo k n φ pos ⟨cu, sp⟩).1 ar ε r L _).2.2 V a ⟨σ, ⟨sp, loc⟩, iso⟩).1 (satAt cu sp ha)
  have top : V.inertiaInvariantsKerMonodromy = ⊤ := eq_top_iff.2 fun y _ => Z.Form.FC.mem_inertiaInvariants_ker_monodromy₂.2 ⟨Z.Form.FC.mem_inv.1 (u.2 ▸ trivial), by simp [u.1]⟩
  have k : (V.ρ Φ ^ 1).charpolyRev = Z.ofRoots ((V.ρ Φ).charpoly.roots.map (· ^ 1)) := Polynomial.map_id.symm.trans (ArtinSoluble.Z.charpolyRev_pow (.id ℂ) _ 1)
  simp only [pow_one, Multiset.map_id', e Φ hΦ] at k
  simp only [Complex.ofReal_zero, neg_zero, Complex.cpow_zero, mul_one]
  have d : (V.ρ Φ).charpolyRev.eval t = (1 - t • V.ρ Φ).det := (RingHom.map_det (evalRingHom t) _).trans (congrArg _ (by
    ext i j; by_cases h : i = j <;> simp [h, mul_comm t]))
  rw [← k, d, ← LinearMap.det_toLin', ← LinearMap.det_conj _ (.ofTop _ top), map_sub, map_smul, Matrix.toLin'_one]
  rfl

section
variable {O W P Q R : Type} [CommRing O] [CommRing W] [CommGroup P] [CommGroup Q] [CommGroup R] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
open ArtinGalois.Fam (iwasawaAlgebraMap)

theorem iwasawaAlgebraMap_id (ν : P →* Q) (h : Continuous ν) (s) : iwasawaAlgebraMap (.id O) ν h s = Iwasawa.push O ⟨ν, h⟩ s := by simp [iwasawaAlgebraMap]

theorem push_coeff (f : O →+* W) (ν : P →* Q) (h : Continuous ν) (s) :
    Iwasawa.push W ⟨ν, h⟩ (Iwasawa.mapCoeff _ f s) = Iwasawa.mapCoeff _ f (iwasawaAlgebraMap (.id O) ν h s) := by
  rw [iwasawaAlgebraMap_id]; first | rw [Iwasawa.push_mapCoeff] | rw [Iwasawa.mapCoeff_push]

theorem iwasawaAlgebraMap_comp {ν : Q →* R} {ν' : P →* Q} {ν'' : P →* R} (h : Continuous ν) (h' : Continuous ν') (h'' : Continuous ν'') (e : ν'' = ν.comp ν') (s) :
    iwasawaAlgebraMap (.id O) ν h (iwasawaAlgebraMap (.id O) ν' h' s) = iwasawaAlgebraMap (.id O) ν'' h'' s := by
  subst e; rw [iwasawaAlgebraMap_id, iwasawaAlgebraMap_id, iwasawaAlgebraMap_id, Iwasawa.push_push]; rfl
end

theorem exists_isLinearExtensionOverW (h : IsFamilyBaseChangeMap G'.fam G.fam l f) : ∃ j, IsLinearExtensionOverW G G' f j ∧
    ∀ s, j (G'.fam.sW s) = G.fam.sW (ArtinGalois.Fam.iwasawaAlgebraMap (.id _) l.ν l.cont s) := by
  have lift : ∀ {S A W T : Type} [CommRing S] [CommRing A] [CommRing W] [CommRing T] [Algebra S A] [Algebra S W] (a : A →+* T) (w : W →+* T),
      (∀ s : S, w (algebraMap _ _ s) = a (algebraMap _ _ s)) → ∃ j : TensorProduct S A W →+* T, (∀ x, j (x ⊗ₜ 1) = a x) ∧ ∀ x, j (1 ⊗ₜ x) = w x :=
    fun {S A W T} _ _ _ _ _ _ a w e => letI := (a.comp (algebraMap S A)).toAlgebra
      ⟨(Algebra.TensorProduct.productMap (R := S) ⟨a, fun _ => rfl⟩ ⟨w, e⟩).toRingHom, by simp, by simp⟩
  obtain ⟨j, a, b⟩ := lift (S := WeightDiamondIwasawaAlgebra G'.D c) (W := SrW G'.D c) (G.fam.toW.comp f) (G.fam.sW.comp (Iwasawa.push c.WW ⟨l.ν, l.cont⟩).toRingHom) fun s => by
    rw [RingHom.comp_apply, RingHom.comp_apply, h.1.1]
    exact (congrArg G.fam.sW (push_coeff (ArtinGalois.Fam.oW c) l.ν l.cont s)).trans (Algebra.TensorProduct.tmul_one_eq_one_tmul (l.sm c s)).symm
  exact ⟨j, ⟨a, fun w => (b _).trans (congrArg G.fam.sW (AlgHom.commutes _ w))⟩, fun s => (b s).trans (congrArg G.fam.sW (iwasawaAlgebraMap_id l.ν l.cont s).symm)⟩

theorem powRoots (h : IsFamilyBaseChangeMap G'.fam G.fam l f) (hK : ∀ g, g ∈ K ↔ toAbsoluteGalois B.p g ∈ Gal G.D.K) (hK' : ∀ g, g ∈ K' ↔ toAbsoluteGalois B.p g ∈ Gal G'.D.K)
    {v : ℕ → QPlace} (off : Off G.D fun n => pl _ (v n)) {k : Type} [Field k] [IsAlgClosed k] (y : G.fam.TT →+* k) :
    ∃ (e : ℕ) (a : Multiset k), e ≠ 0 ∧ e = (Place.ofSeq B.p v).resDeg K' / (Place.ofSeq B.p v).resDeg K ∧
      (Place.ofSeq B.p v).resDeg K ∣ (Place.ofSeq B.p v).resDeg K' ∧ (G.fam.FamilyHeckePolynomial fun n => pl _ (v n)).map y = Z.ofRoots a ∧
      (G'.fam.FamilyHeckePolynomial fun n => pl _ (v n)).map (y.comp f) = Z.ofRoots (a.map (· ^ e)) := by
  have r := ((fieldSeq hK).resDeg v).and ((fieldSeq hK').resDeg v)
  have d : ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.LiesOverWithResidueDegree (pl G'.D.K (v n)) (pl G.D.K (v n)) ((Place.ofSeq B.p v).resDeg K' / (Place.ofSeq B.p v).resDeg K) :=
    r.mono fun n a => a.1 ▸ a.2 ▸ ovDeg (K_le l) _
  obtain ⟨α, a, b⟩ := h.1.2 _ _ _ ((off_iff l v).2 off) off d k y
  obtain ⟨n, r, d⟩ := (r.and d).exists
  exact ⟨_, Finset.univ.val.map α, deg_ne d, rfl, r.1 ▸ r.2 ▸ Z.resDeg_dvd (IntermediateField.fixingSubgroup_antitone (K_le l)) _,
    by rw [a, Z.ofRoots, Multiset.map_map]; rfl, by rw [← Polynomial.map_map, b, Z.ofRoots, Multiset.map_map, Multiset.map_map]; rfl⟩

include hF hM

variable (l) in
theorem exists_baseChangeMap : ∃ f, IsFamilyBaseChangeMap G'.fam G.fam l f := by
  have o := fun G : Ground Δ c => (((hF.f10_1 B _ _ c _ G.seed).2 _ G.fam.can).2 G.fam).1
  obtain ⟨-, ⟨⟨-, -, -, un, hU, -⟩, -⟩, -, -, na, -⟩ := G'.fam.anc
  refine (((hF.f9_1 B _ c _ _ G.fam G'.D l (fun v' u h => ?_) G'.fam.ok.1 G'.fam.ok.2 G'.φ0 (seed_baseChange hM (K_le l)) hU
    (by simpa [Datum.AuxiliaryPlaceSet₂] using un) na).2 _ G'.fam.can).2 G'.fam fun g => by rw [(o G).1, (o G').1]; rfl).exists
  obtain ⟨v, rfl⟩ := place_surjective₃ v'
  rw [(place_lies_over_iff l.hF).1 h, s0p, s0p]; exact id

variable (G) in
theorem points : (∀ h, h ≠ 0 → ∃ χ x Fs, G.fam.Appr χ x Fs ∧ x h ≠ 0) ∧
    ∀ χ x x', G.fam.Cl χ x → G.fam.Cl χ x' → (∀ w, Off G.D w → (G.fam.FamilyHeckePolynomial w).map x = (G.fam.FamilyHeckePolynomial w).map x') → x = x' := by
  obtain ⟨D, _, A, _, _, 𝔊, φ, _, 𝓕, _⟩ := G
  obtain ⟨H, C, rfl, h, -⟩ := hF.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, -, -, -, -, a, -, -, -, b⟩ := (hM.fake B D c H C 𝓕.can h).2 φ 𝓕
  exact ⟨a, b⟩

theorem appr_unique {D : Datum B} {𝔊 : ArtinGalois.Fam.Loci D c} {φ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ} {χ χ' x Fs Fs'} (a : 𝓕.Appr χ x Fs) (b : 𝓕.Appr χ' x Fs')
    (s : ∀ᶠ n in NatHyperfilter, ArtinGalois.Aut.Sph (Fs n)) (s' : ∀ᶠ n in NatHyperfilter, ArtinGalois.Aut.Sph (Fs' n)) :
    ∀ᶠ n in NatHyperfilter, ∀ᶠ v in Z.almostAll, ∀ a, RamanujanSelberg.Sat (pl _ v) (Fs n) a → RamanujanSelberg.Sat (pl _ v) (Fs' n) a := by
  obtain ⟨H, C, rfl, h, -⟩ := hF.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨⟨-, -, -, -, _, -, -, -, u, -⟩, -⟩ := (hM.fake B D c H C 𝓕.can h).2 φ 𝓕
  have e := fun g => (a.1.2.2.2.1 g).symm.trans (b.1.2.2.2.1 g)
  obtain rfl := (hM.weights B D c).2.2.2.2.1 χ χ' (MonoidHom.ext fun g => Units.ext (by simpa using e (g, 1)))
    (MonoidHom.ext fun g => Units.ext (by simpa using e (1, g)))
  have u := (u χ (x.comp (algebraMap 𝓕.A _)) a.1).2 Fs Fs' ⟨a.2.1, s.and a.2.2⟩ ⟨b.2.1, s'.and b.2.2⟩
  obtain ⟨f, hf, -⟩ := a.2.1
  obtain ⟨f', hf', -⟩ := b.2.1
  filter_upwards [u, hf, hf', s, s'] with n u hf hf' s s'
  have fin : (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n).Finite := D.S0.finite_toSet.union (by unfold Datum.AuxiliaryPlaceSet₂; split_ifs; exacts [Set.finite_empty, Set.finite_range _])
  filter_upwards [tendsto_place_cofinite _ s', tendsto_place_cofinite _ fin.compl_mem_cofinite] with v ⟨b, hb⟩ off a ha
  suffices a = b from this ▸ hb
  rw [← roots_multiset_prod_X_sub_C a, ← roots_multiset_prod_X_sub_C b, Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ha.1, hb.1]
  refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
  obtain rfl | i0 := i.eq_zero_or_pos
  · simp [Multiset.esymm]
  have e := hf.2.2 ⟨pl _ v, mt in_place_iff_place_mem.1 off⟩ i a i0 (Finset.mem_range_succ_iff.1 hi) (satAt hf.1.1 s ha)
  rw [u _ _ hf.2 hf'.2, hf'.2.2 _ i b i0 (Finset.mem_range_succ_iff.1 hi) (satAt hf'.1.1 s' hb)] at e
  have q : 0 < RamanujanSelberg.q (pl D.K v) := Nat.cast_pos.2 (HeightOneSpectrum.one_lt_absNorm (pl D.K v)).le
  rw [mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 q).ne')) (B.iC.symm.injective e)]

omit hF hM in
theorem ne_zero {h : G.fam.A} (n : G.fam.x0 h ≠ 0) : algebraMap _ G.fam.TT h ≠ 0 := fun e =>
  n (by rw [(IsFractionRing.to_map_eq_zero_iff (K := FractionRing G.fam.A) (x := h)).1 (congrArg Subtype.val e), map_zero])

theorem onOpen (h : IsFamilyBaseChangeMap G'.fam G.fam l f) (hj : IsLinearExtensionOverW G G' f j) (hX : X.IsClassicalPointFamily G.fam) (hX' : X'.IsClassicalPointFamily G'.fam) :
    X.OnOpen X' j Z.Form.IsBC := by
  obtain ⟨d, d0, hd⟩ := h.2.2.2
  obtain ⟨_, -, -, -, ex, -⟩ := hF.f8_0 B _ c _ _ G.fam
  refine ⟨G.fam.toW (algebraMap _ _ d), mem_nonZeroDivisors_of_ne_zero fun e => ?_, fun y hy n => ?_⟩
  · obtain ⟨χ, x, _, a, n⟩ := (points G hF hM).1 _ (ne_zero d0)
    obtain ⟨y, hy, -⟩ := ex χ x a.1
    exact n ((ArtinGalois.Fam.cstQ B.p).injective (by rw [← hy.1, e, y.map_zero, RingHom.map_zero]))
  obtain ⟨χ, x, Fs, ext, ap, is⟩ := hX.forms y hy
  obtain ⟨χ', Fs', ap', bc⟩ := hd χ x Fs ap fun e => n (by rw [ext.1, e, RingHom.map_zero])
  have ext' : G'.fam.Ext (x.comp f) (y.comp j) := ⟨fun t => (congrArg y (hj.toW t)).trans (ext.1 _), fun w => (congrArg y (hj.const w)).trans (ext.2 w)⟩
  have mem : y.comp j ∈ X'.pts := hX'.pts ▸ ⟨χ', _, ap'.1, ext'⟩
  obtain ⟨χ'', x', Fs'', ext'', ap'', is'⟩ := hX'.forms _ mem
  obtain rfl : x' = x.comp f := RingHom.ext fun t => (ArtinGalois.Fam.cstQ B.p).injective ((ext''.1 t).symm.trans (ext'.1 t))
  refine ⟨mem, ?_⟩
  filter_upwards [is, is', bc, appr_unique hF hM ap' ap'' (bc.mono fun _ h => h.2.2.2.1) (is'.mono fun _ h => (euler_sat hM h).2.1)] with n is is' bc u
  obtain ⟨g, sp, e⟩ := euler_sat hM is
  obtain ⟨g', -, e'⟩ := euler_sat hM is'
  constructor <;> rw [g, g']
  · exact IntermediateField.fixingSubgroup_antitone (K_le l)
  filter_upwards [u, tendsto_place_cofinite _ sp, tendsto_place_cofinite _ bc.2.2.2.2] with v u ⟨a, ha⟩ bc
  exact ⟨a, e v a ha, e' v _ (u _ (bc _ _ a (ovDeg (K_le l) v) ha))⟩

theorem baseChangeMap_trans {l' : DatumLiesOver G'.D G''.D} {l'' : DatumLiesOver G.D G''.D} {f' f''} (h : IsFamilyBaseChangeMap G'.fam G.fam l f) (h' : IsFamilyBaseChangeMap G''.fam G'.fam l' f')
    (h'' : IsFamilyBaseChangeMap G''.fam G.fam l'' f'') (e : l''.ν = l.ν.comp l'.ν) : f'' = f.comp f' := by
  choose K hK using fun G : Ground Δ c => (⟨OpenSubgroup.comap (toAbsoluteGalois B.p).toMonoidHom (toAbsoluteGalois B.p).continuous ⟨_, FrobeniusInertiaGalois₂.isOpen_Gal G.D.K⟩,
    fun _ => .rfl⟩ : ∃ K : LimitField B.p, ∀ g, g ∈ K ↔ toAbsoluteGalois B.p g ∈ Gal G.D.K)
  obtain ⟨d, d0, hd⟩ := h.2.2.2
  obtain ⟨d', d0', hd'⟩ := h'.2.2.2
  obtain ⟨d'', d0'', hd''⟩ := h''.2.2.2
  obtain ⟨x0, hx0, -⟩ := (hF.f9_2b B _ c _ _ G.fam (((hF.f10_1 B _ _ c _ G.seed).2 _ G.fam.can).2 G.fam).1).2.1
  have n' : f (algebraMap _ _ d') ≠ 0 := fun e => d0' (by rw [← show _ = _ from h.2.2.1 x0 hx0]; exact (congrArg x0 e).trans x0.map_zero)
  refine RingHom.ext fun t => sub_eq_zero.1 (by_contra fun n => ?_)
  obtain ⟨χ, x, Fs, a, n⟩ := (points G hF hM).1 _ (mul_ne_zero (mul_ne_zero n n') (mul_ne_zero (ne_zero d0) (ne_zero d0'')))
  simp only [x.map_mul, mul_ne_zero_iff] at n
  obtain ⟨_, _, a1, -⟩ := hd _ _ _ a n.2.1
  obtain ⟨_, _, a2, -⟩ := hd' _ _ _ a1 n.1.2
  obtain ⟨χ'', _, a3, -⟩ := hd'' _ _ _ a n.2.2
  have s : ((x.comp f).comp f').comp (algebraMap (WeightDiamondIwasawaAlgebra G''.D c) _) = (x.comp f'').comp (algebraMap _ _) := RingHom.ext fun s => by
    simp only [RingHom.comp_apply]
    rw [h'.1.1, h.1.1, h''.1.1]
    exact congrArg (fun s => x (algebraMap (WeightDiamondIwasawaAlgebra G.D c) _ s)) (iwasawaAlgebraMap_comp l.cont l'.cont l''.cont e s)
  refine n.1.1 ((x.map_sub ..).trans (sub_eq_zero.2 (RingHom.congr_fun
    ((points G'' hF hM).2 χ'' (x.comp f'') ((x.comp f).comp f') a3.1 ⟨a2.1.1, a3.1.2.1, s ▸ a3.1.2.2⟩ fun w off => ?_) t)))
  obtain ⟨v, rfl⟩ := place_surjective₃.comp_left w
  obtain ⟨_, a, -, rfl, dv, a1, a2⟩ := powRoots h (hK _) (hK _) ((off_iff l'' v).1 off) x
  obtain ⟨_, b, b0, rfl, dv', b1, b2⟩ := powRoots h' (hK _) (hK _) ((off_iff l' v).1 off) (x.comp f)
  obtain ⟨_, z, z0, rfl, -, z1, z2⟩ := powRoots h'' (hK _) (hK _) ((off_iff l'' v).1 off) x
  refine z2.trans (.trans ?_ b2.symm)
  rw [Z.ofRoots_pow_congr (z1.symm.trans a1) z0, Z.ofRoots_pow_congr (b1.symm.trans a2) b0, Multiset.map_map]
  simp only [Function.comp_def, ← pow_mul', Nat.div_mul_div dv' dv]

end ArtinSoluble.Main.LayerFamilies
