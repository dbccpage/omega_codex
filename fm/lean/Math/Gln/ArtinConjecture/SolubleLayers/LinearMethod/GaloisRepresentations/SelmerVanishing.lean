import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerVanishing.AxisExpansion
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerVanishing.FreeLevel
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.RegularVanishing
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K}
variable {X : ArtinSoluble.R.Slice D.toR} [X.Principal]

namespace SelmerVanishing

omit [X.Principal] in
theorem factor [IsDomain R] (F : 𝔸 D.B X.Λ S →+* Iwasawa (BoundaryRing D X.Λ) (Torus D.K.toSubgroup S.S))
    (hF : ∀ a, F (algebraMap X.Λ _ a) = algebraMap _ _ (algebraMap X.Λ (BoundaryRing D X.Λ) a))
    (G : Iwasawa (BoundaryRing D X.Λ) (Cl D.K.toSubgroup S.S) →+* R) (hG : ∀ a ∈ X.𝔓, G (algebraMap _ _ (algebraMap X.Λ (BoundaryRing D X.Λ) a)) = 0) :
    ∃ (G' : Iwasawa (BoundaryRing D X.Λ) (Torus D.K.toSubgroup S.S) →+* R) (y : 𝔸 D.B X.Λbar S →+* R),
      (∀ r, G' (Iwasawa.push _ (Torus.ofCl _ S.S) r) = G r) ∧ ∀ a, y (bar S X a) = G' (F a) := by
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa only [map_natCast] using hG _ X.p_mem)
  have := System.zpFinite S.level
  obtain ⟨G', e⟩ := System.exists_factor (Iwasawa.push_surjective (p := p) Torus.ofCl_surjective) G (by
    have : {g | Torus.ofCl D.K.toSubgroup S.S g = 1} = (CommGroup.torsion (Cl D.K.toSubgroup S.S)).topologicalClosure :=
      Set.ext fun g => QuotientGroup.eq_one_iff g
    rw [Iwasawa.ker_push (p := p), this, ← Subgroup.closure_eq (CommGroup.torsion _), Iwasawa.augIdeal_topologicalClosure (p := p)]
    refine Iwasawa.augIdeal_le.2 fun g hg => ?_
    obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) hg
    refine RingHom.mem_ker.2 (eq_zero_of_pow_eq_zero (n := p ^ n) ?_)
    rw [map_sub, sub_pow_char_pow, ← map_pow, ← map_pow, hn]; simp)
  rw [bar_eq]
  refine ⟨G', RingHom.liftOfSurjective _ ((S.edge D.B).spec_surjective (Ideal.Quotient.mk X.𝔓) Ideal.Quotient.mk_surjective) ⟨G'.comp F, ?_⟩, e,
    RingHom.liftOfSurjective_comp_apply _ _ _⟩
  rw [Edge.ker_spec_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, hF, ← hG a ha, ← e, AlgHom.commutes]

theorem π_alg (a) : (boundaryRingReduction X).π (algebraMap X.Λ _ a) = algebraMap X.Λbar _ (Ideal.Quotient.mk X.𝔓 a) := Edge.spec_algebraMap ..

structure IsShearedPoint (f : Iwasawa (BoundaryRing D X.Λbar) (Cl D.K.toSubgroup S.S) →+* R) (x : 𝔸 D.B X.Λbar S →+* R) : Prop where
  alg : ∀ a, x (algebraMap X.Λbar _ a) = f (algebraMap _ _ (algebraMap X.Λbar (BoundaryRing D X.Λbar) a))
  of : ∀ g, x (univ D.B X.Λbar S g) = f (algebraMap (BoundaryRing D X.Λbar) _ ((edgeΓ D).univ X.Λbar (D.toΓ g)).1) * f (Iwasawa.of _ (toCl _ S.S g))

omit [X.Principal] in
theorem toΓ_one {g} (h : toCl D.K.toSubgroup S.S g = 1) : D.toΓ g = 1 :=
  (congrArg ((D.TorusToGamma S.level.pPlaces_subset).comp (D.classGroupToMinusQuotient S.S)) h).trans (map_one _)

variable {f : Iwasawa (BoundaryRing D X.Λbar) (Cl D.K.toSubgroup S.S) →+* R} {x : 𝔸 D.B X.Λbar S →+* R}

omit [X.Principal] in
theorem IsShearedPoint.one (h : IsShearedPoint f x) {g} (e : toCl D.K.toSubgroup S.S g = 1) : x (univ D.B X.Λbar S g) = 1 := by
  rw [h.of, toΓ_one e, e]; simp only [map_one, Units.val_one, mul_one]

omit [X.Principal] in
theorem IsShearedPoint.near (h : IsShearedPoint f x) {z : PrimeSpectrum (BoundaryRing D X.Λbar)} (le : RingHom.ker f ≤ z.asIdeal.comap (Iwasawa.aug _ _)) (b) :
    D.Near (under z) ((axisRep S X b).map x) := by
  have n : D.Near (under z) ((X.V.map (x.comp (algebraMap X.Λbar _))).twist (chi x)) := by
    refine ⟨_, chi x, by rw [X.V_eq, D.V_map], fun a g e => ?_, S.S, S.level.toIsPrimeSet, fun g _ e => Units.ext (h.one e)⟩
    have e : x (algebraMap X.Λbar _ (X.θ a)) * x (univ D.B X.Λbar S g) = 1 := congrArg Units.val e
    rw [h.alg, h.of, ← f.map_mul, ← f.map_mul, ← f.map_one, ← sub_eq_zero, ← f.map_sub] at e
    have := Ideal.mem_comap.1 (le e)
    rw [map_sub, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, Iwasawa.aug_of, mul_one, map_one] at this
    refine ArtinSoluble.R.Setting.mem_ptKer.2 (Ideal.mem_comap.2 ?_)
    rwa [ArtinSoluble.R.Setting.PointWeights.bracket_apply, map_sub, map_mul, map_one]
  convert n.twist_ω (χ := D.branch R b) fun _ => D.branch_Kω b using 1
  ext g i j
  rw [axisRep_map]; simp [chi]; ring

theorem root_testPrime (b) (q : D.Probe) : (X.V.twist (D.branch _ b) q.φK).charpolyRev.eval 1 = 0 := by
  rw [MatRep.twist_apply, D.branch_Kω b (g := q.φK) (D.K1_le_Kω q.φ_mem_K1), X.V_eq, D.V_K1 _ (g := q.φK) q.φ_mem_K1, eval,
    System.eval₂_charpolyRev]
  exact Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by simp [Matrix.diagonal_apply, Matrix.one_apply]

theorem mapCoeff_euler_auxiliaryPrime_eq_zero (hX : HeckeLaws X) {b μ} (hμ : IsSys X b μ) {q : D.Probe} (n : q.w ∉ D.pR) (e : toCl D.K.toSubgroup S.S q.φK = 1) :
    Iwasawa.mapCoeff _ (boundaryRingReduction X).π (μ.euler S.S q.w q.φ) = 0 := by
  have r := root_testPrime (X := X) false q
  rw [MatRep.twist_apply, D.branch_false, MonoidHom.one_apply, Units.val_one, one_smul, ← hX.H_axis _ n _ q.isDeep.isFrob, eval_one_map] at r
  rw [System.euler, ← q.coe_φK, cl_coe, e, map_one, aeval_def, eval₂_at_one, hμ.H_eq _ n q.isDeep.deep q.φK q.isDeep.isFrob,
    D.branch_Kω b (g := q.φK) (D.K1_le_Kω q.φ_mem_K1), toΓ_one e, map_one, Units.val_one, one_mul, C_1, one_mul, comp_X, eval_one_map,
    Iwasawa.mapCoeff_algebraMap, π_alg, r, map_zero, map_zero]

variable (f) in
theorem exists_point [IsDomain R] {θ : Sys D X.Λ} {μ} (hs : θ.Shears μ) (hS : D.IsGoodModulus S.S) : ∃ x, IsShearedPoint f x ∧
    ∀ (T : Lev D.K) (k : S.S ⊆ T.S), (∀ w ∈ T.S \ S.S, w.IsDeep D.K) → ∀ {n} {Q : Fin n → Marked p} {G u v},
      System.IsArc Q (f.comp (Iwasawa.mapCoeff _ (boundaryRingReduction X).π)) k G u v → ∃ y : 𝔸 D.B X.Λbar T →+* PowerSeries R,
        (∀ a, (y a).constantCoeff = x (lower D.B k a)) ∧ G (μ.meas T.S) ∣ y (bar T X (θ.Θ T)) ∧
        ∀ g, ∃ c, y (univ D.B X.Λbar T g) = PowerSeries.C c * G (Iwasawa.of _ (cl D.K T.S g)) := by
  obtain ⟨F, low, -, hF⟩ := hs
  obtain ⟨-, alg, of⟩ := hF S hS.R_subset hS.deep
  have z : ∀ a ∈ X.𝔓, f.comp (Iwasawa.mapCoeff _ (boundaryRingReduction X).π) (algebraMap _ _ (algebraMap X.Λ (BoundaryRing D X.Λ) a)) = 0 := fun a ha => by
    rw [RingHom.comp_apply, Iwasawa.mapCoeff_algebraMap, π_alg, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero, map_zero, map_zero]
  obtain ⟨f', x, ef, ex⟩ := factor (F S) alg _ z
  have fa (a) : f' (algebraMap (BoundaryRing D X.Λ) _ a) = f (algebraMap _ _ ((boundaryRingReduction X).π a)) := by
    rw [← (Iwasawa.push _ (Torus.ofCl _ S.S)).commutes, ef, RingHom.comp_apply, Iwasawa.mapCoeff_algebraMap]
  refine ⟨x, ⟨Ideal.Quotient.mk_surjective.forall.2 fun a => ?_, fun g => ?_⟩, fun T k deep n Q G u v arc => ?_⟩
  · rw [← π_alg, ← fa, ← alg, ← ex, Fix.push_algebraMap]
  · have e : Ideal.Quotient.mk X.𝔓 (algebraMap ℤ_[p] X.Λ (D.sqrtEps g)) = 1 := by
      obtain ⟨c, hc⟩ : (p : ℤ_[p]) ∣ D.sqrtEps g - 1 := by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub,
          D.sqrtEps_spec.2.1, map_one, sub_self]
      rw [eq_add_of_sub_eq hc]; simp
    have := ex (univ D.B X.Λ S g)
    rwa [Fix.push_univ, of, map_mul, fa, Algebra.smul_def, map_mul, π_alg, e, map_one, one_mul, Edge.coe_univ, boundaryRing_pi_algebraMap, X.reduction_π,
      Iwasawa.mapCoeff_of, ← Torus.ofCl_toCl, ← Iwasawa.push_of (Torus.ofCl _ S.S), ef, RingHom.comp_apply, Iwasawa.mapCoeff_of] at this
  obtain ⟨as, alg, of⟩ := hF T (hS.R_subset.trans k) fun w m np => (em (w ∈ S.S)).elim (hS.deep w · np) fun a => deep w ⟨m, a⟩
  obtain ⟨G', y, eG, ey⟩ := factor (F T) alg G fun a ha => by rw [arc.alg, z a ha, map_zero]
  refine ⟨y, fun a => ?_, by rw [ey, ← eG]; exact map_dvd G' as.symm.dvd, fun g => by
    have := ey (univ D.B X.Λ T g)
    rw [Fix.push_univ, of, map_mul, ← (Iwasawa.push _ (Torus.ofCl _ T.S)).commutes, eG, arc.alg, ← Torus.ofCl_toCl,
      ← Iwasawa.push_of (Torus.ofCl _ T.S), eG, ← cl_coe] at this
    exact ⟨_, this⟩⟩
  obtain ⟨a, rfl⟩ := (T.edge D.B).spec_surjective (Ideal.Quotient.mk X.𝔓) Ideal.Quotient.mk_surjective a
  have := System.zpFinite T.level
  obtain ⟨r, hr⟩ := Iwasawa.push_surjective (p := p) Torus.ofCl_surjective (F T a)
  rw [← bar_eq, lower_bar, ex, ey, low, ← hr, eG, arc.const, ← ef, Iwasawa.push_push, Iwasawa.push_push]
  rfl

end SelmerVanishing

open SelmerVanishing in
theorem Laws.kills {θ : Bool → Sys D X.Λ} (h : Laws θ) {b μ} (hμ : IsSys X b μ) (hs : (θ b).Shears μ) : Kills μ := by
  intro S hS hc z hz k _ f ht le Z hZ
  obtain ⟨S, rfl⟩ : ∃ S' : Lev D.K, S'.S = S := ⟨⟨S, hS.toIsLevel⟩, rfl⟩
  obtain ⟨x, sh, arcs⟩ := SelmerVanishing.exists_point f hs hS.toIsGoodModulus
  let _ := (x.comp (algebraMap (Iwasawa X.Λbar (Torus D.K.toSubgroup S.S)) _)).toAlgebra
  have hW : ((axisRep S X (θ b).b).map x).IsRep (Iwasawa X.Λbar (Torus D.K.toSubgroup S.S)) S.S :=
    (isRep_axis S X _).map ⟨x, fun _ => rfl⟩
  have := System.zpFinite S.level
  obtain ⟨c, ind, H⟩ := SelmerVanishing.expands (h.isTrue b) hS.toIsGoodModulus hS.tame x fun _ => rfl
  obtain ⟨n, q, hq, new, line, M, ne⟩ := SelmerVanishing.exists_auxiliaryPrimes_of_indep hz (sh.near le _) (SelmerVanishing.tame hS.tame) hW hZ
    (fun v => hS.regular hc (toCl _ S.S) (D.classGroupToMinusQuotient S.S) (fun _ => rfl) f ht _ (fun g =>
      ⟨((edgeΓ D).univ X.Λbar (D.toΓ g)).1 • (X.V.twist (D.branch _ (θ b).b) g).map (algebraMap X.Λbar _), by
        rw [axisRep_map]; ext i j
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, RingHom.comp_apply, sh.alg, sh.of, map_mul]; ring⟩) _) ind
  obtain ⟨T, hT, sub, free, rest⟩ := SelmerVanishing.exists_free hz (sh.near le _) hW S.level new
  have φK (i) : inK D.K.toSubgroup (q i).φ = (q i).φK := inK_of_mem _
  obtain ⟨u, ex⟩ := H n _ _ new line (fun i => φK i ▸ sh.one (hq i).2.2) (fun i => φK i ▸ root_testPrime _ _) ⟨T, hT⟩ sub rest M
  have k0 := Set.subset_union_left.trans sub
  obtain ⟨G, arc, -, Gφ⟩ := free.exists_arc hT k0 (f.comp (Iwasawa.mapCoeff _ (boundaryRingReduction X).π)) 1 0
  obtain ⟨y, y0, ⟨t, dvd⟩, yg⟩ := arcs ⟨T, hT⟩ k0 (fun w m => by
    by_cases a : w ∈ primes D.K fun i => (q i).toMarked
    · obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 a
      exact (q i).isDeep.deep.smul hg
    · exact (rest w ⟨m.1, fun o => o.elim m.2 a⟩).1) arc
  have same {g} (m : g ∈ D.K.toSubgroup) (e : cl D.K S.S g = 1) :
      y (univ D.B X.Λbar ⟨T, hT⟩ (inK D.K g)) = G (Iwasawa.of _ (cl D.K T g)) := by
    obtain ⟨a, ha⟩ := yg ⟨g, m⟩
    have := congrArg PowerSeries.constantCoeff ha
    rw [y0, Fix.push_univ, sh.one (by rw [← cl_coe]; exact e), map_mul, arc.const, System.lower_of, e, map_one, map_one, mul_one,
      PowerSeries.constantCoeff_C] at this
    rw [inK_of_mem m, ha, ← this, map_one, one_mul]
  have cφ (i) : cl D.K S.S (q i).φ = 1 := by rw [← (q i).coe_φK, cl_coe, (hq i).2.2]
  have lτ (i) := arc.lead_tau (i := i) (q i).isDeep (new.not_mem i)
  have lead := ex.lead y y0 (x := 1) (y := 0) (fun i => by
    simpa only [map_sub, map_one, same (q i).isDeep.isTau.1.2 (System.cl_tau (q i).isDeep (new.not_mem i))] using lτ i)
    fun i => ⟨0, by rw [map_sub, same (q i).isDeep.isFrob.1 (cφ i), Gφ, cφ]; simp, rfl⟩
  classical
  let e : Fin n ≃ Finset.univ.image q := .ofBijective (fun i => ⟨q i, by simp⟩)
    ⟨fun i j h => new.inj i j 1 (one_mem _) (by simp [Subtype.mk.inj h]), fun a => (Finset.mem_image.1 a.2).imp fun _ h => Subtype.ext h.2⟩
  refine ⟨Finset.univ.image q, ⟨?_, fun a _ => a.split_of_isAnticyclotomic ArtinSoluble.R.Setting.Layer.isAnticyclotomic_top⟩,
    Finset.forall_mem_image.2 fun i _ => hq i, ?_⟩
  · simp only [Finset.forall_mem_image]
    exact fun i _ j _ ⟨g, hg, h⟩ => congrArg q (new.inj i j g hg h)
  rintro _ hd rfl
  have zero := (hd.reindex e T k0 hT fun i => sub (System.mem_add i)).lead G arc.const lτ fun i => arc.lead_euler (i := i) (by
    rw [RingHom.comp_apply, mapCoeff_euler_auxiliaryPrime_eq_zero h.toHeckeLaws hμ
      (fun m => new.not_mem i (Set.union_subset hS.pPlaces_subset hS.R_subset m)) (hq i).2.2, map_zero])
  rw [dvd] at lead
  have := lead.unique (zero.mul (.zero t))
  rw [Expansion.form_eq_single (X := 1) (Y := 0) _ .univ (by simp) fun _ _ => rfl] at this
  simp only [Expansion.form, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero] at this
  exact ne (by simpa [Expansion.mono, Units.smul_def] using this)

end ArtinSoluble.L.Rep
