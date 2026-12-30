import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
set_option autoImplicit false
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL IsLev dbl)
open AutomorphicCohomology (TS principalLevel₂ IsSph ActsAsSphericalHeckeOperator)
open AutomorphicCohomology.DoubleCosetOrbitIsotypic (cmp_loc cmp_loc_ne)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.l1a
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}
theorem gl_ext {g g' : GLa E N} (h : ∀ w, localComponentGL w g = localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL (Fin N) (Fv E w) => x.val a b) (h w))
theorem comm_of {w : Pl E} {y : GLa E N} (hy : localComponentGL w y = 1) (h : GL (Fin N) (Fv E w)) : Commute y (localToAdelicGL w h) := by
  refine gl_ext fun u => ?_
  rw [map_mul, map_mul]
  by_cases e : u = w
  · subst e; rw [hy, one_mul, mul_one]
  · rw [cmp_loc_ne e, one_mul, mul_one]
theorem loc_comm {w u : Pl E} (h : u ≠ w) (a : GL (Fin N) (Fv E w)) (b : GL (Fin N) (Fv E u)) :
    Commute (localToAdelicGL w a) (localToAdelicGL u b) := comm_of (cmp_loc_ne h a) b
theorem mem_prod {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} {g : GLa E N} :
    g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp [prodGL, Subgroup.mem_iInf]
theorem loc_mem {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} {w : Pl E} {x : GL (Fin N) (Fv E w)} (h : x ∈ J w) :
    localToAdelicGL w x ∈ prodGL J := mem_prod.2 fun u => by
  by_cases e : u = w
  · subst e; rwa [cmp_loc]
  · rw [cmp_loc_ne e]; exact one_mem _
theorem fac {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} (w : Pl E) : ∀ x ∈ prodGL J, ∃ k, localToAdelicGL w k ∈ prodGL J ∧
    ∀ h, Commute (x * (localToAdelicGL w k)⁻¹) (localToAdelicGL w h) := fun x hx =>
  ⟨localComponentGL w x, loc_mem (mem_prod.1 hx w), fun h => comm_of (by rw [map_mul, map_inv, cmp_loc, mul_inv_cancel]) h⟩
theorem ideal_hecke {S G : Type} [CommRing S] [Group G] (L : Level S G) {t} (h : t ∈ L.ideal) : t ∈ L.hecke :=
  fun x _ => L.ideal.mul_mem_left x h
theorem comm_congr {S G : Type} [CommRing S] [Group G] (L : Level S G) {h h' d d' : MonoidAlgebra S G} (m : h ∈ L.hecke)
    (m' : h' ∈ L.hecke) (c : h * h' - h' * h ∈ L.ideal) (e : h - d ∈ L.ideal) (e' : h' - d' ∈ L.ideal) :
    d * d' - d' * d ∈ L.ideal := by
  have key : d * d' - d' * d = (h * h' - h' * h) - h * (h' - d') - (h - d) * h' + (h - d) * (h' - d') + h' * (h - d) +
      (h' - d') * h - (h' - d') * (h - d) := by noncomm_ring
  rw [key]
  exact sub_mem (add_mem (add_mem (add_mem (sub_mem (sub_mem c (L.ideal.mul_mem_left _ e')) (m' _ e))
    (L.ideal.mul_mem_left _ e')) (L.ideal.mul_mem_left _ e)) (m _ e')) (L.ideal.mul_mem_left _ e)
theorem orb_fin (v : Pl E) (δ : GL (Fin N) (Fv E v)) (hd : ∀ i j, i ≠ j → δ.val i j = 0) :
    (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (δ : GL (Fin N) (Fv E v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N))).Finite := by
  have hl : ArithmeticGroupCohomology.IsLocLev (Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) (fun _ _ => 0) := Or.inl ⟨ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm, rfl⟩
  have dm : ArithmeticGroupCohomology.IsDom (Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) δ := ⟨hd, Or.inl ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm⟩
  obtain ⟨f1, -⟩ := ArithmeticGroupCohomology.locComm E v N ℂ _ _ hl δ δ dm dm
  obtain ⟨X, hX⟩ := ArithmeticGroupCohomology.LevelIdealQuotient.reps_ex _ δ f1
  exact ArithmeticGroupCohomology.LevelIdealQuotient.orbit_fin (Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) hX
theorem dbl_map {G H : Type} [Group G] [Group H] (j : H →* G) (K : Subgroup H) (δ : H)
    (hf : (MulAction.orbit K (δ : H ⧸ K)).Finite) :
    dbl ℂ j K δ = MonoidAlgebra.mapDomain j (dbl ℂ (MonoidHom.id H) K δ) :=
  AutomorphicCohomology.DoubleCosetOrbitIsotypic.dbl_map j K δ (AutomorphicCohomology.DoubleCosetOrbitIsotypic.orbit_quotient_eq_doubleCoset K δ ▸ hf)
theorem mapDomain_mul_comm₄ {S G H H' : Type} [CommRing S] [Group G] [Group H] [Group H'] (j : H →* G) (j' : H' →* G)
    (hc : ∀ h h', Commute (j h) (j' h')) (t : MonoidAlgebra S H) (t' : MonoidAlgebra S H') :
    MonoidAlgebra.mapDomain j t * MonoidAlgebra.mapDomain j' t' = MonoidAlgebra.mapDomain j' t' * MonoidAlgebra.mapDomain j t := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, add_mul, mul_add, ha, hb]
  | single h c =>
    induction t' using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, add_mul, mul_add, ha, hb]
    | single h' c' =>
      simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, (hc h h').eq, mul_comm c]
theorem heckeElement_offDiag_eq_zero (v : Pl E) (k : ℕ) : ∀ i j, i ≠ j → (UnitaryTraceFormula.tk v N k).val i j = 0 := fun i j h => by
  show Matrix.diagonal _ i j = 0
  exact Matrix.diagonal_apply_ne _ h
theorem level_eq {S G : Type} [CommRing S] [Group G] (R : Level S G) (K : Subgroup G) (hK : R.K = K)
    (hχ : ∀ k, R.χ k = 1) : R = Level.triv S K := by
  obtain ⟨K', χ⟩ := R
  obtain rfl : K' = K := hK
  show _ = Level.mk _ 1
  congr 1
  exact MonoidHom.ext hχ
theorem res_triv {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} {v : Pl E} (hJ : J v = SymplecticTransfer.IntegralGLSubgroup v (Fin N)) :
    (Level.triv ℂ (prodGL J)).res (localToAdelicGL v) = Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) := by
  have hk : Subgroup.comap (localToAdelicGL v) (prodGL J) = SymplecticTransfer.IntegralGLSubgroup v (Fin N) := by
    ext x
    refine ⟨fun h => ?_, fun h => loc_mem (hJ ▸ h)⟩
    have := mem_prod.1 (Subgroup.mem_comap.1 h) v
    rwa [cmp_loc, hJ] at this
  refine level_eq _ _ hk fun k => rfl
theorem place (J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))) (v : Pl E) (hJ : J v = SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (k k' : ℕ) :
    dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k) ∈ (Level.triv ℂ (prodGL J)).hecke ∧
    dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k) * dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k') -
      dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k') * dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k)
        ∈ (Level.triv ℂ (prodGL J)).ideal := by
  obtain ⟨g1, g2, -⟩ := ArithmeticGroupCohomology.locGlob ℂ _ _ (Level.triv ℂ (prodGL J)) (localToAdelicGL v) (fac v)
  rw [res_triv hJ] at g1 g2
  set Lk : Level ℂ (GL (Fin N) (Fv E v)) := Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) with hLk
  have hl : ArithmeticGroupCohomology.IsLocLev Lk (fun _ _ => 0) := Or.inl ⟨ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm, rfl⟩
  have dm : ∀ t : GL (Fin N) (Fv E v), (∀ i j, i ≠ j → t.val i j = 0) → ArithmeticGroupCohomology.IsDom Lk t := fun t ht =>
    ⟨ht, Or.inl ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm⟩
  obtain ⟨f1, m1, c1, -, -, k1⟩ := ArithmeticGroupCohomology.locComm E v N ℂ Lk _ hl _ _ (dm _ (heckeElement_offDiag_eq_zero v k)) (dm _ (heckeElement_offDiag_eq_zero v k'))
  obtain ⟨f2, m2, -, -, -, k2⟩ := ArithmeticGroupCohomology.locComm E v N ℂ Lk _ hl _ _ (dm _ (heckeElement_offDiag_eq_zero v k')) (dm _ (heckeElement_offDiag_eq_zero v k))
  have e1 := k1 ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  have e2 := k2 ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  rw [dbl_map _ _ _ (orb_fin v _ (heckeElement_offDiag_eq_zero v k)), dbl_map _ _ _ (orb_fin v _ (heckeElement_offDiag_eq_zero v k'))]
  have md : dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k) ∈ Lk.hecke := by
    have := sub_mem m1 (ideal_hecke Lk e1)
    rwa [sub_sub_cancel] at this
  refine ⟨g2 _ md, ?_⟩
  have c := comm_congr Lk m1 m2 c1 e1 e2
  have : MonoidAlgebra.mapDomainRingHom ℂ (localToAdelicGL v) _ ∈ (Level.triv ℂ (prodGL J)).ideal := g1 _ c
  rw [map_sub, map_mul, map_mul] at this
  exact this
theorem act_ex (m : Pl E → ℕ) (S : Finset (Pl E)) (hm : ∀ v ∉ S, m v = 0) : ∃ a : (principalLevel₂ N m).Act (TS S N), IsSph a := by
  have hJ : ∀ v ∉ S, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v N (m v) = SymplecticTransfer.IntegralGLSubgroup v (Fin N) := fun v hv => by
    rw [hm v hv]; exact (UnitaryTraceFormula.os0 E v N).2.2.2.2.1
  let o : {v : Pl E // v ∉ S} × Fin N → MonoidAlgebra ℂ (GLa E N) := fun p =>
    dbl ℂ (localToAdelicGL p.1.1) (SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin N)) (UnitaryTraceFormula.tk p.1.1 N (p.2.val + 1))
  have mem : ∀ p, o p ∈ (principalLevel₂ N m).hecke := fun p =>
    (place (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) p.1.1 (hJ _ p.1.2) _ (p.2.val + 1)).1
  have comm : ∀ p p', o p * o p' - o p' * o p ∈ (principalLevel₂ N m).ideal := fun p p' => by
    obtain ⟨⟨v, hv⟩, i⟩ := p
    obtain ⟨⟨v', hv'⟩, i'⟩ := p'
    by_cases e : v = v'
    · subst e
      exact (place (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) v (hJ _ hv) (i.val + 1) (i'.val + 1)).2
    · show dbl ℂ (localToAdelicGL v) _ _ * dbl ℂ (localToAdelicGL v') _ _ - dbl ℂ (localToAdelicGL v') _ _ * dbl ℂ (localToAdelicGL v) _ _ ∈ _
      rw [dbl_map _ _ _ (orb_fin v _ (heckeElement_offDiag_eq_zero v _)), dbl_map _ _ _ (orb_fin v' _ (heckeElement_offDiag_eq_zero v' _)),
        mapDomain_mul_comm₄ _ _ (fun a b => loc_comm (Ne.symm e) a b), sub_self]
      exact zero_mem _
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk ℂ (GLa E N) _ (principalLevel₂ N m)).1 o mem comm
  refine ⟨a, fun p => ?_⟩
  show a.op (MvPolynomial.X p) - o p ∈ _
  rw [ha p, sub_self]
  exact zero_mem _
theorem exists_congruenceSubgroup_le_of_isOpen₂ (w : Pl E) {J : Subgroup (GL (Fin N) (Fv E w))} (ho : IsOpen (J : Set (GL (Fin N) (Fv E w)))) :
    ∃ m, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ≤ J := by
  letI : MeasurableSpace (GL (Fin N) (Fv E w)) := borel _
  haveI : SimpleTraceFormula.LG (GL (Fin N) (Fv E w)) := SimpleTraceFormula.gl_borel
  have o0 := ((UnitaryTraceFormula.os0 E w N).2.2.2.2.2.1 0).1
  rw [(UnitaryTraceFormula.os0 E w N).2.2.2.2.1] at o0
  have ho' : IsOpen ((J ⊓ SymplecticTransfer.IntegralGLSubgroup w (Fin N) : Subgroup (GL (Fin N) (Fv E w))) : Set (GL (Fin N) (Fv E w))) :=
    ho.inter o0
  have hc : IsCompact ((J ⊓ SymplecticTransfer.IntegralGLSubgroup w (Fin N) : Subgroup (GL (Fin N) (Fv E w))) : Set (GL (Fin N) (Fv E w))) :=
    SymplecticTransfer.integralGLSubgroup_compact.of_isClosed_subset ((J ⊓ SymplecticTransfer.IntegralGLSubgroup w (Fin N)).isClosed_of_isOpen ho') inf_le_right
  obtain ⟨j, hj⟩ := (UnitaryTraceFormula.os0 E w N).2.2.2.2.2.2.1 _ (SimpleTraceFormula.SmoothConvolutionOperator.doubleCoset_locConstCompact ho' hc)
  refine ⟨j, fun g hg => ?_⟩
  have h := (hj g hg 1).1
  by_contra c
  have c' : g ∉ (J ⊓ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) := fun h' => c h'.1
  simp [SimpleTraceFormula.SmoothConvolutionOperator.doubleCosetFun_one_eq_indicator, Set.indicator, c] at h
theorem exists_principal_sublevel (J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))) (S : Finset (Pl E))
    (hJ : ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (ho : ∀ w, IsOpen (J w : Set (GL (Fin N) (Fv E w))))
    (hc : ∀ w, IsCompact (J w : Set (GL (Fin N) (Fv E w)))) :
    ∃ m : Pl E → ℕ, (∀ v ∉ S, m v = 0) ∧ (principalLevel₂ N m).K ≤ prodGL J ∧
      Finite (prodGL J ⧸ (principalLevel₂ N m).K.subgroupOf (prodGL J)) := by
  choose m0 hm0 using fun w => exists_congruenceSubgroup_le_of_isOpen₂ (N := N) w (ho w)
  let m : Pl E → ℕ := fun w => if w ∈ S then m0 w else 0
  have h0 : ∀ v ∉ S, m v = 0 := fun v hv => if_neg hv
  have K0 : ∀ w ∉ S, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) = J w := fun w hw => by
    rw [h0 w hw, hJ w hw]; exact (UnitaryTraceFormula.os0 E w N).2.2.2.2.1
  have le : ∀ w, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) ≤ J w := fun w => by
    by_cases h : w ∈ S
    · simp only [m, if_pos h]; exact hm0 w
    · exact (K0 w h).le
  refine ⟨m, h0, fun g hg => mem_prod.2 fun w => le w (mem_prod.1 hg w), ?_⟩
  have fin : ∀ w : S, Finite (J w.1 ⧸ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w.1 N (m w.1)).subgroupOf (J w.1)) := fun w => by
    haveI : CompactSpace (J w.1) := isCompact_iff_compactSpace.1 (hc w.1)
    exact Subgroup.quotient_finite_of_isOpen _ (continuous_subtype_val.isOpen_preimage _ ((UnitaryTraceFormula.os0 E w.1 N).2.2.2.2.2.1 (m w.1)).1)
  let q : prodGL J → ∀ w : S, J w.1 ⧸ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w.1 N (m w.1)).subgroupOf (J w.1) := fun g w =>
    QuotientGroup.mk ⟨localComponentGL w.1 g.1, mem_prod.1 g.2 w.1⟩
  refine Finite.of_injective (fun c : prodGL J ⧸ (principalLevel₂ N m).K.subgroupOf (prodGL J) => q c.out) fun a b h => ?_
  rw [← a.out_eq, ← b.out_eq]
  refine QuotientGroup.eq.2 ?_
  rw [Subgroup.mem_subgroupOf]
  refine mem_prod.2 fun w => ?_
  by_cases hw : w ∈ S
  · have := QuotientGroup.eq.1 (congrFun h ⟨w, hw⟩)
    rw [Subgroup.mem_subgroupOf] at this
    simpa using this
  · rw [K0 w hw]
    exact mem_prod.1 (a.out⁻¹ * b.out).2 w
theorem ker_le {ι : Type} (c : ι → ℂ) (I : Ideal (MvPolynomial ι ℂ)) (h : ∀ p, MvPolynomial.X p - algebraMap ℂ _ (c p) ∈ I) :
    RingHom.ker (MvPolynomial.aeval c) ≤ I := by
  have key : ∀ q : MvPolynomial ι ℂ, q - algebraMap ℂ _ (MvPolynomial.aeval c q) ∈ I := fun q => by
    induction q using MvPolynomial.induction_on with
    | C z => simp
    | add a b ha hb => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem ha hb
    | mul_X q p hq =>
      rw [map_mul, MvPolynomial.aeval_X, map_mul]
      have : q * MvPolynomial.X p - algebraMap ℂ _ (MvPolynomial.aeval c q) * algebraMap ℂ _ (c p) =
          (q - algebraMap ℂ _ (MvPolynomial.aeval c q)) * MvPolynomial.X p +
            algebraMap ℂ _ (MvPolynomial.aeval c q) * (MvPolynomial.X p - algebraMap ℂ _ (c p)) := by ring
      rw [this]
      exact I.add_mem (I.mul_mem_right _ hq) (I.mul_mem_left _ (h p))
  intro q hq
  have := key q
  rwa [RingHom.mem_ker.1 hq, map_zero, sub_zero] at this
theorem sum_doubleCoset_eq_sum_orbit {V : Type} [AddCommGroup V] [Module ℂ V] (J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))) (v : Pl E)
    (hJ : J v = SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (δ : GL (Fin N) (Fv E v))
    (hf : (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (δ : GL (Fin N) (Fv E v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N))).Finite)
    (U : Subgroup (GLa E N)) (hU : ∀ g, g ∈ U ↔ g ∈ prodGL J)
    (f : GLa E N → V) (hinv : ∀ u ∈ U, ∀ g, f (g * u) = f g) (g : GLa E N) :
    ArithmeticGroupCohomology.transl V (dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ) f g =
      ∑ᶠ h ∈ MulAction.orbit U (localToAdelicGL v δ : GLa E N ⧸ U), f (g * Quotient.out h) := by
  have e1 : ∀ x : GLa E N, f (g * Quotient.out (x : GLa E N ⧸ U)) = f (g * x) := fun x => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U x
    rw [hu, ← mul_assoc, hinv _ u.2]
  rw [← finsum_mem_eq_of_bijOn (fun c : GL (Fin N) (Fv E v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N) => (localToAdelicGL v c.out : GLa E N ⧸ U))
    (s := MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (δ : GL (Fin N) (Fv E v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N))) (f := fun c => f (g * localToAdelicGL v c.out))
    ?_ (fun c _ => (e1 _).symm)]
  · rw [dbl, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, LinearMap.sum_apply,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ArithmeticGroupCohomology.transl_single, one_smul]
  have key : ∀ k : GL (Fin N) (Fv E v), k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) → localToAdelicGL v k ∈ U := fun k hk => (hU _).2 (loc_mem (hJ ▸ hk))
  have cl : ∀ x : GL (Fin N) (Fv E v), ((localToAdelicGL v (Quotient.out (x : GL (Fin N) (Fv E v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N))) : GLa E N) : GLa E N ⧸ U)
      = (localToAdelicGL v x : GLa E N) := fun x => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) x
    rw [hk, map_mul]
    exact QuotientGroup.mk_mul_of_mem _ (key _ k.2)
  refine ⟨?_, ?_, ?_⟩
  · rintro c ⟨k, rfl⟩
    refine ⟨⟨localToAdelicGL v k.1, key _ k.2⟩, ?_⟩
    show ((localToAdelicGL v k.1 * localToAdelicGL v δ : GLa E N) : GLa E N ⧸ U) = _
    rw [← map_mul]
    exact (cl _).symm
  · intro a _ b _ h
    rw [← a.out_eq, ← b.out_eq]
    refine QuotientGroup.eq.2 ?_
    have := mem_prod.1 ((hU _).1 (QuotientGroup.eq.1 h)) v
    rwa [← map_inv, ← map_mul, cmp_loc, hJ] at this
  · rintro _ ⟨u, rfl⟩
    have h1 := (hU _).1 u.2
    refine ⟨((localComponentGL v u.1 * δ : GL (Fin N) (Fv E v)) : GL (Fin N) (Fv E v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N)),
      ⟨⟨localComponentGL v u.1, hJ ▸ mem_prod.1 h1 v⟩, rfl⟩, ?_⟩
    show ((localToAdelicGL v (Quotient.out _) : GLa E N) : GLa E N ⧸ U) = ((u.1 * localToAdelicGL v δ : GLa E N) : GLa E N ⧸ U)
    rw [cl, map_mul]
    set y := u.1 * (localToAdelicGL v (localComponentGL v u.1))⁻¹ with hy
    have cy : Commute y (localToAdelicGL v δ) := comm_of (by rw [hy, map_mul, map_inv, cmp_loc, mul_inv_cancel]) δ
    have my : y ∈ U := U.mul_mem u.2 (U.inv_mem (key _ (hJ ▸ mem_prod.1 h1 v)))
    have : u.1 * localToAdelicGL v δ = localToAdelicGL v (localComponentGL v u.1) * localToAdelicGL v δ * y := by
      have c2 : Commute y (localToAdelicGL v (localComponentGL v u.1) * localToAdelicGL v δ) :=
        (comm_of (by rw [hy, map_mul, map_inv, cmp_loc, mul_inv_cancel]) _).mul_right cy
      rw [← c2.eq, hy]; group
    rw [this]
    exact (QuotientGroup.mk_mul_of_mem _ my).symm
end ArtinGaloisProofs.l1a
