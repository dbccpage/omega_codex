import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.SphericalOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
set_option autoImplicit false
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL IsLev dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.l1c
open ArtinGalois.RCt
open AutomorphicCohomology (TS IsSph)
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ}
theorem cmp_loc (w : Pl E) (x : GL (Fin N) (Fv E w)) : localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {w w' : Pl E} (h : w' ≠ w) (x : GL (Fin N) (Fv E w)) : localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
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
theorem mem_prod {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} {g : GLa E N} : g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp [prodGL, Subgroup.mem_iInf]
theorem loc_mem {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} {w : Pl E} {x : GL (Fin N) (Fv E w)} (h : x ∈ J w) :
    localToAdelicGL w x ∈ prodGL J := mem_prod.2 fun u => by
  by_cases e : u = w
  · subst e; rwa [cmp_loc]
  · rw [cmp_loc_ne e]; exact one_mem _
theorem fac {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} (w : Pl E) : ∀ x ∈ prodGL J, ∃ k, localToAdelicGL w k ∈ prodGL J ∧
    ∀ h, Commute (x * (localToAdelicGL w k)⁻¹) (localToAdelicGL w h) := fun x hx =>
  ⟨localComponentGL w x, loc_mem (mem_prod.1 hx w), fun h => comm_of (by rw [map_mul, map_inv, cmp_loc, mul_inv_cancel]) h⟩
theorem ideal_hecke {S 𝒢 : Type} [CommRing S] [Group 𝒢] (L : Level S 𝒢) {t} (h : t ∈ L.ideal) : t ∈ L.hecke :=
  fun x _ => L.ideal.mul_mem_left x h
theorem comm_congr {S 𝒢 : Type} [CommRing S] [Group 𝒢] (L : Level S 𝒢) {h h' d d' : MonoidAlgebra S 𝒢} (m : h ∈ L.hecke)
    (m' : h' ∈ L.hecke) (c : h * h' - h' * h ∈ L.ideal) (e : h - d ∈ L.ideal) (e' : h' - d' ∈ L.ideal) :
    d * d' - d' * d ∈ L.ideal := by
  have key : d * d' - d' * d = (h * h' - h' * h) - h * (h' - d') - (h - d) * h' + (h - d) * (h' - d') + h' * (h - d) +
      (h' - d') * h - (h' - d') * (h - d) := by noncomm_ring
  rw [key]
  exact sub_mem (add_mem (add_mem (add_mem (sub_mem (sub_mem c (L.ideal.mul_mem_left _ e')) (m' _ e))
    (L.ideal.mul_mem_left _ e')) (L.ideal.mul_mem_left _ e)) (m _ e')) (L.ideal.mul_mem_left _ e)
theorem level_eq {S 𝒢 : Type} [CommRing S] [Group 𝒢] (R : Level S 𝒢) (K : Subgroup 𝒢) (hK : R.K = K) (hχ : ∀ k, R.χ k = 1) :
    R = Level.triv S K := by
  obtain ⟨K', χ⟩ := R
  obtain rfl : K' = K := hK
  show _ = Level.mk _ 1
  congr 1
  exact MonoidHom.ext hχ
theorem dbl_map {G H : Type} [Group G] [Group H] (j : H →* G) (K : Subgroup H) (δ : H)
    (hf : (MulAction.orbit K (δ : H ⧸ K)).Finite) :
    dbl ℂ j K δ = MonoidAlgebra.mapDomain j (dbl ℂ (MonoidHom.id H) K δ) := by
  rw [dbl, dbl, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf]
  have := map_sum (MonoidAlgebra.mapDomainRingHom ℂ j) (fun h : H ⧸ K => MonoidAlgebra.single ((MonoidHom.id H) h.out) (1 : ℂ)) hf.toFinset
  refine Eq.trans ?_ this.symm
  refine Finset.sum_congr rfl fun h _ => ?_
  show _ = MonoidAlgebra.mapDomain j _
  simp [MonoidAlgebra.mapDomain_single]
theorem orb_fin (v : Pl E) (δ : GL (Fin N) (Fv E v)) (hd : ∀ i j, i ≠ j → δ.val i j = 0) :
    (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (δ : GL (Fin N) (Fv E v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N))).Finite := by
  have hl : ArithmeticGroupCohomology.IsLocLev (Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) (fun _ _ => 0) := Or.inl ⟨ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm, rfl⟩
  have dm : ArithmeticGroupCohomology.IsDom (Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) δ := ⟨hd, Or.inl ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm⟩
  obtain ⟨f1, -⟩ := ArithmeticGroupCohomology.locComm E v N ℂ _ _ hl δ δ dm dm
  obtain ⟨X, hX⟩ := ArithmeticGroupCohomology.LevelIdealQuotient.reps_ex _ δ f1
  exact ArithmeticGroupCohomology.LevelIdealQuotient.orbit_fin (Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) hX
theorem place (L : Level ℂ (GLa E N)) (v : Pl E)
    (hf : ∀ x ∈ L.K, ∃ k, localToAdelicGL v k ∈ L.K ∧ ∀ h, Commute (x * (localToAdelicGL v k)⁻¹) (localToAdelicGL v h))
    (hres : L.res (localToAdelicGL v) = Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) (δ δ' : GL (Fin N) (Fv E v))
    (hd : ∀ i j, i ≠ j → δ.val i j = 0) (hd' : ∀ i j, i ≠ j → δ'.val i j = 0) :
    dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ ∈ L.hecke ∧
    dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ * dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ' -
      dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ' * dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ ∈ L.ideal := by
  obtain ⟨g1, g2, -⟩ := ArithmeticGroupCohomology.locGlob ℂ _ _ L (localToAdelicGL v) hf
  rw [hres] at g1 g2
  set Lk : Level ℂ (GL (Fin N) (Fv E v)) := Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) with hLk
  have hl : ArithmeticGroupCohomology.IsLocLev Lk (fun _ _ => 0) := Or.inl ⟨ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm, rfl⟩
  have dm : ∀ t : GL (Fin N) (Fv E v), (∀ i j, i ≠ j → t.val i j = 0) → ArithmeticGroupCohomology.IsDom Lk t := fun t ht =>
    ⟨ht, Or.inl ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm⟩
  obtain ⟨f1, m1, c1, -, -, k1⟩ := ArithmeticGroupCohomology.locComm E v N ℂ Lk _ hl δ δ' (dm _ hd) (dm _ hd')
  obtain ⟨f2, m2, -, -, -, k2⟩ := ArithmeticGroupCohomology.locComm E v N ℂ Lk _ hl δ' δ (dm _ hd') (dm _ hd)
  have e1 := k1 ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  have e2 := k2 ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  have o1 := orb_fin (N := N) v δ hd
  have o2 := orb_fin (N := N) v δ' hd'
  rw [dbl_map _ _ _ o1, dbl_map _ _ _ o2]
  have md : dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ ∈ Lk.hecke := by
    have := sub_mem m1 (ideal_hecke Lk e1)
    rwa [sub_sub_cancel] at this
  refine ⟨g2 _ md, ?_⟩
  have c := comm_congr Lk m1 m2 c1 e1 e2
  have : MonoidAlgebra.mapDomainRingHom ℂ (localToAdelicGL v) _ ∈ L.ideal := g1 _ c
  rw [map_sub, map_mul, map_mul] at this
  exact this
theorem mapDomain_mul_mapDomain_comm₄ {S 𝒢 H H' : Type} [CommRing S] [Group 𝒢] [Group H] [Group H'] (j : H →* 𝒢) (j' : H' →* 𝒢)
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
theorem res_triv (L : Level ℂ (GLa E N)) {v : Pl E} {J J' : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} (hK : L.K = prodGL J)
    (hJ : J v = SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (hJ' : J' v = SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (hχ : ∀ x : L.K, x.1 ∈ prodGL J' → L.χ x = 1) :
    L.res (localToAdelicGL v) = Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) := by
  have hk : ∀ x, localToAdelicGL v x ∈ L.K ↔ x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := fun x => by
    rw [hK]
    constructor
    · intro h
      have := mem_prod.1 h v
      rwa [cmp_loc, hJ] at this
    · intro h
      exact loc_mem (hJ ▸ h)
  refine level_eq _ _ (Subgroup.ext hk) fun k => ?_
  have h1 : k.1 ∈ J' v := hJ'.symm ▸ (hk k.1).1 k.2
  have := hχ ((localToAdelicGL v).subgroupComap L.K k) (loc_mem h1)
  show (L.χ ((localToAdelicGL v).subgroupComap L.K k)) = 1
  exact this
theorem heckeElement_apply_ne_eq_zero (v : Pl E) (k : ℕ) : ∀ i j, i ≠ j → (UnitaryTraceFormula.tk v N k).val i j = 0 := fun i j h => by
  show Matrix.diagonal _ i j = 0
  exact Matrix.diagonal_apply_ne _ h
theorem sph_act (L : Level ℂ (GLa E N)) (S : Finset (Pl E)) (h : IsLevelOutsideGL L S) : ∃ a : L.Act (TS S N), IsSph a := by
  obtain ⟨J, hJ, hK, hJS⟩ := h.prod
  obtain ⟨J', hJ', hS', hχ⟩ := h.ker
  have pl : ∀ v ∉ S, ∀ k k', _ := fun v hv k k' => place (N := N) L v (fun x hx => by
    rw [hK] at hx ⊢
    exact fac v x hx) (res_triv L hK (hJS v hv) (hS' v hv) hχ) (UnitaryTraceFormula.tk v N k) (UnitaryTraceFormula.tk v N k') (heckeElement_apply_ne_eq_zero v k) (heckeElement_apply_ne_eq_zero v k')
  let o : {v : Pl E // v ∉ S} × Fin N → MonoidAlgebra ℂ (GLa E N) := fun p =>
    dbl ℂ (localToAdelicGL p.1.1) (SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin N)) (UnitaryTraceFormula.tk p.1.1 N (p.2.val + 1))
  have mem : ∀ p, o p ∈ L.hecke := fun p => (pl p.1.1 p.1.2 _ (p.2.val + 1)).1
  have comm : ∀ p p', o p * o p' - o p' * o p ∈ L.ideal := fun p p' => by
    obtain ⟨⟨v, hv⟩, i⟩ := p
    obtain ⟨⟨v', hv'⟩, i'⟩ := p'
    by_cases e : v = v'
    · subst e
      exact (pl v hv (i.val + 1) (i'.val + 1)).2
    · show dbl ℂ (localToAdelicGL v) _ _ * dbl ℂ (localToAdelicGL v') _ _ - dbl ℂ (localToAdelicGL v') _ _ * dbl ℂ (localToAdelicGL v) _ _ ∈ L.ideal
      rw [dbl_map _ _ _ (orb_fin v _ (heckeElement_apply_ne_eq_zero v _)), dbl_map _ _ _ (orb_fin v' _ (heckeElement_apply_ne_eq_zero v' _)),
        mapDomain_mul_mapDomain_comm₄ _ _ (fun a b => loc_comm (Ne.symm e) a b), sub_self]
      exact zero_mem _
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk ℂ (GLa E N) _ L).1 o mem comm
  refine ⟨a, fun p => ?_⟩
  show a.op (MvPolynomial.X p) - o p ∈ L.ideal
  rw [ha p, sub_self]
  exact zero_mem _
end ArtinGaloisProofs.l1c
