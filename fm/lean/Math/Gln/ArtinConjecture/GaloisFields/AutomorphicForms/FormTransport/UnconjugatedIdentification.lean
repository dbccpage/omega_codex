import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.Transport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.ArchimedeanComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.ParabolicSubgroups
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CoefficientsAtInfinityIso
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

section gen
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] {m : ℕ}
theorem cmp_inj {g h : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (e : ∀ v : Pl E, ArithmeticGroupCohomology.localComponentGL v g = ArithmeticGroupCohomology.localComponentGL v h) : g = h :=
  Units.ext (Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun v => congrArg (fun x : GL (Fin m) (Fv E v) => x.val i j) (e v))
theorem gl_inj {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin m) f) :=
  fun _ _ h => Units.ext (Matrix.ext fun i j => hf (congrArg (fun x : GL (Fin m) S => x.val i j) h))
theorem cmp_loc (w : Pl E) (x : GL (Fin m) (Fv E w)) : ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {w w' : Pl E} (h : w' ≠ w) (x : GL (Fin m) (Fv E w)) : ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem loc_conj (w : Pl E) (g : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (x : GL (Fin m) (Fv E w)) :
    g * ArithmeticGroupCohomology.localToAdelicGL w x * g⁻¹ = ArithmeticGroupCohomology.localToAdelicGL w (ArithmeticGroupCohomology.localComponentGL w g * x * (ArithmeticGroupCohomology.localComponentGL w g)⁻¹) := by
  refine cmp_inj fun v => ?_
  by_cases h : v = w
  · subst h; simp only [map_mul, map_inv, cmp_loc]
  · simp only [map_mul, map_inv, cmp_loc_ne h, mul_one, mul_inv_cancel]
theorem cmp_rat (w : Pl E) (γ : GL (Fin m) E) :
    ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.rationalToAdelicGL₅ E m γ) = Matrix.GeneralLinearGroup.map (algebraMap E (Fv E w)) γ :=
  Units.ext (Matrix.ext fun _ _ => rfl)
theorem central_of {L : Type} [Field L] (f : E →+* L) (c : GL (Fin m) E)
    (h : ∀ t : GL (Fin m) L, Matrix.GeneralLinearGroup.map f c * t = t * Matrix.GeneralLinearGroup.map f c) :
    ∃ a : E, c.val = Matrix.scalar (Fin m) a := by
  have hc : c ∈ Subgroup.center (GL (Fin m) E) := Subgroup.mem_center_iff.2 fun t => by
    apply gl_inj f.injective
    rw [map_mul, map_mul, h]
  obtain ⟨a, ha⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hc
  exact ⟨a, ha.symm⟩
end gen

section cg
variable {N n : ℕ} (h : N = n + 1)
theorem cG_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : GL (Fin N) R) :
    ArtinGalois.HarmonicCochainModel.cG h S (Matrix.GeneralLinearGroup.map f g) = Matrix.GeneralLinearGroup.map f (ArtinGalois.HarmonicCochainModel.cG h R g) :=
  Units.ext (Matrix.ext fun _ _ => rfl)
theorem cG_bij (R : Type) [CommRing R] : Function.Bijective (ArtinGalois.HarmonicCochainModel.cG h R) := by
  subst h
  have e : ∀ g, ArtinGalois.HarmonicCochainModel.cG (rfl : n + 1 = n + 1) R g = g := fun g => Units.ext (Matrix.ext fun _ _ => rfl)
  exact ⟨fun a b hab => by rwa [e, e] at hab, fun b => ⟨b, e b⟩⟩
end cg

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}

theorem ext_rat (ι : D.K →+* ℂ) (x : D.K) :
    ext D ι ((algebraMap D.K (InfiniteAdeleRing D.K) x) (InfinitePlace.mk ι)) = ι x := by
  unfold ext
  split_ifs with h
  · exact (InfinitePlace.Completion.extensionEmbedding_coe _ _).trans (RingHom.congr_fun h x)
  · have h' : ComplexEmbedding.conjugate (InfinitePlace.mk ι).embedding = ι := by
      rcases InfinitePlace.embedding_mk_eq ι with he | he
      · exact absurd he h
      · rw [he]; ext y; simp
    refine Eq.trans ?_ (RingHom.congr_fun h' x)
    exact congrArg (starRingEnd ℂ) (InfinitePlace.Completion.extensionEmbedding_coe _ _)

theorem rawH_rationalPointsToAdelic (ι : D.K →+* ℂ) (γ : GL (Fin D.N) D.K) :
    ArtinGaloisProofs.DeRhamAugmentation₂.rawH D ι (rationalPointsToAdelic D γ) = Matrix.GeneralLinearGroup.map ι γ :=
  Units.ext (Matrix.ext fun a b => (ArtinGaloisProofs.DeRhamAugmentation₂.embeddingCoord_apply D ι _ a b).trans (ext_rat ι _))

theorem comp_mul (g h : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) : comp D (g * h) w = comp D g w * comp D h w := by
  show (ArithmeticGroupCohomology.localComponentGL w (g * h : GL (Fin D.N) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K))).val = (ArithmeticGroupCohomology.localComponentGL w g).val * (ArithmeticGroupCohomology.localComponentGL w h).val
  rw [map_mul]; rfl

theorem comp_rat (γ : GL (Fin D.N) D.K) (w : RamanujanSelberg.Pl D.K) :
    comp D (adelicFinitePart D (rationalPointsToAdelic D γ)) w = (Matrix.GeneralLinearGroup.map (algebraMap D.K (w.adicCompletion D.K)) γ).val :=
  Matrix.ext fun _ _ => rfl

theorem forced (j : DworkFamily.St.Qb →+* ℂ) (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)
    (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N) (hι : IsStandardIdentification j M ι) (hn : 0 < M.n)
    (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (i : AutomorphicRepresentationsGL.CP D.K) :
    ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (ι (g, 1))) = g i := by
  obtain ⟨sg, hsg⟩ := hι.inf
  obtain ⟨z, hz, hΓ⟩ := hι.lat
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.K →+* ℂ, ψ = if Phi D j (AutomorphicRepresentationsGL.coE i) then AutomorphicRepresentationsGL.coE i else cj D (AutomorphicRepresentationsGL.coE i) := ⟨_, rfl⟩
  have hψP : Phi D j ψ := by
    rw [hψ]; split_ifs with h
    · exact h
    · exact ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j _ h
  have hψi : plQ ψ = i := by
    apply Subtype.ext
    show InfinitePlace.mk ψ = i.1
    rw [hψ]; split_ifs
    · exact InfinitePlace.mk_embedding i.1
    · rw [← ArtinGaloisProofs.DeRhamAugmentation₂.conjugate_eq_conjEmbedding, InfinitePlace.mk_conjugate_eq]; exact InfinitePlace.mk_embedding i.1
  have hraw : ∀ g, ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D ψ (ι (g, 1))) =
      if sg ψ then g i else Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (g i) := fun g => by
    have := hsg g ψ hψP
    rw [hψi, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom, if_pos hψP] at this
    exact this
  have hcc : ∀ x : GL (Fin (M.n + 1)) ℂ,
      Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) x) = x :=
    fun x => Units.ext (Matrix.ext fun a b => by simp)
  have hdich : (∀ g, ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (ι (g, 1))) = g i) ∨
      (∀ g, ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (ι (g, 1))) =
        Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (g i)) := by
    by_cases hP : Phi D j (AutomorphicRepresentationsGL.coE i)
    · rw [if_pos hP] at hψ
      subst hψ
      cases hs : sg (AutomorphicRepresentationsGL.coE i)
      · exact Or.inr fun g => by rw [hraw g, hs]; rfl
      · exact Or.inl fun g => by rw [hraw g, hs]; rfl
    · rw [if_neg hP] at hψ
      have hc : ∀ g, ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (ι (g, 1))) =
          Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (ArtinGaloisProofs.DeRhamAugmentation₂.rawH D ψ (ι (g, 1)))) := fun g => by
        rw [ArtinGaloisProofs.DeRhamAugmentation₂.rawH_cj_eq_map_conj D (AutomorphicRepresentationsGL.coE i) ψ hψ.symm, cG_map, hcc]
      cases hs : sg ψ
      · exact Or.inl fun g => by rw [hc g, hraw g, hs]; exact hcc _
      · exact Or.inr fun g => by rw [hc g, hraw g, hs]; rfl
  rcases hdich with hgood | hbad
  · exact hgood g
  exfalso
  have hker : ∀ gf, ArtinGaloisProofs.DeRhamAugmentation₂.rawH D ψ (ι (1, gf)) = 1 := fun gf => by
    have := hι.inf1 gf ψ
    rwa [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom, if_pos hψP] at this
  have hker' : ∀ gf, ArtinGaloisProofs.DeRhamAugmentation₂.rawH D (AutomorphicRepresentationsGL.coE i) (ι (1, gf)) = 1 := fun gf => by
    by_cases hP : Phi D j (AutomorphicRepresentationsGL.coE i)
    · rw [hψ, if_pos hP] at hker; exact hker gf
    · have hk := hker gf
      rw [hψ, if_neg hP, ArtinGaloisProofs.DeRhamAugmentation₂.rawH_cj_eq_map_conj D (AutomorphicRepresentationsGL.coE i) _ rfl] at hk
      apply gl_inj (RingHom.injective (starRingEnd ℂ))
      rw [hk, map_one]
  have key : ∀ a : D.K, starRingEnd ℂ (AutomorphicRepresentationsGL.coE i a) = AutomorphicRepresentationsGL.coE i a := by
    intro a
    have hN0 : (0 : Fin (M.n + 1)) ≠ ⟨1, by omega⟩ := fun h => by simpa using congrArg Fin.val h
    let c : GL (Fin (M.n + 1)) D.K := Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.transvection (0 : Fin (M.n + 1)) ⟨1, by omega⟩ a) (by rw [Matrix.det_transvection_of_ne _ _ hN0]; exact one_ne_zero)
    obtain ⟨γ, hγ⟩ := (cG_bij M.hN D.K).2 c
    obtain ⟨⟨g, gf⟩, hX⟩ : ∃ X, X = ι.symm (rationalPointsToAdelic D γ) := ⟨_, rfl⟩
    have hιX : ι (g, 1) * ι (1, gf) = rationalPointsToAdelic D γ := by
      rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, hX, MulEquiv.apply_symm_apply]
    have hmem : (g, gf) ∈ M.u.Γ := (hΓ _).2 ⟨γ, 0, by rw [zpow_zero, ← Prod.one_eq_mk, mul_one]; exact hX⟩
    obtain ⟨γ', k, hk⟩ := (ArtinGaloisProofs.cohn.mem_Γ M.u _).1 hmem
    have hg : Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (g i) = Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) c := by
      rw [← hbad g, ← hγ, ← cG_map, ← rawH_rationalPointsToAdelic, ← hιX, map_mul, hker', mul_one]
    have hg' : g i = Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ' * Matrix.GeneralLinearGroup.scalar _ (ArtinGaloisProofs.cohn.t2 k) := by
      rw [← ArtinGaloisProofs.cohn.adelicSplit_fst_rational_two_pow, ← hk]
    have hgf : UnitaryTraceFormula.e0 D.K (M.n + 1) gf = ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K _ γ' := by
      rw [← ArtinGaloisProofs.cohn.e0_xA γ' k, ← hk]
    obtain ⟨w⟩ : Nonempty (RamanujanSelberg.Pl D.K) := by
      obtain ⟨P, hP0, hP⟩ := Ring.not_isField_iff_exists_prime.1 (NumberField.RingOfIntegers.not_isField D.K)
      exact ⟨⟨P, hP, hP0⟩⟩
    have hcent : ∀ t, Matrix.GeneralLinearGroup.map (algebraMap D.K (w.adicCompletion D.K)) (c⁻¹ * γ') * t =
        t * Matrix.GeneralLinearGroup.map (algebraMap D.K (w.adicCompletion D.K)) (c⁻¹ * γ') := by
      intro t
      obtain ⟨t0, ht0⟩ := (cG_bij M.hN (w.adicCompletion D.K)).2 t
      set cw := Matrix.GeneralLinearGroup.map (algebraMap D.K (w.adicCompletion D.K)) c with hcw
      set gw := Matrix.GeneralLinearGroup.map (algebraMap D.K (w.adicCompletion D.K)) γ' with hgw
      set γw := Matrix.GeneralLinearGroup.map (algebraMap D.K (w.adicCompletion D.K)) γ with hγw
      obtain ⟨s0, hs0⟩ := (cG_bij M.hN (w.adicCompletion D.K)).2 (gw * t * gw⁻¹)
      have h1 : gf * hwQ M w t0 = hwQ M w s0 * gf := by
        apply (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.injective
        simp only [hwQ, map_mul, MulEquiv.apply_symm_apply]
        show UnitaryTraceFormula.e0 D.K (M.n + 1) gf * _ = _ * UnitaryTraceFormula.e0 D.K (M.n + 1) gf
        rw [hgf, hs0, ht0, hgw, ← cmp_rat, ← loc_conj, inv_mul_cancel_right]
      have h2 : comp D (adelicFinitePart D (ι (1, gf))) w = γw.val := by
        rw [hγw, ← comp_rat, ← hιX, map_mul, hι.fin1, one_mul]
      have h3 : γw * t0 = s0 * γw := by
        apply Units.ext
        rw [Units.val_mul, Units.val_mul, ← h2, ← (hι.loc w t0).2, ← (hι.loc w s0).2, ← comp_mul, ← comp_mul, ← map_mul,
          ← map_mul, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, h1]
      have h4 := congrArg (ArtinGalois.HarmonicCochainModel.cG M.hN (w.adicCompletion D.K)) h3
      rw [map_mul, map_mul, ht0, hs0, hγw, cG_map, hγ, ← hcw] at h4
      rw [map_mul, map_inv, ← hcw, ← hgw]
      calc cw⁻¹ * gw * t = cw⁻¹ * ((gw * t * gw⁻¹) * cw) * (cw⁻¹ * gw) := by group
        _ = cw⁻¹ * (cw * t) * (cw⁻¹ * gw) := by rw [h4]
        _ = t * (cw⁻¹ * gw) := by group
    obtain ⟨lam, hlam⟩ := central_of _ _ hcent
    have hval : γ'.val = c.val * Matrix.scalar (Fin (M.n + 1)) lam := by
      rw [← hlam, ← Units.val_mul, mul_inv_cancel_left]
    have hent : ∀ p q, starRingEnd ℂ (AutomorphicRepresentationsGL.coE i (c.val p q)) = AutomorphicRepresentationsGL.coE i (c.val p q) * (AutomorphicRepresentationsGL.coE i lam * (2 : ℂ) ^ k) := by
      intro p q
      have e1 := congrArg (fun x : GL (Fin (M.n + 1)) ℂ => x.val p q) hg
      simp only [Matrix.GeneralLinearGroup.map_apply] at e1
      have e2 : (g i).val p q = AutomorphicRepresentationsGL.coE i (γ'.val p q) * (2 : ℂ) ^ k := by
        rw [hg', Units.val_mul]
        show ((γ'.val.map (AutomorphicRepresentationsGL.coE i)) * Matrix.scalar (Fin (M.n + 1)) ((ArtinGaloisProofs.cohn.t2 k : ℂˣ) : ℂ)) p q = _
        rw [Matrix.scalar_apply, Matrix.mul_diagonal]
        simp [ArtinGaloisProofs.cohn.t2]
      have e3 : starRingEnd ℂ (AutomorphicRepresentationsGL.coE i (c.val p q)) = (g i).val p q := by rw [← e1, Complex.conj_conj]
      rw [e3, e2, hval, Matrix.scalar_apply, Matrix.mul_diagonal, map_mul, mul_assoc]
    have hc00 : c.val 0 0 = 1 := by simp [c, Matrix.transvection, hN0.symm]
    have hc01 : c.val 0 ⟨1, by omega⟩ = a := by simp [c, Matrix.transvection, hN0]
    have e00 := hent 0 0
    rw [hc00, map_one, map_one, one_mul] at e00
    have e01 := hent 0 ⟨1, by omega⟩
    rw [hc01, ← e00, mul_one] at e01
    exact e01
  exact IsTotallyComplex.complexEmbedding_not_isReal (AutomorphicRepresentationsGL.coE i) (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun a => key a))

end ArtinGaloisProofs.CoefficientsAtInfinityIso
