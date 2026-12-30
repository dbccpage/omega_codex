import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.ProductDoubleCosets
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.GelfandScalarAction
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.Main
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.CommonEigenvector
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.StableSpan
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.Contraction
set_option autoImplicit false
open scoped NumberField InnerProductSpace Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_ClassLine
open ThetaMeasures

section loc
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

theorem scal_zero {G : Type} [Group G] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {ρ : Representation ℂ G W} {j : ∀ w : Pl E, GL (Fin N) (Fv E w) →* G} {m : Pl E → ℕ} {K : Subgroup G}
    {P Q : Submodule ℂ W} (D : Dat ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) K P Q) [FiniteDimensional ℂ P] {w : Pl E}
    (h0 : m w = 0) (t : GL (Fin N) (Fv E w)) :
    ∃ c : ℂ, ∀ x ∈ P, lop ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) w t x = c • x := by
  have e : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) = UnitarySimilitudeShimura.KOs w N := by rw [h0, UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.principalCongruenceSubgroupGL_zero, UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]
  refine D.scal w UnitarySimilitudeShimura.LocalHeckeLift.tr UnitarySimilitudeShimura.LocalHeckeLift.tr_mul UnitarySimilitudeShimura.LocalHeckeLift.tr_tr ?_ ?_ t
  · intro k hk
    change UnitarySimilitudeShimura.LocalHeckeLift.tr k ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)
    change k ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) at hk
    rw [e] at hk ⊢
    exact UnitarySimilitudeShimura.LocalHeckeLift.tr_mem hk
  · intro g
    show ∃ k ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w), ∃ k' ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w), UnitarySimilitudeShimura.LocalHeckeLift.tr g = k * g * k'
    rw [e]
    exact UnitarySimilitudeShimura.LocalHeckeLift.transpose_mem_doubleCoset₂ g

variable {G : Type} [Group G] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : Representation ℂ G W} {j : ∀ w : Pl E, GL (Fin N) (Fv E w) →* G} {m : Pl E → ℕ} {K : Subgroup G}
  {P Q : Submodule ℂ W}

theorem phi_hc (D : Dat ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) K P Q) (Pp : Finset (Pl E)) :
    Pairwise fun w w' : Pp => ∀ (a : GL (Fin N) (Fv E w.1)) (b : GL (Fin N) (Fv E w'.1)),
      Commute (j w.1 a) (j w'.1 b) :=
  fun _ _ h a b => D.comm _ _ (fun e => h (Subtype.ext e)) a b

def phi (D : Dat ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) K P Q) (Pp : Finset (Pl E)) : LocalGLProduct₂ E N Pp →* G :=
  MonoidHom.noncommPiCoprod (fun w : Pp => j w.1) (phi_hc D Pp)

theorem phi_single (D : Dat ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) K P Q) (Pp : Finset (Pl E)) (w : Pp)
    (a : GL (Fin N) (Fv E w.1)) : phi D Pp (Pi.mulSingle w a) = j w.1 a := by
  rw [phi, MonoidHom.noncommPiCoprod_mulSingle]

theorem phi_commute (D : Dat ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) K P Q) (Pp : Finset (Pl E)) {k : G}
    (h : ∀ (w : Pp) a, Commute k (j w.1 a)) (g : LocalGLProduct₂ E N Pp) : Commute k (phi D Pp g) := by
  have hg : g ∈ (Subgroup.centralizer {k}).comap (phi D Pp) := Subgroup.pi_mem_of_mulSingle_mem g fun w => by
    rw [Subgroup.mem_comap, phi_single, Subgroup.mem_centralizer_singleton_iff]
    exact (h w (g w)).eq.symm
  exact (Subgroup.mem_centralizer_singleton_iff.1 hg).symm

theorem phi_mem_of_mem_productCongruence (D : Dat ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) K P Q) (Pp : Finset (Pl E)) {g : LocalGLProduct₂ E N Pp}
    (hg : g ∈ PrincipalCongruenceProduct N Pp (fun w => m w.1)) : phi D Pp g ∈ K :=
  Subgroup.pi_mem_of_mulSingle_mem (H := K.comap (phi D Pp)) g fun w => by
    rw [Subgroup.mem_comap, phi_single]
    exact D.LocalImageMem _ _ (hg w (Set.mem_univ _))

theorem phi_split (D : Dat ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) K P Q) (Pp : Finset (Pl E)) {k : G} (hk : k ∈ K) :
    ∃ g ∈ PrincipalCongruenceProduct N Pp (fun w => m w.1), k * (phi D Pp g)⁻¹ ∈ K ∧ ∀ h, Commute (k * (phi D Pp g)⁻¹) (phi D Pp h) := by
  suffices hs : ∀ s : Finset Pp, ∃ g ∈ PrincipalCongruenceProduct N Pp (fun w => m w.1), k * (phi D Pp g)⁻¹ ∈ K ∧
      ∀ w ∈ s, ∀ a, Commute (k * (phi D Pp g)⁻¹) (j w.1 a) by
    obtain ⟨g, hg, hK, hc⟩ := hs Finset.univ
    exact ⟨g, hg, hK, phi_commute D Pp fun w => hc w (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Subgroup.one_mem (PrincipalCongruenceProduct N Pp (fun w => m w.1)), by simpa using hk, fun w hw => absurd hw (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
    obtain ⟨g, hg, hK, hc⟩ := ih
    obtain ⟨u, hu, hK', hc'⟩ := D.fac _ hK a.1
    have e : k * (phi D Pp (Pi.mulSingle a u * g))⁻¹ = k * (phi D Pp g)⁻¹ * (j a.1 u)⁻¹ := by
      rw [map_mul, phi_single, mul_inv_rev, mul_assoc]
    refine ⟨Pi.mulSingle a u * g, mul_mem (fun w _ => ?_) hg, ?_, fun w hw b => ?_⟩
    · by_cases h : w = a
      · subst h; rw [Pi.mulSingle_eq_same]; exact hu
      · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w.1 N (m w.1))
    · rw [e]; exact hK'
    · rw [e]
      rcases Finset.mem_insert.1 hw with h | h
      · subst h; exact hc' b
      · exact (hc w h b).mul_left (D.comm _ _ (fun e' => ha ((show a = w from Subtype.ext e').symm ▸ h)) u b).inv_left

def Vs (D : Dat ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) K P Q) (Pp : Finset (Pl E)) : Submodule ℂ W :=
  Q ⊓ ⨅ k : {k : G // k ∈ K ∧ ∀ g, Commute k (phi D Pp g)}, LinearMap.ker (ρ k.1 - 1)

theorem mem_fixedAwayFromPlaces {D : Dat ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) K P Q} {Pp : Finset (Pl E)} {y : W} :
    y ∈ Vs D Pp ↔ y ∈ Q ∧ ∀ k ∈ K, (∀ g, Commute k (phi D Pp g)) → ρ k y = y := by
  simp only [Vs, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    Module.End.one_apply, sub_eq_zero, Subtype.forall, and_imp]

theorem rho_phi_mem_Vs (D : Dat ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) K P Q) (Pp : Finset (Pl E)) (g : LocalGLProduct₂ E N Pp) :
    ∀ y ∈ Vs D Pp, ρ (phi D Pp g) y ∈ Vs D Pp := fun y hy =>
  mem_fixedAwayFromPlaces.2 ⟨D.Qs _ _ (mem_fixedAwayFromPlaces.1 hy).1, fun k hk hc => by
    rw [← Module.End.mul_apply, ← map_mul, (hc g).eq, map_mul, Module.End.mul_apply, (mem_fixedAwayFromPlaces.1 hy).2 k hk hc]⟩

def piP (D : Dat ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) K P Q) (Pp : Finset (Pl E)) :
    Representation ℂ (LocalGLProduct₂ E N Pp) (Vs D Pp) where
  toFun g := (ρ (phi D Pp g)).restrict (rho_phi_mem_Vs D Pp g)
  map_one' := LinearMap.ext fun y => Subtype.ext (by simp)
  map_mul' a b := LinearMap.ext fun y => Subtype.ext (by simp)

theorem inv_iff (D : Dat ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) K P Q) (Pp : Finset (Pl E)) (y : Vs D Pp) :
    y ∈ levelInvariants (piP D Pp) (PrincipalCongruenceProduct N Pp (fun w => m w.1)) ↔ y.1 ∈ P := by
  refine Iff.trans (mem_productFixedVectors (fun w : Pp => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w.1 N (m w.1)) (piP D Pp)) ⟨fun h => ?_, fun h k hk => ?_⟩
  · refine D.QP _ (mem_fixedAwayFromPlaces.1 y.2).1 fun k hk => ?_
    obtain ⟨g, hg, hK, hc⟩ := phi_split D Pp hk
    have e : ρ (phi D Pp g) y.1 = y.1 := congrArg Subtype.val (h g fun w => hg w (Set.mem_univ _))
    have e2 : k = k * (phi D Pp g)⁻¹ * phi D Pp g := by group
    rw [e2, map_mul, Module.End.mul_apply, e]
    exact (mem_fixedAwayFromPlaces.1 y.2).2 _ hK hc
  · exact Subtype.ext (D.PK _ h _ (phi_mem_of_mem_productCongruence D Pp fun w _ => hk w))

set_option maxHeartbeats 800000 in
theorem op_single (D : Dat ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) K P Q) (Pp : Finset (Pl E)) (w : Pp)
    (t : GL (Fin N) (Fv E w.1)) {y : Vs D Pp} (hy : y ∈ levelInvariants (piP D Pp) (PrincipalCongruenceProduct N Pp (fun w => m w.1))) :
    (hk (piP D Pp) (PrincipalCongruenceProduct N Pp (fun w => m w.1)) (Pi.mulSingle w t) y).1 =
      lop ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) w.1 t y.1 := by
  let U : ∀ i : Pp, Subgroup (GL (Fin N) (Fv E i.1)) := fun i => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ i.1 N (m i.1)
  have fin : ∀ (i : Pp) (t : GL (Fin N) (Fv E i.1)), (MulAction.orbit (U i) (t : _ ⧸ U i)).Finite :=
    fun i t => D.fin i.1 t
  show (op U (piP D Pp) (Pi.mulSingle w t) y).1 = _
  rw [op_apply U (piP D Pp) fin _ hy, Submodule.coe_sum]
  refine Eq.trans ?_ (ArtinGaloisProofs.HeckeLocalProducts.dbl_apply ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) t (D.fin w.1 t) y.1).symm
  have h1 : ∀ c ∈ orb U fin (Pi.mulSingle w t), ∀ i, i ≠ w → c i = ((1 : GL (Fin N) (Fv E i.1)) : _ ⧸ U i) :=
    fun c hc i hi => orb_one U (by simpa [Pi.mulSingle_eq_of_ne hi] using (mem_orb U fin).1 hc i)
  refine Finset.sum_bij' (fun c _ => c w)
    (fun q _ => Function.update (fun i => ((1 : GL (Fin N) (Fv E i.1)) : _ ⧸ U i)) w q) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    refine (Set.Finite.mem_toFinset _).2 ?_
    simpa [U] using (mem_orb U fin).1 hc w
  · intro q hq
    refine (mem_orb U fin).2 fun i => ?_
    by_cases h : i = w
    · subst h
      rw [Function.update_self, Pi.mulSingle_eq_same]
      exact (Set.Finite.mem_toFinset _).1 hq
    · rw [Function.update_of_ne h, Pi.mulSingle_eq_of_ne h]
      exact MulAction.mem_orbit_self _
  · intro c hc
    funext i
    by_cases h : i = w
    · subst h; rw [Function.update_self]
    · rw [Function.update_of_ne h, h1 c hc i h]
  · intro q _
    exact Function.update_self ..
  · intro c hc
    refine (congrArg Subtype.val (cls_fix U (piP D Pp) hy (a := fun i => (c i).out)
      (b := Pi.mulSingle w (c w).out) fun i => ?_)).trans ?_
    · by_cases h : i = w
      · subst h; rw [Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne h, QuotientGroup.out_eq']
        exact h1 c hc i h
    · exact congrArg (fun g => ρ g y.1) (phi_single D Pp w _)

set_option maxHeartbeats 800000 in
theorem line_bound (D : Dat ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) K P Q) [FiniteDimensional ℂ P] (Pp : Finset (Pl E))
    (hm : ∀ w ∉ Pp, m w = 0) (v : AbsoluteValue ℂ ℝ) (hna : IsNonarchimedean v) (x : Pp → Fin N → ℂˣ)
    (hmono : ∀ w, StrictMono fun i => v (x w i : ℂ)) :
    Module.rank ℂ ↥(P ⊓ ⨅ (w : Pp) (e : Fin N → ℤ) (_ : Monotone e), Module.End.maxGenEigenspace
      (lop ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) w.1 (SymplecticTransfer.tμ N w.1 e)) (∏ i, ((x w i ^ e i : ℂˣ) : ℂ))) ≤ 1 := by
  let U : ∀ i : Pp, Subgroup (GL (Fin N) (Fv E i.1)) := fun i => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ i.1 N (m i.1)
  have fin : ∀ (i : Pp) (t : GL (Fin N) (Fv E i.1)), (MulAction.orbit (U i) (t : _ ⧸ U i)).Finite :=
    fun i t => D.fin i.1 t
  let J := levelInvariants (piP D Pp) (PrincipalCongruenceProduct N Pp (fun w => m w.1))
  have hfd : FiniteDimensional ℂ J :=
    FiniteDimensional.of_injective (LinearMap.codRestrict P ((Vs D Pp).subtype ∘ₗ J.subtype)
      fun y => (inv_iff D Pp y.1).1 y.2) fun a b e => Subtype.ext (Subtype.ext (by have h' := congrArg Subtype.val e; exact h'))
  have hL : Line := lineOf_holds lineEig_holds lineSpan_holds lineContract_holds
  unfold Line at hL
  have h1 := hL E N Pp (fun w => m w.1) (Vs D Pp) (piP D Pp) v x hfd (fun W' hW hs => ?_) hna hmono
  · have hfd' : FiniteDimensional ℂ ↥(J ⊓ ⨅ (e : Pp → Fin N → ℤ) (_ : ∀ w, Monotone (e w)),
        Module.End.maxGenEigenspace (hk (piP D Pp) (PrincipalCongruenceProduct N Pp (fun w => m w.1)) (tP N Pp e))
          (∏ w, ∏ i, ((x w i ^ e w i : ℂˣ) : ℂ))) := Submodule.finiteDimensional_of_le inf_le_left
    have hPV : ∀ a ∈ P, a ∈ Vs D Pp := fun a ha => mem_fixedAwayFromPlaces.2 ⟨D.PQ ha, fun k hk _ => D.PK a ha k hk⟩
    let f := LinearMap.codRestrict (Vs D Pp) (Submodule.subtype (P ⊓ ⨅ (w : Pp) (e : Fin N → ℤ) (_ : Monotone e),
      Module.End.maxGenEigenspace (lop ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) w.1 (SymplecticTransfer.tμ N w.1 e))
        (∏ i, ((x w i ^ e i : ℂˣ) : ℂ)))) fun a => hPV _ a.2.1
    refine (LinearMap.rank_le_of_injective (f.codRestrict (J ⊓ ⨅ (e : Pp → Fin N → ℤ) (_ : ∀ w, Monotone (e w)),
        Module.End.maxGenEigenspace (hk (piP D Pp) (PrincipalCongruenceProduct N Pp (fun w => m w.1)) (tP N Pp e))
          (∏ w, ∏ i, ((x w i ^ e w i : ℂˣ) : ℂ))) fun a => ?_) fun a b e => ?_).trans ?_
    · have ha : f a ∈ productFixedVectors U (piP D Pp) := (inv_iff D Pp (f a)).2 a.2.1
      refine ⟨(inv_iff D Pp (f a)).2 a.2.1, ?_⟩
      refine (Submodule.mem_iInf _).2 fun e => (Submodule.mem_iInf _).2 fun he => ?_
      refine gen_all U (piP D Pp) fin (fun w => ∏ i, ((x w i ^ e w i : ℂˣ) : ℂ)) (tP N Pp e) ha fun w => ?_
      have hw := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 a.2.2 w) (e w)) (he w)
      obtain ⟨r, hr⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hw
      refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨r, Subtype.ext ?_⟩
      have key : ∀ (r : ℕ) (y : Vs D Pp), y ∈ productFixedVectors U (piP D Pp) → ∀ c : ℂ,
          (((op U (piP D Pp) (Pi.mulSingle w (tP N Pp e w)) - c • 1) ^ r) y).1 =
          ((lop ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) w.1 (SymplecticTransfer.tμ N w.1 (e w)) - c • 1) ^ r) y.1 := by
        intro r
        induction r with
        | zero => intros; rfl
        | succ r ih =>
          intro y hy c
          rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply]
          have hy' : (op U (piP D Pp) (Pi.mulSingle w (tP N Pp e w)) - c • 1) y ∈ productFixedVectors U (piP D Pp) :=
            Submodule.sub_mem _ (op_mem U (piP D Pp) fin _ hy) (Submodule.smul_mem _ c hy)
          rw [ih _ hy' c]
          congr 1
          show (op U (piP D Pp) (Pi.mulSingle w (tP N Pp e w)) y).1 - c • y.1 = _
          rw [show (op U (piP D Pp) (Pi.mulSingle w (tP N Pp e w)) y).1 = _ from op_single D Pp w _ hy]
          rfl
      exact (key r (f a) ha _).trans hr
    · exact Subtype.ext (congrArg (fun z => ((z.1 : Vs D Pp) : W)) e)
    · rw [← Module.finrank_eq_rank]
      exact_mod_cast h1
  · have hle : W'.map (Vs D Pp).subtype ≤ P := by
      rintro _ ⟨y, hy, rfl⟩
      exact (inv_iff D Pp y).1 (hW hy)
    have hst : ∀ w (t : GL (Fin N) (Fv E w)), ∀ z ∈ W'.map (Vs D Pp).subtype,
        lop ρ j (fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) w t z ∈ W'.map (Vs D Pp).subtype := by
      rintro w t _ ⟨y, hy, rfl⟩
      by_cases hw : w ∈ Pp
      · exact ⟨_, hs (Pi.mulSingle ⟨w, hw⟩ t) y hy, op_single D Pp ⟨w, hw⟩ t (hW hy)⟩
      · obtain ⟨c, hc⟩ := scal_zero D (hm w hw) t
        rw [show (Vs D Pp).subtype y = y.1 from rfl, hc _ ((inv_iff D Pp y).1 (hW hy))]
        exact ⟨c • y, W'.smul_mem c hy, rfl⟩
    rcases D.simple (W'.map (Vs D Pp).subtype) hle hst with h | h
    · exact Or.inl ((Submodule.map_injective_of_injective (Vs D Pp).injective_subtype)
        (h.trans (Submodule.map_bot _).symm))
    · refine Or.inr (le_antisymm hW fun y hy => ?_)
      have hy' : y.1 ∈ W'.map (Vs D Pp).subtype := by rw [h]; exact (inv_iff D Pp y).1 hy
      obtain ⟨z, hz, e⟩ := Submodule.mem_map.1 hy'
      rwa [← show z = y from Subtype.ext e]

end loc
end ArtinAllFieldsLemmas.JO3_d11_ClassLine
