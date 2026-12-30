import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ClozelRationality.ConjugateClass
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ClozelRationality.Franke
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.ConjugateSystems
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.CuspidalNotSum
import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PotentiallyCrystalline.FiniteHodgeTateWeights
open scoped Classical
open NumberField Filter ArtinGalois.RCt ArtinGaloisProofs.l1c
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (Cusp Hecke aI)
noncomputable section
namespace ArtinSoluble.X.Clozel
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

theorem sat_of_ev (τ : ℂ ≃+* ℂ) (hN : Odd N) {v : Pl E} {a b : Multiset ℂ} (ha : a.card = N) (hb : b.card = N)
    (h : ∀ k ∈ Finset.Icc 1 N, τ (UnitaryTraceFormula.ev v N k a) = UnitaryTraceFormula.ev v N k b) : b = a.map τ := by
  simpa using (conj_member τ N N hN le_rfl v a b ha hb h).symm

theorem ae_sph (π : AutomorphicTensorProduct.CF E) : ∀ᶠ v in cofinite, (π.f.loc v).Sph :=
  (BaseChangeAndInduction.ae_sph BaseChangeAndInduction.Main.glob ({π} : AutomorphicTensorProduct.Isob E)).mono fun _ h => h _ (Multiset.mem_singleton_self _)

theorem sat_tw (hN : 0 < N) {P : Cusp E (Fin N)} {v} (s : (P.loc v).Sph) (x : ℝ) :
    AutomorphicTensorProduct.sat ((P.twAbs x).loc v) = (AutomorphicTensorProduct.sat (P.loc v)).map fun a : ℂ => a * ((SymplecticTransfer.qv v ^ (-x) : ℝ) : ℂ) := by
  rw [AutomorphicTensorProduct.sat_twAbs CyclicBaseChange.Top.inn hN x s (AutomorphicTensorProduct.Sl.sph_abs _ s), Complex.ofReal_cpow (SymplecticTransfer.residueCard_pos₃ v).le, Complex.ofReal_neg]
  exact Multiset.map_congr rfl fun a _ => mul_comm _ _

theorem not_sum (π : AutomorphicTensorProduct.CF E) (L : Multiset (AutomorphicTensorProduct.CF E × ℝ)) (two : 2 ≤ L.card) (un : ∀ p ∈ L, p.1.f.Unitary) : ¬ ∀ᶠ v in cofinite,
    AutomorphicTensorProduct.sat (π.f.loc v) = L.bind fun p => (AutomorphicTensorProduct.sat (p.1.f.loc v)).map fun a : ℂ => a * ((SymplecticTransfer.qv v ^ (-p.2) : ℝ) : ℂ) := fun h => by
  obtain ⟨l, rfl⟩ : ∃ l, Multiset.ofList l = L := ⟨_, L.coe_toList⟩
  have up (π : AutomorphicTensorProduct.CF E) (u : π.f.Unitary) : ∃ f : RamanujanSelberg.Form E, ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (AutomorphicTensorProduct.sat (π.f.loc v)) :=
    (RamanujanSelberg.up E ⟨⟨π.rk, π.f⟩, π.2, u⟩).imp fun f hf => (ae_sph π).mono hf.2.1
  obtain ⟨x, hx⟩ := (LocalCoefficients.cusps E _ π.f).2.2.2.2.2.2 π.2
  obtain ⟨f, hf⟩ := up (AutomorphicTensorProduct.cf (π.f.twAbs x) π.2) hx
  choose g hg using fun i : Fin l.length => up _ (un _ (l.get_mem i))
  refine ArtinGalois.CuspidalCohomologyInputs.cuspidal_eigensystem_not_sum E f ⟨l.length, g, fun i => (l.get i).2 + x⟩ (hf.mono fun _ h => ⟨_, h⟩) (fun i => (hg i).mono fun _ h => ⟨_, h⟩) two ?_
  filter_upwards [h, hf, eventually_all.2 hg, ae_sph π] with v h hf hg s a ha
  refine ⟨_, hg, (CyclicBaseChange.PartialLFunctionPoleOrder.sat_uniq f ha hf).trans ((sat_tw π.2 s x).trans ?_)⟩
  rw [h, Multiset.map_bind, Multiset.bind, Multiset.join, Multiset.map_coe, Multiset.sum_coe, ← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun i _ => (Multiset.map_map ..).trans (Multiset.map_congr rfl fun z _ => ?_)
  rw [Function.comp_apply, mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (SymplecticTransfer.residueCard_pos₃ v), ← neg_add]; rfl

variable [IsTotallyComplex E] {P Q : Cusp E (Fin N)} {wt : (E →+* ℂ) → Fin N → ℤ}

theorem exists_conj (hN : Odd N) (h : P.Wt wt) (τ : ℂ ≃+* ℂ) : ∃ Q : Cusp E (Fin N), Q.Wt (wt ∘ (perm τ).symm) ∧
    ∀ v, (P.loc v).Sph → (Q.loc v).Sph ∧ AutomorphicTensorProduct.sat (Q.loc v) = (AutomorphicTensorProduct.sat (P.loc v)).map τ := by
  obtain ⟨F, _, _⟩ := exists_cm
  have ae : ∀ᶠ v in cofinite, (P.loc v).Sph := ae_sph (AutomorphicTensorProduct.cf P hN.pos)
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl E), ∀ v, v ∉ S ↔ (P.loc v).Sph := ⟨(eventually_cofinite.1 ae).toFinset, by simp⟩
  refine (conj_of_not_iso a2i a2o hN.pos h τ (fun v => (hS v).1) ?_).imp fun Q k => ⟨k.1, fun v s =>
    have k := k.2 v ((hS v).2 s); ⟨k.1, sat_of_ev τ hN (sat_n P hN.pos s) (sat_n Q hN.pos k.1) k.2⟩⟩
  rintro ⟨A, two, rk, ra, e⟩
  choose! M m1 m2 m3 using fun π (h : π ∈ A) => member_sum F a2i parDAll τ.symm hN π
    ((Multiset.le_sum_of_mem (Multiset.mem_map_of_mem AutomorphicTensorProduct.CF.rk h)).trans_eq rk) (ra π h)
  refine not_sum (AutomorphicTensorProduct.cf P hN.pos) (A.bind M) (two.trans (by simpa using Multiset.sum_map_le_sum_map _ _ m1))
    (fun p hp => let ⟨π, a, b⟩ := Multiset.mem_bind.1 hp; m2 π a p b) ?_
  filter_upwards [ae, A.finite_toSet.eventually_all.2 m3] with v s m
  obtain ⟨sA, e⟩ := e v ((hS v).2 s)
  rw [Multiset.bind_assoc, ← Multiset.bind_congr fun π h => (m π h).2, ← Multiset.map_bind]
  show AutomorphicTensorProduct.sat (P.loc v) = (AutomorphicTensorProduct.satI A v).map τ.symm
  simp [sat_of_ev τ hN (sat_n P hN.pos s) ((AutomorphicTensorProduct.card_isobaricSatake_of_spherical CyclicBaseChange.Top.inn sA).trans rk) e]

theorem unitary_of_wt (h : P.Wt wt) {e : Equiv.Perm (E →+* ℂ)} (k : Q.Wt (wt ∘ e)) {z} (u : (P.twAbs z).Unitary) : (Q.twAbs z).Unitary := by
  obtain ⟨ω, hω⟩ := P.exists_cc
  obtain ⟨ω', hω'⟩ := Q.exists_cc
  suffices ∀ η, (P.tw η).Unitary → (Q.tw η).Unitary by rw [AutomorphicRepresentationsGL.Cusp.twAbs_eq] at u ⊢; exact this _ u
  intro η u
  have a : ‖(ω.χ (aI 1) : ℂ) * (η.pow N).χ (aI 1)‖ = 1 := (AutomorphicRepresentationsGL.Hecke.unitary_iff _).1 (CyclicBaseChange.A.UnitaryCuspFormDual.cc_unit (AutomorphicRepresentationsGL.cc_tw hω η) u) (aI 1)
  obtain ⟨s, hs⟩ := (ω'.mul (η.pow N)).exp
  refine ⟨s, ?_, fun φ hφ t g => by rw [AutomorphicRepresentationsGL.cc_tw hω' η φ hφ, hs]⟩
  have b : (ω'.χ (aI 1) : ℂ) * (η.pow N).χ (aI 1) = _ := hs 1
  have c : ‖(ω.χ (aI 1) : ℂ)‖ = ‖(ω'.χ (aI 1) : ℂ)‖ := by
    rw [norm_algebraic_hecke_eq_exp ω (LocalCoefficients.Det.alg_cc h hω), norm_algebraic_hecke_eq_exp ω' (LocalCoefficients.Det.alg_cc k hω'), ← Equiv.sum_comp e]; rfl
  rw [norm_mul, c, ← norm_mul, b, Complex.norm_exp] at a
  simpa using a

open ArtinGalois.ZCoh in
theorem twistedRegAlgConjugateExists_holds (L : NumberFieldOddRank) [IsTotallyComplex L.K] : TwistedRegAlgConjugateExists L := fun f x hn _ ra τ => by
  obtain ⟨⟨⟨n, U⟩, pos, un⟩, rfl : n = f.n, sat, inf, -⟩ := CyclicBaseChange.FormCuspidalModel.dnG f
  replace inf s l (h : RamanujanSelberg.HasInfinitesimalCharacter s f.φ l) : U.inf s = l := inf s l h
  obtain ⟨wt, hwt⟩ : (U.twAbs x).IsRegularAlgebraic := by
    choose l l1 l2 l3 using ra
    choose a a1 a2 using fun s => UnitaryTraceFormula.WeakGaloisSubfieldModel.wt_of ((l s).map (· + (x : ℂ))) ((Multiset.card_map ..).trans (RamanujanSelberg.ParameterCardinality.inf_card (l1 s)))
      ((l2 s).map (add_left_injective _)) (Multiset.forall_mem_map_iff.2 (l3 s))
    exact ⟨a, fun s => ⟨a1 s, by rw [NormFunctor.InfinitesimalCharacterTwist.inf_tw, inf s _ (l1 s), a2]⟩⟩
  obtain ⟨Q, hQ, e⟩ := exists_conj (hn ▸ L.odd) hwt τ
  obtain ⟨V, uV, rfl⟩ : ∃ V : Cusp L.K (Fin f.n), V.Unitary ∧ V.twAbs x = Q :=
    ⟨Q.twAbs (-x), unitary_of_wt hwt hQ (by rwa [BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add, add_neg_cancel, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero]), by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add, neg_add_cancel, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero]⟩
  obtain ⟨g, gn : g.n = f.n, gs, gi⟩ := RamanujanSelberg.up L.K ⟨⟨f.n, V⟩, pos, uV⟩
  have I s l (h : RamanujanSelberg.HasInfinitesimalCharacter s f.φ l) : RamanujanSelberg.HasInfinitesimalCharacter (perm τ s) g.φ l := by
    have := (hQ (perm τ s)).2
    rw [Function.comp_apply, Equiv.symm_apply_apply, ← (hwt s).2, NormFunctor.InfinitesimalCharacterTwist.inf_tw, NormFunctor.InfinitesimalCharacterTwist.inf_tw, inf s l h] at this
    exact Multiset.map_injective (add_left_injective _) this ▸ gi _
  refine ⟨g, gn.trans hn, (ae_sph (AutomorphicTensorProduct.cf V pos)).mono fun v s => ⟨_, gs v s⟩,
    (perm τ).surjective.forall.2 fun s => (ra s).imp fun l h => ⟨I s l h.1, gn ▸ h.2⟩, I, fun v a ha => ?_⟩
  obtain ⟨s, rfl⟩ : (U.loc v).Sph ∧ AutomorphicTensorProduct.sat (U.loc v) = a := sat v a ha
  obtain ⟨s', e⟩ := e v (AutomorphicTensorProduct.Sl.sph_abs _ s)
  replace s' := AutomorphicTensorProduct.Sl.sph_abs (-x) s'
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add, add_neg_cancel, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero] at s'
  replace e : shift L v x (AutomorphicTensorProduct.sat (V.loc v)) = (shift L v x (AutomorphicTensorProduct.sat (U.loc v))).map τ := by rwa [sat_tw pos s, sat_tw pos s'] at e
  refine ⟨AutomorphicTensorProduct.sat (V.loc v), gs v s', fun j => ?_⟩
  obtain ⟨d, hd⟩ : Even (j * (L.N - j)) := by
    have := Nat.odd_iff.1 L.odd
    rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]; omega
  rw [e, ArtinGalois.ZCoh.ev, ArtinGalois.ZCoh.ev, esymm_map, map_mul, hd, pow_add, ← mul_pow, ← Complex.ofReal_mul, RamanujanSelberg.q, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast, map_pow, map_natCast]

theorem twistedConjugateTotallyComplex_holds : ArtinGalois.ZCoh.TwistedConjugateTotallyComplex := fun L _ _ _ _ => twistedRegAlgConjugateExists_holds L
end ArtinSoluble.X.Clozel
