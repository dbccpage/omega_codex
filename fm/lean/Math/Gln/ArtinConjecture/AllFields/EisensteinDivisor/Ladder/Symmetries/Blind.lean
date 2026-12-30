import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Symmetries.DualNumbers
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Symmetries.FlagBrackets
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Symmetries.PadicHomomorphisms
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SymbolDerivations.Constants
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolDefs
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.DerivationDualNumbers
open IsLocalRing ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinContinuation₃ ArtinAllFields.EisensteinLadder TrivSqZeroExt Function

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

open ArtinAllFields.EisensteinLadder.FlagBrackets (exists_padic_sum padic_tors)

theorem wild_mem_primes {S : F.Lev} {v : F.Prime} (hv : Wild v) : v ∈ S.primes :=
  F.prime_place v ▸ S.prime_mem_primes.2 (S.isLevel.pPlaces_subset hv)

variable {n : ℕ} {A R : Type} [CommRing A] [CommRing R]

theorem δ_congr {P Q : GPt F n R} {v : F.Prime} (i : Fin (n + 1)) (g : F.G) (t : P.t = Q.t) (k : P.k v = Q.k v)
    (y : (P.x g).y = (Q.x g).y) : P.δ v i g = Q.δ v i g := by
  simp only [GPt.δ, GPt.loc, unipotentConj, groupMul_y_eq_algebraMul, t, k, y]

theorem der_kills (P : GPt F n A) {f : A →+* R} {d : A → R} (h : d ∈ Der f ∅) (t : ∀ j, d (P.t j) = 0)
    (y : ∀ g i l, d ((P.x g).y i l) = 0) (k : ∀ v i l, d (P.k v i l) = 0) :
    (∀ v i g, d (P.δ v i g) = 0) ∧ ∀ g i, d ((P.mat g).charpoly.coeff i) = 0 := by
  let φ := dualHom f d h
  let ψ := (inl' R).comp f
  have e : ∀ a, d a = 0 → φ a = ψ a := fun a ha => TrivSqZeroExt.ext (by simp [φ, ψ, inl', fst_dualHom]) (by simp [φ, ψ, inl', snd_dualHom, ha])
  have back : ∀ a, φ a = ψ a → d a = 0 := fun a ha => by
    have := congrArg TrivSqZeroExt.snd ha
    simpa [φ, ψ, inl', snd_dualHom] using this
  refine ⟨fun v i g => back _ ?_, fun g i => back _ ?_⟩
  · rw [← GPt.δ_map, ← GPt.δ_map]
    refine δ_congr i g (funext fun j => e _ (t j)) ?_ ?_
    · exact Matrix.ext fun a b => e _ (k v a b)
    · exact Matrix.ext fun a b => e _ (y g a b)
  · rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, ← Matrix.charpoly_map, ← Matrix.charpoly_map, ← GPt.mat_map, ← GPt.mat_map]
    simp only [GPt.mat]
    rw [show (P.map φ).t = (P.map ψ).t from funext fun j => e _ (t j),
      show ((P.map φ).x g).y = ((P.map ψ).x g).y from Matrix.ext fun a b => e _ (y g a b)]

variable {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {m c : ℕ} {Z : Set (Place p)} {S : F.Lev} (H : Hyp Th m) (σ : Site Th m Z S) {s : σ.𝒜.A}

include H in
theorem blind_of (flag : ∀ α d, σ.𝒜.IsFlagDer α d → (c : σ.𝒜.A ⧸ σ.𝒜.root α) ∣ d s)
    (sym : ∀ ξ : Derivation ℤ σ.𝒜.A σ.𝒜.A, IsSymmetry σ.𝒜.P ξ 0 → (∀ G : Coef p m, ξ (Coef.ev σ.𝒜.P G) = 0) → ξ s ∈ σ.ideal c) :
    σ.IsBlindFlagInvariantSymbol c s := by
  classical
  intro R _ _ _ _ y hy d hd st
  have hP0 := σ.isLocPt
  have hyl : IsLocalHom y.toRingHom := hy.isLocalHom
  have pm : (p : σ.𝒜.A) ∈ nonunits σ.𝒜.A := hP0.p_mem
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  rw [jacobson_eq_maximalIdeal _ bot_ne_top] at hN
  have pR : (p : R) ^ N = 0 := by
    have h1 : (p : R) ∈ maximalIdeal R := map_natCast y.toRingHom p ▸ map_nonunit y.toRingHom _ pm
    have h2 := Ideal.pow_mem_pow h1 N
    rw [hN] at h2
    simpa using h2
  have : IsAdicComplete (Ideal.span {(p : R)}) R := (PComplete.of_isNilpotent (A := R) (p := p) ⟨N, pR⟩).out
  have flagpart : ∀ v, ∃ δ ∈ Der y.toRingHom ∅, σ.𝒜.P.map δ = ⟨0, fun _ => ⟨0, 0⟩, Pi.single v ((σ.𝒜.P.k v).map d), 0⟩ ∧ δ s = 0 := by
    intro v
    by_cases hk : (σ.𝒜.P.k v).map d = 0
    · refine ⟨0, zero_mem _, GPt.ext rfl rfl ?_ rfl, rfl⟩
      simp only [hk, Pi.single_zero]
      funext w; ext i l; rfl
    · have hv : Wild v := by
        by_contra hv
        refine hk ?_
        ext i l
        rw [Matrix.map_apply, hP0.k_tame v hv, Matrix.one_apply]
        split <;> simp [der_one hd, der_zero' hd]
      obtain ⟨δ, a, z, e⟩ := FlagBrackets.flag_mem σ.𝒜 flag (y := y.toRingHom) hy.c hy.t hv ((st.k v).resolve_left hk) (K := (σ.𝒜.P.k v).map d) fun i l o => by
        obtain rfl | ne := eq_or_ne i l
        · simp [(hP0.uni v).2 i, der_one hd]
        · simp [(hP0.uni v).1 i l (by revert o; cases up v <;> simp [Out] <;> omega), der_zero' hd]
      exact ⟨δ, a, congrArg GPt.ofCoord (funext e), z⟩
  choose δ hδ eδ zδ using flagpart
  let W : Finset F.Prime := S.primes.filter fun v => Wild v
  let d' : σ.𝒜.A → R := d - ∑ v ∈ W, δ v
  have hd' : d' ∈ Der y.toRingHom ∅ := sub_mem hd (sum_mem fun v _ => hδ v)
  have dt : ∀ j, d' (σ.𝒜.P.t j) = 0 := fun j => by
    simp only [d', Pi.sub_apply, Finset.sum_apply]
    rw [show d (σ.𝒜.P.t j) = 0 from congrFun st.t j, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun v _ => congrFun (congrArg GPt.t (eδ v)) j
  have dy : ∀ g i l, d' ((σ.𝒜.P.x g).y i l) = 0 := fun g i l => by
    simp only [d', Pi.sub_apply, Finset.sum_apply]
    rw [show d ((σ.𝒜.P.x g).y i l) = 0 from congrFun (congrFun (st.y g) i) l, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun v _ => congrFun (congrFun (congrArg (fun Q : GPt F (m + 1) R => (Q.x g).y) (eδ v)) i) l
  have dη : ∀ w i, d' (σ.𝒜.P.η w i) = 0 := fun w i => by
    simp only [d', Pi.sub_apply, Finset.sum_apply]
    rw [show d (σ.𝒜.P.η w i) = 0 from congrFun (congrFun st.η w) i, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun v _ => congrFun (congrFun (congrArg GPt.η (eδ v)) w) i
  have dk : ∀ w i l, d' (σ.𝒜.P.k w i l) = 0 := fun w i l => by
    have k1 : ∀ v, δ v (σ.𝒜.P.k w i l) = (Pi.single (M := fun _ => Mat (m + 1) R) v ((σ.𝒜.P.k v).map d) w) i l := fun v =>
      congrFun (congrFun (congrFun (congrArg GPt.k (eδ v)) w) i) l
    simp only [d', Pi.sub_apply, Finset.sum_apply, k1]
    by_cases hw : w ∈ W
    · rw [Finset.sum_eq_single_of_mem w hw fun v _ hv => by rw [Pi.single_eq_of_ne hv.symm]; rfl, Pi.single_eq_same, Matrix.map_apply, sub_self]
    · rw [Finset.sum_eq_zero fun v hv => by rw [Pi.single_eq_of_ne fun e : w = v => hw (e ▸ hv)]; rfl, sub_zero]
      obtain h0 | h0 := st.k w
      · exact congrFun (congrFun h0 i) l
      · by_cases hW : Wild w
        · exact absurd (Finset.mem_filter.2 ⟨wild_mem_primes hW, hW⟩) hw
        · rw [hP0.k_tame w hW, Matrix.one_apply]
          split <;> simp [der_one hd, der_zero' hd]
  let μ (j : Fin (m + 1)) (g : F.G) : R := d' ((σ.𝒜.P.x g).e j) * y ((σ.𝒜.P.x g⁻¹).a σ.𝒜.P.t j)
  have inv : ∀ g j, y ((σ.𝒜.P.x g).a σ.𝒜.P.t j) * y ((σ.𝒜.P.x g⁻¹).a σ.𝒜.P.t j) = 1 := fun g j => by
    rw [← map_mul, ← a_groupMul, ← hP0.mul, mul_inv_cancel, hP0.one, a_one, map_one]
  have de : ∀ g j, d' ((σ.𝒜.P.x g).e j) = y ((σ.𝒜.P.x g).a σ.𝒜.P.t j) * μ j g := fun g j => by
    rw [mul_left_comm, inv, mul_one]
  have map_d' : σ.𝒜.P.map d' = ⟨0, fun g => ⟨0, fun j => ((σ.𝒜.P.map y.toRingHom).x g).a (σ.𝒜.P.map y.toRingHom).t j * μ j g⟩, 0, 0⟩ := by
    refine GPt.ext (funext dt) (funext fun g => El.ext (by ext i l; exact dy g i l) (funext fun j => ?_))
      (funext fun w => by ext i l; exact dk w i l) (funext fun w => funext fun i => dη w i)
    refine (de g j).trans ?_
    change _ = ((σ.𝒜.P.x g).map y.toRingHom).a (⇑y.toRingHom ∘ σ.𝒜.P.t) j * μ j g
    simp only [El.a, El.map_y, El.map_e, Function.comp_apply]
    rw [← map_minor]
    simp
  have hφ := map_dualHom σ.𝒜.P hd' map_d'
  let φ := dualHom y.toRingHom d' hd'
  let P1 := σ.𝒜.P.map y.toRingHom
  let Pi' := P1.map (inl' R)
  have sx : ∀ g, (shiftPt P1 μ 0).x g = groupLaw₂ Pi'.t (Pi'.x g) (CentralElement₄ fun j => inr (μ j g)) := fun g => by
    rw [gmul_Zc_eq]
    refine El.ext (Matrix.ext fun i l => by rw [shiftPt_y]; rfl) (funext fun j => ?_)
    rw [shiftPt_e]
    simp only [Pi', GPt.map_x, GPt.map_t, El.map_e, Function.comp, inl', inlHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 1
    have : (((P1.x g).map (inl' R)).a ((inl' R) ∘ P1.t) j) = inl' R ((P1.x g).a P1.t j) := by
      simp only [El.a, map_sub, map_mul, map_minor]; rfl
    exact ((congrArg (· * inr (μ j g)) this).trans (inl_mul_inr _ _)).symm
  have madd : ∀ j g g', μ j (g * g') = μ j g + μ j g' := fun j g g' => by
    have hd0 : d' ((σ.𝒜.P.x (g * g')).e j)
        = y ((σ.𝒜.P.x g).a σ.𝒜.P.t j) * d' ((σ.𝒜.P.x g').e j) + y ((σ.𝒜.P.x g').a σ.𝒜.P.t j) * d' ((σ.𝒜.P.x g).e j) := by
      rw [hP0.mul]
      have kc : ∀ {a : σ.𝒜.A}, φ a = inl' R (y a) → d' a = 0 := fun {a} ha => by
        have := congrArg TrivSqZeroExt.snd ha
        simpa [φ, inl', snd_dualHom] using this
      have ct : (⇑φ ∘ σ.𝒜.P.t) = (inl' R).comp y.toRingHom ∘ σ.𝒜.P.t := funext fun i =>
        TrivSqZeroExt.ext (by simp [φ, inl', fst_dualHom]) (by simp [φ, inl', snd_dualHom, dt])
      have cy : ∀ g, (σ.𝒜.P.x g).y.map φ = (σ.𝒜.P.x g).y.map ((inl' R).comp y.toRingHom) := fun g => by
        ext i l <;> simp [φ, inl', fst_dualHom, snd_dualHom, dy]
      have z1 : d' (defect σ.𝒜.P.t j (σ.𝒜.P.x g).y (σ.𝒜.P.x g').y) = 0 := kc (by
        rw [map_defect, ct, cy, cy, ← map_defect]; rfl)
      have z2 : ∀ g, d' (minor σ.𝒜.P.t j (σ.𝒜.P.x g).y) = 0 := fun g => kc (by rw [map_minor, ct, cy, ← map_minor]; rfl)
      simp only [groupLaw₂, der_sub hd', hd'.1, hd'.2.1, z1, z2, dt, El.a, map_sub, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      ring
    change d' _ * _ = d' _ * _ + d' _ * _
    rw [hd0, mul_inv_rev, hP0.mul, a_groupMul, map_mul]
    linear_combination (d' ((σ.𝒜.P.x g').e j) * y ((σ.𝒜.P.x g'⁻¹).a σ.𝒜.P.t j)) * inv g j
      + (d' ((σ.𝒜.P.x g).e j) * y ((σ.𝒜.P.x g⁻¹).a σ.𝒜.P.t j)) * inv g' j
  have unr : ∀ j, ∀ g ∈ inertiaOff F.G S.set, μ j g = 0 := fun j g hg => by
    simp [μ, hP0.unr g hg, der_zero' hd']
  have tors : ∀ j v, Wild v → ∀ g ∈ Tors v, μ j g = 0 := fun j v hv g hg => by
    have e0 : ((σ.𝒜.P.map φ).loc v g).e j = 0 := by
      rw [GPt.loc_map, El.map_e, Function.comp, (hP0.tors v hv g hg).2, Pi.zero_apply, map_zero]
    have e1 : (P1.loc v g).e j = 0 := by
      rw [GPt.loc_map, El.map_e, Function.comp, (hP0.tors v hv g hg).2, Pi.zero_apply, map_zero]
    rw [hφ] at e0
    have kk : (shiftPt P1 μ 0).k v = Pi'.k v := by
      ext i l <;> simp [shiftPt, Pi', inl']
    have tt : (shiftPt P1 μ 0).t = Pi'.t := rfl
    have huni : IsUni (!up v) (Pi'.k v) :=
      ⟨fun i l o => by simp [Pi', P1, (hP0.uni v).1 i l o], fun i => by simp [Pi', P1, (hP0.uni v).2 i]⟩
    rw [GPt.loc, sx, kk, tt, uconj_gmul_Zc, gmul_Zc_eq, show unipotentConj Pi'.t (Pi'.k v) (Pi'.x g) = Pi'.loc v g from rfl,
      show Pi'.loc v g = (P1.loc v g).map (inl' R) from GPt.loc_map ..] at e0
    simp only [El.map_e, Function.comp, e1, map_zero, zero_add] at e0
    rw [show ((P1.loc v g).map (inl' R)).a Pi'.t j = inl' R ((P1.loc v g).a P1.t j) by
      simp only [El.a, El.map_y, El.map_e, Function.comp_apply, map_sub, map_mul, map_minor]; rfl] at e0
    have hk1 : IsUni (!up v) (P1.k v) := ⟨fun i l o => by simp [P1, (hP0.uni v).1 i l o], fun i => by simp [P1, (hP0.uni v).2 i]⟩
    have a1 : (P1.loc v g).a P1.t j = (P1.x g).a P1.t j := congrFun (hk1.a_unipotentConj P1.t (P1.x g)) j
    have e2 := congrArg TrivSqZeroExt.snd e0
    simp only [inl', inlHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, inl_mul_inr, snd_inr, snd_zero, a1, smul_eq_mul] at e2
    have u : (P1.x g).a P1.t j = y ((σ.𝒜.P.x g).a σ.𝒜.P.t j) := by
      change ((σ.𝒜.P.x g).map y.toRingHom).a (⇑y.toRingHom ∘ σ.𝒜.P.t) j = _
      simp only [El.a, El.map_y, El.map_e, Function.comp_apply]
      rw [← map_minor]; simp
    rw [u] at e2
    have := congrArg (· * y ((σ.𝒜.P.x g⁻¹).a σ.𝒜.P.t j)) e2
    simpa [mul_comm (y _) (μ j g), mul_assoc, inv] using this
  have lc : ∀ j, IsLocallyConstant (μ j) := fun j => by
    obtain ⟨M, hM⟩ := exists_pow_kills hyl hd'
    have h1 := isLocallyConstant_comp (hP0.cont_e j) hd'.1 fun a ha => (hM a ha).2
    have h2 := isLocallyConstant_comp (cont_a σ.𝒜.P.t σ.𝒜.P.x hP0.cont_y hP0.cont_e j) (map_add y) fun a ha => (hM a ha).1
    exact h1.comp₂ (h2.comp_continuous continuous_inv) (· * ·)
  obtain ⟨ψ⟩ := padicHom_nonempty (p := p) (A := σ.𝒜.A) pm
  let yA : σ.𝒜.A →+* R := y.toRingHom
  choose k η r hη hr using fun j => exists_padic_sum (H.one.hypU σ.Γ.ready.large) (σ.onChain H).deep (yA.comp ψ) pR
    (madd j) (lc j) (unr j) (tors j)
  have hid : IsLocalHom (AlgHom.id O σ.𝒜.A).toRingHom := ⟨fun _ h => h⟩
  have xi : ∀ j i, ∃ ξ : Derivation ℤ σ.𝒜.A σ.𝒜.A, σ.𝒜.P.map ξ =
      ⟨0, fun g => ⟨0, fun l => (σ.𝒜.P.x g).a σ.𝒜.P.t l * if l = j then ψ (η j i g) else 0⟩, 0, 0⟩ ∧ yA (ξ s) = 0 := fun j i => by
    have hm := hη j i
    obtain ⟨e, he, em⟩ := exists_shift_der σ (AlgHom.id O σ.𝒜.A) hid (fun l g => if l = j then ψ (η j i g) else 0) 0
      (fun l g g' => by split <;> simp [hm.1 g g'])
      (fun l => by
        by_cases el : l = j
        · simp only [if_pos el]; exact IsCont.padic pm ψ (S.mem_homs_padic.1 hm).2.1
        · simp only [if_neg el]; exact IsCont.const 0)
      (fun l g hg => by
        have : η j i g = 0 := hm.2 g (Subgroup.mem_sInf.2 fun U hU => by obtain ⟨w, hw, hgw⟩ := hg; exact hU.2.2.2 w hw hgw)
        by_cases el : l = j <;> simp [el, this])
      (fun v hv g hg l => by
        by_cases el : l = j <;> simp [el, padic_tors (S := S) hm (wild_mem_primes hv) hg])
      (fun v => ⟨zero_mem _, fun _ => rfl⟩) (fun v h => absurd rfl h)
    have em' : σ.𝒜.P.map e = ⟨0, fun g => ⟨0, fun l => (σ.𝒜.P.x g).a σ.𝒜.P.t l * if l = j then ψ (η j i g) else 0⟩, 0, 0⟩ := em
    let ξ : Derivation ℤ σ.𝒜.A σ.𝒜.A := Derivation.mk'
      (AddMonoidHom.mk' e he.1).toIntLinearMap fun a b => by simpa using he.2.1 a b
    have z0 := der_kills σ.𝒜.P he (fun j => congrFun (congrArg GPt.t em') j)
      (fun g i l => congrFun (congrFun (congrArg (fun Q => (Q.x g).y) em') i) l)
      (fun v i l => congrFun (congrFun (congrFun (congrArg GPt.k em') v) i) l)
    refine ⟨ξ, em', ?_⟩
    have ht : ∀ l, e (σ.𝒜.P.t l) = 0 := fun l => congrFun (congrArg GPt.t em') l
    have hs := sym ξ ⟨fun l => (ht l).trans (by simp), fun v _ g _ i => z0.1 v i g,
        fun w i => congrFun (congrFun (congrArg GPt.η em') w) i, z0.2⟩ fun G => by
      induction G using MvPolynomial.induction_on with
      | C a => simp [Coef.ev]
      | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
      | mul_X a l ha =>
        rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero]
        suffices ξ (Coef.ev σ.𝒜.P (.X l)) = 0 by rw [this, smul_zero]
        rcases l with l | l <;> simp only [Coef.ev, MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr]
        · exact ht l
        · split
          · rename_i hx
            exact congrFun (congrFun (congrArg (fun Q : GPt F (m + 1) σ.𝒜.A => (Q.x ⟨l.1, hx⟩).y) em') l.2.1) l.2.2
          · exact map_zero ξ
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 hs
    rw [← huv]
    change y _ = 0
    simp [hy.c, hy.t]
  choose ξ eξ zξ using xi
  let d'' : σ.𝒜.A → R := ∑ j, ∑ i, fun a => r j i * yA (ξ j i a)
  have hd'' : d'' ∈ Der yA ∅ := sum_mem fun j _ => sum_mem fun i _ =>
    ⟨fun a b => by simp [mul_add], fun a b => by simp; ring, by simp⟩
  have eq : d' = d'' := InitialPoints₂.der_ext σ.𝒜 hd' hd'' (by
    rw [map_d']
    have v0 : ∀ {a}, (∀ j i, ξ j i a = 0) → d'' a = 0 := fun {a} h => by simp [d'', Finset.sum_apply, h]
    refine GPt.ext ?_ (funext fun g => El.ext ?_ ?_) (funext fun w => ?_) ?_
    · funext l; exact (v0 fun j i => congrFun (congrArg GPt.t (eξ j i)) l).symm
    · ext a b; exact (v0 fun j i => congrFun (congrFun (congrArg (fun Q => (Q.x g).y) (eξ j i)) a) b).symm
    · funext l
      have k1 : ∀ j i, ξ j i ((σ.𝒜.P.x g).e l) = (σ.𝒜.P.x g).a σ.𝒜.P.t l * if l = j then ψ (η j i g) else 0 :=
        fun j i => congrFun (congrArg (fun Q => (Q.x g).e) (eξ j i)) l
      change _ = d'' ((σ.𝒜.P.x g).e l)
      simp only [d'', Finset.sum_apply, k1]
      rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun j _ hj => by simp [hj.symm]]
      simp only [if_true, map_mul, hr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RingHom.comp_apply, show ((σ.𝒜.P.map y.toRingHom).x g).a (σ.𝒜.P.map y.toRingHom).t l = yA ((σ.𝒜.P.x g).a σ.𝒜.P.t l) by
        simp only [El.a, map_sub, map_mul, map_minor]; rfl]
      ring
    · ext a b; exact (v0 fun j i => congrFun (congrFun (congrFun (congrArg GPt.k (eξ j i)) w) a) b).symm
    · funext w a; exact (v0 fun j i => congrFun (congrFun (congrArg GPt.η (eξ j i)) w) a).symm)
  have fin : d' s = 0 := by rw [eq]; simp [d'', Finset.sum_apply, zξ]
  simpa [d', Finset.sum_apply, zδ] using fin

end ArtinAllFieldsProofs.DerivationDualNumbers
