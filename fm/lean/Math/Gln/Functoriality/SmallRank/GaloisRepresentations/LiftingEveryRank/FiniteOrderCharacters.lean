import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.HeckeCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.FrobeniusData
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.HeckeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DescentStep
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R

noncomputable section
namespace AutomorphyLifting.E.HalfExponentFrobenius
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {χ : Gal k →* (Ql l)ˣ}

theorem eventually_hecke_eq_one (h : Continuous χ) (u : ∀ v ∈ PlacesOverPrime₅ k l, ∀ b ∈ CompletionUnits v, hecke k χ (atF v b) = 1) :
    ∀ᶠ x in 𝓝 1, hecke k χ x = 1 := by
  obtain ⟨c, c0, e⟩ := fin_unit ClassFieldsTheory.classFieldTheory_of_reciprocity h
  have hμ := ((hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).spec k _ χ h).1
  have e2 : ∀ a ∈ IdelesUnitOutside₂ ∅, hecke k χ a ^ (2 * c) = 1 := fun a ha => by
    have := prod_formula (μ := hecke k χ ^ (2 * c)) (hμ.pow _) ∅ (a := a) (by
      rw [MonoidHom.pow_apply, pow_mul, hecke_sq ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k h, one_pow]) fun v _ => by
        have hv := mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 ha v (by simp))
        rw [MonoidHom.pow_apply]
        by_cases hl : v ∈ PlacesOverPrime₅ k l
        · rw [u v hl _ hv, one_pow]
        · rw [mul_comm, pow_mul, e v (mt mem_Sl.2 hl) _ hv, one_pow]
    simpa using this
  exact open_ker hμ ((isOpen_idelesUnitOutside ∅).mem_nhds (one_mem _)) (by positivity) e2

theorem chr_of {θ : G → (Ol l)ˣ} (r : IsRep (Gal k) (PolarisedDeformation.c1 θ)) : AutomorphicRepresentationsGL.IsChr (Gal k) fun g => ((θ g : Ol l) : Ql l) := by
  obtain ⟨h1, h2⟩ := A.isRep_rankOne_iff_isWeilCharacter.1 r
  have o : θ 1 = 1 := h1.one
  exact ⟨fun a ha b hb => by beta_reduce; rw [h1 a ha b hb]; simp, by simp [o], h2⟩

theorem exists_heckeCharacter_of_unramified_above [IsCMField k] (ι : Ql l ≃+* ℂ) {θ : G → (Ol l)ˣ} (r : IsRep (Gal k) (PolarisedDeformation.c1 θ))
    (u : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ LocalInertiaGroup k P, θ g = 1) :
    ∃ ψ : AutomorphicRepresentationsGL.Hecke k, AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι ψ (fun g => ((θ g : Ol l) : Ql l)) ∧ ∀ a, ψ.χ (a, 1) = 1 := by
  have h := chr_of r
  have hc := LocalCoefficients.Lift.continuous_uH h
  have hu : ∀ v ∈ PlacesOverPrime₅ k l, ∀ b ∈ CompletionUnits v, hecke k (LocalCoefficients.Lift.uH h) (atF v b) = 1 := fun v hv b hb => by
    obtain ⟨P, hP, ho⟩ := exists_over k v
    obtain rfl : v = (AutomorphicRepresentationsGL.ptk k P hP).v := HeightOneSpectrum.ext ho.symm
    obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj (AutomorphicRepresentationsGL.ptk k P hP) b
    have hl : (l : Zb) ∈ P := (mem_over ho).2 (mem_Sl.1 hv)
    have i := LocalCoefficients.Lift.mem_inertia_of_norm_recL_eq_one (AutomorphicRepresentationsGL.ptk k P hP) (w := w) (by
      have := mem_completionUnits_iff_valued.1 hb
      exact le_antisymm (nle.2 this.le) (Valued.toNormedField.one_le_norm_iff.2 this.ge))
    refine (R.loc_rec ClassFieldsTheory.classFieldTheory_of_reciprocity hc _ P hP _ w).trans ((R.ext1_mem _ ((weil.le (AutomorphicRepresentationsGL.ptk k P hP)).2 w.2).2).trans ?_)
    have z : θ (w : G) = 1 := u P hP hl _ i
    refine Units.ext ((LocalCoefficients.Lift.coe_uH_apply h _).trans ?_)
    change ((θ (w : G) : Ol l) : Ql l) = ((1 : (Ql l)ˣ) : Ql l)
    rw [z]; simp
  let ν : IdeleGroup₄ k →* ℂˣ := (Units.map ι.toRingHom.toMonoidHom).comp (hecke k (LocalCoefficients.Lift.uH h))
  have hν : ∀ x, (ν x : ℂ) = ι (hecke k (LocalCoefficients.Lift.uH h) x : Ql l) := fun x => rfl
  have cν : Continuous ν := cont_of_ker ν (eventually_hecke_eq_one hc hu) fun a ha => by simp [ν, show _ = _ from ha]
  have tν : ∀ a, ν (principalIdele₄ k a) = 1 := fun a => by
    simp [ν, ((hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).spec k _ _ hc).2.1]
  let ψ : AutomorphicRepresentationsGL.Hecke k := ⟨ν, cν, tν⟩
  refine ⟨ψ, ⟨h, fun P hP hl w => ?_⟩, ?_⟩
  · refine Eq.trans ?_ (congrArg Units.val (LocalCoefficients.Lift.loc_eq_chi_atF ψ (AutomorphicRepresentationsGL.ptk k P hP).v (weilReciprocityMap _ w))).symm
    refine Eq.symm ?_
    change (ν _ : ℂ) = _
    rw [hν]
    exact congrArg (fun y : (Ql l)ˣ => ι y) ((R.loc_rec ClassFieldsTheory.classFieldTheory_of_reciprocity hc _ P hP _ w).trans (R.ext1_mem _ ((weil.le (AutomorphicRepresentationsGL.ptk k P hP)).2 w.2).2))
  · intro a
    have : IsEmpty {w : InfinitePlace k // w.IsReal} := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2
      (IsTotallyComplex.isComplex w.1) w.2⟩
    obtain ⟨x, z⟩ := a
    obtain rfl : x = 1 := funext isEmptyElim
    change ν ((1, z), 1) = 1
    simp [ν, (hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k hc).2 z]

end AutomorphyLifting.E.HalfExponentFrobenius
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp Hecke CycExt)

noncomputable section
namespace AutomorphyLifting.E.HalfExponentFrobenius
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
set_option linter.unusedSectionVars false
variable {K K' : Fld}

lemma z2 : ∀ x y : Multiplicative (ZMod 2), x ≠ 1 → y ≠ 1 → x * y = 1 := by decide

lemma a_k (st : Step 2 K K') {p : G} (hp : p ∈ Gal K) (ha : p ∈ Gal (kp K')) : p ∈ Gal K' := by
  obtain ⟨fK, fK', -, hle, -⟩ := st
  obtain ⟨c, hc⟩ := ka.exists_conj
  by_contra n
  have := fK'.1.two p ha c (PolarisedDeformation.kb.conj_mem hc) n (fK'.1.cx c hc)
  exact fK.1.cx c hc (by simpa using mul_mem (inv_mem hp) (Gal_anti hle this))

theorem two_sub (st : Step 2 K K') {g h : G} (hg : g ∈ Gal (kp K)) (hh : h ∈ Gal (kp K))
    (ng : g ∉ Gal (kp K')) (nh : h ∉ Gal (kp K')) : g * h ∈ Gal (kp K') := by
  have aK := fun {p} (a : p ∈ Gal K) b => a_k st (p := p) a b
  obtain ⟨fK, fK', -, hle, ⟨ξ, hξ, h1, -⟩, -⟩ := st
  have cm := fK.1
  have cm' := fK'.1
  obtain ⟨c, hc⟩ := ka.exists_conj
  have cA : c ∈ Gal (kp K') := PolarisedDeformation.kb.conj_mem hc
  have cK : c ∉ Gal K := cm.cx c hc
  have lK' : Gal K' ≤ Gal (kp K') := Gal_anti cm'.le
  have kK : Gal (kp K') ≤ Gal (kp K) := Gal_anti (hu.totally_real_subfield_mono hle)
  have sq : ∀ p ∈ Gal K, ∀ q ∈ Gal K, p ∉ Gal (kp K') → q ∉ Gal (kp K') → p * q ∈ Gal (kp K') :=
    fun p hp q hq np nq => lK' ((h1 _ (mul_mem hp hq)).1 (by
      rw [hξ p hp q hq]
      exact z2 _ _ (fun e => np (lK' ((h1 p hp).1 e))) fun e => nq (lK' ((h1 q hq).1 e))))
  have nor : ∀ b ∈ Gal (kp K), ∀ x ∈ Gal K, b * x * b⁻¹ ∈ Gal K := fun b hb x hx => by
    by_cases a' : b ∈ Gal K
    · exact mul_mem (mul_mem a' hx) (inv_mem a')
    · have l' := Gal_anti cm.le
      refine cm.two _ (mul_mem hb (l' hx)) _ (inv_mem hb) (fun z => a' ?_) (fun z => a' (by simpa using inv_mem z))
      simpa using mul_mem z (inv_mem hx)
  have red : ∀ x ∈ Gal (kp K), ∃ a ∈ Gal (kp K'), a⁻¹ * x ∈ Gal K := fun x hx => by
    by_cases h : x ∈ Gal K
    · exact ⟨1, one_mem _, by simpa⟩
    · exact ⟨c, cA, cm.two _ (inv_mem (kK cA)) _ hx (fun z => cK (by simpa using inv_mem z)) h⟩
  obtain ⟨a, ha, pa⟩ := red g hg
  obtain ⟨b, hb, pb⟩ := red h hh
  have np : a⁻¹ * g ∉ Gal (kp K') := fun z => ng (by simpa using mul_mem ha z)
  have nq : b⁻¹ * h ∉ Gal (kp K') := fun z => nh (by simpa using mul_mem hb z)
  have p' : b⁻¹ * (a⁻¹ * g) * b ∈ Gal K := by simpa using nor b⁻¹ (inv_mem (kK hb)) _ pa
  have np' : b⁻¹ * (a⁻¹ * g) * b ∉ Gal (kp K') := fun z => np (by
    simpa [mul_assoc] using mul_mem (mul_mem hb z) (inv_mem hb))
  have := sq _ p' _ pb np' nq
  have e : g * h = a * b * (b⁻¹ * (a⁻¹ * g) * b * (b⁻¹ * h)) := by group
  rw [e]
  exact mul_mem (mul_mem ha hb) this

def sg (l : ℕ) [Fact l.Prime] (A : Subgroup G) (g : G) : (Ol l)ˣ := if g ∈ A then 1 else -1

variable {l : ℕ} [Fact l.Prime]

theorem isCh_sg_of_step_two (st : Step 2 K K') : TensorProductLifting.IsCh (Gal (kp K)) (sg l (Gal (kp K'))) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · by_cases x : a ∈ Gal (kp K') <;> by_cases y : b ∈ Gal (kp K')
    · simp [sg, x, y, mul_mem x y]
    · simp [sg, x, y, (mul_mem_cancel_left x).not.2 y]
    · simp [sg, x, y, (mul_mem_cancel_right y).not.2 x]
    · simp [sg, x, y, two_sub st ha hb x y]
  · have : FiniteDimensional ℚ (kp K') := st.2.1.1.tr.1
    have o := isOpen_Gal (kp K')
    have cl : IsClopen (Gal (kp K') : Set G) := ⟨Subgroup.isClosed_of_isOpen _ o, o⟩
    have e : (fun g => ((sg l (Gal (kp K')) g : Ol l) : Ql l)) = fun g => if g ∈ Gal (kp K') then (1 : Ql l) else -1 := by
      funext g
      by_cases h : g ∈ Gal (kp K') <;> simp [sg, h]
    rw [e]
    refine (Continuous.if (fun a ha => ?_) continuous_const continuous_const).continuousOn
    have f : frontier (Gal (kp K') : Set G) = ∅ := cl.frontier_eq
    exact (f ▸ ha : a ∈ (∅ : Set G)).elim

lemma off_of {p : ℕ} {B : Finset ℕ} (hp : p.Prime) (hB : p ∉ B) {P : Ideal Zb} (hP : P.IsMaximal) (m : (p : Zb) ∈ P) :
    Off B P := fun q hq pq c => by
  have ne : q ≠ p := fun e => hB (e ▸ hq)
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes pq hp).2 ne)
  have := congrArg (Int.castRingHom Zb) e
  simp only [map_add, map_mul, map_one, map_intCast, map_natCast, Int.cast_natCast, eq_intCast] at this
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (this ▸ add_mem (P.mul_mem_left _ c) (P.mul_mem_left _ m)))

theorem th_ex [NumberField K] [NumberField K'] (hFl : PolarisedDeformation.K.Fl) (st : Step 2 K K') : ∃ (p : ℕ) (_ : Fact p.Prime) (θ : G → (Ol p)ˣ),
    IsRep (Gal K) (c1 θ) ∧ (∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K, θ g * θ (s * g * s⁻¹) = sg p (Gal (kp K')) g) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ g ∈ WeilDeligneTheory.LocalInertiaGroup K P, θ g = 1 := by
  have st' := st
  obtain ⟨fK, fK', -, hle, -⟩ := st'
  have cm := fK.1
  have cm' := fK'.1
  have fdK' : FiniteDimensional ℚ K' := cm'.fd
  obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_ram K' fdK'
  obtain ⟨p, pb, hp⟩ := Nat.exists_infinite_primes (B.sup id + 1)
  have pB : p ∉ B := fun m => by
    have := Finset.le_sup (f := id) m
    simp only [id] at this
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  let S : Set (Ideal Zb) := {P | P.IsMaximal ∧ (p : Zb) ∈ P}
  obtain ⟨T, hT, inS, cov⟩ := mh1.reps_of hFl cm.fd (S := S) (B := {p}) fun P h =>
    ⟨h.1, fun o => o p (by simp) hp h.2⟩
  have nf := fd_cm K fK
  obtain ⟨_, _⟩ := nf
  have cov' : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∃ i : T, Same K i.1 Q := fun Q a b => by
    have := cov Q ⟨a, b⟩
    simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at this
    obtain ⟨P', m, h⟩ := this
    exact ⟨⟨P', m⟩, h⟩
  have rel : (kp K).relfinrank K = 2 := by
    obtain ⟨E₀, hE, le, -⟩ := fK.2.1
    have := WeilDeligneTheory.A.rel_two cm.tr hE
    rwa [hs.sup_eq fK hE le] at this
  have ch1 : ∀ H : Subgroup G, TensorProductLifting.IsCh H (fun _ : G => (1 : (Ol p)ˣ)) := fun H =>
    ⟨fun _ _ _ _ => by simp, continuousOn_const⟩
  obtain ⟨θ, a1, a2, a3⟩ := WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity p (kp K) K T (fun i => i.1) (sg p (Gal (kp K')))
    (fun _ _ => 1) cm.tr cm.le rel inferInstance (fun i => (inS _ i.2).1)
    (fun i i' h => Subtype.ext (hT.2 _ i.2 _ i'.2 h)) cov'
    (fun i s hs => cov' _ (WeilDeligneTheory.A.max_smul (inS _ i.2).1 s) (mh1.nat_mem_smul.2 (inS _ i.2).2))
    (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (isCh_sg_of_step_two st)) (fun i => WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (ch1 _))
    (fun i i' s _ _ _ g hg => by
      have m : g ∈ Gal K' := hB _ (inS _ i.2).1 (off_of hp pB (inS _ i.2).1 (inS _ i.2).2) hg.1
      simp [sg, Gal_anti cm'.le m])
    (fun i hm j hj => (PadicHodge.local_admissibility_laws p).cris_dR _ _ _ ((WeilDeligneTheory.A.cris_unr (PadicHodge.trans p) (PadicHodge.local_admissibility_laws p)
      ⟨cm.fd, (inS _ i.2).1, hm, WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (ch1 _)⟩ fun _ _ => rfl).2 j hj))
    (fun i => cm.unr _ (inS _ i.2).1)
    (fun v v' c c' a b => by
      obtain ⟨φ, -, h⟩ := a
      obtain ⟨φ', -, h'⟩ := b
      have e1 : c ∈ Gal (kp K') := PolarisedDeformation.kb.conj_mem ⟨φ, h⟩
      have e2 : c' ∈ Gal (kp K') := PolarisedDeformation.kb.conj_mem ⟨φ', h'⟩
      simp [sg, e1, e2])
  refine ⟨p, inferInstance, θ, a1, a2, fun P m hm g hg => ?_⟩
  obtain ⟨i, x, hx, rfl⟩ := cov' P m hm
  have H := (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 a1).1
  have hgK : g ∈ Gal K := hg.2
  have mem : x⁻¹ * g * x ∈ Gal K := mul_mem (mul_mem (inv_mem hx) hgK) hx
  have h1 : θ (x⁻¹ * g * x) = 1 := a3 i _ ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.1 hg.1, mem⟩
  rw [H _ (mul_mem (inv_mem hx) hgK) _ hx, H _ (inv_mem hx) _ hgK] at h1
  have h2 : θ x⁻¹ * θ x = 1 := by rw [← H _ (inv_mem hx) _ hx, inv_mul_cancel]; exact H.one
  have h3 : θ g * (θ x⁻¹ * θ x) = 1 := by rw [← h1]; ac_rfl
  rwa [h2, mul_one] at h3

lemma z3 : ∀ x : Multiplicative (ZMod 2), x * x = 1 := by decide

theorem psi_ex [NumberField K] [NumberField K'] [IsCMField K] (hFl : PolarisedDeformation.K.Fl) (st : Step 2 K K') {s : G} {σ : K' ≃+* K'}
    {η : Hecke K} (C : CycExt K K' 2 s σ η) :
    ∃ ψ : Hecke K, (∀ a, ψ.χ (a, 1) = 1) ∧ ψ.mul (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ψ (IsCMField.complexConj K).toRingEquiv) = η := by
  obtain ⟨p, _, θ, a1, a2, a3⟩ := th_ex hFl st
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota p
  obtain ⟨ψ, h1, h2⟩ := exists_heckeCharacter_of_unramified_above ι a1 a3
  refine ⟨ψ, h2, ?_⟩
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have cm := st.1.1
  have R1 := LocalCoefficients.Lift.isRC_conj h1 (σ := (IsCMField.complexConj K).toRingEquiv) (fun a => AutomorphicRepresentationsGL.La.cc_eq hc a) (fun g hg => quotientKrullDim.conj_mem_gal_of_isCx hc hg)
  have R2 := LocalCoefficients.Lift.rc_mul h1 R1
  obtain ⟨χ, hχ, art⟩ := C.eta
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have fd' : FiniteDimensional ℚ K' := inferInstance
  have hcχ := AutomorphicRepresentationsGL.cont_fin (k := K) fd' fun g hg => (hχ g).2 hg
  have sqχ : ∀ g : Gal K, χ g ^ 2 = 1 := fun g => by
    rw [sq, ← map_mul]
    exact (hχ _).2 ((hξ _).1 (by rw [map_mul]; exact z3 _))
  have chμ : AutomorphicRepresentationsGL.IsChr (Gal K) fun g => ((sg p (Gal (kp K')) g : Ol p) : Ql p) :=
    chr_of (hu.isRep_mono (Gal_anti cm.le) (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (isCh_sg_of_step_two st)))
  have R3 : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η fun g => ((sg p (Gal (kp K')) g : Ol p) : Ql p) := ⟨chμ, fun P hP hl w => by
    have key : ∀ (w : (pt K P hP).W) (g : Gal K), (g : G) = w →
        η.loc (pt K P hP).v (WeilDeligneTheory.weilReciprocityMap (pt K P hP) w) = χ g := fun w g e =>
      (AutomorphicRepresentationsGL.Hecke.loc_apply η _ _).trans ((art _).trans
        (WeilDeligneTheory.F.hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity hcχ (pt K P hP).v P hP (pt K P hP).ov w g _ e (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion (pt K P hP).v _)))
    have gm : (w : G) ∈ Gal K := ((WeilDeligneTheory.weil.le (AutomorphicRepresentationsGL.ptk K P hP)).2 w.2).2
    refine Eq.trans ?_ (congrArg Units.val (key w ⟨w, gm⟩ rfl)).symm
    by_cases m : (w : G) ∈ Gal K'
    · rw [(hχ ⟨w, gm⟩).2 m]
      simp [sg, Gal_anti st.2.1.1.le m]
    · have n1 : χ ⟨w, gm⟩ ≠ 1 := fun e => m ((hχ _).1 e)
      have n2 : χ ⟨w, gm⟩ = -1 := by
        have := sqχ ⟨w, gm⟩
        have e : ((χ ⟨w, gm⟩ : ℂˣ) : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
        rcases (mul_self_eq_one_iff.1 (by rw [← sq]; exact e) : ((χ ⟨w, gm⟩ : ℂˣ) : ℂ) = 1 ∨ ((χ ⟨w, gm⟩ : ℂˣ) : ℂ) = -1) with h | h
        · exact absurd (Units.ext h) n1
        · exact Units.ext (by simpa using h)
      have n3 : (w : G) ∉ Gal (kp K') := fun z => m (a_k st gm z)
      rw [n2]
      simp [sg, n3]⟩
  exact LocalCoefficients.Lift.rc_inj R2 R3 fun g hg => by
    have := congrArg (fun x : (Ol p)ˣ => ((x : Ol p) : Ql p)) (a2 c (PolarisedDeformation.kb.conj_mem hc) (cm.cx c hc) g hg)
    simpa using this

end AutomorphyLifting.E.HalfExponentFrobenius
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp Hecke CycExt)
open AutomorphicTensorProduct (WBC cf twI)

noncomputable section
namespace AutomorphyLifting.E.HalfExponentFrobenius
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open PolarisedDeformation.kj (T T_unit weakBaseChange_conj_dual isUnitaryConjSelfDual_of_fixed eq_of_singleton_cuspForm_eq eta_pow)
set_option linter.unusedSectionVars false
variable {n l : ℕ} [Fact l.Prime] {K K' : Fld} [NumberField K] [NumberField K'] {s : G} {σ : K' ≃+* K'} {η : Hecke K}

theorem regularAlgebraic_twist_finiteOrder₂ (wo : AutomorphicRepresentationsGL.T.WtOps) {π : Cusp K (Fin n)} (h : π.IsRegularAlgebraic) {κ : Hecke K} {N : ℕ} (hN : 0 < N)
    (e : ∀ x, κ.χ x ^ N = 1) : (π.tw κ).IsRegularAlgebraic := by
  rw [(wo K n _).2.2.2.1] at h ⊢
  intro τ
  rw [((wo K n _).1 τ).1, (wo K n π).2.2.2.2 κ N hN e, ← ((wo K n π).1 _).1]
  exact h _

theorem two_case (I : PolarisedDeformation.IsobaricInputs) (hG : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up) (hFl : PolarisedDeformation.K.Fl) (wo : AutomorphicRepresentationsGL.T.WtOps)
    (st : Step 2 K K') (C : CycExt K K' 2 s σ η) [IsCMField K] [IsCMField K'] (q1 : AutomorphicTensorProduct.IsUnramifiedCMField K) (q2 : AutomorphicTensorProduct.IsUnramifiedCMField K')
    (hn : 0 < n) {ι : Ql l ≃+* ℂ} {a : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (u : a.Unitary) (u' : π'.Unitary)
    (ec : π'.cj (IsCMField.complexConj K').toRingEquiv = π'.dual) (bca : IsWeakBaseChangeOf a π') (ra' : π'.IsRegularAlgebraic) :
    ∃ (b : Cusp K (Fin n)) (r₀ : Rep n (Ol l)), b.Unitary ∧ IsWeakBaseChangeOf b π' ∧ IsAttachedHalfExponent b ι (hf n) r₀ := by
  have bca' := bca
  obtain ⟨hle, hn', w⟩ := bca
  have tw : FieldTower₃ K K' := Relation.ReflTransGen.single ⟨2, st⟩
  have hF : BaseChangeAndInduction.Formal C := I.desc K K' 2 s σ η C Nat.prime_two q1 q2
  obtain ⟨j, hj⟩ := hF.2.2.2.2 (cf a hn) (cf (T a) hn) (cf π' hn) (by simpa [AutomorphicTensorProduct.Unit] using u)
    (by simpa [AutomorphicTensorProduct.Unit] using T_unit u) (by simpa [AutomorphicTensorProduct.Unit] using u') w (weakBaseChange_conj_dual I.wops hn ec w)
  have hj : T a = a.tw (η.pow j) := eq_of_singleton_cuspForm_eq (hn := hn) (by simpa [twI] using hj)
  have sq : ∀ x, η.χ x ^ 2 = 1 := eta_pow C
  have ra1 := DescentStepTower.regularAlgebraic_of_baseChange₃ hUp st.1 tw u u' bca' ra'
  rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨m, rfl⟩
  · have e0 : a.tw (η.pow j) = a := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one a fun x => by
      simp only [AutomorphicRepresentationsGL.Hecke.pow]
      change η.χ x ^ (j : ℤ) = 1
      rw [zpow_natCast, ht, ← two_mul, pow_mul, sq, one_pow]
    obtain ⟨⟨r₀, a0, -⟩, -⟩ := hG l n K ι a hn st.1 (isUnitaryConjSelfDual_of_fixed u (hj.trans e0)) ra1
    exact ⟨a, r₀, u, bca', a0⟩
  · obtain ⟨ψ, f1, f2⟩ := psi_ex hFl st C
    obtain ⟨N, hN, fN⟩ := AutomorphicRepresentationsGL.fin_order ψ f1
    have uh : BaseChangeAndInduction.UH ψ := fun x => Complex.norm_eq_one_of_pow_eq_one
      (by rw [← Units.val_pow_eq_pow_val, fN, Units.val_one]) hN.ne'
    have ua := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary a ψ uh u
    have Ta : T (a.tw ψ) = a.tw ψ := by
      rw [T, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.cusp_conj_twist, AutomorphicRepresentationsGL.dual_tw]
      change (T a).tw _ = _
      rw [hj, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_tw]
      refine congrArg a.tw (AutomorphicRepresentationsGL.Hecke.ext' fun x => congrArg Units.val ?_)
      change η.χ x ^ ((2 * m + 1 : ℕ) : ℤ) * (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ψ (IsCMField.complexConj K).toRingEquiv).χ x ^ (-1 : ℤ) = ψ.χ x
      have h1 : η.χ x = ψ.χ x * (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ψ (IsCMField.complexConj K).toRingEquiv).χ x :=
        (congrArg (fun κ : Hecke K => κ.χ x) f2).symm
      have e1 : η.χ x ^ ((2 * m + 1 : ℕ) : ℤ) = η.χ x := by
        rw [zpow_natCast, pow_succ, pow_mul, sq, one_pow, one_mul]
      rw [e1, h1]
      simp
    obtain ⟨⟨r₁, a1, -⟩, -⟩ := hG l n K ι _ hn st.1 (isUnitaryConjSelfDual_of_fixed ua Ta) (regularAlgebraic_twist_finiteOrder₂ wo ra1 hN fN)
    obtain ⟨ν, hν⟩ := LocalCoefficients.rChar (ψ.pow (-1)) (fun _ => 0) (fun x h2 _ => by
      obtain ⟨y, z⟩ := x
      obtain rfl : z = 1 := h2
      change ψ.χ (y, 1) ^ (-1 : ℤ) = _
      simp [f1]) ι
    have r1 : IsRep (Gal K) (c1 ν) := WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 hν.ch
    have A1 : PolarisedDeformation.IsAttachedIntegerExponent (ψ.pow (-1)).cusp ι 0 (c1 ν) := quotientKrullDim.attached_of_heckeCharacter ι 0 ν r1 hν.rc fun g _ => by simp
    have A2 : IsAttachedHalfExponent (ψ.pow (-1)).cusp ι 0 (c1 ν) := ((hAt l 1 K ι _ 0 (c1 ν)).1 0 (by simp)).2 A1
    have a2 := ((hAt l n K ι _ (hf n) r₁).2 hn ua a1).2.1 _ _ ν A2
    have e : (a.tw ψ).tw (ψ.pow (-1)) = a := by
      rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_tw]
      refine AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one a fun x => ?_
      change ψ.χ x * ψ.χ x ^ (-1 : ℤ) = 1
      simp
    rw [e, add_zero] at a2
    exact ⟨a, _, u, bca', a2⟩

theorem step (I : PolarisedDeformation.IsobaricInputs) (hG : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up) (hFl : PolarisedDeformation.K.Fl) (wo : AutomorphicRepresentationsGL.T.WtOps) {d : ℕ}
    {ι : Ql l ≃+* ℂ} {π' : Cusp K' (Fin n)} {R : Rep n (Ol l)} (st : Step d K K')
    (h1n : 1 < n) (csd' : IsUnitaryConjSelfDual π') (ra' : π'.IsRegularAlgebraic) (r : IsRep (Gal K) R)
    (pol : Pol (kp K) K (eps l) (gen R)) (irr : Irr (Gal K') (gen R)) (h' : IsAttachedHalfExponent π' ι (hf n) R) :
    ∃ π : Cusp K (Fin n), IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ IsAttachedHalfExponent π ι (hf n) R ∧ (π'.Wt 0 → π.Wt 0) := by
  obtain ⟨⟨⟨i1, c1⟩, ⟨i2, c2⟩⟩, s, σ, η, C⟩ := PolarisedDeformation.step_cyc st
  have hd : d.Prime := st.2.2.1
  have hn : 0 < n := lt_trans zero_lt_one h1n
  have u' : π'.Unitary := csd'.1
  have tw : FieldTower₃ K K' := Relation.ReflTransGen.single ⟨d, st⟩
  have hfix := cj_eq_self_of_isAttachedHalfExponent hAt I.glob C hn u' r h'
  obtain ⟨a, ua, bca⟩ := ka.descent I.glob I.ai I.desc c1 c2 C hd hn u' hfix
  obtain ⟨_, cm', ec⟩ := id csd'
  have ex : ∃ (b : Cusp K (Fin n)) (r₀ : Rep n (Ol l)), b.Unitary ∧ IsWeakBaseChangeOf b π' ∧ IsAttachedHalfExponent b ι (hf n) r₀ := by
    by_cases h2 : d = 2
    · subst h2
      exact two_case I hG hAt hUp hFl wo st C c1 c2 hn ua u' ec bca ra'
    · obtain ⟨hle, hn', w⟩ := id bca
      obtain ⟨k, csdk⟩ := PolarisedDeformation.kj.odd_case I.wops I.desc I.p1 C hd h2 c1 c2 hn ua u' ec w
      obtain ⟨bc1, u1⟩ := ka.baseChange_twist_pow_and_unitary I.p1 C hd ua u' bca k
      obtain ⟨⟨r₀, a0, -⟩, -⟩ := hG l n K ι _ hn st.1 csdk (DescentStepTower.regularAlgebraic_of_baseChange₃ hUp st.1 tw u1 u' bc1 ra')
      exact ⟨_, r₀, u1, bc1, a0⟩
  obtain ⟨b, r₀, ub, bcb, a0⟩ := ex
  have a0' : IsAttachedHalfExponent π' ι (hf n) r₀ := (((hAt l n K ι b (hf n) r₀).2 hn ub a0).1 K' π' C.le).1 bcb
  have iso := (((hAt l n K' ι π' (hf n) R).2 hn u' h').2.2.2.1 r₀ a0').2.1 irr
  obtain ⟨X, c, hB, hc, hc1⟩ := ka.schur_tw (Gal_anti C.le) (ka.cyclicExtension_conj_mem_gal C) r.1.gen a0.1.1.gen hn irr iso
  obtain ⟨χ, hχ, aη⟩ := C.eta
  obtain ⟨j, hj⟩ := ka.char_pow C hd hχ ι hc hc1
  have att3 := isAttachedHalfExponent_tw_pow_neg I.glob C hχ aη hn a0 r X hB j hj
  obtain ⟨bc2, u2⟩ := ka.baseChange_twist_pow_and_unitary I.p1 C hd ub u' bcb (-(j : ℤ))
  have csd2 := conjSelfDual_of_isAttachedHalfExponent I.smo I.glob st.1.1 hn u2 r pol att3
  exact ⟨_, csd2, DescentStepTower.regularAlgebraic_of_baseChange₃ hUp st.1 tw u2 u' bc2 ra', att3, DescentStepTower.wt_of hUp st.1 tw u2 u' bc2⟩

end AutomorphyLifting.E.HalfExponentFrobenius
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis.LinkedSegments (supp)

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
theorem galoisRepresentationExistsEveryRank_of_principalSeries (hW : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) (hP : UnitaryTraceFormula.GaloisPrincipalSeriesSplit) (hAt : AutomorphyLifting.E.At) : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank := by
  intro l n _ K _ ι π hn fd conjSelfDual₂ ra
  obtain ⟨_, u⟩ := fd_cm K fd
  obtain ⟨un, _, cs⟩ := conjSelfDual₂
  have rc : π.IsRegularAlgebraicConjSelfDual := ⟨ra, cs⟩
  obtain ⟨r, rep, ss, cr, fr⟩ := hW K l ι n π hn rc
  have att : IsAttachedHalfExponent π ι (hf n) r := by
    obtain ⟨B, hB⟩ := ka.sph_AE π
    refine ⟨rep, B ∪ {l}, fun P m o => ?_⟩
    have o1 : Off B P := fun p a => o p (by simp [a])
    have o3 : (l : Zb) ∉ P := o l (by simp) Fact.out
    have sp := hB P m o1
    obtain ⟨_, s⟩ := id sp
    have F := fr _ (DescentStepTower.ovr P m) (fun h => o3 ((kc.mem_pt l m).1 h)) s
    exact ⟨sp, F.1, fun φ hφ => (F.2 φ hφ).trans (HalfExponentFrobenius.hp_HP hn π P m)⟩
  refine ⟨⟨r, att, ss⟩, fun R aR sR => ?_⟩
  obtain ⟨r₁, -, f₁⟩ := HalfExponentFrobenius.isAttachedHalfExponent_iff_hasFr.1 att
  obtain ⟨r₂, -, f₂⟩ := HalfExponentFrobenius.isAttachedHalfExponent_iff_hasFr.1 aR
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev ka.cheb n l K ι (gen r) (gen R) _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r₁) (AutomorphicRepresentationsGL.isRep_genericFibre r₂) ss sR f₁ f₂
  have trc : ∀ g ∈ Gal K, (gen R g).val.trace = (gen r g).val.trace := fun g hg => by
    rw [hX g hg, Units.val_mul, Units.val_mul]
    exact Matrix.trace_units_conj _ _
  have frR : ∀ (w : AutomorphicTensorProduct.Pl K) (v : UnitarySimilitudeShimura.Over K w), w ∉ UnitaryTraceFormula.ovP K l → (π.loc w).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K v.P R (UnitaryTraceFormula.NormalizedHeckePolynomial n w (AutomorphicTensorProduct.sat (π.loc w))) := fun w v a b => DescentStepTower.fr_tr aR.1 hX (fr w v a b)
  have cm := fd.1
  refine ⟨fun s hs sn g hg => ?_, fun P m nl => ⟨fun ⟨_, s⟩ => ?_, fun spl => ?_⟩⟩
  · have hc : s * g * s⁻¹ ∈ Gal K := cm.two _ (mul_mem hs (Gal_anti cm.le hg)) _ (inv_mem hs)
      (fun z => sn (by simpa using mul_mem z (inv_mem hg))) (fun z => sn (by simpa using inv_mem z))
    rw [trc _ hc, trc _ (inv_mem hg)]
    exact kc.pol_of cm rep cr s hs sn g hg
  · have F := frR _ (DescentStepTower.ovr P m) (fun h => nl ((kc.mem_pt l m).1 h)) s
    exact ⟨F.1, fun φ hφ => (F.2 φ hφ).trans (HalfExponentFrobenius.hp_HP hn π P m)⟩
  · have key := hP K l ι u n π R hn rc aR.1 sR frR P m nl ((ke.spl_iff K P m).1 spl)
    refine ⟨fun Y ps => ?_, key⟩
    obtain ⟨hP', ξ, b, rfl, cont, sp, lk, hχ⟩ := kc.exists_fin_chars_of_principalSeries hn ps
    obtain ⟨⟨e, he, hR⟩, tr⟩ := key ξ cont sp lk
    exact kc.inertialType_of_galoisChar_eq aR.1 he hR tr b hχ
end AutomorphyLifting.E

namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

theorem towerDescentEveryRank_of_wtOps (I : PolarisedDeformation.IsobaricInputs) (hG : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up) (hFl : PolarisedDeformation.K.Fl) (wo : AutomorphicRepresentationsGL.T.WtOps) :
    AutomorphyLifting.E.TowerDescentEveryRank := by
  intro l n _ K K' _ _ ι π' R h1n fd tw csd' ra' r _ pol irr h'
  have hn : 0 < n := lt_trans zero_lt_one h1n
  have hle : K ≤ K' := (ke.fieldTower_isUnramifiedCMField_and_le tw fd).2
  have main : Fd K → IsRep (Gal K) R → Pol (kp K) K (eps l) (gen R) →
      ∃ π : Cusp K (Fin n), IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ IsAttachedHalfExponent π ι (hf n) R ∧ (π'.Wt 0 → π.Wt 0) := by
    refine da.fieldTower_induction_bottom (K' := K') (Q := fun a _ _ => Fd a → IsRep (Gal a) R →
      Pol (kp a) a (eps l) (gen R) →
      ∃ π : Cusp a (Fin n), IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ IsAttachedHalfExponent π ι (hf n) R ∧ (π'.Wt 0 → π.Wt 0))
      (fun _ _ _ => ⟨π', csd', ra', h', id⟩) (fun a a' _ _ _ _ d s σ η C h st _ _ _ ih fa ra pa => ?_) tw hle
    obtain ⟨π₁, c1, r1, a1, w1⟩ := ih st.2.1 (hu.isRep_mono (Gal_anti C.le) ra)
      (hu.isPolarisedOnTraces_mono (c := n - 1) fa st.2.1 C.le pa)
    obtain ⟨π₀, c0, r0, a0, w0⟩ := HalfExponentFrobenius.step I hG hAt hUp hFl wo st h1n c1 r1 ra pa (hu.irr_mono (Gal_anti h) irr) a1
    exact ⟨π₀, c0, r0, a0, fun w => w0 (w1 w)⟩
  obtain ⟨π, c, ra, a, w⟩ := main fd r pol
  exact ⟨π, c, ra, (((hAt l n K ι π (hf n) R).2 hn c.1 a).1 K' π' hle).2 h', a, w⟩

end AutomorphyLifting.E
end
end
