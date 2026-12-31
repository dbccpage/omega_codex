import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Polarisation.Involution
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Polarisation.Conjugation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.Uniqueness
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.PluckerCone
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Identities
noncomputable section
namespace ArtinSoluble.L.Rep.Polar
open Lines hiding lower
open Polynomial IsLocalRing Expansion
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ k ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [Field k] {S T : Lev D.K}
  {x : 𝔸 D.B Λ S →+* k} {γ : D.GK} [Fintype ι] [DecidableEq ι] {Q : ι → Marked p} {θ : Sys D Λ} {F : 𝔸 D.B Λ S ≃ₐ[Λ] 𝔸 D.B Λ S}
  {ρ : Det D.GK (ZMod p) Λ}
set_option linter.unusedSectionVars false

variable (D) in
def cE : D.GK ≃* D.GK :=
  ⟨⟨D.cK, D.conjGaloisGroupK _ (inv_mem D.c_mem_F), fun _ => by ext; simp [mul_assoc], fun _ => by ext; simp [mul_assoc]⟩, map_mul D.cK⟩

theorem coe_conjEquiv (g : D.GK) : (cE D g : 𝔾 p) = D.c * g * D.c⁻¹ := rfl

theorem cK_mem_kerH_of_cStable (hc : D.CStable S.S) (g : D.GK) (h : g ∈ ramificationClassKer S) : D.cK g ∈ ramificationClassKer S := by
  refine ⟨?_, (QuotientGroup.eq_one_iff _).2 (conj_mem_clKer_of D.c (fun _ => D.conj_mem_K D.c_mem_F) (hc.mem_of_c_smul S.level.stable) g
    ((QuotientGroup.eq_one_iff _).1 h.2))⟩
  refine (ramKer_le_iff (L := (ramKer D.K D.pR).comap (MulAut.conj D.c).toMonoidHom) D.isGoodModulus_basePlaces.stable
    ((isClosed_ramKer _ _).preimage (f := fun x => D.c * x * D.c⁻¹) (by fun_prop))).2 (fun w hw y hy => ?_) h.1
  exact I_le_ramKer _ (mt (c_mem_iff D.conjStable_basePlaces D.isGoodModulus_basePlaces w).1 hw) ⟨Place.conj_mem_I_smul.2 hy.1, D.conj_mem_K D.c_mem_F hy.2⟩

theorem chi_inertia {w} (hw : w ∉ S.S) {g : D.GK} (h : ↑g ∈ w.I) : chi x g = 1 := by
  change Units.map x.toMonoidHom ((S.edge D.B).univ Λ (Torus.ofCl _ _ (toCl _ _ g))) = 1
  rw [toCl_inertia hw h, map_one, map_one, map_one]

theorem good_add {Z} (h : D.IsGoodModulus Z) (t : θ.Through x Q) : D.IsGoodModulus (Z ∪ primes D.K Q) := by
  refine ⟨⟨h.toIsLevel.union (isPrimeSet_primes _ _), fun _ a => .inl (h.R_subset a)⟩, ?_, ?_⟩ <;>
    rintro w (a | ⟨_, ⟨i, rfl⟩, g, hg, rfl⟩) n
  exacts [h.good w a n, (D.good_smul (D.K_le_F hg)).2 (t.good i), h.deep w a n, (t.deep i).deep.smul hg]

theorem compare {B : Type} [CommRing B] {f : B →+* k} {a b : B} {u v : ι → Bˣ} {d d'} (h1 : ∀ i, f (u i) = 1 ∧ f (v i) = 1)
    (free : ∀ c, form c (fun i => (u i).1 - 1) (fun i => 1 - (v i).1) = 0 → ∀ J, f (c J) = 0) (ab : b ∣ a)
    (h : HasExpansion f a (fun i => u i - 1) (fun i => 1 - v i) d)
    (h' : HasExpansion f b (fun i => ↑(u i)⁻¹ - 1) (fun i => 1 - ↑(v i)⁻¹) d') : ∃ t, ∀ J, d J = t * d' J := by
  obtain ⟨t, rfl⟩ := ab
  obtain ⟨s, c, hs, e, hc⟩ := h
  obtain ⟨s', c', hs', e', hc'⟩ := HasExpansion.factor (f := f) (θ := b) (D := d') (X := fun i => (u i).1 - 1) (Y := fun i => 1 - (v i).1)
    (a := fun i => -↑(u i)⁻¹) (b := fun i => -↑(v i)⁻¹) (by simpa only [mul_neg, sub_mul, Units.mul_inv, one_mul, neg_sub] using h')
  refine ⟨f t * (-1) ^ Fintype.card ι, fun J => (hs.mul hs').mul_left_cancel ?_⟩
  have := free (fun J => s' * c J - s * t * c' J) (by
    simp only [form, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at e e' ⊢
    rw [← e, ← e']; ring) J
  simp only [map_sub, map_mul, hc, hc', Expansion.map_mono, map_neg, map_units_inv, h1, inv_one, mono_const] at this
  linear_combination this

theorem chi_lower (ST : S.S ⊆ T.S) (g) : chi (x.comp (lower D.B ST)) g = chi x g :=
  Units.ext (by rw [coe_chi, RingHom.comp_apply, lower_univ, coe_chi])

theorem lower_one (ST : S.S ⊆ T.S) (t : θ.Through x Q) (i) :
    chi (x.comp (lower D.B ST)) (inK D.K (Q i).τ) = 1 ∧ chi (x.comp (lower D.B ST)) (inK D.K (Q i).φ) = 1 := by
  refine ⟨(chi_lower ST _).trans (chi_inertia (t.not_mem i) ?_), (chi_lower ST _).trans (t.through i)⟩
  rw [inK_of_mem (t.deep i).isTau.1.2]
  exact (t.deep i).isTau.1.1

theorem univ_eq_one {g} (h : chi x g = 1) : x (univ D.B Λ S g) = 1 := by rw [← coe_chi, h, Units.val_one]

theorem IsFlip.val_deep [Algebra ℤ_[p] Λ] (hF : IsFlip F) {w : Place p} (hw : w.IsDeep D.K) {g} (a : g ∈ w.D) (b : g ∈ D.K.toSubgroup) :
    F (univ D.B Λ S (inK D.K (D.c * g * D.c⁻¹))) = ((univ D.B Λ S (inK D.K g))⁻¹).1 := by
  rw [show inK D.K (D.c * g * D.c⁻¹) = D.cK ⟨g, b⟩ from inK_coe _ (D.cK ⟨g, b⟩), inK_of_mem b]
  exact hF.flip_univ_conj_eq_inv (g := ⟨g, b⟩) (hw.2 ⟨a, b⟩)

theorem IsFlip.push [Algebra ℤ_[p] Λ] (hF : IsFlip F) (q : ∀ i, (Q i).IsDeep D.K) {y : 𝔸 D.B Λ S →+* k} {a d} (hy : ∀ a, x (F a) = y a)
    (e : HasExpansion y a (fun i => univ D.B Λ S (inK D.K (D.c • Q i).τ) - 1) (fun i => 1 - univ D.B Λ S (inK D.K (D.c • Q i).φ)) d) :
    HasExpansion x (F a) (fun i => ((univ D.B Λ S (inK D.K (Q i).τ))⁻¹).1 - 1) (fun i => 1 - ((univ D.B Λ S (inK D.K (Q i).φ))⁻¹).1) d := by
  obtain ⟨π, hπ⟩ : ∃ π : 𝔸 D.B Λ S →+* 𝔸 D.B Λ S, ∀ a, π a = F a := ⟨F.toAlgHom.toRingHom, fun _ => rfl⟩
  have := e.push π x fun a => by rw [hπ, hy]
  simp only [π.map_sub, π.map_one] at this
  simpa only [hπ, Marked.smul_τ, Marked.smul_φ, fun i => hF.val_deep (q i).deep (q i).isFrob.mem_D (q i).isFrob.1,
    fun i => hF.val_deep (q i).deep (Place.I_le_D _ (q i).isTau.1.1) (q i).isTau.1.2] using this

theorem cancel {α : Type} {a b : k} {d d' : α → k} (E : a ≠ 0) (h : ∃ t, ∀ J, a * d J = t * (b * d' J)) : ∃ t : k, d = t • d' :=
  h.elim fun t h => ⟨t * b / a, funext fun J => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff E, mul_comm, h, mul_assoc]⟩

variable [IsDomain Λ]

theorem exists_sound (h : IsWide x γ) (hρ : IsDet ρ θ.H) (irr : ρ.IrreducibleAt ⊤ ⊥) (root : (ρ.poly γ).eval 1 = 0)
    (simple : (ρ.poly γ).derivative.eval 1 ≠ 0) : ∃ (A : Type) (_ : CommRing A) (_ : CA.IsCNL A) (_ : Algebra A k) (r l : _),
      ρ.map (x.comp (algebraMap Λ _)) = .of r ∧ Sound x γ false A r l := by
  let _ := (x.comp (algebraMap (Iwasawa Λ (Torus D.K.toSubgroup S.S)) _)).toAlgebra
  have : CA.IsCNL (Iwasawa Λ (Torus D.K.toSubgroup S.S)) := {}
  exact ⟨_, _, this, _, h.exists_sound hρ (.id _) (fun _ => rfl) irr root simple rfl⟩

theorem solves (hb : θ.b = false) (hρ : IsDet ρ θ.H) (tie : θ.GenericKuriharaRelation₂ ρ) (hc : D.CStable S.S) (h : IsWide x γ)
    (hγ : Fix.IsPivot D.B D.toR ρ γ) (hx : chi x (D.cK γ) ≠ 1) {A : Type} [CommRing A] [CA.IsCNL A] [Algebra A k] {r l}
    (hr : ρ.map (x.comp (algebraMap Λ _)) = .of r) (s : Sound x γ false A r l) (q : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ) :
    θ.Through x Q ∧ ∃ d, θ.IsKurihara₂ x Q d ∧ d ∈ forms (K := D.K) A (tw x false r) S.S Q (fun _ => l) ∧
      (Separates (K := D.K) A (tw x false r) S.S Q (fun _ => l) → d ≠ 0) := by
  have L : θ.AreLines x Q r fun _ => l := q.areLines h.good h.through (by rw [hb]; rfl) hγ.good hγ.ell
    (fun i => by rw [q.H_eq h.good hρ hγ, hγ.root]) s.rep s.line
  rw [← hb] at s ⊢
  obtain ⟨d, hd, -, m⟩ := tie.tie_of_genericKuriharaRelation hρ γ hγ S A k x r l hr s ι Q _ L
  exact ⟨L.toThrough h.good, d, hd, m (.inl (Field.toIsField k)), fun a => (tie γ hγ S A k x r l h hr s ι Q _ L (q.clear hc hx) d hd a).2⟩

theorem eul_ne_zero (h : IsWide x γ) (gT : D.IsGoodModulus T.S) {Z} (hZ : Z ⊆ T.S \ S.S)
    (hx : ∀ w ∈ Z, ∀ φ : D.GK, w.IsFrob D.K φ → chi x φ ≠ 1) : x (θ.eul S Z) ≠ 0 := by
  have mul (a b) (ha : x a ≠ 0) (hb : x b ≠ 0) : x (a * b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero ha hb
  refine finprod_induction (x · ≠ 0) (by simp) mul fun v => finprod_induction (x · ≠ 0) (by simp) mul fun hv => ?_
  generalize v.out = w at hv
  have hφ := Classical.epsilon_spec (w.exists_isFrob D.K)
  generalize Classical.epsilon (w.IsFrob D.K) = φ at hφ
  obtain ⟨wT, wS⟩ := hZ hv
  have wp := mt (S.level.pPlaces_subset ·) wS
  rw [inK_of_mem hφ.1]
  refine h.at_ne_zero (hx w hv _ hφ) fun e => ?_
  have := θ.normRel.coeff_zero w (mt (h.good.R_subset ·) wS) (gT.good w wT wp) (gT.deep w wT wp)
  rw [coeff_zero_eq_eval_zero] at this
  simpa [this] using congrArg (eval 0) e

variable [Algebra ℤ_[p] Λ] (h : IsWide x γ) (hc : D.CStable S.S)
  (fl : ∀ T : Lev D.K, S.S ⊆ T.S → D.IsGoodModulus T.S → D.CStable T.S → ∃ G, IsFlip (S := T) G ∧ G (θ.Θ T) ∣ θ.Θ T)
include h hc fl

theorem kuriharaForm_eq_smul_flip (hF : IsFlip F) (t : θ.Through x Q) (t' : θ.Through (flip x F) fun i => D.c • Q i)
    (hx : ∀ i, chi x (inK D.K (D.c • Q i).φ) ≠ 1) {d d'} (hd : θ.IsKurihara₂ x Q d) (hd' : θ.IsKurihara₂ (flip x F) (fun i => D.c • Q i) d') :
    ∃ a : k, d = a • d' := by
  have g₁ := good_add (good_add h.good t) t'
  have self (Q : ι → Marked p) (i) : (Q i).w ∈ primes D.K Q := Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩
  obtain ⟨T, le, gT, cT, tame, new⟩ := exists_tame x (T := ⟨_, g₁.toIsLevel⟩) g₁ (fun _ a => .inl (.inl a))
    (t.anti S.level.pPlaces_subset) (fun i => .inl (.inr (self Q i))) (isPrimeSet_empty _)
  have ST : S.S ⊆ T.S := fun _ a => le (.inl (.inl a))
  obtain ⟨G, hG, dvd⟩ := fl T ST gT fun w hw => by
    rcases em (w ∈ S.S ∪ primes D.K Q ∪ primes D.K fun i => D.c • Q i) with ((a | a) | a) | a
    · exact ST (hc w a)
    · exact le (.inr ((mem_primes coe_conjEquiv w).2 a))
    · obtain ⟨w, rfl⟩ := MulAction.surjective D.c w
      rw [← mul_smul]
      exact le (.inl (.inr ((isPrimeSet_primes _ _).stable _ (D.N_le_K D.c_sq) _ ((mem_primes coe_conjEquiv w).1 a))))
    · exact (cT w ⟨hw, a⟩).1
  have E : x (θ.eul S (T.S \ (S.S ∪ primes D.K Q))) ≠ 0 := by
    refine eul_ne_zero h gT (fun _ a => ⟨a.1, fun b => a.2 (.inl b)⟩) fun w hv φ hφ e => ((new w ⟨hv.1, ?_⟩).2 φ hφ).1 (h.ell _ e)
    rintro (a | ⟨_, ⟨i, rfl⟩, g, hg, rfl⟩)
    · exact hv.2 a
    have f := (t'.deep i).isFrob
    have := chi_inertia (x := x) (fun a => hv.2 (.inl a)) (g := φ⁻¹ * (⟨g, hg⟩ * ⟨_, f.1⟩ * ⟨g, hg⟩⁻¹)) (hφ.isFrob_iff.1 (f.smul hg)).1
    simp only [map_mul, map_inv, e, inv_one, one_mul, mul_inv_cancel_comm] at this
    exact hx i (by rwa [inK_of_mem f.1])
  have one := lower_one ST t
  have e := hd T ST gT fun i => le (.inl (.inr (self Q i)))
  have e' := hd' T ST gT fun i => le (.inr (self (fun i => D.c • Q i) i))
  replace e' := hG.push (x := x.comp (lower D.B ST)) t.deep
    (fun y => by rw [RingHom.comp_apply, RingHom.comp_apply, flip_apply, hF.lower_eq hG]) e'
  have := compare (fun i => ⟨univ_eq_one (one i).1, univ_eq_one (one i).2⟩) (fun _ => tame.free one) dvd e e'
  exact cancel E this

theorem trace_conjugate_eq_trace_inv [CharZero Λ] (hb : θ.b = false) (hρ : IsDet ρ θ.H) (irr : ρ.IrreducibleAt ⊤ ⊥) (tie : θ.GenericKuriharaRelation₂ ρ)
    (hγ : Fix.IsPivot D.B D.toR ρ γ) (simple : (ρ.poly γ).derivative.eval 1 ≠ 0)
    (conj : (ρ.poly (D.cK γ)).eval 1 = 0 ∧ (ρ.poly (D.cK γ)).derivative.eval 1 ≠ 0) (hx : chi x (D.cK γ) ≠ 1) (g : D.GK) :
    ρ.trace (D.cK g) = ρ.trace g⁻¹ := by
  have : CharZero k := charZero_of_injective_ringHom (injective h)
  obtain ⟨F, hF, -⟩ := fl S subset_rfl h.good hc
  have h' := hF.isWide h hc
  have cS := c_mem_iff hc h.good
  obtain ⟨A, _, _, _, r, l, hr, s⟩ := exists_sound h hρ irr hγ.root simple
  obtain ⟨A', _, _, _, r', l', hr', s'⟩ := exists_sound h' hρ irr conj.1 conj.2
  have inf {u : kˣ} (a : ∀ n > 0, IsUnit ((u : k) ^ n - 1)) : ¬ IsOfFinOrder u := fun f =>
    f.exists_pow_eq_one.elim fun n e => (a n e.1).ne_zero (by rw [← Units.val_pow_eq_pow_val, e.2]; simp)
  obtain ⟨v, hv, τ, hτ, o⟩ := s.ram
  have ad := (s.adapted hγ.eps hv hτ (inf o)).1
  have reg : Regular (K := D.K) A' ((tw (flip x F) false r').pull (cE D).toMonoidHom) S.S := by
    obtain ⟨v, hv, τ, hτ, o⟩ := s'.ram
    exact regular_conj coe_conjEquiv cS (s'.adapted ((cyclotomic_conj γ).trans hγ.eps) hv hτ (inf o)).1.toRegular
  have fc := @fun n Q => forms_conj (A := A') (W := tw (flip x F) false r') (ι := Fin n) (Q := Q) (ℓ := fun _ => l') coe_conjEquiv cS
  have tw_eq (x : 𝔸 D.B Λ S →+* k) (r g) : tw x false r g = (chi x g : k) • r g := by simp [tw]
  have hV (g) : (tw (flip x F) false r').pull (cE D).toMonoidHom g = (chi (flip x F) (D.cK g) : k) • r' (D.cK g) := tw_eq ..
  generalize (tw (flip x F) false r').pull (cE D).toMonoidHom = V at reg fc hV
  have hW (g) : V.tate A' g = (chi x g : k) • (r' (D.cK g⁻¹)).transpose := by
    obtain ⟨j, -, hj⟩ := s'.base
    rw [MatRep.tate_apply, hV, Matrix.transpose_smul, smul_smul,
      epsChar_eq s'.rep.p_mem ((j.comp (algebraMap Λ _)).comp (algebraMap ℤ_[p] Λ)), RingHom.comp_apply, RingHom.comp_apply, ← hj,
      ← IsScalarTower.algebraMap_apply Λ, flip_apply, F.commutes, ← cyclotomic_conj, ← hF.chi_mul, map_conj_conj_eq, mul_right_comm, map_inv, map_inv,
      Units.mul_inv, one_mul]
  have same {g : D.GK} (hg : ↑g ∈ ramKer D.K D.pR) : V.tate A' g = tw x false r g := by
    have st := D.isGoodModulus_basePlaces.stable
    have : r' (D.cK g⁻¹) = 1 := (isRep_conj coe_conjEquiv (c_mem_iff D.conjStable_basePlaces D.isGoodModulus_basePlaces) s'.rep).ramKer st (g := g⁻¹) (inv_mem hg)
    rw [hW, tw_eq, this, s.rep.ramKer st hg, Matrix.transpose_one]
  have eτ := same (I_le_ramKer _ hv.2 ⟨hτ, τ.2⟩)
  obtain ⟨e, e1, e2⟩ := s'.line.exists_fixed
  have ad' : Adapted (K := D.K) A' (V.tate A') S.S (ramificationClassKer S) γ τ e := by
    refine ⟨regular_tate reg, ad.normal, ad.closed, ad.inertia, fun g hg => same hg.1 ▸ ad.triv g hg, ad.central, eτ ▸ ad.scalar, hγ.eps, ?_⟩
    rw [hW, h.through, Units.val_one, one_smul]
    exact s'.line.dual (by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]) e1 e2
  have key := ad.trace_eq ad' eτ.symm (fun n Q q sep => ?_) g⁻¹
  · rw [hW, tw_eq, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_transpose, inv_inv, ← Det.trace_of, ← Det.trace_of, ← hr, ← hr',
      flip_comp, Det.trace_map, Det.trace_map] at key
    exact injective h ((Units.mul_right_inj _).1 key.symm)
  have q' : InCoset (K := D.K) _ _ _ (D.cK γ) := inCoset_conj coe_conjEquiv cS (cK_mem_kerH_of_cStable hc) q
  obtain ⟨t, d, hd, m, ne⟩ := solves hb hρ tie hc h hγ hx hr s q
  obtain ⟨t', d', hd', m', -⟩ := solves hb hρ tie hc h'
    ⟨(D.goodElt_conj D.c_mem_F).2 hγ.good, (cyclotomic_conj γ).trans hγ.eps, (ell_conj_eq_zero_iff γ).2 hγ.ell, conj.1⟩ (mt (hF.chi_flip_conj_eq_one_iff h).1 hx) hr' s' q'
  obtain ⟨a, rfl⟩ := kuriharaForm_eq_smul_flip h hc fl hF t t' (fun i => by
    have : toCl _ S.S (_ * _) = 1 := (q'.frob i).2
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact (congrArg (fun y => Units.map x.toMonoidHom ((S.edge D.B).univ Λ (Torus.ofCl _ _ y))) this.symm).trans_ne hx) hd hd'
  have tr (i) := ad'.triv _ (q.frob i)
  refine ⟨_, m, ne sep, smul_mem_forms reg.complex a (reg.forms_tate q.toIsNew (fun i => (Place.I_le_D _).trans (q.le i))
    (fun i => ?_) (fun i => ?_) (fc _ _ m'))⟩ <;> rw [← mul_inv_cancel_left γ (inK _ _), map_mul]
  · have := ad'.triv _ (inv_mem (q.frob i))
    rw [MatRep.tate_apply, epsChar_eq_one this.2, inv_inv, Units.val_one, one_smul, Matrix.transpose_eq_one] at this
    rw [this.1, mul_one, hV, h'.through, Units.val_one, one_smul]
    exact s'.line
  · rw [(tr i).1, mul_one]; exact ad'.line

end ArtinSoluble.L.Rep.Polar
