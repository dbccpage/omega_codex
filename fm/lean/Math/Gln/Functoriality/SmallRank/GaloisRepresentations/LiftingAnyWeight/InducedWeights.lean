import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.HarrisIrreducibility
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace FillerWeightsOnCMType
open PolarisedDeformation.mh1
variable {l : ℕ} [Fact l.Prime]

omit [Fact l.Prime] in
lemma sl (g : G) : g • (l : Zb) = l := map_natCast (MulSemiringAction.toRingHom G Zb g) l

lemma exI (j : Qb →+* Ql l) : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P ∧ LocalLiftingRing.Induces j P := by
  obtain ⟨P₀, h0, h1⟩ := exists_over (Fact.out : l.Prime)
  obtain ⟨j₀, hj⟩ := _root_.TameTaylorWilesSystems.FontaineLaffailleLifts.ex_j (k := ⊥) (l := l) ⟨inferInstance, h0, h1⟩
  obtain ⟨g, e⟩ := PolarisedDeformation.th2.emb_conj j₀ j
  refine ⟨g⁻¹ • P₀, WeilDeligneTheory.max_smul _ h0, ?_, PolarisedDeformation.th2.induces_smul e hj⟩
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, sl]
  exact h1

lemma ind_comp {j : Qb →+* Ql l} {P : Ideal Zb} (s : G) (h : Induces j P) :
    Induces (j.comp (s : Qb →+* Qb)) (s⁻¹ • P) :=
  PolarisedDeformation.th2.induces_smul (j' := j.comp (s : Qb →+* Qb)) (fun _ => rfl) h

lemma cmTypeSwitch_eq_ite {Φ : Set (Ideal Zb)} {τ : Qb →+* Ql l} {P : Ideal Zb} (h : Induces τ P) (x y : ℤ) :
    sw Φ τ x y = if P ∈ Φ then x else y := by
  have : (∃ P ∈ Φ, Induces τ P) ↔ P ∈ Φ :=
    ⟨fun ⟨Q, hQ, h'⟩ => (PolarisedDeformation.th2.induces_uniq h h') ▸ hQ, fun z => ⟨P, z, h⟩⟩
  simp only [sw, this]

lemma cmTypeSwitch_comp_galois {K : Fld} {Φ : Set (Ideal Zb)} (c : IsPlaceCMType l K Φ) (τ : Qb →+* Ql l) {g : G} (hg : g ∈ Gal K) (x y : ℤ) :
    sw Φ (τ.comp (g : Qb →+* Qb)) x y = sw Φ τ x y := by
  obtain ⟨P, -, -, h⟩ := exI τ
  rw [cmTypeSwitch_eq_ite h, cmTypeSwitch_eq_ite (ind_comp g h)]
  have : g⁻¹ • P ∈ Φ ↔ P ∈ Φ := ⟨fun z => by simpa using c.inv _ z g hg, fun z => c.inv _ z _ (inv_mem hg)⟩
  simp only [this]

lemma sw_comp_eq_swap {K : Fld} {Φ : Set (Ideal Zb)} (c : IsPlaceCMType l K Φ) (τ : Qb →+* Ql l) {s : G} (hs : s ∈ Gal (kp K))
    (hn : s ∉ Gal K) (x y : ℤ) : sw Φ (τ.comp (s : Qb →+* Qb)) x y = sw Φ τ y x := by
  obtain ⟨P, hm, hl, h⟩ := exI τ
  rw [cmTypeSwitch_eq_ite h, cmTypeSwitch_eq_ite (ind_comp s h)]
  have := c.cj P hm hl s⁻¹ (inv_mem hs) fun z => hn (by simpa using inv_mem z)
  by_cases hP : P ∈ Φ
  · have h' : s⁻¹ • P ∉ Φ := this.1 hP
    simp [hP, h']
  · have h' : s⁻¹ • P ∈ Φ := by
      by_contra z
      exact hP (this.2 z)
    simp [hP, h']

lemma isConjugateSymmetricWeights_of_le {K K₁ : Fld} {f : ℤ} {h : HodgeTateWeightFamily l} (w : IsConjugateSymmetricWeights K f h) (hK : Fd K) (h1 : Fd K₁) (le : K ≤ K₁) :
    IsConjugateSymmetricWeights K₁ f h := fun τ =>
  ⟨fun g hg => (w τ).1 g (Gal_anti le hg), fun s hs hn =>
    (w τ).2 s (Gal_anti (hu.totally_real_subfield_mono le) hs) fun z => hn (hu.cm_key hK h1 le ⟨hs, z⟩)⟩

lemma WOk_map_add_sw {K : Fld} {Φ : Set (Ideal Zb)} {h : HodgeTateWeightFamily l} {f E : ℤ} (c : IsPlaceCMType l K Φ) (w : IsConjugateSymmetricWeights K f h) :
    IsConjugateSymmetricWeights K E (fun τ => (h τ).map (· + sw Φ τ 0 (E - f))) := fun τ => by
  refine ⟨fun g hg => ?_, fun s hs hn => ?_⟩
  · simp only [(w τ).1 g hg, cmTypeSwitch_comp_galois c τ hg]
  · simp only [(w τ).2 s hs hn, sw_comp_eq_swap c τ hs hn, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    by_cases hP : ∃ P ∈ Φ, Induces τ P
    · simp only [Function.comp, sw, if_pos hP]
      ring
    · simp only [Function.comp, sw, if_neg hP]
      ring

end FillerWeightsOnCMType
end AutomorphyLifting.X
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace FillerWeightsOnCMType
open PolarisedDeformation.mh1
variable {l n : ℕ} [Fact l.Prime]

lemma gen_hom {H : Subgroup G} {R : Rep n (Ol l)} (h : IsHom H R) : IsHom H (gen R) := fun a ha b hb => by
  simp only [gen, h a ha b hb, map_mul]

lemma hom_inv' {H : Subgroup G} {R : Rep n (Ql l)} (h : IsHom H R) {g : G} (hg : g ∈ H) : R g⁻¹ = (R g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← h _ (inv_mem hg) _ hg, inv_mul_cancel]
  exact PolarisedDeformation.hf.hom_one h

theorem irreducible_twistedDual {H : Subgroup G} {R B : Rep n (Ql l)} (hR : IsHom H R) {t : G → Ql l} (ht : ∀ g, t g ≠ 0)
    (hB : ∀ g ∈ H, (B g).val = t g • ((R g)⁻¹).val.transpose) (i : Irr H R) : Irr H B := fun V hV => by
  let Wd : Submodule (Ql l) (Fin n → Ql l) :=
    { carrier := {w | ∀ v ∈ V, w ⬝ᵥ v = 0}
      add_mem' := fun {a b} ha hb v hv => by
        rw [add_dotProduct, ha v hv, hb v hv, add_zero]
      zero_mem' := fun v _ => zero_dotProduct v
      smul_mem' := fun c a ha v hv => by
        rw [smul_dotProduct, ha v hv, smul_zero] }
  have st : ∀ g ∈ H, ∀ w ∈ Wd, (R g).val *ᵥ w ∈ Wd := fun g hg w hw v hv => by
    have e1 : (B g⁻¹).val *ᵥ v ∈ V := hV _ (inv_mem hg) v hv
    rw [hB _ (inv_mem hg), hom_inv' hR hg, inv_inv, Matrix.smul_mulVec] at e1
    have e2 : w ⬝ᵥ (t g⁻¹ • ((R g).val.transpose *ᵥ v)) = 0 := hw _ e1
    rw [dotProduct_smul, smul_eq_mul] at e2
    have e3 := (mul_eq_zero.1 e2).resolve_left (ht _)
    rw [Matrix.mulVec_transpose] at e3
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
    exact e3
  rcases i Wd st with h | h
  · right
    by_contra ne
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.2 ne)
    have fw : ∀ v, f v = (fun i => f fun j => if i = j then 1 else 0) ⬝ᵥ v := fun v => by
      rw [LinearMap.pi_apply_eq_sum_univ f v]
      simp [dotProduct, mul_comm]
    have hm : (fun i => f fun j => if i = j then 1 else 0) ∈ Wd := fun v hv => by
      rw [← fw]
      exact hf hv
    rw [h, Submodule.mem_bot] at hm
    exact f0 (LinearMap.ext fun v => by rw [fw, hm]; simp)
  · left
    refine (Submodule.eq_bot_iff _).2 fun v hv => funext fun i => ?_
    have hm : (Pi.single i 1 : Fin n → Ql l) ∈ Wd := h ▸ Submodule.mem_top
    simpa using hm v hv

lemma conj_wt {K : Fld} {R σ : Rep n (Ol l)} {h h' : HodgeTateWeightFamily l} {s : G} {τ : Qb →+* Ql l} {Q : Ideal Zb}
    (hK : CM (kp K) K) (hs : s ∈ Gal (kp K)) (mQ : Q.IsMaximal) (lQ : (l : Zb) ∈ Q)
    (d : PadicHodge.D.dR n l K Q R h) (hτ : Induces τ (s • Q))
    (io : Iso (loc K (s • Q)) (gen σ) (gen fun g => R (s⁻¹ * g * s))) (d' : PadicHodge.D.dR n l K (s • Q) σ h') :
    h (τ.comp (s : Qb →+* Qb)) = h' τ := by
  have hL := PadicHodge.local_admissibility_laws l
  have fK : FiniteDimensional ℚ K := hK.fd
  have le : ∀ g ∈ loc K (s • Q), s⁻¹ * g * s ∈ loc K Q := fun g hg => by
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
    refine Subgroup.mem_inf.2 ⟨?_, by simpa using PolarisedDeformation.hf.conj_mem_gal_of_cm₃ hK (inv_mem hs) h2⟩
    show (s⁻¹ * g * s) • Q = Q
    have : g • s • Q = s • Q := h1
    rw [mul_smul, mul_smul, this, inv_smul_smul]
  have mv := (PadicHodge.move hL (k := K) (k' := K) (s := s) (PolarisedDeformation.hf.at_of (smul_max s mQ) (nat_mem_smul.2 lQ)) le R).2 _ d
  have d2 := PadicHodge.deRham_restrict_iso hL inferInstance le_rfl io d'
  exact PolarisedDeformation.mt1.deRham_hodgeTate_unique mv d2 hτ

lemma ind_of {τ : Qb →+* Ql l} {Q : Ideal Zb} {s : G} (h : Induces (τ.comp (s : Qb →+* Qb)) Q) :
    Induces τ (s • Q) := by
  have := PolarisedDeformation.th2.induces_smul (j := τ.comp (s : Qb →+* Qb)) (j' := τ) (g := s⁻¹) (fun x => by simp) h
  simpa using this

lemma twistedDual_val₂ (R : Rep n (Ol l)) (θ : G → (Ol l)ˣ) (g : G) : (gen (TensorProductLifting.tw (LocalLiftingRing.dual R) θ) g).val =
    ((θ g : Ol l) : Ql l) • ((gen R g)⁻¹).val.transpose := by
  have d : (gen (LocalLiftingRing.dual R) g).val = ((gen R g)⁻¹).val.transpose := by
    rw [gen, gen, ← map_inv]
    rfl
  have e : (gen (TensorProductLifting.dg (n := n) fun _ => θ) g).val = Matrix.diagonal fun _ => ((θ g : Ol l) : Ql l) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [gen, TensorProductLifting.dg]
    · simp [gen, TensorProductLifting.dg, h]
  have e2 : gen (TensorProductLifting.tw (LocalLiftingRing.dual R) θ) g = gen (TensorProductLifting.dg (n := n) fun _ => θ) g * gen (LocalLiftingRing.dual R) g := map_mul _ _ _
  rw [e2, Units.val_mul, e, d, Matrix.smul_eq_diagonal_mul]

theorem pol_iso {K : Fld} {R : Rep n (Ol l)} {s : G} (hK : CM (kp K) K) (rr : IsRep (Gal K) R)
    (ir : Irr (Gal K) (gen R)) (po : Pol (kp K) K (eps l) (gen R)) (hs : s ∈ Gal (kp K)) (hn : s ∉ Gal K) :
    Iso (Gal K) (gen (TensorProductLifting.tw (LocalLiftingRing.dual R) (PolarisedDeformation.hu.te l (-((n - 1 : ℕ) : ℤ))))) (gen fun g => R (s⁻¹ * g * s)) := by
  have hR := gen_hom rr.1
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = PolarisedDeformation.hu.te l (-((n - 1 : ℕ) : ℤ)) := ⟨_, rfl⟩
  rw [← hθ]
  have hc : ∀ g, eps l g ^ (n - 1) * ((θ g : Ol l) : Ql l) = 1 := fun g => hθ ▸ PolarisedDeformation.hu.eps_pow_mul_te_neg (n - 1) g
  have ht : ∀ g, ((θ g : Ol l) : Ql l) ≠ 0 := fun g => right_ne_zero_of_mul_eq_one (hc g)
  have nor : ∀ g ∈ Gal K, s⁻¹ * g * s ∈ Gal K := fun g hg => by simpa using PolarisedDeformation.hf.conj_mem_gal_of_cm₃ hK (inv_mem hs) hg
  have nor' : ∀ g ∈ Gal K, s * g * s⁻¹ ∈ Gal K := fun g hg => PolarisedDeformation.hf.conj_mem_gal_of_cm₃ hK hs hg
  have hA : IsHom (Gal K) (gen fun g => R (s⁻¹ * g * s)) := fun a ha b hb => by
    show gen R (s⁻¹ * (a * b) * s) = gen R (s⁻¹ * a * s) * gen R (s⁻¹ * b * s)
    rw [← hR _ (nor a ha) _ (nor b hb)]
    congr 1
    group
  have hB : IsHom (Gal K) (gen (TensorProductLifting.tw (LocalLiftingRing.dual R) θ)) := fun a ha b hb => Units.ext (by
    have e : θ (a * b) = θ a * θ b := (hθ ▸ PolarisedDeformation.hf.isCh_te (Gal K) _ : TensorProductLifting.IsCh (Gal K) θ).1 a ha b hb
    rw [Units.val_mul, twistedDual_val₂, twistedDual_val₂, twistedDual_val₂, hR a ha b hb, mul_inv_rev, Units.val_mul, Matrix.transpose_mul,
      smul_mul_smul_comm, e]
    simp)
  have iB : Irr (Gal K) (gen (TensorProductLifting.tw (LocalLiftingRing.dual R) θ)) := irreducible_twistedDual hR ht (fun g _ => twistedDual_val₂ R θ g) ir
  have iA : Irr (Gal K) (gen fun g => R (s⁻¹ * g * s)) := fun V hV => ir V fun x hx v hv => by
    have := hV (s * x * s⁻¹) (nor' x hx) v hv
    have e : s⁻¹ * (s * x * s⁻¹) * s = x := by group
    simpa only [gen, e] using this
  have tr : ∀ g ∈ Gal K, (gen (TensorProductLifting.tw (LocalLiftingRing.dual R) θ) g).val.trace = (gen (fun g => R (s⁻¹ * g * s)) g).val.trace :=
    fun g hg => by
      have p := po s⁻¹ (inv_mem hs) (fun z => hn (by simpa using inv_mem z)) g hg
      rw [inv_inv] at p
      rw [twistedDual_val₂, Matrix.trace_smul, Matrix.trace_transpose, ← hom_inv' hR hg, ← p, smul_eq_mul, ← mul_assoc,
        mul_comm ((θ g : Ol l) : Ql l), hc g, one_mul]
      rfl
  have ss : ∀ {A : Rep n (Ql l)} (h : IsHom (Gal K) A), AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) A → AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH h) :=
    fun h s U hU => (s U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauer_nesbitt_semisimple₂ (ss hB (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ iB)) (ss hA (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ iA)) (funext fun g => tr g g.2)
  exact ⟨X, fun g hg => by rw [eq_mul_inv_iff_mul_eq]; exact Units.ext (hX ⟨g, hg⟩).symm⟩

theorem wtEx' : WtEx := by
  intro l n _ K R h n0 hK rr ir po hd τ
  have hR := gen_hom rr.1
  have lK : Gal K ≤ Gal (kp K) := Gal_anti hK.le
  refine ⟨fun g hg => ?_, fun s hs hn => ?_⟩
  · obtain ⟨Q, mQ, lQ, hQ⟩ := exI (τ.comp (g : Qb →+* Qb))
    refine conj_wt hK (lK hg) mQ lQ (hd Q mQ lQ) (ind_of hQ) ?_ (hd _ (smul_max g mQ) (nat_mem_smul.2 lQ))
    refine ⟨(gen R g)⁻¹, fun x hx => ?_⟩
    have xK : x ∈ Gal K := hx.2
    show gen R (g⁻¹ * x * g) = _
    rw [hR _ (mul_mem (inv_mem hg) xK) _ hg, hR _ (inv_mem hg) _ xK, hom_inv' hR hg, inv_inv]
  · obtain ⟨Q, mQ, lQ, hQ⟩ := exI (τ.comp (s : Qb →+* Qb))
    have d' := (PadicHodge.dual_of (PadicHodge.local_admissibility_laws l) (n - 1) (θ := PolarisedDeformation.hu.te l (-((n - 1 : ℕ) : ℤ)))
      (fun g => PolarisedDeformation.hu.eps_pow_mul_te_neg (n - 1) g) R).2 _ (hd _ (smul_max s mQ) (nat_mem_smul.2 lQ))
    obtain ⟨X, hX⟩ := pol_iso hK rr ir po hs hn
    have := conj_wt hK hs mQ lQ (hd Q mQ lQ) (ind_of hQ) ⟨X, fun g hg => hX g hg.2⟩ d'
    rw [this, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp]
    ring

end FillerWeightsOnCMType
end AutomorphyLifting.X
end
end
