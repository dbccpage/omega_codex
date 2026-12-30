import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.AdequacyIrreducibility
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.FiniteIwasawaMinors
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime] (K : GaloisRepresentationFacts) (P : GalP)
include K P
theorem isGaloisRep_of_polarized (hm : 0 < m) {π : C9 m} (h : (automorphicGaloisModel m).Pol π) (l : ℕ) [Fact l.Prime] (ι) :
    IsGal π.1 l ι (π.1.r l ι) := isGal P hm (.inl (pol_of K h)) l ι
theorem automorphic_iff_soluble_baseChange (hm : Odd m) (F F' E₀ : Fld) (l : ℕ) [Fact l.Prime] (ι) (R : Rep m (Ol l)) (hF : TR F)
    (hF' : TR F') (hE : ImaginaryQuadratic E₀) (s : SolStep F F') (a : World.Adm F E₀ R) (i : Irr (Gal (F' ⊔ E₀)) (gen R)) :
    (automorphicGaloisModel m).Auto F E₀ l ι R ↔ (automorphicGaloisModel m).Auto F' E₀ l ι R := by
  rw [auto_iff K hF hE, auto_iff K hF' hE]
  exact (P.automorphySolubleDescent₂ m F F' l ι R hm hF hF' s).1 E₀ hE a.1 ((K.pol m l F E₀ R hF hE a.1.1).2 hm
    (Irr.mono i (gal_anti (sup_le_sup_right s.1 _))) a.2.1) i
theorem polar_r (hm : 0 < m) {F E₀ π} (h : (automorphicGaloisModel m).RC F E₀ π) (l : ℕ) [Fact l.Prime] (ι) :
    Polar F E₀ (π.1.r l ι) := by
  have g := isGaloisRep_of_polarized K P hm (.inl ⟨_, _, h⟩) l ι
  have hk : π.1.k = F ⊔ E₀ := h.2.2.1
  exact (K.pol m l F E₀ _ h.1 h.2.1 (hk ▸ g.rep.1)).1 (hk ▸ g.pol.1 (pol_of K (.inl ⟨_, _, h⟩)))
omit P in
theorem par_unr {π : FC m} {Q hQ} (h : (π.loc Q hQ).Sph) : ∀ a ∈ π.par Q hQ, a.1.2 = 0 := fun a ha =>
  (((K.parOps m (π.pt Q hQ) π.π).2.2.2.2.2.1.1 h) a ha).1
theorem big421 (hm : Odd m) (F E₀ : Fld) (l : ℕ) [Fact l.Prime] (ι) (R : Rep m (Ol l)) (π)
    (h : (automorphicGaloisModel m).RC F E₀ π) (hl : 2 * (m + 1) < l) (z : NoZeta l (F ⊔ E₀)) (a : World.Adm F E₀ R)
    (d : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → (automorphicGaloisModel m).pd l (F ⊔ E₀) Q R ∧
      (automorphicGaloisModel m).unr π Q ∧ (automorphicGaloisModel m).pd l (F ⊔ E₀) Q ((automorphicGaloisModel m).r π l ι))
    (e : Iso (Gal (F ⊔ E₀)) (red R) (red ((automorphicGaloisModel m).r π l ι)))
    (i : Irr (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) (red R)) : (automorphicGaloisModel m).Auto F E₀ l ι R := by
  obtain ⟨hF, hE, hk, rc⟩ := (rc_iff K).1 h
  rw [auto_iff K hF hE]
  refine P.potDiagonalizableLifting m F E₀ l ι R π.1 hm.pos hF hE hl.le z a.1 ((K.pol m l F E₀ R hF hE a.1.1).2 hm
    (TensorProductLifting.irr_gen (Irr.mono i inf_le_left)) a.2.1) a.2.2 (fun Q hQ hl => (d Q hQ hl).1) i hk rc
    (fun Q hQ hl => ⟨par_unr K (d Q hQ hl).2.1.2, hk ▸ (d Q hQ hl).2.2⟩) e
theorem res_iso_iff (hm : 0 < m) {π π' : FC m} (h : π.Pol ∨ ∃ e, π.RegularAlgebraicEssSelfDual e) (h' : π'.Pol ∨ ∃ e, π'.RegularAlgebraicEssSelfDual e)
    (le : π.k ≤ π'.k) (l : ℕ) [Fact l.Prime] (ι) :
    Iso (Gal π'.k) (gen (π.r l ι)) (gen (π'.r l ι)) ↔ WBC π π' := by
  have g := isGal P hm h l ι
  have g' := isGal P hm h' l ι
  have f := (K.fr m l _ ι _ _ π.fd (isRep_genericFibre g.rep) (g.fr K)).2.2.2.1 _ le π'.fd
  have r := (isRep_genericFibre g.rep).mono (gal_anti le)
  have F := K.fr m l _ ι _ _ π'.fd r f
  refine Iff.trans ?_ ((K.satOps m π.k π.fd π.π).2.2.2.2.2 π').symm
  exact ⟨fun e => ⟨le, (K.fr m l _ ι _ _ π'.fd (isRep_genericFibre g'.rep) (g'.fr K)).2.2.1 _ (F.1 _ e)⟩,
    fun e => iso_r K P hm h' r (K.cliff m l _ _ _ π'.fd le (isRep_genericFibre g.rep).1 g.ss)
      (F.2.1 _ (e.2.mono fun _ _ e => e.symm))⟩
theorem one_all (hm : 0 < m) (π π' : C9 m) (h : (automorphicGaloisModel m).Pol π) (h' : (automorphicGaloisModel m).Pol π')
    (le : π.1.k ≤ π'.1.k) (l : ℕ) [Fact l.Prime] (ι)
    (e : Iso (Gal π'.1.k) (gen (π.1.r l ι)) (gen (π'.1.r l ι))) (l' : ℕ) [Fact l'.Prime] (ι') :
    Iso (Gal π'.1.k) (gen (π.1.r l' ι')) (gen (π'.1.r l' ι')) :=
  (res_iso_iff K P hm (.inl (pol_of K h)) (.inl (pol_of K h')) le l' ι').2
    ((res_iso_iff K P hm (.inl (pol_of K h)) (.inl (pol_of K h')) le l ι).1 e)
theorem baseChange_galoisRep (hm : 0 < m) (F E₀ τ π) (h : (automorphicGaloisModel m).SD F τ) (h' : (automorphicGaloisModel m).RC F E₀ π)
    (b : (automorphicGaloisModel m).bc τ π) (l : ℕ) [Fact l.Prime] (ι) :
    Iso (Gal (F ⊔ E₀)) (gen (τ.1.r l ι)) (gen (π.1.r l ι)) := by
  have hk : π.1.k = F ⊔ E₀ := h'.2.2.1
  exact hk ▸ (res_iso_iff K P hm (.inl (pol_of K (.inr ⟨_, h⟩))) (.inl (pol_of K (.inl ⟨_, _, h'⟩)))
    b.1 l ι).2 b
omit P in
theorem conj_gal {F E₀ : Fld} (hF : TR F) (hE : ImaginaryQuadratic E₀) {s : G} (hs : s ∈ Gal F) (g : G) :
    g ∈ Gal (F ⊔ E₀) ↔ s * g * s⁻¹ ∈ Gal (F ⊔ E₀) := by
  obtain ⟨_, _, _, -, -, -, h, -⟩ := K.cmf F E₀ hF hE
  refine ⟨h s hs g, fun h' => ?_⟩
  simpa [mul_assoc] using h s⁻¹ (inv_mem hs) _ h'
omit P in
theorem automorphicGaloisModel_conj_val (π : C9 m) (cm : IsCMField π.1.k) : ((automorphicGaloisModel m).cj π).1 =
    ⟨π.1.k, π.1.fd, π.1.π.cj (IsCMField.complexConj π.1.k).toRingEquiv⟩ := by
  show (if h : IsCMField π.1.k then _ else _ : C9 m).1 = _
  rw [dif_pos cm, C9.or_val _ (regularAlgebraic_conj K π.2 _)]
theorem conj_eq_of_galois_conj_iso (hm : 0 < m) (F E₀ π) (l : ℕ) [Fact l.Prime] (ι) (h : (automorphicGaloisModel m).RC F E₀ π) (s)
    (hs : s ∈ Gal F) (hs' : s ∉ Gal E₀)
    (e : Iso (Gal (F ⊔ E₀)) (gen (π.1.r l ι)) fun g => gen (π.1.r l ι) (s * g * s⁻¹)) :
    (automorphicGaloisModel m).cj π = π := by
  have g := isGaloisRep_of_polarized K P hm (.inl ⟨_, _, h⟩) l ι
  obtain ⟨hF, hE, hk, rc⟩ := (rc_iff K).1 h
  obtain ⟨_, _, cm, -, -, -, -, hc⟩ := K.cmf F E₀ hF hE
  obtain ⟨⟨k, fd, π⟩, ra⟩ := π
  obtain rfl : k = F ⊔ E₀ := hk
  refine Subtype.ext ((automorphicGaloisModel_conj_val K ⟨⟨_, fd, π⟩, ra⟩ cm).trans ?_)
  congr 1
  have F1 := K.fr m l _ ι _ _ fd (isRep_genericFibre g.rep) (g.fr K)
  have h1 := F1.2.2.2.2.2.1 s (conj_gal K hF hE hs)
  have hc' : IsRepQ (Gal (F ⊔ E₀)) fun x => gen (FC.r ⟨_, fd, π⟩ l ι) (s * x * s⁻¹) :=
    ⟨fun a ha b hb => by
      rw [← (isRep_genericFibre g.rep).1 _ ((conj_gal K hF hE hs a).1 ha) _ ((conj_gal K hF hE hs b).1 hb)]; group,
     (isRep_genericFibre g.rep).2.comp (by fun_prop) fun x hx => (conj_gal K hF hE hs x).1 hx⟩
  have h2 := (K.fr m l _ ι _ _ fd hc' h1).2.2.1 _ (F1.1 _ e)
  refine K.satSMO m _ fd _ _ ((h2.and ((K.satOps m _ fd π).2.2.1 s
    (IsCMField.complexConj ↥(F ⊔ E₀)).toRingEquiv (hc s hs hs'))).mono fun Q _ h => h.2.trans h.1)
theorem aut_of_fr (hm : 0 < m) {F E₀ : Fld} (hF : TR F) (hE : ImaginaryQuadratic E₀) {ι} {R : Rep m (Ql l)}
    (hR : IsRepQ (Gal (F ⊔ E₀)) R) (ss : IsSemisimpleOn₂ (Gal (F ⊔ E₀)) R) {s} (hs : s ∈ Gal F) (hs' : s ∉ Gal E₀)
    (X : GL (Fin m) (Ql l)) (hX : ∀ g ∈ Gal (F ⊔ E₀),
      eps l g ^ ((m : ℤ) - 1) • ((R (s * g * s⁻¹)).val * X.val * (R g).valᵀ) = X.val)
    {π : FC m} (hk : π.k = F ⊔ E₀) (ra : π.π.IsRegularAlgebraic) (f : HasFr (F ⊔ E₀) ι R π.sat) : Aut (F ⊔ E₀) ι R := by
  have rc := racsdc_of_sat K hF hE hm hk ra hs hs'
    (fr_pol K (hk ▸ π.fd) hR f (conj_gal K hF hE hs) _ X hX)
  exact ⟨π, hk, .inl rc, hk ▸ iso_r K P hm (.inl (.inl rc)) (hk ▸ hR) (hk ▸ ss) (hk ▸ f)⟩
theorem aut_of_fr' (hm : 0 < m) {F E₀ : Fld} (hF : TR F) (hE : ImaginaryQuadratic E₀) {ι} {R : Rep m (Ol l)}
    (hR : IsRep (Gal (F ⊔ E₀)) R) (ss : IsSemisimpleOn₂ (Gal (F ⊔ E₀)) (gen R)) (p : Polar F E₀ R)
    {π : FC m} (hk : π.k = F ⊔ E₀) (ra : π.π.IsRegularAlgebraic) (f : HasFr (F ⊔ E₀) ι (gen R) π.sat) :
    Aut (F ⊔ E₀) ι (gen R) := by
  obtain ⟨_, _, _, h1, ⟨c, hc⟩, -⟩ := K.cmf F E₀ hF hE
  obtain ⟨X, hX⟩ := p c (h1 c hc).1 (h1 c hc).2.1
  refine aut_of_fr K P hm hF hE (isRep_genericFibre hR) ss (h1 c hc).1 (h1 c hc).2.1 X (fun g hg => ?_) hk ra f
  rw [← Nat.cast_pred hm, zpow_natCast]; exact hX g hg
omit K in
theorem act_spec (σ : ℂ ≃+* ℂ) (π : C9 m) : ∃ π', IsAct σ π.1.π π' ∧ π'.IsRegularAlgebraic ∧
    ((automorphicGaloisModel m).act σ π).1 = ⟨π.1.k, π.1.fd, π'⟩ := by
  have h := (P.clozel _ m π.1.π π.2).1 σ
  have ra : h.choose.IsRegularAlgebraic := π.2.elim fun a ha => ⟨_, h.choose_spec.2 a ha⟩
  refine ⟨_, h.choose_spec, ra, ?_⟩
  show (if h : ∃ π', IsAct σ π.1.π π' then _ else _ : C9 m).1 = _
  rw [dif_pos h, C9.or_val _ ra]
theorem fr_change {k : Fld} {ι ι' : Ql l ≃+* ℂ} {R : Rep m (Ql l)} (hR : IsRepQ (Gal k) R) {π : FC m}
    (hk : π.k = k) (ra : π.π.IsRegularAlgebraic) (f : HasFr k ι' R π.sat) :
    ∃ π' : FC m, π'.k = k ∧ π'.π.IsRegularAlgebraic ∧ HasFr k ι R π'.sat := by
  subst hk
  obtain ⟨π', h⟩ := (P.clozel _ m π.π ra).1 (ι'.symm.trans ι)
  refine ⟨⟨π.k, π.fd, π'⟩, rfl, ra.elim fun a ha => ⟨_, h.2 a ha⟩, ?_⟩
  have h1 := (K.fr m l _ ι' _ _ π.fd hR f).2.2.2.2.2.2.2 (ι'.symm.trans ι)
  have e : ι'.trans (ι'.symm.trans ι) = ι := by ext; simp
  rw [e] at h1
  exact (K.fr m l _ ι _ _ π.fd hR h1).2.1 _
    (((K.satOps m _ π.fd π.π).2.2.2.2.1 _ π' h.1).mono fun _ _ h => h.symm)
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory
variable {m l : ℕ} [Fact l.Prime]
theorem proj_stable {k : Type} [Field k] {σ e : Matrix (Fin m) (Fin m) k} {α : k} {N : ℕ} (hN : (N : k) ≠ 0)
    (h1 : σ ^ N = 1) (h2 : e * σ = α • e) (h3 : ∀ v, σ *ᵥ v = α • v → e *ᵥ v = v)
    {V : Submodule k (Fin m → k)} (hV : ∀ v ∈ V, σ *ᵥ v ∈ V) : ∀ v ∈ V, e *ᵥ v ∈ V := by
  intro v hv
  by_cases h0 : e = 0
  · simp [h0]
  have p : ∀ i : ℕ, e * σ ^ i = α ^ i • e := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, h2, smul_smul, pow_succ]
  have hα : α ^ N = 1 := by
    have := p N
    rw [h1, mul_one] at this
    have h : (α ^ N - 1) • e = 0 := by rw [sub_smul, ← this, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right h0)
  have N0 : N ≠ 0 := by rintro rfl; simp at hN
  have α0 : α ≠ 0 := by rintro rfl; simp [N0] at hα
  set τ := α⁻¹ • σ with hτ
  have hτN : τ ^ N = 1 := by rw [hτ, _root_.smul_pow, h1, inv_pow, hα, inv_one, one_smul]
  set w := (∑ i ∈ Finset.range N, τ ^ i) *ᵥ v with hw
  have m1 : w ∈ V := by
    rw [hw, Matrix.sum_mulVec]
    refine V.sum_mem fun i _ => ?_
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, hτ, Matrix.smul_mulVec]
      exact V.smul_mem _ (hV _ (ih (by simp at *; omega)))
  have m2 : σ *ᵥ w = α • w := by
    have : τ * ∑ i ∈ Finset.range N, τ ^ i = ∑ i ∈ Finset.range N, τ ^ i := by
      have := mul_geom_sum τ N
      rw [hτN, sub_self, sub_mul, one_mul] at this
      exact sub_eq_zero.1 this
    have h : τ *ᵥ w = w := by rw [hw, Matrix.mulVec_mulVec, this]
    rw [← congrArg (α • ·) h, hτ, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ α0, one_smul]
  have m3 : e *ᵥ w = (N : k) • e *ᵥ v := by
    rw [hw, Matrix.mulVec_mulVec, Finset.mul_sum, Finset.sum_congr rfl (g := fun _ => e) fun i _ => by
      rw [hτ, _root_.smul_pow, mul_smul_comm, p, smul_smul, ← mul_pow, inv_mul_cancel₀ α0, one_pow, one_smul]]
    simp [← Nat.cast_smul_eq_nsmul k, Matrix.smul_mulVec]
  have : e *ᵥ v = (N : k)⁻¹ • w := by rw [← h3 w m2, m3, smul_smul, inv_mul_cancel₀ hN, one_smul]
  rw [this]; exact V.smul_mem _ m1
theorem irr_of_adequate {H : Subgroup G} {r : Rep m (kl l)} (hr : IsHom H r) (h : Adequate (r '' H)) :
    Irr H r := fun V hV => by
  by_contra hne
  push Not at hne
  let W₀ : Submodule (kl l) (Matrix (Fin m) (Fin m) (kl l)) :=
    { carrier := {x | (∀ v, x *ᵥ v ∈ V) ∧ ∀ v ∈ V, x *ᵥ v = 0}
      add_mem' := fun a b => ⟨fun v => by rw [Matrix.add_mulVec]; exact V.add_mem (a.1 v) (b.1 v),
        fun v hv => by rw [Matrix.add_mulVec, a.2 v hv, b.2 v hv, add_zero]⟩
      zero_mem' := by simp
      smul_mem' := fun c x a => ⟨fun v => by rw [Matrix.smul_mulVec]; exact V.smul_mem _ (a.1 v),
        fun v hv => by rw [Matrix.smul_mulVec, a.2 v hv, smul_zero]⟩ }
  let St : Submodule (kl l) (Matrix (Fin m) (Fin m) (kl l)) → Prop := fun W =>
    ∀ g ∈ r '' H, ∀ x ∈ W, g.val * x * g⁻¹.val ∈ W
  have s0 : St W₀ := by
    rintro _ ⟨g, hg, rfl⟩ x hx
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact hV g hg _ (hx.1 _)
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hr.inv hg, hx.2 _ (hV _ (inv_mem hg) v hv),
        Matrix.mulVec_zero]
  have n0 : W₀ ≠ ⊥ := by
    obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff V).1 hne.1
    obtain ⟨f, f0, hf⟩ := V.exists_le_ker_of_lt_top hne.2.lt_top
    refine (Submodule.ne_bot_iff _).2 ⟨LinearMap.toMatrix' (f.smulRight u), ⟨fun v => ?_, fun v hv => ?_⟩, ?_⟩
    · rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; exact V.smul_mem _ hu
    · rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      simp [show f v = 0 from hf hv]
    · rw [Ne, LinearEquiv.map_eq_zero_iff]
      intro h0
      refine f0 (LinearMap.ext fun v => ?_)
      simpa [u0] using LinearMap.congr_fun h0 v
  obtain ⟨W, hW⟩ := exists_minimal_of_wellFoundedLT (fun W => W ≤ W₀ ∧ W ≠ ⊥ ∧ St W) ⟨W₀, le_rfl, n0, s0⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, ho, α, e, -, -, e2, e3, x, hx, ht⟩ := h.2.2 W hW.1.2.1 hW.1.2.2
    fun V' le st => or_iff_not_imp_left.2 fun n => le.antisymm (hW.2 ⟨le.trans hW.1.1, n, st⟩ le)
  have hc : ((orderOf (r g) : ℕ) : kl l) ≠ 0 := by
    have : CharP (kl l) l := by
      refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
      rw [← map_natCast (IsLocalRing.residue (Ol l)), IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff, ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]
      show Valued.v ((l : ℕ) : Ql l) < 1
      rw [PadicAlgCl.valuation_p]
      have := (Fact.out : l.Prime).one_lt
      rw [one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast this)
    rwa [Ne, CharP.cast_eq_zero_iff (kl l) l]
  have st := proj_stable hc (by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one])
    e2 e3 (hV g hg)
  have hx0 := hW.1.1 hx
  refine ht (Matrix.isNilpotent_trace_of_isNilpotent (M := e * x) ⟨2, ?_⟩).eq_zero
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  rw [pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hx0.2 _ (st _ (hx0.1 v))]; simp
theorem tri_mul_diag {k : Type} [CommRing k] {A B : Matrix (Fin m) (Fin m) k} (a : A.BlockTriangular id)
    (b : B.BlockTriangular id) (i) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [a h, zero_mul]
    · rw [b h, mul_zero]
  · simp
theorem ordinary_of_flag_unramified {k : Fld} {Q : Ideal Zb} {R : Rep m (Ol l)} {χ} (h : Flag (loc k Q) R χ)
    (hχ : ∀ g ∈ Ine Q ⊓ Gal k, χ g = 1) : IsOrdinaryWeightZero k Q R := by
  obtain ⟨-, X, hX⟩ := h
  obtain ⟨E, ⟨h1, E', h2, h3⟩, ht⟩ := AdelicSymplecticBasics.col_all (A := NormedField.toAbsoluteValue (Ql l))
    IsUltrametricDist.isNonarchimedean_norm X.val m
  have inj : Function.Injective ((algebraMap (Ol l) (Ql l)).mapMatrix (m := Fin m)) :=
    Matrix.map_injective Subtype.val_injective
  let E₀ : Matrix (Fin m) (Fin m) (Ol l) := fun i j => ⟨E i j, mem_padicClosureIntegers_iff_norm_le_one₂.2 (h1 i j)⟩
  let E₁ : Matrix (Fin m) (Fin m) (Ol l) := fun i j => ⟨E' i j, mem_padicClosureIntegers_iff_norm_le_one₂.2 (h2 i j)⟩
  have e1 : E₀ * E₁ = 1 := inj (by rw [map_mul, map_one]; exact h3)
  let κ : GL (Fin m) (Ol l) := ⟨E₁, E₀, mul_eq_one_comm.1 e1, e1⟩
  let κ' : GL (Fin m) (Ql l) := GeneralLinearGroup.map (algebraMap _ _) κ
  let b := X * κ'⁻¹
  have tb : b.val.BlockTriangular id := fun i j hj => ht i j (by omega) hj
  have tb' : b⁻¹.val.BlockTriangular id := by
    have := b.invertible
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular tb
  have key : ∀ g i j, (((κ * R g * κ⁻¹).val i j : Ol l) : Ql l) =
      (b⁻¹.val * (X * gen R g * X⁻¹).val * b.val) i j := fun g i j => by
    have : b⁻¹ * (X * gen R g * X⁻¹) * b = GeneralLinearGroup.map (algebraMap _ _) (κ * R g * κ⁻¹) := by
      simp only [b, κ', gen, map_mul, map_inv]; group
    rw [← Units.val_mul, ← Units.val_mul, this]; rfl
  refine ⟨κ, ⊥, inferInstance, fun g hg i j hj => Subtype.ext ?_, fun g hg i => ?_⟩
  · rw [key]; exact (tb'.mul (hX g hg).1).mul tb hj
  · have hg' : g ∈ loc k Q := ⟨Ine_le_Dec Q hg.1.1, hg.1.2⟩
    have := tri_mul_diag tb' tb i
    rw [Units.inv_mul, Matrix.one_apply_eq] at this
    rw [key, tri_mul_diag (tb'.mul (hX g hg').1) tb, tri_mul_diag tb' (hX g hg').1, (hX g hg').2,
      hχ g hg.1, Units.val_one, one_mul, mul_right_comm _ _ (b.val i i), ← this, one_mul,
      inv_mul_cancel₀ (pow_ne_zero _ (eps_ne g))]
variable (K : GaloisRepresentationFacts) (P : GalP)
include K P
theorem thorne_ordinary_automorphy_lifting (hm : 0 < m) (F E₀ : Fld) (l : ℕ) [Fact l.Prime] (ι) (R : Rep m (Ol l)) (π) (hl : l ≠ 2)
    (z : NoZeta l (F ⊔ E₀)) (h : (automorphicGaloisModel m).RC F E₀ π) (w : (automorphicGaloisModel m).w0 π) (a : World.Adm F E₀ R)
    (e : Iso (Gal (F ⊔ E₀)) (red R) (red ((automorphicGaloisModel m).r π l ι)))
    (ad : Adequate (red R '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)))
    (s : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → (automorphicGaloisModel m).st π Q ∧
      ∃ χ, Flag (loc (F ⊔ E₀) Q) R χ ∧ ∀ g ∈ Ine Q ⊓ Gal (F ⊔ E₀), χ g = 1) :
    (automorphicGaloisModel m).Auto F E₀ l ι R := by
  obtain ⟨hF, hE, hk, rc⟩ := (rc_iff K).1 h
  rw [auto_iff K hF hE]
  have i : Irr (Gal (F ⊔ E₀)) (red R) := (irr_of_adequate (a.1.1.red.mono inf_le_left) ad).mono inf_le_left
  have g := isGaloisRep_of_polarized K P hm (.inl ⟨_, _, h⟩) l ι
  obtain ⟨ι', π', B, hk', ra, hw⟩ := P.ordinaryAutomorphyLifting₂ m F E₀ l ι R (π.1.r l ι) π.1 hm hl hF hE a.1 a.2.1 a.2.2
    (fun Q hQ hl => (s Q hQ hl).2.elim fun _ h => ordinary_of_flag_unramified h.1 h.2) i ad z hk rc
    (P.steinbergOrdinary₂ m π.1 l ι rc w fun Q hQ hl => (s Q hQ hl).1.2) (hk ▸ g.rep) (Iso.refl _ _) e
  have f := K.satGal.2 m l π' ι' (gen R) (hk' ▸ isRep_genericFibre a.1) ⟨B, fun Q _ o hQ => hw Q hQ o⟩
  obtain ⟨π'', hk'', ra', f'⟩ := fr_change K P (ι := ι) (isRep_genericFibre a.1) hk' ra (hk' ▸ f)
  exact aut_of_fr' K P hm hF hE a.1 (semisimple_of_irreducible₈ (TensorProductLifting.irr_gen i)) a.2.1 hk'' ra' f'
end AutomorphicRepresentationsGL
end
end
