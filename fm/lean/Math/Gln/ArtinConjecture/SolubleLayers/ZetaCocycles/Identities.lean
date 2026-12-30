import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Measure
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.GroupDeterminant
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.FreeLevels

noncomputable section

namespace ArtinSoluble.Z

open Filter Ultra Topology Iwasawa

def ultrametricIntegerRing (F : Type) [NormedField F] [IsUltrametricDist F] : Subring F where
  carrier := {z | ‖z‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  mul_mem' a b := (norm_mul _ _).trans_le (mul_le_one₀ a (norm_nonneg _) b)

variable {p : ℕ} [Fact p.Prime] {A R G : Type} [CommRing A] [CommRing R] [CommGroup G] [TopologicalSpace G]
  {B : Base p} {L L₁ : LimitField p} {π : ℕ → Form} {S T : Set (Place p)} {star : Bool} {w : Place p}
  {η : L.toSubgroup →ₜ* ℤ_[p]ˣ} {γ : L.toSubgroup →ₜ* G} {x : A →+* Ultra ℂ_[p]} {X : Family B L A} {X₁ : Family B L₁ A}

theorem wittSubring_le_integers : WittSubring p ≤ ultrametricIntegerRing ℂ_[p] :=
  Subring.topologicalClosure_minimal _ (Subring.closure_le.2 fun z ⟨n, hn, e⟩ =>
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero (by rintro rfl; simp at hn), e⟩).norm_eq_one.le)
    (isClosed_le continuous_norm continuous_const)

theorem norm_p_lt_one' : ‖(p : Ultra ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℂ_[p] _), norm_const]; exact norm_p_lt_one

theorem Family.norm_le (hx : x ∈ X.pts) (a : A) : ‖x a‖ ≤ 1 := by
  obtain ⟨c, b, h, k⟩ := X.residue a
  rw [← sub_add_cancel a b, map_add]
  exact (ultrametricIntegerRing _).add_mem (X.norm_lt x hx _ k).le ((h x hx).norm_le (.of_forall fun m => wittSubring_le_integers (c m).2))

theorem Family.map_algebraMap_padicInt₂ [Algebra ℤ_[p] A] (hx : x ∈ X.pts) (a : ℤ_[p]) : x (algebraMap _ A a) = ofZp p a := by
  have : Continuous (x.comp (algebraMap ℤ_[p] A)) := continuous_of_continuousAt_zero _ <| Metric.continuousAt_iff.2 fun r hr => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (norm_p_lt_one' (p := p))
    refine ⟨(p : ℝ) ^ (-n : ℤ), zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _, fun b hb => ?_⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow b n).1 (by simpa using hb.le))
    simpa using (mul_le_of_le_one_right (by positivity) (X.norm_le hx (algebraMap _ A c))).trans_lt hn
  exact congrFun (PadicInt.denseRange_natCast.equalizer this continuous_ofPadicInt (by ext; simp)) a

theorem Seq.norm_eval [IsTopologicalGroup G] (h : Seq B L π S) {N : ℕ} (hN : ∀ᶠ m in NatHyperfilter, (π m).N = N) (hw : w ∉ S)
    {v : ℕ → QPlace} (hv : Place.ofSeq p v ∈ w.prime L) {H : Polynomial (Ultra ℂ_[p])}
    (hH : ∀ i, HasLim (fun m => ((π m).H B.ι (v m)).coeff i) (H.coeff i)) {φ : L.toSubgroup} (hφ : w.IsFrob L φ)
    (hη : UnrOut S η) (hγ : UnrOut S γ) (ψ : FiniteOrderCharacter p G) :
    (B.lim star π (S ∪ w.prime L) fun g => ofZp p (η g) * ψ.u (γ g)) =
      H.eval (ofZp p (η φ) * ψ.u (γ φ)) * B.lim star π S fun g => ofZp p (η g) * ψ.u (γ g) := by
  let χ : L.toSubgroup →ₜ* Ultra ℂ_[p] :=
    { toFun g := ofZp p (η g) * ψ.u (γ g)
      map_one' := by simp
      map_mul' _ _ := by simp only [map_mul, Units.val_mul]; ring
      continuous_toFun := hη.isLimFn_padicInt_char.cont.mul
        (((isLocallyConstant_of_ker (adicCont_bot.1 ψ.adicCont)).comp Units.val).continuous.comp γ.continuous) }
  have hd : H.natDegree ≤ N := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => (hH i).unique <|
    HasLim.zero.congr <| hN.mono fun m e =>
      (Polynomial.coeff_eq_zero_of_natDegree_lt ((h.z.natDegree _ _).trans_lt (e ▸ hi))).symm
  rw [← Place.prime_eq_of_mem hv, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  obtain ⟨g, hg, e⟩ := hv
  have := h.norm_rel (star := star) hN (by rwa [← e, h.level.stable.smul_mem_iff hg]) hH
    (φ := ⟨g, hg⟩ * φ * ⟨g, hg⟩⁻¹) (e ▸ hφ.smul hg) (χ := χ) fun w hw g hg => by
      change ofZp p (η g) * (ψ.u (γ g)).val = _; simp [hη w hw g hg, hγ w hw g hg]
  rwa [map_mul χ, mul_comm (χ _), ← map_mul, inv_mul_cancel_left] at this

theorem Family.norm_rel [IsTopologicalGroup G] [CompactSpace G] [Algebra ℤ_[p] A] (h : X.At S) (h' : X.At (S ∪ w.prime L))
    (hE : X.EulerAt (X.S₀ \ S)) (hw : w ∉ S) {φ : L.toSubgroup} (hφ : w.IsFrob L φ) (hη : UnrOut S η) (hγ : UnrOut S γ) :
    X.meas star (S ∪ w.prime L) η γ =
      Polynomial.aeval (of A (γ φ)) ((X.H w).comp (.C (algebraMap ℤ_[p] A (η φ)) * .X)) * X.meas star S η γ := by
  refine ext_of_ev X.dense fun x hx ψ => ?_
  obtain ⟨v, hv⟩ := exists_ofSeq_mem_prime L w
  rw [map_mul, h.ev hη hγ hx, h'.ev (hη.mono Set.subset_union_left) (hγ.mono Set.subset_union_left) hx, ψ.ev_aeval,
    (h.seq hx).norm_eval (X.rank x hx) hw hv (H := (X.H w).map x) (fun i => ?_) hφ hη hγ]
  · simp [Polynomial.map_comp, X.map_algebraMap_padicInt₂ hx]
  obtain ⟨g, hg, e⟩ := hv
  rw [Polynomial.coeff_map, ← X.H_smul w g hg, e]
  by_cases k : Place.ofSeq p v ∈ X.S₀
  · exact hE x hx v ⟨k, by rwa [← e, h.level.stable.smul_mem_iff hg]⟩ i
  · exact X.euler x hx v k i

omit [Fact p.Prime] in
theorem map_comp_toCl (hL : L₁ ≤ L) (h : S ⊆ T) :
    (Cl.map (K := L.toSubgroup) (L := L₁.toSubgroup) hL h).comp (toCl _ T) = (toCl _ S).comp (incl hL) := by
  ext g
  exact (congrArg _ (cl_coe g).symm).trans ((Cl.map_cl (K := L.toSubgroup) (L := L₁.toSubgroup) hL h g.2).trans (cl_of_mem _))

omit [Fact p.Prime] in
theorem UnrOut.frob_eq (h : UnrOut S γ) (hw : w ∉ S) {φ ψ : L.toSubgroup} (a : w.IsFrob L φ) (b : w.IsFrob L ψ) :
    γ φ = γ ψ := by simpa [inv_mul_eq_one] using h w hw (φ⁻¹ * ψ) (a.isFrob_iff.1 b).1

omit [Fact p.Prime] in
theorem UnrOut.incl (h : UnrOut S γ) (hL : L₁ ≤ L) : UnrOut S (γ.comp (incl hL)) := fun w hw _ hg => h w hw _ hg

theorem Family.normRel [Algebra ℤ_[p] A] (hS : IsLevel L S) (h : ∀ T, IsLevel L T → S ⊆ T → X.At T)
    (hE : X.EulerAt (X.S₀ \ S)) (hη : UnrOut S η) {θ : System L.toSubgroup A}
    (e : ∀ T, θ.meas T = X.meas star T η (toCl _ T))
    (e' : ∀ w, ∃ φ : L.toSubgroup, w.IsFrob L φ ∧ θ.H w = (X.H w).comp (.C (algebraMap ℤ_[p] A (η φ)) * .X)) :
    θ.NormRel S := by
  choose F hF e' using e'
  refine ⟨hS, fun w hw g hg => ?_, fun T hT k w hw φ hφ => ?_⟩
  · rw [e', e', X.H_smul w g hg, hη.frob_eq (by rwa [hS.stable.smul_mem_iff hg]) (hF (g • w))
      (ψ := ⟨g, hg⟩ * F w * ⟨g, hg⟩⁻¹) ((hF w).smul hg), map_mul η, map_mul η, map_inv, mul_inv_cancel_comm]
  · have h' := h _ (hT.union (w.isPrimeSet_prime _)) (k.trans Set.subset_union_left)
    rw [e, e, System.lower, h'.push (hη.mono (k.trans Set.subset_union_left)) unrOut_toCl, map_comp_toCl le_rfl, System.euler, e',
      cl_of_mem hφ.1, (hη.mono k).frob_eq hw (hF w) (ψ := ⟨φ, hφ.1⟩) hφ]
    exact Family.norm_rel (h T hT k) h' (fun x hx v hv => hE x hx v ⟨hv.1, mt (@k _) hv.2⟩) hw hφ (hη.mono k) unrOut_toCl

theorem Family.conj [IsTopologicalGroup G] [CompactSpace G] {a : 𝔾 p} (ha : toAbsoluteGalois p a ∈ B.E) (hL : ∀ g ∈ L, a * g * a⁻¹ ∈ L)
    (hX : ∀ s, a⁻¹ * ofSeq p s ∈ L → X.Shares X fun m π => π.IsConj (s m)) (h : X.At S) (h' : X.At T)
    (hT : ∀ w, a • w ∈ T ↔ w ∈ S) (hη : UnrOut T η) (hγ : UnrOut T γ) :
    X.meas star T η γ = X.meas star S (η.comp (conjHom a hL)) (γ.comp (conjHom a hL)) := by
  obtain ⟨s, hs⟩ := L.exists_ofSeq a
  obtain ⟨l, e⟩ : ∃ l : L.toSubgroup, ofSeq p s = a * l := ⟨⟨_, hs⟩, by simp⟩
  have hL' : ∀ g ∈ L, ofSeq p s * g * (ofSeq p s)⁻¹ ∈ L := fun g hg => by
    simpa [e, mul_assoc] using hL _ (l * ⟨g, hg⟩ * l⁻¹).2
  have c : ∀ g, conjHom _ hL' g = conjHom a hL (l * g * l⁻¹) := fun g => Subtype.ext <| by
    change _ * _ * _ = _ * _ * _; simp [e, mul_assoc]
  refine ext_of_ev (P := fun x => x ∈ X.pts ∧ ∀ᶠ m in NatHyperfilter, (X.π x m).IsConj (s m) (X.π x m))
    (fun b k => hX s hs b fun x hx _ c => k x ⟨hx, c⟩) fun x ⟨hx, k⟩ ψ => ?_
  rw [h'.ev hη hγ hx, h.ev (η := η.comp (conjHom a hL)) (γ := γ.comp (conjHom a hL))
    (fun w hw g hg => hη (a • w) (by rwa [hT]) _ (Place.conj_mem_I_smul.2 hg))
    (fun w hw g hg => hγ (a • w) (by rwa [hT]) _ (Place.conj_mem_I_smul.2 hg)) hx,
    (h.seq hx).conj (star := star) (h'.seq hx) (fun w => by rw [e, mul_smul, hT, h.level.stable.smul_mem_iff l.2]) k hL']
  · simp only [c, map_mul (conjHom a hL), map_mul η, map_mul γ, map_inv, mul_inv_cancel_comm]; rfl
  · exact ((toGQ_ofSeq_mem_iff_eventually (p := p) B.E s).1 (by rw [e, map_mul]; exact mul_mem ha (X.le_E _ l.2))).mono (by simp)
  · exact hη.isLimFn_padicInt_char.mul (hγ.isLimFn.comp ((isLocallyConstant_of_ker (adicCont_bot.1 ψ.adicCont)).comp Units.val).continuous)

def toPadicComplexChar (η : L.toSubgroup →ₜ* ℤ_[p]ˣ) : L.toSubgroup →* ℂ_[p] :=
  (((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).toMonoidHom.comp (Units.coeHom _)).comp η.toMonoidHom

def FiniteOrderCharacter.pull (ψ : FiniteOrderCharacter p (Cl L.toSubgroup S)) : L.toSubgroup →* ℂ_[p] := 
  (Units.coeHom _).comp (ψ.hom.comp (toCl _ S).toMonoidHom)

theorem FiniteOrderCharacter.isFinChar (ψ : FiniteOrderCharacter p (Cl L.toSubgroup S)) : IsFinChar S ψ.pull :=
  ⟨((isLocallyConstant_of_ker ψ.ker).comp Units.val).comp_continuous (toCl _ S).continuous, fun w hw g hg => by
    change (ψ.hom (toCl _ S g) : ℂ_[p]) = 1; simp [unrOut_toCl w hw g hg]⟩

local instance instFintypeQuot [IsTopologicalGroup G] [CompactSpace G] (U : OpenSubgroup G) : Fintype (G ⧸ U.toSubgroup) :=
  .ofFinite _

def parts [IsFiniteZpModule p G] [PComplete p A] (U : OpenSubgroup G) : Iwasawa A G →+* Level (Iwasawa A G) U :=
  (proj U).toRingHom.comp ((prodEquiv A G G).toAlgHom.comp (push A (ContinuousMonoidHom.diag G))).toRingHom

omit [Fact p.Prime] in
theorem sum_parts [IsFiniteZpModule p G] [PComplete p A] (U : OpenSubgroup G) (J : Ideal R) [IsHausdorff J R]
    (F F' : Iwasawa A G →+* R) (α : G ⧸ U.toSubgroup →* R) (hc : AdicCont J ((Units.map F.toMonoidHom).comp (univChar A G)))
    (hA : ∀ a, F' (algebraMap A _ a) = F (algebraMap A _ a)) (hG : ∀ g : G, F' (of A g) = F (of A g) * α g) (Θ) :
    ∑ c, F ((parts U Θ).coeff c) * α c = F' Θ := by
  classical
  have : F' = (MonoidAlgebra.liftNCRingHom F α fun _ _ => .all _ _).comp (parts U) := by
    refine ringHom_ext J (fun n => ?_) (fun a => ?_) (fun g => by simp [parts, hG])
    · obtain ⟨V, hV⟩ := hc n
      exact ⟨U ⊓ V, fun g hg => by
        simpa [hG, show (g : G ⧸ U.toSubgroup) = 1 from (QuotientGroup.eq_one_iff g).2 hg.1] using hV g hg.2⟩
    · have : parts U (algebraMap A (Iwasawa A G) a) = proj U (algebraMap A (Iwasawa (Iwasawa A G) G) a) :=
        congrArg (proj U) (((prodEquiv A G G).toAlgHom.comp (push A (ContinuousMonoidHom.diag G))).commutes a)
      rw [RingHom.comp_apply, this, algebraMap_apply (A := Iwasawa A G), proj_algebraMap]; simp [hA]
  rw [this, RingHom.comp_apply]
  induction parts U Θ using Level.induction with
  | single g a => simp [Finsupp.single_apply, apply_ite F]
  | add a b ha hb => simp [← ha, ← hb, add_mul, Finset.sum_add_distrib]

section
variable [IsFiniteZpModule p (Cl L.toSubgroup S)] {U : OpenSubgroup (Cl L.toSubgroup S)}
  (hU : U.toSubgroup.comap (toCl _ S).toMonoidHom = L₁.toSubgroup.subgroupOf L)
include hU

omit [Fact p.Prime] [IsFiniteZpModule p (Cl L.toSubgroup S)] in
theorem card_eq_relIndex : Fintype.card (_ ⧸ U.toSubgroup) = L₁.toSubgroup.relIndex L := by
  rw [Subgroup.relIndex, ← hU, Subgroup.index_comap_of_surjective _ (toCl_surjective _ _), Fintype.card_eq_nat_card]; rfl

theorem Family.artin_det [PComplete p A] (hL : L₁ ≤ L) (hb : X.IsBC X₁) (h : X.At S) (h₁ : X₁.At S) (hη : UnrOut S η)
    (hs : IsSeqChar S (toPadicComplexChar η)) :
    push A (Cl.map (K := L.toSubgroup) (L := L₁.toSubgroup) hL (subset_refl S)) (X₁.meas star S (η.comp (incl hL)) (toCl _ S)) =
      groupDet fun c => (parts U (X.meas star S η (toCl _ S))).coeff c := by
  have mem : ∀ g : L.toSubgroup, toCl _ S g ∈ U ↔ ↑g ∈ L₁ := fun g => SetLike.ext_iff.1 hU g
  rw [h₁.push (hη.incl hL) unrOut_toCl, map_comp_toCl]
  refine ext_of_ev (P := fun x => x ∈ X.pts ∧ x ∈ X₁.pts ∧ ∀ᶠ m in NatHyperfilter, (X.π x m).IsBC (X₁.π x m))
    (fun b k => hb b fun x a b c => k x ⟨a, b, c⟩) fun x ⟨hx, hx₁, k⟩ ψ => ?_
  obtain ⟨u, -, hu, main⟩ := (h.seq hx).extension (h₁.seq hx₁) hL star
  obtain rfl : u = 1 := by
    refine hu (fun g hg y hy => (mem (⟨g, hg⟩ * ⟨y, hL hy⟩ * ⟨g, hg⟩⁻¹)).1 ?_) ?_
    · rwa [map_mul, map_mul, map_inv, mul_inv_cancel_comm, mem]
    · have : IsPGroup p (_ ⧸ U.toSubgroup) := fun c => QuotientGroup.induction_on c fun g =>
        (IsFiniteZpModule.pow_mem U g).imp fun n h => (QuotientGroup.eq_one_iff _).2 h
      obtain ⟨n, e⟩ := this.exists_card_eq
      rw [← card_eq_relIndex hU, Fintype.card_eq_nat_card, e]
      exact ((Fact.out : p.Prime).odd_of_ne_two B.odd).pow
  let I := _ ⧸ U.toSubgroup →* ℂ_[p]ˣ
  let _ : Fintype I := .ofFinite _
  have hI : Fintype.card I = Fintype.card (_ ⧸ U.toSubgroup) := by
    simp only [Fintype.card_eq_nat_card]; exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ _
  have := (main _ _ S X.N _ (h.seq hx) (h₁.seq hx₁) (hs.mul ψ.isFinChar.isSeqChar)).2 (X.rank x hx) k I
    (fun α => (FiniteOrderCharacter.ofQuot U α).pull) (hI.trans (card_eq_relIndex hU)) (fun _ => FiniteOrderCharacter.isFinChar _)
    (fun α g => congrArg Units.val ((congrArg α ((QuotientGroup.eq_one_iff _).2 ((mem (incl hL g)).2 g.2))).trans α.map_one))
    (fun α β e => MonoidHom.ext <| (QuotientGroup.mk_surjective.comp (toCl_surjective _ S)).forall.2 fun g =>
      Units.ext (DFunLike.congr_fun e g))
  rw [one_pow, map_one, one_mul] at this
  rw [h₁.ev (hη.incl hL) (unrOut_toCl.incl hL) hx₁, map_groupDet, groupDet_eq_prod (algebraMap ℂ_[p] _)
    (α := fun α : I => (Units.coeHom _).comp α) (fun α β e => MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun e g)) hI.symm]
  refine this.trans (Finset.prod_congr rfl fun α _ => Eq.symm ?_)
  refine (sum_parts U ⊥ (ψ.ev x) (eval x ⊥ _ (ψ.adicCont.mul (FiniteOrderCharacter.ofQuot U α).adicCont))
    ((algebraMap ℂ_[p] _).toMonoidHom.comp ((Units.coeHom _).comp α)) ?_ (by simp)
    (fun g => by rw [eval_of, ψ.ev_of]; rfl) _).trans ?_
  · convert ψ.adicCont; ext g; exact ψ.ev_of x g
  · rw [(h.seq hx).eval_eq hη.isLimFn_padicInt_char unrOut_toCl (h.isMeas hη unrOut_toCl x hx)]
    exact congrArg _ (funext fun g => (mul_assoc _ _ _).symm)
end

theorem Family.artin_formalism_padicInt (hL : L₁ ≤ L) (hb : X.IsBC X₁) (h : X.At S) (h₁ : X₁.At S) (hη : UnrOut S η)
    (hs : IsSeqChar S (toPadicComplexChar η)) {I : Type} [Fintype I] {α : I → L.toSubgroup →ₜ* ℤ_[p]ˣ} (hi : Function.Injective α)
    (hI : Fintype.card I = L₁.toSubgroup.relIndex L) (hα : ∀ i, UnrOut S (α i)) (h1 : ∀ i g, α i (incl hL g) = 1) :
    Associated (push A (Cl.map (K := L.toSubgroup) (L := L₁.toSubgroup) hL (subset_refl S))
      (X₁.meas star S (η.comp (incl hL)) (toCl _ S))) (∏ i, X.meas star S (η * α i) (toCl _ S)) := by
  obtain ⟨u, hu, -, main⟩ := (h.seq X.nonempty.some_mem).extension (h₁.seq X₁.nonempty.some_mem) hL star
  have hp : p.Prime := Fact.out
  obtain ⟨b, e⟩ := X.consts fun _ => ⟨u, Subring.le_topologicalClosure _ (Subring.subset_closure
    ⟨2 ^ 2, fun h => B.odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)), hu⟩)⟩
  replace e := fun x hx => (e x hx).unique (HasLim.const u)
  have hb4 : b ^ 4 = 1 := sub_eq_zero.1 (X.dense _ fun x hx => by rw [map_sub, map_pow, e x hx, ← map_pow, hu]; simp)
  refine .trans (.of_eq ?_) (associated_unit_mul_left _ _ (((IsUnit.of_pow_eq_one hb4 (by simp)).pow X.N).map (algebraMap A _)))
  rw [h₁.push (hη.incl hL) unrOut_toCl, map_comp_toCl]
  refine ext_of_ev (P := fun x => x ∈ X.pts ∧ x ∈ X₁.pts ∧ ∀ᶠ m in NatHyperfilter, (X.π x m).IsBC (X₁.π x m))
    (fun b k => hb b fun x a b c => k x ⟨a, b, c⟩) fun x ⟨hx, hx₁, k⟩ ψ => ?_
  have one : ∀ i g, α i g = 1 → toPadicComplexChar (α i) g = 1 := fun i g e => by simp [toPadicComplexChar, e]
  have := (main _ _ S X.N _ (h.seq hx) (h₁.seq hx₁) (hs.mul ψ.isFinChar.isSeqChar)).2 (X.rank x hx) k I
    (fun i => toPadicComplexChar (α i)) hI (fun i => ⟨isLocallyConstant_of_ker ⟨L₁.comap L.toSubgroup.subtype continuous_subtype_val,
      fun g hg => one _ _ (h1 i ⟨g, hg⟩)⟩, fun w hw g hg => one _ _ (hα i w hw g hg)⟩) (fun i g => one _ _ (h1 i g))
    fun i j e => hi (DFunLike.ext _ _ fun g => Units.ext (PadicInt.ext
      ((algebraMap ℚ_[p] ℂ_[p]).injective (DFunLike.congr_fun e g))))
  rw [h₁.ev (hη.incl hL) (unrOut_toCl.incl hL) hx₁, map_mul, map_prod, ψ.ev_algebraMap, map_pow, e x hx, ← map_pow]
  refine this.trans (congrArg _ (Finset.prod_congr rfl fun i _ => ?_))
  rw [h.ev (fun w hw g hg => by change η g * α i g = 1; rw [hη w hw g hg, hα i w hw g hg, one_mul]) unrOut_toCl hx]
  refine congrArg _ (funext fun g => ?_)
  change ofZp p (η g) * ψ.u (toCl _ S g) * ofZp p (α i g) = ofZp p (η g * α i g) * _
  rw [map_mul]; ring

end ArtinSoluble.Z
