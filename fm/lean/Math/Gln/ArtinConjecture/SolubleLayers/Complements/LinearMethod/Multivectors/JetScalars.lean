import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.AllIndices
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.LValue
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.ZetaOperator.Existence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.ZetaOperator.GaloisCriticalValue
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors
open Loc
open Op hiding Level
open ArtinGalois.Z (FiniteAdeles₈ Under auxiliaryObject₂)
open Fam hiding Generic decompositionEmbedding₂
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime]

namespace ScalarsAllIndices
variable {K : IntermediateField ℚ Qb} [NumberField K] {S : Set QPlace} {U : Set GQ}

end ScalarsAllIndices

variable {B : Base p} [IsIso B] {𝔰 : Source B} {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {S : Set (Place p)} {G : ℕ → Subgroup GQ}
  {e : B.PrimesAboveP L → ℕ → GQ} {χ : Ch L} {χ' : ℕ → GQ → ℂ_[p]} {k : GQ → ℤ}

variable (𝔰 W) in
theorem IsEmbSeq.exists_site (he : IsEmbSeq e) (hG : Z.IsFieldSeq L.toSubgroup G) (o : ∀ m, IsOpen (G m : Set GQ)) :
    ∀ᶠ m in NatHyperfilter, ∃ st : Site 𝔰 W L, G m = st.K.fixingSubgroup ∧ st.X.Along (e · m) := by
  filter_upwards [LimitFieldTwists.ae_le (B := B) hG, he.eventually_decompositionEmbedding_mem_iff hG, eventually_all.2 fun v => LimitFieldTwists.near_coset (he v), LimitFieldTwists.dec_rep (γ := e) hG fun v =>
    ((CompatibilityTheory.DoubleCoset.eq B.dec₀.toMonoidHom.range L.toSubgroup v.emb _).2 ⟨1, one_mem _, _, he v, by simp⟩).symm.trans v.prime_of_embedding_eq] with m
  have o := o m
  obtain ⟨K, hK⟩ : ∃ K : IntermediateField ℚ Qb, K.fixingSubgroup = G m :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨G m, (G m).isClosed_of_isOpen o⟩⟩
  rw [← hK] at o ⊢
  intro le grp near rep
  have := (InfiniteGalois.isOpen_iff_finite K).1 o
  have : NumberField K := {}
  have le : B.F₀ ≤ K := InfiniteGalois.fixedField_fixingSubgroup K ▸ (IntermediateField.le_iff_le _ _).2 le.2
  let _ := (IntermediateField.inclusion le).toAlgebra
  have : IsScalarTower B.F₀ K Qb := .of_algebraMap_eq fun _ => rfl
  obtain ⟨X, hX⟩ := exists_along 𝔰 (K := K) (𝒦 := fun v : B.PrimesAboveP L => v.K) (g := (e · m))
    (fun v => (near v).elim fun x h => by rw [h]; exact B.E₀.mul_mem v.emb_mem (Base.Over.le_E₀ x.2)) (fun v s => by rw [← grp, decompositionEmbedding_apply]; rfl) rep
  exact (nonempty_zeta (Nat.succ_pos _) 𝔰.𝔭 X).elim fun Z => ⟨⟨K, X, Z⟩, rfl, hX⟩

variable {Λ R A I : Type} [CommRing Λ] [IsLocalRing Λ] {Y : Forms B W L Λ} [CommRing R] [Algebra ℂ_[p] R] [NormedCommRing A]
  [NormedAlgebra ℂ_[p] A] [Algebra R A] {J : Jet Y R A}

namespace Limit
variable (P : Limit p I A)

end Limit

theorem Jet.HasAnalyticScalars.exists_poly (h : J.HasAnalyticScalars 𝔰) {v} (hv : Place.ofSeq p v ∉ Y.S₀) : ∃ P : A[X], P.eval 0 = 1 ∧
    ∀ s a, J.Has s a → J.Has (fun x m => ((Y.π x m).H B.ι (v m)).eval (s x m)) (P.eval a) := by
  choose c hc using h.euler v hv
  have basic (x : Y.pts) := (Y.lim x x.2).choose_spec.2.basic
  refine ⟨∑ i ∈ .range (W.N + 1), .monomial i (c i), ?_, fun s a h => ?_⟩
  · simpa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_monomial] using
      J.unique (hc 0) (J.const 1) fun x => (basic x).mono fun _ h => h.coeff_zero _
  · simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial]
    exact J.toLimit.congr (J.sum (fun i => J.mul (t := fun x m => s x m ^ i) (hc i) (by simpa using J.aeval (fun _ : Unit => h) (.X () ^ i))) _)
      fun x => (basic x).mono fun _ h => Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (h.natDegree_le _)) _

theorem Jet.HasAnalyticScalars.hasScalars (h : J.HasAnalyticScalars 𝔰) (hW : 0 < W.κ) : J.HasScalars (𝔰.values W) (fun v => 𝔰.F v.K) (𝔰.𝒱 W) := by
  obtain ⟨pt, surj⟩ := h.countable.exists_surjective (by_contra fun n => one_ne_zero (Y.dense 1 fun x h => (n ⟨x, h⟩).elim))
  have lim (x : Y.pts) := (Y.lim x x.2).choose_spec.2
  obtain ⟨st, hst⟩ := (J.emb.exists_site 𝔰 W (lim (pt 0)).field fun _ => Z.Form.isOpen _).choice
  obtain ⟨hst, along⟩ := eventually_and.1 hst
  have hK : Z.IsFieldSeq L.toSubgroup fun m => (st m).K.fixingSubgroup := fun s => ((lim (pt 0)).field s).trans (eventually_congr (hst.mono fun _ h => by simp only [h]))
  have same {G} (hG : Z.IsFieldSeq L.toSubgroup G) := ScalarsAllIndices.field_eq hG hK
  have tc (m) := (st m).X.totallyComplex
  choose ω _ cc using fun x => (lim x).cen_spec
  have uω := J.idelic_mem (st := st) (ω := ω) (fun x => ((cc x).and (same (lim x).field)).mono fun _ h => h.2 ▸ h.1.1)
    fun s => h.cen ω cc _ ((hK _).2 (.of_forall fun m => (s m).2))
  have uε := J.idelic_mem (st := st) (ω := fun _ _ => ArtinGalois.Z.eps p) (fun _ => .of_forall fun m => { CentralCharacterReciprocity.eps_char (p := p) (st m).K.fixingSubgroup with unr := by simp })
    fun s => ⟨_, J.of_tendsto ((((continuous_algebraMap ℚ_[p] ℂ_[p]).comp (f := ((↑) : ℤ_[p] → ℚ_[p])) continuous_subtype_val).tendsto _).comp
      (Ultrafilter.le_nhds_lim ((hyperfilter ℕ).map fun m => (cyclotomicCharacter Qb p (s m).1.toRingEquiv : ℤ_[p]))))⟩
  have uz (y) := mul_mem (uω y) (pow_mem (uε y) (W.N.choose 2))
  choose c hc _ using fun t => uz fun m => Op.up (st m).K (𝔰.𝔭.b t)
  choose sg hsg using fun t => (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ)).1 (.of_forall fun m => exists_eq' (a' := (st m).Z.sign t))
  have ym (t) : ofSeq p (fun m => recip (st m).K (Op.up _ (𝔰.𝔭.b t))) ∈ L.toSubgroup := (hK _).2 (.of_forall fun _ => Subtype.prop _)
  refine ⟨fun t => (sg t).map (Int.castRingHom A).toMonoidHom * c t, fun t => ⟨_, ym t⟩ ^ W.N, fun G S S' hG hS sub hS' φ U hU => ?_⟩
  have lev := isLev_seq hS hK hS'
  obtain ⟨q₀, k⟩ := ((lev.and hU.deep).mono fun m h => ScalarsAllIndices.exists_places h.1 (hU.isOpen m) (h.2.imp fun _ => And.left)).choice
  obtain ⟨q', k⟩ := k.choice
  obtain ⟨T, k⟩ := skolem.1 k
  obtain ⟨C, r, reads, an⟩ := h.read st T hK (along.and (k.mono fun _ h => h.2.2.1)) fun v hv =>
    (k.and ((hS' v).1 (sub hv))).mono fun _ h => h.1.2.2.2.1 h.2
  have this (m) := (((Finset.range m ×ˢ Finset.range m).eventually_all.2 fun i _ => eventually_imp_distrib_left.2
    fun h : (r (pt i.1) m).Reads (st m).Z (T m) J.line (Y.π (pt i.1) m) C ∧ (st m).X.Along (J.e · m) ∧
      (∀ v, (J.line v).IsSph (J.η' (pt i.1) m v) (J.ω' (pt i.1) m v)) ∧ ∀ v, HasSph (st m).X (𝔰.𝒱 W) (Y.π (pt i.1) m) (J.line v) (J.ω' (pt i.1) m v) =>
    h.1.nearly h.2.1 h.2.2.1 h.2.2.2 i.2).curry.mono fun _ h => h.exists).exists_gt
  choose ρ ρ0 bad near using this
  obtain ⟨b, hb⟩ := (k.mono fun m h => h.2.2.2.2 (bad m)).choice
  refine ⟨ρ, b, ρ0, fun d q hq => ?_⟩
  obtain ⟨𝔞, h𝔞⟩ := skolem.1 ((hb.and hq).mono fun m h => h.1 d _ h.2)
  simp only [eventually_and] at h𝔞
  obtain ⟨ok, inj, eq, under, le, avoid⟩ := h𝔞
  have ok' := k.mono fun _ h => h.2.1
  replace ok (j) : ∀ᶠ m in NatHyperfilter, ScalarsAllIndices.IsFrobeniusInSubgroup (S' m) (U m) ((Fin.cons (q₀ m) (q m) : _ → QPlace) j) := (k.and ok).mono fun _ h => j.cases h.1.1 h.2
  clear k hb
  have out {v : ℕ → QPlace} (ok : ∀ᶠ m in NatHyperfilter, ScalarsAllIndices.IsFrobeniusInSubgroup (S' m) (U m) (v m)) : Place.ofSeq p v ∉ Y.S₀ := fun k =>
    (ok.and ((hS' v).1 (sub k))).exists.elim fun _ h => h.1.1 h.2
  have big : ∀ᶠ m in NatHyperfilter, plus (st m).K.fixingSubgroup (S' m) (q m) ⊆ above p (𝔞 m).S := eq.mono fun _ h => by rw [h, plus_cons]; simp
  choose P P0 hP using fun j => h.exists_poly (out (ok j))
  obtain ⟨P', P0', hP'⟩ := h.exists_poly (out ok')
  choose ϖ hϖ using fun m => Cl.exists_unif (𝔞 m).q'
  obtain ⟨n, -, hn⟩ := uε fun m => idele _ (ϖ m)
  obtain ⟨u, hu, -⟩ := div_mem (pow_mem (uε fun m => idele _ (ϖ m)) ((W.N + 1).choose 2)) (uz fun m => idele _ (ϖ m))
  refine ⟨.C (-u.1) * P'.comp (.C n⁻¹.1 * .X) * ∏ j, P j, W.N, fun x m => (r x m).scalar (st m).Z (𝔞 m),
    ⟨0, by simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod, P0, P0']⟩, ⟨C, fun x => ?_⟩, fun x n => ?_, fun t f hf ind => ?_, fun t χ χ' k unr lift crit => ?_⟩
  · filter_upwards [same hG, reads x, along, le, big] with m e h a b c
    rw [e]; exact h.bounded a b c
  · obtain ⟨_, toral⟩ := (lim x).toral
    obtain ⟨i, hi⟩ := surj x
    filter_upwards [same hG, reads x, along, le, big, avoid, J.par x, toral, (lim x).basic, same (lim x).field,
      Nat.hyperfilter_le_atTop (eventually_gt_atTop (max i n))] with m e h a b c av par toral basic e' lt
    subst hi; rw [e]
    exact near m (i, n) (by simpa using lt) ⟨h, a, fun v => (par v).2,
      hasSph_of_isPar basic a (hasWts_of_isBasic hW basic e') (fun v => (par v).1) (fun v => (par v).2) toral⟩ _ _ b av c
  · have mem : ∀ᶠ m in NatHyperfilter, f m ∈ CharacterLocallyConstantSpan p (st m).K.fixingSubgroup (above p (𝔞 m).S) := by
      filter_upwards [same hG, hf, big] with m e h b using characterLocallyConstantSpan_mono (Set.subset_union_left.trans b) (mem_fns_of_eq_zero_or_one (e ▸ h) (ind m))
    refine (an 𝔞 (fun m y => f m (recip _ y)) t (le.and ((along.and mem).mono fun _ h => (isFun_recip h.1 _ h.2).1)) fun m _ => ind m _).imp
      fun _ h => J.toLimit.congr h fun x => ?_
    filter_upwards [reads x, along, le, mem] with m h a b c using h.scalar_eq a b t _ c
  clear near an
  choose fr hfr using QPlace.exists_isFrob
  have tend {v : ℕ → QPlace} (ok : ∀ᶠ m in NatHyperfilter, ScalarsAllIndices.IsFrobeniusInSubgroup (S' m) (U m) (v m)) := hU.tendsto hS unr lift (ok.mono fun m h => h.2 _ (hfr _))
  have E := J.mul (J.of_tendsto ((((lift.lim _ (ym t)).div (tend ok') (Units.ne_zero _)).pow W.N).const_mul (-((sg t : ℤ) : ℂ_[p])))) <| J.mul (hc t) <| J.mul hu <|
    J.mul (hP' _ _ (J.mul hn (J.of_tendsto (tend ok')))) (J.aeval (fun j => hP j _ _ (J.of_tendsto (tend (ok j)))) (∏ j, .X j))
  simp only [map_prod, MvPolynomial.aeval_X] at E
  refine ⟨_, (congr_arg (J.Has _) ?_).mp E, fun x => ?_⟩ <;> clear E
  · rw [map_div χ, map_pow χ, map_pow χ, ← div_pow]
    simp [Algebra.smul_def, Polynomial.eval_prod]; ring
  have ch := lift.isChar hK hS' hS.2 unr
  filter_upwards [reads x, along, le, big, eq, under, inj, eventually_all.2 ok, ok', lev, (lim x).basic, same (lim x).field, cc x, ch,
    lift.alg _ (lim x).field, (lim x).unr _ (out ok'), hsg t, hU.subset hK, eventually_all.2 (J.emb.lift_eq hK lift (ch.mono fun _ h => h.one))]
  intro m reads along le big eq under inj ok ok' lev basic e cc ch wt unr sg sub loc
  have frob {v} (ok : ScalarsAllIndices.IsFrobeniusInSubgroup (S' m) (U m) v) := ScalarsAllIndices.isFrob (st m).K.fixingSubgroup_isOpen (hfr v) (sub _ (ok.2 _ (hfr v)))
  have ch₁ : Z.IsChar (st m).K.fixingSubgroup (above p (𝔞 m).S) (χ' m) := { ch with unr := fun v h => ch.unr v fun k => h (big (.inl k)) }
  have ch₂ : Z.IsChar (st m).K.fixingSubgroup .univ (χ' m) := { ch with unr := by simp }
  have cp (v) : (idelic _ (χ' m)).comp ((st m).X.inc v) = B.comp v.emb χ :=
    ContinuousMonoidHom.ext fun u => Units.ext ((along.idelic_inc ch₂ v u).trans (Eq.trans (by rw [decompositionEmbedding_apply]; rfl) (loc v (art v.K u))))
  have val := reads.value along le ch₁ (along.isCrit hW basic e wt crit)
  simp only [cp] at val
  have lv := normalizedLValue_plus_eq_prod_mul (per := 𝔰.per t) (T := S' m) basic wt crit (by rwa [e]) (by rwa [e]) inj fun j => ⟨(ok j).1, e ▸ frob (ok j)⟩
  have nq := (ScalarsAllIndices.idelic_frob (CentralCharacterReciprocity.eps_char p _) under (mt (lev.2 _) ok'.1) (frob ok') (hϖ m)).trans (CentralCharacterReciprocity.eps_frob under (mt (lev.2 _) ok'.1) (frob ok'))
  rw [e, ← eq] at lv
  rw [val fun v => FarAux.has_t _ (FarAux.pos_of_crit (𝔰.basic W hW) ⟨_, _, lift, crit⟩ v _),
    value_eq along basic e wt crit (by rwa [e]) under unr (isCentral_of_isCentralCharacter basic e cc) (hϖ m), lv, sg, map_div]
  simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Units.val_div_eq_div_val,
    Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, nq, inv_inv, ScalarsAllIndices.idelic_frob ch under ok'.1 (frob ok') (hϖ m), ← (idelic_spec ch₂).2,
    lvals, show (𝔰.values W).per = 𝔰.per from rfl]
  ring

end ArtinSoluble.L.Multivectors
