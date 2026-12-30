import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.OneField
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.DeepPrimes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.ScalarAllPlaces
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.GenericLimitForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.Sequences
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.ToralPlaces
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.Ideles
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

theorem isFrob {G : Subgroup GQ} (o : IsOpen (G : Set GQ)) {v : QPlace} {φ} (h : v.IsFrob φ) (m : φ ∈ G) : Z.IsFrob G v φ := by
  suffices Z.resDeg G v = 1 from ⟨m, φ, h, by simp [this]⟩
  refine Subgroup.relIndex_eq_one.2 fun g hg => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o G.one_mem
  obtain ⟨j, i, hi, e⟩ := h.generates (U := N.toSubgroup) N.isOpen hg
  rw [← inv_mul_cancel_right g i]
  refine Subgroup.mul_mem_sup ⟨v.D.mul_mem hg (inv_mem (v.I_le_D hi)), ?_⟩ hi
  simpa [div_eq_mul_inv, mul_assoc] using G.mul_mem (hN ((QuotientGroup.eq_iff_div_mem (y := φ ^ j * i)).1 e)) (pow_mem m j)

variable (S U) in
def IsFrobeniusInSubgroup (v : QPlace) : Prop := v ∉ S ∧ ∀ s, v.IsFrob s → s ∈ U

theorem exists_places (h : IsLev p K.fixingSubgroup S) (o : IsOpen U) (ne : U.Nonempty) : ∃ (q₀ q' : QPlace) (T : Set (RamanujanSelberg.Pl K)),
    IsFrobeniusInSubgroup S U q₀ ∧ IsFrobeniusInSubgroup S U q' ∧ (T.Finite ∧ T.Nonempty ∧ T ⊆ tame p K) ∧ S ⊆ above p T ∧ ∀ bad : Finset (RamanujanSelberg.Pl K), ∃ b,
      ∀ d (q : Fin d → QPlace), AuxiliaryPlaces U b q → ∃ A : Op.Aux p K, (∀ j, IsFrobeniusInSubgroup S U (q j)) ∧ (QPlace.char ∘ Fin.cons q₀ q).Injective ∧
        above p A.S = plus K.fixingSubgroup S (Fin.cons q₀ q) ∧ Under K q' A.q' ∧ T ⊆ A.S ∧ ∀ w ∈ bad, w ∈ A.S → w ∈ T := by
  obtain ⟨b, hb⟩ := h.1.finite.bddAbove
  have out {v : QPlace} (k : b < v.char) : v ∉ S := fun m => (hb ⟨v, m, rfl⟩).not_gt k
  obtain ⟨q₀, l₀, f₀⟩ := Deep.chebotarev_nhds (o.eventually_mem ne.some_mem) b
  obtain ⟨q', l', f'⟩ := Deep.chebotarev_nhds (o.eventually_mem ne.some_mem) q₀.char
  have lev := isLev_plus h fun _ : Fin 1 => q₀
  rw [plus, Set.iUnion_const] at lev
  have np := mt (h.2 _) (out l₀)
  choose up hup using show ∀ w, ∃ v, Under K v w from (C.Zeta.ArtinReciprocity.place_surjective₂ K).forall.2 fun v => ⟨v, rfl⟩
  refine ⟨q₀, q', _, ⟨out l₀, f₀⟩, ⟨out (l₀.trans l'), f'⟩, ⟨(finite_pls_of_isFinitePlaceSet lev.1).inter_of_left (tame p K),
    (show ∃ w, Under K q₀ w from ⟨C.Zeta.pl K q₀, rfl⟩).imp fun _ u => ⟨⟨q₀, .inr ⟨1, one_mem _, one_smul _ _⟩, u⟩, (mem_tame u).2 np⟩, Set.inter_subset_right⟩,
    Set.subset_union_left.trans (above_pls_inter_tame lev).ge, fun bad => ⟨max q'.char (bad.sup fun w => (up w).char), fun d q hq => ?_⟩⟩
  have big (j) := max_lt_iff.1 (hq.large j)
  obtain ⟨A, e, u⟩ := exists_aux (isLev_plus h q) np (notMem_plus (out (l₀.trans l')) fun j => (big j).1.ne) l'.ne
  refine ⟨A, fun j => ⟨out (l₀.trans (l'.trans (big j).1)), hq.frob j⟩, ?_, by rw [e, plus_cons], u, fun w k => ?_, fun w m k => ?_⟩
  · rw [Fin.comp_cons]; exact Fin.cons_injective_of_injective (fun ⟨j, e⟩ => (l'.trans (big j).1).ne' e) hq.inj
  · exact (mem_above (hup w) k.2).1 (e.ge (((above_pls_inter_tame lev).le (.inr ⟨w, k, hup w⟩)).imp_left .inl))
  · exact ⟨⟨_, (e.le (.inr ⟨w, k, hup w⟩)).imp_left (not_imp_not.1 (notMem_plus · fun j =>
      ((bad.le_sup (f := fun w => (up w).char) m).trans_lt (big j).2).ne)), hup w⟩, A.sub k⟩

instance : Nonempty (Op.Aux p K) := by
  obtain ⟨_, _, _, -, -, -, -, h⟩ := exists_places (p := p) (K := K) (S := {v | v.char = p})
    ⟨⟨by simp, (Set.finite_singleton p).subset (Set.image_subset_iff.2 fun _ => id)⟩, fun _ => id⟩ isOpen_univ Set.univ_nonempty
  exact (h ∅).elim fun _ h => (h 0 Fin.elim0 ⟨Function.injective_of_subsingleton _, finZeroElim, finZeroElim⟩).nonempty

theorem idelic_frob [IsTotallyComplex K] {χ : GQ → ℂ_[p]} (h : Z.IsChar K.fixingSubgroup S χ) {v w φ ϖ} (u : Under K v w) (out : v ∉ S)
    (f : Z.IsFrob K.fixingSubgroup v φ) (hϖ : RamanujanSelberg.Unif w ϖ) : (idelic K χ (idele w ϖ) : ℂ_[p]) = χ φ :=
  (idelic_spec { h with unr := by simp }).1.frob v w u (h.unr v out) φ ϖ f hϖ

theorem field_eq {L : LimitField p} {G G'} (h : Z.IsFieldSeq L.toSubgroup G) (k : Z.IsFieldSeq L.toSubgroup G') : ∀ᶠ m in NatHyperfilter, G m = G' m :=
  have le {G G'} (h : Z.IsFieldSeq L.toSubgroup G) (k : Z.IsFieldSeq L.toSubgroup G') : ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, g ∈ G' m :=
    Z.los_eventually_forall fun s => (k s).1 ∘ (h s).2
  ((le h k).and (le k h)).mono fun _ h => le_antisymm h.1 h.2

end ScalarsAllIndices

variable {B : Base p} [IsIso B] {𝔰 : Source B} {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {S : Set (Place p)} {G : ℕ → Subgroup GQ}
  {e : B.PrimesAboveP L → ℕ → GQ} {χ : Ch L} {χ' : ℕ → GQ → ℂ_[p]} {k : GQ → ℤ}

theorem Shrinks.tendsto {φ : L.toSubgroup} {U} (h : Shrinks S φ U) (hS : IsLevel L.toSubgroup S) (u : Z.UnrOut S χ) (l : IsLift B χ χ' k)
    {s : ℕ → GQ} (hs : ∀ᶠ m in NatHyperfilter, s m ∈ U m) : Tendsto (fun m => χ' m (s m)) NatHyperfilter (𝓝 (χ φ)) := by
  obtain ⟨x, (hx : χ x = 1), e⟩ := (ramKer_le_iff (K := L.toSubgroup) (L := χ.toMonoidHom.ker.map L.toSubgroup.subtype) hS.stable
    ((isClosed_singleton.preimage χ.continuous).isCompact.image continuous_subtype_val).isClosed).2
    (fun w hw x hx => ⟨⟨x, hx.2⟩, u w hw _ hx.1, rfl⟩) (h.lim s hs)
  have := l.lim s (h.mem hs)
  rwa [show ⟨_, h.mem hs⟩ = φ * x from Subtype.ext (inv_mul_eq_iff_eq_mul.1 e.symm), map_mul, hx, mul_one] at this

theorem IsEmbSeq.lift_eq (he : IsEmbSeq e) (hG : Z.IsFieldSeq L.toSubgroup G) (l : IsLift B χ χ' k) (one : ∀ᶠ m in NatHyperfilter, χ' m 1 = 1) (v : B.PrimesAboveP L) :
    ∀ᶠ m in NatHyperfilter, ∀ s : v.K.fixingSubgroup, χ' m (decompositionEmbedding₃ B (e v m) s) = χ (B.loc L v.emb s) := by
  obtain ⟨n, n0, pow⟩ := l.pow
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (LimitFieldTwists.near_one (p := p) n0)
  filter_upwards [pow G hG, LimitFieldTwists.near_coset (he v), he.tends hG (χ := χ) (f := χ') (by rintro s ⟨_, hg⟩ rfl; exact l.lim s hg) ε0, one, he.eventually_decompositionEmbedding_mem_iff hG]
  rintro m pow ⟨x, hx⟩ t one mem s
  refine eq_of_div_eq_one (hε ?_ ?_)
  · simpa [dist_eq_norm, div_sub_one, one] using t v s 1 (one_mem _)
  · have eq : decompositionEmbedding₃ B (e v m) s = toAbsoluteGalois p (x⁻¹ * B.loc L v.emb s * x : L.toSubgroup) := by
      show _ = toAbsoluteGalois p (x.1⁻¹ * B.dec v.emb s * x)
      simp [decompositionEmbedding_apply, hx, Base.dec_apply, mul_assoc]
    rw [div_pow, eq, pow _ (eq ▸ (mem v s).2 s.2)]; simp

variable {Λ R A I : Type} [CommRing Λ] [IsLocalRing Λ] {Y : Forms B W L Λ} [CommRing R] [Algebra ℂ_[p] R] [NormedCommRing A]
  [NormedAlgebra ℂ_[p] A] [Algebra R A] {J : Jet Y R A}

namespace Limit
variable (P : Limit p I A)

theorem congr {s t a} (h : P.Has t a) (e : ∀ x, ∀ᶠ m in NatHyperfilter, s x m = t x m) : P.Has s a :=
  P.of_near h fun _ h x => (e x).mono fun _ e => by simp [e, h.le]

theorem of_tendsto {s : ℕ → ℂ_[p]} {c} (h : Tendsto s NatHyperfilter (𝓝 c)) : P.Has (fun _ => s) (algebraMap _ A c) :=
  P.of_near (P.const c) fun _ ε _ => (tendsto_iff_norm_sub_tendsto_zero.1 h).eventually_le_const ε

def units : Subgroup (I → ℕ → ℂ_[p]ˣ) where
  carrier := {s | ∃ a : Aˣ, P.Has (s · ·) a ∧ P.Has (fun x m => ↑(s x m)⁻¹) ↑a⁻¹}
  one_mem' := ⟨1, by simpa using P.const 1⟩
  mul_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a * b, P.mul h.1 k.1, P.mul k.2 h.2⟩
  inv_mem' := fun ⟨a, h⟩ => ⟨a⁻¹, h.symm⟩

theorem idelic_mem {st : ℕ → Site 𝔰 W L} {ω : I → ℕ → GQ → ℂ_[p]} (c : ∀ x, ∀ᶠ m in NatHyperfilter, Z.IsChar (st m).K.fixingSubgroup .univ (ω x m))
    (h : ∀ s : ∀ m, (st m).K.fixingSubgroup, ∃ a, P.Has (fun x m => ω x m (s m)) a) (y : ∀ m, (FiniteAdeles₈ (st m).K)ˣ) :
    (fun x m => idelic (st m).K (ω x m) (y m)) ∈ P.units := by
  have tc (m) := (st m).X.totallyComplex
  have k (y : ∀ m, (FiniteAdeles₈ (st m).K)ˣ) : ∃ a, P.Has (fun x m => idelic (st m).K (ω x m) (y m)) a :=
    (h fun m => recip _ (y m)).imp fun _ h => P.congr h fun x => (c x).mono fun _ c => (idelic_spec c).2 _
  obtain ⟨⟨a, ha⟩, b, hb⟩ := k y, k y⁻¹
  exact ⟨.mkOfMulEqOne a b ((P.unique (P.mul ha hb) (P.const 1) (by simp)).trans (map_one _)), ha, P.congr hb (by simp)⟩

end Limit

set_option maxHeartbeats 400000 in
theorem Jet.IsOne.hasAnalyticScalars_of_isOne {C : Type} [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (Ultra ℂ_[p]) C] {π S₀ O} {h : IsLim B W L π S₀ O}
    {J : Jet h.forms ℂ_[p] C} (one : J.IsOne) (hW : 0 < W.κ) : J.HasAnalyticScalars 𝔰 := by
  let x : h.forms.pts := ⟨_, rfl⟩
  have has {s : h.forms.pts → ℕ → ℂ_[p]} (M : ℝ) (k : ∀ᶠ m in NatHyperfilter, ‖s x m‖ ≤ M) : ∃ a, J.Has s a :=
    (Ultra.exists_hasLim k).elim fun b k => ⟨_, (one.has _ _ x).2 ⟨b, k, rfl⟩⟩
  refine ⟨Set.countable_singleton _, fun v hv i => has 1 ((h.rat v hv).mono fun _ h => (O.unramifiedCompositumRing_dvd_iff.1 (one_dvd (⟨_, O.Oc_le_Br (h i)⟩ : O.Br))).trans norm_one.le),
    fun ω cc s hs => has 1 (((cc x).and ((h.field s).1 hs)).mono fun m ⟨c, k⟩ => (FamilyFunctionalEquation.norm_char (Subgroup.isClosed_of_isOpen _ (π m).isOpen) c.1 k).le), fun st T hK hT sub => ?_⟩
  obtain ⟨M, hM⟩ := exists_reader_of_not_exact (fun v : B.PrimesAboveP L => 𝔰.F v.K) (𝔰.𝒱 W)
  have ne (m) : Nonempty (Reader (st m).K (fun v : B.PrimesAboveP L => v.K) (𝔰.𝒱 W)) := ⟨⊥, 1, 0⟩
  have : ∀ᶠ m in NatHyperfilter, ∃ r : Reader (st m).K (fun v : B.PrimesAboveP L => v.K) (𝔰.𝒱 W), r.Reads (st m).Z (T m) J.line (π m) M := by
    obtain ⟨_, toral⟩ := h.toral
    filter_upwards [hT, h.basic, J.par x, toral, ScalarsAllIndices.field_eq h.field hK, Z.los_eventually_forall (Q := fun m v => v ∉ above p (T m)) (P := fun m => (π m).Unr) fun v hv =>
      h.unr v fun k => (hv.and (sub v k)).exists.elim fun _ h => h.1 h.2]
    rintro m ⟨along, fin, ne, tm⟩ basic par toral e unr
    obtain ⟨_, _, _, _, a, b, c⟩ := exists_line_class basic along (hasWts_of_isBasic (𝔰 := 𝔰) hW basic e) (fun v => (par v).1) (fun v => (par v).2) toral fin
      (ne.imp fun _ h => ⟨h, tm h⟩) unr
    exact hM _ a b c
  obtain ⟨r, hr⟩ := skolem.1 this
  exact ⟨M, fun _ => r, fun _ => hr, fun 𝔞 f t k ind => has _ ((hr.and k).mono fun m h => h.1.bound _ (max ((∏ v, ‖t v‖) * 1) 0) (le_max_right _ _)
    (fun τ a a' i j => le_max_of_le_left (norm_kerOf _ (h.1.fits.std_of_le h.2.1) h.2.2.ray (fun y => by obtain h | h := ind m y <;> simp [h]) t τ a a' i j)))⟩

end ArtinSoluble.L.Multivectors
