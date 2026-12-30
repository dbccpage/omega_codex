import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ArchimedeanFactor
import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.RankZeroFactorization
import Gln.ArtinConjecture.GaloisFields.Adeles.Fubini.FiniteComponents
import Gln.ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AdelicPoints
noncomputable section
namespace ArtinSoluble.X.Fr
open NumberField IsDedekindDomain MeasureTheory Topology
open scoped Classical
open ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]
namespace AdeleConjugation
variable (g : GlobalChoices k)

scoped instance instBorelSpaceAdSubtypeQbMemFld : BorelSpace (RamanujanSelberg.Ad k) := ⟨rfl⟩
scoped instance instSecondCountableTopologyAdSubtypeQbMemFld : SecondCountableTopology (RamanujanSelberg.Ad k) := inferInstanceAs (SecondCountableTopology (ArtinGalois.UGrp.A k))
scoped instance instLocallyCompactSpaceAdSubtypeQbMemFld : LocallyCompactSpace (RamanujanSelberg.Ad k) := inferInstanceAs (LocallyCompactSpace (ArtinGalois.UGrp.A k))
scoped instance instT2SpaceAdSubtypeQbMemFld : T2Space (RamanujanSelberg.Ad k) := inferInstanceAs (T2Space (ArtinGalois.UGrp.A k))

theorem closed_am : IsClosed (AntiInvariantAdeles g.c : Set (RamanujanSelberg.Ad k)) := by rw [show (AntiInvariantAdeles g.c : Set (RamanujanSelberg.Ad k)) = {x | g.c x = -x} from Set.ext fun _ => mem_am g]; exact isClosed_eq g.hc.1 continuous_neg
scoped instance instLocallyCompactSpaceSubtypeAdQbMemFldAddSubgroupAmC : LocallyCompactSpace (AntiInvariantAdeles g.c) := (closed_am g).locallyCompactSpace
scoped instance instSecondCountableTopologySubtypeAdQbMemFldAddSubgroupAmC : SecondCountableTopology (AntiInvariantAdeles g.c) := IsEmbedding.subtypeVal.secondCountableTopology

theorem closed_mul {K K' : Type} [NontriviallyNormedField K] [CompleteSpace K] [NormedField K'] (f : K →+* K') (c : Continuous f) {d : K'} (n : d ≠ 0) : IsClosedEmbedding (d * f ·) := by
  let _ := f.toAlgebra
  have : ContinuousSMul K K' := ⟨c.fst'.mul continuous_snd⟩
  simp only [mul_comm d]; exact isClosedEmbedding_smul_left (𝕜 := K) n

variable (H : ConjLoc) (S : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (ι : Type) [Fintype ι]
include H S

def imaginaryAdeleFactorization : Fac (AntiInvariantAdeles g.c) := .mk (InfinitePlace k → ℝ) volume (.mk' (fun b w => (ci w b.1).im) fun a b => by ext; simp)
  (fun r => ⟨ArtinGalois.AutomorphicHeckeAnalysis.Fg.iInf r, (mem_am g).2 (ad_ext (by simp [ci_c g H S]) fun w => by obtain ⟨τ, -, -, e⟩ := finiteComponent_conj g H S w; simp [e])⟩) (Metric.closedBall 0 1)
  (continuous_pi fun w => Complex.continuous_im.comp ((cont_ci w).comp continuous_subtype_val)) (cont_inf.subtype_mk _) (by simp) (isCompact_closedBall ..) (Metric.closedBall_mem_nhds _ one_pos)

theorem exists_fac_aux {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (v : (places k).V) {w : RamanujanSelberg.Pl k} (e : w = v.1) (j : x.K →+ w.adicCompletion k) (cl : IsClosedEmbedding j)
    (s : x.K → RamanujanSelberg.Ad k) (cs : Continuous s) (m : ∀ y, g.c (s y) = -s y) (inv : ∀ y, cf w (s y) = j y)
    (h : ∀ b : AntiInvariantAdeles g.c, ∃ y, j y = cf w b ∧ s y = if conjOf w = w then singleTerm₂ w (cf w b) else singleTerm₂ w (cf w b) + singleTerm₂ (conjOf w) (cf (conjOf w) b)) :
    ∃ L : Fac (AntiInvariantAdeles g.c), (∀ b, L.s (L.π b) = componentAbovePlace v b.1 ∧ (L.π b ∈ L.O ↔ IsIntegralAbovePlace v b.1) ∧ (cf v.1 b.1 = 0 → L.π b = 0)) ∧
      ∀ F : (ι → RamanujanSelberg.Ad k) → ℂ, ∫ y : ι → x.K, F (fun a => s (y a)) ∂.pi (fun _ => D.dx) = ∫ y, F (fun a => L.s (y a)) ∂(L.pi ι).ν := by
  subst e
  choose π a b using h
  refine ⟨@Fac.mk _ _ _ x.K _ _ (borel _) (@BorelSpace.mk _ _ (borel _) rfl) D.dx D.haar (.mk' π fun _ _ => cl.injective (by simp [a])) (fun y => ⟨s y, (mem_am g).2 (m y)⟩) (j ⁻¹' Metric.closedBall 0 1)
    (cl.continuous_iff.2 (((continuous_finiteComponent _).comp continuous_subtype_val).congr fun b => (a b).symm)) (cs.subtype_mk _) (fun y => cl.injective ((a _).trans (inv y)))
    (cl.isCompact_preimage (isCompact_closedBall ..)) (cl.continuous.tendsto' 0 0 j.map_zero (Metric.closedBall_mem_nhds _ one_pos)),
    fun z => ⟨b z, ?_, fun e => cl.injective ((a z).trans (e.trans j.map_zero.symm))⟩, fun F => rfl⟩
  show j (π z) ∈ Metric.closedBall 0 1 ↔ ‖cf v.1 z.1‖ ≤ 1 ∧ ‖cf (conjOf v.1) z.1‖ ≤ 1
  rw [norm_conj g H S, and_self, a, mem_closedBall_zero_iff]

theorem exists_fac (v : (places k).V) : ∃ L : Fac (AntiInvariantAdeles g.c), (∀ b, L.s (L.π b) = componentAbovePlace v b.1 ∧ (L.π b ∈ L.O ↔ IsIntegralAbovePlace v b.1) ∧ (cf v.1 b.1 = 0 → L.π b = 0)) ∧
    ∀ F, LocalComponentIntegral g ι v F = ∫ y, F (fun a => L.s (y a)) ∂(L.pi ι).ν := by
  by_cases h : (places k).split v
  · simp only [LocalComponentIntegral, dif_pos h]
    have e := (g.hs v h).1
    generalize g.Qs v h = Q at e ⊢
    have n : conjOf Q.w ≠ Q.w := by rw [e]; exact h
    refine exists_fac_aux g H S ι Q.D v e (.id _) .id (fun y => singleTerm₂ Q.w y - g.c (singleTerm₂ Q.w y)) ((continuous_adeleSingle₄ _).sub (g.hc.1.comp (continuous_adeleSingle₄ _))) (fun y => ?_) (fun y => ?_) fun b => ⟨cf Q.w b, rfl, ?_⟩
    · rw [map_sub, c_c g H S, neg_sub]
    · rw [conj_single₂ g H S (ArtinGaloisProofs.g1true.conjOf_conjOf _), map_sub, finiteComponent_adeleSingle_of_ne n.symm, finiteComponent_single, sub_zero]; rfl
    · rw [if_neg n, c_part g H S, sub_neg_eq_add]
  simp only [LocalComponentIntegral, dif_neg h]
  have e := (g.hi v h).1
  have c : ∀ x, cf (g.Qi v h).w (g.c x) = (g.Qi v h).σ (cf (g.Qi v h).w x) := (H S k g).2.2.2.1 v h
  generalize g.Qi v h = Q at e c ⊢
  have n : conjOf Q.w = Q.w := by rw [e]; exact of_not_not h
  have d0 : Q.δv ≠ 0 := (map_ne_zero _).2 g.G.δne
  have d : Q.σ Q.δv = -Q.δv := by rw [QL.δv, Q.ext, g.G.δσ, map_neg]
  have cl := closed_mul Q.e.f Q.e.cont d0
  refine exists_fac_aux g H S ι Q.Dy v e ((AddMonoidHom.mulLeft Q.δv).comp Q.e.f.toAddMonoidHom) cl (fun y => singleTerm₂ Q.w (Q.δv * Q.e.f y)) ((continuous_adeleSingle₄ _).comp cl.continuous)
    (fun y => ?_) (fun y => finiteComponent_single _ _) fun b => ?_
  · rw [conj_single₂ g H S n, c, finiteComponent_single, map_mul, d, (Q.fix _).2 ⟨y, rfl⟩, neg_mul, adeleSingle_neg]
  obtain ⟨y, q⟩ := (Q.fix (Q.δv⁻¹ * cf Q.w b)).1 (by rw [map_mul, map_inv₀, d, ← c, c_am, map_neg, inv_neg, neg_mul_neg])
  rw [eq_inv_mul_iff_mul_eq₀ d0] at q
  exact ⟨y, q, by rw [if_pos n, q]⟩

theorem box : IsCompact {b | (imaginaryAdeleFactorization g H S).π b ∈ (imaginaryAdeleFactorization g H S).O ∧ ∀ v, IsIntegralAbovePlace v b.1} ∧ {b | (imaginaryAdeleFactorization g H S).π b ∈ (imaginaryAdeleFactorization g H S).O ∧ ∀ v, IsIntegralAbovePlace v b.1} ∈ 𝓝 0 := by
  have e (b : AntiInvariantAdeles g.c) : (∀ v, IsIntegralAbovePlace v b.1) ↔ ∀ w, ‖cf w b.1‖ ≤ 1 := ⟨fun h w => (ArtinGaloisProofs.g1true.chosen_or w).elim (fun c => (h ⟨_, c⟩).1)
    fun c => (norm_conj g H S w b).ge.trans (h ⟨_, c⟩).1, fun h v => ⟨h _, h _⟩⟩
  simp only [fun b => (e b).trans (forall_congr' fun w => Valued.toNormedField.norm_le_one_iff)]
  obtain ⟨o, c⟩ : IsOpen {x : FiniteAdeleRing (𝓞 k) k | ∀ w, Valued.v (x w) ≤ 1} ∧ _ := ArtinGaloisProofs.AdelicFubiniFiniteComponents.isOpen_isCompact_integral_finiteAdeles
  have s : Continuous fun b : AntiInvariantAdeles g.c => b.1.2 := continuous_snd.comp continuous_subtype_val
  constructor
  · have := (closed_am g).isClosedEmbedding_subtypeVal.isCompact_preimage (((imaginaryAdeleFactorization g H S).cpt.image (cont_inf (k := k)).fst).prod c)
    refine (congrArg IsCompact (Set.ext fun b => and_congr_left' ⟨?_, fun m => ⟨_, m, (congrArg Prod.fst (inf_im g H S b) :)⟩⟩)).mp this
    rintro ⟨r, m, q⟩
    have : (imaginaryAdeleFactorization g H S).π ((imaginaryAdeleFactorization g H S).s r) = (imaginaryAdeleFactorization g H S).π b := funext fun w => congrArg (fun z : InfiniteAdeleRing k => (ec w (z w)).im) q
    exact Set.mem_of_eq_of_mem (this.symm.trans (Fac.inv _ _)) m
  · exact Filter.inter_mem (f := 𝓝 0) ((imaginaryAdeleFactorization g H S).cπ.tendsto' 0 0 (map_zero _) (imaginaryAdeleFactorization g H S).nhd) ((o.preimage s).mem_nhds fun w => (w.adicCompletionIntegers k).zero_mem)

end AdeleConjugation
open AdeleConjugation

theorem amFub (H : ConjLoc) : AntiInvariantAdelicFubini := by
  intro S k _ _ g ι _
  have := g.hμm.1
  choose L h lv using exists_fac g H S ι
  choose sp mem ker using h
  let P (w : Option (places k).V) := w.elim (imaginaryAdeleFactorization g H S) L
  have ne : (Measure.pi fun _ : ι => g.μm).real {b | ∀ w, ((P w).pi ι).π b ∈ ((P w).pi ι).O} ≠ 0 := by
    have : {b | ∀ w, ((P w).pi ι).π b ∈ ((P w).pi ι).O} = .pi .univ fun _ => {b | (imaginaryAdeleFactorization g H S).π b ∈ (imaginaryAdeleFactorization g H S).O ∧ ∀ v, IsIntegralAbovePlace v b.1} := Set.ext fun b =>
      ⟨fun h a t => ⟨h none a t, fun v => (mem v _).1 (h (some v) a t)⟩, fun h w a t => w.rec (h a t).1 fun v => (mem v _).2 ((h a t).2 v)⟩
    rw [this, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => ENNReal.toReal_ne_zero.2 ⟨(g.μm.measure_pos_of_mem_nhds (box g H S).2).ne', (box g H S).1.measure_ne_top⟩
  have orth (v w) (n : w ≠ v) (y) : (P v).π ((P w).s y) = 0 := by
    rw [← (P w).inv y]; generalize (P w).s y = b
    obtain _ | v := v <;> obtain _ | w := w
    · exact (n rfl).elim
    · exact funext fun u => show (ci u ((L w).s ((L w).π b)).1).im = 0 by rw [sp, componentAbovePlace]; split_ifs <;> simp
    · exact ker v _ rfl
    have a : v.1 ≠ w.1 := fun e => n (congrArg some (Subtype.ext e.symm))
    have c : v.1 ≠ conjOf w.1 := fun e => a (e.trans (ArtinGaloisProofs.g1true.conjOf_of_chosen w.2 (e ▸ v.2)))
    exact ker v ((L w).s ((L w).π b)) (by rw [sp, componentAbovePlace]; split_ifs <;> simp only [map_add, finiteComponent_adeleSingle_of_ne a, finiteComponent_adeleSingle_of_ne c, add_zero])
  refine ⟨_ * ((P none).pi ι).vol⁻¹, fun v => ((L v).pi ι).vol⁻¹, ∅, mul_ne_zero (Complex.ofReal_ne_zero.2 ne) (inv_ne_zero (Fac.vol_ne _)), fun v => inv_ne_zero (Fac.vol_ne _),
    fun v _ => ?_, fun T f fI fv _ _ _ e => ?_⟩
  · rw [lv, inv_mul_eq_one₀ (Fac.vol_ne _), Fac.vol, ← mul_one (Complex.ofReal _), ← Complex.real_smul, ← integral_indicator_const _ (Fac.cpt _).measurableSet]
    simp only [← mem, Fac.inv, Set.indicator_apply, Set.mem_univ_pi]
  have key := fubini _ (fun w => (P w).pi ι) (fun v w n y => funext fun a => orth v w n (y a)) ne T.insertNone fun w y => w.elim fI fv fun a => (P w).s (y a)
  simp only [Finset.prod_insertNone, ← mul_assoc] at key
  simp only [lv]
  refine .trans (integral_congr_ae (.of_forall fun b => ?_)) key
  rw [e]; beta_reduce; rw [Set.indicator_apply]
  refine if_congr ⟨fun h w n a _ => ?_, fun h v n a => (mem v _).1 (h (some v) (by simpa) a trivial)⟩ (congrArg₂ (fI · * ·) (funext fun a => (inf_im g H S (b a)).symm)
    (Finset.prod_congr rfl fun v _ => congrArg (fv v) (funext fun a => (sp v (b a)).symm))) rfl
  obtain _ | v := w
  · simp at n
  exact (mem v _).2 (h v (by simpa using n) a)

theorem imaginaryAdeles_restrictedProduct : ArtinGalois.AutomorphicHeckeAnalysis.Fg.YAm := fun H => ⟨archFac H, amFub H⟩

end ArtinSoluble.X.Fr
