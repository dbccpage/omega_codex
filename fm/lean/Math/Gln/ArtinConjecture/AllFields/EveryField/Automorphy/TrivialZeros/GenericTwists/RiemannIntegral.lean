import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GenericTwists
open ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Iwasawa
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A A' G H : Type} [CommRing A] [CommRing A'] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]

scoped instance (priority := high) instFintypeQuotientSubgroup_artinConjecture_2 (U : OpenSubgroup G) : Fintype (G ⧸ U.toSubgroup) := .ofFinite _

def rs (μ : Iwasawa A G) (U : OpenSubgroup G) : (G → A) →ₗ[A] A where
  toFun f := ∑ q : G ⧸ U.toSubgroup, f q.out * (proj U μ).coeff q
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_assoc, Finset.mul_sum]

variable (μ : Iwasawa A G) {U V : OpenSubgroup G} {f f' : G → A}
theorem riemannSum_apply : rs μ U f = ∑ q : G ⧸ U.toSubgroup, f q.out * (proj U μ).coeff q := rfl
theorem riemannSum_sub_mem₂ {I : Ideal A} (h : ∀ g, f g - f' g ∈ I) : rs μ U f - rs μ U f' ∈ I := by
  rw [← map_sub]; exact I.sum_mem fun _ _ => I.mul_mem_right _ (h _)

theorem riemannSum_sub_mem_of_le {I : Ideal A} (l : U ≤ V) (h : ∀ g : G, f (g : G ⧸ V.toSubgroup).out - f g ∈ I) : rs μ V f - rs μ U f ∈ I := by
  suffices e : rs μ V f = rs μ U fun g => f (g : G ⧸ V.toSubgroup).out from e ▸ riemannSum_sub_mem₂ μ h
  rw [riemannSum_apply, riemannSum_apply, ← transition_proj l]
  induction proj U μ using Level.induction with
  | add x y a b => simp [mul_add, Finset.sum_add_distrib, a, b]
  | single g a =>
    have : ((g : G ⧸ U.toSubgroup).out : G ⧸ V.toSubgroup) = g := QuotientGroup.eq.2 (l (QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ U.toSubgroup))))
    simp [Finsupp.single_apply, this]

variable [IsCNL A] [IsCNL A']

include p in
theorem uniform (c : IsCont A f) (e : ℕ) : ∀ᶠ U : OpenSubgroup G in atBot, ∀ g : G, f (g : G ⧸ U.toSubgroup).out - f g ∈ maximalIdeal A ^ e := by
  have : ∀ᶠ u in nhds (1 : G), ∀ g ∈ Set.univ, f (g * u) - f g ∈ maximalIdeal A ^ e := isCompact_univ.eventually_forall_of_forall_eventually fun g _ => by
    have k := isCont_self_iff.1 c e g
    filter_upwards [((continuous_snd.mul continuous_fst).tendsto' ((1 : G), g) g (mul_one g)).eventually k, (continuous_snd.tendsto ((1 : G), g)).eventually k] with x a b
    simpa using sub_mem a b
  obtain ⟨s, h, o, m⟩ := eventually_nhds_iff.1 this
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  filter_upwards [eventually_le_atBot V.toOpenSubgroup] with U l g
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
  rw [e]; exact h _ (hV (l u.2)) _ trivial

def Has (f : G → A) (c : A) : Prop := ∀ e : ℕ, ∀ᶠ U in atBot, rs μ U f - c ∈ maximalIdeal A ^ e
def int (f : G → A) : A := Classical.epsilon (Has μ f)

theorem has_int (c : IsCont A f) : Has μ f (int μ f) := Classical.epsilon_spec <| by
  choose U h using fun e => (uniform c e).exists
  obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := maximalIdeal A) (fun e => rs μ (U e) f) fun {m n} l => by
    simpa [SModEq.sub_mem] using sub_mem (riemannSum_sub_mem_of_le μ (inf_le_left (b := U n)) (h m)) (Ideal.pow_le_pow_right l (riemannSum_sub_mem_of_le μ (inf_le_right (a := U m)) (h n)))
  refine ⟨x, fun e => (eventually_le_atBot (U e)).mono fun V l => ?_⟩
  have : rs μ (U e) f - x ∈ maximalIdeal A ^ e := by simpa [SModEq.sub_mem] using hx e
  simpa using sub_mem this (riemannSum_sub_mem_of_le μ l (h e))

variable {μ} in
theorem Has.sub_mem {c c' e} (h : Has μ f c) (h' : Has μ f' c') (k : ∀ g, f g - f' g ∈ maximalIdeal A ^ e) : c - c' ∈ maximalIdeal A ^ e := by
  obtain ⟨U, a, b⟩ := ((h e).and (h' e)).exists
  simpa using Ideal.sub_mem _ (add_mem (riemannSum_sub_mem₂ μ (U := U) k) b) a

variable {μ} in
theorem Has.eq {c} (h : Has μ f c) : int μ f = c := eq_of_forall_mk_eq (maximalIdeal A) fun _ =>
  Ideal.Quotient.eq.2 (Has.sub_mem (Classical.epsilon_spec (p := Has μ f) ⟨c, h⟩) h (by simp))

theorem has_sum {ι : Type} [Fintype ι] {f : ι → G → A} (c : ∀ i, IsCont A (f i)) (a : ι → A) : Has μ (∑ i, a i • f i) (∑ i, a i * int μ (f i)) := fun e =>
  (eventually_all.2 fun i => has_int μ (c i) e).mono fun U h => by
    simp only [map_sum, map_smul, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (h i)

theorem exists_push (c : IsCont A f) {φ : G → H} (cφ : Continuous φ) : ∃ ν : Iwasawa A H, ∀ h, IsCont A h → int ν h = int μ fun g => f g * h (φ g) := by
  have (V : OpenSubgroup H) : ∃ x : Level A V, ∀ h : H ⧸ V.toSubgroup → A, Has μ (fun g => f g * h (φ g)) (∑ q, h q * x.coeff q) := by
    let F (q : H ⧸ V.toSubgroup) (g : G) : A := f g * if (φ g : H ⧸ V.toSubgroup) = q then 1 else 0
    have : DiscreteTopology (H ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen
    have k (q) : IsCont A (F q) := c.mul (.of_isLocallyConstant ((IsLocallyConstant.of_discrete fun x => if x = q then (1 : A) else 0).comp_continuous
      (QuotientGroup.continuous_mk.comp cφ)))
    refine ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm fun q => int μ (F q)), fun h => ?_⟩
    rw [show (fun g => f g * h (φ g)) = ∑ q, h q • F q by ext g; simp [F, mul_comm]]
    exact has_sum μ k h
  choose x hx using this
  refine ⟨.mk x fun U V l => ?_, fun h k => Has.eq fun e => (uniform k e).mono fun V u => (hx V (h ·.out)).sub_mem (has_int μ (c.mul (k.comp cφ))) fun g => ?_⟩
  · ext q
    let h (a : H ⧸ V.toSubgroup) : A := if a = q then 1 else 0
    refine Eq.trans ?_ (((hx U fun a => h (QuotientGroup.map U.toSubgroup V.toSubgroup (.id H) l a)).eq.symm.trans (hx V h).eq).trans (by simp [h]))
    induction x U using Level.induction with
    | add x y a b => simp [mul_add, Finset.sum_add_distrib, a, b]
    | single g a => rw [transition_single, Finset.sum_eq_single (g : H ⧸ U.toSubgroup) (fun b _ n => by simp [n]) (by simp)]; change _ = h g * _; simp [Finsupp.single_apply, h]
  · rw [← mul_sub]; exact Ideal.mul_mem_left _ _ (u _)

theorem int_mapAdd (c : IsCont A f) (l : A →+ A') (k : ∀ e : ℕ, ∃ n : ℕ, ∀ a ∈ maximalIdeal A ^ n, l a ∈ maximalIdeal A' ^ e) {f' : G → A'}
    (h : ∀ g a, l (f g * a) = f' g * l a) : int (mapAdd G l μ) f' = l (int μ f) := Has.eq fun e => (k e).elim fun n k =>
  (has_int μ c n).mono fun U m => by simpa [riemannSum_apply, h] using k _ m

variable [PComplete p A] {χ : G →* Aˣ} (s : ∀ g, (χ g).1 - 1 ∈ maximalIdeal A)
include p s in
theorem isCont_small : IsCont A fun g => (χ g).1 := isCont_char_iff.2 fun e =>
  (AdicCont.of_sub_one_mem (PComplete.mem_maximalIdeal p A) s e).elim fun U h => mem_of_superset U.mem_nhds_one h

include s in
theorem int_char : int μ (fun g => (χ g).1) = ArtinAllFields.Pt.ofChr (.id A) χ μ := Has.eq fun e => by
  have hp := PComplete.mem_maximalIdeal p A
  have c := AdicCont.of_sub_one_mem hp s
  obtain ⟨V, h⟩ := c e
  filter_upwards [eventually_le_atBot V, uniform (isCont_small s) e] with U l u
  have k : ∀ g ∈ U, (χ g).1 - 1 ∈ maximalIdeal A ^ e := fun g m => h g (l m)
  rw [← Ideal.Quotient.eq, ArtinAllFields.Pt.ofChr_eq_eval _ _ hp c, mk_eval _ _ _ _ e U k, riemannSum_apply]
  induction proj U μ using Level.induction with
  | add x y a b => rw [map_add, ← a, ← b]; simp [mul_add, Finset.sum_add_distrib]
  | single g a => rw [evalMod_single, Ideal.Quotient.eq]; simpa [Finsupp.single_apply, mul_sub, mul_comm] using Ideal.mul_mem_left _ a (u g)

theorem form_cont [Algebra A A'] [Module.Finite A A'] (l : A' →ₗ[A] A) (e : ℕ) : ∃ n : ℕ, ∀ a ∈ maximalIdeal A' ^ n, l a ∈ maximalIdeal A ^ e := by
  have : maximalIdeal A' ≤ ((maximalIdeal A).map (algebraMap A A')).radical := by
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun P ⟨le, _⟩ => (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) P
      ((maximalIdeal.isMaximal A).eq_of_le Ideal.IsPrime.ne_top' (Ideal.map_le_iff_le_comap.1 le) ▸ inferInstance))).ge
  obtain ⟨n, h⟩ := Ideal.exists_pow_le_of_le_radical_of_fg this (IsNoetherian.noetherian _)
  refine ⟨n * e, fun a m => ?_⟩
  have : a ∈ maximalIdeal A ^ e • (⊤ : Submodule A A') := by rw [Ideal.smul_top_eq_map, Ideal.map_pow]; exact Ideal.pow_right_mono h e (by rwa [← pow_mul])
  simpa using IsCont.map_mem_smul l (P := ⊤) (by simp) this

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GenericTwists
