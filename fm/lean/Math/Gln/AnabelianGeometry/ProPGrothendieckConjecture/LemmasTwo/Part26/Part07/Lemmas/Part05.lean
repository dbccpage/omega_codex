import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.FreeBasis

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Filter Topology Multiplicative Subgroup ProPGrothendieck.CurveTowers.X.E ProPGrothendieck.MotivicMarkedExtensions.T1.B
open scoped Classical Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {P A : Type} [Group P] [TopologicalSpace P] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {H K : Subgroup P} {f : P → A} {a b x : P}
variable (A) in
def HfA (H : Subgroup P) : Submodule A (P → A) where
  carrier := {f | ContinuousOn f H ∧ ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a + f b}
  add_mem' u v := ⟨u.1.add v.1, fun a m b n => by simp only [Pi.add_apply, u.2 a m b n, v.2 a m b n]; ring⟩
  zero_mem' := ⟨continuousOn_const, by simp⟩
  smul_mem' _ _ u := ⟨continuousOn_const.mul u.1, fun a m b n => by simp only [Pi.smul_apply, u.2 a m b n, smul_add]⟩
def hf_hom (h : f ∈ HfA A H) : H →* Multiplicative A := .mk' (fun d => ofAdd (f d)) fun a b => congrArg ofAdd (h.2 a a.2 b b.2)
theorem hf_hc (h : f ∈ HfA A H) : Continuous (hf_hom h) := continuous_ofAdd.comp h.1.domRestrict
omit [IsTopologicalRing A] [TopologicalSpace A] [TopologicalSpace P] in
theorem hf_ev (φ : H → A) (d : H) : Function.extend Subtype.val φ 0 d.1 = φ d := Subtype.val_injective.extend_apply ..
theorem hf_ex {φ : H → A} (c : Continuous φ) (h : ∀ x y, φ (x * y) = φ x + φ y) : Function.extend Subtype.val φ 0 ∈ HfA A H :=
  ⟨continuousOn_iff_continuous_domRestrict.2 (c.congr fun d => (hf_ev φ d).symm), fun a m b n => (hf_ev φ (⟨a, m⟩ * ⟨b, n⟩)).trans ((h _ _).trans (congrArg₂ (· + ·) (hf_ev φ ⟨a, m⟩) (hf_ev φ ⟨b, n⟩)).symm)⟩
theorem continuousHomOn_mono (h : f ∈ HfA A H) (l : K ≤ H) : f ∈ HfA A K := ⟨h.1.mono l, fun a m b n => h.2 a (l m) b (l n)⟩
theorem hf_one (h : f ∈ HfA A H) : f 1 = 0 := (hf_hom h).map_one
theorem hf_inv (h : f ∈ HfA A H) (m : a ∈ H) : f a⁻¹ = - f a := (hf_hom h).map_inv ⟨a, m⟩
theorem hf_pow (h : f ∈ HfA A H) (m : a ∈ H) (n : ℕ) : f (a ^ n) = n * f a := ((hf_hom h).map_pow ⟨a, m⟩ n).trans (nsmul_eq_mul n (f a))
theorem hf_div (h : f ∈ HfA A H) (m : a ∈ H) (n : b ∈ H) : f (a * b⁻¹) = f a - f b := by rw [h.2 a m _ (inv_mem n), hf_inv h n, sub_eq_add_neg]
theorem continuousHomOn_conj (h : f ∈ HfA A H) (m : a ∈ H) (n : x ∈ H) : f (a * x * a⁻¹) = f x := by rw [hf_div h (mul_mem m n) m, h.2 a m x n, add_sub_cancel_left]
theorem hf_c2 [N : H.Normal] (h : f ∈ HfA A H) (m : a * b⁻¹ ∈ H) (n : x ∈ H) : f (a * x * a⁻¹) = f (b * x * b⁻¹) := by
  rw [← continuousHomOn_conj h m (N.conj_mem x n b)]; congr 1; group
theorem hf_co (h : f ∈ HfA A H) (κ : MulAut P) (c : Continuous κ) (l : ∀ d ∈ K, κ d ∈ H) : f ∘ κ ∈ HfA A K := ⟨h.1.comp c.continuousOn l, fun a m b n => by
  simp only [Function.comp, map_mul, h.2 _ (l a m) _ (l b n)]⟩
theorem exists_div_continuousHomOn_of_dvd (E : P → ℤ_[p]) {q : ℤ_[p]} (q0 : q ≠ 0) : ∃ G : P → ℤ_[p], (∀ x, q ∣ E x → E x = q * G x) ∧ ∀ H, E ∈ HfA _ H → (∀ x ∈ H, q ∣ E x) → G ∈ HfA _ H := by
  choose! G e using fun x (h : q ∣ E x) => h
  refine ⟨G, e, fun H h d => ⟨((continuous_const_mul q).isClosedEmbedding (mul_right_injective₀ q0)).isInducing.continuousOn_iff.2 (h.1.congr fun x m => (e x (d x m)).symm), fun a m b n => mul_left_cancel₀ q0 ?_⟩⟩
  rw [mul_add, ← e a (d a m), ← e b (d b n), ← e _ (d _ (mul_mem m n)), h.2 a m b n]
theorem hf_op (j : ℕ) : IsOpen {x : ℤ_[p] | (p : ℤ_[p]) ^ j ∣ x} := by
  convert (isOpen_level_of_continuous (k := j) (τ := MonoidHom.id (Multiplicative ℤ_[p])) continuous_id).preimage continuous_ofAdd
  exact Set.ext fun _ => (mem_level_iff_pow_dvd (τ := MonoidHom.id _)).symm
theorem hf_rd {E : P → ℤ_[p]} (h : E ∈ HfA _ H) : PadicInt.toZMod ∘ E ∈ HfA (ZMod p) H := ⟨(continuous_of_continuousAt_zero (PadicInt.toZMod (p := p)) (by
  rw [ContinuousAt, map_zero, nhds_discrete (ZMod p), tendsto_pure]
  exact ((hf_op 1).eventually_mem (dvd_zero _)).mono fun x m => (r1_z x).2 (pow_one (p : ℤ_[p]) ▸ m))).comp_continuousOn h.1, fun a m b n => by simp [h.2 a m b n]⟩
theorem hf_nz {n : ℕ} (h : ¬ p ∣ n) {x : ℤ_[p]} (d : (p : ℤ_[p]) ∣ n * x) : (p : ℤ_[p]) ∣ x :=
  (PadicInt.prime_p.dvd_or_dvd d).resolve_left fun o => h ((ZMod.natCast_eq_zero_iff _ _).1 (by simpa using (r1_z _).2 o))
variable [IsTopologicalGroup P]
theorem hf_cc (g : P) : Continuous (MulAut.conj g) := (continuous_const.mul continuous_id).mul continuous_const
variable [CompactSpace P] [TotallyDisconnectedSpace P]
theorem exists_openNormalSubgroup_map_mem_nhds_zero (h : f ∈ HfA A H) {S : Set A} (o : IsOpen S) (z : 0 ∈ S) : ∃ W : OpenNormalSubgroup P, ∀ x ∈ W, x ∈ H → f x ∈ S := by
  obtain ⟨U, u, e⟩ := continuousOn_iff'.1 h.1 S o
  exact (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one u (e.le ⟨show f 1 ∈ S from hf_one h ▸ z, one_mem H⟩).1).imp fun W w x m n => (e.ge ⟨w m, n⟩).1
theorem hf_sec [T2Space P] {τ : P →* Multiplicative ℤ_[p]} (c : Continuous τ) {I : Subgroup P} (cI : IsClosed (I : Set P)) (pI : ∀ U : OpenSubgroup I, ∃ e, U.toSubgroup.index = p ^ e) {t} (tI : t ∈ I) (t1 : τ t = ofAdd 1) :
    ∃ σ : Multiplicative ℤ_[p] →* P, Continuous σ ∧ ∀ y, σ y ∈ I ∧ τ (σ y) = y := by
  let T := (zpowers t).topologicalClosure
  have : CompactSpace T := isCompact_iff_compactSpace.1 (isClosed_topologicalClosure _).isCompact
  let ρ := τ.comp T.subtype
  have cρ : Continuous ρ := c.comp continuous_subtype_val
  have i : Function.Injective ρ := (injective_iff_map_eq_one ρ).2 fun x u => Subtype.ext (by_contra fun n => by
    obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := x.1)) (Ne.symm n)
    obtain ⟨e, k⟩ := pI ⟨W.toSubgroup.subgroupOf I, W.isOpen.preimage continuous_subtype_val⟩
    have te : t ^ p ^ e ∈ W := by rw [← k]; exact (W.toSubgroup.subgroupOf I).pow_index_mem ⟨t, tI⟩
    obtain ⟨_, ⟨m1, m2⟩, n, rfl⟩ := mem_closure_iff.1 x.2 _ ((W.isOpen.inter (isOpen_level_of_continuous (k := e) c)).preimage (continuous_const_mul x.1⁻¹)) ⟨by simp, by simp⟩
    have := mem_level_iff_pow_dvd.1 m2
    simp only [map_mul, map_inv, show τ x = 1 from u, map_zpow, t1, inv_one, one_mul, toAdd_zpow, toAdd_ofAdd, zsmul_one] at this
    obtain ⟨j, rfl⟩ := (PadicInt.pow_p_dvd_int_iff e n).1 this
    have b : t ^ ((p : ℤ) ^ e * j) ∈ W.toSubgroup := by rw [zpow_mul]; exact zpow_mem (by exact_mod_cast te) j
    exact w (show x.1 ∈ W.toSubgroup by simpa using mul_mem b (inv_mem m1)) rfl)
  have s : Function.Surjective ρ := fun y => PadicInt.denseRange_natCast.induction_on (p := fun y => ofAdd y ∈ Set.range ρ) y.toAdd ((isCompact_range cρ).isClosed.preimage continuous_ofAdd) fun n =>
    ⟨⟨t ^ n, le_topologicalClosure _ (npow_mem_zpowers t n)⟩, by simp [ρ, t1, ← ofAdd_nsmul]⟩
  let e := MulEquiv.ofBijective ρ ⟨i, s⟩
  exact ⟨T.subtype.comp e.symm.toMonoidHom, continuous_subtype_val.comp (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) cρ), fun y =>
    ⟨topologicalClosure_minimal _ (zpowers_le.2 tI) cI (e.symm y).2, e.apply_symm_apply y⟩⟩
theorem hf_fr [T2Space P] {O N I : Subgroup P} (o : IsOpen (O : Set P)) (cI : IsClosed (I : Set P)) (q : IsFreeQuotient p N O) (h : ∀ f : O →* Multiplicative (ZMod p), Continuous f → (∀ d : O, d.1 ∈ N ∨ d.1 ∈ I → f d = 1) → f = 1) : ∀ u ∈ O, ∃ d ∈ I, u * d⁻¹ ∈ N := by
  intro u m
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have nN : (N.subgroupOf O).Normal := ⟨fun d a g => (q.2.2.2.1 d a).2 g g.2⟩
  by_contra! n
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := O) ((q.1.isCompact.mul cI.isCompact).isClosed.isOpen_compl.preimage ((continuous_const_mul u).comp continuous_subtype_val)) (by
    rintro ⟨a, a1, b, b1, e⟩; exact n b b1 (by simpa [show u = a * b by simpa using e.symm] using a1))
  let V := W.toSubgroup ⊔ N.subgroupOf O
  have oV : IsOpen (V : Set O) := isOpen_mono le_sup_left W.isOpen
  have := V.quotient_finite_of_isOpen oV
  have := QuotientGroup.discreteTopology oV
  obtain ⟨s, e⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (oV.isClosed_compl.isCompact) (fun L : {L : Subgroup O // IsOpenNormalOfPrimePowerIndex p L} => (L.1 : Set O)) (fun L => L.1.isClosed_of_isOpen L.2.1)
    (Set.eq_empty_of_forall_notMem fun d v => v.1 (mem_sup_right (q.2.1 ⟨d, mem_sInf.2 fun L l => Set.mem_iInter.1 v.2 ⟨L, l⟩, rfl⟩)))
  choose k hk using fun L : {L : Subgroup O // IsOpenNormalOfPrimePowerIndex p L} => L.2.2.2
  obtain ⟨φ, φ1, φ2⟩ := AbsoluteGenusZero.exists_ne_one_hom_zmod_trivial_on p (O ⧸ V) (fun y => QuotientGroup.induction_on y fun d => ⟨s.sup k, (QuotientGroup.eq_one_iff (d ^ _)).2 (by_contra fun v => e.le ⟨v, Set.mem_iInter₂.2 fun L l => by
    have := L.2.2.1
    obtain ⟨j, t⟩ := pow_dvd_pow p (Finset.le_sup (f := k) l)
    rw [t, pow_mul, ← hk]; exact pow_mem (L.1.pow_index_mem d) j⟩)⟩) ((I.subgroupOf O).map (QuotientGroup.mk' V)) fun t => by
      obtain ⟨d, d1, d2⟩ := t.ge (mem_top (QuotientGroup.mk' V ⟨u, m⟩))
      obtain ⟨a, a1, b, b1, v⟩ := (mul_normal W.toSubgroup (N.subgroupOf O)).le (QuotientGroup.eq.1 d2.symm)
      exact w a1 ⟨_, nN.conj_mem _ (inv_mem b1) d, d, d1, by simp [eq_mul_inv_of_mul_eq v, mul_assoc]⟩
  refine φ1 (QuotientGroup.monoidHom_ext _ (h _ ((continuous_of_discreteTopology (f := φ)).comp QuotientGroup.continuous_mk) fun d v => v.elim (fun v => ?_) fun v => φ2 _ ⟨d, v, rfl⟩))
  exact (congrArg φ ((QuotientGroup.eq_one_iff d).2 (mem_sup_right v))).trans φ.map_one
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
