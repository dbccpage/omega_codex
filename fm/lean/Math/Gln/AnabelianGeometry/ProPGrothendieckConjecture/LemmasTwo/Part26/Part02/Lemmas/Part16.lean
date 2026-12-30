import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology Multiplicative Subgroup ProPGrothendieck.CurveTowers.X.E
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] {τ : P →* Multiplicative ℤ_[p]} {I H V C : Subgroup P} {c : MulAut P}
variable (p) in
def ConstrainedClassesAreNorms (O U : Subgroup P) [O.Normal] : Prop := ∃ (ι S : Type) (_ : Fintype ι) (_ : Fintype S) (r : ι → P) (s : S → U), IsCosetRepresentatives₂ r O U ∧ Fintype.card S ≤ Fintype.card ι ∧ ∀ e : U →* Multiplicative ℤ_[p], Continuous e → (∀ x, (p : ℤ_[p]) ∣ (e (s x)).toAdd) →
  ∃ l : O →* Multiplicative ℤ_[p], Continuous l ∧ ∀ (y : O) (d : U), d.1 = y → (p : ℤ_[p]) ∣ (∏ i, l (MulAut.conjNormal (r i)⁻¹ y)).toAdd - (e d).toAdd
theorem nq_of_ker_le (nb : CurveTowers.X.E.NormOfFewConditions) {U : Subgroup P} (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (r : U →* Y.Q) (rc : Continuous r) (rs : Function.Surjective r) [C.Normal] (o : IsOpen (C : Set P)) (le : C ≤ U) (k : ∀ d ∈ r.ker, d.1 ∈ C ∧ ∀ e : U →* Multiplicative ℤ_[p], Continuous e → e d = 1) : ConstrainedClassesAreNorms p C U := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen (isOpen_mono le o)).isCompact
  have q := rc.isClosedMap.isQuotientMap rc rs
  have m (d : U) : r d ∈ (C.subgroupOf U).map r ↔ d.1 ∈ C := SetLike.ext_iff.1 (comap_map_eq_self (f := r) (H := C.subgroupOf U) fun d o => (k d o).1) d
  let O : OpenNormalSubgroup Y.Q := ⟨⟨(C.subgroupOf U).map r, q.isOpen_preimage.1 ((congrArg IsOpen (Set.ext m)).mpr (o.preimage continuous_subtype_val))⟩, .map inferInstance r rs⟩
  replace m (d : U) : r d ∈ O.toSubgroup ↔ d.1 ∈ C := m d
  clear_value O
  obtain ⟨s, s1, h⟩ := nb p Y ⊤ O le_top
  have := Nat.finite_of_card_ne_zero (relIndex_ne_zero_of_isOpen₂ O.isOpen ⊤)
  have := Fintype.ofFinite ((⊤ : OpenSubgroup Y.Q).toSubgroup ⧸ O.toSubgroup.subgroupOf ⊤)
  choose f hf using _root_.id rs
  have R := isCosetRepresentatives_of_section (A := O.toSubgroup) (B := ⊤) Quotient.out_eq
  refine ⟨_, s, this, inferInstance, fun x => (f x.out)⁻¹, fun x => f x, ⟨fun _ => inv_mem (f _).2, fun b n => (R.2.1 (r ⟨b, n⟩)⁻¹ trivial).imp fun i u => (m (_⁻¹⁻¹ * ⟨b, n⟩)).1 (by simpa [hf] using inv_mem (O.2.mem_comm u)),
    fun i j u => (R.2.2 _ _ (O.2.mem_comm (by simpa [hf] using (m (_⁻¹⁻¹ * _⁻¹)).2 u))).symm⟩, (Fintype.card_coe s).trans_le (s1.trans_eq Nat.card_eq_fintype_card), fun e ce u => ?_⟩
  let e' := r.liftOfRightInverse f hf ⟨e, fun d o => (k d o).2 e ce⟩
  have v (d) : e' (r d) = e d := r.liftOfRightInverse_comp_apply ..
  obtain ⟨l, cl, w⟩ := h (e'.comp (Subgroup.subtype _)) ((q.continuous_iff.2 (ce.congr fun d => (v d).symm)).comp continuous_subtype_val) fun d n => (congrArg e' (hf d)).symm.trans (v _) ▸ u ⟨d, n⟩
  refine ⟨l.comp ((r.comp (inclusion le)).codRestrict _ fun y => (m _).2 y.2), cl.comp ((rc.comp (continuous_inclusion le)).subtype_mk _), fun y d n => ?_⟩
  convert w ⟨r d, (m d).2 (n ▸ y.2)⟩ ⟨r d, trivial⟩ rfl using 3
  · rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_congr rfl fun i _ => congrArg l (Subtype.ext ((congrArg r (show _ = f i.out * d * (f i.out)⁻¹ from Subtype.ext (by simp [n]))).trans (by simp [hf])))
  exact (v d).symm
theorem exists_intermediate_pSubgroup_coprime_relIndex [C.Normal] (o : IsOpen (C : Set P)) (le : C ≤ V) (iv : I ≤ V) (pI : ∀ d ∈ I, ∃ e, d ^ p ^ e ∈ C) : ∃ U, C ≤ U ∧ I ≤ U ∧ U ≤ V ∧ ¬ p ∣ U.relIndex V ∧ ∀ d ∈ U, ∃ e, d ^ p ^ e ∈ C := by
  have := Nat.finite_of_card_ne_zero (relIndex_ne_zero_of_isOpen₂ o V)
  obtain ⟨S, h⟩ := IsPGroup.exists_le_sylow (p := p) (P := (I.subgroupOf V).map (QuotientGroup.mk' (C.subgroupOf V))) (by
    rintro ⟨_, d, m, rfl⟩; exact (pI d m).imp fun _ u => Subtype.ext ((QuotientGroup.eq_one_iff (d ^ p ^ _)).2 u))
  refine ⟨(S.toSubgroup.comap (QuotientGroup.mk' _)).map V.subtype, fun d m => ⟨⟨d, le m⟩, ker_le_comap _ _ ((QuotientGroup.ker_mk' _).ge m), rfl⟩, fun d m => ⟨⟨d, iv m⟩, h ⟨_, m, rfl⟩, rfl⟩, map_subtype_le _, ?_, ?_⟩
  · rw [relIndex, subgroupOf, comap_map_eq_self_of_injective V.subtype_injective, index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
    exact S.not_dvd_index
  rintro _ ⟨d, m, rfl⟩
  exact (S.isPGroup' ⟨_, m⟩).imp fun _ u => (QuotientGroup.eq_one_iff (d ^ p ^ _)).1 (congrArg Subtype.val u)
theorem exists_invariant_character_conj_ne [C.Normal] (bg : NormsSupportedOn I τ) (cI : IsClosed (I : Set P)) (o : IsOpen (C : Set P)) (ch : C ≤ H) (hv : H ≤ V) (iv : I ≤ V) (pI : ∀ d ∈ I, ∃ e, d ^ p ^ e ∈ C) (on : ∀ k, ∀ u ∈ V, ∃ d ∈ I, u * d⁻¹ ∈ H ⊓ LevelSubgroupAt τ k) (cc : Continuous c)
    (st : ∀ d, (d ∈ C → c d ∈ C) ∧ (d ∈ H → c d ∈ H) ∧ (d ∈ V → c d ∈ V) ∧ τ (c d) = τ d) (hW : ∀ W ∈ 𝓝 (1 : P), ∃ m, ¬ p ∣ m ∧ ∀ n d, d⁻¹ * (c ^ (m * n)) d ∈ W) (sf : ∀ O : OpenSubgroup P, ∃ (g : ℕ) (a b : Fin g → O.toSubgroup), IsProPSurfaceGroup p a b)
    (fx : ∀ k (e : LevelSubgroupAt τ k →* Multiplicative ℤ_[p]), Continuous e → ∀ d d', d'.1 = c d.1 → e d' = e d) (nq : ∀ (O U : Subgroup P) [O.Normal], IsOpen (O : Set P) → O ≤ U → IsOpenNormalOfPrimePowerIndex p (O.subgroupOf U) → ConstrainedClassesAreNorms p O U) {γ} (g1 : γ ∈ I ⊓ τ.ker) (g2 : γ ∉ H) :
    ∃ (k : ℕ) (F : ↥(H ⊓ LevelSubgroupAt τ k) →* Multiplicative ℤ_[p]) (a a' : ↥(H ⊓ LevelSubgroupAt τ k)), Continuous F ∧ (∀ d d', d'.1 = c d.1 → F d' = F d) ∧ a.1 ∈ (I ⊓ τ.ker) ⊓ C ∧ a'.1 = γ * a * γ⁻¹ ∧ F a' ≠ F a := by
  obtain ⟨U, cu, iu, uv, un, up⟩ := exists_intermediate_pSubgroup_coprime_relIndex o (ch.trans hv) iv pI
  obtain ⟨k, k1, k2⟩ := ((eventually_level_inf_near_ker_inf bg.1 cI o).and (eventually_ge_atTop (2 * C.index))).exists
  have oO : IsOpen ((C ⊓ LevelSubgroupAt τ k :) : Set P) := o.inter (isOpen_level_of_continuous bg.1)
  have l0 : τ.ker ≤ LevelSubgroupAt τ k := fun d u => mem_level_iff_pow_dvd.2 (by simp [show τ d = 1 from u])
  have := C.quotient_finite_of_isOpen o
  have cd {ι} [Fintype ι] {r : ι → P} {B} (b : B ≤ LevelSubgroupAt τ k) (h : IsCosetRepresentatives₂ r (C ⊓ LevelSubgroupAt τ k) B) : Fintype.card ι ≤ C.index := Nat.card_eq_fintype_card.symm.trans_le (Nat.card_le_card_of_injective (fun i => (r i : P ⧸ C))
    fun i j u => h.2.2 i j ⟨QuotientGroup.eq.1 u, (LevelSubgroupAt τ k).mul_mem (inv_mem (b (h.1 i))) (b (h.1 j))⟩)
  obtain ⟨ι, S, _, _, r, s, R, s1, nq⟩ := nq _ (U ⊓ LevelSubgroupAt τ k) oO (inf_le_inf_right _ cu) (isOpenNormalOfPrimePowerIndex_subgroupOf oO fun u m => (up u m.1).imp fun _ v => ⟨v, pow_mem m.2 _⟩)
  obtain ⟨κ, _, σ, Rσ, -⟩ := exists_isCosetRepresentatives_card_eq _ _ (relIndex_ne_zero_of_isOpen₂ oO (I ⊓ τ.ker))
  obtain ⟨e, ce, e1, d, d1, d2⟩ := exists_character_dvd_on_finite_not_dvd_on_ker bg k (Sum.elim (fun x => ⟨s x, (s x).2.2⟩) fun x => ⟨σ x, l0 (Rσ.1 x).2⟩) (by
    have := cd inf_le_right R; have := cd (inf_le_right.trans l0) Rσ; have := k2.trans_lt (Nat.lt_pow_self hp.out.one_lt); rw [Fintype.card_sum]; omega)
  obtain ⟨y, y1, y2⟩ : ∃ y : ↥(C ⊓ LevelSubgroupAt τ k), y.1 ∈ I ⊓ τ.ker ∧ (e ⟨y, y.2.2⟩).toAdd.toZMod ≠ 0 := (Rσ.2.1 _ d1).elim fun i u => ⟨⟨_, u⟩, mul_mem (inv_mem (Rσ.1 i)) d1, fun v => d2 (by
    convert (e1 (.inr i)).add ((r1_z _).1 v) using 1
    rw [← toAdd_mul, ← map_mul]; exact congrArg (toAdd <| e ·) (Subtype.ext (mul_inv_cancel_left _ _).symm))⟩
  obtain ⟨l, cl, hl⟩ := nq (e.comp (inclusion inf_le_right)) (ce.comp (continuous_inclusion fun _ u => u.2)) fun x => e1 (.inl x)
  have le := inf_le_inf_right (LevelSubgroupAt τ k) ch
  have : ((C ⊓ LevelSubgroupAt τ k).subgroupOf (H ⊓ LevelSubgroupAt τ k)).FiniteIndex := ⟨relIndex_ne_zero_of_isOpen₂ oO _⟩
  let φ := l.comp (subgroupOfEquivOfLe le).toMonoidHom
  have ct : Continuous φ.transfer := CurveTowers.W.part19_lemma3 (oO.preimage continuous_subtype_val) (cl.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  obtain ⟨μ, _, w, Rw, cw⟩ := exists_isCosetRepresentatives_card_eq (U ⊓ LevelSubgroupAt τ k) (V ⊓ LevelSubgroupAt τ k) (relIndex_ne_zero_of_isOpen₂ (isOpen_mono (inf_le_inf_right _ cu) oO) _)
  have nw : (Fintype.card μ : ZMod p) ≠ 0 := fun u => un (by
    obtain ⟨_, _, w', b, f⟩ := exists_isCosetRepresentatives_card_eq U V (relIndex_ne_zero_of_isOpen₂ (isOpen_mono cu o) _)
    have := sum_eq_sum_of_isCosetRepresentatives b (⟨fun i => (Rw.1 i).1, fun x m => (on k x m).elim fun d v => (Rw.2.1 _ ⟨hv v.2.1, v.2.2⟩).imp fun i z => by simpa [mul_assoc] using U.mul_mem z.1 (iu v.1),
      fun i j z => Rw.2.2 i j ⟨z, (LevelSubgroupAt τ k).mul_mem ((LevelSubgroupAt τ k).inv_mem (Rw.1 i).2) (Rw.1 j).2⟩⟩ : IsCosetRepresentatives₂ w U V) (fun _ => 1) fun _ _ _ _ => rfl
    rw [← f, show Fintype.card _ = Fintype.card μ by simpa using this]; exact (ZMod.natCast_eq_zero_iff _ _).1 u)
  have key {ν} [Fintype ν] {g : ν → P} (G : IsCosetRepresentatives₂ g (H ⊓ LevelSubgroupAt τ k) (V ⊓ LevelSubgroupAt τ k)) (y : ↥(C ⊓ LevelSubgroupAt τ k)) : ∑ i, (φ.transfer (inclusion le (MulAut.conjNormal (g i)⁻¹ y))).toAdd.toZMod = Fintype.card μ * (e ⟨y, y.2.2⟩).toAdd.toZMod := by
    obtain ⟨_, _, ρ, b, -⟩ := exists_isCosetRepresentatives_card_eq _ _ (relIndex_ne_zero_of_isOpen₂ oO (H ⊓ LevelSubgroupAt τ k))
    have iv (y) (x z : P) (m : z ∈ C ⊓ LevelSubgroupAt τ k) : (l (MulAut.conjNormal (x * z)⁻¹ y)).toAdd.toZMod = (l (MulAut.conjNormal x⁻¹ y)).toAdd.toZMod := by rw [map_conjNormal_eq_of_inv_mul_mem l (g := x⁻¹) (by simpa using Normal.conj_mem inferInstance z m x)]
    have := sum_eq_sum_of_isCosetRepresentatives (isCosetRepresentatives_mul G b le (inf_le_inf_right _ hv)) (isCosetRepresentatives_mul Rw R (inf_le_inf_right _ cu) (inf_le_inf_right _ uv)) (fun x => (l (MulAut.conjNormal x⁻¹ y)).toAdd.toZMod) fun x _ => iv y x
    simp only [Fintype.sum_prod_type, mul_inv_rev, map_mul, MulAut.mul_apply] at this
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (this.trans ((Finset.sum_congr rfl fun i _ => ?_).trans ((Finset.sum_const _).trans (nsmul_eq_mul ..))))
    · generalize MulAut.conjNormal (g i)⁻¹ y = y
      obtain ⟨t, f, t1, t2, t3⟩ := CurveTowers.X.gr_tr φ ⟨inclusion le y, y.2⟩
      have := Fintype.ofFinite (↥(H ⊓ LevelSubgroupAt τ k) ⧸ (C ⊓ LevelSubgroupAt τ k).subgroupOf (H ⊓ LevelSubgroupAt τ k))
      rw [t3, Finset.eq_univ_of_forall t1, toAdd_prod, map_sum]
      exact sum_eq_sum_of_isCosetRepresentatives (isCosetRepresentatives_of_section t2) b (fun x => (l (MulAut.conjNormal x⁻¹ y)).toAdd.toZMod) fun x _ => iv y x
    have := (r1_z _).2 (hl (MulAut.conjNormal (w i)⁻¹ y) (inclusion (inf_le_inf_right _ cu) (MulAut.conjNormal (w i)⁻¹ y)) rfl)
    rw [map_sub, sub_eq_zero, toAdd_prod, map_sum] at this
    exact this.trans (congrArg (PadicInt.toZMod <| toAdd ·) ((map_conjNormal_eq_of_inv_mul_mem e (f := (w i)⁻¹) (g := 1) (by simpa using (Rw.1 i).2) ⟨y, y.2.2⟩).trans (by simp)))
  have cl' (d) : c d ∈ LevelSubgroupAt τ k ↔ d ∈ LevelSubgroupAt τ k := by rw [mem_level_iff_pow_dvd, mem_level_iff_pow_dvd, (st d).2.2.2]
  have pw {A : Subgroup P} (h : ∀ d ∈ A, c d ∈ A) (n : ℕ) : ∀ d ∈ A ⊓ LevelSubgroupAt τ k, (c ^ n) d ∈ A ⊓ LevelSubgroupAt τ k := n.rec (fun _ => _root_.id) fun n b d m => pow_succ c n ▸ b _ ⟨h d m.1, (cl' d).2 m.2⟩
  have pv {A : Subgroup P} (a : C ≤ A) (h : ∀ d ∈ A, c d ∈ A) (n : ℕ) (d) (m : (c ^ n) d ∈ A ⊓ LevelSubgroupAt τ k) : d ∈ A ⊓ LevelSubgroupAt τ k := by
    obtain ⟨_ | j, j0, b⟩ := hW _ (oO.mem_nhds (one_mem _))
    · simp at j0
    simpa [add_mul, pow_add] using mul_mem (pw h (j * n) _ m) (inv_mem (inf_le_inf_right _ a (b n d)))
  let c' : Monoid.End ↥(H ⊓ LevelSubgroupAt τ k) := (c.toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun d => pw (fun d => (st d).2.1) 1 _ d.2
  have cp (n : ℕ) : ∀ d, ((c' ^ n) d).1 = (c ^ n) d := n.rec (fun _ => rfl) fun n b d => by rw [pow_succ, pow_succ]; exact b _
  have c1 : Continuous c' := (cc.comp continuous_subtype_val).subtype_mk _
  obtain ⟨_, _, _, sf⟩ := sf ⟨_, isOpen_mono le oO⟩
  obtain ⟨m, m0, hm⟩ := exists_coprime_pow_fixes_padicInt_characters sf c' c1 fun W u => by
    obtain ⟨W', b, f⟩ := (mem_nhds_subtype _ _ _).1 u
    exact (hW W' b).imp fun j v => ⟨v.1, fun n d => f (show d.1⁻¹ * ((c' ^ _) d).1 ∈ W' from cp _ d ▸ v.2 n d)⟩
  let F := ∏ i ∈ Finset.range m, φ.transfer.comp (c' ^ i :)
  have hF (d) : F d = ∏ i ∈ Finset.range m, φ.transfer ((c' ^ i) d) := MonoidHom.finsetProd_apply ..
  by_contra! h
  replace h := fun a a' => h k F a a' ((continuous_finsetProd _ fun i _ => ct.comp (i.rec continuous_id fun _ b => b.comp c1)).congr fun d => (hF d).symm) fun d d' b => by
    obtain rfl : d' = c' d := Subtype.ext b
    rw [hF, hF]
    exact mul_right_cancel ((Finset.prod_range_succ' (fun i => φ.transfer ((c' ^ i) d)) m).symm.trans ((Finset.prod_range_succ ..).trans (congrArg _ (hm _ ct d))))
  have cj {g} (a : g ∈ I ⊓ τ.ker) {y : ↥(C ⊓ LevelSubgroupAt τ k)} (b : y.1 ∈ I ⊓ τ.ker) : (MulAut.conjNormal g y).1 ∈ I ⊓ τ.ker := mul_mem (mul_mem a b) (inv_mem a)
  let Γ : Subgroup P := ⟨⟨⟨{g ∈ I ⊓ τ.ker | ∀ y : ↥(C ⊓ LevelSubgroupAt τ k), y.1 ∈ I ⊓ τ.ker → F (inclusion le (MulAut.conjNormal g y)) = F (inclusion le y)}, fun a b => ⟨mul_mem a.1 b.1, fun y u => by
    rw [map_mul, MulAut.mul_apply, a.2 _ (cj b.1 u), b.2 y u]⟩⟩, one_mem _, by simp⟩, fun a => ⟨inv_mem a.1, fun y u => (a.2 _ (cj (inv_mem a.1) u)).symm.trans (by simp)⟩⟩
  have gl : H ⊓ (I ⊓ τ.ker) ≤ Γ := fun g a => ⟨a.2, fun y _ => (map_mul F (⟨g, a.1, l0 a.2.2⟩ * inclusion le y) ⟨g, a.1, l0 a.2.2⟩⁻¹).trans (by simp)⟩
  obtain ⟨_, _, x, a, -⟩ := exists_isCosetRepresentatives_card_eq Γ (I ⊓ τ.ker) fun u => relIndex_ne_zero_of_isOpen₂ (isOpen_mono ch o) _ ((inf_relIndex_right H _).symm.trans (relIndex_eq_zero_of_le_left gl u))
  obtain ⟨ν, _, z, b, f⟩ := exists_isCosetRepresentatives_card_eq H Γ (relIndex_ne_zero_of_isOpen₂ (isOpen_mono ch o) _)
  have n0 : (Fintype.card ν : ZMod p) = 0 := by
    obtain ⟨-, -, j, u⟩ := isOpenNormalOfPrimePowerIndex_subgroupOf (p := p) (U := Γ) o fun d a => pI d a.1.1
    obtain ⟨_ | j, -, v⟩ := (Nat.dvd_prime_pow hp.out).1 ((relIndex_dvd_of_le_left Γ ch).trans u.dvd)
    · exact (g2 (relIndex_eq_one.1 v ⟨g1, fun y u => h _ _ ⟨u, y.2.1⟩ rfl⟩)).elim
    simp [f, v]
  have G := isCosetRepresentatives_mul a (⟨b.1, fun d u => (b.2.1 d u).imp fun i v => ⟨v, (mul_mem (inv_mem (b.1 i)) u).1⟩, fun i j u => b.2.2 i j u.1⟩ : IsCosetRepresentatives₂ z (H ⊓ (I ⊓ τ.ker)) Γ) gl fun _ u => u.1
  generalize eg : (fun i : _ × ν => x i.1 * z i.2) = g at G
  replace G : IsCosetRepresentatives₂ g (H ⊓ LevelSubgroupAt τ k) (V ⊓ LevelSubgroupAt τ k) := ⟨fun i => ⟨iv (G.1 i).1, l0 (G.1 i).2⟩, fun u v => by
    obtain ⟨d, t1, t2⟩ := on k _ (V.inv_mem v.1)
    have t3 : d⁻¹ ∈ LevelSubgroupAt τ k := by simpa using (LevelSubgroupAt τ k).mul_mem v.2 t2.2
    obtain ⟨d', t4, t5⟩ := k1 _ ⟨I.inv_mem t1, t3⟩
    exact (G.2.1 _ t4).imp fun i t => ⟨by simpa [mul_assoc] using H.mul_mem (H.mul_mem t.1 (ch t5)) (H.inv_mem t2.1), (LevelSubgroupAt τ k).mul_mem (inv_mem (l0 (G.1 i).2)) v.2⟩, fun i j u => G.2.2 i j ⟨u.1, (I ⊓ τ.ker).mul_mem (inv_mem (G.1 i)) (G.1 j)⟩⟩
  have ec (n : ℕ) : ∀ d d' : LevelSubgroupAt τ k, d'.1 = (c ^ n) d.1 → e d' = e d := n.rec (fun d d' u => congrArg e (Subtype.ext u)) fun n b d d' u => (b ⟨c d, (cl' _).2 d.2⟩ d' (by rw [u, pow_succ]; rfl)).trans (fx k e ce _ _ rfl)
  refine mul_ne_zero (mt (ZMod.natCast_eq_zero_iff m p).1 m0) (mul_ne_zero nw y2) (.trans (?_ : _ = ∑ i, (F (inclusion le (MulAut.conjNormal (g i)⁻¹ y))).toAdd.toZMod) ?_)
  · simp only [hF, toAdd_prod, map_sum]
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.card_range m, ← Finset.sum_const, Finset.card_range]
    refine Finset.sum_congr rfl fun n _ => .trans (congrArg (fun x => _ * PadicInt.toZMod (toAdd x)) (ec n ⟨y, y.2.2⟩ ⟨_, (pw (fun d => (st d).1) n _ y.2).2⟩ rfl).symm) ((key (g := (c ^ n) ∘ g) ⟨fun i => pw (fun d => (st d).2.2.1) n _ (G.1 i), (c ^ n).surjective.forall.2 fun u v => (G.2.1 u (pv (ch.trans hv) (fun d => (st d).2.2.1) n u v)).imp
      fun i t => by simpa using pw (fun d => (st d).2.1) n _ t, fun i j u => G.2.2 i j (pv ch (fun d => (st d).2.1) n _ (by simpa using u))⟩ ⟨_, pw (fun d => (st d).1) n _ y.2⟩).symm.trans
        (Finset.sum_congr rfl fun i _ => congrArg (PadicInt.toZMod <| toAdd <| φ.transfer ·) (Subtype.ext (.trans (by simp) (cp n _).symm))))
  subst eg
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => (Finset.sum_congr rfl fun j _ => by rw [mul_inv_rev, map_mul, MulAut.mul_apply, (inv_mem (b.1 j)).2 _ (cj (inv_mem (a.1 i)) y1)]).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, n0, zero_mul]
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
