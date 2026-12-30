import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.LiftingTheorem
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.CharacterExtensionCore
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.ProperSubgroupCharacter

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup
section
variable {p : ℕ} {E E' : Type} [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E']

theorem mem_of_forall_mem_sup_openNormal [Pf E] {K : Subgroup E} (c : IsClosed (K : Set E)) {x : E} (h : ∀ V : Subgroup E, V.Normal → IsOpen (V : Set E) → x ∈ K ⊔ V) : x ∈ K := by
  by_contra n
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (c.isOpen_compl.preimage (continuous_const_mul x)) (by simpa using n)
  obtain ⟨k, a, v, b, rfl⟩ := mem_sup_of_normal_right.1 (h V.toSubgroup V.isNormal' V.isOpen')
  exact hV (inv_mem b) (by simpa using a)

theorem exists_pow_pow_mem_of_Op_le [Pf E] {P : Subgroup E} (c : IsClosed (P : Set E)) {V : Subgroup E} (o : IsOpen (V : Set E)) (m : ProPResidual₃ p P ≤ V) : ∃ n, ∀ t ∈ P, t ^ p ^ n ∈ V := by
  have := profinite_of_isClosed₂ c
  obtain ⟨s, u⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed ((o.preimage (continuous_subtype_val (p := (· ∈ P)))).isClosed_compl.isCompact)
    (fun U : {U : Subgroup P | U.Normal ∧ IsOpen (U : Set P) ∧ ∃ e, U.index = p ^ e} => (U.1 : Set P)) (fun U => U.1.isClosed_of_isOpen U.2.2.1) (Set.eq_empty_of_forall_notMem fun x y =>
      y.1 (m ⟨x, mem_sInf.2 fun U v => Set.mem_iInter.1 y.2 ⟨U, v⟩, rfl⟩))
  choose e he using fun U : s => U.1.2.2.2
  obtain ⟨n, l⟩ := Finite.exists_le e
  refine ⟨n, fun t v => by_contra fun w => Set.eq_empty_iff_forall_notMem.1 u (⟨t, v⟩ ^ p ^ n) ⟨w, Set.mem_iInter₂.2 fun U i => ?_⟩⟩
  have := U.2.1
  rw [← Nat.add_sub_cancel' (l ⟨U, i⟩), pow_add, pow_mul, ← he]
  exact pow_mem (pow_index_mem _ _) _

theorem isClosed_map_subtype₂ [Pf E] {P : Subgroup E} (c : IsClosed (P : Set E)) {K : Subgroup P} (h : IsClosed (K : Set P)) : IsClosed (K.map P.subtype : Set E) :=
  c.isClosedMap_subtype_val _ h

theorem isClosed_Kn₂ [Pf E] {P : Subgroup E} (c : IsClosed (P : Set E)) (n : ℕ) : IsClosed (CharacterKernelMod n P : Set E) :=
  isClosed_map_subtype₂ c (by rw [coe_iInf]; exact isClosed_iInter fun f => (f.2.isClopen_fiber 1).isClosed)

theorem isClosed_proPResidual₃ [Pf E] {P : Subgroup E} (c : IsClosed (P : Set E)) : IsClosed (ProPResidual₃ p P : Set E) :=
  isClosed_map_subtype₂ c (by rw [coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)

theorem map_mem_characterKernelMod {n : ℕ} {P : Subgroup E} {P' : Subgroup E'} (r : E →* E') (c : Continuous r) (h : ∀ x ∈ P, r x ∈ P') {x : E} (m : x ∈ CharacterKernelMod n P) : r x ∈ CharacterKernelMod n P' :=
  map_subgroup_mem_characterKernelMod (r.comp P.subtype) (c.comp continuous_subtype_val) (fun y => h y y.2) ⟨x, f3_le _ _ m⟩ m

theorem normalizer_le_normalizer_of_endomorphism_stable [IsTopologicalGroup E] {P K : Subgroup E} (h : ∀ r : E →* E, Continuous r → (∀ x ∈ P, r x ∈ P) → ∀ x ∈ K, r x ∈ K) :
    normalizer (P : Set E) ≤ normalizer K := fun g m => by
  have k : ∀ g ∈ normalizer (P : Set E), ∀ x ∈ K, g * x * g⁻¹ ∈ K := fun g m =>
    h (MulAut.conj g).toMonoidHom (show Continuous fun x => g * x * g⁻¹ by fun_prop) fun x => (mem_normalizer_iff.1 m x).1
  exact mem_normalizer_iff.2 fun x => ⟨k g m x, fun u => by simpa [mul_assoc] using k _ (inv_mem m) _ u⟩

variable [hp : Fact p.Prime]

theorem map_mem_Op_of_continuous {P : Subgroup E} {P' : Subgroup E'} (r : E →* E') (c : Continuous r) (h : ∀ x ∈ P, r x ∈ P') {x : E} (m : x ∈ ProPResidual₃ p P) : r x ∈ ProPResidual₃ p P' := by
  obtain ⟨x, m, rfl⟩ := m
  let φ : P →* P' := (r.comp P.subtype).codRestrict _ fun y => h y y.2
  refine ⟨φ x, mem_sInf.2 fun U ⟨a, b, e, d⟩ => mem_sInf.1 m (U.comap φ) ⟨a.comap φ, b.preimage ((c.comp continuous_subtype_val).subtype_mk _), ?_⟩, rfl⟩
  obtain ⟨k, -, v⟩ := (Nat.dvd_prime_pow hp.out).1 (d ▸ relIndex_dvd_index_of_normal U φ.range)
  exact ⟨k, (index_comap U φ).trans v⟩

theorem finite_and_isPGroup_quotient_subgroupOf [Pf E] {P M : Subgroup E} (c : IsClosed (P : Set E)) (o : IsOpen (M : Set E)) [(M.subgroupOf P).Normal] (h : ∀ t ∈ P, ∃ n, t ^ p ^ n ∈ M) :
    Finite (P ⧸ M.subgroupOf P) ∧ IsPGroup p (P ⧸ M.subgroupOf P) := by
  have := profinite_of_isClosed₂ c
  refine ⟨quotient_finite_of_isOpen _ (o.preimage continuous_subtype_val), QuotientGroup.mk_surjective.forall.2 fun t => ?_⟩
  obtain ⟨n, e⟩ := h t t.2
  exact ⟨n, (QuotientGroup.eq_one_iff (t ^ p ^ n)).2 e⟩

theorem proPResidual_le_of_pow_mem_sup [Pf E] {P K : Subgroup E} (c : IsClosed (P : Set E)) (k : IsClosed (K : Set E)) (n : ∀ g ∈ P, ∀ x ∈ K, g * x * g⁻¹ ∈ K)
    (h : ∀ V : Subgroup E, V.Normal → IsOpen (V : Set E) → ∀ t ∈ P, ∃ n, t ^ p ^ n ∈ K ⊔ V) : ProPResidual₃ p P ≤ K := by
  rintro _ ⟨x, m, rfl⟩
  refine mem_of_forall_mem_sup_openNormal k fun V a b => ?_
  have o : IsOpen ((K ⊔ V : Subgroup E) : Set E) := isOpen_mono le_sup_right b
  have : ((K ⊔ V).subgroupOf P).Normal := ⟨fun y u g => by
    obtain ⟨s, hs, v, hv, e⟩ := mem_sup_of_normal_right.1 (mem_subgroupOf.1 u)
    refine mem_subgroupOf.2 (mem_sup_of_normal_right.2 ⟨_, n g g.2 s hs, _, a.conj_mem v hv g, ?_⟩)
    simp [← e]⟩
  obtain ⟨f, g⟩ := finite_and_isPGroup_quotient_subgroupOf c o (h V a b)
  exact mem_sInf.1 m _ ⟨this, o.preimage continuous_subtype_val, IsPGroup.iff_card.1 g⟩

theorem normalizer_le_normalizer_proPResidual [IsTopologicalGroup E] (P : Subgroup E) : normalizer (P : Set E) ≤ normalizer (ProPResidual₃ p P) := normalizer_le_normalizer_of_endomorphism_stable fun r c h _ => map_mem_Op_of_continuous r c h

theorem Op_Op_eq_Op [Pf E] {P : Subgroup E} (c : IsClosed (P : Set E)) : ProPResidual₃ p (ProPResidual₃ p P) = ProPResidual₃ p P := by
  refine le_antisymm (map_subtype_le _) (proPResidual_le_of_pow_mem_sup c (isClosed_proPResidual₃ (isClosed_proPResidual₃ c)) (fun g m x => (mem_normalizer_iff.1 (normalizer_le_normalizer_proPResidual _ (normalizer_le_normalizer_proPResidual _ (le_normalizer m))) x).1) fun V a b t m => ?_)
  obtain ⟨k, u⟩ := exists_pow_pow_mem_of_Op_le (p := p) c (isOpen_mono le_sup_right b) le_sup_left
  obtain ⟨n, w⟩ := exists_pow_pow_mem_of_Op_le (p := p) (isClosed_proPResidual₃ (p := p) c) (isOpen_mono le_sup_right b) le_sup_left
  obtain ⟨s, hs, v, hv, e⟩ := mem_sup_of_normal_right.1 (u t m)
  have : (s ^ p ^ n)⁻¹ * (s * v) ^ p ^ n ∈ V := QuotientGroup.eq.1 (by
    rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.mk_mul_of_mem s hv])
  refine ⟨k + n, ?_⟩
  rw [pow_add, pow_mul, ← e, ← mul_inv_cancel_left (s ^ p ^ n) ((s * v) ^ p ^ n)]
  exact mul_mem (w s hs) (mem_sup_right this)

theorem eq_of_sup_Kn_eq_of_Op_eq_bot [Pf E] {P S : Subgroup E} (c : IsClosed (P : Set E)) (h : ProPResidual₃ p P = ⊥) (l : S ≤ P) (d : IsClosed (S : Set E)) (e : S ⊔ CharacterKernelMod p P = P) : S = P := by
  refine le_antisymm l fun x m => mem_of_forall_mem_sup_openNormal d fun V a b => ?_
  obtain ⟨k, u⟩ := exists_pow_pow_mem_of_Op_le (p := p) c b (h ▸ bot_le)
  obtain ⟨f, g⟩ := finite_and_isPGroup_quotient_subgroupOf c b fun t m => ⟨k, u t m⟩
  have t : (S.subgroupOf P).map (QuotientGroup.mk' (V.subgroupOf P)) = ⊤ := by
    by_contra t
    obtain ⟨φ, v, w⟩ := exists_hom_zmod_le_ker_of_ne_top p _ g _ t
    let ψ := φ.comp (QuotientGroup.mk' (V.subgroupOf P))
    have lc : IsLocallyConstant ψ := isLocallyConstant_of_mul_mem_invariant (M := V.subgroupOf P) (b.preimage continuous_subtype_val) fun y z o =>
      congrArg φ (QuotientGroup.mk_mul_of_mem y o)
    have : P ≤ ψ.ker.map P.subtype := e.ge.trans (sup_le (fun s o => ⟨⟨s, l o⟩, v ⟨_, o, rfl⟩, rfl⟩) (map_mono (iInf_le_of_le ⟨ψ, lc⟩ le_rfl)))
    refine w (eq_top_iff.2 (QuotientGroup.mk_surjective.forall.2 fun y _ => ?_))
    obtain ⟨z, o, i⟩ := this y.2
    obtain rfl : z = y := Subtype.ext i
    exact o
  obtain ⟨s, hs, i⟩ := t.ge (mem_top ((⟨x, m⟩ : P) : P ⧸ V.subgroupOf P))
  exact mem_sup_of_normal_right.2 ⟨s, hs, _, (QuotientGroup.eq.1 i :), mul_inv_cancel_left _ _⟩

theorem map_proPResidual_and_characterKernelMod [Pf E] [Pf E'] {P : Subgroup E} (c : IsClosed (P : Set E)) (r : E →* E') (d : Continuous r) :
    (ProPResidual₃ p P).map r = ProPResidual₃ p (P.map r) ∧ (CharacterKernelMod p P).map r = CharacterKernelMod p (P.map r) := by
  have i : ∀ {K : Subgroup E}, IsClosed (K : Set E) → IsClosed (K.map r : Set E') := fun k => (k.isCompact.image d).isClosed
  refine ⟨le_antisymm ?_ (proPResidual_le_of_pow_mem_sup (i c) (i (isClosed_proPResidual₃ c)) ?_ ?_), le_antisymm ?_ fun x m => mem_of_forall_mem_sup_openNormal (i (isClosed_Kn₂ c p)) fun V a b => Kn_le_of_pow_mem_of_commutator_mem (isOpen_mono le_sup_right b) ?_ m⟩
  · rintro _ ⟨x, m, rfl⟩
    exact map_mem_Op_of_continuous r d (fun y => mem_map_of_mem r) m
  · rintro _ ⟨g, a, rfl⟩ _ ⟨x, b, rfl⟩
    exact ⟨_, (mem_normalizer_iff.1 (normalizer_le_normalizer_proPResidual _ (le_normalizer a)) x).1 b, by simp⟩
  · rintro V a b _ ⟨t, m, rfl⟩
    obtain ⟨k, u⟩ := exists_pow_pow_mem_of_Op_le (p := p) c (V := ((ProPResidual₃ p P).map r ⊔ V).comap r) ((isOpen_mono le_sup_right b).preimage d) (map_le_iff_le_comap.1 le_sup_left)
    exact ⟨k, map_pow r t _ ▸ u t m⟩
  · rintro _ ⟨x, m, rfl⟩
    exact map_mem_characterKernelMod r d (fun y => mem_map_of_mem r) m
  · rintro _ ⟨x, m, rfl⟩
    refine ⟨mem_sup_left ⟨_, (pow_and_commutator_mem_characterKernelMod m).1, map_pow r x p⟩, ?_⟩
    rintro _ ⟨y, u, rfl⟩
    exact mem_sup_left ⟨_, (pow_and_commutator_mem_characterKernelMod m).2 y u, by simp⟩
end

theorem separation_auxiliary_statement_holds : BU := fun _ _ E _ _ _ P c =>
  ⟨fun n => ⟨isClosed_Kn₂ c n, normalizer_le_normalizer_of_endomorphism_stable fun r c h _ => map_mem_characterKernelMod r c h⟩, isClosed_proPResidual₃ c, normalizer_le_normalizer_proPResidual P, Op_Op_eq_Op c,
    fun _ l => ⟨fun _ => map_mem_Op_of_continuous (.id E) continuous_id l, fun _ => map_mem_characterKernelMod (.id E) continuous_id l⟩,
    fun h _ l d e => eq_of_sup_Kn_eq_of_Op_eq_bot c h l d e, fun _ _ _ _ r d => map_proPResidual_and_characterKernelMod c r d⟩

end ProPGrothendieck.ForallProSigmaSurfaceQuotients
