import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.LevelSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension

noncomputable section
namespace ProPGrothendieck.OpenImageReduction
open AbsoluteGrothendieck Subgroup ProPGrothendieck.ProSigmaSurfaceGroups

theorem q0 : Q0 := by
  intro p hp P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π ⟨⟨p2, pP, _⟩, jc, ji, jk⟩
  have cj : ∀ s, ∃ c : Q →* Q, Continuous c ∧ IsConjugationBy₂ j s c := fun s => by
    choose c hc using fun x => show ∃ y, j y = s * j x * s⁻¹ from jk.le (π.normal_ker.conj_mem _ (jk.ge ⟨x, rfl⟩) s)
    refine ⟨.mk' c fun x y => ji (by simp only [map_mul, hc]; group), (jc.isClosedEmbedding ji).continuous_iff.2 ?_, hc⟩
    refine Continuous.congr ?_ fun x => (hc x).symm
    fun_prop
  have n : ((primeSetResidualKernel {p} {1}).map j).Normal := ⟨by
    rintro _ ⟨x, u, rfl⟩ s
    obtain ⟨c, c1, c2⟩ := cj s
    exact ⟨_, klA c c1 (by simp) u, c2 x⟩⟩
  have cl : IsClosed ((primeSetResidualKernel {p} {1}).map j : Set E) := jc.isClosedMap _ (by
    rw [primeSetResidualKernel, coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)
  obtain ⟨G, _, _, _, _, _, m, m1, m2, m3⟩ : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : T2Space G)
      (_ : TotallyDisconnectedSpace G) (m : E →* G), Continuous m ∧ Function.Surjective m ∧ m.ker = (primeSetResidualKernel {p} {1}).map j :=
    ⟨_, _, _, inferInstance, inferInstance, CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ _ cl, QuotientGroup.mk' _, continuous_quot_mk, QuotientGroup.mk'_surjective _, QuotientGroup.ker_mk' _⟩
  have := m2.compactSpace m1
  obtain ⟨ρ, rfl⟩ := exists_comp_eq_of_ker_le m m2 π (by rw [m3, jk]; exact map_le_range _ _)
  let q : Q →* ρ.ker := (m.comp j).codRestrict _ fun x => jk.ge ⟨x, rfl⟩
  have q1 : Continuous q := (m1.comp jc).subtype_mk _
  have q2 : Function.Surjective q := fun ⟨y, h⟩ => by
    obtain ⟨y, rfl⟩ := m2 y
    obtain ⟨x, rfl⟩ := jk.le h
    exact ⟨x, rfl⟩
  have q3 : q.ker = primeSetResidualKernel {p} {1} := SetLike.ext fun x => Subtype.ext_iff.trans
    ((SetLike.ext_iff.1 m3 (j x)).trans (mem_map_iff_mem ji))
  have := q2.compactSpace q1
  have qq := q1.isClosedMap.isQuotientMap q1 q2
  have z : ∀ s c d, IsConjugationBy₂ j s c → IsConjugationBy₂ ρ.ker.subtype (m s) d → ∀ x, q (c x) = d (q x) := fun s c d u v x => Subtype.ext (by
    refine Eq.trans ?_ (v _).symm
    show m (j (c x)) = m s * m (j x) * _
    rw [u, map_mul, map_mul, map_inv])
  have up : ProfiniteSurfaceGroupLocal.Up p ⊤ (q.comp (⊤ : Subgroup Q).subtype) := ⟨q1.comp continuous_subtype_val, q2.comp fun x => ⟨⟨x, trivial⟩, rfl⟩, fun x => by
    have : CompactSpace (⊤ : Subgroup Q) := isCompact_iff_compactSpace.1 isCompact_univ
    refine (SetLike.ext_iff.1 q3 x.1).trans ((map_mem_primeSetResidualKernel_iff (⊤ : Subgroup Q).subtype continuous_subtype_val (fun x => ⟨⟨x, trivial⟩, rfl⟩) x).trans ?_)
    rw [ker_subtype]
    exact ⟨fun h U a b c => mem_sInf.1 h U ⟨a, b, (index_eq_pow_iff_primes_mem_singleton b).1 c, bot_le (a := U)⟩, fun h => mem_sInf.2 fun U u => h U u.1 u.2.1 ((index_eq_pow_iff_primes_mem_singleton u.2.1).2 u.2.2.1)⟩⟩
  have pp := ((ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q ⊤ isOpen_univ).2 _ _ up).1
  have fin : ∀ (H : Type) [Group H] [Finite H] (T : (Q → H) → Prop), (∀ l, l.Prime → l ∣ Nat.card H → l ∈ ({p} : Set ℕ)) →
      ((∀ l, l.Prime → l ∣ Nat.card H → l ∈ P) → ∃! t : Q →* H, IsLocallyConstant t ∧ T t) → ∃! t : ρ.ker →* H, IsLocallyConstant t ∧ T (t ∘ q) := by
    intro H _ _ T h u
    obtain ⟨t, ⟨t1, t2⟩, un⟩ := u fun l a b => (h l a b : l = p) ▸ pP
    obtain ⟨w, rfl⟩ := exists_comp_eq_of_ker_le q q2 t (q3 ▸ primeSetResidualKernel_le_ker_of_card_eq_pow (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun a b => h _ a b) t (t1.isOpen_fiber 1))
    exact ⟨w, ⟨fun S => qq.isOpen_preimage.1 (t1 S), t2⟩, fun v ⟨v1, v2⟩ => (MonoidHom.cancel_right q2).1 (un (v.comp q) ⟨v1.comp_continuous q1, v2⟩)⟩
  refine ⟨ρ.ker, G, _, _, inferInstance, ‹_›, inferInstance, inferInstance, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ρ.ker.subtype, ρ, m,
    ⟨⟨p2, rfl, fun U => (index_eq_pow_iff_primes_mem_singleton U.isOpen).1 (pp _ U.isOpen inferInstance)⟩, continuous_subtype_val, Subtype.val_injective, (range_subtype _).symm⟩, m1, m2, rfl, m3,
    fun g a b sf => ⟨q ∘ a, q ∘ b, ⟨sf.1, by rw [← map_surfaceRel, sf.2.1, map_one], fun H _ _ h α β r =>
      fin H (fun t => t ∘ a = α ∧ t ∘ b = β) h fun h => sf.2.2 H h α β r⟩, fun s u => ?_⟩,
    fun r a fe => ⟨⟨q ∘ a, fe.1, fun H _ _ h α => fin H (fun t => t ∘ a = α) h fun h => fe.2 H h α⟩, fun I χ hl W => ⟨W, le_rfl, fun N ⟨n1, n2, _⟩ => ?_⟩⟩⟩
  · have y : ∀ c d, IsConjugationBy₂ j s c → IsConjugationBy₂ ρ.ker.subtype (m s) d → ∀ l r : ρ.ker →* Multiplicative ℤ_[p],
        om p (d ∘ q ∘ a) (d ∘ q ∘ b) l r = om p (c ∘ a) (c ∘ b) (l.comp q) (r.comp q) := fun c d u v l r => by
      simp only [om, Function.comp_apply, z s c d u v, MonoidHom.comp_apply]
    obtain ⟨c0, -, e0⟩ := cj s
    have e1 : IsConjugationBy₂ ρ.ker.subtype (m s) (MulAut.conjNormal (m s)) := fun _ => rfl
    refine ⟨fun H d v l r cl cr => (y c0 d e0 v l r).trans (H c0 e0 _ _ (cl.comp q1) (cr.comp q1)), fun H c v l r cl cr => ?_⟩
    obtain ⟨l, rfl⟩ := exists_comp_eq_of_ker_le q q2 l (q3 ▸ primeSetResidualKernel_le_ker_padic l cl)
    obtain ⟨r, rfl⟩ := exists_comp_eq_of_ker_le q q2 r (q3 ▸ primeSetResidualKernel_le_ker_padic r cr)
    exact (y c _ v e1 l r).symm.trans (H _ e1 l r (qq.continuous_iff.2 cl) (qq.continuous_iff.2 cr))
  · have D := (dt p P Q ⟨p2, pP, ‹_›⟩ _ ⊤ _ isOpen_univ up).1
    simp only [← comap_comap, map_comap_eq, range_subtype, top_inf_eq] at D
    obtain ⟨C, hC⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one n2 N.one_mem
    obtain ⟨O, o1, o2, w, U, hw, h⟩ := hl _ ((D _).2 ⟨C.toSubgroup, C.isOpen, inferInstance, rfl⟩)
    obtain ⟨B, b1, b2, rfl⟩ := (D _).1 o2
    have b3 : B ≤ N := ((comap_le_comap_of_surjective q2).1 o1).trans hC
    obtain ⟨e, he⟩ := pp B b1 b2
    rw [index_comap_of_surjective _ q2] at hw h
    refine ⟨B, b3, ⟨b3.trans n1, b1, inferInstance, ((Nat.dvd_prime_pow hp.1).1 (he ▸ relIndex_dvd_index_of_normal ..)).imp fun _ => And.right⟩,
      w, ⟨U.toSubgroup.map m, res_open m m1 m2 U.isOpen⟩, hw, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ d ⟨i, v⟩
    obtain ⟨c, -, u⟩ := cj s
    exact (dt_comap_iff q q1 q2 q3 b1 (z s c d u v) _ _).1 (h s hs c ⟨i, u⟩)
end ProPGrothendieck.OpenImageReduction
