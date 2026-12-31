import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.MarkedGroups.ClosedQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.PermutationOfCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MeasureValuedCocycles
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P] {g n : ℕ}
theorem le_J {S : CuspidalExtension.ProPSurfaceGroup p g n P} {x} : x ∈ ⋃₀ CuspGroups₄ S ↔ x = 1 ∨ ∃ i q t, q * S.c i t * q⁻¹ = x := by
  rw [CuspGroups₄, Set.sUnion_insert]; exact or_congr_right ⟨by rintro ⟨_, ⟨i, q, rfl⟩, t, e⟩; exact ⟨i, q, t, e⟩, fun ⟨i, q, t, e⟩ => ⟨_, ⟨i, q, rfl⟩, t, e⟩⟩
theorem le_cl {A : Subgroup P} (c : Multiplicative ℤ_[p] →ₜ* P) (a : ℤ_[p]) (h : IsClosed (A : Set P)) (m : c (ofAdd a) ∈ A) (z : ℤ_[p]) : c (ofAdd (a * z)) ∈ A :=
  PadicInt.denseRange_natCast.induction_on z (h.preimage (f := fun z => c (ofAdd (a * z))) (by fun_prop)) fun k => by rw [← nsmul_eq_mul', ofAdd_nsmul, map_pow]; exact pow_mem m k
theorem le_lev (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P) (h : 2 ≤ 2 * g + n) (N : Subgroup P) [nN : N.Normal] (o : IsOpen (N : Set P)) (v : ∀ i, ∀ d : ℕ, d ≠ 0 → d < 4 → S.c i (ofAdd 1) ^ d ∉ N) :
    ∃ (h k : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p h k N), 2 ≤ h ∧ (∀ b, (T.c b (ofAdd 1)).1 ∈ ⋃₀ CuspGroups₄ S) ∧ ∀ w : N, w.1 ∈ ⋃₀ CuspGroups₄ S → w = 1 ∨ ∃ b v t, v * T.c b t * v⁻¹ = w := by
  obtain ⟨⟨k, i, q, e, c⟩, H⟩ := OrbifoldSurfaceGroup.wt_SH p g _ P S N (by omega) n.succ_pos o
  obtain ⟨⟨G, T, ct, hT⟩, -⟩ := H k i q e c
  choose u w hw using hT
  have z : ∀ b z, ((w b * T.c b (ofAdd (u b * z)) * (w b)⁻¹ : N) : P) = q b * S.c (i b) (ofAdd (p ^ e b * z)) * (q b)⁻¹ := fun b z => PadicInt.denseRange_natCast.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun k => by
    simp only [← nsmul_eq_mul', ofAdd_nsmul, map_pow, ← conj_pow, Subgroup.coe_pow, hw]
  refine ⟨G, k, T, ?_, fun b => le_J.2 (.inr ⟨i b, (w b).1⁻¹ * q b, ofAdd (p ^ e b * ↑(u b)⁻¹), by have := z b ↑(u b)⁻¹; rw [Units.mul_inv] at this; rw [mul_inv_rev, mul_assoc _ (q b), ← mul_assoc, mul_assoc (w b).1⁻¹, ← this]; simp [mul_assoc]⟩), fun x m => (le_J.1 m).imp Subtype.ext fun ⟨j, r, t, a⟩ => ?_⟩
  · have := N.quotient_finite_of_isOpen o
    have := Nat.card_le_card_of_injective (fun x : Fin k × Fin 4 => (i x.1, (q x.1 * S.c (i x.1) (ofAdd 1) ^ x.2.1 : P ⧸ N))) fun ⟨b, s⟩ ⟨b', s'⟩ a => by
      obtain ⟨a, a'⟩ := Prod.ext_iff.1 a
      replace a' := QuotientGroup.eq_iff_div_mem.1 (show ((q b * S.c (i b) (ofAdd 1) ^ s.1 : P) : P ⧸ N) = (q b' * S.c (i b') (ofAdd 1) ^ s'.1 : P) from a')
      obtain rfl := (c.2 (i b') (q b * S.c (i b) (ofAdd 1) ^ s.1)).unique ⟨a, 1, one_mem _, ofAdd 1 ^ s.1, by rw [one_mul, map_pow, show i b = i b' from a]⟩ ⟨rfl, _, a', ofAdd 1 ^ s'.1, by rw [map_pow, mul_assoc, div_mul_cancel]⟩
      rw [← QuotientGroup.eq_iff_div_mem, QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at a'
      have k : ∀ s s' : Fin 4, (S.c (i b) (ofAdd 1) ^ s.1)⁻¹ * S.c (i b) (ofAdd 1) ^ s'.1 ∈ N → s' ≤ s := fun s s' m => not_lt.1 fun l => v _ (s' - s) (by omega) (by omega) (by rwa [← Nat.add_sub_cancel' l.le, pow_add, inv_mul_cancel_left] at m)
      rw [le_antisymm (k _ _ a') (k _ _ (by simpa using inv_mem a'))]
    simp only [Nat.card_prod, Nat.card_fin, ← Subgroup.index_eq_card] at this
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
    have p0 := Nat.pos_of_ne_zero (N.index_ne_zero_of_finite)
    have : (n + 1) * N.index ≤ (m + 3) * N.index := Nat.mul_le_mul_right _ (by omega)
    rw [show 2 * g + (n + 1) - 2 = m + 1 by omega] at ct
    nlinarith
  obtain ⟨b, rfl, y, my, s, rfl⟩ := (c.2 j r).exists
  have a' : x.1 = y * (q b * S.c (i b) (ofAdd t.toAdd) * (q b)⁻¹) * y⁻¹ := by rw [← a, mul_assoc (y * q b), ← map_mul, mul_comm s, map_mul, ofAdd_toAdd]; group
  obtain ⟨d, hd⟩ := (c.1 b _).1 ((nN.mem_comm_iff.trans (by rw [inv_mul_cancel_left])).1 (a' ▸ x.2))
  exact ⟨b, ⟨y, my⟩ * w b, ofAdd (u b * d), Subtype.ext (by rw [a', hd, ← z]; simp [mul_assoc])⟩
theorem aux_lemma_of_hasWeightsZeroOneKilling {E : Type} [Group E] [TopologicalSpace E] {κ : E →* MulAut P} {r} (h : ∀ O : OpenSubgroup P, HasWeightsZeroOneKilling (p := p) κ r O ∅) : HasWeightsZeroOneAlong p (κ ·) r Set.univ := fun O f c => by
  obtain ⟨F, a, b⟩ := IR.exists_extension_of_continuous_additive₂ O.isOpen (f := fun u => (f u).toAdd) c fun u v => by simp
  rw [show (fun u : O => (f u).toAdd) = fun u : O => F u from (funext b).symm]
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : O → P)) (h O F a (by simp)))
  rintro _ ⟨ψ, ⟨-, m, l, o, w⟩, rfl⟩
  exact ⟨o.1.comp continuous_subtype_val, fun u v => o.2.2 _ u.2 _ v.2, m, l, w.mono fun e q _ u v k => (congrArg ψ k).trans (q u)⟩
omit hp in
theorem le_of (_ : SecondStepRelation) : DeepClosedLevels := by
  intro p hp P E _ _ _ _ _ _ j κ r ⟨p2, hP, cj, ij, cr, oR, rj, jk, _, _⟩ g n S kr mn kp wl O
  have em := cj.isClosedEmbedding ij
  have cκ : ∀ e, Continuous (κ e) := fun e => em.isInducing.continuous_iff.2 ((show Continuous fun q => e * j q * e⁻¹ by fun_prop).congr fun q => (jk e q).symm)
  obtain ⟨V, oV, eV⟩ := em.isInducing.isOpen_iff.1 (O.isOpen.sdiff (Set.finite_range fun x : _ × Fin 3 => S.c x.1 (ofAdd 1) ^ (x.2.1 + 1)).isClosed)
  obtain ⟨W, lW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oV (map_one j ▸ eV.ge ⟨one_mem O, fun ⟨x, e⟩ => Nat.cast_ne_zero.2 x.2.1.succ_ne_zero
    (congrArg toAdd (((CuspidalExtension.unitriangular_CU_holds p g _ P S (by have := mn.1; omega)).2.2 x.1).1 ((OrbifoldSurfaceGroup.sh_nat _ _).trans (e.trans (map_one _).symm))) : ((_ : ℕ) : ℤ_[p]) = 0)⟩)
  let N := W.toSubgroup.comap j
  have oN : IsOpen (N : Set P) := W.isOpen.preimage cj
  have nv : ∀ i, ∀ d : ℕ, d ≠ 0 → d < 4 → S.c i (ofAdd 1) ^ d ∉ N := fun i d a b m => (eV.le (lW m)).2 ⟨(i, ⟨d - 1, by omega⟩), by simp only [Nat.sub_one_add_one a]⟩
  have kN : ∀ e, ∀ x ∈ N, κ e x ∈ N := fun e x m => show j _ ∈ W.toSubgroup from jk e x ▸ W.isNormal'.conj_mem _ m e
  obtain ⟨h, k, T, h2, t1, t2⟩ := le_lev S mn.1 N oN nv
  let K := (Subgroup.closure (⋃₀ CuspGroups₄ S ∩ N)).topologicalClosure
  have mK : ∀ {A : Subgroup P}, IsClosed (A : Set P) → ⋃₀ CuspGroups₄ S ∩ N ⊆ A → K ≤ A := fun c l => Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 l) c
  have cK : IsClosed (K : Set P) := Subgroup.isClosed_topologicalClosure _
  have iK : ⋃₀ CuspGroups₄ S ∩ N ⊆ K := Subgroup.subset_closure.trans (Subgroup.le_topologicalClosure _)
  have KN : K ≤ N := mK (N.isClosed_of_isOpen oN) Set.inter_subset_right
  have : (K.map j).Normal := ⟨by rintro _ ⟨x, m, rfl⟩ e; exact ⟨_, mK (A := K.comap (κ e).toMonoidHom) (cK.preimage (cκ e)) (fun y o => iK ⟨kp e y o.1, kN e y o.2⟩) m, jk e x⟩⟩
  have := SO.V.profinite_quo (K.map j) (em.isClosedMap _ cK)
  obtain ⟨f, hf⟩ : ∃ f, f = QuotientGroup.mk' (K.map j) := ⟨_, rfl⟩
  have oq : IsOpenQuotientMap f := hf ▸ QuotientGroup.isOpenQuotientMap_mk
  have fk : ∀ x, f (j x) = 1 ↔ x ∈ K := fun x => hf ▸ (QuotientGroup.eq_one_iff _).trans (Subgroup.mem_map_iff_mem ij)
  obtain ⟨r', hr⟩ : ∃ r' : _ →* _, ∀ e, r' (f e) = r e := ⟨QuotientGroup.lift (K.map j) r (by rintro _ ⟨x, -, rfl⟩; exact DFunLike.congr_fun rj x), fun _ => by rw [hf]; rfl⟩
  have ev : ∀ {A : (E ⧸ K.map j) → Prop}, (∀ᶠ e in 𝓝 1, A (f e)) → ∀ᶠ e in 𝓝 1, A e := fun o => by rwa [← map_one f, ← oq.map_nhds_eq]
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen oN).isCompact
  have : Pf N := {}
  let Q := ((f.comp j).comp N.subtype).range
  have cφ : Continuous ((f.comp j).comp N.subtype) := (oq.continuous.comp cj).comp continuous_subtype_val
  have : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_range cφ)
  have : Pf Q := {}
  have : Q.Normal := ⟨by rintro _ ⟨x, rfl⟩; exact oq.surjective.forall.2 fun e => ⟨⟨_, kN e x x.2⟩, by simp [jk]⟩⟩
  let φ : N →ₜ* Q := ⟨MonoidHom.rangeRestrict _, cφ.subtype_mk _⟩
  have φs : Surjective φ := MonoidHom.rangeRestrict_surjective _
  have φk : ∀ x, φ x = 1 ↔ x.1 ∈ K := fun x => Subtype.ext_iff.trans (fk x)
  have mK' : ∀ {A : Subgroup N}, IsClosed (A : Set N) → (∀ x : N, x.1 ∈ ⋃₀ CuspGroups₄ S → x ∈ A) → φ.toMonoidHom.ker ≤ A := fun {A} c l x m => (Subgroup.mem_map_iff_mem N.subtype_injective).1
    (mK (A := A.map N.subtype) ((N.isClosed_of_isOpen oN).isClosedEmbedding_subtypeVal.isClosedMap _ c) (fun y o => ⟨⟨y, o.2⟩, l _ o.1, rfl⟩) ((φk x).1 m))
  have pr : ∀ {P D : Type} [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D] [T2Space D] {g n} (S : CuspidalExtension.ProPSurfaceGroup p g n P) (φ : P →ₜ* D) (a : Fin n → ℤ_[p]), (∀ i, φ (S.c i (ofAdd (a i))) = 1) → Surjective φ →
      (∀ A : Subgroup P, IsClosed (A : Set P) → (∀ i q z, q * S.c i (ofAdd (a i * z)) * q⁻¹ ∈ A) → φ.toMonoidHom.ker ≤ A) → OrbifoldSurfaceGroup.IsCuspPowerQuotient S φ a := fun S φ a u s l => ⟨s, subset_antisymm
    (l (Subgroup.normalClosure (Set.range fun i => S.c i (ofAdd (a i)))).topologicalClosure isClosed_closure fun i q z => (Subgroup.is_normal_topologicalClosure _).conj_mem _ (le_cl _ _ isClosed_closure (subset_closure (Subgroup.subset_normalClosure (Set.mem_range_self i))) z) q)
    (closure_minimal (Subgroup.normalClosure_le_normal (N := φ.toMonoidHom.ker) (Set.range_subset_iff.2 u)) (isClosed_singleton.preimage φ.continuous))⟩
  have t3 := fun b => (φk _).2 (iK ⟨t1 b, (T.c b (ofAdd 1)).2⟩)
  obtain ⟨T', -⟩ := OrbifoldSurfaceGroup.orbifoldQuotientLemma1_holds p h k N Q T φ 1 0 .ofIsEmpty (pr T φ 1 t3 φs fun A c l => mK' c fun x m => (t2 x m).elim (· ▸ one_mem _) fun ⟨b, v, t, e⟩ => by simpa [e] using l b v t.toAdd) (·.elim0) fun b _ => t3 b
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := ⟨Q, h, T'.a, T'.b, p2, T'.pro, h2, by simpa [CuspidalExtension.rel, rel] using T'.one, fun D _ _ o x y e => by simpa [funext_iff] using T'.univ D o x y Fin.elim0 (by simpa [CuspidalExtension.rel, rel] using e)⟩
  have kφ : ∀ e (x : N), φ ⟨_, kN e x x.2⟩ = MulAut.conjNormal (f e) (φ x) := fun e x => Subtype.ext (show f (j (κ e x)) = f e * f (j x) * (f e)⁻¹ by simp [jk])
  have W1 : ∀ O' : OpenSubgroup Q, HasWeightsZeroOneKilling MulAut.conjNormal r' O'.toSubgroup ∅ := fun O' F hF _ => by
    let O₁ : OpenSubgroup P := ⟨(O'.toSubgroup.comap φ.toMonoidHom).map N.subtype, oN.isOpenMap_subtype_val _ (O'.isOpen.preimage φ.continuous)⟩
    have m1 : ∀ x : N, x.1 ∈ O₁ ↔ φ x ∈ O' := fun x => Subgroup.mem_map_iff_mem N.subtype_injective
    have l1 : O₁.toSubgroup ≤ N := Subgroup.map_subtype_le _
    have F1 : F 1 = 0 := by simpa using hF.2.2 1 (one_mem _) 1 (one_mem _)
    obtain ⟨G, a, b⟩ := IR.exists_extension_of_continuous_additive₂ O₁.isOpen (f := fun u => F (φ ⟨u, l1 u.2⟩)) (hF.1.comp (φ.continuous.comp (continuous_subtype_val.subtype_mk _))) fun u v => (congrArg F (map_mul φ ⟨u, _⟩ ⟨v, _⟩)).trans (hF.2.2 _ ((m1 _).1 u.2) _ ((m1 _).1 v.2))
    choose s hs using φs
    rw [show F = LinearMap.funLeft ℂ_[p] ℂ_[p] (fun y => (s y).1) G from funext fun y => (em' (y ∈ O')).elim (fun o => (hF.2.1 y o).trans (a.2.1 _ (mt (m1 _).1 ((hs y).symm ▸ o))).symm) fun o => ((b ⟨_, (m1 _).2 ((hs y).symm ▸ o)⟩).trans (congrArg F (hs y))).symm]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span _ (wl O₁ G a fun x m => (em' (x ∈ O₁)).elim (a.2.1 x) fun o => (b ⟨x, o⟩).trans (by rw [(φk _).2 (iK ⟨m, l1 o⟩), F1])))
    rintro _ ⟨ψ, ⟨z, m, l, o, w⟩, rfl⟩
    have o1 : ψ 1 = 0 := z 1 (le_J.2 (.inl rfl))
    have zk := mK (A := ⟨⟨⟨{x | x ∈ O₁ ∧ ψ x = 0}, fun u v => ⟨mul_mem u.1 v.1, by rw [o.2.2 _ u.1 _ v.1, u.2, v.2, add_zero]⟩⟩, one_mem _, o1⟩, fun u => ⟨inv_mem u.1, by simpa [u.2, o1] using (o.2.2 _ (inv_mem u.1) _ u.1).symm⟩⟩)
      (O₁.isClosed.inter (isClosed_eq o.1 continuous_const)) fun x u => ⟨(m1 ⟨x, u.2⟩).2 ((φk ⟨x, u.2⟩).2 (iK u) ▸ one_mem _), z x u.1⟩
    have d : ∀ x : N, ψ (s (φ x)) = ψ x := fun x => (em' (φ x ∈ O')).elim (fun u => (o.2.1 _ (mt (m1 _).1 ((hs _).symm ▸ u))).trans (o.2.1 _ (mt (m1 _).1 u)).symm) fun u => by
      have := zk ((φk (x⁻¹ * s (φ x))).1 (by rw [map_mul, map_inv, hs, inv_mul_cancel]))
      simpa using (o.2.2 _ ((m1 _).2 u) _ this.1).trans (congrArg _ this.2)
    have su : Surjective φ := fun y => ⟨_, hs y⟩
    exact ⟨by simp, m, l, ⟨(φ.continuous.isClosedMap.isQuotientMap φ.continuous su).continuous_iff.2 ((o.1.comp continuous_subtype_val).congr fun x => (d x).symm), fun y u => o.2.1 _ (mt (m1 _).1 ((hs y).symm ▸ u)),
      su.forall.2 fun x u => su.forall.2 fun y v => by simp only [LinearMap.funLeft_apply, ← map_mul, d]; exact o.2.2 _ ((m1 _).2 u) _ ((m1 _).2 v)⟩, ev (w.mono fun e q => su.forall.2 fun x => by simp only [LinearMap.funLeft_apply, ← kφ, d, hr]; exact q x)⟩
  have rk : ∀ e, r' (f e) = 1 → ∃ x, j x = e := fun e o => kr.le ((hr e).symm.trans o)
  choose ε hε using fun i => OrbifoldSurfaceGroup.sh_exp (S.c i) N oN 1
  simp only [one_mul, inv_one, mul_one] at hε
  refine ⟨Y, (E ⧸ K.map j), _, _, ‹_›, Q.subtype, MulAut.conjNormal, r', f, ⟨p2, fun U o _ => T'.pro ⟨U, o⟩, continuous_subtype_val, Subtype.val_injective, oq.continuous_comp_iff.1 (cr.congr fun e => (hr e).symm),
    by convert oR using 1; exact Set.ext fun σ => oq.surjective.exists.trans (by simp [hr]), MonoidHom.ext (φs.forall.2 fun x => (hr _).trans (DFunLike.congr_fun rj x.1)), fun _ _ => rfl,
    ev (mem_of_superset (W.isOpen.mem_nhds (one_mem _)) fun e m o => (rk e o).elim fun x q => ⟨φ ⟨x, show j x ∈ _ from q ▸ m⟩, congrArg f q⟩), oq.surjective.forall.2 fun e o => ?_⟩,
    ⟨kr, mn, oq.continuous, MonoidHom.ext hr, ⟨(f.comp j).codRestrict _ fun x => (hr _).trans (DFunLike.congr_fun rj x), (oq.continuous.comp cj).subtype_mk _⟩, fun i => p ^ ε i,
      pr S _ _ (fun i => Subtype.ext ((fk _).2 (iK ⟨le_J.2 (.inr ⟨i, 1, _, by simp; rfl⟩), (hε i _).2 dvd_rfl⟩))) (Subtype.forall.2 (oq.surjective.forall.2 fun e o => (rk e o).imp fun x q => Subtype.ext (congrArg f q)))
        fun A c l x m => mK c (fun y o => (le_J.1 o.1).elim (· ▸ one_mem A) fun ⟨i, q, t, e⟩ => ?_) ((fk x).1 (congrArg Subtype.val m)), fun _ => rfl, fun i => pow_ne_zero _ (NeZero.ne _)⟩,
    ?_, fun i o => nv i 1 one_ne_zero (by omega) (by rw [pow_one]; exact KN ((fk _).1 o)), W1 ⊤, aux_lemma_of_hasWeightsZeroOneKilling W1, ev (mn.2.mono fun e H => (h2_action_iff_forall_om_comp_eq_mul ..).2 ?_)⟩
  · obtain ⟨x, rfl⟩ := rk e o
    obtain ⟨a, q⟩ := S.pro ⟨N, oN⟩
    exact ⟨a, φ ⟨x ^ p ^ a, q ▸ N.pow_index_mem x⟩, (map_pow (f.comp j) x (p ^ a) :)⟩
  · obtain ⟨z, hz⟩ := (hε i t.toAdd).1 (by simpa [← e, mul_assoc] using (inferInstance : N.Normal).conj_mem' _ o.2 q)
    exact e ▸ (ofAdd_toAdd t ▸ hz ▸ l i q z :)
  · rintro x ⟨⟨_, y, rfl⟩, q⟩
    have : x ∈ N := by simpa using mul_mem y.2 (KN ((fk (y.1⁻¹ * x)).1 (by rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_one]; exact q)))
    exact (eV.le (lW this)).1
  let σ : N →ₜ* N := ⟨((κ e).toMonoidHom.comp N.subtype).codRestrict _ fun v => kN e v v.2, ((cκ e).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨_, _, U, w1, w2, w⟩ := IR.exists_marked_surface_group_multiplier hP N oN (κ e) (cκ e) σ (fun _ => rfl) _ (x := fun i => S.c i (ofAdd 1)) ⟨n.succ_pos, by have := mn.1; omega, S.one, S.univ⟩ fun i => (isConj_iff.1 (H i)).imp fun q o => ⟨_, ⟨(S.c i).toMonoidHom, (S.c i).continuous, rfl, rfl⟩, o.symm⟩
  rw [show MarkedSurfaceGroups.In (fun i => S.c i (ofAdd 1)) = CuspGroups₄ S from congrArg _ (Set.ext fun A => exists₂_congr fun i q => iff_of_eq (congrArg _ (Set.ext fun w => CuspedSurfaceGroupWeights.CuspDistribution.kap_range p ((MulAut.conj q).toMonoidHom.comp (S.c i).toMonoidHom) ((continuous_mulAut_conj₅ q).comp (S.c i).continuous) w)))] at w1 w2
  refine hr e ▸ IR.om_comp_eq_mul_closed_quotient U Y φ.toMonoidHom φ.continuous φs (J := Subtype.val ⁻¹' ⋃₀ CuspGroups₄ S) (le_antisymm (le_sInf fun A o => mK' (A.isClosed_of_isOpen o.2.1) o.2.2.2) fun x m => by_contra fun o => ?_) w1 w2 σ.toMonoidHom σ.continuous _ (kφ e) _ w
  obtain ⟨A, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := φ x)) (Ne.symm o)
  refine l (Subgroup.mem_sInf.1 m (A.toSubgroup.comap φ.toMonoidHom) ⟨inferInstance, A.isOpen.preimage φ.continuous, fun q a b => ?_, fun y u => show φ y ∈ A.toSubgroup from (φk y).2 (iK ⟨u, y.2⟩) ▸ one_mem _⟩) rfl
  obtain ⟨c, d⟩ := T.pro ⟨A.toSubgroup.comap φ.toMonoidHom, A.isOpen.preimage φ.continuous⟩
  exact (Nat.prime_dvd_prime_iff_eq a hp.1).1 (a.dvd_of_dvd_pow (d ▸ b))
end ProPGrothendieck.MotivicMarkedExtensions.W
