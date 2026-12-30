import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup
open ProPGrothendieck.CurveTowers.A.P (Su cu isFreeProPOn_of_surfaceGroup_with_cusp exists_hom_cusp_eq_ite exists_equiv_fin_sum_zero_one)
open ProPGrothendieck.CurveTowers.T.K (Kx)
open scoped commutatorElement
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P]
theorem padicHom_mem_closed_subgroup_of_dvd (c : Multiplicative ℤ_[p] →ₜ* P) (K : Subgroup P) (k : IsClosed (K : Set P)) {s t : ℤ_[p]} (h : c (ofAdd s) ∈ K) (d : s ∣ t) : c (ofAdd t) ∈ K := by
  obtain ⟨w, rfl⟩ := d
  exact padicHom_mem_of_isClosed_of_one_mem (c.comp (padicScalingHom s)) K k (show c (ofAdd (s * 1)) ∈ K by rwa [mul_one]) w
theorem Kx_subgroupOf_le {I : Type} {U : OpenSubgroup P} (x : I → U.toSubgroup) (n : I → ℕ) (R : Subgroup U.toSubgroup) [R.Normal] (k : IsClosed (R : Set U.toSubgroup)) (h : ∀ i, x i ^ n i ∈ R) :
    (Kx x n).subgroupOf U.toSubgroup ≤ R := fun _ m => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (Subgroup.topologicalClosure_minimal (t := R.map U.toSubgroup.subtype) _
  (Subgroup.map_mono (Subgroup.normalClosure_le_normal (by rintro _ ⟨i, rfl⟩; exact h i))) (U.isClosed.isClosedMap_subtype_val _ k) m)
theorem exists_Fe_openSubgroup_rank_eq {γ m : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p (γ + 2) (m + 3) P) (W : OpenSubgroup P) : ∃ (k : ℕ) (y : Fin (k + 2) → W.toSubgroup), A.IsFreeProPOn₂ p y ∧ k ≠ 0 ∧ k + 1 = W.toSubgroup.index * (2 * γ + m + 5) := by
  obtain ⟨⟨k, i, q, e, hc⟩, H⟩ := wt_SH p _ _ P T W.toSubgroup (by omega) (by omega) W.isOpen
  obtain ⟨⟨h, T', hh, -⟩, -⟩ := H k i q e hc
  obtain ⟨b, -⟩ := hc.2 0 1
  obtain ⟨k, rfl⟩ : ∃ x, k = x + 1 := ⟨k - 1, by have := b.2; omega⟩
  obtain ⟨f, hf⟩ := T.pro W
  rw [show 2 * (γ + 2) + (m + 3) - 2 = 2 * γ + m + 5 by omega] at hh
  have := Nat.le_mul_of_pos_left (2 * γ + m + 5) (hf ▸ pow_pos hp.out.pos f : 0 < W.toSubgroup.index)
  exact ⟨2 * h + k - 2, _, isFreeProPOn_of_surfaceGroup_with_cusp T' (Fintype.equivOfCardEq (by simp; omega)), by omega, by omega⟩
theorem not_commutator_le_topologicalClosure_closure {γ m : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p (γ + 2) m P) (C : Set P) (h : ∀ d ∈ C, ∃ b v s, d = v * T.c b (ofAdd s) * v⁻¹) : ¬ commutator P ≤ (Subgroup.closure C).topologicalClosure := fun o => by
  obtain ⟨G, _, _, _, ψ, nv, s, k⟩ := exists_notVirtuallyCommutative_quotient_killing_cusps T
  obtain ⟨x, -, y, -, c⟩ := nv ⊤
  obtain ⟨x, rfl⟩ := s x
  obtain ⟨y, rfl⟩ := s y
  have le : C ⊆ ψ.toMonoidHom.ker := fun d o => by
    obtain ⟨b, v, s, rfl⟩ := h d o
    exact show ψ _ = 1 by simp [k]
  exact c (commutatorElement_eq_one_iff_commute.1 ((map_commutatorElement ψ x y).symm.trans (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 le) (isClosed_singleton.preimage ψ.continuous)
    (o (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))))))
theorem exists_open_subgroup_marks_ramify {ν a : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p 1 (ν + 1) P) (s : P →* Multiplicative ℤ_[p]) (cs : Continuous s) (sc : ∀ b t, s (T.c b (ofAdd t)) = 1) {y : P} (sy : s y = ofAdd 1) {𝓜 : Finset (Fin ν)} (ne : 𝓜.Nonempty) (a0 : a ≠ 0) :
    ∃ R : Subgroup P, R.Normal ∧ IsOpen (R : Set P) ∧ y ∈ R ∧ T.c 0 (ofAdd 1) ∉ R ∧ ∀ (i : Fin ν) t, T.c i.succ (ofAdd t) ∈ R ↔ (p : ℤ_[p]) ^ (if i ∈ 𝓜 then a else 0) ∣ t := by
  choose γ hγ using fun i : Fin ν => exists_hom_cusp_eq_ite T i.succ 0
  let f : Fin ν → P →* Multiplicative ℤ_[p] := fun i => (γ i).toMonoidHom / (padicScalingHom (γ i y).toAdd).toMonoidHom.comp s
  have f0 : ∀ i g, f i g = γ i g / ofAdd ((γ i y).toAdd * (s g).toAdd) := fun _ _ => rfl
  have f1 : ∀ i (j : Fin ν) t, f i (T.c j.succ (ofAdd t)) = if j = i then ofAdd t else 1 := fun i j t => by simp [f0, sc, hγ]
  let R : Subgroup P := ⟨⟨⟨⋂ i ∈ 𝓜, {g | (p : ℤ_[p]) ^ a ∣ (f i g).toAdd}, fun h k => by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, map_mul, toAdd_mul] at *
    exact fun i m => (h i m).add (k i m)⟩, by simp⟩, fun h => by simpa using h⟩
  have hR : ∀ g, g ∈ R ↔ ∀ i ∈ 𝓜, (p : ℤ_[p]) ^ a ∣ (f i g).toAdd := fun g => Set.mem_iInter₂
  refine ⟨R, ⟨fun g m k => by simpa [hR] using m⟩, isOpen_biInter_finset fun i _ => ?_, by simp [hR, f0, sy], fun m => ?_, fun i t => ?_⟩
  · convert (to_op (pow_ne_zero a (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℤ_[p]) ≠ 0))).isClosed.isOpen_compl.preimage (continuous_toAdd.comp ((γ i).continuous.div' ((padicScalingHom (γ i y).toAdd).continuous.comp cs))) using 1
    exact Set.ext fun x => not_not.symm
  · obtain ⟨i, o⟩ := ne
    have k := map_rel_eq_prod_of_commGroup (f i) T.a T.b fun j => T.c j (ofAdd 1)
    rw [T.one, map_one, Fin.prod_univ_succ] at k
    have := (hR _).1 m i o
    rw [eq_inv_of_mul_eq_one_left k.symm] at this
    exact PadicInt.prime_p.not_dvd_one ((dvd_pow_self _ a0).trans (by simpa [f1] using this))
  · rw [hR]
    refine ⟨fun h => ?_, fun h j o => ?_⟩
    · split_ifs with o
      · simpa [f1] using h i o
      · simp
    · rw [f1]
      split_ifs with k
      · simpa [k, o] using h
      · simp
theorem auxiliary_group_statement_of (bs : GenusOneAuxiliaryLemma) (_ : A.P.ClassesWithTwoPoles) : GenusOneLayerStatement := by
  intro p hp Y r S l I H ra ⟨nH, bH, hU⟩
  classical
  have : Pf Y.Q := {}
  have := profinite_of_isOpen_subgroup_torsion l.U.toSubgroup l.U.isOpen
  have fe : A.IsFreeProPOn₂ p l.x := bs p Y r S l
  obtain ⟨c1, c2, c3, c4, -, c6, c7⟩ := l.cl
  obtain ⟨x1, x2, ne, a0, -⟩ := l.cs
  choose d d1 d2 using c7
  obtain ⟨T, hT⟩ := exists_Sf_genus_one_of_unramified S l.U.toSubgroup l.U.isOpen l.G (fun i q => by have := (d i q).2; rwa [d1] at this) x2
  choose u v hT using hT
  have key : ∀ b t, (l.G b).2 * S.c (l.G b).1 (ofAdd t) * (l.G b).2⁻¹ = (v b * T.c b (ofAdd (u b * t)) * (v b)⁻¹ : l.U.toSubgroup) := fun b =>
    map_apply_ofAdd_eq_conj_of_one (S.c _) (ContinuousMonoidHom.comp ⟨l.U.toSubgroup.subtype, continuous_subtype_val⟩ (T.c b)) (MulAut.conj (l.G b).2).toMonoidHom (show Continuous fun y => (l.G b).2 * y * (l.G b).2⁻¹ by fun_prop) (u b) (v b) (hT b).symm
  have hx : ∀ (m : Fin l.ν) (n : ℕ), l.x m.succ.succ ^ n = v m.succ * T.c m.succ (ofAdd (u m.succ * n)) * (v m.succ)⁻¹ := fun m n => Subtype.ext (by
    rw [← key, sh_nat, Subgroup.coe_pow, x1, cu, conj_pow])
  have kl : ∀ f : l.U.toSubgroup →* Multiplicative ℤ_[p], Continuous f → (∀ i q, f (d i q) = 1) → ∀ b t, f (T.c b (ofAdd t)) = 1 := fun f c k b t =>
    padicHom_mem_closed_subgroup_of_dvd (T.c b) f.ker (isClosed_singleton.preimage c) (s := u b) (by simpa [show d _ _ = _ from Subtype.ext ((d1 _ _).trans (hT b).symm)] using k (l.G b).1 (l.G b).2) (u b).isUnit.dvd
  have kτ := kl _ c1 fun i q => (d2 i q).1
  obtain ⟨e, he⟩ : ∃ e : Fin l.ν → ℕ, ∀ i, (if i ∈ l.𝓜 then l.a else 0) = e i := ⟨_, fun _ => rfl⟩
  have e1 : ∀ i, (if i ∈ l.𝓜 then p ^ l.a else 1) = p ^ e i := fun i => by rw [← he]; split_ifs <;> simp
  have kx : ∀ (k) (R : Subgroup l.U.toSubgroup) [R.Normal], IsClosed (R : Set l.U.toSubgroup) → l.x 1 ^ k ∈ R → (∀ i : Fin l.ν, l.x i.succ.succ ^ p ^ e i ∈ R) → (l.CuspPowerSubgroup k l.a).subgroupOf _ ≤ R := fun k R _ c a b =>
    Kx_subgroupOf_le _ _ R c (Fin.cases (by simp) (Fin.cases a fun i => by simpa [e1] using b i))
  obtain ⟨D, _, _, _, φ, φs, φk⟩ := exists_profinite_quotient_ker_eq (Subgroup.normalClosure (Set.range fun i => T.c i (ofAdd (Fin.cons (α := fun _ => ℤ_[p]) 0 (fun i => p ^ e i) i)))).topologicalClosure
    (Subgroup.is_normal_topologicalClosure _) (Subgroup.isClosed_topologicalClosure _)
  have pr : OrbifoldSurfaceGroup.IsCuspPowerQuotient T φ (Fin.cons 0 fun i => p ^ e i) := ⟨φs, by rw [φk]; rfl⟩
  have kK : φ.toMonoidHom.ker = l.K.subgroupOf _ := le_antisymm (by
    have n : (l.K.subgroupOf l.U.toSubgroup).Normal := normal_subgroupOf_closure_powers _ _
    have c : IsClosed (l.K.subgroupOf l.U.toSubgroup : Set l.U.toSubgroup) := (lt_cl _ _).preimage continuous_subtype_val
    rw [φk]
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 (Fin.cases (by simp) fun i => ?_))) c
    refine padicHom_mem_closed_subgroup_of_dvd _ _ c (s := (u i.succ).1 * ((p ^ e i : ℕ) : ℤ_[p])) ?_ (by simp)
    have : l.x i.succ.succ ^ p ^ e i ∈ l.K.subgroupOf l.U.toSubgroup := Subgroup.le_topologicalClosure _ ⟨_, Subgroup.subset_normalClosure ⟨i.succ.succ, by simp [e1]⟩, rfl⟩
    simpa [hx, mul_assoc] using n.conj_mem' _ this (v i.succ)) (kx 0 _ (isClosed_singleton.preimage φ.continuous) (by simp) fun i => by
      have := to_one _ _ (to_kill pr i.succ) (t := (u i.succ).1 * ((p ^ e i : ℕ) : ℤ_[p])) (by simp)
      change φ _ = 1
      rw [hx, map_mul, map_mul, this]; simp)
  obtain ⟨t, t1, t2⟩ := exists_locallyConstant_character_toZMod l.τ c1
  have t3 : ∀ g, l.τ g = 1 → t g = 1 := fun g o => toAdd.injective (by simp [t2, o])
  obtain ⟨R, nR, oR, r1, r2, r3⟩ := exists_open_subgroup_marks_ramify T l.s c2 (kl _ c2 fun i q => (d2 i q).2) c6 ne a0
  simp only [he] at r3
  let O₁ := H.toSubgroup.subgroupOf l.U.toSubgroup ⊓ (t.ker ⊓ R)
  have o0 : IsOpen ((t.ker ⊓ R : Subgroup _) : Set l.U.toSubgroup) := (t1.isOpen_fiber 1).inter oR
  have o1 : IsOpen (O₁ : Set l.U.toSubgroup) := (H.isOpen.preimage continuous_subtype_val).inter o0
  have := O₁.quotient_finite_of_isOpen o1
  have : O₁.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨j, hj⟩ := fe.1 ⟨O₁.normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (O₁.normalCore_isClosed (O₁.isClosed_of_isOpen o1))⟩
  have pj : ∀ g, g ^ p ^ j ∈ O₁ := fun g => O₁.normalCore_le (hj ▸ O₁.normalCore.pow_index_mem g)
  obtain ⟨m₀, hm⟩ := ne
  obtain ⟨W, _, ρ, B, w, w1, w2, w3, w4, w5⟩ := exists_Fe_extending_pair fe Y.odd m₀ j
  let O₀ := O₁ ⊓ B.comap ρ
  have o2 : IsOpen (O₀ : Set l.U.toSubgroup) := o1.inter (w1 B)
  have n1 : l.N.subgroupOf _ ≤ l.τ.ker ⊓ R ⊓ ρ.ker := kx _ _ (((isClosed_singleton.preimage c1).inter (R.isClosed_of_isOpen oR)).inter (w1.isClosed_fiber 1)) (pow_mem (show _ ∈ l.τ.ker ⊓ R ⊓ ρ.ker from ⟨⟨c4, r1⟩, w2⟩) _) fun i => by
    refine ⟨⟨by simp [hx, kτ], by rw [hx]; exact nR.conj_mem _ ((r3 _ _).2 (by simp)) _⟩, show ρ _ = 1 from ?_⟩
    rw [map_pow]
    by_cases k : i = m₀
    · obtain ⟨c, hc⟩ := dvd_pow_self p (show e i ≠ 0 by rwa [← he, k, if_pos hm])
      rw [hc, pow_mul, (w3 i).1, one_pow]
    · rw [(w3 i).2 k, one_pow]
  have n2 : l.N.subgroupOf _ ≤ O₀ := fun g m => ⟨⟨nH m, t3 g (n1 m).1.1, (n1 m).1.2⟩, Subgroup.ker_le_comap _ _ (n1 m).2⟩
  have kn : φ.toMonoidHom.ker ≤ l.N.subgroupOf _ := kK ▸ fun g m => Kx_le_of_dvd l.x (Fin.cases dvd_rfl (Fin.cases (dvd_zero _) fun _ => dvd_rfl)) m
  have om := φ.toMonoidHom.isOpenMap_of_sigmaCompact φs φ.continuous
  let O' := O₀.map φ.toMonoidHom
  have cm : O'.comap φ.toMonoidHom = O₀ := Subgroup.comap_map_eq_self (kn.trans n2)
  have o3 : IsOpen (O' : Set D) := om _ o2
  have := profinite_of_isOpen_subgroup_torsion O' o3
  obtain ⟨γ, m, T', ⟨κ, k1, k2⟩, k3⟩ := exists_openSubgroup_marks_totally_ramified Y.odd pr O' o3 (fun i g s k => (r3 i s).1 (by simpa [mul_assoc] using nR.conj_mem' _ (cm.le k).1.2.2 g)) t
    (fun c => ⟨l.x 0 ^ c.toAdd.val, toAdd.injective (by simp [t2, c3])⟩) (fun g k => (cm.le k).1.2.1) (fun s => t3 _ (kτ 0 s.toAdd)) fun k => r2 (cm.le k).1.2.2
  have ct : (2 * γ + m + 5) * p ^ l.a = l.GenusOneAuxiliaryNumber * O'.index := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_pow l.a p hp.out.pos)
    have : ∑ i, (κ i * p ^ l.a + if i ∈ l.𝓜 then n * O'.index else 0) = ∑ _i : Fin l.ν, p ^ l.a * O'.index := Finset.sum_congr rfl fun i _ => by
      have := k1 i
      rw [← he] at this
      split_ifs at this ⊢
      · rw [this, hn]; ring
      · rw [← this]; ring
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    rw [Lw.GenusOneAuxiliaryNumber, hn] at *
    rw [Nat.add_sub_cancel]
    zify at this k2 ⊢
    linear_combination (n + 1) * k2 - this
  let O : OpenSubgroup Y.Q := ⟨O₀.map l.U.toSubgroup.subtype, l.U.isOpen.isOpenMap_subtype_val _ o2⟩
  have oU : O.toSubgroup ≤ l.U.toSubgroup := Subgroup.map_subtype_le _
  have so : O.toSubgroup.subgroupOf l.U.toSubgroup = O₀ := Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _
  let q : O.toSubgroup →* O' := (φ.toMonoidHom.comp (Subgroup.inclusion oU)).codRestrict _ fun g => ⟨_, so.le g.2, rfl⟩
  have cq : ∀ (g : O.toSubgroup) i o s, g.1 = o * S.c i s * o⁻¹ → ∃ b v s, q g = v * T'.c b (ofAdd s) * v⁻¹ := fun g i o s k => by
    obtain ⟨b, ⟨h1, h2⟩, -⟩ := x2 (i, o)
    refine k3 b (⟨_, h2⟩ * v b) (u b * s.toAdd) _ (congrArg φ (Subtype.ext ?_))
    have := key b s.toAdd
    change g.1 = o * _ * _ * _ * (o * _ * _)⁻¹
    rw [k, show i = _ from h1, mul_inv_rev, mul_assoc _ (v b).1, mul_assoc _ ((v b).1 * _), ← mul_assoc ((v b).1 * _)]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
    rw [← this, ofAdd_toAdd]; group
  let σ := φ.toMonoidHom.liftOfSurjective φs ⟨ρ, kn.trans (n1.trans inf_le_right)⟩
  have s1 : ∀ g, σ (φ g) = ρ g := fun g => φ.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ g
  have s2 : IsLocallyConstant σ := fun X => (om.isQuotientMap φ.continuous φs).isOpen_preimage.1 (by convert w1 X using 1; exact Set.ext fun g => by rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, ← s1]; rfl)
  have : ∀ i, ∃ g : O.toSubgroup, g.1 ∈ I ∧ g.1 ∈ l.τ.ker.map l.U.toSubgroup.subtype ∧ σ (q g) = ρ (w i ^ p ^ j) := fun i => by
    obtain ⟨g, g1, g2⟩ := ra (w i ^ p ^ j : l.U.toSubgroup) (Subgroup.mem_map_of_mem _ (Subgroup.ker_le_comap _ _ (show l.s (w i ^ p ^ j) = 1 by simp [(w4 i).2])))
    let y : l.U.toSubgroup := ⟨_, lt_le _ _ g2⟩
    have := n1 (show y ∈ _ from g2)
    refine ⟨⟨_, w i ^ p ^ j * y⁻¹, mul_mem ⟨pj _, (w4 i).1⟩ (inv_mem (n2 (show y ∈ _ from g2))), rfl⟩, by simpa [y] using g1, ⟨_, mul_mem (show l.τ (w i ^ p ^ j) = 1 by simp [(w4 i).2]) (inv_mem this.1.1), rfl⟩, (s1 (w i ^ p ^ j * y⁻¹)).trans ?_⟩
    rw [map_mul, map_inv, show ρ y = 1 from this.2, inv_one, mul_one]
  choose g g1 g2 g3 using this
  obtain ⟨ε, -⟩ := exists_equiv_fin_sum_zero_one γ m
  obtain ⟨z, z1, z2, z3⟩ := w5 D O' _ _ (σ.comp O'.subtype) (fun i => q (g i)) (isFreeProPOn_of_surfaceGroup_with_cusp T' ε) (s2.comp_continuous continuous_subtype_val) (by
    rintro ⟨_, a, b, rfl⟩
    exact (s1 a).symm ▸ b.2) g3
  refine ⟨⟨O, O', _, z, q, ⟨z1, (φ.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _, ?_, le_antisymm ?_ fun a b => ?_, fun a b => ⟨⟨a, lt_le _ _ b⟩, n2 b, rfl⟩,
    ⟨_, ⟨⟨bH, t3 _ c4, r1⟩, Subgroup.ker_le_comap _ _ w2⟩, rfl⟩, oU⟩, not_commutator_le_topologicalClosure_closure T' _ ?_, fun V => ⟨?_, fun a y i o s k1 k2 k3 => ?_⟩⟩, ?_, fun i => ⟨g i, g1 i, g2 i, ?_⟩⟩
  · rintro ⟨_, a, b, rfl⟩
    exact ⟨⟨_, a, b, rfl⟩, rfl⟩
  · rintro _ ⟨a, b, rfl⟩
    exact kK.le (show φ (Subgroup.inclusion oU a) = 1 from congrArg Subtype.val b)
  · have := kK.ge (show (⟨a, lt_le _ _ b⟩ : l.U.toSubgroup) ∈ _ from b)
    exact ⟨⟨a, _, n2 (kn this), rfl⟩, Subtype.ext this, rfl⟩
  · rintro _ ⟨a, ⟨i, o, s, k⟩, rfl⟩
    exact cq a i o s k
  · obtain ⟨k, y, y1, y2, y3⟩ := exists_Fe_openSubgroup_rank_eq T' V
    refine ⟨k, y, y1, y2, ?_⟩
    rw [y3, mul_assoc, ct, Subgroup.relIndex, so, ← cm, Subgroup.index_comap_of_surjective _ φs]
    ring
  · obtain ⟨b, c, s, h⟩ := cq a i o s k1
    obtain ⟨b', n⟩ := exists_ne b
    obtain ⟨f, hf⟩ := exists_hom_cusp_eq_ite T' b b'
    refine ⟨f.toMonoidHom.comp V.toSubgroup.subtype, f.continuous.comp continuous_subtype_val, fun k => k3 (Subtype.ext ?_)⟩
    have : s = 0 := by simpa [k2, h, hf b s n.symm] using k
    simp [k2, h, this]
  · rintro _ ⟨a, b, rfl⟩
    exact b.1.1
  · revert i
    exact Fin.forall_fin_two.2 ⟨z2.symm, z3.symm⟩
end ProPGrothendieck.CurveTowers.T.B
