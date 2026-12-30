import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.HomogeneousCocycles
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Pontryagin

set_option linter.unusedSectionVars false

namespace ArtinSoluble.PoitouTate₃.Hom
open DiscreteCohomology (Fn)

variable {G M A A' ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup M] [AddCommGroup A] [AddCommGroup A'] [Fintype ι] {p : ℕ} [hp : Fact p.Prime] {ε : G →* ℤ_[p]ˣ}
  {ρ : G → M →+ M} {H V P : Subgroup G} {iH iV iP : InvMap G} {t : ι → G}

theorem tw_mul (h : IsTorsionKilledByPow p A) (a b : G) (x : A) : tw ε A (a * b) x = tw ε A a (tw ε A b x) := by
  simp [tw, pmul_mul h]

theorem tw_one (h : IsTorsionKilledByPow p A) (x : A) : tw ε A 1 x = x := by simp [tw, pmul_one h]

theorem isAct_tw (h : IsTorsionKilledByPow p A) : IsAct (tw ε A) H := ⟨tw_one h, fun a _ b _ => tw_mul h a b⟩

theorem eqv_tw (h : IsTorsionKilledByPow p A) (h' : IsTorsionKilledByPow p A') (φ : A →+ A') : Eqv (tw ε A) H (tw ε A') φ :=
  fun _ _ => map_pmul h h' φ _

structure Inv (ε : G →* ℤ_[p]ˣ) (H : Subgroup G) (i : InvMap G) : Prop where
  isInv : IsInv ε H i
  sm : ∀ (A : Type) [AddCommGroup A], IsContinuousCochain1 (tw ε A)

namespace Inv
variable (I : Inv ε H iH) (h : IsTorsionKilledByPow p A) {f g : Fn G A 3}
include I h

theorem map (h' : IsTorsionKilledByPow p A') (φ : A →+ A') (hf : f ∈ HomogeneousCocycles (tw ε A) H) : iH A' (inh (φ ∘ f)) = φ (iH A (inh f)) :=
  I.isInv.map h h' φ (twoCocycle_inhomogeneous (isAct_tw h) hf)

theorem sub (hf : f ∈ HomogeneousCocycles (tw ε A) H) (hg : g ∈ HomogeneousCocycles (tw ε A) H) : iH A (inh (f - g)) = iH A (inh f) - iH A (inh g) := by
  rw [eq_sub_iff_add_eq, ← I.isInv.add h (twoCocycle_inhomogeneous (isAct_tw h) (sub_mem hf hg)) (twoCocycle_inhomogeneous (isAct_tw h) hg)]
  exact congrArg _ (sub_add_cancel (inh f) (inh g))

theorem eq_iff (hf : f ∈ HomogeneousCocycles (tw ε A) H) (hg : g ∈ HomogeneousCocycles (tw ε A) H) :
    iH A (inh f) = iH A (inh g) ↔ f - g ∈ HomogeneousCoboundaries (tw ε A) H := by
  rw [← sub_eq_zero, ← I.sub h hf hg, homogeneousCoboundary_iff (isAct_tw h) (I.sm A) (sub_mem hf hg),
    I.isInv.eq_zero h (twoCocycle_inhomogeneous (isAct_tw h) (sub_mem hf hg))]

theorem surj (x : A) : ∃ f ∈ HomogeneousCocycles (tw ε A) H, iH A (inh f) = x := by
  obtain ⟨c, c1, rfl⟩ := I.isInv.surj h x
  obtain ⟨f, f1, f2⟩ := exists_homogeneousCocycle (isAct_tw h) (I.sm A) c1
  exact ⟨f, f1, I.isInv.congr h (twoCocycle_inhomogeneous (isAct_tw h) f1) c1 f2⟩

end Inv

structure Pair (ε : G →* ℤ_[p]ˣ) (V H : Subgroup G) (iV iH : InvMap G) : Prop where
  small : Inv ε V iV
  big : Inv ε H iH
  le : V ≤ H
  ne : V.relIndex H ≠ 0
  res : ∀ {A : Type} [AddCommGroup A], IsTorsionKilledByPow p A → ∀ {c}, Z2 (tw ε A) H c → iV A c = V.relIndex H • iH A c

theorem Pair.invariant_corestriction (E : Pair ε V H iV iH) (T : IsTr V H t) (h : IsTorsionKilledByPow p A) {f} (hf : f ∈ HomogeneousCocycles (tw ε A) V) :
    iH A (inh (TransversalNorm (tw ε A) t f)) = iV A (inh f) := by
  obtain ⟨n, hn⟩ := id h
  obtain ⟨k, d, hd, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd E.ne p hp.out.ne_one
  have z : IsTorsionKilledByPow p (ZMod (p ^ (k + n))) := .zmod _
  obtain ⟨u, u1, u2⟩ := E.small.surj z 1
  obtain ⟨l, hl⟩ := ZMod.natCast_zmod_surjective (iH _ (inh (TransversalNorm (tw ε _) t u)) - 1)
  have key : ∀ {A : Type} [AddCommGroup A], IsTorsionKilledByPow p A → ∀ (φ : ZMod (p ^ (k + n)) →+ A), ∀ f ∈ HomogeneousCocycles (tw ε A) V,
      iV A (inh f) = φ 1 → iH A (inh (TransversalNorm (tw ε A) t f)) = l • φ 1 + φ 1 := by
    intro A _ h φ f hf e
    have m := comp_mem_homogeneousCocycles u1 (eqv_tw z h φ)
    rw [← map_nsmul, ← map_add, nsmul_one, hl, sub_add_cancel, ← E.big.map z h φ (T.hz (isAct_tw z) E.le u1),
      T.comp_norm_of_equivariant (eqv_tw z h φ), E.big.eq_iff h (T.hz (isAct_tw h) E.le hf) (T.hz (isAct_tw h) E.le m), ← map_sub]
    exact T.hb (isAct_tw h) E.le ((E.small.eq_iff h hf m).1 (by rw [e, E.small.map z h φ u1, u2]))
  obtain ⟨g, g1, g2⟩ := E.big.surj z 1
  have k1 := key z (nsmulAddMonoidHom (V.relIndex H)) g (homogeneousCocycles_anti g1 E.le) (by
    rw [E.res z (twoCocycle_inhomogeneous (isAct_tw z) g1), g2]; rfl)
  rw [T.norm_eq_relIndex_smul g1.1] at k1
  have k2 := (E.big.map z z (nsmulAddMonoidHom (V.relIndex H)) g1).symm.trans k1
  have k3 : p ^ (k + n) ∣ l * V.relIndex H := (ZMod.natCast_eq_zero_iff _ _).1 (by simpa [g2] using k2)
  rw [e, pow_add, mul_left_comm, Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos k)] at k3
  obtain ⟨c, rfl⟩ := ((hp.out.coprime_iff_not_dvd.2 hd).pow_left n).dvd_of_dvd_mul_right k3
  obtain ⟨φ, hφ⟩ : ∃ φ : ZMod (p ^ (k + n)) →+ A, iV A (inh f) = φ 1 :=
    ⟨ZMod.lift _ ⟨zmultiplesHom A (iV A (inh f)), by
      rw [zmultiplesHom_apply, natCast_zsmul, pow_add, mul_smul, hn, smul_zero]⟩, by
      rw [← Int.cast_one, ZMod.lift_coe]; simp⟩
  rw [key h φ f hf hφ, mul_smul, hn, zero_add, hφ]

theorem Pair.inv_comp (E : Pair ε V H iV iH) (T : IsTr V H t) (m : IsTorsionKilledByPow p M) (h : IsTorsionKilledByPow p A) {φ : M →+ A}
    (e : Eqv ρ H (tw ε A) φ) {f} (hf : f ∈ HomogeneousCocycles (tw ε M) V) : iH A (inh (φ ∘ TransversalNorm ρ t f)) = φ (iV M (inh f)) := by
  rw [T.comp_norm_of_equivariant e, E.invariant_corestriction T h (comp_mem_homogeneousCocycles hf (eqv_tw m h φ)), E.small.map m h φ hf]

theorem exists_eqv (m : IsMod ρ H p) [Nontrivial M] (hP : ∀ g ∈ H, ∃ n, ρ (g ^ p ^ n) = tw ε M (g ^ p ^ n)) :
    ∃ (n : ℕ) (φ : M →+ ZMod (p ^ n)), φ ≠ 0 ∧ Eqv ρ H (tw ε _) φ := by
  have := m.finite
  obtain ⟨n, hn⟩ := m.tors
  have z : IsTorsionKilledByPow p (ZMod (p ^ n)) := .zmod _
  let X := M →+ ZMod (p ^ n)
  have : Finite X := DFunLike.finite _
  let : MulAction H X :=
    { smul := fun g φ => (tw ε _ g).comp (φ.comp (ρ (g : G)⁻¹))
      one_smul := fun φ => AddMonoidHom.ext fun x => by
        change tw ε _ 1 (φ (ρ 1⁻¹ x)) = _
        rw [tw_one z, inv_one, m.act.one]
      mul_smul := fun a b φ => AddMonoidHom.ext fun x => by
        change tw ε _ (a * b) (φ (ρ (a * b : G)⁻¹ x)) = _
        rw [tw_mul z, mul_inv_rev, m.act.mul _ (inv_mem b.2) _ (inv_mem a.2)]; rfl }
  have sm : ∀ (g : H) (φ : X) x, (g • φ) x = tw ε _ g (φ (ρ (g : G)⁻¹ x)) := fun _ _ _ => rfl
  have hG : IsPGroup p (MulAction.toPermHom H X).range := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨k, hk⟩ := hP _ (inv_mem g.2)
    refine ⟨k, Subtype.ext ((map_pow _ _ _).symm.trans (Equiv.ext fun φ => AddMonoidHom.ext fun x => (sm _ _ _).trans ?_))⟩
    rw [Subgroup.coe_pow, ← inv_pow, hk, eqv_tw (H := ⊤) m.tors z φ _ trivial, ← tw_mul z, inv_pow, mul_inv_cancel, tw_one z]
    rfl
  have hX : IsPGroup p (Multiplicative X) := fun a => ⟨n, show p ^ n • a.toAdd = 0 from AddMonoidHom.ext fun x => by
    rw [AddMonoidHom.nsmul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl⟩
  have : Nontrivial X := by
    by_contra! h
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact hx (eq_zero_of_hom hn x fun f => by rw [h.elim f 0]; rfl)
  obtain ⟨k, k0, hk⟩ := hX.nontrivial_iff_card.1 inferInstance
  obtain ⟨φ, φ1, φ2⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point X
    ((dvd_pow_self p k0.ne').trans hk.symm.dvd) (a := 0) (by
      rintro ⟨_, g, rfl⟩
      exact AddMonoidHom.ext fun x => (sm g 0 x).trans (map_zero _))
  refine ⟨n, φ, φ2.symm, fun g hg x => ?_⟩
  have := (sm ⟨g, hg⟩ φ _).symm.trans (DFunLike.congr_fun (φ1 ⟨_, ⟨g, hg⟩, rfl⟩) (ρ g x))
  rw [← this, ← m.act.mul _ (inv_mem hg) _ hg, inv_mul_cancel, m.act.one]

theorem exists_sub (m : IsMod ρ H p) (S : AddSubgroup M) (h : ∀ g ∈ H, ∀ x ∈ S, ρ g x ∈ S) :
    ∃ σ : G → S →+ S, IsMod σ H p ∧ Eqv σ H ρ S.subtype := by
  have := m.finite
  have : ∀ a : M →+ M, (∀ x ∈ S, a x ∈ S) → ∃ b : S →+ S, ∀ x, (b x : M) = a x := fun a ha =>
    ⟨(a.comp S.subtype).codRestrict S fun x => ha x x.2, fun _ => rfl⟩
  choose! F hF using this
  have e := fun g hg => hF _ (h g hg)
  exact ⟨fun g => F (ρ g), ⟨inferInstance, m.tors.sub S, m.sm.comp F,
    fun x => Subtype.ext (by rw [e 1 H.one_mem, m.act.one]),
    fun a ha b hb x => Subtype.ext (by rw [e _ (mul_mem ha hb), e a ha, e b hb, m.act.mul a ha b hb])⟩, e⟩

theorem Pair.onto_p (E : Pair ε V H iV iH) (T : IsTr V H t) (hP : ∀ g ∈ H, ∃ n, g ^ p ^ n ∈ V) (m : IsMod ρ H p)
    (hV : ∀ g ∈ V, ρ g = tw ε M g) {f} (hf : f ∈ HomogeneousCocycles ρ H) : ∃ u ∈ HomogeneousCocycles ρ V, f - TransversalNorm ρ t u ∈ HomogeneousCoboundaries ρ H := by
  induction hc : Nat.card M using Nat.strong_induction_on generalizing M with | _ c ih =>
  rcases subsingleton_or_nontrivial M with _ | _
  · exact ⟨0, zero_mem _, by rw [Subsingleton.elim (f - _) 0]; exact zero_mem _⟩
  have := m.finite
  obtain ⟨A, _, φ, a, φ0, o, e⟩ : ∃ (A : Type) (_ : AddCommGroup A) (φ : M →+ A), IsTorsionKilledByPow p A ∧ (∃ x, φ x ≠ 0) ∧
      Function.Surjective φ ∧ Eqv ρ H (tw ε A) φ := by
    obtain ⟨n, φ, φ0, e⟩ := exists_eqv m fun g hg => (hP g hg).imp fun _ => hV _
    exact ⟨_, _, φ.rangeRestrict, (IsTorsionKilledByPow.zmod n).sub _, (DFunLike.ne_iff.1 φ0).imp fun _ h x => h (congrArg Subtype.val x),
      φ.rangeRestrict_surjective, fun g hg x => Subtype.ext ((e g hg x).trans
        (eqv_tw ((IsTorsionKilledByPow.zmod n).sub _) (.zmod n) φ.range.subtype g hg (φ.rangeRestrict x)).symm)⟩
  obtain ⟨x, hx⟩ := o (iH A (inh (φ ∘ f)))
  obtain ⟨u, u1, u2⟩ := E.small.surj m.tors x
  have u3 : u ∈ HomogeneousCocycles ρ V := comp_mem_homogeneousCocycles (φ := .id M) u1 fun g hg x => by rw [hV g hg]; rfl
  have u4 := T.hz m.act E.le u3
  obtain ⟨b, b1, b2⟩ := homogeneousCoboundary_lift m.act m.sm (isAct_tw a) e o ((E.big.eq_iff a (comp_mem_homogeneousCocycles hf e) (comp_mem_homogeneousCocycles u4 e)).1
    (by rw [E.inv_comp T m.tors a e u1, u2, hx]))
  obtain ⟨σ, s1, s2⟩ := exists_sub m φ.ker fun g hg x (hx : φ x = 0) => by simp [e g hg, hx]
  obtain ⟨f', hf'⟩ : ∃ f' : Fn G φ.ker 3, φ.ker.subtype ∘ f' = f - TransversalNorm ρ t u - b :=
    ⟨fun x => ⟨(f - TransversalNorm ρ t u - b) x, by simpa [sub_eq_zero] using (congrFun b2 x).symm⟩, rfl⟩
  obtain ⟨v, v1, v2⟩ := ih (Nat.card φ.ker) (hc ▸ φ0.elim fun _ h => Finite.card_subtype_lt (p := (· ∈ φ.ker)) h) s1
    (fun g hg => AddMonoidHom.ext fun x => φ.ker.subtype_injective (by
      rw [s2 g (E.le hg), hV g hg, eqv_tw s1.tors m.tors _ g hg]))
    (mem_homogeneousCocycles_of_comp (f := f') (hf' ▸ sub_mem (sub_mem hf u4) (homogeneousCocycle_of_coboundary m.act b1)) s2 φ.ker.subtype_injective) rfl
  refine ⟨_, add_mem u3 (comp_mem_homogeneousCocycles v1 fun g hg => s2 g (E.le hg)), ?_⟩
  convert add_mem (homogeneousCoboundary_map v2 s2) b1 using 1
  rw [map_comp_sub, hf', T.comp_norm_of_equivariant s2, map_add]; abel

theorem Pair.onto (E : Pair ε V P iV iP) (l : P ≤ H) (hd : ¬ p ∣ P.relIndex H) (T : IsTr V H t)
    (hP : ∀ g ∈ P, ∃ n, g ^ p ^ n ∈ V) (m : IsMod ρ H p) (hV : ∀ g ∈ V, ρ g = tw ε M g) {f} (hf : f ∈ HomogeneousCocycles ρ H) :
    ∃ u ∈ HomogeneousCocycles ρ V, f - TransversalNorm ρ t u ∈ HomogeneousCoboundaries ρ H := by
  have := Subgroup.fintypeOfIndexNeZero E.ne
  have := Subgroup.fintypeOfIndexNeZero (show P.relIndex H ≠ 0 from fun h => hd (h ▸ dvd_zero _))
  have T1 := isTr_out V P
  have T2 := isTr_out P H
  obtain ⟨n, hn⟩ := m.tors
  obtain ⟨k, hk⟩ := exists_nsmul_eq_self_of_coprime (x := f) (n := P.relIndex H)
    (((hp.out.coprime_iff_not_dvd.2 hd).pow_left n).symm.coprime_dvd_right
      (addOrderOf_dvd_of_nsmul_eq_zero (funext fun _ => hn _)))
  obtain ⟨u, u1, u2⟩ := E.onto_p T1 hP (m.mono l) hV (homogeneousCocycles_anti (nsmul_mem hf k) l)
  refine ⟨u, u1, ?_⟩
  convert T2.hb m.act l u2 using 1
  rw [map_sub, map_nsmul, T2.norm_eq_relIndex_smul hf.1, hk, T.norm_eq_of_transversal m.act (E.le.trans l) (T2.mul T1 E.le l) u1.1]
  simp only [norm_eq_sum_tr, Fintype.sum_prod_type, map_sum, tr_mul m.act (T2.mem _) (l (T1.mem _))]
  rw [Finset.sum_comm]

variable (ε ρ H) in
def aug : AddSubgroup M := .closure {y | ∃ g ∈ H, ∃ x, ρ g x - tw ε M g x = y}

theorem Pair.norm_mem_homogeneousCoboundaries (E : Pair ε V H iV iH) (T : IsTr V H t) (n : ∀ g ∈ H, ∀ x, g * x * g⁻¹ ∈ V ↔ x ∈ V) (m : IsMod ρ H p)
    (hV : ∀ g ∈ V, ρ g = tw ε M g) {f} (hf : f ∈ HomogeneousCocycles (tw ε M) V) (h : iV M (inh f) ∈ aug ε ρ H) : TransversalNorm ρ t f ∈ HomogeneousCoboundaries ρ H := by
  have z := m.tors
  have e : Eqv (tw ε M) V ρ (.id M) := fun g hg x => by rw [hV g hg]; rfl
  have key : ∀ x ∈ aug ε ρ H, ∃ u ∈ HomogeneousCocycles (tw ε M) V, iV M (inh u) = x ∧ TransversalNorm ρ t u = 0 := by
    refine (AddSubgroup.closure_le (.ofSub {x | ∃ u ∈ HomogeneousCocycles (tw ε M) V, iV M (inh u) = x ∧ TransversalNorm ρ t u = 0}
      ⟨_, 0, zero_mem _, rfl, map_zero _⟩ ?_)).2 ?_
    · rintro _ ⟨a, a1, rfl, a2⟩ _ ⟨b, b1, rfl, b2⟩
      exact ⟨a - b, sub_mem a1 b1, by rw [E.small.sub z a1 b1, sub_eq_add_neg], by simp [a2, b2]⟩
    rintro _ ⟨g, hg, x, rfl⟩
    obtain ⟨u, u1, rfl⟩ := E.small.surj z x
    have u2 := tr_mem_homogeneousCocycles (isAct_tw z) E.le hg (n g hg) u1
    have r : ∀ {σ : G → M →+ M}, IsAct σ H → u ∈ HomogeneousCocycles σ V → TransversalNorm σ t (tr σ g u) = TransversalNorm σ t u := fun a h => by
      rw [T.norm_eq_of_transversal a E.le (T.right hg (n g hg)) h.1]
      simp only [norm_eq_sum_tr, tr_mul a (T.mem _) hg]
    have a := comp_mem_homogeneousCocycles u2 (eqv_tw z z (ρ g))
    have b := comp_mem_homogeneousCocycles u1 (eqv_tw z z (tw ε M g))
    refine ⟨_, sub_mem a b, ?_, ?_⟩
    · rw [E.small.sub z a b, E.small.map z z _ u2, E.small.map z z _ u1, ← E.invariant_corestriction T z u2, r (isAct_tw z) u1,
        E.invariant_corestriction T z u1]
    · have c : Eqv ρ H ρ (tw ε M g) := fun h _ x => (map_pmul z z (ρ h) _ x).symm
      rw [show ρ g ∘ tr (tw ε M) g u = tw ε M g ∘ tr ρ g u from funext fun _ => map_pmul z z (ρ g) _ _, map_sub,
        ← T.comp_norm_of_equivariant c, ← T.comp_norm_of_equivariant c, r m.act (comp_mem_homogeneousCocycles u1 e), sub_self]
  obtain ⟨u, u1, u2, u3⟩ := key _ h
  have : f - u ∈ HomogeneousCoboundaries ρ V := homogeneousCoboundary_map ((E.small.eq_iff z hf u1).1 u2.symm) e
  simpa [u3] using T.hb m.act E.le this

end ArtinSoluble.PoitouTate₃.Hom
