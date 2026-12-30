import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Induction.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.Lifts.Tori.LocalTorsion
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FieldTowers.GroupTheory
noncomputable section
namespace ArtinAllFields.EF.MC.InducedClasses
open ArtinSoluble ArtinSoluble.CA Function Gal IsLocalRing
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {K F : Fld E} {S T Z : K.Lev} {n e i : ℕ} {R G : Type} [CommRing R] [Group G] [Finite G]
  {A X N : Set (Place p)} {Φ Ψ : Fld E → Prop} {β ψ ψ₀ : K.G → ZMod p} {r : K.G →* G}

theorem meets_surj (h : Meets T Z ψ₀ F ψ) {α} (m : α ∈ Z.homs R) (su : Surjective α) : Surjective (α ∘ Fld.res h.le) := su.forall.2 fun g =>
  let ⟨u, ⟨_, hw, hu⟩, k⟩ := h.onto g
  ⟨⟨_, k⟩, (m.1 g u).trans (by rw [homs_unr m hw hu, add_zero])⟩

theorem meets_inertia (h : Meets T Z ψ₀ F ψ) (le : T ≤ Z) {α} (m : α ∈ Z.homs R) {w} (hw : w ∈ MC.tames T) (g : K.G) (hg : ↑g ∈ w.I) (z : ↑g ∈ F.G) :
    ∃ τ : K.G, ↑τ ∈ w.I ∧ α g = p * α τ := by
  obtain ⟨V, hV, hψ⟩ := h.level
  have mem : w ∈ V := hV.le (le hw.1)
  have d : ¬ w.IsDeep K.G := fun h => h.1 (hV.fixed w mem)
  obtain ⟨τ, t⟩ : ∃ τ : K.G, w.IsTau K.G τ := let ⟨τ, h⟩ := Place.exists_isTau K.K hw.2; ⟨⟨τ, h.1.2⟩, h⟩
  have H (g : K.G) (hg : ↑g ∈ w.I) : ∃ k : ℤ, V.toCl g = V.toCl τ ^ k :=
    (Subgroup.mem_zpowers_iff.1 ((GaloisLifts.LocalTorusTorsion.tor_tau mem hw.2 d t).le (GaloisLifts.LocalTorusTorsion.inertia_mem mem hw.2 d ⟨hg, g.2⟩))).imp fun k e => by
      rw [← V.artin_loc mem g (w.I_le_D hg), ← e, map_zpow, V.artin_loc mem τ (w.I_le_D t.1.1)]
  obtain ⟨f, e⟩ := V.mem_homs_iff.1 hψ
  obtain ⟨f', e'⟩ := V.mem_homs_iff.1 (Z.homs_mono hV.le m)
  obtain ⟨u, hu, ne⟩ := h.ram w hw
  obtain ⟨a, ha⟩ := H u hu
  obtain ⟨k, hk⟩ := H g hg
  simp only [h.ker, e, ha, hk, map_zpow, toAdd_zpow, zsmul_eq_mul] at z ne
  obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((mul_eq_zero.1 z).resolve_right (right_ne_zero_of_mul ne))
  exact ⟨τ ^ k, w.I.zpow_mem t.1.1 k, by simp [e', hk, mul_assoc]⟩

structure Plain (r : K.G →* G) : Prop where
  cont : IsLocallyConstant r
  unr : ∀ (w : Place p) (g : K.G), ↑g ∈ w.I → r g = 1
  triv : ∀ w ∈ pPlaces p, ∀ g : K.G, ↑g ∈ w.D → r g = 1

theorem Plain.lift (h : Plain r) (hK : IsFixedField K.G) (hS : Fix S) (su : Surjective r) (cy : IsCyclic G) (dv : Nat.card G ∣ p ^ i) :
    ∃ Z : K.Lev, Fix Z ∧ ∃ α ∈ Z.homs (ZMod (p ^ i)), Surjective α ∧ (∀ g, α g = 0 → r g = 1) ∧
      ∀ w ∈ S, ∀ g : K.G, ↑g ∈ w.D → w ∈ pPlaces p ∨ ↑g ∈ w.I → α g = 0 := by
  obtain ⟨π, hπ⟩ : ∃ π : Multiplicative (ZMod (p ^ i)) →* G, Surjective π :=
    ⟨(zmodCyclicMulEquiv cy).toMonoidHom.comp (ZMod.castHom dv (ZMod (Nat.card G))).toAddMonoidHom.toMultiplicative,
      (zmodCyclicMulEquiv cy).surjective.comp (ZMod.castHom_surjective dv)⟩
  have L (v : S.primes) : ∃ l : Dec v.1 →* Multiplicative (ZMod (p ^ i)), IsLocallyConstant l ∧ (∀ g, π (l g) = r g) ∧
      ∀ g : Dec v.1, v.1.place ∈ pPlaces p ∨ g.1.1 ∈ v.1.place.I → l g = 1 := by
    by_cases hw : v.1.place ∈ pPlaces p
    · exact ⟨1, .const 1, fun g => by simp [h.triv _ hw g g.2], fun _ _ => rfl⟩
    obtain ⟨f, f0, f1⟩ := Place.exists_unramChar K.K v.1.place
    obtain ⟨φ, hφ⟩ := Place.exists_isFrob K.K v.1.place
    let j : ↥(v.1.place.D ⊓ K.G) →* K.G := Subgroup.inclusion inf_le_right
    obtain ⟨a, ha⟩ := hπ (r ⟨φ, hφ.1⟩)
    have := isFiniteZpModule_multiplicative_zmod_pow (p := p) i
    obtain ⟨z, rfl⟩ := IsFiniteZpModule.exists_zpow (p := p) a
    let c : Dec v.1 →ₜ* ↥(v.1.place.D ⊓ K.G) := ⟨.mk' (fun g => ⟨g.1, g.2, g.1.2⟩) fun _ _ => rfl, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have u (g) (hg) : z (f g) = 1 := (congrArg z (f0 g hg)).trans (map_one z)
    refine ⟨((z.comp f).comp c).toMonoidHom, (IsLocallyConstant.iff_continuous _).2 ((z.comp f).comp c).continuous, fun g => ?_, fun g k => u _ (k.resolve_left hw)⟩
    let _ : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    obtain ⟨⟨_, _⟩, e, rfl : _ = g.1.1⟩ := hφ.D_le (H := ((π.comp (z.comp f).toMonoidHom).eqLocus (r.comp j)).map (Subgroup.subtype _))
      ((v.1.place.isClosed_D.inter K.K.isClosed).isClosedMap_subtype_val _ (isClosed_eq ((continuous_of_discreteTopology (f := π)).comp (z.comp f).continuous)
        (h.cont.continuous.comp (continuous_inclusion Set.inter_subset_right))))
      (fun g k => ⟨⟨g, Place.I_le_D _ k.1, k.2⟩, (congrArg π (u _ k.1)).trans (π.map_one.trans (h.unr _ _ k.1).symm), rfl⟩)
      ⟨⟨φ, hφ.mem_D, hφ.1⟩, (congrArg (fun x => π (z x)) (f1 _ hφ)).trans ha, rfl⟩ (c g).2
    exact e
  choose l l1 l2 l3 using L
  obtain ⟨Z, x, hZ, c, rfl, un, lo, ke⟩ := MC.exists_lift hK hS (isPGroup_multiplicative_zmod_pow₂ i) hπ (by simp [CommGroup.center_eq_top]) h.cont
    (fun g ⟨w, _, k⟩ => h.unr w g k) l l1 l2
  refine ⟨Z, hZ.fixed, fun g => (x g).toAdd, (Z.mem_homs_iff_continuous (isFiniteZpModule_multiplicative_zmod_pow i)).2 ⟨x.map_mul, c.continuous, fun w hw g hg => un g ⟨w, hw, hg⟩⟩,
    fun a => ?_, by simp +contextual, fun w hw g hg k => ?_⟩
  · obtain ⟨g, e⟩ := su (π (.ofAdd a))
    obtain ⟨u, e⟩ := (Subgroup.closure_le x.range).2 (Set.image_subset_range _ _) (ke (π.eq_iff.1 e.symm))
    exact ⟨g * u, by simp [e]⟩
  · obtain ⟨s, e⟩ : ∃ s : K.G, (K.prime w).place = s.1 • w := ⟨⟨_, K.mover_mem w⟩, (K.mover_smul w).symm⟩
    simpa using (lo ⟨_, S.prime_mem_primes.2 hw⟩ ⟨s * g * s⁻¹, Subgroup.mem_subgroupOf.2 (by simpa [e])⟩).trans (l3 _ _ (by simpa [e] using k))

variable [IsCNL R] [Algebra ℤ_[p] R] {P : Rep p n R} {𝔞 : Ideal R}

theorem purges_cyclic (c : Clean P 𝔞 A K) (hZ : Fix Z) {α} (m : α ∈ Z.homs (ZMod (p ^ i))) (su : Surjective α) (di : ∀ g, α g = 0 → P.IsOneMod 𝔞 g)
    (tr : ∀ w ∈ S, ∀ g : K.G, ↑g ∈ w.D → w ∈ pPlaces p ∨ ↑g ∈ w.I → α g = 0) (k : ℕ) (z : ∀ (w : Place p) (g : K.G), ↑g ∈ w.I → p ^ k * α g = 0) :
    Purges 1 S.setᶜ (fun F => Clean P 𝔞 A F ∧ Cyclic P 𝔞 i F) K := by
  induction k generalizing K with
  | zero =>
    refine .done ⟨c, α, ?_, .inr su, fun w hw g hg => tr w (S.isLevel.2 hw) g hg (.inl hw), di⟩
    rw [Fld.Lev.mem_homs_iff_continuous _ (isFiniteZpModule_multiplicative_zmod_pow i)] at m ⊢
    exact ⟨m.1, m.2.1, fun w _ g hg => by simpa using z w g hg⟩
  | succ k ih =>
    let T : K.Lev := ⟨pPlaces p ∪ Z.set \ S.set, (isLevel_pPlaces _).union (Z.isLevel.1.diff S.isLevel.stable)⟩
    have le : T ≤ Z := fun w h => h.elim (Z.isLevel.2 ·) (·.1)
    refine .step T Z 0 ⟨le, hZ⟩ (fun w h => (h.1.resolve_left h.2).2) (zero_mem _) (fun _ => rfl) fun F ψ h => ?_
    refine ih (S := S.above h.le) (Z := Z.above h.le) (c.split (h.pExt c.fixed) fun w hw g hg => (h.ker ⟨g, hg.2⟩).2 (h.wild w hw _ hg.1)) hZ
      (homs_res m h.le) (meets_surj h m su) (fun _ => di _) (fun w hw g => tr w hw (Fld.res h.le g)) fun w g hg => ?_
    by_cases n : α (Fld.res h.le g) = 0
    · simp [n]
    have ns : w ∉ S := fun k => n (tr w k _ (w.I_le_D hg) (.inr hg))
    obtain ⟨τ, t, e⟩ := meets_inertia h le m (w := w) ⟨.inr ⟨by_contra fun k => n (homs_unr m k hg), ns⟩, fun k => ns (S.isLevel.2 k)⟩ (Fld.res h.le g) hg g.2
    rw [comp_apply, e, ← z w τ t]; ring

theorem purges_keep {keep} (h : Purges keep N Ψ K) (c : Cyclic P 𝔞 i K) : Purges keep N (fun F => Ψ F ∧ Cyclic P 𝔞 i F) K := by
  induction h with
  | done h => exact .done ⟨h, c⟩
  | @step K T Z ψ₀ h1 h2 h3 h4 _ ih =>
    obtain ⟨α, m, su, tr, di⟩ := c
    exact .step T Z ψ₀ h1 h2 h3 h4 fun F ψ h => ih F ψ h ⟨_, homs_res m h.le,
      su.imp (by rintro rfl; rfl) (meets_surj h ((wildLev K).homs_mono Z.isLevel.2 m)), fun w hw _ hg => tr w hw _ hg, fun _ => di _⟩

theorem plain (c : Clean P 𝔞 A K) (lc : IsLocallyConstant r) (di : ∀ g, r g = 1 ↔ P.IsOneMod 𝔞 g) : Plain r := by
  refine ⟨lc, fun w g hg => (di g).2 ?_, fun w hw g hg => (di g).2 (c.dies w hw g ⟨hg, g.2⟩)⟩
  by_cases hw : w ∈ pPlaces p
  · exact c.dies w hw g ⟨w.I_le_D hg, g.2⟩
  · simp [Rep.IsOneMod, c.isRep.unr w hw g ⟨hg, g.2⟩]

theorem IsClassTrivialAt.shrink (b : IsClassTrivialAt X S β) (hX : pPlaces p ⊆ X) (c : Clean P 𝔞 A K) (dv : Nat.card G ∣ p ^ i) (lc : IsLocallyConstant r)
    (di : ∀ g, r g = 1 ↔ P.IsOneMod 𝔞 g) (H : ∀ F (l : IsInGaloisPExtension K F), Clean P 𝔞 A F ∧ Cyclic P 𝔞 i F → IsInductionSolvable X Φ (β ∘ Fld.res l.le))
    (s : Set G) (hs : ∀ g, β g = 0 → r g ∈ s) : IsInductionSolvable X Φ β := by
  induction s using WellFoundedLT.induction generalizing K with | _ s ih
  refine b.wlog fun su => ?_
  obtain ⟨g₀, h0⟩ := su 1
  have di' (g) : r.rangeRestrict g = 1 ↔ P.IsOneMod 𝔞 g := Subtype.ext_iff.trans (di g)
  have pl := plain (r := r.rangeRestrict) c (.desc _ Subtype.val lc Subtype.val_injective) di'
  by_cases cy : Subgroup.zpowers (r.rangeRestrict g₀) = ⊤
  · obtain ⟨Z, hZ, α, m, su, d, tr⟩ := pl.lift b.field b.fix r.rangeRestrict_surjective (isCyclic_iff_exists_zpowers_eq_top.2 ⟨_, cy⟩)
      (r.range.card_subgroup_dvd_card.trans dv)
    exact b.solvable_of_purges hX (purges_cyclic c hZ m su (fun g h => (di' g).1 (d g h)) tr i fun _ _ _ => by rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul])
      (fun w hw _ => homs_unr b.mem hw) H
  have pg : IsPGroup p G := fun g => ⟨i, orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_natCard g).trans dv)⟩
  obtain ⟨f, sf, f0⟩ := EisensteinLadder.FieldTowers₂.exists_char (pg.to_subgroup _) cy
  let ψ (g) := (f (r.rangeRestrict g)).toAdd
  obtain ⟨g₁, z, ne⟩ : ∃ g, β g = 0 ∧ ψ g ≠ 0 := by
    obtain ⟨g, e⟩ := r.rangeRestrict_surjective.exists.1 (sf (.ofAdd 1))
    exact ⟨g * g₀ ^ (-β g).val, by simp [b.mem.1, homs_pow b.mem, h0], by simp [ψ, e, f0 _ (Subgroup.mem_zpowers _)]⟩
  refine b.step b.fix (S.mem_homs_zmod.2 ⟨by simp [ψ], (pl.cont.comp fun x => (f x).toAdd).continuous, fun w _ g hg => by simp [ψ, pl.unr w g hg]⟩) z ne fun j F l ker => ?_
  replace ker (g : K.G) : ↑g ∈ F.G ↔ ψ g - j * β g = 0 := ker g
  refine ih (s \ {r g₁}) (Set.diff_singleton_ssubset.2 (hs _ z)) (r := r.comp (Fld.res l.le).toMonoidHom) (b.res l) (c.split l fun w hw g hg => ?_)
    (lc.comp_continuous (Fld.res l.le).continuous) (fun _ => di _) (fun F' l' => H F' (l.trans l')) fun g k => ⟨hs _ k, fun e => ne ?_⟩
  · exact (ker ⟨g, hg.2⟩).2 (by simp [ψ, pl.triv w hw ⟨g, hg.2⟩ hg.1, b.triv w (hX hw) ⟨g, hg.2⟩ hg.1])
  · rw [← (ker (Fld.res l.le g)).1 g.2, show β _ = 0 from k, mul_zero, sub_zero]
    exact congrArg (fun x => (f x).toAdd) (Subtype.ext e.symm)

theorem exists_image (h : IsTuple S P) (op : maximalIdeal R ^ e ≤ 𝔞) : ∃ (G : Type) (_ : Group G) (_ : Finite G) (r : K.G →* G),
    IsPGroup p G ∧ IsLocallyConstant r ∧ ∀ g, r g = 1 ↔ P.IsOneMod 𝔞 g := by
  have := h.finite
  have mx := eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ_[p]) (maximalIdeal R))
  have pm : (p : R) ∈ maximalIdeal R := map_natCast (algebraMap ℤ_[p] R) p ▸ Ideal.mem_comap.1 (mx.ge PadicInt.p_nonunit)
  have : IsLocalHom (algebraMap ℤ_[p] R) := ((local_hom_TFAE (algebraMap ℤ_[p] R)).out 1 5).2 mx
  have : Finite (R ⧸ maximalIdeal R) := ResidueField.finite_of_finite (R := ℤ_[p]) (.of_equiv _ (PadicInt.residueField (p := p)).symm.toEquiv)
  have := Ideal.finite_quotient_pow (maximalIdeal R).fg_of_isNoetherianRing e
  have := Finite.of_surjective _ (Ideal.Quotient.factor_surjective op)
  let q := Ideal.Quotient.mk 𝔞
  have : Finite (Ot (q ∘ P.t)) := inferInstanceAs (Finite (Mat n (R ⧸ 𝔞)))
  have mul (a b : K.G) : P.x (a * b).1 = triangularAlgebraMul P.t (P.x a) (P.x b) := h.mul _ a.2 _ b.2
  have pw (g : K.G) (k : ℕ) : P.IsOneMod (maximalIdeal R ^ k) (g ^ p ^ k).1 := by
    induction k with
    | zero => simp [Rep.IsOneMod]
    | succ k ih =>
      rw [pow_succ p, pow_mul, pow_succ']
      generalize g ^ p ^ k = g at ih ⊢
      intro a b
      have H (m : ℕ) (l : 1 ≤ m) : (P.x (g ^ m).1 - 1) a b - m * (P.x g - 1) a b ∈ maximalIdeal R * maximalIdeal R ^ k := by
        induction m, l using Nat.le_induction with
        | base => simp
        | succ m _ hm =>
          have z : triangularAlgebraMul P.t (P.x (g ^ m).1 - 1) (P.x g - 1) a b ∈ maximalIdeal R * maximalIdeal R ^ k :=
            by rw [orderMul_apply]; exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (h.x_mem _ (g ^ m).2 a c)) (ih c b)
          convert add_mem hm z using 1
          conv_lhs => rw [pow_succ, mul, ← sub_add_cancel (P.x (g ^ m).1) 1, ← sub_add_cancel (P.x g) 1]
          simp only [orderMul_add, add_orderMul, orderMul_one, one_orderMul, Matrix.add_apply, Matrix.sub_apply, Nat.cast_succ]; ring
      exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_mul pm (ih a b))).1 (H p hp.1.pos)
  let x (g : K.G) := Ot.of (q ∘ P.t) ((P.x g).map q)
  have di (g) : x g = 1 ↔ P.IsOneMod 𝔞 g := by
    change (P.x g).map q = 1 ↔ _
    rw [← Matrix.map_one q q.map_zero q.map_one, ← Matrix.ext_iff]
    exact forall₂_congr fun _ _ => Ideal.Quotient.eq
  replace pw (g) : x (g ^ p ^ e) = 1 := (di _).2 fun a b => op (pw g e a b)
  let r := MonoidHom.toHomUnits ⟨⟨x, by simpa using pw 1⟩, fun a b => by simp only [x, mul, map_orderMul, Ot.of_algebraMul]⟩
  have inj : Injective fun u : r.range => u.1.1 := Units.val_injective.comp Subtype.val_injective
  refine ⟨r.range, _, inferInstance, r.rangeRestrict, r.rangeRestrict_surjective.forall.2 fun g => ⟨e, (map_pow ..).symm.trans (inj (pw g))⟩,
    (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, fun g => inj.eq_iff.symm.trans (di g)⟩
  filter_upwards [Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => isCont_iff_of_finite.1 (h.cont a b) e g] with u hu
  refine inj (congrArg (Ot.of _) (Matrix.ext fun a b => Ideal.Quotient.eq.2 (op ?_)))
  simpa [ringJacobson_eq_maximalIdeal] using hu a b

end ArtinAllFields.EF.MC.InducedClasses
