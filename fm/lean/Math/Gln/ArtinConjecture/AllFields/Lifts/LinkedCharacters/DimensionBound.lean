import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.RankStep
noncomputable section
namespace ArtinAllFields.GaloisLifts.LinkedCharacters
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev CyclicPatchedModules MovedPoints
open scoped PolarWords LocalRingTheory
open Ideal (span span_insert span_singleton_le_iff_mem)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O} {𝔯 : Ideal R}

theorem sup_congr {a b : R} (h : a - b ∈ 𝔯) : 𝔯 ⊔ span {a} = 𝔯 ⊔ span {b} := by above I; exact and_congr_right (LocalRingTheory.mem_congr h I)

theorem sup_congr₂ {a b c : R} (h : a - b ∈ 𝔯 ⊔ span {c}) : 𝔯 ⊔ span {c, a} = 𝔯 ⊔ span {c, b} := by simp only [span_insert, ← sup_assoc, sup_congr h]

theorem q_mem (a b : R) : a + F.q * b - a ∈ 𝔯 ⊔ span {(p : R)} := by
  obtain ⟨k, k0, hk⟩ := F.q_spec
  rw [add_sub_cancel_left, hk, Nat.cast_pow]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ OneModule₂.self_mem k k0)

variable [IsCNL R] [IsCNL R'] [PComplete p R]

variable (𝔯) in
structure RegularDerivativeZeroCondition (ν : Iwasawa R S.LevelClassGroup) : Prop where
  reg : Reg (𝔯 ⊔ span {(p : R)}) (S.int ν 1)
  un : ∃ a ∈ S.U, IsUnit (S.der ν (S.kummerClass a))
  ne : S.int ν F.dε ∉ 𝔯 ⊔ span {(p : R), S.int ν 1}
  mem : S.int ν F.dε ∈ maximalIdeal R

variable [FFinite p R] [FFinite p R'] {e : ℕ → Bool} {y : (ℕ → Iwasawa O Γ) →+* R} {B : Ideal R} {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} {ν : Iwasawa R S.LevelClassGroup}
  {val : (ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) → R} {δ : S.Tor (n + 2) →ₜ* Γ} {y₀ : Pt O (S.Tor (n + 1)) R'} {ι : R' →+* R} {𝔞₀ : Ideal R'}
  (d : RegularDerivativeZeroCondition 𝔯 ν) (o : IsOverStalk δ (base y) y₀ ι) (cyc : IsCyc S y₀ 𝔞₀) (h𝔯 : 𝔯 = 𝔞₀.map ι ⊔ LocalRingTheory.AugmentationIdeal₃ (LocalRingTheory.onU δ (base y)))
include o cyc h𝔯

theorem cm_mod : IsCM (R ⧸ 𝔯 ⊔ span {(p : R)}) := OneModule₂.cm_down (by simpa [h𝔯] using o.stalkOverLowerTorus_of_isOverStalk.rel.reg cyc.reg) (h𝔯 ▸ o.stalkOverLowerTorus_of_isOverStalk.rel.cm_sup cyc.cm cyc.ne)

theorem exists_flat : ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G) (k : G →* S.Tor (n + 2)),
    (∀ L, Reg (𝔯 ⊔ span {(p : R)}) L → FlatOver (𝔯 ⊔ span {L}) (((LocalRingTheory.ch (base y)).comp δ.toMonoidHom).comp k)) ∧
    ∀ t, IsOfFinOrder t → ∃ g, (k g / t) ^ F.q = 1 ∧ LocalRingTheory.ch (base y) (δ (k g)) - LocalRingTheory.ch (base y) (δ t) ∈ 𝔯 := by
  obtain ⟨σ, mσ, ord, -⟩ := o.1.exists_root
  have hσ := (Subgroup.orderOf_mk σ mσ).trans ord
  replace ord := ord ▸ pow_orderOf_eq_one σ
  obtain ⟨G, _, k, hk⟩ := LocalRingTheory.exists_isDiagonalComplement o.1 hσ n
  obtain ⟨s, s1, hs⟩ := hk.succ o.1 hσ
  have := hk.finite; have := hs.finite; have := LocalRingTheory.q_ne F
  have pg := (LocalRingTheory.isPGroup _ fun g e => hs.inj g 1 (one_mem _) (congrFun e)).of_injective (.inl _ _) (Prod.mk_left_injective _)
  have fl := o.stalkOverLowerTorus_of_isOverStalk.flatOver ((hk.torsFlat _ _).1 cyc.flat)
  rw [← h𝔯] at fl
  have := Fintype.ofFinite (CommGroup.torsion S.LevelClassGroup × G)
  refine ⟨_, _, this, _, fun L => LocalRingTheory.flatOver_sup_span_of_regular Fact.out o.stalkOverLowerTorus_of_isOverStalk.tower.p_mem pg fl, fun t f => ?_⟩
  generalize (LocalRingTheory.lastTors S (n + 1)).coprod ((S.trunc (n + 1)).toMonoidHom.comp k) = κ at hs ⊢
  obtain ⟨⟨g, m⟩, a, ha, e⟩ := hs.surj t f.apply
  have fa : IsOfFinOrder a := inv_mul_eq_of_eq_mul (e 0) ▸ (((κ.coprod s).isOfFinOrder (isOfFinOrder_of_finite _)).apply 0).inv.mul (f.apply 0)
  obtain ⟨j, rfl⟩ := LocalRingTheory.exists_pow o.1 hσ ha fa
  let ψ := (Ideal.Quotient.mk 𝔯).toMonoidHom.comp ((LocalRingTheory.ch (base y)).comp δ.toMonoidHom)
  let N := (powMonoidHom F.q).ker ⊓ ψ.ker
  have a : S.emb (Fin.last _) σ ∈ N := ⟨by simp [-map_pow, ← map_pow, ord], Ideal.Quotient.eq.2 (h𝔯.ge (Ideal.mem_sup_right (LocalRingTheory.sub_one_mem_augmentationIdeal (LocalRingTheory.onU δ (base y)) ⟨σ, mσ⟩)))⟩
  have b : S.trunc _ (fun _ => σ) ∈ N := by
    have z : (fun _ => σ : S.Tor (n + 1)) ^ F.q = 1 := funext fun _ => ord
    obtain ⟨f, -, hf⟩ := cyc.flat
    specialize hf ⟨_, isOfFinOrder_iff_pow_eq_one.2 ⟨_, (LocalRingTheory.q_ne F).pos, z⟩⟩
    rw [(QuotientGroup.eq_one_iff _).2 (by exact ⟨σ, mσ, rfl⟩), ← MonoidAlgebra.one_def, f.map_one] at hf
    have := Ideal.mem_map_of_mem ι (show LocalRingTheory.ch y₀ (fun _ => σ) - 1 ∈ 𝔞₀ from Ideal.Quotient.eq.1 hf.symm)
    rw [map_sub, map_one, o.stalkOverLowerTorus_of_isOverStalk.tower.comm] at this
    exact ⟨by simp [-map_pow, ← map_pow, z], Ideal.Quotient.eq.2 (h𝔯.ge (Ideal.mem_sup_left this))⟩
  have c : (fun _ => σ) ∈ N := Set.mem_of_eq_of_mem (funext fun i => by cases i using Fin.lastCases <;> simp [Sd.emb_apply, Sd.trunc_apply]) (N.mul_mem a b)
  have : κ g / t ∈ N := by
    rw [show t = κ g * s m * (fun _ => σ) ^ j from funext e, mul_assoc, div_mul_cancel_left, show m = .ofAdd 1 ^ m.toAdd.val by rw [← ofAdd_nsmul]; simp, map_pow, s1]
    exact inv_mem (mul_mem (pow_mem a _) (pow_mem c _))
  exact ⟨g, this.1, Ideal.Quotient.eq.1 (ψ.div_mem_ker_iff.1 this.2)⟩

include d

theorem RegularDerivativeZeroCondition.simple {s : S.U} (hs : orderOf s = F.q) {X : Type} (σ : X) (L L' : R) (dL : X → R) (e : L - S.int ν 1 ∈ 𝔯 ⊔ span {(p : R)})
    (e' : ∀ I : Ideal R, L' ∈ I ↔ S.int ν F.dε ∈ I) (hσ : dL σ - S.der ν (S.kummerClass s) ∈ 𝔯) (un : ∃ a, IsUnit (dL a)) : CyclicPatchedModules.IsSimple p σ 𝔯 L L' dL := by
  replace o := o.stalkOverLowerTorus_of_isOverStalk
  have k (I) (le : 𝔯 ≤ I) (hp : (p : R) ∈ I) := (LocalRingTheory.mem_congr hσ I le).trans (LocalRingTheory.der_root o.1 ν hp hs)
  refine ⟨h𝔯 ▸ o.rel.cm_sup cyc.cm cyc.ne, by simpa [h𝔯] using o.rel.reg cyc.reg, fun z h => d.reg z ?_, un.imp fun a u => ⟨?_, u⟩, ?_, ?_⟩
  · exact OneModule₂.mem_eq (Ideal.sub_mem _ h (Ideal.mul_mem_right z _ e)) (by ring)
  · rintro rfl; exact (k _ (h𝔯.le.trans (sup_le (o.map_le cyc.ne) o.le)) o.tower.p_mem).2 d.mem u
  · rw [e', sup_congr₂ e]; exact d.ne
  · above I
    exact and_congr_right fun a => and_congr_right fun b => by rw [e', k I a b]

set_option maxHeartbeats 800000 in
theorem RegularDerivativeZeroCondition.first (H : Pa.Imports) (he : e (n + 1) = true) (hw : ∀ m, AllLetters (w m))
    (po : ∀ m, ∃ l ∈ w m, Kills (span {(p : Iwasawa O Γ)}) (δ.comp (S.glob (Fin.last _))) l) (hp : (p : R) ∈ B) (hI : LocalRingTheory.AugmentationIdeal₃ (LocalRingTheory.onU δ (base y)) ≤ B)
    (res : Res Pa (δ.comp (S.trunc _)) (S.ends e _) y B (fun m => Pa.down δ (n + 1) (w m)) (𝔞₀.map ι) val)
    (hν : ∀ f, S.IsFn f → val (fun _ => [divBy O (δ.comp (S.glob (Fin.last _))) f]) - S.int ν f ∈ 𝔞₀.map ι) {L} (eL : L = S.int ν 1 + F.q * S.int ν F.dε) :
    ∃ (𝔞 v : _) (c : Oˣ) (σ : S.U), orderOf σ = F.q ∧ OperatorCalculus.Defines y (maximalIdeal R) (Pa.onSeq δ e w) (topDeg F (n + 2)) 𝔞 v ∧
      (∀ a ∈ S.U, LocalRingTheory.ch (base y) (δ fun _ => a) - 1 ∈ 𝔞) ∧
      (∃ a γ, 𝔞 ⊔ span {LocalRingTheory.onU δ (base y) a - 1} = 𝔯 ⊔ span {L} ∧ LocalRingTheory.onU δ (base y) σ - 1 - (LocalRingTheory.onU δ (base y) a - 1) * γ ∈ 𝔞 ∧
        𝔯 ⊔ span {(p : R), S.int ν 1} ⊔ span {γ} = 𝔯 ⊔ span {(p : R), S.int ν 1} ⊔ span {S.int ν F.dε}) ∧
      (∀ f, (∀ m, AllLetters (f m)) → v (Pa.onSeq δ e f) - y (fun m => algebraMap O _ c ^ (f m).length) * val (fun m => Pa.down δ (n + 1) (f m)) ∈ 𝔯 ⊔ span {L}) ∧
      (CyclicPatchedModules.IsThin p 𝔯 𝔞 (S.int ν 1) → MovedPoints.Cut y B (Pa.onSeq δ e w) (topDeg F (n + 2)) 𝔞 v ∧ IsCyc S ((base y).pull δ) 𝔞 ∧
        CyclicPatchedModules.IsStep p F.q (fun a => LocalRingTheory.onU δ (base y) a - 1) σ 𝔯 𝔞 L (S.int ν F.dε) fun a => S.der ν (S.kummerClass a)) := by
  obtain ⟨r, b₀, Φ, hb, sp, la, ⟨Z, bd, z1, z2⟩, bdry, -⟩ := (H.ample o.1 Γ).framed δ o.par e
  obtain ⟨b, bas, rfl⟩ := LocalRingTheory.exists_bas hb
  have := FFinite.of_completeNoetherianLocal p O
  obtain ⟨c, hc⟩ := bdry S le_rfl
  have tl : shift (δ.comp (S.glob (Fin.last _))) (Pa.katz S) = Pa.tail δ le_rfl (n + 1) := by
    rw [PolarWords.tail_succ Pa δ le_rfl le_rfl, PolarWords.tail_top, one_mul, PolarWords.comp_lower]
  rw [PolarWords.comp_lower] at hc
  rw [tl] at z1 hc
  obtain ⟨z, ze, pol, zX, zE⟩ := exists_zeta la _ ((Pa.ch (δ.comp (S.trunc _))).Z _ S) _ z1 z2 hw fun m =>
    (po m).imp fun l h => ⟨h.1, h.2.1, fun j hj => Ideal.mem_sup_left (h.2.2 j hj)⟩
  obtain ⟨v, cut, hv⟩ := res
  have cE : MovedPoints.Cut y B (End.of z.onE) (topDeg F (n + 1)) (𝔞₀.map ι) v := by rw [zE]; exact cut_sq.2 cut
  simp only [hv, show ∀ l, (Pa.ch (δ.comp (S.trunc _))).word (S.ends e _) [l] = _ from fun l => on_one (l := l)] at hν
  have le := le_sup_left.trans h𝔯.ge
  have yu (g) : y (fun _ => of O g - 1) = LocalRingTheory.ch (base y) g - 1 := ((base y).map_sub _ 1).trans (by rw [map_one]; rfl)
  let u (a) (_ : ℕ) := of O (δ (S.emb (Fin.last _) (b a))) - 1
  have hu : y ∘ u = fun i => LocalRingTheory.onU δ (base y) (b i) - 1 := funext fun _ => yu _
  obtain ⟨V, dV, h, hZ, hdZ⟩ : ∃ V dV, (frame Φ).Laws p u (F.d * (n + 1 : ℕ)) V dV ∧ (∀ s, v (V s) - S.int ν (fun g => if s = e (n + 1) then 1 else F.ε g) ∈ 𝔯) ∧
      ∀ a, v (dV a) - S.der ν (S.kummerClass (b a)) ∈ 𝔯 :=
    ⟨_, _, laws la, fun s => le <| hν _ (by split_ifs; exacts [isFn_one, by simp only [F.ε_eq]; exact isFn_one.add (isFn_dε.smul _)]),
      fun a => le <| hν _ (isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU o.1.hypU (b a).2).1)⟩
  have ov := o.stalkOverLowerTorus_of_isOverStalk
  have := LocalRingTheory.loc_quot (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (ov.map_le cyc.ne))
  have lin := bas.lin o.1 ν (I := maximalIdeal R) ov.tower.p_mem _ ov.le ov.rel.ne fun a => sup_le (ov.map_le cyc.ne) ov.le (h𝔯.le (hdZ a))
  have hε : S.int ν (fun g => F.ε g) = L := by
    rw [show (fun g => (F.ε g : ℤ_[p])) = 1 + (F.q : ℤ_[p]) • F.dε from funext F.ε_eq, isFn_one.int_add ν (isFn_dε.smul _), isFn_dε.int_smul, map_natCast, eL]
  simp [he, hε, show S.int ν (fun _ => 1) = S.int ν 1 from rfl] at hZ
  have L1 : L - S.int ν 1 ∈ 𝔯 ⊔ span {(p : R)} := eL ▸ q_mem _ _
  have V1 := Ideal.add_mem _ (Ideal.mem_sup_left hZ.1) L1
  rw [sub_add_sub_cancel] at V1
  obtain ⟨a, ha, un⟩ := d.un
  have si := d.simple o cyc h𝔯 bas.order 0 _ _ (fun a => v (dV a)) V1 (fun I => I.neg_mem_iff) (hdZ 0) (by
    by_contra! k
    obtain ⟨c, -, e⟩ := lin ⟨a, ha⟩
    exact (LocalRingTheory.mem_congr e _ le_rfl).2 (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (k i)) un)
  have U := ov.units bas hu o.stalk.flat
  obtain ⟨𝔞, v', df, fi, bv, st⟩ := h.step (isSplit sp) ze pol (.of_comp o.stalk.etale (.pi p _ ℕ)) U cE.1 cE.2
    (ov.units_quot bas 𝔞₀ hu (LocalRingTheory.reg_flat ov.flat_cm.1 cyc.reg)) (h𝔯.trans (congrArg _ (ov.span_eq bas hu).symm)) si
    (OneModule₂.mem_eq (𝔯.sub_mem hZ.2 hZ.1) (by rw [eL]; ring))
  rw [show topDeg F (n + 1) - F.d * (n + 1 : ℕ) = topDeg F (n + 2) by simp [topDeg, Nat.choose_succ_succ (n + 1)]; ring] at st df
  rw [hu] at st U fi
  have cen (a) (ha : a ∈ S.U) : LocalRingTheory.ch (base y) (δ fun _ => a) - 1 ∈ 𝔞 := by
    rw [← yu]; exact defines_const df (((H.ample o.1 Γ).basic δ _ (isSupport_ends e)).central a ha)
  refine ⟨𝔞, v', c, b 0, bas.order, by rwa [zX, defines_sq] at df, cen, ?_, fun f hf => ?_, fun thin => ?_⟩
  · obtain ⟨i, -, un⟩ := si.unit
    obtain ⟨γ, k⟩ := LocalRingTheory.first_gen fi un (fi.u_mem 0)
    exact ⟨b i, γ, (fi.quot i un).trans (sup_congr hZ.1), k, by rw [← sup_congr₂ V1, ← LocalRingTheory.first_gamma fi un si k, Ideal.span_singleton_neg]⟩
  · obtain ⟨g, g1, g2, g3⟩ := exists_bdry la _ ((Pa.ch (δ.comp (S.trunc _))).Z _ S) _ hc hf
    have := bv g g1
    rw [g2, g3, sup_congr hZ.1] at this
    rw [hv]
    exact SModEq.sub_mem.1 ((SModEq.sub_mem.2 this).trans (SModEq.sub_mem.2 (Ideal.mem_sup_left (le (defines_smul cut.2 _ _)))))
  obtain ⟨one, st⟩ := st (.inl (by rwa [CyclicPatchedModules.IsThin, sup_congr₂ V1]))
  have cX : MovedPoints.Cut y B (End.of z.onX) _ 𝔞 v' := ⟨one, df, (h.riesz (isSplit sp) ze pol (fun a ha => ⟨1, by
    rw [pow_one]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (sup_le (c := B.comap y) ?_ (Ideal.span_le.2 (Set.range_subset_iff.2 fun a => ?_)) ha)
    · rwa [span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    · exact Ideal.mem_comap.2 (Set.mem_of_eq_of_mem (yu _) (LocalRingTheory.AI_le_iff_sub_one_mem.1 hI (b a)))⟩) cE.3).1⟩
  rw [zX, cut_sq] at cX
  have := LocalRingTheory.step_congr (st.reindex U.toIsRoot si (u' := fun a => LocalRingTheory.onU δ (base y) a - 1) (σ' := b 0) (dL' := fun a => S.der ν (S.kummerClass a)) rfl
    (bas.lin o.1 ν (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _))) _ (le_sup_of_le_left (le_sup_right.trans h𝔯.ge)) ov.rel.ne
      fun a => Ideal.mem_sup_left (hdZ a))) hZ.1 fun I => I.neg_mem_iff
  exact ⟨cX, ov.isCyc cyc h𝔯 bas.order (d.simple o cyc h𝔯 bas.order (b 0) _ _ (fun a => S.der ν (S.kummerClass a)) L1 (fun _ => .rfl) (by simp) ⟨⟨a, ha⟩, un⟩) this cen, this⟩

end ArtinAllFields.GaloisLifts.LinkedCharacters
