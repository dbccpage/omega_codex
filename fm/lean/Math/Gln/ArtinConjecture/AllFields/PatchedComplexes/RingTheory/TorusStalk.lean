import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.CohenMacaulayFlatness
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.DirectFactor
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.UnitBases
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Lowering
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.LocalRingTheory
open ArtinSoluble ArtinSoluble.CA IsLocalRing Fld.Lev Ideal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N r : ℕ} {O Γ R R₀ G : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R₀] [CommGroup G]

scoped macro "above " I:ident : tactic => `(tactic| (
  refine eq_of_forall_ge_iff fun $I => ?_
  simp only [span_insert, sup_le_iff, span_singleton_le_iff_mem]))

theorem mem_congr {𝔯 : Ideal R} {a b : R} (h : a - b ∈ 𝔯) (I) (le : 𝔯 ≤ I) : a ∈ I ↔ b ∈ I := by
  rw [← Quotient.eq_zero_iff_mem, Ideal.Quotient.eq.2 (le h), Quotient.eq_zero_iff_mem]

theorem reg_flat {f : R₀ →+* R} (fl : f.Flat) {I : Ideal R₀} {n : ℕ} (h : Reg I n) : Reg (I.map f) n := by
  algebraize [f]
  rw [← map_natCast f]
  exact fun _ => FlatColon.mem h

theorem reg_iwasawa : Reg ⊥ (p : Iwasawa O Γ) := by
  rw [← map_natCast (algebraMap O _)]
  exact (Iwasawa.algebraMap_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (NeZero.ne (p : O)))).1

omit [Fact p.Prime] in
theorem step_congr {X : Type} {q} {u dL : X → R} {σ 𝔯 𝔞 L L' M M'} (h : IsStep p q u σ 𝔯 𝔞 L L' dL) (e : L - M ∈ 𝔯)
    (e' : ∀ I : Ideal R, L' ∈ I ↔ M' ∈ I) : IsStep p q u σ 𝔯 𝔞 M M' dL := by
  have k := mem_congr e
  refine ⟨⟨h.u_mem, fun a u => (h.quot a u).trans ?_, fun a b γ m => Eq.le (α := Ideal R) ?_ (h.law a b γ m)⟩, h.cm, h.reg_p, h.free, h.pair,
    fun a γ u m => .trans ?_ ((h.gamma a γ u m).trans ?_)⟩
  all_goals above I; have := k I; have := e' I; tauto

variable [IsCNL R] [PComplete p R] [IsCNL R₀]

theorem isRoot (χ : S.U →* R) {σ : S.U} (h : orderOf σ = F.q) : IsRoot p F.q (χ σ - 1) :=
  ⟨Fact.out, F.odd, let ⟨n, h, e⟩ := F.q_spec; ⟨n - 1, by rwa [Nat.sub_add_cancel h]⟩, PComplete.mem_maximalIdeal p R,
    by rw [add_sub_cancel, ← χ.map_pow, ← h, pow_orderOf_eq_one, χ.map_one]⟩

section
variable (hS : S.Ample) (μ : Iwasawa R S.LevelClassGroup) {I : Ideal R} (hp : (p : R) ∈ I)
include hS hp

theorem der_kum_mul_sub_add_mem (a b : S.U) : S.der μ (S.kummerClass (a * b).1) - (S.der μ (S.kummerClass a) + S.der μ (S.kummerClass b)) ∈ I := by
  have hU := Fld.Lev.Ample.hypU hS
  rw [Subgroup.coe_mul, BaseChange₃.kummerClass_mul_of_hypU hU a.2 b.2]
  exact mem_of_dvd _ (der_add μ (BaseChange₃.isKummer_kummerClass_of_hypU hU a.2).1 (BaseChange₃.isKummer_kummerClass_of_hypU hU b.2).1) hp

theorem der_root {σ : S.U} (h : orderOf σ = F.q) : S.der μ (S.kummerClass σ) ∈ I ↔ S.int μ F.dε ∈ I := by
  obtain ⟨s, hs, o, -, e, -⟩ := Fld.Lev.Ample.exists_root hS
  let φ : S.U →* Multiplicative (R ⧸ I) := .mk' (fun a => .ofAdd (Ideal.Quotient.mk I (S.der μ (S.kummerClass a)))) fun a b =>
    Ideal.Quotient.eq.2 (der_kum_mul_sub_add_mem hS μ hp a b)
  have k (a : S.U) : φ a = 1 ↔ S.der μ (S.kummerClass a) ∈ I := Quotient.eq_zero_iff_mem
  have H {a b : S.U} (ha : orderOf a = F.q) (hb : orderOf b = F.q) (z : φ a = 1) : φ b = 1 := by
    obtain ⟨n, hn⟩ := exists_pow hS ha b.2 (finOrder ((Subgroup.orderOf_coe b).trans hb))
    rw [← show a ^ n = b from Subtype.ext hn, φ.map_pow, z, one_pow]
  rw [← Subgroup.orderOf_mk s hs] at o
  rw [← k, Iff.intro (H h o) (H o h), k, e]
  exact mem_congr (mem_of_dvd _ ((isFn_val S.σ_mem).p_dvd_int_sub μ isFn_dε fun g => (map_natCast _ _).trans (ZMod.natCast_zmod_val _)) hp) _ le_rfl

theorem Bas.lin {b : Fin (r + 1) → S.U} (hb : Bas p F.q b) (χ : S.U →* R) (le : AugmentationIdeal₃ χ ≤ I) (ne : AugmentationIdeal₃ χ ≠ ⊤) {dL : Fin (r + 1) → R}
    (h : ∀ i, dL i - S.der μ (S.kummerClass (b i)) ∈ I) (a : S.U) :
    ∃ c : Fin (r + 1) →₀ R, χ a - 1 = c.sum (fun i x => x * (χ (b i) - 1)) ∧ S.der μ (S.kummerClass a) - c.sum (fun i x => x * dL i) ∈ I := by
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 <| hb.cocycle (PComplete.mem_maximalIdeal p R)
    (fun a => (χ a - 1, Ideal.Quotient.mk I (S.der μ (S.kummerClass a)))) (fun a c => ⟨χ a - 1, le_maximalIdeal ne (sub_one_mem_augmentationIdeal χ a), Prod.ext (by simp; ring)
      ((Quotient.eq_zero_iff_mem.2 (der_kum_mul_sub_add_mem hS μ hp a c)).trans (Quotient.eq_zero_iff_mem.2 (I.mul_mem_right _ (le (sub_one_mem_augmentationIdeal χ a)))).symm)⟩) a
  refine ⟨c, ?_⟩
  simp only [← Ideal.Quotient.eq] at h ⊢
  simpa [Prod.ext_iff, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, Algebra.smul_def, h] using e.symm
end

variable (δ : S.Tor (N + 1) →ₜ* Γ) (y : Pt O Γ R) (y₀ : Pt O (S.Tor N) R₀) (ι : R₀ →+* R)

def ch : Γ →* R := y.toMonoidHom.comp (Iwasawa.of O)
def onU : S.U →* R := (ch y).comp ((δ.comp (S.emb (Fin.last N))).toMonoidHom.comp S.U.subtype)

theorem map_IU_last_eq_AI : (S.GlobalCharacterIdeal O (Fin.last _)).map (y.pull δ) = AugmentationIdeal₃ (onU δ y) := by
  rw [Fld.Lev.GlobalCharacterIdeal, Pt.map_augIdeal, Set.image_image, Set.image_eq_range]
  simp only [Pt.chr_pull]
  rfl

structure Ov : Prop where
  full : S.Ample
  par : IsPar δ
  tower : Tower p (ch y) (ch y₀) ι (δ.comp (S.trunc N)).toMonoidHom
  loc : IsLocalHom ι
  le : AugmentationIdeal₃ (onU δ y) ≤ maximalIdeal R

variable {δ y y₀ ι}
namespace Ov
variable (o : Ov δ y y₀ ι)
include o

theorem extend (c : S.H →* G) : ∃ c' : Γ →* G, (∀ t, c' (δ (S.trunc N t)) = 1) ∧ ∀ a, c' (δ (S.emb (Fin.last N) a)) = c a :=
  let ⟨ρ, h⟩ := o.par
  ⟨c.comp ((Pi.evalMonoidHom _ (Fin.last N)).comp ρ.toMonoidHom), by simp [h, Sd.trunc_apply, Sd.emb_apply]⟩

theorem map_le {𝔠 : Ideal R₀} (ne : 𝔠 ≠ ⊤) : 𝔠.map ι ≤ maximalIdeal R :=
  have := o.loc
  (map_mono (le_maximalIdeal ne)).trans (map_maximalIdeal_le ι)

theorem tors_le : (tors O Γ).map y ≤ ((maximalIdeal R₀).map ι).radical := by
  rw [tors, y.map_augIdeal, span_le]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) ha
  exact ⟨p ^ n, root_mem Fact.out (map_natCast ι p ▸ mem_map_of_mem ι fun u => o.tower.p_mem (map_natCast ι p ▸ u.map ι))
    (by rw [← Units.val_pow_eq_pow_val, ← y.chr.map_pow, hn]; simp)⟩

section
variable {b : Fin (r + 1) → S.U} (hb : Bas p F.q b) (𝔠 : Ideal R₀) {u : Fin (r + 1) → R} (hu : u = fun i => onU δ y (b i) - 1)
include hb hu

theorem span_eq : span (Set.range u) = AugmentationIdeal₃ (onU δ y) := by
  subst hu
  refine le_antisymm (AI_le_iff_sub_one_mem.2 fun _ => sub_one_mem_augmentationIdeal _ _) (AI_le_iff_sub_one_mem.2 (hb.cocycle o.tower.p_mem (fun a => onU δ y a - 1) fun a c => ?_))
  exact ⟨_, o.le (sub_one_mem_augmentationIdeal _ a), by simp; ring⟩

theorem u_mem (a) : u a ∈ maximalIdeal R := o.le ((o.span_eq hb hu).le (subset_span ⟨a, rfl⟩))

theorem dvd {J a} (ha : a ∉ J) {k} (hk : a = 0 → F.q = p ^ k) {I} (hI : I = 𝔠.map ι ⊔ OneModule₂.PrimeParameterIdeal p u J) {z} (hz : u a * z ∈ I) :
    Ideal.Quotient.mk I (u a) ^ (p ^ k - 1) ∣ Ideal.Quotient.mk I z := by
  subst hu
  obtain ⟨c, c1, c2⟩ := hb.dual a k hk
  obtain ⟨ρ, hρ⟩ := exists_retraction (Fld.Lev.Ample.hypU o.full)
  obtain ⟨c', e1, e2⟩ := o.extend (c.comp ρ)
  replace e2 (a : S.U) := (e2 a).trans (congrArg c (hρ a))
  refine o.tower.ann (𝔠 := 𝔠 ⊔ span {(p : R₀)}) (j := fun i : J => δ (S.emb (Fin.last N) (b i))) ?_
    (hI.ge (mem_sup_right (mem_sup_left (mem_span_singleton_self _)))) c' e1 (fun i => (e2 _).trans (c2 _ fun e => ha (e ▸ i.2))) ((e2 _).trans c1) hz
  rw [hI, Ideal.map_sup, map_span, Set.image_singleton, map_natCast, sup_assoc, OneModule₂.PrimeParameterIdeal, Set.image_eq_range]
  rfl

theorem reg {J a} (ne : a ≠ 0) (ha : a ∉ J) : Reg (𝔠.map ι ⊔ OneModule₂.PrimeParameterIdeal p u J) (u a) := fun z hz => by
  refine Quotient.eq_zero_iff_mem.1 (IsHausdorff.haus' (I := maximalIdeal R) _ fun k => SModEq.zero.2 ?_)
  obtain ⟨w, e⟩ := (pow_dvd_pow _ (Nat.le_sub_one_of_lt (k.lt_pow_self (Fact.out : p.Prime).one_lt))).trans (o.dvd hb 𝔠 hu ha (absurd · ne) rfl hz)
  rw [e, ← RingHom.map_pow, ← Quotient.algebraMap_eq, ← Algebra.smul_def]
  exact Submodule.smul_mem_smul (pow_mem_pow (o.u_mem hb hu a) k) trivial

theorem free {J} (ha : 0 ∉ J) : Ann (𝔠.map ι ⊔ OneModule₂.PrimeParameterIdeal p u J) (u 0) (u 0 ^ (F.q - 1)) := by
  obtain ⟨w, hw⟩ := OneModule₂.exists_norm (show IsRoot p F.q (u 0) from hu ▸ isRoot _ hb.order)
  refine OneModule₂.ann_mk (mem_of_dvd _ (a := (p : R)) ⟨-u 0 * w, by linear_combination hw⟩ (mem_sup_right (mem_sup_left (mem_span_singleton_self _)))) fun z hz => ?_
  obtain ⟨k, -, hk⟩ := F.q_spec
  obtain ⟨w, e⟩ := Ideal.Quotient.mk_surjective.exists.1 (o.dvd hb 𝔠 hu ha (fun _ => hk) rfl hz)
  exact ⟨w, Ideal.Quotient.eq.1 (by simp [e, hk])⟩

theorem units (fl : y.Flat) : IsUnits p F.q u 0 :=
  ⟨hu ▸ isRoot _ hb.order, o.u_mem hb hu, by simpa using reg_flat fl reg_iwasawa, fun J a h k => by simpa [OneModule₂.PrimeParameterIdeal] using o.reg hb ⊥ hu h k,
    fun J h => by simpa [OneModule₂.PrimeParameterIdeal] using o.free hb ⊥ hu h⟩

theorem units_quot [IsLocalRing (R ⧸ 𝔠.map ι)] (reg : Reg (𝔠.map ι) p) : IsUnits p F.q (Ideal.Quotient.mk (𝔠.map ι) ∘ u) 0 := by
  have h : IsRoot p F.q (u 0) := hu ▸ isRoot _ hb.order
  have m {x} (h : x ∈ maximalIdeal R) := (map_maximalIdeal_of_surjective _ (Ideal.Quotient.mk_surjective (I := 𝔠.map ι))).le (mem_map_of_mem _ h)
  refine ⟨⟨h.prime, h.odd, h.pow, m h.p_mem, by simpa using congrArg (Ideal.Quotient.mk (𝔠.map ι)) h.order⟩, fun a => m (o.u_mem hb hu a),
    (OneModule₂.reg_quot.1 reg).1, fun J a h k => ?_, fun J h => ?_⟩
  · simpa [OneModule₂.PrimeParameterIdeal, Ideal.map_sup, map_span, Set.image_image] using reg_sup.2 (o.reg hb 𝔠 hu h k)
  · simpa [OneModule₂.PrimeParameterIdeal, Ideal.map_sup, map_span, Set.image_image] using ann_sup.2 (o.free hb 𝔠 hu h)
end

variable [FFinite p R] [FFinite p R₀]

theorem exists_init : ∃ r : Γ →* S.Tor N, (∀ t, r (δ (S.trunc N t)) = t) ∧ ∀ a, r (δ (S.emb (Fin.last N) a)) = 1 :=
  let ⟨ρ, h⟩ := o.par
  ⟨.mk' (fun g i => ρ g i.castSucc) (by simp [funext_iff]), by simp [funext_iff, h, Sd.trunc_apply, Sd.emb_apply]⟩

theorem flat_cm : ι.Flat ∧ IsCM R := let ⟨r, h, _⟩ := o.exists_init; o.tower.flat_cm r h

theorem rel : Rel ι (AugmentationIdeal₃ (onU δ y)) := by
  obtain ⟨r, r1, r2⟩ := o.exists_init
  have ne := ne_top_of_le_ne_top IsPrime.ne_top' o.le
  have := loc_quot ne
  let j := (δ.comp (S.emb (Fin.last N))).toMonoidHom.comp S.U.subtype
  have : IsClosed (j.range : Set Γ) := (isCompact_range (IsFiniteZpModule.continuous (p := p) j)).isClosed
  let π := Ideal.Quotient.mk (AugmentationIdeal₃ (onU δ y))
  have t : Tower p (QuotientGroup.lift j.range (π.toMonoidHom.comp (ch y)) (by rintro _ ⟨a, rfl⟩; exact Ideal.Quotient.eq.2 (sub_one_mem_augmentationIdeal (onU δ y) a)))
      (ch y₀) (π.comp ι) ((QuotientGroup.mk' _).comp (δ.comp (S.trunc N)).toMonoidHom) :=
    ⟨patch_quot o.tower.up j (QuotientGroup.mk'_surjective j.range) (by simp) fun _ => rfl, o.tower.down,
      fun t => congrArg π (o.tower.comm t), (map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective).le (mem_map_of_mem π o.tower.p_mem)⟩
  have := t.flat_cm (QuotientGroup.lift _ r (by rintro _ ⟨a, rfl⟩; exact r2 a)) r1
  exact ⟨o.loc, ne, this.1, this.2⟩

theorem height {b : Fin (r + 1) → S.H} (hb : S.IsUBasis b) {𝔠 : Ideal R₀} (ne : 𝔠 ≠ ⊤) (reg : Reg 𝔠 p) :
    (𝔠.map ι ⊔ AugmentationIdeal₃ (onU δ y)).height = (𝔠.map ι).height + r := by
  obtain ⟨fl, cm⟩ := o.flat_cm
  obtain ⟨b, hb, -⟩ := exists_bas hb
  obtain ⟨u, hu⟩ : ∃ u, u = fun i => onU δ y (b i) - 1 := ⟨_, rfl⟩
  have hp := o.tower.p_mem
  have H (J : Finset (Fin (r + 1))) (h : 0 ∉ J) : (𝔠.map ι ⊔ OneModule₂.PrimeParameterIdeal p u (insert 0 J)).height = (𝔠.map ι).height + J.card + 1 := by
    induction J using Finset.induction with
    | empty =>
      rw [OneModule₂.PJ_insert_eq_sup_span, ← sup_assoc, height_eq_inf_minimalPrimes, min_sup, ← height_eq_inf_minimalPrimes]
      · simpa [OneModule₂.PJ_empty_eq_span] using height_reg (o.map_le ne) hp (reg_flat fl reg)
      · exact (span_singleton_le_iff_mem _).2 ⟨F.q - 1 + 1, by rw [pow_succ']; exact OneModule₂.ann_mul (o.free hb 𝔠 hu h)⟩
    | insert a J ha ih =>
      rw [Finset.mem_insert, not_or, eq_comm] at h
      rw [Finset.coe_insert, Set.insert_comm, OneModule₂.PJ_insert_eq_sup_span, ← sup_assoc, height_reg _ (o.u_mem hb hu a) (o.reg hb 𝔠 hu h.1 (by simp [h.1, ha])), ih h.2]
      · simp [ha, add_assoc]
      · exact sup_le (o.map_le ne) (OneModule₂.primeParameterIdeal_le_span_sup_span.trans (sup_le ((span_singleton_le_iff_mem _).2 hp) ((o.span_eq hb hu).le.trans o.le)))
  have := H (Finset.univ.erase 0) (by simp)
  rw [← Finset.coe_insert, Finset.insert_erase (by simp), Finset.coe_univ, OneModule₂.PJ_univ_eq_sup_span_range, o.span_eq hb hu, ← sup_assoc, sup_right_comm,
    height_reg (sup_le (o.map_le ne) o.le) hp (by simpa using o.rel.reg reg)] at this
  simpa using ENat.add_left_injective_of_ne_top ENat.one_ne_top this

theorem flatOver {𝔠 : Ideal R₀} {k : G →* S.Tor N} (h : FlatOver 𝔠 ((ch y₀).comp k)) :
    FlatOver (𝔠.map ι ⊔ AugmentationIdeal₃ (onU δ y)) (((ch y).comp δ.toMonoidHom).comp ((lastTors S N).coprod ((S.trunc N).toMonoidHom.comp k))) := by
  obtain ⟨f, fl, hf⟩ := flatOver_iff.1 h
  obtain ⟨g, gl, hg⟩ := o.rel.flat_sup 𝔠
  obtain ⟨c, hc⟩ : ∃ c : S.LevelClassGroup →* CommGroup.torsion S.LevelClassGroup, ∀ t : CommGroup.torsion S.LevelClassGroup, c t = t :=
    let ⟨_, e, h⟩ := IsFiniteZpModule.exists_equiv (p := p) S.LevelClassGroup
    ⟨(MonoidHom.fst _ _).comp e.toMonoidHom, fun t => congrArg Prod.fst (e.symm_apply_eq.1 (h t)).symm⟩
  obtain ⟨c', e1, e2⟩ := o.extend (c.comp S.art.toMonoidHom)
  obtain ⟨τ, t1, t2, t3⟩ := o.tower.graded_quot (I := 𝔠.map ι ⊔ AugmentationIdeal₃ (onU δ y)) (j := fun a : S.U => δ (S.emb (Fin.last N) a)) rfl
    (isPGroup (CommGroup.torsion S.LevelClassGroup).subtype (by simp)) c' e1 fun a => by simp [e2, S.mem_U.1 a.2]
  generalize 𝔠.map ι ⊔ AugmentationIdeal₃ (onU δ y) = I at *
  let χ := (Ideal.Quotient.mk I).toMonoidHom.comp (((ch y).comp δ.toMonoidHom).comp (lastTors S N))
  have := flat_of_graded (fl.comp gl) χ τ t1 (fun c => by
    obtain ⟨a, e⟩ := Ideal.Quotient.mk_surjective (f c)
    rw [RingHom.comp_apply, ← e, hg, t2]) (fun t => by simp [χ, t3, lastTors_apply, e2, (Fld.Lev.Ample.hypU o.full).artin_section, hc])
    (φ := MonoidAlgebra.liftNCRingHom (g.comp f) χ fun _ _ => .all _ _) (by simp)
  exact flatOver_iff.2 ⟨_, .comp (.of_bijective (f := MonoidAlgebra.curryRingEquiv.toRingHom) (RingEquiv.bijective _)) this,
    fun ⟨a, b⟩ => by simp [χ, hf, hg, o.tower.comm, mul_comm]⟩

end Ov
end ArtinAllFields.CyclicPatchedModules.LocalRingTheory
