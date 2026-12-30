import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Divisor
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.Sh
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
open Sheet hiding IsCoord ev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} {A R R' Γ : Type} [CommRing A] [CommRing R] [CommRing R'] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
  {g : R →+* R'} {D D' : R → R'}

theorem der_comp (h : IsDer g D) (u : A →+* R) : IsDer (g.comp u) fun a => D (u a) := ⟨by simp [h.add], by simp [h.mul]⟩

theorem der_sub (h : IsDer g D) (h' : IsDer g D') : IsDer g fun a => D a - D' a :=
  ⟨fun a b => by rw [h.add, h'.add]; ring, fun a b => by rw [h.mul, h'.mul]; ring⟩

def firstOrderComap (h : IsDer g D) (K : Ideal R') : Ideal R where
  carrier := {r | g r ∈ K ∧ D r ∈ K}
  zero_mem' := by simp [h.zero]
  add_mem' a b := ⟨by rw [map_add]; exact K.add_mem a.1 b.1, by rw [h.add]; exact K.add_mem a.2 b.2⟩
  smul_mem' c _ a := ⟨by rw [smul_eq_mul, map_mul]; exact K.mul_mem_left _ a.1,
    by rw [smul_eq_mul, h.mul]; exact K.add_mem (K.mul_mem_left _ a.2) (K.mul_mem_right _ a.1)⟩

theorem der_dense (h : IsDer g D) {u : A →+* R} (z : ∀ a, D (u a) = 0) {I : Ideal A} (H : IsAdicComplete (I.map (g.comp u)) R') {b : R}
    (d : ∀ k : ℕ, ∃ c, IsUnit (u c) ∧ ∃ a, u c * b - u a ∈ I.map u ^ k) : D b = 0 := H.haus' _ fun k => by
  obtain ⟨c, hc, a, e⟩ := d k
  have le : I.map u ^ k ≤ firstOrderComap h (I.map (g.comp u) ^ k) := by
    rw [← Ideal.map_pow, ← Ideal.map_pow]
    exact Ideal.map_le_of_le_comap fun a m => ⟨Ideal.mem_map_of_mem (g.comp u) m, z a ▸ zero_mem _⟩
  simpa [SModEq.zero, h.sub, h.mul, z, Ideal.unit_mul_mem_iff_mem _ (hc.map g)] using (le e).2

theorem der_pt [PComplete p R'] {z : Pt O Γ R'} {D} (h : IsDer z D) (e : ∀ a, D (of O a) = 0) (μ) : D μ = 0 := by
  have := isFFinite_coef O
  refine congrFun ((IsDer.extend (p := p) (z := z) (D := 0) (IsPatch.iwasawa (Γ := Γ) (etale_coef O)) ⟨by simp, by simp⟩).unique (y₂ := 0)
    ⟨h, fun b => ?_⟩ ⟨⟨by simp, by simp⟩, fun _ => rfl⟩) μ
  change AddMonoidHom.mk' D h.add (MonoidAlgebra.lift ℤ _ Γ (of O) b) = 0
  induction b using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single a n => rw [MonoidAlgebra.lift_single, Algebra.smul_def, eq_intCast, ← zsmul_eq_mul, map_zsmul]; simp [e]

theorem isDer_mom_toAdd [PComplete p R] (η : Γ →* Multiplicative ℤ_[p]) : IsDer (aug R Γ).toRingHom (measureIntegral · fun a => (η a).toAdd) := by
  have c := continuous_hom η
  refine ⟨fun a b => moment_add_left _ _ c, fun a b => ?_⟩
  have := dvd_moment_mul_sub_sum a b (u := ![1, fun g => (η g).toAdd]) (v := ![fun g => (η g).toAdd, 1]) (c := 0) c
    (Fin.forall_fin_two.2 ⟨continuous_const, c⟩) (Fin.forall_fin_two.2 ⟨c, continuous_const⟩) (by simp [add_comm])
  simpa [sub_eq_zero, mul_comm] using this

theorem der_val [PComplete p R'] (h : IsDer g D) {𝔰 : Ideal (S.𝔸 O N)} [𝔰.IsPrime] (θ : S.BoundedMeasures 𝔰) {y : Pt O (S.Tor N × S.LevelClassGroup) R}
    (o : S.Over 𝔰 y.fst) (H : IsAdicComplete ((S.eis O N).map (y.fst.map g)) R') (e : ∀ a, D (y (of O a)) = 0) : D (θ.val S y) = 0 := by
  obtain ⟨C, _, v, c, o', l⟩ := BoundedMeasures.exists_pair 𝔰 S
  obtain ⟨f, rfl⟩ := l R y o
  rw [θ.val_map S v f o' o]
  refine der_dense (der_comp h f) (der_pt (der_comp h (v.map f)) e) ?_ fun k => (c.dense _ k).imp fun _ => And.imp_left (c.isUnit _)
  rwa [AdicCompletionLimits.map_pull]

variable {f : S.LevelClassGroup →* Multiplicative ℤ_[p]}

variable (f) in
def cls (a : F.G) : ℤ_[p] := (f (S.toCl a)).toAdd

variable (f) in
theorem cls_mem : cls f ∈ S.homs ℤ_[p] := S.mem_homs_iff.2 ⟨f, fun _ => rfl⟩

theorem exists_cls {η} (h : η ∈ S.homs ℤ_[p]) : ∃ f : S.LevelClassGroup →* _, η = cls f := (S.mem_homs_iff.1 h).imp fun _ => funext

variable (f) in
theorem exists_unit (hU : S.HasSplitArtinAndInjectiveUnits) : ∃ a : S.U₀, S.kummerClass a = PadicInt.toZMod ∘ cls f := by
  obtain ⟨a, ha, e⟩ := BaseChange₃.kummerClass_surjective_of_hypU hU (η := PadicInt.toZMod ∘ cls f) ⟨fun g g' => by simp only [Function.comp_apply, (cls_mem f).1, map_add],
    fun g hg => by simp only [Function.comp_apply, (cls_mem f).2 g hg, map_zero]⟩
  exact ⟨⟨a, ha, fun g hg => by rw [e, Function.comp_apply, cls, (f.isOfFinOrder hg).eq_one']; exact map_zero _⟩, e⟩

theorem lift_hom (c : Γ →* Multiplicative (ZMod p)) (h : ∀ a, IsOfFinOrder a → c a = 1) :
    ∃ f : Γ →* Multiplicative ℤ_[p], ∀ a, (c a).toAdd = PadicInt.toZMod (f a).toAdd := by
  obtain ⟨n, q, -, su, t, -⟩ := exists_basis (p := p) Γ
  obtain ⟨φ, e⟩ : ∃ φ : (Fin n → ℤ_[p]) →+ ZMod p, ∀ a, φ (q a).toAdd = (c a).toAdd :=
    ⟨AddMonoidHom.toMultiplicative.symm (q.liftOfSurjective su ⟨c, fun a m => h a (t a m)⟩), fun a =>
      congrArg Multiplicative.toAdd (q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv su) ⟨c, fun a m => h a (t a m)⟩ a)⟩
  have key (ψ : ℤ_[p] →+ ZMod p) (x) : ψ x = PadicInt.toZMod x * ψ 1 := by
    obtain ⟨m, -, d⟩ := PadicInt.exists_mem_range x
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at d
    obtain ⟨y, d⟩ := d
    rw [show x = p • y + m • 1 by simp [← d], map_add, map_nsmul, map_nsmul]; simp
  refine ⟨.mk' (fun a => .ofAdd (∑ i, (q a).toAdd i * (φ (Pi.single i 1)).val)) fun a b => ?_, fun a => ?_⟩
  · simp only [map_mul, toAdd_mul, Pi.add_apply, add_mul, Finset.sum_add_distrib, ofAdd_add]
  · rw [← e, ← Finset.univ_sum_single (q a).toAdd]
    simp only [MonoidHom.mk'_apply, toAdd_ofAdd, map_sum, map_mul, map_natCast, ZMod.natCast_zmod_val]
    exact Finset.sum_congr rfl fun i _ => key (φ.comp (.single (fun _ => ℤ_[p]) i)) _

theorem exists_hom (hU : S.HasSplitArtinAndInjectiveUnits) (a : S.U₀) : ∃ f : S.LevelClassGroup →* _, S.kummerClass a = PadicInt.toZMod ∘ cls f := by
  obtain ⟨c, e⟩ := S.mem_homs_iff.1 (BaseChange₃.isKummer_kummerClass_of_hypU hU a.2.1).1
  obtain ⟨f, h⟩ := lift_hom c fun t h => by simpa only [e, toCl_out, h, true_imp_iff, toAdd_eq_zero] using a.2.2 (S.out t)
  exact ⟨f, funext fun g => (e g).trans (h _)⟩

variable (N k f) in
def tw : S.Tor N →* Multiplicative ℤ_[p] := ∏ i : Fin N with k ≤ i.1, f⁻¹.comp (S.art.toMonoidHom.comp (Pi.evalMonoidHom _ i))

theorem tw_apply (t) : tw k N f t = ∏ i : Fin N, if k ≤ i.1 then (f (S.art (t i)))⁻¹ else 1 := by
  rw [tw, MonoidHom.finset_prod_apply, Finset.prod_filter]; rfl

theorem tw_emb (i a) : tw k N f (S.emb i a) = if k ≤ i.1 then (f (S.art a))⁻¹ else 1 := by
  rw [tw_apply, Fintype.prod_eq_single i fun l ne => by simp only [emb_apply, if_neg ne, map_one, inv_one, ite_self], emb_apply, if_pos rfl]

theorem tw_head (t) : tw k N f (head S k N t) = 1 :=
  (tw_apply _).trans (Finset.prod_eq_one fun i _ => ite_eq_right_iff.2 fun h => by simp only [head_apply, dif_neg h.not_gt, map_one, inv_one])

variable {x : Pt O (S.Tor N) R} [PComplete p R']

variable (k f x g D) in
structure IsTwistingDerivation : Prop where
  der : IsDer g D
  eq : ∀ μ, D (x μ) = tan (x.map g) (tw k N f) μ

variable (k f g) in
theorem exists_tw (h : PEtale p x) : ∃ D, IsTwistingDerivation k g D f x :=
  let ⟨D, h, _⟩ := (isDer_tan (g.comp x) (tw k N f)).extend h; ⟨D, h.1, h.2⟩

theorem tan_chr (z : Pt O Γ R') (η : Γ →* Multiplicative ℤ_[p]) (a) : tan z η (of O a) = z.chr a * padicIntHom p R' (η a).toAdd := by
  rw [← tan_of, (isDer_tan z η).sub, (isDer_tan z η).one, sub_zero]

theorem IsTwistingDerivation.of_chr (h : IsDer g D) (e : ∀ i a, D (x.chr (S.emb i a)) + (if k ≤ i.1 then padicIntHom p R' (f (S.art a)).toAdd * g (x.chr (S.emb i a)) else 0) = 0) :
    IsTwistingDerivation k g D f x := by
  have d := der_sub (der_comp h x) (isDer_tan (x.map g) (tw k N f))
  refine ⟨h, fun μ => sub_eq_zero.1 (der_pt d (fun t => ?_) μ)⟩
  induction t using Pi.mulSingle_induction with
  | one => rw [map_one (of O), d.one]
  | mul a b ha hb => rw [map_mul (of O), d.mul, ha, hb, mul_zero, mul_zero, add_zero]
  | mulSingle i a =>
    change D (x.chr (S.emb i a)) - tan _ _ (of O (S.emb i a)) = 0
    rw [← e i a, tan_chr, tw_emb, Pt.coe_chr_map]
    split_ifs <;> simp only [toAdd_inv, toAdd_one, map_neg, map_zero] <;> ring

namespace IsTwistingDerivation
variable (h : IsTwistingDerivation k g D f x)
include h

theorem chr (t) : D (x.chr t) = g (x.chr t) * padicIntHom p R' (tw k N f t).toAdd := (h.eq _).trans (tan_chr ..)

theorem aug_le {s : Set (S.Tor N)} (le : (augIdeal O s).map x ≤ RingHom.ker g) (e : ∀ t ∈ s, tw k N f t = 1) : (augIdeal O s).map x ≤ firstOrderComap h.der ⊥ := by
  rw [Pt.map_augIdeal, Ideal.span_le, Set.image_subset_iff] at le ⊢
  exact fun t m => ⟨le m, by simp only [Ideal.mem_bot, h.der.sub, h.der.one, h.chr, e t m, toAdd_one, map_zero, mul_zero, sub_zero]⟩

theorem map_IU_le_firstOrderComap {i} (le : (S.GlobalCharacterIdeal O i).map x ≤ RingHom.ker g) : (S.GlobalCharacterIdeal O i).map x ≤ firstOrderComap h.der ⊥ :=
  h.aug_le le (Set.forall_mem_image.2 fun a (m : S.art a = 1) => by simp only [tw_emb, m, map_one, inv_one, ite_self])

theorem tors_le (le : (tors O _).map x ≤ RingHom.ker g) : (tors O _).map x ≤ firstOrderComap h.der ⊥ :=
  h.aug_le le fun _ m => ((tw k N f).isOfFinOrder m).eq_one'

theorem sheet_le [IsLocalRing R] [IsLocalRing R'] (P : Th.AtLevel S k) (near : S.Near (x.pull (head S k N)))
    (near' : S.Near ((x.pull (head S k N)).map g)) (le : Th.sheet (x.pull (head S k N)) ≤ RingHom.ker g) :
    Th.sheet (x.pull (head S k N)) ≤ firstOrderComap h.der ⊥ := by
  have z := der_pt (der_comp h.der (x.pull (head S k N))) fun t => by
    rw [← Pt.coe_chr, Pt.chr_pull, h.chr, tw_head, toAdd_one, map_zero, mul_zero]
  generalize x.pull (head S k N) = y at *
  obtain ⟨B, _, _, y, u, rfl, e, c, a⟩ := near.exists_along
  rw [P.sheet_map y u c.near near, Ideal.map_le_iff_le_comap] at le ⊢
  exact fun b m => ⟨le m, der_dense (der_comp h.der u) (u := y) z near'.complete fun k =>
    (a.dense b k).imp fun _ => And.imp_left ((c.near.over e.ge).isUnit _)⟩

theorem rat_eq (a c ν) : D (rat x a c ν) = measureIntegral ((rat (x.map g) a c).taylor ν) fun t => (tw k N f ((S.glob a / S.glob c) t)).toAdd :=
  (h.eq (rat (Pt.univ O _) a c ν)).trans (tan_pull ..)

theorem rat_zero {a c : Fin N} (e : k ≤ a ↔ k ≤ c) (ν) : D (rat x a c ν) = 0 := by
  simp only [h.rat_eq, glob_div, map_mul, map_inv, tw_emb, e, mul_inv_cancel, toAdd_one]
  have := moment_smul_right ((rat (x.map g) a c).taylor ν) (f := 1) continuous_const (0 : ℤ_[p])
  rwa [zero_smul, map_zero, zero_mul] at this

theorem rat_zeta (hU : S.HasSplitArtinAndInjectiveUnits) {a c : Fin N} (ha : a < k) (hc : k ≤ c) :
    D (rat x a c S.zeta) = g (rat x a c (S.zetaMul (cls f))) ∧ D (rat x a c S.zeta') = g (rat x a c (S.zetaMul (F.dε * cls f))) := by
  have o : (fun g => (f g).toAdd) = cls f ∘ S.out := (comp_out _).symm
  have fn := isFn_of_mem (cls_mem f)
  simp only [h.rat_eq, glob_div, map_mul, map_inv, tw_emb, if_pos hc, if_neg ha.not_ge, one_mul, inv_inv, hU.artin_section, o]
  exact ⟨(apply_zetaMul fn (rat (x.map g) a c)).symm,
    (moment_moment_taylor₂ _ isFn_dε.continuous fn.continuous _).trans (apply_zetaMul (isFn_dε.mul fn) (rat (x.map g) a c)).symm⟩

theorem aug_L [IsLocalRing R] [IsLocalRing R'] (hU : S.HasSplitArtinAndInjectiveUnits) (lt : k + 1 ≤ N) (near : S.Near (x.pull (head S k N)))
    (near' : S.Near ((x.pull (head S k N)).map g)) (θ : S.BoundedMeasures (x.pull (head S k N)).centre) :
    D (aug R _ (θ.L (x.pull (head S (k + 1) N)))) = g (S.int (θ.L (x.pull (head S (k + 1) N))) (cls f)) := by
  have := near.pComplete
  rw [show cls f = (fun c => (f c).toAdd) ∘ S.toCl from rfl, int_comp, ← sub_eq_zero]
  refine der_val (der_sub (der_comp h.der (aug R S.LevelClassGroup).toRingHom) ((isDer_mom_toAdd f).map g)) θ ?_ ?_ fun ⟨t, c⟩ => ?_
  · rw [divTw_fst, head_trunc]; exact BoundedMeasures.over_iwasawa (near.over le_rfl) _
  · rw [divTw_fst, head_trunc, Pt.map_map, show (g.comp (aug R S.LevelClassGroup).toRingHom).comp (algebraMap R _) = g from
      RingHom.ext fun r => congrArg g ((aug R S.LevelClassGroup).commutes r)]
    exact near'.complete
  have a : head S (k + 1) N (S.trunc k t) = head S k N t := by
    funext i
    simp only [head_apply, Sd.trunc_apply, Fin.snoc]
    split_ifs <;> first | rfl | omega
  have e : tw k N f (head S (k + 1) N (S.trunc k t * (S.glob (Fin.last k) c)⁻¹)) = f c := by
    rw [show S.glob (Fin.last k) c = S.emb _ (S.sec c) from rfl]
    simp only [map_mul, map_inv, a, tw_head, head_emb lt, tw_emb, Fin.val_castLE, Fin.val_last, le_refl, if_true, one_mul, inv_inv, hU.artin_section]
  rw [← Pt.coe_chr, Pt.chr_pull, Pt.coe_chr, Pt.germ_of, divTw_apply, ← Algebra.smul_def]
  simp only [Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, aug_of, smul_eq_mul, mul_one, Pt.chr_pull, h.chr, e,
    moment_smul_left _ (continuous_hom f), measureIntegral_of (continuous_hom f), g.map_mul, map_padicIntHom₂, sub_self]

end IsTwistingDerivation
end ArtinAllFields.EisensteinContinuation₃.Sh
