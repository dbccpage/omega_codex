import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Expansion
noncomputable section
namespace ArtinAllFields.BaseChange₃.UniversalTwistPairs
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T V : F.Lev} {N n : ℕ} {O B R : Type} [CommRing O] [IsCoef p O]
  [CommRing B] [CommRing R] {Th : Theory E O} {w : Place p}

theorem root_unique {a b : Fin N → R} {i} (e : ∏ j, (1 - Polynomial.C (a j) * Polynomial.X) = ∏ j, (1 - Polynomial.C (b j) * Polynomial.X))
    (u : IsUnit (a i)) (h : ∀ j ≠ i, IsUnit (a i - b j)) : a i = b i := by
  obtain ⟨t, ht⟩ := u.exists_right_inv
  have k (c : R) : (1 - Polynomial.C c * Polynomial.X).eval t = (a i - c) * t := by simp [sub_mul, ht]
  replace e := congrArg (Polynomial.eval t) e
  have ut : IsUnit t := .of_mul_eq_one_right _ ht
  simp only [Polynomial.eval_prod, k] at e
  rwa [Finset.prod_eq_zero (Finset.mem_univ i) (by simp), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), eq_comm,
    (IsUnit.prod_iff.2 fun j m => (h j (Finset.ne_of_mem_erase m)).mul ut).mul_left_eq_zero, ut.mul_left_eq_zero, sub_eq_zero] at e

theorem map_roots (a : Fin N → R) (g : R →+* B) :
    (∏ j, (1 - Polynomial.C (a j) * Polynomial.X)).map g = ∏ j, (1 - Polynomial.C (g (a j)) * Polynomial.X) := by simp [Polynomial.map_prod]

theorem mem_of_gens (K : Subgroup (T.Tor N)) (cl : IsClosed (K : Set (T.Tor N))) (old : ∀ i a, S.toTor T N le_rfl (S.emb i a) ∈ K)
    (ine : ∀ w ∈ T, w ∉ S → ∀ g : F.G, ↑g ∈ w.I → ∀ i, T.emb i (T.loc w g) ∈ K)
    (frob : ∀ w ∈ T, w ∉ S → ∀ g : F.G, w.IsFrob F.G g → ∀ i, T.emb i (T.loc w g) ∈ K) (t) : t ∈ K := by
  have k (i) {w} (m : w ∈ T) {a} (ha : a ∈ w.D ⊓ F.G) : T.emb i (T.loc w a) ∈ K := by
    by_cases s : w ∈ S
    · rw [← S.levelNormHom_loc T le_rfl s ha.2, ← Lev.torMap_emb]; exact old _ _
    obtain ⟨φ, f⟩ := w.exists_isFrob F.K
    obtain ⟨b, hb, rfl⟩ := f.D_le (H := (K.comap ((T.emb i).comp (T.locHom w)).toMonoidHom).map (Subgroup.subtype _))
      ((w.isClosed_D.inter F.K.isClosed).isClosedMap_subtype_val _ (cl.preimage ((T.emb i).comp (T.locHom w)).continuous))
      (fun a k => ⟨⟨a, w.I_le_D k.1, k.2⟩, ine w m s ⟨a, k.2⟩ k.1 i, rfl⟩) ⟨⟨φ, f.mem_D, f.1⟩, frob w m s ⟨φ, f.1⟩ f i, rfl⟩ ha
    exact hb
  refine Subgroup.pi_mem_of_mulSingle_mem t fun i => show T.emb i (t i) ∈ K from ?_
  obtain ⟨a, m, e⟩ := T.exists_prod_loc (t i)
  rw [e, map_prod]; exact prod_mem fun v _ => k i (T.mem_primes.1 v.2) (m v)

section
variable {Γ Δ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] {J : Ideal R}

theorem div_sub_mem {a b : Rˣ} (h : (a : R) - b ∈ J) : ((a / b : Rˣ) : R) - 1 ∈ J := by simpa [sub_mul, div_eq_mul_inv] using J.mul_mem_right (b⁻¹).val h

theorem isClosed_eqLocus [IsHausdorff J R] (hp : (p : R) ∈ J) {χ χ' : Γ →* Rˣ} (h : ∀ a, (χ a : R) - χ' a ∈ J) : IsClosed (χ.eqLocus χ' : Set Γ) := by
  have := IsFiniteZpModule.isTopologicalGroup (p := p) (G := Γ)
  have c : AdicCont J (χ / χ') := .of_sub_one_mem hp fun a => div_sub_mem (h a)
  let K (n : ℕ) : Subgroup Γ := ((Units.map (Ideal.Quotient.mk (J ^ n)).toMonoidHom).comp (χ / χ')).ker
  convert isClosed_iInter fun n => (K n).isClosed_of_isOpen ((c n).elim fun U k => Subgroup.isOpen_mono (H₁ := U.toSubgroup)
    (fun a m => Units.ext (Ideal.Quotient.eq.2 (k a m))) U.isOpen)
  ext a
  rw [Set.mem_iInter]
  exact ⟨fun e n => (congrArg (Units.map _) (div_eq_one.2 e)).trans (map_one _),
    fun e => div_eq_one.1 (Units.ext (eq_of_forall_mk_eq J fun n => congrArg Units.val (e n)))⟩

theorem exists_deform (c : IsAdicComplete J R) (hp : (p : R) ∈ J) (y : Pt O (Γ × Δ) R) {χ : Γ →* Rˣ} (h : ∀ a, (χ a : R) - y.fst.chr a ∈ J) :
    ∃ z : Pt O (Γ × Δ) R, (∀ μ, z μ - y μ ∈ J) ∧ z.fst.chr = χ ∧ z.snd.chr = y.snd.chr := by
  have k (a) : ((χ / y.fst.chr).comp (.fst Γ Δ) a : R) - 1 ∈ J := div_sub_mem (h a.1)
  refine ⟨_, y.twist_sub_mem k, ?_, ?_⟩ <;> ext1 a <;> rw [Pt.chr_pull, y.chr_twist ⟨J, c, hp, k⟩] <;> simp [Prod.mk_one_one]

theorem pair_ext [IsHausdorff J R] (hp : (p : R) ∈ J) {y : Pt O (Γ × Δ) R} {z : Pt O (Γ × Δ) B} {g : B →+* R} (h : ∀ μ, y μ - g (z μ) ∈ J)
    (a : ∀ t, (y.fst.chr t : R) = g (z.fst.chr t)) (b : ∀ t, (y.snd.chr t : R) = g (z.snd.chr t)) : y = z.map g :=
  Pt.ext_of_sub_mem J hp h <| MonoidHom.ext fun t => Units.ext <| by
    rw [← t.fst_mul_snd, map_mul, map_mul]; simpa using congrArg₂ (· * ·) (a t.1) (b t.2)

theorem val_congr {𝔰 : Ideal (S.𝔸 O N)} (θ : S.BoundedMeasures 𝔰) {y z : Pt O (S.Tor N × V.LevelClassGroup) R} (o : S.Over 𝔰 y.fst) (c : IsAdicComplete J R)
    (le : S.eis O N ≤ J.comap y.fst) (h : ∀ μ, z μ - y μ ∈ J) : S.Over 𝔰 z.fst ∧ θ.val V z - θ.val V y ∈ J := by
  have e : z.map (Ideal.Quotient.mk J) = y.map (Ideal.Quotient.mk J) := RingHom.ext fun μ => Ideal.Quotient.eq.2 (h μ)
  have k : S.eis O N ≤ RingHom.ker (y.map (Ideal.Quotient.mk J)).fst := fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (le m)
  have o₁ : S.Over 𝔰 (y.map (Ideal.Quotient.mk J)).fst :=
    ⟨by rw [(Ideal.map_eq_bot_iff_le_ker _).2 k]; infer_instance, fun a m => (o.2 a m).map (Ideal.Quotient.mk J)⟩
  have v := θ.val_map _ _ _ o o₁
  rw [← e] at k o₁ v
  have := isLocalHom_of_le_jacobson_bot J (IsAdicComplete.le_jacobson_bot J)
  have o₂ : S.Over 𝔰 z.fst := ⟨complete_of_le c (Lev.eis_fg.map _) (Ideal.map_le_iff_le_comap.2 fun a m =>
    Ideal.le_radical (Ideal.Quotient.eq_zero_iff_mem.1 (k m))), fun a m => .of_map (Ideal.Quotient.mk J) _ (o₁.2 a m)⟩
  exact ⟨o₂, Ideal.Quotient.eq.1 ((θ.val_map _ _ _ o₂ o₁).symm.trans v)⟩
end

abbrev upT (h : S ≤ T) (N : ℕ) : T.Tor N →ₜ* S.Tor N := torMap N (S.sec.comp ((Lev.lower h).comp T.art))

theorem upT_emb (h : S ≤ T) (i : Fin N) (a) : upT h N (T.emb i a) = S.emb i (S.sec (Lev.lower h (T.art a))) := Lev.torMap_emb _ _ _

theorem art_sec_lower_art (hS : S.HasSplitArtinAndInjectiveUnits) (h : S ≤ T) (a) : S.art (S.sec.comp ((Lev.lower h).comp T.art) a) = Lev.lower h (T.art a) := hS.artin_section _

theorem upT_loc (h : S ≤ T) (i : Fin N) (m : w ∈ T) {g : F.G} (d : ↑g ∈ w.D) : upT h N (T.emb i (T.loc w g)) = S.glob i (S.toCl g) := by
  rw [upT_emb, T.artin_loc m g d, Lev.Sd.lower_toCl]; rfl

theorem p_mem_map (x : Pt O (S.Tor N) R) : (p : R) ∈ (S.eis O N).map x := map_natCast x p ▸ Ideal.mem_map_of_mem x Lev.p_mem_eis

variable (P : Th.ComplexesTheorems) (hS : S.Large) (hT : T.Large) (h : S ≤ T)
include P hS hT h

namespace Raises
variable [IsLocalRing R] {x : Pt O (S.Tor (n + 1)) R} {x' : Pt O (T.Tor (n + 1)) R} (r : Raises Th x x')
include r

theorem lowers : Th.Lowers x' x := levels P hS hT h x' r.up.near r.unr x r.eq.symm r.low.near

theorem centre : x'.centre = upSeed h x.centre := r.eq ▸ centre_eq_upSeed (P.hypU hS) (P.hypU hT) h r.up.near.seed.eis_le r.unr

theorem free (m : w ∈ T) {i j} (ne : i ≠ j) : ¬ S.Collides (S.ratios x.centre i j) w := by
  have := (ratios_free hT.toFull r.up.near.seed ne).2 w m
  rw [(r.up.near.lower (P.hypU hS) (P.hypU hT) h r.unr).2.1, r.eq] at this
  exact (collides_down h).not.1 this

theorem isUnit_sub (m : w ∈ T) (s : w ∉ S) {φ : F.G} (f : w.IsFrob F.G φ) {i j} (ne : j ≠ i) {b : R}
    (hb : b - x.chr (S.glob j (S.toCl φ)) ∈ maximalIdeal R) : IsUnit (x'.chr (T.emb i (T.loc w φ)) - b) := by
  have a : (x'.chr (T.emb i (T.loc w φ)) : R) - x.chr (S.glob i (S.toCl φ)) ∈ maximalIdeal R := by
    rw [← upT_loc h i m f.mem_D, upT_emb, ← r.eq, Pt.chr_pull, Lev.torMap_emb, chr_sub_iff, ← map_div]
    refine r.unr.sub_one_mem h r.up.near.seed.eis_le i ?_
    rw [map_div, map_div, S.map_art_mapH_eq_art h, (P.hypU hS).artin_section, div_self']
  exact by_contra fun k => chr_ne s f (r.free P hS hT h m ne) (((Ideal.Quotient.eq.2 k).trans (Ideal.Quotient.eq.2 hb)).symm.trans (Ideal.Quotient.eq.2 a))

theorem frob_sub (m : w ∈ T) (s : w ∉ S) {φ : F.G} (f : w.IsFrob F.G φ) (i) :
    (x'.chr (T.emb i (T.loc w φ)) : R) - x.chr (S.glob i (S.toCl φ)) ∈ (S.eis O _).map x := by
  have le := Ideal.map_le_iff_le_comap.2 r.low.near.seed.eis_le
  have ge := Ideal.le_comap_map (f := x) (I := S.eis O _)
  generalize (S.eis O _).map x = J at le ge ⊢
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top le)
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have k : S.eis O _ ≤ RingHom.ker (x.map (Ideal.Quotient.mk J)) := fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (ge m)
  have o : Th.IsPointOfSheet (x.map (Ideal.Quotient.mk J)) := P.on_map hS r.low (.of_nilpotent (k := 1) (by rw [Pt.centre_map]; exact r.low.near.seed) (by rwa [pow_one]))
  have e := P.hecke_sums hS o (fun i => (Lev.IU_le_eis_ideal i).trans k) s f
  rw [(P.atLevel hS n).hecke_map _ _ r.low.near o w s, ((r.lowers P hS hT h).on_iff.1 r.up).2 w m s φ f, map_roots] at e
  simp only [Pt.coe_chr_map] at e
  exact Ideal.Quotient.eq.1 (root_unique e ((Units.isUnit _).map _) fun j ne => by rw [← map_sub]; exact (r.isUnit_sub P hS hT h m s f ne (by simp)).map _)

theorem chr_sub (t) : (x'.chr t : R) - x.chr (upT h _ t) ∈ (S.eis O _).map x := by
  obtain ⟨K, cl, mem⟩ : ∃ K : Subgroup (T.Tor (n + 1)), IsClosed (K : Set (T.Tor (n + 1))) ∧ ∀ t, t ∈ K ↔ (x'.chr t : R) - x.chr (upT h _ t) ∈ (S.eis O _).map x := by
    generalize (S.eis O _).map x = J
    let d := ContinuousMonoidHom.id _ * ((S.toTor T _ le_rfl).comp (upT h (n + 1)))⁻¹
    refine ⟨(Lev.Sd.ch (J.comap x')).ker.comap d.toMonoidHom, (Lev.Sd.isClosed_ker _).preimage d.continuous, fun t => ?_⟩
    rw [← r.eq, Pt.chr_pull, chr_sub_iff, div_eq_mul_inv]; exact Lev.Sd.character_eq_one_iff_sub_one_mem
  refine (mem t).1 (mem_of_gens (S := S) K cl (fun i a => ?_) (fun w m s g k i => ?_) (fun w m s g f i => ?_) t) <;> rw [mem]
  · rw [← Pt.chr_pull, r.eq, Lev.torMap_emb, upT_emb, S.map_art_mapH_eq_art h, chr_sub_iff, ← map_div]
    exact (Lev.eis_le_iff.1 Ideal.le_comap_map).2 i _ (by rw [S.mem_U, map_div, (P.hypU hS).artin_section, div_self'])
  · rw [upT_loc h i m (w.I_le_D k), toCl_inertia s g k, r.unr w s g k, map_one, map_one, sub_self]; exact zero_mem _
  · rw [upT_loc h i m f.mem_D]; exact r.frob_sub P hS hT h m s f i

theorem chr_eq [IsLocalRing B] {g : R →+* B} {z : Pt O (T.Tor (n + 1)) B} (r' : Raises Th (x.map g) z) (t) : z.chr t = (x'.map g).chr t := by
  have := r'.low.near.complete
  have k (t) : ((x'.map g).chr t : B) - (x.map g).chr (upT h _ t) ∈ (S.eis O _).map (x.map g) := by
    rw [Pt.coe_chr_map, Pt.coe_chr_map, ← map_sub, AdicCompletionLimits.ideal_map]; exact Ideal.mem_map_of_mem _ (r.chr_sub P hS hT h t)
  refine mem_of_gens (S := S) (z.chr.eqLocus (x'.map g).chr) (isClosed_eqLocus (p_mem_map (x.map g)) fun t => ?_) (fun i a => ?_)
    (fun w m s a k i => (r'.unr w s a k i).trans (unr_map r.unr g w s a k i).symm) (fun w m s φ f i => Units.ext ?_) t
  · simpa only [sub_sub_sub_cancel_right] using sub_mem (r'.chr_sub P hS hT h t) (k t)
  · refine (z.chr_pull _ _).symm.trans (Eq.trans ?_ (Pt.chr_pull _ _ _))
    rw [r'.eq, Pt.map_pull, r.eq]
  have e := (P.atLevel hS n).hecke_map _ _ r.low.near r'.low w s
  rw [((r'.lowers P hS hT h).on_iff.1 r'.up).2 w m s φ f, ((r.lowers P hS hT h).on_iff.1 r.up).2 w m s φ f, map_roots] at e
  simp only [← Pt.coe_chr_map x' g] at e
  refine root_unique e (Units.isUnit _) fun j ne => r'.isUnit_sub P hS hT h m s f ne ?_
  rw [← upT_loc h j m f.mem_D]; exact Ideal.map_le_iff_le_comap.2 r'.low.near.seed.eis_le (k _)
end Raises

theorem exists_raise_over {𝔰 : Ideal (S.𝔸 O (n + 1))} (s : S.IsSeedPt 𝔰) (s' : T.IsSeedPt (upSeed h 𝔰)) {x : Pt O (S.Tor (n + 1)) B} (o : S.Over 𝔰 x) :
    ∃ (B' : Type) (_ : CommRing B') (q : B →+* B') (χ : T.Tor (n + 1) →* B'ˣ), Function.Surjective q ∧
      (∀ t, (χ t : B') - (x.map q).chr (upT h _ t) ∈ (S.eis O _).map (x.map q)) ∧
      ∀ (R : Type) [CommRing R] [IsLocalRing R] (g : B →+* R) (x' : Pt O (T.Tor (n + 1)) R), Raises Th (x.map g) x' →
        ∃ k : B' →+* R, g = k.comp q ∧ ∀ t, (x'.chr t : R) = k (χ t) := by
  obtain ⟨A, _, _, _, u, hu, rfl⟩ := AdicCompletionLimits.exists_univ s
  obtain ⟨f, rfl⟩ := hu.lift o
  obtain ⟨A', _, _, _, q₀, _, su, ker⟩ := AdicCompletionLimits.exists_quot (le_maximalIdeal (P.sheet_ne_top hS hu.near))
  have o₀ := (P.on_map_iff hS hu.near (hu.near.map_finite (.of_surjective _ su))).2 ker.ge
  obtain ⟨u', a, b, c, -⟩ := exists_raise P hS hT h o₀ (by rwa [Pt.centre_map])
  have r : Raises Th (u.map q₀) u' := ⟨o₀, a, b, c⟩
  obtain ⟨B', _, q, sq, kq⟩ : ∃ (B' : Type) (_ : CommRing B') (q : B →+* B'), Function.Surjective q ∧ RingHom.ker q = (Th.sheet u).map f :=
    ⟨_, _, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  obtain ⟨f', e⟩ := AdicCompletionLimits.exists_factor su (g := q.comp f) (ker.le.trans fun a m => kq.ge (Ideal.mem_map_of_mem _ m))
  refine ⟨B', _, q, (u'.map f').chr, sq, fun t => ?_, fun R _ _ g x' r' => ?_⟩
  · rw [Pt.map_map, e, ← Pt.map_map, Pt.coe_chr_map, Pt.coe_chr_map, ← map_sub, AdicCompletionLimits.ideal_map]; exact Ideal.mem_map_of_mem _ (r.chr_sub P hS hT h t)
  rw [Pt.map_map] at r'
  obtain ⟨k, rfl⟩ := AdicCompletionLimits.exists_factor sq (g := g) (kq.le.trans (Ideal.map_le_iff_le_comap.2 ((P.on_map_iff hS hu.near r'.low.near).1 r'.low)))
  rw [RingHom.comp_assoc, e, ← RingHom.comp_assoc, ← Pt.map_map] at r'
  exact ⟨k, rfl, fun t => by rw [r.chr_eq P hS hT h r', Pt.coe_chr_map, Pt.coe_chr_map, RingHom.comp_apply]⟩

theorem Raises.pair_sub [IsLocalRing R] {x : Pt O (S.Tor (n + 1)) R} {y : Pt O (T.Tor (n + 1) × V.LevelClassGroup) R} (r : Raises Th x y.fst) (μ) :
    y μ - (y.pull ((S.toTor T _ le_rfl).prodMap (.id _))).pull ((upT h _).prodMap (.id _)) μ ∈ (S.eis O _).map x := by
  rw [Pt.pull_pull, ← RingHom.congr_fun y.pull_id μ]
  refine y.pull_sub_mem (fun a => chr_sub_mem y (a := a.1) (b := S.toTor T _ le_rfl (upT h _ a.1)) ?_ a.2) μ
  rw [← chr_sub_iff, ← Pt.chr_pull, r.eq]; exact r.chr_sub P hS hT h _

variable {𝔰 : Ideal (S.𝔸 O (n + 1))} (s : S.IsSeedPt 𝔰)
include s

theorem exists_low_val [IsNoetherianRing B] (s' : T.IsSeedPt (upSeed h 𝔰)) (θ : T.BoundedMeasures (upSeed h 𝔰)) {v : Pt O (S.Tor (n + 1) × V.LevelClassGroup) B} (o : S.Over 𝔰 v.fst) :
    ∃ c ∈ (S.eis O _).map v.fst, ∀ (R : Type) [CommRing R] [IsLocalRing R] (g : B →+* R) (y : Pt O (T.Tor (n + 1) × V.LevelClassGroup) R),
      Raises Th (v.fst.map g) y.fst → T.Over (upSeed h 𝔰) y.fst → y.pull ((S.toTor T _ le_rfl).prodMap (.id _)) = v.map g →
      g (c + θ.val V (v.pull ((upT h _).prodMap (.id _)))) = θ.val V y := by
  obtain ⟨B', _, q, χ, su, cg, H⟩ := exists_raise_over P hS hT h s s' o
  have o' : S.Over 𝔰 (v.fst.map q) := ⟨by rw [AdicCompletionLimits.ideal_map]; exact complete_of_finite o.1 (.of_surjective _ su), fun a m => (o.2 a m).map q⟩
  generalize hu : v.pull ((upT h _).prodMap (.id _)) = u
  have e₁ : (u.map q).fst = (v.fst.map q).pull (upT h _) := by rw [← hu, ← Pt.map_pull, fst_pull, Pt.fst, Pt.map_pull]
  have e₂ : (u.map q).snd = v.snd.map q := by rw [← hu, ← Pt.map_pull, snd_pull, Pt.pull_id, Pt.snd, Pt.map_pull]
  have ou : T.Over (upSeed h 𝔰) u.fst := by rw [← hu, fst_pull]; exact over_pull o (art_sec_lower_art (P.hypU hS) h)
  have ou' : T.Over (upSeed h 𝔰) (u.map q).fst := by rw [e₁]; exact over_pull o' (art_sec_lower_art (P.hypU hS) h)
  obtain ⟨z, sub, z₁, z₂⟩ := exists_deform o'.1 (p_mem_map _) (u.map q) (χ := χ) fun t => by rw [e₁, Pt.chr_pull]; exact cg t
  obtain ⟨oz, m⟩ := val_congr θ ou' o'.1 (by rw [e₁]; exact fun a m => Ideal.mem_map_of_mem _ (Lev.eis_le_comap (art_sec_lower_art (P.hypU hS) h) le_rfl m)) sub
  rw [AdicCompletionLimits.ideal_map, Ideal.mem_map_iff_of_surjective _ su, θ.val_map _ _ _ ou ou'] at m
  obtain ⟨c, m, ec⟩ := m
  refine ⟨c, m, fun R _ _ g y r oy e => ?_⟩
  obtain ⟨k, rfl, ch⟩ := H R g _ r
  have := r.low.near.complete
  obtain rfl : y = z.map k := by
    refine pair_ext (p_mem_map (v.fst.map (k.comp q))) (fun μ => ?_) (by rwa [z₁]) fun t => ?_
    · have a := r.pair_sub P hS hT h μ
      have b := Ideal.mem_map_of_mem k (sub μ)
      rw [e, Pt.map_pull, hu] at a
      rw [← AdicCompletionLimits.ideal_map, Pt.map_map, map_sub] at b
      simpa only [Pt.map_apply, RingHom.comp_apply, sub_sub_sub_cancel_right] using sub_mem a b
    · have a := congrArg Pt.snd e
      rw [snd_pull, Pt.pull_id] at a
      rw [z₂, e₂, a, Pt.snd, Pt.map_pull, Pt.coe_chr_map, Pt.coe_chr_map, RingHom.comp_apply]
  rw [θ.val_map _ _ _ oz oy, RingHom.comp_apply, map_add, ec, sub_add_cancel]

def IsLow (Th : Theory E O) {𝔱 : Ideal (T.𝔸 O (n + 1))} (θ : T.BoundedMeasures 𝔱) (Θ : S.BoundedMeasures 𝔰) : Prop :=
  ∀ ⦃V : F.Lev⦄ ⦃R : Type⦄ [CommRing R] [IsLocalRing R] ⦃x : Pt O (S.Tor (n + 1)) R⦄ (y : Pt O (T.Tor (n + 1) × V.LevelClassGroup) R), Raises Th x y.fst → x.centre ≤ 𝔰 →
    Θ.val V (y.pull ((S.toTor T _ le_rfl).prodMap (.id _))) = θ.val V y

theorem exists_low {θ : T.BoundedMeasures (upSeed h 𝔰)} (hθ : Th.IsKatz θ) : ∃ Θ : S.BoundedMeasures 𝔰, IsLow Th θ Θ ∧ ∀ V (d : T.DeepLE V), Reduces Θ 1 (h.trans d.le) := by
  have := s.prime
  choose B _ v pair o lift using Lev.BoundedMeasures.exists_pair 𝔰
  have := fun V => (pair V).noetherian
  choose c m hc using fun V => exists_low_val P hS hT h s hθ.seed θ (o V)
  obtain ⟨Θ, e⟩ := Lev.BoundedMeasures.exists_of_pair pair fun V => c V + θ.val V ((v V).pull ((upT h _).prodMap (.id _)))
  refine ⟨Θ, fun V R _ _ x y r le => ?_, fun V d R _ y oy ker => ?_⟩
  · have e₁ := (fst_pull y _ (.id _)).trans r.eq
    have ov := e₁ ▸ AdicCompletionLimits.over_of_near r.low.near le
    obtain ⟨g, k⟩ := lift V R _ ov
    rw [k] at ov e₁ ⊢
    rw [Θ.val_map _ _ _ (o V) ov, e]
    exact hc V R g y (by rwa [← e₁] at r) (AdicCompletionLimits.over_of_near r.up.near ((r.centre P hS hT h).le.trans (Ideal.comap_mono le))) k
  have ov {R : Type} [CommRing R] {y : Pt O (S.Tor (n + 1) × V.LevelClassGroup) R} (o : S.Over 𝔰 y.fst) : T.Over (upSeed h 𝔰) (y.pull ((upT h _).prodMap (.id _))).fst := by
    rw [fst_pull]; exact over_pull o (art_sec_lower_art (P.hypU hS) h)
  have red := reduces_of_isKatz hθ d R _ (ov oy) (by rw [fst_pull]; exact Lev.eis_le_comap (art_sec_lower_art (P.hypU hS) h) ker)
  have k (i) : (y.pull ((upT h _).prodMap (.id _))).pull (Lev.mulTw d.le i) = y.pull (Lev.mulTw (h.trans d.le) i) :=
    pull_tri y fun t => Prod.ext ((upT_emb h i (T.sec (Lev.lower d.le t))).trans (by rw [(P.hypU hT).artin_section, lower_lower]; rfl)) rfl
  simp only [k] at red
  obtain ⟨g, rfl⟩ := lift V R y oy
  have z : g (c V) = 0 := (Ideal.map_le_iff_le_comap (K := RingHom.ker g)).2 ker (m V)
  rwa [Θ.val_map _ _ _ (o V) oy, e, map_add, z, zero_add, ← θ.val_map _ _ _ (ov (o V)) (ov oy)]

end ArtinAllFields.BaseChange₃.UniversalTwistPairs
