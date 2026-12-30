import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Derivations
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Family.Lift
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Level.Main
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision.HigherMoments
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev Sh
open Sheet hiding IsCoord ev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} {R R' : Type} [CommRing R] [CommRing R']
open Sheet.LevelChange₄

theorem smooth_of_coord {ι : Type} {u : ι → R} (h : Sheet.IsCoord p u) : FamilyConstruction.Smooth p R := fun B _ J hp hJ f => by
  choose v hv using fun i => Ideal.Quotient.mk_surjective (f (u i))
  obtain ⟨g, ⟨-, e⟩, -⟩ := h.out B _ (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker]) hp (Sheet.ev v) f
    (by simp only [comp_ev, hv])
  exact ⟨g, e⟩

variable [IsCNL R] [IsLocalRing R'] [PComplete p R] [PComplete p R'] {q : R →+* R'} (su : Function.Surjective q)
include su

theorem lift_link (y : Pt O S.LevelClassGroup R') (ht : ∀ a, IsOfFinOrder a → y.chr a = 1) (link : S.IsLink y.zp.centre)
    (hz : y.zp S.zeta = 0 ∧ y.zp S.zeta' = 0) :
    ∃ ℓ : Pt O S.LevelClassGroup R, ℓ.map q = y ∧ (∀ a, IsOfFinOrder a → ℓ.chr a = 1) ∧ ℓ.zp S.zeta = 0 ∧ ℓ.zp S.zeta' = 0 := by
  obtain ⟨W, _, w, sw, kw, sm⟩ : ∃ (W : Type) (_ : CommRing W) (w : Pt O S.LevelClassGroup W), Function.Surjective w ∧ RingHom.ker w = tors O _ ∧ FamilyConstruction.Smooth p W := by
    obtain ⟨π, a, b⟩ := exists_rank_cl S
    obtain ⟨u, hu⟩ := exists_coord_tors π a b (x := RingHom.id (Iwasawa O S.LevelClassGroup)) (.of_bijective Function.bijective_id)
    exact ⟨_, _, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker.trans (Ideal.map_id _), smooth_of_coord hu⟩
  obtain ⟨f, rfl⟩ : ∃ f, w.map f = y := ⟨w.liftOfSurjective sw ⟨y, kw.trans_le (y.augIdeal_le_ker.2 ht)⟩, RingHom.liftOfRightInverse_comp ..⟩
  have := Sheet.IsCoord.charP_residue (PComplete.mem_maximalIdeal p R')
  have der {η} (hη : η ∈ S.homs ℤ_[p]) : ∃ D, IsDer ((residue R').comp f) D ∧ D (w.zp S.zeta) = residue R' ((w.map f).zp (S.zetaMul η)) ∧
      D (w.zp S.zeta') = residue R' ((w.map f).zp (S.zetaMul (F.dε * η))) := by
    have fn := isFn_of_mem hη
    obtain ⟨c, rfl⟩ := exists_cls hη
    let z := w.map ((residue R').comp f)
    obtain ⟨D, hD, e⟩ := IsDer.descend (z := (residue R').comp f) (isDer_tan z c) sw kw (Set.forall_mem_image.2 fun a m => by
      rw [tan_of, (c.isOfFinOrder m).eq_one']; simp)
    have k (ν) : D (w.zp ν) = measureIntegral (z.zp.taylor ν) (cls c ∘ S.out) := by
      rw [show cls c ∘ S.out = fun g => (c g).toAdd from comp_out fun g => (c g).toAdd, ← taylor_padicIntPoint]; exact e _
    exact ⟨D, hD, (k _).trans (apply_zetaMul fn z.zp).symm,
      (k _).trans ((moment_moment_taylor₂ _ isFn_dε.continuous fn.continuous _).trans (apply_zetaMul (isFn_dε.mul fn) z.zp).symm)⟩
  obtain ⟨g, hg, e⟩ := sm.lift su residue_surjective f ![w.zp S.zeta, w.zp S.zeta'] (fun c => by
    obtain ⟨η, h₁, η', h₂, ne⟩ := link.exists_minor
    obtain ⟨D, hD, a, b⟩ := der h₁
    obtain ⟨D', hD', a', b'⟩ := der h₂
    rw [Ideal.mem_comap, ← residue_eq_zero_iff] at ne
    simp only [RingHom.map_sub, RingHom.map_mul, ← a, ← b, ← a', ← b'] at ne
    generalize w.zp S.zeta = s, w.zp S.zeta' = t at ne ⊢
    refine ⟨fun x => ((c 0 * D' t - c 1 * D' s) * D x + (c 1 * D s - c 0 * D t) * D' x) / (D s * D' t - D' s * D t),
      ⟨fun x y => by rw [hD.add, hD'.add]; ring, fun x y => by rw [hD.mul, hD'.mul]; ring⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
      simp only [div_eq_iff ne, Matrix.cons_val] <;> ring) 0 (Fin.forall_fin_two.2 ⟨q.map_zero.trans hz.1.symm, q.map_zero.trans hz.2.symm⟩)
  exact ⟨w.map g, by rw [Pt.map_map, hg], fun a m => Units.ext (by simp [w.augIdeal_le_ker.1 kw.ge a m]), e 0, e 1⟩

omit su in
theorem pt_ext {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {x y : Pt O Γ R} (h : x.map q = y.map q) (c : ∀ a, x.chr a = y.chr a) : x = y :=
  Pt.ext_of_sub_mem (maximalIdeal R) (PComplete.mem_maximalIdeal p R)
    (fun μ => le_maximalIdeal (RingHom.ker_ne_top q) ((RingHom.sub_mem_ker_iff q).2 (RingHom.congr_fun h μ))) (MonoidHom.ext c)

theorem lift_links (hU : S.HasSplitArtinAndInjectiveUnits) (x : Pt O (S.Tor (n + 2)) R) (ht : (tors O _).map x = ⊥) (sp : IsRegularChainOffColumn S j (S.ratios (x.map q).centre))
    (hz : ∀ i > j, rat (x.map q) i.castSucc i.succ S.zeta = 0 ∧ rat (x.map q) i.castSucc i.succ S.zeta' = 0) :
    ∃ z : Pt O (S.Tor (n + 2)) R, z.map q = x.map q ∧ z.pull (head S (j + 1 + 1) _) = x.pull (head S (j + 1 + 1) _) ∧ (tors O _).map z = ⊥ ∧
      (∀ i, (S.GlobalCharacterIdeal O i).map z = (S.GlobalCharacterIdeal O i).map x) ∧ ∀ i > j, rat z i.castSucc i.succ S.zeta = 0 ∧ rat z i.castSucc i.succ S.zeta' = 0 := by
  rw [map_tors] at ht
  let y (i : Fin (n + 1)) := x.pull (S.glob i.castSucc / S.glob i.succ)
  have ty (i a) (m : IsOfFinOrder a) : (y i).chr a = 1 := (Pt.chr_pull ..).trans (ht _ ((S.glob _ / S.glob _).toMonoidHom.isOfFinOrder m))
  have ex (i) : ∃ ℓ : Pt O S.LevelClassGroup R, ℓ.map q = (y i).map q ∧ (∀ a, IsOfFinOrder a → ℓ.chr a = 1) ∧ (i ≤ j → ℓ = y i) ∧
      (j < i → ℓ.zp S.zeta = 0 ∧ ℓ.zp S.zeta' = 0) := by
    obtain h | h := le_or_gt i j
    · exact ⟨_, rfl, ty i, fun _ => rfl, fun k => absurd k h.not_gt⟩
    obtain ⟨ℓ, a, b, c⟩ := lift_link su ((y i).map q) (fun a m => Units.ext (by simp [ty i a m]))
      (sp.link i.castSucc i.succ rfl ((Fin.succ_injective _).ne h.ne')) (hz i h)
    exact ⟨ℓ, a, b, fun k => absurd k h.not_ge, fun _ => c⟩
  choose ℓ h1 h2 h3 h4 using ex
  obtain ⟨e, e0, es⟩ : ∃ e : Fin (n + 2) → S.LevelClassGroup →* Rˣ, e 0 = 1 ∧ ∀ i a, e (Fin.succ i) a = e i.castSucc a * ((y i).chr a / (ℓ i).chr a) :=
    ⟨Fin.partialProd fun i => (y i).chr / (ℓ i).chr, Fin.partialProd_zero _, fun i a => by rw [Fin.partialProd_succ]; rfl⟩
  have he (i a) : e i a ∈ ones (RingHom.ker q) ∧ (IsOfFinOrder a → e i a = 1) ∧ (i.1 < j + 1 + 1 → e i a = 1) := by
    induction i using Fin.induction with
    | zero => simp [e0]
    | succ i ih =>
      rw [es]
      refine ⟨mul_mem ih.1 (div_mem_ones.2 ((RingHom.sub_mem_ker_iff q).2 (RingHom.congr_fun (h1 i) (of O a)).symm)), fun m => ?_, fun m => ?_⟩
      · rw [ih.2.1 m, ty i a m, h2 i a m]; simp
      · rw [ih.2.2 (Nat.lt_of_succ_lt m), h3 i (by simpa using m)]; simp
  obtain ⟨z, zq, c⟩ : ∃ z : Pt O (S.Tor (n + 2)) R, z.map q = x.map q ∧ ∀ t, z.chr t = x.chr t * ∏ i, e i (S.art (t i)) := by
    obtain ⟨η, hη⟩ : ∃ η : S.Tor (n + 2) →* Rˣ, ∀ t, η t = ∏ i, e i (S.art (t i)) :=
      ⟨∏ i, (e i).comp (S.art.toMonoidHom.comp (Pi.evalMonoidHom _ i)), fun t => by simp⟩
    have m (t) : (η t : R) - 1 ∈ RingHom.ker q := mem_ones.1 (hη t ▸ prod_mem fun i _ => (he _ _).1)
    refine ⟨x.twist η, RingHom.ext fun μ => (RingHom.sub_mem_ker_iff q).1 (x.twist_sub_mem m μ), fun t => ?_⟩
    rw [Pt.chr_twist _ ⟨maximalIdeal R, inferInstance, PComplete.mem_maximalIdeal p R, fun t => le_maximalIdeal (RingHom.ker_ne_top q) (m t)⟩, ← hη]; rfl
  have d (i a) : z.chr (S.emb i a) = x.chr (S.emb i a) * e i (S.art a) := by
    rw [c, Fintype.prod_eq_single i fun l ne => by simp [emb_apply, ne], emb_apply, if_pos rfl]
  refine ⟨z, zq, pt_ext (q := q) (by simp only [← Pt.map_pull, zq]) fun t => ?_, map_tors.2 fun t m => ?_, fun i => eq_of_forall_ge_iff fun K => ?_, fun i hi => ?_⟩
  · rw [Pt.chr_pull, Pt.chr_pull, c, mul_eq_left]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [head_apply]; split_ifs with h
    exacts [(he _ _).2.2 h, by simp]
  · rw [c, ht t m, one_mul]
    have m (i) : IsOfFinOrder (t i) := (Pi.evalMonoidHom (fun _ => S.H) i).isOfFinOrder m
    exact Finset.prod_eq_one fun i _ => (he _ _).2.1 (S.art.toMonoidHom.isOfFinOrder (x := t i) (m i))
  · rw [map_globalCharacterIdeal_le_iff, map_globalCharacterIdeal_le_iff]
    exact forall₂_congr fun a m => by rw [d, S.mem_U.1 m, map_one, mul_one]
  · have : z.pull (S.glob i.castSucc / S.glob i.succ) = ℓ i := pt_ext (q := q) (by rw [h1, ← Pt.map_pull, zq]; rfl) fun a => by
      have g {M : Type} [CommGroup M] (a b c l : M) : a * c / (b * (c * (a / b / l))) = l := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_div]; abel
      simp only [Pt.chr_pull, Fld.Lev.Sd.glob_div, map_div, d, hU.artin_section, es, y, g]
    rw [rat, this]; exact h4 i hi

end ArtinAllFields.EisensteinContinuation₃.WildCollision.HigherMoments
