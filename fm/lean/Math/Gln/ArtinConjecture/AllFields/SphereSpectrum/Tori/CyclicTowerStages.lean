import Gln.ArtinConjecture.AllFields.SphereSpectrum.ToriDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.CyclicStep
noncomputable section
open ArtinSoluble NumberField Function Filter
open ArtinSoluble.C.Zeta (pl grp place_eq_iff_exists_smul)
namespace ArtinAllFields.SphereSpectrum.DeepPrimeTori
open Fld StageFunctoriality ArtinAllFields.Cx
variable {p N n m : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E}

theorem all_le {P : ℕ → ℕ → Prop} (h : ∀ k ≤ n, ∀ᶠ m in NatHyperfilter, P k m) : ∀ᶠ m in NatHyperfilter, ∀ k ≤ n, P k m := (Set.finite_Iic n).eventually_all.2 h
theorem all_lt {P : ℕ → ℕ → Prop} (h : ∀ k < n, ∀ᶠ m in NatHyperfilter, P k m) : ∀ᶠ m in NatHyperfilter, ∀ k < n, P k m := (Set.finite_Iio n).eventually_all.2 h

theorem map_toCl (S : F.Lev) (h : F' ≤ F) (g) : Cl.map (K := F.G) (L := F'.G) (S := S.set) h le_rfl ((S.above h).toCl g) = S.toCl (Fld.res h g) :=
  (congrArg _ (cl_coe g).symm).trans ((Cl.map_cl _ _ g.2).trans (cl_coe (Fld.res h g)))

theorem norm_recCl (S : F.Lev) (h : F' ≤ F) (x : F'.IdeleSequence) :
    Cl.map (K := F.G) (L := F'.G) (S := S.set) h le_rfl ((S.above h).recCl x) = S.recCl fun m => nm F F' m (x m) := by
  refine DFunLike.congr_fun ((S.above h).ideleSequence_hom_ext (A := S.LevelClassGroup) (r := (Cl.map (K := F.G) (L := F'.G) h le_rfl).toMonoidHom.comp (S.above h).recCl)
    (r' := S.recCl.comp (.piMap (nm F F'))) (fun u => ?_) fun T _ x k => ?_) x
  · have k (m) : ∃ b : (F.StageField m)ˣ, nm F F' m (princ (u m)) = princ b := by
      by_cases l : F.field m ≤ F'.field m
      exacts [(Lifts.isNorm (F := F) (F' := F') (m := m) (i := (IntermediateField.inclusion l).toRingHom) fun _ => rfl).princ _, ⟨1, by rw [show nm F F' m = 1 from dif_neg l]; simp⟩]
    choose b k using k
    exact ((congrArg (Cl.map (K := F.G) (L := F'.G) (S := S.set) h le_rfl) ((S.above h).isRecCl.princ u)).trans (map_one _)).trans ((congrArg S.recCl (funext k)).trans (S.isRecCl.princ b)).symm
  obtain ⟨U, a, b⟩ : ∃ U : F.Lev, S ≤ U ∧ T ≤ U.above h := by
    obtain ⟨n, w, r⟩ := T.isLevel.exists_reps
    exact ⟨⟨_, S.isLevel.union (isPrimeSet_primesOf F.G ((Set.finite_range w).image _))⟩, fun _ => .inl, fun u m =>
      let ⟨i, g, k, e⟩ := r.surj u m; .inr ⟨_, ⟨i, rfl⟩, g, h k, e⟩⟩
  have k : ∀ᶠ m in NatHyperfilter, IsSUnit ((U.above h).st m) (x m) := k.mono fun m k v n => k v fun c => n (T.st_mono _ b m c)
  have i : Into U (U.above h) 1 := into_one h rfl
  have : Cl.map (K := F.G) (L := F'.G) (S := U.set) h le_rfl ((U.above h).recCl x) = U.recCl fun m => nm F F' m (x m) := by
    rw [(U.above h).isRecCl.unram x k, U.isRecCl.unram, ← map_localArtinSymbol_eq_norm (S := U) (S' := U.above h) h rfl, (U.above h).art_mapH_eq_map_art U h rfl]; rfl
    filter_upwards [k, i.lifts, (isSt_lev U).below (isSt_lev (U.above h)) i.lev] with m k ⟨j, l⟩ e using l.isNorm.sunit _ _ (e j l ▸ k)
  obtain ⟨g', e', -⟩ := F'.exists_artin x
  obtain ⟨g, e, -⟩ := F.exists_artin fun m => nm F F' m (x m)
  show Cl.map (K := F.G) (L := F'.G) (S := S.set) h le_rfl ((S.above h).recCl x) = S.recCl fun m => nm F F' m (x m)
  rw [e, e', map_toCl] at this ⊢
  exact QuotientGroup.eq.2 (S.clKer_anti a (QuotientGroup.eq.1 this))

theorem exists_inertia (K : IntermediateField ℚ Qb) {u : QPlace} {t : GQ} (d : t • u = u)
    (h : ∀ x : 𝓞 K, t • algebraMap _ AlgebraicIntegers₃ x - algebraMap _ AlgebraicIntegers₃ x ∈ u.ideal) : ∃ b ∈ grp K, t * b ∈ u.I := by
  let _ : TopologicalSpace AlgebraicIntegers₃ := ⊥
  have : DiscreteTopology AlgebraicIntegers₃ := ⟨rfl⟩
  have : CompactSpace (grp K) := isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed K).isCompact
  have : ContinuousSMul GQ AlgebraicIntegers₃ := ⟨continuous_prod_of_discrete_right.2 fun x => (GQ.isLocallyConstant_smul x).continuous⟩
  have : SMulCommClass (grp K) (𝓞 K) AlgebraicIntegers₃ := ⟨fun g a x => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']; exact congrArg (· * _) (RingOfIntegers.ext (g.2 a.1))⟩
  have : Algebra.IsInvariant (𝓞 K) AlgebraicIntegers₃ (grp K) := ⟨fun x h =>
    ⟨⟨⟨x, (InfiniteGalois.fixedField_fixingSubgroup K).le fun g => congrArg Subtype.val (h g)⟩, (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K Qb).injective).1 x.2⟩, rfl⟩⟩
  obtain ⟨b, e⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := grp K) (u.ideal.under (𝓞 K)) u.ideal
    (.ofRingEquiv (f := u.ideal.quotientEquiv u.ideal (MulSemiringAction.toRingEquiv GQ AlgebraicIntegers₃ t) (congrArg QPlace.ideal d).symm)
      (Ideal.Quotient.mk_surjective.forall.2 fun x => Ideal.Quotient.eq.2 (h x)))
  have k (x : AlgebraicIntegers₃) : t • x - b.1.1 • x ∈ u.ideal := Ideal.Quotient.eq.1 (DFunLike.congr_fun e (Ideal.Quotient.mk _ x)).symm
  exact ⟨_, inv_mem b.1.2, fun x => by simpa [mul_smul] using k (b.1.1⁻¹ • x)⟩

theorem lift_inertia {t u} {i : F.StageField m →+* F.StageField m} (l : Lifts t i) (h : ∀ x, RingOfIntegers.mapRingHom i x - x ∈ (F.under m u).asIdeal) :
    ∃ b ∈ grp (F.field m), t * b ∈ u.I := by
  have e : F.under m u = F.under m (t⁻¹ • u) := by
    rw [← l.below (t⁻¹ • u), smul_inv_smul]
    exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => ((Ideal.add_mem_iff_right _ (h x)).symm.trans (by rw [sub_add_cancel]; rfl)))
  obtain ⟨a, k, e⟩ := (place_eq_iff_exists_smul (F.field m)).1 e
  obtain ⟨b, c, d⟩ := exists_inertia (F.field m) (u := u) (t := t * a) (by rw [mul_smul, e, smul_inv_smul]) fun x => by
    rw [show (t * a) • algebraMap _ AlgebraicIntegers₃ x = RingOfIntegers.mapRingHom (F.toAlgebraicClosure m) (RingOfIntegers.mapRingHom i x) from RingOfIntegers.ext (l.comp (lifts_id.2 k) x.1).symm]
    exact h x
  exact ⟨a * b, mul_mem k c, d⟩

structure IsTower (L : ℕ → Fld E) (S : (L 0).Lev) (γ : 𝔾 p) (n : ℕ) : Prop where
  le : ∀ k, L k ≤ L 0
  anti : ∀ k l, k ≤ l → l ≤ n → L l ≤ L k
  base : ∀ k ≤ n, IsCyc (L 0).G (L k).G γ (p ^ k)
  unram : ∀ w ∉ S, w.I ⊓ (L 0).G ≤ (L n).G
  tame : ∃ w ∈ S, w ∉ pPlaces p

namespace IsTower
variable {L : ℕ → Fld E} {S : (L 0).Lev} {γ : 𝔾 p} (T : IsTower L S γ n)

abbrev lev (k : ℕ) : (L k).Lev := S.above (T.le k)

structure At (m : ℕ) (s : GQ) : Prop where
  anti : ∀ k < n, grp ((L (k + 1)).field m) ≤ grp ((L k).field m)
  base : ∀ k ≤ n, IsCyc (grp ((L 0).field m)) (grp ((L k).field m)) s (p ^ k)
  unram : ∀ k ≤ n, ∀ u, (L k).under m u ∉ (T.lev k).st m → ∀ g ∈ u.I ⊓ grp ((L 0).field m), g ∈ grp ((L k).field m)
  tame : ∀ k ≤ n, ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ ∃ v ∈ (T.lev k).st m, v ∈ wild l ((L k).StageField m)
  side : ∀ k ≤ n, ∀ l ≤ n, ∀ g ∈ grp ((L 0).field m), ∀ i, Lifts g i → below i ⁻¹' ((L k).side m).P = ((L l).side m).P
  st : ∀ k ≤ n, ∀ l ≤ n, ∀ g ∈ grp ((L 0).field m), ∀ i, Lifts g i → below i ⁻¹' (T.lev k).st m = (T.lev l).st m

theorem stage {s} (e : γ⁻¹ * ofSeq p s ∈ (L n).G) : ∀ᶠ m in NatHyperfilter, T.At m (s m) := by
  refine .mp ?f <| .mp ?e <| .mp ?d <| .mp ?c <| .mp ?b <| .mp ?a <| .of_forall fun m => At.mk (T := T) (m := m) (s := s m)
  case a => exact all_lt fun k h => (fieldSeq _).le (fieldSeq _) (T.anti k _ k.le_succ h)
  case b => exact all_le fun k h => ((T.base k h).congr (T.anti k n h le_rfl e)).stage
  case c =>
    exact all_le fun k h => Z.los_eventually_forall fun u a => Z.los_eventually_forall fun g b => ((L k).ofSeq_mem g).1 <| T.anti k n h le_rfl <|
      T.unram _ (mt (isSt_lev (T.lev k) u).1 (Ultrafilter.eventually_not.1 a)) ⟨Z.ofSeq_mem_I (b.mono fun _ b => b.1), ((L 0).ofSeq_mem g).2 (b.mono fun _ b => b.2)⟩
  case d =>
    obtain ⟨w, a, b⟩ := T.tame
    refine all_le fun k _ => ((L k).prime w).st_spec.mono fun m h => ?_
    have := Fact.mk (((L k).prime w).seq m).char_prime
    exact ⟨_, this.out, fun e => b ((StageFunctoriality.place_mem (isLevel_pPlaces _).stable).1 (h.1.1 ((place_mem_wild_iff ((L k).field m) _).2 e))), _,
      .inl ⟨_, (T.lev k).prime_mem_primes.2 a, rfl⟩, (place_mem_wild_iff ((L k).field m) _).2 rfl⟩
  case e => exact all_le fun k _ => all_le fun l _ => Z.los_eventually_forall fun g h => (isSt_side _).below (isSt_side _) fun _ => (E.isPrimeSet_P (L 0).le).stable.smul_mem_iff (((L 0).ofSeq_mem g).2 h)
  case f => exact all_le fun k _ => all_le fun l _ => Z.los_eventually_forall fun g h => (isSt_lev _).below (isSt_lev _) fun _ => S.isLevel.stable.smul_mem_iff (((L 0).ofSeq_mem g).2 h)

open Multiplicative in
variable {T} in
theorem At.nonempty {s} (H : T.At m s) {D Q Y E₀ : Type} [CommGroup D] [CommGroup Q] {g : MulAut Q} {c : ℕ} {e : E₀ → Qb} {ι : ∀ k, E₀ → (L k).StageField m}
    {τ : ∀ k, Torus ((L k).StageField m) N →* D × Q} {la : ∀ k, (Af ((L k).StageField m))ˣ → Y} (hι : ∀ k x, (L k).toAlgebraicClosure m (ι k x) = e x)
    (τg : ∀ k ≤ n, ∀ t, τ k (up (L k) (L k) m s ∘ t) = ((τ k t).1, g (τ k t).2)) (τe : ∀ k < n, ∀ t, τ (k + 1) (up (L k) (L (k + 1)) m 1 ∘ t) = τ k t)
    (neat : ∀ k ≤ n, ∀ t, t ^ p = 1 → (∃ q, q ^ p ^ c = (τ k t).2) → ∀ i, part (wild p ((L k).StageField m)) (t i) = 1)
    (lg : ∀ k ≤ n, ∀ x, la k (up (L k) (L k) m s x) = la k x) (le : ∀ k < n, ∀ x, la (k + 1) (up (L k) (L (k + 1)) m 1 x) = la k x) :
    Nonempty (Stage n (fun k => (L k).side m) (fun k => (T.lev k).st m) ι g c τ la) := by
  have nat {k} : Surjective fun j : ℕ => (ofAdd j : Cyc p k) := ZMod.natCast_zmod_surjective
  have ex (k) : ∃ _ : MulSemiringAction (Cyc p k) ((L k).StageField m), ∀ j : ℕ, Lifts (s ^ if k ≤ n then j else 0) (gal ((L k).StageField m) (ofAdd j : Cyc p k)) := by
    split_ifs with h; swap
    · exact ⟨.compHom _ (1 : Cyc p k →* RingAut ((L k).StageField m)), fun _ _ => rfl⟩
    obtain ⟨σ, l, o⟩ := (H.base k h).exists_gen
    refine ⟨.compHom _ (MonoidHom.mk' (fun j : Cyc p k => σ ^ j.toAdd.val) fun a b => by rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ o, pow_add]), fun j => ?_⟩
    have := l.pow j
    rw [pow_eq_pow_mod _ o, ← ZMod.val_natCast] at this; exact this
  choose act l₀ using ex
  have l {k} (h : k ≤ n) (j : ℕ) : Lifts (s ^ j) (gal ((L k).StageField m) (ofAdd j : Cyc p k)) := by simpa only [if_pos h] using l₀ k j
  have mem (j : ℕ) := pow_mem (H.base n le_rfl).mem j
  have step (k) (h : k < n) := (H.base k h.le).step (e := p) (H.base (k + 1) h) (H.anti k h)
  choose i li using fun k h => (step k h).exists_inc
  have gl (k) (h : k ≤ n) : IsGalLev (Cyc p k) ((L k).side m) ((T.lev k).st m) := ⟨(T.lev k).isLev_st m, H.tame k h,
    by simpa using (hp.out.odd_of_ne_two (L 0).odd).pow (n := k), nat.forall.2 fun j => H.side k h k h _ (mem j) _ (l h j), nat.forall.2 fun j => H.st k h k h _ (mem j) _ (l h j)⟩
  have it {k} (h : k ≤ n) (j : ℕ) : ideleMap (gal ((L k).StageField m) (ofAdd j : Cyc p k)) = (up (L k) (L k) m s)^[j] := by
    induction j with
    | zero => funext x; simp [ideleMap, Units.ext_iff]
    | succ j ih => funext x; rw [iterate_succ_apply, ← ih, ← (l h _).up, ← (l h _).up, pow_add, ← (l h j).up_up (l h 1), pow_one]
  refine ⟨{ act, emb := i, galLev := gl, layer := fun k h => ?_, emb_gal := fun k h j x => ?_, ι_gal := fun k => nat.forall.2 fun j x => ?_,
            ι_emb := fun k h x => ((L (k + 1)).toAlgebraicClosure m).injective (by rw [li, hι, hι]; rfl), τ_gal := fun k h j t => ?_,
            τ_emb := fun k h => (li k h).up ▸ τe k h, neat := fun k h => ?_, embedding_compat := fun k h => (li k h).up ▸ le k h,
            ideleFunction_gal_invariant := fun k h => nat.forall.2 fun j x => by rw [it h]; exact congrFun (iterate_invariant (g := la k) (funext (lg k h)) j) x }⟩
  · obtain ⟨o, f⟩ := (step k h).isFixed (li k h) (l h (p ^ k)) (by rw [← ofAdd_nsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]; rfl)
    refine ⟨gl _ h, (T.lev k).isLev_st m, o, f, under_surj.forall.2 ?_, H.side k h.le _ h 1 (one_mem _) _ (li k h), H.st k h.le _ h 1 (one_mem _) _ (li k h)⟩
    rintro u out ⟨σ, _⟩ a
    obtain ⟨j, rfl⟩ := nat σ
    obtain ⟨b, c, d⟩ := lift_inertia (l h j) a
    exact Subtype.ext ((ZMod.natCast_eq_zero_iff j _).2 (((H.base _ h).pow j).1 ((mul_mem_cancel_right c).1
      (H.unram _ h u out _ (Subgroup.mem_inf.2 ⟨d, mul_mem (mem j) ((H.base _ h).le c)⟩)))))
  · exact RingHom.congr_fun (((li k h).comp (l h.le j)).unique ((l h j).comp (li k h))) x
  · exact ((L k).toAlgebraicClosure m).injective ((l₀ k j _).trans (by rw [hι, ← hι 0]; exact mem _ (ι 0 x)))
  · rw [it h]
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ', comp_assoc, τg k h, ih, pow_succ']; rfl
  · obtain ⟨⟨v, a⟩, b⟩ := ((L k).side m).nonempty
    exact ⟨v, .inr (b.1 a), fun t c d i => by rw [← Set.singleton_inter_of_mem (b.1 a), ← part_part, neat k h t c d, map_one]⟩

end ArtinAllFields.SphereSpectrum.DeepPrimeTori.IsTower
