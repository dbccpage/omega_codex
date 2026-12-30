import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Twist
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TwistedLineCharacter
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open CategoryTheory
open RankInduction₂ (𝕋 Frame)
open GeneralisedEigenspace₂ (hm)
open Sh (fixedPrimes StageRingProduct TruncatedStageRing FactorsThroughGerm sqMap)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W R K ι : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [Field K]
  {S : F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F}

theorem exists_killed [IsArtinianRing R] {I : Ideal R} (ne : I ≠ ⊤) : ∃ r ≠ 0, ∀ m ∈ I, m * r = 0 := by
  by_contra! h
  obtain ⟨k, e⟩ := IsArtinian.monotone_stabilizes (R := R) (M := R) ⟨fun k => OrderDual.toDual (I ^ k), fun _ _ => Ideal.pow_le_pow_right⟩
  obtain ⟨r, m, z⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I (I ^ k) (IsNoetherian.noetherian _)
    ((show I ^ k = I ^ (k + 1) from e _ k.le_succ).trans (pow_succ' I k)).le
  have (k : ℕ) : ∃ m ∈ I ^ k, r * m ≠ 0 := by
    induction k with
    | zero => exact ⟨1, by simp, fun e => ne (I.eq_top_iff_one.2 (by simpa [(mul_one r).symm.trans e] using m))⟩
    | succ k ih =>
      obtain ⟨a, b, c⟩ := ih
      obtain ⟨d, e, f⟩ := h _ c
      exact ⟨a * d, pow_succ I k ▸ Ideal.mul_mem_mul b e, by rwa [← mul_assoc, mul_comm]⟩
  exact (this k).elim fun a h => h.2 (z a h.1)

open scoped IsMulCommutative in
theorem exists_joint {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (a : ι → Module.End K V) (t : ι → K) (c : ∀ i j, Commute (a i) (a j))
    (h : ∀ x ∈ Algebra.adjoin K (.range fun i => (a i, t i)), x.1 = 0 → x.2 = 0) : ∃ v ≠ 0, ∀ i, a i v = t i • v := by
  have := CompatibilityTheory.Algebra.isMulCommutative_adjoin K (s := .range fun i => (a i, t i)) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact Prod.ext (c i j) (mul_comm _ _))
  have m (i) := Algebra.subset_adjoin (R := K) (Set.mem_range_self (f := fun i => (a i, t i)) i)
  generalize Algebra.adjoin K (.range fun i => (a i, t i)) = C at *
  have := IsArtinianRing.of_finite K C
  obtain ⟨r, ne, z⟩ := exists_killed (R := C) (RingHom.ker_ne_top ((RingHom.snd _ _).comp C.val.toRingHom))
  obtain ⟨v, e⟩ := DFunLike.ne_iff.1 fun e => ne (Subtype.ext (Prod.ext e (h r r.2 e)))
  exact ⟨_, e, fun i => sub_eq_zero.1 (congrArg (·.1.1 v) (z (⟨_, m i⟩ - algebraMap K C (t i)) (sub_self (t i))))⟩

theorem central_mul {a b : 𝔣.Ops 𝔫} (i : Central 𝔫 a) (j : Central 𝔫 b) : Central 𝔫 (a * b) := fun v k =>
  ((i v k).and (j v k)).mono fun _ h => by rw [Pi.mul_apply]; exact (LValueAlgebra.null_both h.1 h.2).2

set_option maxHeartbeats 800000 in
theorem exists_eigen [IsLocalRing R] {g θ} (h : IsOpChar (R := R) 𝔣 𝔫 g θ) (dp : S.IsDeep) (f : R →+* K) {T : 𝔣.Ops 𝔫} (c : Central 𝔫 T) :
    ∃ v ≠ 0, hm (Sh.top (n + 1) 𝔫.K) (LValueAlgebra.ρ 𝔣 𝔫 (f.comp g) T) v = f (θ T) • v ∧ ∀ a, hm _ (LValueAlgebra.ρ 𝔣 𝔫 (f.comp g) (LValueAlgebra.hk (V := fixedPrimes F) 𝔣 𝔫 a)) v = f (g (LValueAlgebra.tv a)) • v := by
  have := LValueAlgebra.fin 𝔣 𝔫 dp (f.comp g) (Sh.top (n + 1) 𝔫.K)
  have cm := LValueAlgebra.central_comm (f := f.comp g) (d := Sh.top (n + 1) 𝔫.K) c
  have oc : ∀ e : 𝔣.Ops 𝔫 →₀ K, _ → (hm (Sh.top (n + 1) 𝔫.K) (∑ T ∈ e.support, e T • LValueAlgebra.ρ 𝔣 𝔫 (f.comp g) T)).HasEigenvalue (∑ T ∈ e.support, e T * f (θ T)) := h.occurs K f
  generalize LValueAlgebra.ρ 𝔣 𝔫 (f.comp g) = ρ at cm oc ⊢
  generalize 𝔣.cx (𝔣.ord 𝔫) (f.comp g) = Y, Sh.top (n + 1) 𝔫.K = d at *
  let o (a : Option _) := a.elim T (LValueAlgebra.hk (V := fixedPrimes F) 𝔣 𝔫)
  have one : θ 1 = 1 := by simpa only [Pi.one_apply, map_one, ← Pi.one_def] using h.scalar 1
  refine (exists_joint (fun a => hm d (ρ (o a))) (fun a => f (θ (o a))) ?_ fun x m z => ?_).imp fun v k =>
    ⟨k.1, k.2 none, fun a => (k.2 (some a)).trans (congrArg (f · • v) (h.hecke ⟨a.1, LValueAlgebra.tame a.1.2.2⟩ a.2 a.1.2.2))⟩
  · rintro (_ | a) (_ | b)
    exacts [.refl _, cm b, (cm a).symm, ((LValueAlgebra.comm 𝔣 𝔫 a b).map ρ).map _]
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at m
  replace m : x ∈ Submodule.span K ((fun T => (hm d (ρ T), f (θ T))) '' {T | Central 𝔫 T}) := Submodule.span_mono (fun x m => by
    induction m using Submonoid.closure_induction with
    | mem x m =>
      obtain ⟨_ | a, rfl⟩ := m
      exacts [⟨T, c, rfl⟩, ⟨o a, fun _ _ => .of_forall fun _ => LValueAlgebra.null_comm (Sh.ExactFreeChains.hecke_comm (𝔫.isLev S _) ..), rfl⟩]
    | one => exact ⟨1, fun _ _ => .of_forall fun _ => LValueAlgebra.null_comm (.one_left _), by simp only [one, map_one, Prod.mk_one_one]⟩
    | mul _ _ _ _ u v =>
      obtain ⟨⟨a, i, rfl⟩, b, j, rfl⟩ := And.intro u v
      exact ⟨a * b, central_mul i j, by simp only [h.mul a b i j, map_mul, Prod.mk_mul_mk]⟩) m
  obtain ⟨e, s, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 m
  obtain ⟨v, k⟩ := (oc e s).exists_hasEigenvector
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk] at z ⊢
  simp only [map_sum, map_smul, z] at k
  exact (smul_eq_zero.1 k.apply_eq_smul.symm).resolve_right k.2

structure Sim {α β : Type 1} (Y Y' : ArtinAllFields.OperatorCalculus.Cx K) (a : α → End Y) (b : β → End Y') (r : α → β → Prop) : Prop where
  out : ∀ d, ∃ e : Y.homology d ≃ₗ[K] Y'.homology d, ∀ T T', r T T' → ∀ v, e (hm d (a T) v) = hm d (b T') (e v)

theorem Sim.of {α β : Type 1} {Y Y' : ArtinAllFields.OperatorCalculus.Cx K} {a : α → (Y ⟶ Y)} {b : β → (Y' ⟶ Y')} {r : α → β → Prop} {c : Y ⟶ Y'} (i : Sh.Isog 1 c)
    (h : ∀ T T', r T T' → ∃ t, a T ≫ c = c ≫ t ∧ ArtinAllFields.OperatorCalculus.Htpy t (b T')) : Sim Y Y' a b r := by
  obtain ⟨g, ⟨u⟩, ⟨v⟩⟩ := i
  rw [one_smul] at u v
  refine ⟨fun d => ⟨(HomotopyEquiv.toHomologyIso ⟨c, g, u, v⟩ d).toLinearEquiv, fun T T' k x => ?_⟩⟩
  obtain ⟨t, e, ⟨k⟩⟩ := h T T' k
  have := congrArg (HomologicalComplex.homologyMap · d) e
  simp only [HomologicalComplex.homologyMap_comp, k.homologyMap_eq] at this
  exact congrArg (·.hom x) this

theorem isog_iso {Y Y' : ArtinAllFields.OperatorCalculus.Cx K} {c : Y ⟶ Y'} (_ : IsIso c) : Sh.Isog 1 c := ⟨inv c, ⟨.ofEq (by simp)⟩, ⟨.ofEq (by simp)⟩⟩

theorem coeffChange_map_smul {A : Type} [CommRing A] {x : R →+* A} (C : ArtinAllFields.OperatorCalculus.Coeff x) (r : R) {Y : ArtinAllFields.OperatorCalculus.Cx R} (f : Y ⟶ Y) : C.cx.map (r • f) = x r • C.cx.map f :=
  HomologicalComplex.hom_ext _ _ fun _ => C.smul _ _

theorem bounded [IsDomain R] [Algebra R K] [IsFractionRing R K] {Y : ArtinAllFields.OperatorCalculus.Cx R} {Y' : ArtinAllFields.OperatorCalculus.Cx K} {ρ : End Y →+* End Y'} (h : GeneralisedEigenspace₂.Fibre (algebraMap R K) ρ)
    (bt : ∃ r, Sh.Betti 1 Y r) (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i)) {j} {v : Y'.homology j} (ne : v ≠ 0) : ∃ d ≠ 0, ∀ (m) (b : Fin m → R) (Z : Fin m → (Y ⟶ Y)) r,
      hm j (ρ (∑ t, b t • Z t : Y ⟶ Y)) v = algebraMap R K r • v → d * r ∈ Ideal.span (.range b) := by
  have := h.bounded bt.choose_spec bd ne
  rw [toAlgebra_algebraMap] at this
  obtain ⟨N, fg, k⟩ := this
  obtain ⟨d, z, int⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors R) fg
  refine ⟨d, nonZeroDivisors.ne_zero z, fun m b Z r e => ?_⟩
  have mem (t) := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_range_self (f := b) (x := t))
  generalize Ideal.span (.range b) = I at *
  have := (k _ _ e).2 I ⟨.ofEq (by rw [Functor.map_sum]; exact Finset.sum_eq_zero fun t _ => by rw [coeffChange_map_smul, mem, zero_smul])⟩
  obtain ⟨s, m, e⟩ := (Submodule.smul_le.2 fun a m x n => (int x n).elim fun y e => ⟨a • y, I.mul_mem_right y m, by rw [map_smul]; exact (congrArg _ e).trans (smul_comm a d x)⟩ :
    I • N ≤ (Submodule.map (Algebra.linearMap R K) I).comap (LinearMap.lsmul R K d)) this
  rwa [← IsFractionRing.injective R K (e.trans ((Algebra.smul_def d _).trans (map_mul _ d r).symm))]

variable {B : ℕ → Type} [∀ j, CommRing (B j)] [∀ j, Algebra ℤ_[p] (B j)] {y y' : Sh.Datum (n + 1) (StageRingProduct B) S}

theorem sop_smul_apply (x : StageRingProduct B →+* R) (a : StageRingProduct B) (T : 𝔫.Ops (n + 1) S B) : 𝔫.sop ⊥ x y (fun i => a i • T i) = x a • 𝔫.sop ⊥ x y T :=
  NatTrans.congr_app (Sh.patchOp_smul ..) _

theorem sop_add_apply (x : StageRingProduct B →+* R) (T T' : 𝔫.Ops (n + 1) S B) : 𝔫.sop ⊥ x y (fun i => T i + T' i) = 𝔫.sop ⊥ x y T + 𝔫.sop ⊥ x y T' :=
  NatTrans.congr_app (Sh.patchOp_add (T := T) (T' := T') ..) _

theorem mul_eigenvalue_sop_mem_span [IsDomain R] [Algebra R K] [IsFractionRing R K] (ok : y.Ok) {x : StageRingProduct B →+* R} (ae : FactorsThroughGerm x) {j} {v : (𝔫.borelChartComplex ⊥ ((algebraMap R K).comp x) y).homology j} (ne : v ≠ 0) :
    ∃ d ≠ 0, ∀ (m) (b : Fin m → StageRingProduct B) (Z : Fin m → 𝔫.Ops (n + 1) S B) r,
      hm j (𝔫.sop ⊥ ((algebraMap R K).comp x) y fun i => ∑ t, b t i • Z t i) v = algebraMap R K r • v → d * r ∈ Ideal.span (.range fun t => x (b t)) := by
  obtain ⟨ρ, h, e⟩ := (LValueAlgebra.chg 𝔫 y x (algebraMap R K) rfl).fibre
  have bt := (Sh.Num.IsFin.ord (D := 𝔫)).betti ok ae (.inl rfl)
  rw [Nat.cast_one] at bt
  have (i : StageIndex₂) : ∀ k > 0, Limits.IsZero (((𝔫.sharp y).obj (𝔫.ordWild y) i).X k) :=
    LValueAlgebra.cones_zero ((Sh.Kos.ofNat _ (𝔫.symAt_comm y i) fun a => y.s a.1 a.2 i).obj (𝔫.ordWild y i))
      (fun k l => (MonoidalCategory.tensorRight (𝔫.chartMod y i)).map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ k l.ne')) _
  refine (bounded h bt ⟨0, Sh.patch_above _ _ _ _ _ this⟩ ne).imp fun d => .imp_right fun k m b Z r q => k m _ (fun t => 𝔫.sop ⊥ x y (Z t)) r ?_
  have s := map_sum (AddMonoidHom.mk' (𝔫.sop ⊥ x y) (sop_add_apply x)) (fun t i => b t i • Z t i) .univ
  simp only [AddMonoidHom.mk'_apply, sop_smul_apply, Finset.sum_fn] at s
  rwa [← e, s] at q

variable {f : ∀ j, S.LevelClassGroup →* (B j)ˣ} {χ : ∀ j, ℕ → (ArtinAllFields.Cx.Af 𝔫.K)ˣ →* (B j)ˣ}

theorem sim_twist (ok : y.Ok) (ok' : y'.Ok) (tw : ∀ i : StageIndex₂, Sh.ChartTwist.IsTwist (f i.1) (y.at_ i) (y'.at_ i)) (good : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Sh.ChartTwist.Good 𝔫 (f i.1) i.2 (χ i.1 i.2))
    {x : StageRingProduct B →+* K} (ae : FactorsThroughGerm x) : Sim _ _ (𝔫.sop ⊥ x y) (𝔫.sop ⊥ x y') fun T T' => ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Sh.ChartTwist.Conj (χ i.1 i.2) (T i) (T' i) := by
  obtain ⟨e, i, k⟩ := Sh.ChartTwist.Pair.exists_iso ok ok' tw .ord good ae ⊥ fun _ _ h => h.elim
  exact .of (isog_iso i) fun T T' h => ⟨_, k T T' h, ⟨.refl _⟩⟩

variable [∀ j, Sh.IsSt p (B j)]

variable (𝔫) in
theorem sim_change {C : ℕ → Type} [∀ j, CommRing (C j)] [∀ j, Algebra ℤ_[p] (C j)] {φ : ∀ i : StageIndex₂, C i.1 →+* B i.1} {y : Sh.Datum (n + 1) (StageRingProduct C) S} (ok : y.Ok)
    {x : StageRingProduct B →+* K} (ae : FactorsThroughGerm x) {z} (e : x.comp (sqMap φ) = z) :
    Sim _ _ (𝔫.sop ⊥ z y) (𝔫.sop ⊥ x (y.map (sqMap φ))) fun T T' => ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (𝔫.push S φ T i - T' i).Null := by
  subst e
  obtain ⟨c, k, h, i⟩ := 𝔫.change_sharp φ ok ae (.inl rfl) .ord fun i => (𝔫.nonempty_baseChange_ordWild φ ok i).some
  rw [Nat.cast_one, one_pow] at i
  exact .of i fun T T' e => ⟨_, h T, Sh.patchOp_htpy (h := ae) (e := e) ..⟩

variable {φ φ' : ∀ i : StageIndex₂, TruncatedStageRing 𝔣.Λ i.1 →+* B i.1}

variable (𝔫) in
theorem sim_frame (ok : 𝔣.y.st.Ok) {x : StageRingProduct B →+* R} (ae : FactorsThroughGerm x) {g : _ →+* R} (e : x.comp (sqMap φ) = g.comp 𝔣.x) (k : R →+* K) :
    Sim _ _ (LValueAlgebra.ρ 𝔣 𝔫 (k.comp g)) (𝔫.sop ⊥ (k.comp x) (𝔣.y.st.map (sqMap φ))) fun T T' => ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (𝔫.push S φ T i - T' i).Null := by
  have := sim_change 𝔫 (φ := φ) ok (ae.comp k) (z := (k.comp g).comp 𝔣.x) (by rw [RingHom.comp_assoc, e, RingHom.comp_assoc])
  exact (LValueAlgebra.same 𝔣 𝔫 (k.comp g) fun Y a => Sim Y _ a (𝔫.sop ⊥ (k.comp x) (𝔣.y.st.map (sqMap φ))) _).mp this

theorem on_line {V : Type} [AddCommGroup V] [Module K V] {U : Submodule K V} (one : Module.finrank K U = 1) : ∃ v ≠ (0 : V), ∀ u ∈ U, u ≠ 0 → ∃ c : K, c • u = v := by
  obtain ⟨v, ne, -⟩ := finrank_eq_one_iff'.1 one
  exact ⟨v, by simpa using ne, fun u m z => ((finrank_eq_one_iff_of_nonzero' (⟨u, m⟩ : U) (by simpa using z)).1 one v).imp fun _ => congrArg Subtype.val⟩

theorem mem_genEig {Y : ArtinAllFields.OperatorCalculus.Cx K} {T : ι → End Y} {t : ι → K} {d v} (h : ∀ a, hm d (T a) v = t a • v) : v ∈ Sh.genEig Y T t d :=
  (Submodule.mem_iInf _).2 fun a => Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 (h a))

set_option maxHeartbeats 800000 in
theorem compare [IsLocalRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K] {g g' θ θ'} (h : IsOpChar (R := R) 𝔣 𝔫 g θ) (h' : IsOpChar (R := R) 𝔣 𝔫 g' θ')
    (t : LValueAlgebra.Tight 𝔣 𝔫 ((algebraMap R K).comp g)) {x : StageRingProduct B →+* R} (ae : FactorsThroughGerm x) (e : x.comp (sqMap φ) = g.comp 𝔣.x) (e' : x.comp (sqMap φ') = g'.comp 𝔣.x)
    (tw : ∀ i : StageIndex₂, Sh.ChartTwist.IsTwist (f i.1) ((𝔣.y.st.map (sqMap φ')).at_ i) ((𝔣.y.st.map (sqMap φ)).at_ i)) (good : ∀ j, ∀ᶠ m in NatHyperfilter, Sh.ChartTwist.Good 𝔫 (f j) m (χ j m))
    (fr : ∀ j, ∀ v ∉ S.primes, ∀ᶠ m in NatHyperfilter, χ j m (ArtinAllFields.Cx.unif (𝔫.pl v m)) = f j (S.toCl (Gal.frob v)))
    (rev : ∀ v k, g' ((RankInduction₂.uT _ F n).rev v k) = x (fun i => f i.1 (S.toCl (Gal.frob v.1))) ^ k * g ((RankInduction₂.uT _ F n).rev v k)) :
    ∃ d ≠ 0, ∀ (T : 𝔣.Ops 𝔫) (T' : 𝔫.Ops (n + 1) S B) (u : StageRingProduct B) (m) (b : Fin m → StageRingProduct B), Central 𝔫 T → (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (𝔫.push S φ T i - T' i).Null) →
      (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (𝔫.push S φ' T i - T' i).Null) → (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∃ Z : Fin m → Sh.Oper (n + 1) (B i.1) 𝔫.X (𝔫.lev S i.2), Sh.ChartTwist.Conj (χ i.1 i.2) (T' i) (u i • T' i + ∑ t, b t i • Z t)) →
      d * (θ' T - x u * θ T) ∈ Ideal.span (.range fun t => x (b t)) := by
  have ok := 𝔣.small.ok t.1 (LValueAlgebra.p_Λ 𝔣)
  obtain ⟨A, a⟩ := (sim_frame 𝔫 ok ae e (algebraMap R K)).out (Sh.top (n + 1) 𝔫.K)
  obtain ⟨A', a'⟩ := (sim_frame 𝔫 ok ae e' (algebraMap R K)).out (Sh.top (n + 1) 𝔫.K)
  obtain ⟨C, c⟩ := (sim_twist (ok.change φ') (ok.change φ) tw (Pat.eventually_stageUltrafilter_iff.2 (.of_forall good)) (ae.comp (algebraMap R K))).out (Sh.top (n + 1) 𝔫.K)
  have one := t.one
  rw [← t.eq subset_rfl] at one
  obtain ⟨v, ne, line⟩ := on_line one
  obtain ⟨d, z, bd⟩ := mul_eigenvalue_sop_mem_span (ok.change φ) ae (A.map_ne_zero_iff.2 ne)
  refine ⟨d, z, fun T T' u m b cen p₁ p₂ cj => ?_⟩
  obtain ⟨Z, cj⟩ := Filter.skolem.1 cj
  obtain ⟨w, z, eT, eH⟩ := exists_eigen h t.1 (algebraMap R K) cen
  obtain ⟨w', z', eT', eH'⟩ := exists_eigen h' t.1 (algebraMap R K) cen
  obtain ⟨k, ek⟩ := line w (mem_genEig eH) z
  obtain ⟨w₁, e₁⟩ := A.surjective (C (A' w'))
  obtain ⟨k', ek'⟩ := line w₁ (mem_genEig fun q => A.injective <| by
    have out := (𝔫.mem_lev S q.1).mono fun _ h => mt h.1 q.1.2.2
    have ps (φ : ∀ i : StageIndex₂, TruncatedStageRing 𝔣.Λ i.1 →+* B i.1) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (𝔫.push S φ (LValueAlgebra.hk 𝔣 𝔫 q) i - 𝔫.hecke (n + 1) S B q.1 q.2 i).Null := (Sh.PatchedBaseChange.ae_snd out).mono fun i m => by
      rw [Sh.Num.push, LValueAlgebra.hk, Sh.Num.hecke, Sh.Num.hecke, Sh.Oper.push_hecke (lev := 𝔫.isLev S _) (lev' := 𝔫.isLev S _) (hv := m) (le := subset_rfl), sub_self]; exact Sh.Oper.null_zero
    let s : StageRingProduct B := fun i => f i.1 (S.toCl (Gal.frob q.1.1))
    have := c (𝔫.hecke (n + 1) S B q.1 q.2) (fun i => (s ^ q.2) i • 𝔫.hecke (n + 1) S B q.1 q.2 i) (Pat.eventually_stageUltrafilter_iff.2 (.of_forall fun j => by
      filter_upwards [fr j _ q.1.2.2, out] with m a b
      simp only [s, Pi.pow_apply, ← a]; exact Sh.ChartTwist.conj_hecke (𝔫.isLev S m) b _)) (A' w')
    rw [← a' _ _ (ps φ'), eH', A'.map_smul, C.map_smul, ← e₁, sop_smul_apply, map_smul (hm _), LinearMap.smul_apply, ← a _ _ (ps φ), LValueAlgebra.tv, rev, ← map_pow x, map_mul (algebraMap R K), mul_smul] at this
    rw [A.map_smul]
    exact (((Pi.isUnit_iff.2 fun _ => Units.isUnit _ : IsUnit s).pow q.2).map ((algebraMap R K).comp x)).smul_left_cancel.1 this.symm)
    (A.map_ne_zero_iff.1 (e₁.trans_ne (C.map_ne_zero_iff.2 (A'.map_ne_zero_iff.2 z'))))
  have E₁ : hm _ (𝔫.sop ⊥ ((algebraMap R K).comp x) (𝔣.y.st.map (sqMap φ)) T') (A v) = algebraMap R K (θ T) • A v := by
    rw [← a _ _ p₁, ← ek, LinearMap.map_smul, eT, smul_comm k, A.map_smul]
  have E₂ := congrArg (k' • ·) (c _ _ cj (A' w'))
  beta_reduce at E₂
  rw [← a' _ _ p₂, eT', A'.map_smul, C.map_smul, ← e₁, smul_comm k', ← LinearMap.map_smul (hm _ _) k', ← A.map_smul k', ek', sop_add_apply, sop_smul_apply, map_add (hm _), map_smul (hm _), LinearMap.add_apply,
    LinearMap.smul_apply, E₁] at E₂
  refine bd m b (fun t i => Z i t) _ ?_
  rw [map_sub (algebraMap R K), map_mul (algebraMap R K), sub_smul, mul_smul]
  exact eq_sub_of_add_eq' E₂.symm

end ArtinAllFields.EF.MC.TwistedLineCharacter
