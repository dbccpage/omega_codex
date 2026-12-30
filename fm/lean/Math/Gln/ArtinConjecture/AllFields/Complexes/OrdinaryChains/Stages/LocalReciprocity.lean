import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.Places
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.LocalSymbol
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.BoundedCharacters
import Gln.ArtinConjecture.AllFields.Monodromy.FiniteGeneration
noncomputable section
open scoped Classical
open ArtinSoluble NumberField Function Filter
open ArtinSoluble.C.Zeta (pl grp place_eq_iff_exists_smul)
open ArtinSoluble.C.Zeta.ArtinReciprocity (pt D_eq)
namespace ArtinAllFields
open Cx.Lc (evU)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {A : Type} [CommGroup A] (S T : F.Lev)
namespace StageFunctoriality
open Fld
variable {u : ℕ → QPlace} {x y : F.IdeleSequence} {s t : ℕ → GQ}

theorem mem_loc (h : ∀ᶠ m in NatHyperfilter, s m ∈ (u m).D ⊓ grp (F.field m)) : ofSeq p s ∈ (Place.ofSeq p u).D ⊓ F.G :=
  ⟨Z.ofSeq_mem_D (h.mono fun _ h => h.1), (F.ofSeq_mem s).2 (h.mono fun _ h => h.2)⟩

theorem exists_chr [Finite A] [TopologicalSpace A] [DiscreteTopology A] (f : S.H →* A) (c : Continuous f) (u : ℕ → QPlace) :
    ∃ χ : ∀ m, (Cx.Af (F.StageField m))ˣ →ₜ* A, ∀ (x : F.IdeleSequence) (s : ℕ → GQ), (∀ᶠ m in NatHyperfilter, Sym (u m) (x m) (s m)) →
      ∀ᶠ m in NatHyperfilter, χ m (x m) = f (S.loc (.ofSeq p u) (ofSeq p s)) := by
  obtain ⟨g, l, e⟩ := exists_extend (f.comp (S.locHom (.ofSeq p u)).toMonoidHom) (c.comp S.continuous_loc)
  obtain ⟨φ, l, k⟩ := Z.exists_locallyConstant_seq (L := F.K) (l.comp_continuous continuous_subtype_val)
  have k (s : ℕ → GQ) (h : ∀ᶠ m in NatHyperfilter, s m ∈ (u m).D ⊓ grp (F.field m)) : ∀ᶠ m in NatHyperfilter, φ m (s m) = f (S.loc (.ofSeq p u) (ofSeq p s)) :=
    (k s (mem_loc h).2).mono fun m k => k.trans (e ⟨_, mem_loc h⟩)
  have : ∀ᶠ m in NatHyperfilter, ∀ a ∈ (u m).D ⊓ grp (F.field m), ∀ b ∈ (u m).D ⊓ grp (F.field m), φ m (a * b) = φ m a * φ m b := Z.los_eventually_forall fun a ha => Z.los_eventually_forall fun b hb => by
    filter_upwards [k a ha, k b hb, k (a * b) ((ha.and hb).mono fun _ h => mul_mem h.1 h.2)] with m h₁ h₂ h₃
    rw [h₁, h₂, ← map_mul, ← S.loc_mul (mem_loc ha) (mem_loc hb), ← map_mul]; exact h₃
  obtain ⟨χ, e⟩ := skolem.1 (this.mono fun m h => toIdele (l m) h)
  exact ⟨χ, fun x s h => by filter_upwards [e, h, k s (h.mono fun _ h => h.mem)] with m e h k using (e _ _ h).trans k⟩

theorem loc_eq (a : ∀ᶠ m in NatHyperfilter, Sym (u m) (x m) (s m)) (b : ∀ᶠ m in NatHyperfilter, Sym (u m) (x m) (t m)) :
    S.loc (.ofSeq p u) (ofSeq p s) = S.loc (.ofSeq p u) (ofSeq p t) := inv_mul_eq_one.1 <| IsFiniteZpModule.eq_one fun U => by
  obtain ⟨χ, h⟩ := exists_chr S (QuotientGroup.mk' U.toSubgroup) QuotientGroup.continuous_mk u
  obtain ⟨m, a, b⟩ := ((h x s a).and (h x t b)).exists
  exact QuotientGroup.eq.1 (a.symm.trans b)

theorem symbol_mem (u : ℕ → QPlace) (x : F.IdeleSequence) : (ofSeq p fun m => F.symbol m (u m) (x m)) ∈ (Place.ofSeq p u).D ⊓ F.G :=
  mem_loc (.of_forall fun _ => (sym_symbol _ _).mem)

def recAt (v : F.Prime) : F.IdeleSequence →* S.H := .mk' (fun x => S.loc (.ofSeq p v.seq) (ofSeq p fun m => F.symbol m (v.seq m) (x m))) fun x y => by
  rw [← S.loc_mul (symbol_mem _ x) (symbol_mem _ y), ← map_mul]
  exact loc_eq S (x := x * y) (.of_forall fun _ => sym_symbol _ _) (.of_forall fun _ => (sym_symbol _ _).mul (sym_symbol _ _))

theorem localArtinSymbol_eq_prod (x) : S.localArtinSymbol x = ∏ v ∈ S.primes, recAt S v x :=
  Classical.epsilon_spec (p := fun r : F.IdeleSequence →* S.H => ∀ x, r x = ∏ v ∈ S.primes, recAt S v x) ⟨∏ v ∈ S.primes, recAt S v, by simp⟩ x

theorem seq_mem {v : F.Prime} : Place.ofSeq p v.seq ∈ S ↔ v ∈ S.primes := by rw [← S.prime_mem_primes, prime_seq]

theorem recAt_of_not_mem {v} (h : v ∉ S.primes) (x) : recAt S v x = 1 := S.loc_of_not_mem (mt (seq_mem S).1 h)

theorem recAt_eq (h : ∀ᶠ m in NatHyperfilter, Sym (u m) (x m) (s m)) : recAt S (F.prime (.ofSeq p u)) x = S.loc (.ofSeq p u) (ofSeq p s) := by
  have e := (prime_ofSeq (F.prime (.ofSeq p u)) u).1 rfl
  generalize F.prime _ = v at e
  obtain ⟨g, k⟩ := (e.mono fun m e => (place_eq_iff_exists_smul (F.field m)).1 e).choice
  rw [← S.loc_smul ((F.ofSeq_mem g).2 (k.mono fun _ h => h.1)), Place.ofSeq_smul, Place.ofSeq_congr (k.mono fun _ h => h.2), ← map_inv, ← map_mul, ← map_mul]
  refine loc_eq S (x := x) (.of_forall fun _ => sym_symbol _ _) ?_
  filter_upwards [h, e, k] with m h e k
  rw [← k.2]; exact h.conj k.1 (by rw [k.2]; exact e.symm)

theorem recAt_part (v) (V : ∀ m, Set (Cx.Pl (F.StageField m))) (x : F.IdeleSequence) :
    recAt S v (fun m => Cx.part (V m) (x m)) = if ∀ᶠ m in NatHyperfilter, v.st m ∈ V m then recAt S v x else 1 := by
  split_ifs with h
  · exact loc_eq S (.of_forall fun _ => sym_symbol _ _) (h.mono fun m h => (sym_symbol _ _).congr (by rw [Cx.Lc.evalUnits_part]; exact (if_pos h).symm))
  · refine .trans ?_ (recAt S v).map_one
    exact loc_eq S (.of_forall fun _ => sym_symbol _ _) ((Ultrafilter.eventually_not.2 h).mono fun m h =>
      (sym_symbol _ _).congr (by rw [Cx.Lc.evalUnits_part]; exact (if_neg h).symm))

theorem localArtinSymbol_part_singleton {v} {w : ∀ m, Cx.Pl (F.StageField m)} (e : ∀ᶠ m in NatHyperfilter, Prime.st v m = w m) (x : F.IdeleSequence) : S.localArtinSymbol (fun m => Cx.part {w m} (x m)) = recAt S v x := by
  rw [localArtinSymbol_eq_prod, Finset.prod_eq_single v _ (recAt_of_not_mem S · _), recAt_part]
  exacts [if_pos e, fun u _ n => (recAt_part ..).trans (if_neg fun h => n ((existsUnique_prime w).unique h e))]

theorem proj_recAt {u : S.primes} {v} (n : u.1 ≠ v) (x) : S.proj u (recAt S v x) = 1 := S.proj_incl_of_ne (by rwa [prime_seq]) _

theorem proj_localArtinSymbol (v x) : S.proj v (S.localArtinSymbol x) = S.proj v (recAt S v x) := by
  rw [localArtinSymbol_eq_prod, map_prod]; exact Finset.prod_eq_single_of_mem v.1 v.2 fun u _ n => proj_recAt S n.symm x

theorem localArtinSymbol_congr (h : ∀ᶠ m in NatHyperfilter, x m = y m) : S.localArtinSymbol x = S.localArtinSymbol y := by
  rw [localArtinSymbol_eq_prod, localArtinSymbol_eq_prod]; exact Finset.prod_congr rfl fun v _ => congrArg (S.loc _) (ofSeq_congr (h.mono fun m h => by rw [h]))

theorem localArtinSymbol_part_stage (x : F.IdeleSequence) : S.localArtinSymbol (fun m => Cx.part (S.st m) (x m)) = S.localArtinSymbol x := by
  rw [localArtinSymbol_eq_prod, localArtinSymbol_eq_prod]; exact Finset.prod_congr rfl fun v h => (recAt_part ..).trans (if_pos (.of_forall fun _ => .inl ⟨v, h, rfl⟩))

theorem _root_.ArtinAllFields.Fld.Lev.isChrH {f : S.H →* A} (h : IsLocallyConstant f) : S.IsChrH f (S.stageCharacter f) := by
  let U : OpenSubgroup S.H := ⟨f.ker, h.isOpen_fiber 1⟩
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have := QuotientGroup.discreteTopology (N := U.toSubgroup) U.isOpen
  choose χ k using fun v : F.Prime => exists_chr S (QuotientGroup.mk' U.toSubgroup) QuotientGroup.continuous_mk v.seq
  let ψ (m) := ∏ v ∈ S.primes, (χ v m).toMonoidHom
  have e (m) : ψ m = fun x => ∏ v ∈ S.primes, χ v m x := by ext; simp [ψ]
  refine Classical.epsilon_spec (p := S.IsChrH f) ⟨fun m => (QuotientGroup.kerLift f).comp ((ψ m).comp (Cx.part (S.st m))), fun m => ?_, by simp [Cx.part_part], fun x => ?_⟩
  · exact (IsLocallyConstant.of_discrete (X := S.H ⧸ U.toSubgroup) (QuotientGroup.kerLift f)).comp_continuous (f := ψ m ∘ Cx.part (S.st m)) (by rw [e]; fun_prop)
  filter_upwards [S.primes.eventually_all.2 fun v _ => k v (fun m => Cx.part (S.st m) (x m)) _ (.of_forall fun _ => sym_symbol _ _)] with m k
  rw [← localArtinSymbol_part_stage, localArtinSymbol_eq_prod]
  exact congrArg (QuotientGroup.kerLift f) ((congrFun (e m) _).trans ((Finset.prod_congr rfl k).trans (map_prod ..).symm))

theorem isClosed_image {H : Type} [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {X : ℕ → Type} (r : (∀ m, X m) → H) (P : ∀ m, X m → Prop)
    (h : ∀ U : OpenSubgroup H, ∃ χ : ∀ m, X m → H ⧸ U.toSubgroup, ∀ x, ∀ᶠ m in NatHyperfilter, χ m (x m) = r x) : IsClosed (r '' {x | ∀ m, P m (x m)}) := by
  refine isClosed_of_closure_subset fun a ha => ?_
  let U (j : ℕ) : OpenSubgroup H := ⟨_, IsFiniteZpModule.isOpen_range_pow H j⟩
  have d (j) := QuotientGroup.discreteTopology (N := (U j).toSubgroup) (U j).isOpen
  choose χ h using fun j => h (U j)
  have k (n) : ∃ x : ∀ m, X m, (∀ m, P m (x m)) ∧ ∀ᶠ m in NatHyperfilter, ∀ j ≤ n, χ j m (x m) = a := by
    obtain ⟨_, k, x, hx, rfl⟩ := mem_closure_iff_nhds.1 ha _ ((Set.finite_Iic n).eventually_all.2 fun j _ =>
      ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk (N := (U j).toSubgroup))).eventually_eq a)
    exact ⟨x, hx, (Set.finite_Iic n).eventually_all.2 fun j l => (h j x).mono fun m e => e.trans (k j l)⟩
  choose x hx k using k
  let Q (m n) := ∀ j ≤ n, χ j m (x n m) = a
  let y (m) := x (Nat.findGreatest (Q m) m) m
  refine ⟨y, fun m => hx _ m, inv_mul_eq_one.1 <| IsFiniteZpModule.eq_one fun V => ?_⟩
  obtain ⟨j, l⟩ := IsFiniteZpModule.exists_pow_mem V
  obtain ⟨m, e, k, (le : j ≤ m)⟩ := ((h j y).and ((k j).and (Nat.hyperfilter_le_atTop (eventually_ge_atTop j)))).exists
  obtain ⟨b, e⟩ := QuotientGroup.eq.1 (e.symm.trans (Nat.findGreatest_spec (P := Q m) le k j (Nat.le_findGreatest le k)))
  exact e ▸ l b

theorem limSub_inf {U : ℕ → Subgroup GQ} : limSub p U ⊓ F.G ≤ limSub p fun m => U m ⊓ grp (F.field m) := fun a h =>
  closure_mono (by rintro _ ⟨⟨s, a, rfl⟩, b⟩; exact ⟨s, Eventually.and a ((F.ofSeq_mem s).1 b), rfl⟩) (F.K.isOpen.closure_inter h)

theorem loc_mem {U : ℕ → Subgroup GQ} (P : ∀ m, (Cx.Af (F.StageField m))ˣ → Prop) (h : ∀ m, ∀ g ∈ U m, ∃ x, P m x ∧ Sym (u m) x g) {a} (k : a ∈ limSub p U) :
    S.loc (.ofSeq p u) a ∈ recAt S (F.prime (.ofSeq p u)) '' {x | ∀ m, P m (x m)} := by
  have c (v) := isClosed_image (recAt S v) P fun U => ⟨fun m x => S.stageCharacter (QuotientGroup.mk' _) m (Cx.part {v.st m} x), fun x => by
    rw [← localArtinSymbol_part_singleton S (.of_forall fun _ => rfl)]
    exact (S.isChrH (f := QuotientGroup.mk' U.toSubgroup) ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk)).lim _⟩
  have ct : ContinuousOn (S.loc (.ofSeq p u)) ((Place.ofSeq p u).D ⊓ F.G : Subgroup _) := continuousOn_iff_continuous_restrict.2 S.continuous_loc
  refine (limSub_subset (ct.preimage_isClosed_of_isClosed ((Place.isClosed_D _).inter F.K.isClosed) (c _)) (fun s hs => ?_) k).2
  choose x a b using fun m => h m _ (hs m)
  exact ⟨mem_loc (.of_forall fun m => (b m).mem), x, a, recAt_eq S (.of_forall b)⟩

theorem exists_seq (w : Place p) : ∃ u, ∃ g ∈ F.G, g • Place.ofSeq p u = w := ⟨_, F.prime_eq_iff.1 (prime_seq _).symm⟩

theorem isFrob_seq (h : ∀ᶠ m in NatHyperfilter, Z.IsFrob (grp (F.field m)) (u m) (s m)) : (Place.ofSeq p u).IsFrob F.G (ofSeq p s) := by
  have k (m) : ∃ φ, (u m).IsFrob φ ∧ (Z.IsFrob (grp (F.field m)) (u m) (s m) → (φ ^ Z.resDeg (grp (F.field m)) (u m))⁻¹ * s m ∈ (u m).I) := by
    by_cases h : Z.IsFrob (grp (F.field m)) (u m) (s m)
    exacts [h.2.imp fun _ k => ⟨k.1, fun _ => k.2⟩, (u m).exists_isFrob.imp fun _ k => ⟨k, h.elim⟩]
  choose φ a b using k
  refine ⟨(F.ofSeq_mem s).2 (h.mono fun _ h => h.1), _, Place.isFrobQ_ofSeq a, ?_⟩
  rw [← map_pow, ← map_inv, ← map_mul]
  exact Z.ofSeq_mem_I ((h.and ((fieldSeq F).resDeg u)).mono fun m h => by have := b m h.1; rwa [h.2] at this)

end StageFunctoriality
namespace Fld.Lev
open StageFunctoriality

theorem localArtinSymbol_single (u : ℕ → QPlace) (x : F.IdeleSequence) :
    S.localArtinSymbol (fun m => Cx.part {F.under m (u m)} (x m)) = S.loc (.ofSeq p u) (ofSeq p fun m => F.symbol m (u m) (x m)) :=
  (localArtinSymbol_part_singleton S (((prime_ofSeq _ u).1 rfl).mono fun _ => .symm) x).trans (recAt_eq S (.of_forall fun _ => sym_symbol _ _))

theorem localArtinSymbol_surjective : Surjective S.localArtinSymbol := fun h => by
  obtain ⟨a, k, rfl⟩ := S.exists_prod_loc h
  suffices ∀ w : Place p, ∀ a ∈ w.D ⊓ F.G, S.loc w a ∈ S.localArtinSymbol.range from S.localArtinSymbol.range.prod_mem fun v _ => this _ _ (k v)
  intro w a ha
  obtain ⟨u, g, hg, rfl⟩ := exists_seq (F := F) w
  obtain ⟨a, rfl⟩ := (MulAut.conj g).surjective a
  have : a ∈ limSub p fun m => (pt (F.field m) (u m)).W := by
    refine limSub_subset (isClosed_limSub _) (fun s hs => mem_of_forall_galoisSeq (isClosed_limSub _) fun M => ?_)
      (limSub_inf ⟨(Place.D_ofSeq u).le (Place.conj_mem_D_smul.1 ha.1), (Place.Aux.conj_iff hg a).1 ha.2⟩)
    choose N fd e using fun m => GQ.exists_field (M.isOpen m)
    choose t a b using fun m => WeilDeligneTheory.weil.dense (pt (F.field m) (u m)) (N m) (fd m) _ ((D_eq _ _).le (hs m))
    refine ⟨_, ofSeq_mem_limSub (.of_forall a), ?_⟩
    simpa using inv_mem ((M.ofSeq_mem_field (t⁻¹ * s)).2 (.of_forall fun m => (e m).le (b m)))
  obtain ⟨x, -, e⟩ := loc_mem S (u := u) (fun _ _ => True) (fun m g h => by simpa using exists_sym h) this
  exact ⟨_, (localArtinSymbol_part_singleton S (.of_forall fun _ => rfl) x).trans (e.trans (S.loc_smul hg).symm)⟩

theorem localArtinSymbol_part (V : ∀ m, Set (Cx.Pl (F.StageField m))) (x : F.IdeleSequence) :
    S.localArtinSymbol (fun m => Cx.part (V m) (x m)) = S.part {v | ∀ᶠ m in NatHyperfilter, v.1.st m ∈ V m} (S.localArtinSymbol x) := S.ext_proj fun v => by
  rw [proj_part, proj_localArtinSymbol, proj_localArtinSymbol, recAt_part, apply_ite (S.proj v), map_one]; exact if_congr .rfl rfl rfl

theorem map_localArtinSymbol_eq_part (x : F.IdeleSequence) : S.mapH T le_rfl (S.localArtinSymbol x) = T.localArtinSymbol fun m => Cx.part (S.st m) (x m) := by
  have k (v : F.Prime) := (eventually_congr (S.mem_st v)).trans eventually_const
  simp only [localArtinSymbol_eq_prod, map_prod, recAt_part, k]
  rw [Finset.prod_ite_mem, Finset.prod_subset Finset.inter_subset_right fun v a b => recAt_of_not_mem T (by simpa [a] using b) x]
  exact Finset.prod_congr rfl fun v h => S.levelNormHom_loc T le_rfl ((seq_mem S).2 h) (symbol_mem _ x).2

theorem exists_pow_eq_localArtinSymbol_iff (j : ℕ) (x : F.IdeleSequence) : (∃ h, h ^ p ^ j = S.localArtinSymbol x) ↔ ∀ᶠ m in NatHyperfilter, ∃ y, y ^ p ^ j = Cx.part (S.st m) (x m) := by
  refine ⟨fun ⟨h, e⟩ => ?_, fun h => ?_⟩; swap
  · obtain ⟨y, h⟩ := skolem.1 h
    exact ⟨S.localArtinSymbol y, by rw [← map_pow, ← localArtinSymbol_part_stage S x]; exact localArtinSymbol_congr S h⟩
  obtain ⟨y, rfl⟩ := S.localArtinSymbol_surjective h
  obtain ⟨x, rfl⟩ := mul_left_surjective (y ^ p ^ j) x
  have e : S.localArtinSymbol x = 1 := by simpa using e
  have k (v) (h : v ∈ S.primes) : ∀ᶠ m in NatHyperfilter, ∃ b, b ^ p ^ j = evU (v.st m) (x m) := by_contra fun n => by
    have e : recAt S v x = 1 := by rw [← localArtinSymbol_part_singleton S (.of_forall fun _ => rfl), localArtinSymbol_part, e, map_one]
    obtain ⟨f, k⟩ := ((Ultrafilter.eventually_not.2 n).mono fun m => (sym_symbol (v.seq m) (x m)).sep (p ^ j)).choice
    obtain ⟨m, a, b⟩ := (k.and (eq_one_of_cl (j := j) (fieldSeq F) (fun a => Subtype.ext a.2) (k.mono fun _ h => h.1)
      (mem_aeSub.2 (.of_forall fun m => (sym_symbol (v.seq m) (x m)).mem)) ((S.loc_eq_one_iff ((seq_mem S).2 h)).1 e))).exists
    exact a.2 b
  filter_upwards [S.primes.eventually_all.2 k, S.bijOn_st] with m k b
  suffices ∃ z, z ^ p ^ j = Cx.part (S.st m) (x m) from let ⟨z, e⟩ := this; ⟨Cx.part (S.st m) (y m) * z, by simp [mul_pow, e]⟩
  have k (u) (h : u ∈ S.st m) : ∃ z, evU u z ^ p ^ j = evU u (x m) := by
    obtain ⟨v, hv, rfl⟩ := b.surjOn h
    exact (evalUnits_surjective _).exists.1 (k v hv)
  choose! z k using k
  exact ⟨∏ u ∈ (S.isLev_st m).finite.toFinset, Cx.part {u} (z u), Cx.Lc.idele_ext fun u => by simp +contextual [k]⟩

theorem image_inertia (w : Place p) : S.loc w '' (w.I ⊓ F.G : Subgroup _) =
    (fun x : F.IdeleSequence => S.localArtinSymbol fun m => Cx.part {(F.prime w).st m} (x m)) '' {x | ∀ m, Cx.IsSUnit ∅ (x m)} := by
  simp only [localArtinSymbol_part_singleton S (v := F.prime w) (.of_forall fun _ => rfl)]
  obtain ⟨u, g, hg, rfl⟩ := exists_seq (F := F) w
  rw [F.prime_smul hg]
  apply Set.Subset.antisymm <;> rintro _ ⟨a, ha, rfl⟩
  · obtain ⟨a, rfl⟩ := (MulAut.conj g).surjective a
    rw [MulAut.conj_apply, S.loc_smul hg]
    refine loc_mem S (fun _ => Cx.IsSUnit ∅) (fun m i h => ?_) (limSub_inf ⟨(Place.I_ofSeq u).le (Place.conj_mem_I_smul.1 ha.1), (Place.Aux.conj_iff hg a).1 ha.2⟩)
    obtain ⟨x, k⟩ := exists_sym ((WeilDeligneTheory.weil.le (pt (F.field m) (u m))).1 h)
    exact ⟨Cx.part {F.under m (u m)} x, fun v _ => by simp +contextual [Cx.Lc.valuation_part, k.inertia.1 h], k.congr (by simp)⟩
  · exact ⟨_, ⟨Place.conj_mem_I_smul.2 (Z.ofSeq_mem_I (.of_forall fun m => ((sym_symbol (u m) (a m)).inertia.2 (ha m _ id)).1)),
      (Place.Aux.conj_iff hg _).2 (symbol_mem u a).2⟩, (S.loc_smul hg).trans (recAt_eq S (.of_forall fun _ => sym_symbol _ _)).symm⟩

theorem exists_frobenius_localArtinSymbol_uniformiser (w : Place p) : ∃ φ, w.IsFrob F.G φ ∧ S.loc w φ = S.localArtinSymbol fun m => Cx.unif ((F.prime w).st m) := by
  obtain ⟨g, hg, e⟩ := F.prime_eq_iff.1 (prime_seq (F.prime w)).symm
  generalize F.prime w = v at e
  subst e
  refine ⟨_, (isFrob_seq (.of_forall fun m => C.Zeta.ArtinReciprocity.isFrob (((sym_symbol (v.seq m) (Cx.unif (v.st m))).deg _).2
    ((Cx.Lc.valuation_unif _ _).trans (if_pos rfl))))).smul hg, (S.loc_smul hg).trans ?_⟩
  refine (localArtinSymbol_part_singleton S (v := v) (.of_forall fun _ => rfl) fun m => Cx.unif (v.st m)).symm.trans ?_
  simp only [Cx.unif, Cx.part_part, Set.inter_self]

end ArtinAllFields.Fld.Lev
