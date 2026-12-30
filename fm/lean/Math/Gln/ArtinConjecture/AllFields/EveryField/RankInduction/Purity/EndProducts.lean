import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Cancellation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.SummandLevel
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaCharacterProduct
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {r : Bool}
namespace TowerConstituents
open ZetaOperatorFamily

theorem descend {R L V : Type} [CommRing R] (M : GeometricPointModule R L) [AddCommGroup V] [Module M.k V] {ρ : L → Module.End M.k V} {d d'} {c : L → ℕ} (s : M.Simple) (c0 : ∀ l, c l ≠ 0)
    (can : ∀ l, subst d' M.g (subst d M.g ρ) l = c l • ρ l) {N : Submodule M.k V} {π : V →ₗ[M.k] M.V} (top : N.map π = ⊤)
    (h : ∀ l, ∀ x ∈ N, subst d M.g ρ l x ∈ N ∧ π (subst d M.g ρ l x) = M.ρ l (π x)) :
    ∃ σ, (M.on M.g σ).Simple ∧ M.ρ = subst d M.g σ ∧ ∀ l, ∀ x ∈ N, ρ l x ∈ N ∧ π (ρ l x) = σ l (π x) := by
  have su (d) {ρ : L → Module.End M.k V} {σ : L → Module.End M.k M.V} (h : ∀ l, ∀ x ∈ N, ρ l x ∈ N ∧ π (ρ l x) = σ l (π x)) (l x) (m : x ∈ N) :
      subst d M.g ρ l x ∈ N ∧ π (subst d M.g ρ l x) = subst d M.g σ l (π x) := by
    simp only [subst, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, (h _ x m).2, and_true]
    exact sum_mem fun l _ => N.smul_mem _ (h l x m).1
  obtain ⟨σ, k⟩ : ∃ σ : L → Module.End M.k M.V, ∀ l, ∀ x ∈ N, ρ l x ∈ N ∧ π (ρ l x) = σ l (π x) := ⟨fun l => (c l : M.k)⁻¹ • subst d' M.g M.ρ l, fun l x m => by
    have := su d' h l x m
    have ne : (c l : M.k) ≠ 0 := Nat.cast_ne_zero.2 (c0 l)
    rwa [can, ← Nat.cast_smul_eq_nsmul M.k, LinearMap.smul_apply, N.smul_mem_iff ne, map_smul, ← eq_inv_smul_iff₀ ne] at this⟩
  have e : M.ρ = subst d M.g σ := funext fun l => LinearMap.ext fun v => by
    obtain ⟨x, m, rfl⟩ := top.ge (Submodule.mem_top (x := v))
    exact (h l x m).2.symm.trans (su d k l x m).2
  refine ⟨σ, top_unique (Eq.trans_le s.symm (Algebra.adjoin_le (Set.range_subset_iff.2 fun l => ?_))), e, k⟩
  rw [e]; exact Subalgebra.sum_mem _ fun l _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self l)) _

theorem sub_trans {k L V V' : Type} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] {Y : ArtinAllFields.OperatorCalculus.Cx k} {op} {ρ : L → Module.End k V}
    {σ : L → Module.End k V'} {N : Submodule k V} {π : V →ₗ[k] V'} (s : Sub Y op ρ) (top : N.map π = ⊤) (h : ∀ l, ∀ x ∈ N, ρ l x ∈ N ∧ π (ρ l x) = σ l (π x)) : Sub Y op σ := by
  obtain ⟨j, N', π', t, s⟩ := s
  refine ⟨j, N' ⊓ N.comap π', π ∘ₗ π', by rwa [Submodule.map_comp, ← Submodule.map_inf_eq_map_inf_comap, t, top_inf_eq], fun l x m => ?_⟩
  simpa only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.comp_apply, s l x m.1, true_and] using h l _ m.2

variable {k k' : Type} [Field k] [Field k'] {g : C.𝕋₃ (OO W) D.K →+* k}

theorem IsFractionSpecialization.unique {U : Type} [CommRing U] {f : U →+* k} {f' : U →+* k'} (l : RingHom.ker f ≤ RingHom.ker f') {x y z} : IsFractionSpecialization f f' x y → IsFractionSpecialization f f' x z → y = z := by
  rintro ⟨a, c, n, -, e, e'⟩ ⟨b, d, m, -, h, h'⟩
  have := @l (d * a - c * b)
  simp only [RingHom.sub_mem_ker_iff, map_mul, ← e, ← e', ← h, ← h'] at this
  exact mul_left_cancel₀ (mul_ne_zero n m) (by linear_combination this (by ring))

theorem times_map {a a' c : (𝔷.zetaAlphabet r S).L → k} (h : Times u g a a' c) (ψ : k →+* k') : Times u (ψ.comp g) (ψ ∘ a) (ψ ∘ a') (ψ ∘ c) := by
  obtain ⟨B, _, _, g₀, φ, f, _, su, inj, rfl, e, h⟩ := h
  refine ⟨B, _, ‹_›, g₀, ψ.comp φ, f, ‹_›, su, ψ.injective.comp inj, rfl, e, fun κ T => ?_⟩
  obtain ⟨m, x, x', μ, μ', h⟩ := h κ T
  refine ⟨m, ψ ∘ x, ψ ∘ x', μ, μ', h.imp ?_ (.imp ?_ ?_)⟩ <;>
    exact fun h U g j o => (congrArg ψ (h U g j o)).trans (by simp only [map_sum, ψ.map_mul, Function.comp, RingHom.comp_apply])

theorem fixed_le_ker_first_summand (dp : S.IsDeep) (h : C.prod ⊥ ⊥ ≤ RingHom.ker g) (l : fixed (OO W) n (C.c + b) S ≤ RingHom.ker (g.comp (C.in₀ _ _).toRingHom)) :
    fixed (OO W) C.k b S ≤ RingHom.ker (g.comp (C.in₁ _ _).toRingHom) := by
  simp only [fixed, sup_le_iff, Ideal.span_singleton_le_iff_mem] at l ⊢
  refine ⟨⟨(rel₀_summands dp h l.1.1).1, Ideal.span_le.2 ?_⟩, ((RingHom.sub_mem_ker_iff g).1 (h (Ideal.mem_sup_right (Ideal.subset_span .w)))).symm.trans l.2⟩
  rintro _ ⟨v, x, i, j, a, c, rfl⟩
  exact (RingHom.sub_mem_ker_iff _).2 (((RingHom.sub_mem_ker_iff g).1 (h (Ideal.mem_sup_right (Ideal.subset_span (.δ v x i))))).symm.trans
    (((RingHom.sub_mem_ker_iff _).1 (l.1.2 (Ideal.subset_span ⟨v, x, sh C.c i, j, by rwa [FlaggedLoci.sh_val i (cut_le C).1, wt_shift], c, rfl⟩))).trans
      (congrArg g (((C.in₀ _ _).commutes _).trans ((C.in₁ _ _).commutes _).symm))))

theorem std_zero (Z) : ({ zero := Z } : Cond D.K).Std n (n + 1) := ⟨std.wt, fun _ h => h.elim⟩

theorem val_one (e : n = 0) (r : Ready 𝔱 A 𝔶 S) (𝔞 : LevelAlphabet 𝔱 S) {s : _ →+* k} (F : Fine S 𝔶 s) :
    ∃ val, (𝔱.fr n S).Has ((𝔱.fr n S).ord 𝔱.𝔫) (s.comp (data (OO W) D.K n).toRingHom) val ∧ val ∘ 𝔞.op n = 𝔞.val 𝔶 s := by
  subst e
  obtain ⟨K, _, _, σ, hσ⟩ := exists_gen r
  obtain ⟨v₀, h, -⟩ := has_one 𝔱 (deep r) r.large (g := (Ideal.Quotient.mk (Cond.locus {} 𝔶 S)).comp (data (OO W) D.K 0).toRingHom)
    fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 ((nice r).ge m)
  obtain ⟨v, -, has, -, -, th⟩ := exists_theta 𝔞 r σ hσ
  have m {k : Type} [Field k] (s : _ →+* k) (l : Cond.locus {} 𝔶 S ≤ RingHom.ker s) := h.map (Ideal.Quotient.lift _ s l)
  simp only [← RingHom.comp_assoc, Ideal.Quotient.lift_comp_mk] at m
  obtain rfl := (has_one 𝔱 (deep r) r.large (g := σ.comp (data (OO W) D.K 0).toRingHom) fun _ z => hσ.ge ((nice r).ge z)).unique has (m σ hσ.ge)
  refine ⟨_, m s F.1, funext fun l => ?_⟩
  obtain ⟨a, e⟩ := Ideal.Quotient.mk_surjective (v₀ (𝔞.op 0 l))
  have := F.spec r (th (𝔞.op 0 l) a 1 (by rw [map_one, one_mul, Function.comp, ← e]; rfl))
  rw [map_one, one_mul] at this
  rw [this, Function.comp, Function.comp, ← e]; rfl

theorem nice_summand {c m I J} (l : c + m ≤ n) (N : Nice I 𝔭 𝔶) (g : J ≤ summand I c m) : Nice J (summand 𝔭 c m) (summand 𝔶 c m) := by
  have e (v g i) : subMap (OO W) D.K n c m ((uS _ _ m).δ v g i) = (uS _ _ n).δ v g (sh c i) := congrArg (·.δ v g i) (map_subMap (O := OO W) (D := D) l)
  refine ⟨N.prime.comap _, g.trans (Ideal.comap_mono N.ge), Ideal.comap_mono N.le, fun v i j ne => (N.avoids v (i := sh c i) (j := sh c j) ?_).imp fun g h => ?_⟩
  · rw [Ne, Fin.ext_iff, FlaggedLoci.sh_val _ l, FlaggedLoci.sh_val _ l]; omega
  · simpa only [Ideal.mem_comap, map_sub, map_mul, e, epow, AlgHom.commutes] using h

variable {d : (𝔷.zetaAlphabet true S).L → (𝔷.zetaAlphabet true S).L →₀ C.𝕋₃ (OO W) D.K} (e : C.k' = 0)
include e
set_option maxHeartbeats 600000

theorem onEnd (dp : S.IsDeep) (hS : S.Large) (bd : IsBd u C b d) (can : (𝔷.zetaAlphabet true S).Cancels C d b) {s o M} {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {f} (hf : HasFace u C b s)
    (ho : Test.of o = .ord ∨ b + 2 * D.b ≤ C.k) (oc : (𝔷.zetaAlphabet true S).Occurs o (C.c + b) M) (on : ν.OnFace (C.c + b) (𝔷.zetaAlphabet true S) C (.of o) s M f) :
    (𝔷.zetaAlphabet true S).OnEnd C d o b M := by
  obtain ⟨g, eg, k, -, ⟨j, oB⟩, H⟩ := hf true ν _ M f ho on oc.1 (le_trans (by cases o; exacts [le_rfl, sup_le_sup_right le_sup_left _]) oc.2)
  have pr (J) (h : J ≤ RingHom.ker (g.comp (C.in₂ _ _).toRingHom)) : C.prod ⊥ J ≤ RingHom.ker g :=
    sup_le (sup_le (Ideal.map_le_iff_le_comap.2 bot_le) (Ideal.map_le_iff_le_comap.2 h)) (le_sup_right.trans k)
  have fx := oc.2
  rw [← eg] at fx
  have r0 := (le_sup_of_le_left le_sup_left).trans fx
  have one {m} (e : m = 0) {g : _ →+* M.k} (k : Test.ideal W m 0 S .ord ≤ RingHom.ker g) (h : (𝔱.fr m S).Occurs ((𝔱.fr m S).ord 𝔱.𝔫) g j) :
      hecke (Cond.all (OO W) m {} S) ≤ RingHom.ker g ∧ ∃ val, (𝔱.fr m S).Has ((𝔱.fr m S).ord 𝔱.𝔫) g val ∧ (𝔷.zetaAlphabet true S).Only g (val ∘ (𝔷.zetaAlphabet true S).op m) := by
    subst e
    have := rank_one dp hS k h
    exact ⟨this.1, (has_one 𝔱 dp hS this.1).exists.imp fun _ h => ⟨h, this.2 _ _ h⟩⟩
  obtain ⟨kB, val, has, onl⟩ := one e (sup_le (rel₀_summands dp (pr ⊥ bot_le) r0).2 
    ((Ideal.map_le_iff_le_comap (f := C.in₂ (OO W) D.K) (K := RingHom.ker g)).1 ((le_sup_of_le_left le_sup_right).trans k))) oB
  have en : ends₃ (OO W) C S ≤ RingHom.ker g := sup_le (pr _ kB) (Ideal.map_le_iff_le_comap.2 r0)
  obtain ⟨m, ρ₁, ρ, i, P, N, π, top, st⟩ := H _ onl
  rw [show (Test.of o).tower C.k b S 𝔱 = tower 𝔱 o C.k b S by cases o <;> rfl] at i
  have oc' : (𝔷.zetaAlphabet true S).Occurs o b ⟨M.k, Fin (m + 1) → M.k, g.comp (C.in₁ _ _).toRingHom, ρ₁⟩ := ⟨i.1, fixed_le_ker_first_summand dp (pr ⊥ bot_le) fx, i.2⟩
  obtain rfl : ρ = subst d g ρ₁ := funext fun l => Module.eval_apply_injective M.k (LinearMap.ext fun f =>
    congrFun ((P f).unique dp (bd o b ⟨M.k, _, g, ρ₁⟩ val (.inr rfl) en oc' has f)) l)
  obtain ⟨c, d', can⟩ := can
  obtain ⟨σ, si, eσ, h⟩ := descend (M.on g M.ρ) (c := (p ^ c ·)) oc.1 (fun _ => NeZero.ne _) (can o ⟨M.k, _, g, ρ₁⟩ en oc') top st
  refine ⟨g, σ, eg, en, ⟨si, oc'.2, sub_trans i.2 top ?_⟩, eσ⟩
  rintro (l | l)
  exacts [h l, fun x m => ⟨N.smul_mem _ m, π.map_smul _ _⟩]

theorem prod_eq (r : Ready 𝔱 A 𝔶 S) (r₁ : Ready 𝔱 A (summand 𝔶 C.c C.k) S) (r₂ : Ready 𝔱 A (summand 𝔶 C.c' C.k') S) (hu : IsUnits u C 𝔶 b) (bd : IsBd u C b d)
    (s₁ : Cond.locus {} (summand 𝔶 C.c C.k) S ≤ summand (Cond.locus { zero := {C.edge} } 𝔶 S) C.c C.k)
    (s₂ : Cond.locus {} (summand 𝔶 C.c' C.k') S ≤ summand (Cond.locus { zero := {C.edge} } 𝔶 S) C.c' C.k') (N : Nice (Cond.locus { zero := {C.edge} } 𝔶 S) 𝔮 𝔶) :
    (𝔷.zetaAlphabet true S).val 𝔶 (gen 𝔮) = (𝔷.zetaAlphabet true S).prodVal 𝔶 C d 𝔮 := by
  have a : Cond.At { zero := {C.edge} } 𝔶 := r.unob.at_of_std (std_zero _)
  have N₀ := r.unob.nice a
  have sl := sheet_le r a
  have ch := (r.unob.p_mem a).1
  have T := hu.prod true _ { N₀ with ge := le_rfl }
  generalize Cond.locus { zero := {C.edge} } 𝔶 S = x at *
  have := N.prime; have := N₀.prime
  have le := (ker_gen x).le.trans (N.ge.trans (ker_gen 𝔮).ge)
  obtain ⟨l₁, l₂, -⟩ := cut_le C
  suffices q : (𝔷.zetaAlphabet true S).val 𝔶 (gen x) = (𝔷.zetaAlphabet true S).prodVal 𝔶 C d x from funext fun l => by
    have := val_specialization_of_ker_le (s := gen x) (s' := gen 𝔮) r { N with ge := sl.trans N.ge } (.id _) (sl.trans (ker_gen _).ge) le (ker_gen _).le l
    rw [RingHom.comp_id, RingHom.comp_id, q] at this
    exact this.unique le (product_specialization (s := gen x) (s' := gen 𝔮) r₁ (nice_summand l₁ N s₁) (ker_gen _) (ker_gen _) s₁ N.ge l)
  have k := all_le_iff.1 N₀.ge
  obtain ⟨M, φ, eg, eρ, en, oc⟩ := exists_low (b := n + 1) (𝔷.zetaAlphabet true S) r₁ (nice_summand l₁ { N₀ with ge := le_rfl } s₁)
    (all_le_iff.2 ⟨k.1, Ideal.span_le.2 (by rintro _ ⟨v, g, i, h, a, -⟩; have := (FlaggedLoci.blk_wt.1 a).1.2.1; omega), k.2.2⟩) ch
  have ko : RingHom.ker ((gen x).comp (C.other (OO W) D.K).toRingHom) = summand x C.c' C.k' := by
    rw [summand, ← ker_comp]
    exact (congrArg _ (RingHom.ext fun z => (RingHom.sub_mem_ker_iff (gen x)).1 ((ker_gen x).ge (x.mem_of_dvd (C.other_sub z) (N₀.ge (Ideal.mem_sup_right (Cond.Eqn.mem .w)))))))
  obtain ⟨val, has, ev⟩ := val_one (k := FractionRing (_ ⧸ x)) e r₂ (𝔷.zetaAlphabet true S) (fine (s := (gen x).comp (C.other (OO W) D.K).toRingHom) (nice_summand l₂ { N₀ with ge := le_rfl } s₂) (s₂.trans ko.ge) ko.le)
  replace has := has.map φ
  rw [← (comp_in C _).2.2, ← RingHom.comp_assoc, ← eg] at has
  obtain ⟨f, hf⟩ := (Algebra.linearMap M.k (Module.End M.k M.V)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap M.k _).injective)
  replace hf (z) : f (algebraMap _ _ z) = z := LinearMap.congr_fun hf z
  have T' := bd true _ M _ (.inl rfl) en oc has f
  rw [eg, eρ] at T'
  simp only [Function.comp_def, subst_char φ, hf] at T'
  rw [← ev] at T
  exact φ.injective.comp_left ((times_map (k := FractionRing (_ ⧸ x)) T φ).unique (deep r) T')

end TowerConstituents
end ArtinAllFields.EF.RankInduction₂.Purity₃
