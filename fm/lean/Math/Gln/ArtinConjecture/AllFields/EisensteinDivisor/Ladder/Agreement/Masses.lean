import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TriplePole
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Axis
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local
import Gln.ArtinConjecture.AllFields.BaseChange.Artin.Unique
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FiniteSetAgreement
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R R' : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']
  {n : ℕ} {S T V : F.Lev} {Th : Theory E O} {𝔰 𝔱 : Ideal (S.𝔸 O (n + 1))} {θ Ξ : S.BoundedMeasures 𝔰} {γ : 𝔾 p → ℤ_[p]} {j : ℕ} {f : 𝔾 p → ℤ}
  {x : Pt O (S.Tor (n + 1)) R}
open BaseChange₃ (atChar expand others Adm DvdOver IsSystem quots)
variable {𝓝 𝓜 : Set (Ideal S.Λ)} {Z : F.Prime → Finset F.G}

variable (𝓝 Z θ Ξ x) in
def MassesSupportedOnKernelOn (d : R) : Prop := ∀ T γ V γ', IsCross S T γ Z V γ' → Adm S 𝓝 T → ∀ j, ¬ p ∣ j →
  ∀ f, IsTestFn T f → (∀ g : F.G, BaseChange₃.bar γ' g = 0 → f g = 0) → d ∣ mass T γ j f θ x - mass T γ j f Ξ x

theorem axis {γ'} (c : IsCross S T γ Z V γ') : Axis T γ := (axis_iff_of_le (axis_iff.1 c.axis).1 c.le'.le fun _ m _ => c.live m).2 c.axis

theorem MassesSupportedOnKernelOn.map {d} (h : MassesSupportedOnKernelOn θ Ξ x 𝓝 Z d) (hθ : Reduces θ) (hΞ : Reduces Ξ) {g : R →+* R'} (o : S.Over 𝔰 x) (o' : S.Over 𝔰 (x.map g)) (z : g d = 0) :
    MassesSupportedOnKernelOn θ Ξ (x.map g) 𝓝 Z 0 := fun T γ V γ' c a j k f t s => by
  rw [mass_map hθ a.1 o (axis c) t g o', mass_map hΞ a.1 o (axis c) t g o', ← map_sub, ← z]
  exact map_dvd g (h T γ V γ' c a j k f t s)

theorem red (h : Reduces θ) (le : S.DeepLE T) : BaseChange₃.Reduces θ 1 le.le := fun R _ y o k => by
  obtain ⟨c, h⟩ := h T le
  rw [sub_eq_zero.1 (((Ideal.map_eq_bot_iff_le_ker _).2 k).le (h y o)), pow_one]
  exact associated_unit_mul_left _ _ (c.isUnit.map y)

theorem adm (le : 𝓜 ⊆ 𝓝) (a : Adm S 𝓝 T) : Adm S 𝓜 T := ⟨a.1, fun _ m => a.2 _ (le m)⟩

variable [IsLocalRing R]

theorem assoc {a b : R} : a ∣ b → b ∣ a → Associated a b := by
  rintro ⟨c, rfl⟩ ⟨d, e⟩
  rcases isUnit_or_isUnit_one_sub_self (c * d) with u | u
  · exact associated_mul_unit_right _ _ (isUnit_of_mul_isUnit_left u)
  · obtain rfl : a = 0 := u.mul_left_eq_zero.1 (by linear_combination e)
    rw [zero_mul]

theorem associated_of_artinian [IsNoetherianRing R] {a b : R}
    (h : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C), Associated (q a) (q b)) : Associated a b := by
  apply assoc <;> refine Ideal.mem_span_singleton.1 (AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => ?_)
  exacts [(h C q).eq_zero_iff.1 (le (Ideal.subset_span rfl)), (h C q).eq_zero_iff.2 (le (Ideal.subset_span rfl))]

theorem exists_mul_mem_of_artinian [IsNoetherianRing R'] {𝔓 I : Ideal R'} [𝔓.IsPrime] {a : R'}
    (h : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (g : R' →+* C), (∀ b ∉ 𝔓, IsUnit (g b)) → I ≤ RingHom.ker g → g a = 0) : ∃ b ∉ 𝔓, b * a ∈ I :=
  (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔓.primeCompl (Localization.AtPrime 𝔓) I a).1 <| AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le =>
    h C (q.comp (algebraMap _ _)) (fun b m => (IsLocalization.map_units _ (⟨b, m⟩ : 𝔓.primeCompl)).map q) fun _ m => le (Ideal.mem_map_of_mem _ m)

section
variable [IsArtinianRing R]

theorem nil : IsNilpotent (maximalIdeal R) := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›

theorem exists_socle (h : maximalIdeal R ≠ ⊥) : ∃ d ∈ maximalIdeal R, d ≠ 0 ∧ ∀ a ∈ maximalIdeal R, a * d = 0 := by
  by_contra! H
  have (k : ℕ) : ∃ d ∈ maximalIdeal R ^ (k + 1), d ≠ 0 := by
    induction k with
    | zero => simpa using Submodule.exists_mem_ne_zero_of_ne_bot h
    | succ k ih =>
      obtain ⟨d, m, z⟩ := ih
      obtain ⟨a, l, z⟩ := H d (Ideal.pow_le_self k.succ_ne_zero m) z
      exact ⟨_, by rw [pow_succ']; exact Ideal.mul_mem_mul l m, z⟩
  obtain ⟨k, e⟩ := nil (R := R)
  simpa [pow_succ, e] using this k

theorem over_map (h : S.Near x) (le : x.centre ≤ 𝔰) (g : R →+* R') : S.Over 𝔰 (x.map g) :=
  ⟨complete_of_nilpotent ((nil.map (Ideal.mapHom g)).imp fun k e => le_bot_iff.1 ((Ideal.pow_right_mono (I := (S.eis O _).map (x.map g)) (J := (maximalIdeal R).map g)
    (Ideal.map_le_iff_le_comap.2 fun a m => Ideal.mem_map_of_mem g (I := maximalIdeal R) (h.seed.eis_le m)) k).trans e.le)), fun a m => ((h.over le).2 a m).map g⟩

theorem on_map [IsLocalRing R'] (P : Th.ComplexesTheorems) (hS : S.Large) (h : Th.IsPointOfSheet x) (g : R →+* R') : Th.IsPointOfSheet (x.map g) := by
  have : IsLocalHom g := ⟨fun a u => by_contra fun m => u.not_isNilpotent (IsNilpotent.map ((nil (R := R)).imp fun k e => e.le (Ideal.pow_mem_pow m k)) g)⟩
  exact P.on_map hS h ⟨(over_map h.near le_rfl g).1, by rw [Pt.centre_map]; exact h.near.seed⟩

variable [PComplete p R]

theorem fst_at (i) (g : Pt R T.LevelClassGroup R') : ((atChar x i T).map g).fst = x.map (g.comp (algebraMap R _)) := by
  rw [Pt.fst, Pt.map_pull, ← Pt.fst, BaseChange₃.UniversalTwistPairs.atChar_fst, Pt.map_map]

theorem val_at (h : S.Near x) (le : x.centre ≤ 𝔰) (i) (g : Pt R T.LevelClassGroup R') : θ.val T ((atChar x i T).map g) = g (expand θ x i T) :=
  θ.val_map _ _ _ (by rw [BaseChange₃.UniversalTwistPairs.atChar_fst]; exact over_map h le _) (by rw [fst_at]; exact over_map h le _)

theorem euler (P : Th.ComplexesTheorems) (hC : Th.Carries S n) (hΞ : IsSelmer Th Ξ) (o : Th.IsPointOfSheet x) (le : x.centre ≤ 𝔰) (h : S.DeepLE T) {w} (hw : w ∉ T) (hd : w.IsDeep F.G)
    {φ : F.G} (hφ : w.IsFrob F.G φ) (i) : Associated ((push R (Fld.Lev.lower (T.le_add w))).toRingHom (expand Ξ x i (T.add w)))
      (((Th.hecke x (F.prime w)).map (algebraMap R _)).eval ((atChar x i T).snd.chr (T.toCl φ)).val * expand Ξ x i T) := associated_of_artinian fun C _ _ _ q => by
  have o' := on_map P hΞ.seed.large o (q.comp (algebraMap R _))
  have e : (BaseChange₃.globAt S T i).comp (Fld.Lev.lower (T.le_add w)) = BaseChange₃.globAt S _ i := by
    rw [BaseChange₃.UniversalTwistPairs.globAt_eq h.le, BaseChange₃.UniversalTwistPairs.globAt_eq (h.le.trans (T.le_add w))]; exact ContinuousMonoidHom.ext fun a => congrArg (S.glob i) (BaseChange₃.UniversalTwistPairs.lower_lower h.le _ a)
  have k := hΞ.euler P hC h hw hd hφ ((atChar x i T).map q) (by rwa [fst_at]) (by rw [fst_at]; exact (x.centre_map_le _).trans le)
  refine .trans (.of_eq ?_) (k.trans (.of_eq ?_))
  · rw [← RingHom.comp_apply, ← val_at o.near le, ← Pt.map_map, BaseChange₃.UniversalTwistPairs.atChar_eq, ← e, ← BaseChange₃.UniversalTwistPairs.shift_right, ← Pt.map_pull, BaseChange₃.UniversalTwistPairs.atChar_eq]
  · rw [val_at o.near le, fst_at, (P.atLevel hΞ.seed.large n).hecke_map _ _ o.near o' w fun m => hw (h.le m), map_mul, ← Polynomial.eval_map_apply q,
      Polynomial.map_map, Pt.snd, Pt.map_pull, Pt.coe_chr_map]

theorem eval_euler (h : S ≤ T) {w} (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) (hs : ∀ 𝔭 ∈ quots S x.centre, ¬ S.Collides 𝔭 w) {α : Fin (n + 1) → R}
    (h1 : ∀ i, α i - 1 ∈ maximalIdeal R) (i) : Associated (((∏ j, (1 - Polynomial.C (α j * x.chr (S.glob j (S.toCl φ))) * Polynomial.X)).map (algebraMap R _)).eval
      ((atChar x i T).snd.chr (T.toCl φ)).val) (1 - algebraMap R _ (α i) * Iwasawa.of R (T.toCl φ)) := by
  have e : BaseChange₃.globAt S T i (T.toCl φ) = S.glob i (S.toCl φ) := by rw [BaseChange₃.UniversalTwistPairs.globAt_eq h]; exact congrArg (S.glob i) (Fld.Lev.Sd.lower_toCl h φ)
  have t (a b : R) (c : Iwasawa R T.LevelClassGroup) : ((1 - Polynomial.C a * Polynomial.X).map (algebraMap R _)).eval (algebraMap R _ b * c) = 1 - algebraMap R _ (a * b) * c := by
    simp [mul_assoc]
  rw [BaseChange₃.UniversalTwistPairs.atChar_eq, BaseChange₃.UniversalTwistPairs.shift_snd, e, Polynomial.map_prod, Polynomial.eval_prod]
  simp only [t]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Units.mul_inv_cancel_right]
  refine associated_mul_unit_left _ _ (IsUnit.prod_iff.2 fun j m => (Iwasawa.isUnit_iff _).2 ((residue_ne_zero_iff_isUnit _).1 fun z => ?_))
  refine BaseChange₃.UniversalTwistPairs.chr_ne hw hφ (hs _ (BaseChange₃.ratios_mem_quots (Finset.ne_of_mem_erase m))) ?_
  generalize x.chr (S.glob j (S.toCl φ)) = a, x.chr (S.glob i (S.toCl φ)) = b at z ⊢
  have o : residue R (α j) = 1 := Ideal.Quotient.eq.2 (h1 j)
  exact eq_of_mul_inv_eq_one (.symm (by simpa [o, sub_eq_zero] using z))

theorem isSystem [CA.IsCNL R] (P : Th.ComplexesTheorems) (hC : Th.Carries S n) (hΞ : IsSelmer Th Ξ) (o : Th.IsPointOfSheet x) (le : x.centre ≤ 𝔰) (i) :
    IsSystem S (quots S x.centre) (others x i) 1 (expand Ξ x i) := by
  refine ⟨one_pos, fun T a => (red hΞ.reduces a.1).expand o.near le i, fun T a w hw b φ hφ => ?_⟩
  have out : w ∉ S := fun m => hw (a.1.le m)
  have hs (𝔭 m) := b.2 𝔭 m w (T.mem_add_self w) out
  obtain ⟨α, h1, e⟩ := BaseChange₃.exists_roots P hΞ.seed.large o out hφ hs
  have k := eval_euler a.1.le out hφ hs h1 i
  rw [← e] at k
  refine ⟨_, (euler P hC hΞ o le a.1 hw (b.1.deep w (T.mem_add_self w) out) hφ i).trans (k.mul_right _),
    Ideal.mem_sup_left (Ideal.mem_of_dvd _ ⟨-Iwasawa.of R (T.toCl φ), ?_⟩ (Ideal.mem_map_of_mem _ (h1 i)))⟩
  rw [map_sub, map_one]; ring

theorem pole [IsLocalRing R'] [IsArtinianRing R'] (hθ : Reduces θ) (hΞ : Reduces Ξ) (h : S.Near x) (le : x.centre ≤ 𝔰) (z : tors O _ ≤ RingHom.ker x)
    (q : MassesSupportedOnKernelOn θ Ξ x 𝓝 Z 0) {γ' d i} (c : IsCross S T γ Z V γ') (a : Adm S 𝓝 T) (hd : ∀ a ∈ maximalIdeal R, a * d = 0) (ih : AgreeMod T θ Ξ x d)
    (g : Pt R T.LevelClassGroup R') (ker : tors R _ ≤ RingHom.ker g) (u : IsUnit (g (others x i T))) (u₁ : IsUnit (g (BaseChange₃.coef T R (T.zetaMul fun g => γ g))))
    (u₂ : IsUnit (g (BaseChange₃.coef T R (T.zetaMul γ')))) : Associated (g (expand θ x i T)) (g (expand Ξ x i T)) := by
  have e (k μ) : (((atChar x i T).map g).pull (mulTw a.1.le k)).zp μ = g ((x.pull (BaseChange₃.globAt S T k / BaseChange₃.globAt S T i)).zp.taylor μ) := by
    rw [← BaseChange₃.UniversalTwistPairs.shift_graph, BaseChange₃.UniversalTwistPairs.globAt_eq a.1.le k, Pt.map_pull, Pt.padicIntPoint_map, BaseChange₃.UniversalTwistPairs.atChar_eq, Pt.map_apply, mulTw]
  rw [← val_at h le, ← val_at h le]
  refine triple_pole hθ a.1 (h.over le) (axis c) hΞ F.odd hd ih c.hom (fun j k f t s => sub_eq_zero.1 (zero_dvd_iff.1 (q T γ V γ' c a j k f t s))) _ _ (fst_at i g)
    ((Pt.augIdeal_le_ker _).2 fun a t => Units.ext ?_) i (fun k ne => ?_) (by rw [e, div_self', BaseChange₃.UniversalTwistPairs.taylor_one]; exact u₁) (by rw [e, div_self', BaseChange₃.UniversalTwistPairs.taylor_one]; exact u₂)
  · rw [Pt.snd, Pt.map_pull, Pt.coe_chr_map, BaseChange₃.UniversalTwistPairs.atChar_eq, ← Pt.snd, BaseChange₃.UniversalTwistPairs.shift_snd,
      x.augIdeal_le_ker.1 z (BaseChange₃.globAt S T i a) ((BaseChange₃.globAt S T i).toMonoidHom.isOfFinOrder t), inv_one, Units.val_one, map_one, one_mul]
    exact congrArg Units.val (g.augIdeal_le_ker.1 ker a t)
  · rw [others, map_prod, IsUnit.prod_iff] at u
    rw [e]; exact u k (Finset.mem_erase.2 ⟨ne, Finset.mem_univ k⟩)
end

variable (Th 𝔱 θ Ξ 𝓝 Z) in
structure Data : Prop where
  P : Th.ComplexesTheorems
  hA : PartA Th n
  hθ : Th.IsKatz θ
  hΞ : IsSelmer Th Ξ
  le : 𝔱 ≤ 𝔰
  gen : Minimal S.IsSeedPt 𝔱
  fin : 𝓝.Finite
  plain : ∀ 𝔭 ∈ 𝓝, 𝔭 ∉ quots S 𝔱 → BaseChange₃.IsPlain S 𝔭
  sub : quots S 𝔱 ⊆ 𝓝
  hZ : ∀ v, Wild v → (Z v).card ≤ v.place.locDeg F.G ∧ ∀ g ∈ Z v, g ∈ Dec v

set_option maxHeartbeats 600000 in
theorem step [IsArtinianRing R] (D : Data Th x.centre θ Ξ 𝓝 Z) (o : Th.IsPointOfSheet x) (q : MassesSupportedOnKernelOn θ Ξ x 𝓝 Z 0) {d} (hd : ∀ a ∈ maximalIdeal R, a * d = 0)
    (ih : ∀ T, Adm S 𝓝 T → T.Large → AgreeMod T θ Ξ x d) (a : Adm S 𝓝 T) (L : T.Large) : DvdOver θ Ξ T x ∧ DvdOver Ξ θ T x := by
  have := o.near.pComplete
  have : CA.IsCNL R := {}
  have c := D.hΞ.seed
  have reg := BaseChange₃.general_regular c.large D.gen
  have z := BaseChange₃.UniversalTwistPairs.tors_le_ker D.P c.large o
  obtain ⟨ψ, hψ, mv⟩ := BaseChange₃.UniversalTwistPairs.exists_moves c.large.toFull
  have fr (i) : BaseChange₃.IsFrame S 𝓝 ψ (others x i) := ⟨c.large, D.fin, fun 𝔭 m => (em _).elim (fun k => (BaseChange₃.quots_free c.large.toFull o.near.seed reg k).1) (D.plain 𝔭 m), hψ, mv,
    fun U V h a b => (BaseChange₃.isFrame_others c.large o.near reg hψ mv i).lower U V h (adm D.sub a) (adm D.sub b)⟩
  have up {i μ} (s : IsSystem S (quots S x.centre) (others x i) 1 μ) : IsSystem S 𝓝 (others x i) 1 μ :=
    ⟨s.1, fun T a => s.2 T (adm D.sub a), fun T a w m b => s.3 T (adm D.sub a) w m (adm D.sub b)⟩
  have s₁ (i) := up (BaseChange₃.isSystem_expand D.P c.large D.hθ o D.le i)
  have s₂ (i) := up (isSystem D.P (PartA.carries D.P D.hA c.f1 c.deep c.large) D.hΞ o D.le i)
  suffices H : ∀ θ Ξ : S.BoundedMeasures 𝔰, Reduces θ → Reduces Ξ → (∀ i, IsSystem S 𝓝 (others x i) 1 (expand θ x i)) → (∀ i, IsSystem S 𝓝 (others x i) 1 (expand Ξ x i)) →
      MassesSupportedOnKernelOn θ Ξ x 𝓝 Z 0 → (∀ T, Adm S 𝓝 T → T.Large → AgreeMod T θ Ξ x d) → DvdOver θ Ξ T x from
    ⟨H θ Ξ D.hθ.reduces D.hΞ.reduces s₁ s₂ q ih, H Ξ θ D.hΞ.reduces D.hθ.reduces s₂ s₁ (fun T γ V γ' c a j k f t s => dvd_sub_comm.1 (q T γ V γ' c a j k f t s))
      fun T a L _ _ _ _ g y z e o t => (ih T a L g y z e o t).symm⟩
  intro θ Ξ hθ hΞ s₁ s₂ q ih
  refine BaseChange₃.dvdOver_of_good o.near D.le c.large le_rfl (c.deep.of_deepLE a.1) (BaseChange₃.FormalExpansion.zeta_large L) fr a (adm D.sub a).2 (fun _ a => red hθ a.1) s₁ s₂ z fun i U a 𝔓 good => ?_
  have := good.minimal.1.1
  have full := BaseChange₃.full_mono c.large.toFull a.1
  obtain ⟨B, l, b, sp, γ, V, γ', cr, n₁, n₂⟩ := a.exists_admissible_larger_level D.fin (fr i).plain (BaseChange₃.isPlain_of_isZero full good.zero)
    (exists_level_transverse_axes D.hZ c.f1 (c.deep.of_deepLE a.1) full (BaseChange₃.isSimple_of_zetaMul good.zero (S.homs_mono a.1.le hψ) good.transverse))
  obtain ⟨_, -, e₁⟩ := (s₁ i).lower a b l (le_sup_left.trans good.minimal.1.2) sp
  obtain ⟨_, u, e₂⟩ := (s₂ i).lower a b l (le_sup_left.trans good.minimal.1.2) sp
  refine exists_mul_mem_of_artinian fun C _ _ _ g un ker => ?_
  have un' {μ} (m : μ ∉ (𝔓.comap (BaseChange₃.coef U R)).comap (BaseChange₃.down l)) : IsUnit (Pt.pull g (Fld.Lev.lower l) (BaseChange₃.coef B R μ)) := by
    rw [Pt.pull_apply, push_mapCoeff]; exact un _ m
  have k := pole (i := i) (V := V) hθ hΞ o.near D.le z q { cr with le := a.1.trans cr.le, van := fun w m => cr.van w (a.1.le m) } b hd (ih B b cr.large)
    (Pt.pull g (Fld.Lev.lower l)) (BaseChange₃.UniversalTwistPairs.tors_pull (le_sup_left.trans ker) _)
    (by rw [Pt.pull_apply]; exact un _ fun m => good.notMem (𝔓.mem_of_dvd ((fr i).lower U B l a b).dvd m)) (un' n₁) (un' n₂)
  rw [Pt.pull_apply, Pt.pull_apply, e₁, e₂, map_mul, map_mul] at k
  exact (un _ u).mul_right_eq_zero.1 (k.eq_zero_iff.1 (mul_eq_zero_of_right _ (ker (Ideal.mem_sup_right (Ideal.subset_span rfl)))))

theorem artin [IsArtinianRing R] [IsLocalRing R'] (D : Data Th 𝔱 θ Ξ 𝓝 Z) (J : Ideal R) (π : R →+* R') (su : Function.Surjective π) (k : RingHom.ker π = J)
    {y : Pt O (S.Tor (n + 1)) R'} (e : y.centre = 𝔱) (o : Th.IsPointOfSheet y) (q : MassesSupportedOnKernelOn θ Ξ y 𝓝 Z 0) : ∀ T, Adm S 𝓝 T → T.Large → DvdOver θ Ξ T y ∧ DvdOver Ξ θ T y := by
  induction J using WellFoundedGT.induction generalizing R' with | _ J ih =>
  subst e k
  have := su.isArtinianRing
  intro T a L
  by_cases z : maximalIdeal R' = ⊥
  · have H {θ Ξ : S.BoundedMeasures 𝔰} (hθ : Reduces θ) (hΞ : Reduces Ξ) : DvdOver θ Ξ T y := fun C _ g v e ov _ => by
      have k : S.eis O _ ≤ RingHom.ker v.fst := fun a m => by rw [RingHom.mem_ker, e, Pt.map_apply, show y a = 0 from z.le (o.near.seed.eis_le m), map_zero]
      exact ((red hθ a.1 C v ov k).trans (red hΞ a.1 C v ov k).symm).dvd
    exact ⟨H D.hθ.reduces D.hΞ.reduces, H D.hΞ.reduces D.hθ.reduces⟩
  obtain ⟨d, m, ne, hd⟩ := exists_socle z
  obtain ⟨C, _, _, _, r, _, sr, kr⟩ := AdicCompletionLimits.exists_quot ((Ideal.span_singleton_le_iff_mem _).2 m)
  obtain ⟨d, rfl⟩ := su d
  replace ih := ih (RingHom.ker (r.comp π)) (SetLike.lt_iff_le_and_exists.2 ⟨fun _ m => (congrArg r m).trans r.map_zero, d, kr.ge (Ideal.subset_span rfl), ne⟩)
    (r.comp π) (sr.comp su) rfl (y.centre_map r) (on_map D.P D.hΞ.seed.large o r) (q.map D.hθ.reduces D.hΞ.reduces (o.near.over D.le) (over_map o.near D.le r) r.map_zero)
  refine step D o q hd (fun T a L B _ _ _ g v z e ov t => ?_) a L
  obtain ⟨g, rfl⟩ := AdicCompletionLimits.exists_factor sr (g := g) (kr.le.trans ((Ideal.span_singleton_le_iff_mem _).2 z))
  exact assoc ((ih T a L).1 B g v e ov t) ((ih T a L).2 B g v e ov t)

theorem agree [IsNoetherianRing R] (D : Data Th x.centre θ Ξ 𝓝 Z) (o : Th.IsPointOfSheet x) {d} (q : MassesSupportedOnKernelOn θ Ξ x 𝓝 Z d) : AgreeMod S θ Ξ x d := by
  intro A _ _ _ g y z e ov t
  have hS := D.hΞ.seed.large
  have art (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (r : R →+* C) [IsLocalHom r] (z : r d = 0) (o' : Th.IsPointOfSheet (x.map r)) :=
    artin D _ (.id C) Function.surjective_id rfl (x.centre_map r) o' (q.map D.hθ.reduces D.hΞ.reduces (o.near.over D.le) (o'.near.over ((x.centre_map_le r).trans D.le)) z)
      S ⟨.refl S, fun _ _ _ a b => (b a).elim⟩ hS
  suffices H : ∀ θ Ξ : S.BoundedMeasures 𝔰, Reduces θ → (∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (r : R →+* C) [IsLocalHom r], r d = 0 → Th.IsPointOfSheet (x.map r) →
      DvdOver θ Ξ S (x.map r)) → θ.val S y ∣ Ξ.val S y from
    assoc (H _ _ D.hθ.reduces fun C _ _ _ r _ z o => (art C r z o).1) (H _ _ D.hΞ.reduces fun C _ _ _ r _ z o => (art C r z o).2)
  intro θ' Ξ' hθ H
  obtain ⟨B, _, _, u, k, al, nu, rfl⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (u : Pt O _ B) (k : B →+* R),
      Sheet.IsAlong p (S.eis O (n + 1)) x.centre u ∧ S.Near u ∧ x = u.map k := by
    obtain ⟨B, _, _, u, k, h⟩ := o.near.exists_along
    refine ⟨B, _, ‹_›, u, k, ?_, ?_, ?_⟩ <;> casesm* _ ∧ _ <;> first | assumption | exact IsChart.near ‹_›
  obtain ⟨L, one, two⟩ := BaseChange₃.FormalExpansion.exists_remainder (BaseChange₃.FormalExpansion.nonempty_co (p := p) S.LevelClassGroup).some (BaseChange₃.FormalExpansion.zeta_large hS) (red hθ (.refl S)) Ξ' nu al D.le
  refine one A (g.comp k) y e ov t ((Ideal.map_eq_bot_iff_le_ker _).2 fun b m => ?_)
  refine AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ (J := RingHom.ker g) (b := k b) fun C _ _ _ r _ le => ?_
  have o' : Th.IsPointOfSheet ((u.map k).map r) := D.P.on_map hS o (.of_complete (by rw [Pt.centre_map]; exact o.near.seed))
  have := o'.near.pComplete
  have tz := BaseChange₃.UniversalTwistPairs.tors_le_ker D.P hS o'
  refine (Ideal.map_eq_bot_iff_le_ker _).1 (two C (r.comp k) o'.near tz fun i => ?_) m
  exact .of_mem (Ideal.mem_span_singleton.2 (BaseChange₃.FormalExpansion.formal _ o'.near ((Pt.centre_map_le _ r).trans D.le) tz (H C r (le z) o') i))

theorem main [IsNoetherianRing R] (P : Th.ComplexesTheorems) (hA : PartA Th n) {θ Ξ : S.BoundedMeasures x.centre} (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ) (hx : Th.IsPointOfSheet x)
    (gen : Minimal S.IsSeedPt x.centre) (hZ : ∀ v, Wild v → (Z v).card ≤ v.place.locDeg F.G ∧ ∀ g ∈ Z v, g ∈ Dec v) {d} (h : MassesSupportedOnKernel Z θ Ξ x d) : AgreeMod S θ Ξ x d :=
  agree (𝓝 := quots S x.centre) ⟨P, hA, hθ, hΞ, le_rfl, gen, BaseChange₃.finite_quots _, fun _ a b => (b a).elim, le_rfl, hZ⟩ hx fun T γ V γ' c a =>
    h T γ V γ' c (BaseChange₃.isSeedPt_up (P.hypU hΞ.seed.large) (P.hypU c.large) _ gen.1 fun _ _ l => a.2 _ (BaseChange₃.ratios_mem_quots l.ne)).1

end ArtinAllFields.EisensteinLadder.FiniteSetAgreement
