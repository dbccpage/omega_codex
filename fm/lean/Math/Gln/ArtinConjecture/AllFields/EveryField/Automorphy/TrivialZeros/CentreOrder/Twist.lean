import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CentreOrder.TwistClassFunction
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CentreOrder.TwistLine
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CentreOrder.TwistSubring
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CentreOrder.TwistMeasure
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.Lw
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.L.Op (Witt)
open Gal (wildLev frob tau)
open Pat (OO)
open scoped An
variable {p n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {S : D.K.Lev} {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W]
  [CommRing R] [IsCNL R] {𝔣 : RankInduction₂.Frame W n S} {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B}

variable (S) in
structure IsTw (a : D.K.G →* Rˣ) (P P' : RankInduction₂.Dat D.K n R) : Prop where
  has : S.Has a
  small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R
  δ : ∀ v g i, P'.δ v g i = a g.1 * P.δ v g i
  η : ∀ v : RankInduction₂.TamePrime D.K, v.1 ∈ S.primes → (1 + RankInduction₂.poly (P'.η v)).comp (.C (a (frob v.1)).1 * (.X + 1) - 1) = .C (a (tau v.1)).1 * (1 + RankInduction₂.poly (P.η v))
  rev : ∀ v i, P'.rev v i = (a (frob v.1)).1 ^ i * P.rev v i

theorem tw_central {T : 𝔣.Ops 𝔫} (h : Central 𝔫 T) : Central (S := S) 𝔫 fun i => (T i).flip := fun v k =>
  ((Set.finite_le_nat (n + 1)).eventually_all.2 fun k _ => h v k).mono fun _ h => MC.OperatorDuality.flip_central (𝔫.isLev S _) (Th.nil_st _ (Th.p_mem 𝔣) _) h k

theorem tw_onto (S : D.K.Lev) : Function.Surjective S.toCl := by apply toCl_surjective

theorem tw_rev {O A : Type} [CommRing O] [CommRing A] [Algebra O A] [Algebra O R] (P : RankInduction₂.Dat D.K n A) (g : A →ₐ[O] R) (v i) : (P.map g).rev v i = g (P.rev v i) := by
  refine .trans ?_ (Polynomial.coeff_map g.toRingHom _)
  rw [← Polynomial.reflect_map, Polynomial.map_comp, RankInduction₂.Dat.rev]
  congr 3 <;> simp [RankInduction₂.Dat.Q, RankInduction₂.Dat.map, RankInduction₂.poly, Polynomial.map_sum]

theorem IsTw.isTwist {Λ : Type} [CommRing Λ] [Algebra (OO W) R] {g g' : RankInduction₂.𝕋 (OO W) D.K n →ₐ[OO W] R} {a} (h : IsTw S a ((RankInduction₂.uT (OO W) D.K n).map g) ((RankInduction₂.uT (OO W) D.K n).map g'))
    (r : RankInduction₂.rel₀ (OO W) n S ≤ RingHom.ker g) (r' : RankInduction₂.rel₀ (OO W) n S ≤ RingHom.ker g') {ψ : Λ →+* R} (inj : Function.Injective ψ) {φ φ' : 𝔣.Λ →+* Λ}
    (e : ∀ a, ψ (φ a) = g (𝔣.ι (Pat.ultraLimitHom _ fun _ => a))) (e' : ∀ a, ψ (φ' a) = g' (𝔣.ι (Pat.ultraLimitHom _ fun _ => a))) {f : S.LevelClassGroup →* Λˣ} (k : ∀ g, ψ (f (S.toCl g)) = a g) :
    Sh.ChartTwist.IsTwist f (𝔣.y.map φ') (𝔣.y.map φ) where
  δ i v w x m := Units.ext <| inj <| by
    change ψ (φ' (𝔣.y.δ i _).1) = ψ ((f _).1 * φ (𝔣.y.δ i _).1)
    rw [ψ.map_mul, e, e', k, (RingHom.sub_mem_ker_iff g).1 (r (𝔣.δ ⟨v, w⟩ ⟨x, m⟩ i)), (RingHom.sub_mem_ker_iff g').1 (r' (𝔣.δ ⟨v, w⟩ ⟨x, m⟩ i))]
    exact h.δ ⟨v, w⟩ ⟨x, m⟩ i
  η v := Polynomial.map_injective ψ inj <| by
    simp only [Sh.Datum.poly, Sh.Datum.map, Function.comp_apply, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sum,
      Polynomial.map_pow, Polynomial.map_one, Polynomial.map_C, Polynomial.map_X, e, e', k, 𝔣.η]
    exact h.η ⟨v.1.1, v.2⟩ v.1.2
  s v i := inj <| by
    have := h.rev ⟨v.1.1, v.2⟩ (i + 1)
    simp only [tw_rev] at this
    simp only [Sh.Datum.map, Function.comp_apply, ψ.map_mul, ψ.map_pow, e, e', k, 𝔣.s]
    simp only [map_mul, map_pow, map_neg, map_one, this]; ring

open TwistedLineCharacter Iwasawa in
set_option maxHeartbeats 800000 in
theorem sys_twist (𝔬 : FieldChoices 𝔨 𝔫) (dual : Bool) {J} (h : MC.Simple 𝔣 𝔫 J) : ∃ c ∉ J,
    ∀ (R : Type) [CommRing R] [IsCNL R] [IsDomain R] [CharZero R] [PComplete p R] [Algebra (OO W) R] [Module.Finite (OO W) R] [IsIntegrallyClosed R]
      (g g' : RankInduction₂.𝕋 (OO W) D.K n →ₐ[OO W] R) [IsLocalHom g] [IsLocalHom g'] a θ θ' Θ Θ', J ≤ RingHom.ker g → g c ≠ 0 → RankInduction₂.rel₀ (OO W) n S ≤ RingHom.ker g' →
      IsTw S a ((RankInduction₂.uT (OO W) D.K n).map g) ((RankInduction₂.uT (OO W) D.K n).map g') → IsOpChar 𝔣 𝔫 g.toRingHom θ → IsOpChar 𝔣 𝔫 g'.toRingHom θ' →
      (EF.Companions₂.zetaOfOperator 𝔬 dual).IsSys 𝔣 θ Θ → (EF.Companions₂.zetaOfOperator 𝔬 dual).IsSys 𝔣 θ' Θ' → ∀ T ≥ 𝔬.X ⊔ S, Θ' T = tw (T.desc (cond dual a⁻¹ a)) (Θ T) := by
  refine h.tight_open.imp fun c => .imp_right fun t R _ _ _ _ _ _ _ _ g g' l l' a θ θ' Θ Θ' le ne r' w ch ch' sy sy' T ge => ?_
  replace t := t (FractionRing R) ((algebraMap R _).comp g.toRingHom) (fun _ m => IsFractionRing.to_map_eq_zero_iff.2 (le m)) (mt IsFractionRing.to_map_eq_zero_iff.1 ne)
  have : IsLocalHom (algebraMap (OO W) R) := ⟨fun c u => by
    have := (l.1 _ ((g.commutes c).symm ▸ u)).map (Ser.const (OO W))
    exact (congrArg IsUnit ((Ser.const (σ := RankInduction₂.TCo D.K n) (OO W)).commutes c)).mp this⟩
  have hp : (p : R) ∈ maximalIdeal R := have : IsLocalHom g.toRingHom := ⟨l.1⟩; (LValueAlgebra.small 𝔣 g.toRingHom).1
  have sm : ∀ c, (S.desc a c).1 - 1 ∈ maximalIdeal R := (tw_onto S).forall.2 fun g => by rw [S.desc_toCl w.has]; exact w.small g
  obtain ⟨m, π, su⟩ := TwistedLineCharacter.exists_onto S.LevelClassGroup
  obtain ⟨H⟩ := nonempty_hull W (z := Sum.elim (Sum.elim (fun t => g (Ser.X _ (𝔣.var t))) fun t => g' (Ser.X _ (𝔣.var t))) fun t => (S.desc a (π (.ofAdd (Pi.single t 1)))).1 - 1)
    (by rintro ((t | t) | t); exacts [mt (l.1 _) (Ser.X_mem _), mt (l'.1 _) (Ser.X_mem _), sm _])
  obtain ⟨φ, _, c, e, x⟩ := H.exists_frame 𝔣 g (.inl ∘ .inl) fun _ => rfl
  obtain ⟨φ', _, c', e', x'⟩ := H.exists_frame 𝔣 g' (.inl ∘ .inr) fun _ => rfl
  obtain ⟨f, k⟩ := H.exists_char hp sm su .inr fun _ => rfl
  replace k (g) : H.ψ (f (S.toCl g)) = a g := by rw [k, S.desc_toCl w.has]
  let _ := (H.q.comp (algebraMap ℤ_[p] _)).toAlgebra
  let _ := ((H.q.comp MvPowerSeries.C).comp (algebraMap (Witt p) W)).toAlgebra
  have pH : (p : H.Λ) ∈ maximalIdeal _ := fun u => hp (map_natCast H.ψ p ▸ u.map _)
  have st := Sh.isSt_st pH
  choose χ lim good fr using fun j => Sh.ChartTwist.exists_good' 𝔫 (st j) h.deep (f := (Units.map (algebraMap H.Λ (Sh.TruncatedStageRing H.Λ j)).toMonoidHom).comp f) <|
    (tw_onto S).forall.2 fun g => ⟨j + 1, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (I := maximalIdeal _) (x := (f _).1 - 1)
      (fun u => w.small g (by simpa only [map_sub, k, map_one] using u.map H.ψ)) _)⟩
  obtain ⟨d, ne, cmp⟩ := TwistedLineCharacter.compare (B := Sh.TruncatedStageRing H.Λ) (f := fun j => (Units.map (algebraMap H.Λ (Sh.TruncatedStageRing H.Λ j)).toMonoidHom).comp f) ch ch' t H.ae x x'
    (fun i => (w.isTwist (h.rel.trans le) r' H.inj e e' k).map (algebraMap H.Λ (Sh.TruncatedStageRing H.Λ i.1))) good fr fun v i => by
      have := w.rev v i
      rw [tw_rev, tw_rev, ← k, ← H.const] at this; exact this
  have ST := le_sup_right.trans ge
  obtain ⟨u, eu, lu⟩ : ∃ u : T.LevelClassGroup →* H.Λˣ, (∀ g, H.ψ (u (T.toCl g)) = (cond dual a⁻¹ a) g) ∧
      ∀ j a, ∀ᶠ m in NatHyperfilter, ((cond dual (χ j m)⁻¹ (χ j m)) (a m)).1 = algebraMap H.Λ _ (u (𝔫.limCl T a)).1 := by
    refine ⟨(cond dual f⁻¹ f).comp (Th.low ST), fun g => ?_, fun j a => (lim j a).mono fun m e => ?_⟩ <;>
      cases dual <;> simp only [cond_true, cond_false, MonoidHom.comp_apply, MonoidHom.coe_coe, Th.low_toCl, Th.low_limCl, MonoidHom.inv_apply]
    exacts [k g, congrArg (·⁻¹.1) (Units.ext (k g) : Units.map H.ψ.toMonoidHom (f _) = a g), congrArg Units.val e, congrArg (·⁻¹.1) e]
  have has : T.Has (cond dual a⁻¹ a : _ →* _) := fun g m => by cases dual <;> simpa using w.has.mono ST g m
  replace eu : ∀ c, H.ψ (u c) = T.desc (cond dual a⁻¹ a) c := (tw_onto T).forall.2 fun g => by rw [T.desc_toCl has, eu]
  replace sm : ∀ c, (T.desc (cond dual a⁻¹ a) c).1 - 1 ∈ maximalIdeal R := (tw_onto T).forall.2 fun g => by
    rw [T.desc_toCl has]; cases dual; exacts [w.small g, by simpa using w.small g⁻¹]
  refine eq_tw sm hp ne fun e => (AdicCont.of_sub_one_mem pH (χ := u) (fun c v => sm c (by simpa only [map_sub, eu, map_one] using v.map H.ψ)) e).imp fun V near U UV q i => ?_
  obtain ⟨s, ts⟩ := ThetaCoefficientIndex.exists_terms (Th.fixedField 𝔫) ⟨T, U, q, i⟩
  have seq := 𝔬.isSeq (c := ⟨T, U, q, i⟩) ge ts
  obtain ⟨_, b, (gen : Ideal.span _ = _)⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal H.Λ ^ e))
  have push (φ : 𝔣.Λ →+* H.Λ) [IsLocalHom φ] (c : ∀ w, φ (.C w) = H.q (.C w)) := (Sh.PatchedBaseChange.ae_snd seq).mono fun i h =>
    push_op (𝔬 := 𝔬) n (Th.nil_st _ (Th.p_mem 𝔣) i.1) dual (𝔫.isLev S i.2) h (stMap φ i) (RingHom.ext fun w => congrArg (algebraMap H.Λ (Sh.TruncatedStageRing H.Λ i.1)) 
      ((congrArg φ (MvPowerSeries.algebraMap_apply (r := w))).trans (c (algebraMap _ W w))))
  rw [show co (Θ T) U q i = _ from sy ⟨T, U, q, i⟩ s (by cases dual <;> exact ge) ts, show co (Θ' T) U q i = _ from sy' ⟨T, U, q, i⟩ s (by cases dual <;> exact ge) ts, ← eu, ← H.const]
  refine Ideal.span_le.2 (Set.range_subset_iff.2 fun t => ?_) (cmp ((EF.Companions₂.zetaOfOperator 𝔬 dual).seq 𝔣 s) (fun i => (cond dual 𝔬.raw.dual 𝔬.raw).op _ n _ (s i.2)) _ _ (fun t => algebraMap H.Λ _ (b t))
    (by cases dual; exacts [𝔬.central seq, tw_central (𝔬.central (𝔣 := 𝔣) seq)]) (push φ c) (push φ' c') (Th.ae fun j => ?_))
  · rw [H.const]; exact Ideal.le_comap_pow H.ψ e (Ideal.pow_right_mono (maximalIdeal_comap H.ψ).ge e (gen.le Ideal.mem_span_range_self))
  have : ∀ᶠ m in NatHyperfilter, ∀ a, Th.cls 𝔫 U m a = q → ((cond dual (χ j m)⁻¹ (χ j m)) a).1 - algebraMap H.Λ _ (u q).1 ∈ Ideal.span (.range (algebraMap H.Λ _ ∘ b)) :=
    Fld.eventually_forall fun a => by
      filter_upwards [lu j a, Th.cls_lim 𝔫 U a] with m x y z
      rw [x, ← RingHom.map_sub, Set.range_comp, ← Ideal.map_span, gen]
      exact Ideal.mem_map_of_mem _ (by simpa [mul_sub] using Ideal.mul_mem_left _ (u q).1 (near _ (UV (QuotientGroup.eq.1 (z.symm.trans y)))))
  filter_upwards [this, seq, Th.cls_terms 𝔫 ts, good j] with m x y z v
  exact conj_op (𝔬 := 𝔬) n (Th.nil_st _ pH j) dual (𝔫.isLev S m) y v.cls fun a h => x a ((z a).1 h)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.Lw
