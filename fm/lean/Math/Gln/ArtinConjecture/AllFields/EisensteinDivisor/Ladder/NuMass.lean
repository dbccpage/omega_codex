import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPowerSums
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPolynomials
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Level
noncomputable section
namespace ArtinAllFields.EisensteinLadder.WeierstrassPowerSums
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {V : F.Lev} {θ Ξ : S.BoundedMeasures 𝔰}
  {γ : 𝔾 p → ℤ_[p]} {j : ℕ} {f : 𝔾 p → ℤ} {x : Pt O (S.Tor (n + 1)) R}
  {S' : F'.Lev} {ψ : F.G → ZMod p} {𝔰' : Ideal (S'.𝔸 O (n + 1))} {θ' Ξ' : S'.BoundedMeasures 𝔰'}

variable {B Γ Δ : Type} [CommRing B] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ]
  {T' : F'.Lev} {f' : 𝔾 p → ℤ} {c : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]}

variable (R) in
def lin {G M : Type} [AddCommGroup M] [Module R M] (k : G → M) : MonoidAlgebra R G →ₗ[R] M :=
  Finsupp.linearCombination R k ∘ₗ ⟨⟨MonoidAlgebra.coeff, fun _ _ => rfl⟩, fun _ _ => rfl⟩
@[simp] theorem lin_single {G M : Type} [AddCommGroup M] [Module R M] (k : G → M) (a r) : lin R k (.single a r) = r • k a :=
  Finsupp.linearCombination_single R r a

theorem fin_fst (x : Pt O Γ R) (U : OpenSubgroup Δ) : (x.fin U).fst = x.map (algebraMap R _) := by
  rw [Pt.fin, Pt.fst, Pt.map_pull, ← Pt.fst, Pt.germ_fst, Pt.map_map]; exact congrArg _ (Iwasawa.proj U).comp_algebraMap

theorem fin_chr (x : Pt O Γ R) (U : OpenSubgroup Δ) (a) : ((x.fin U).chr a).1 = .single (a.2 : Δ ⧸ U.toSubgroup) (x.chr a.1).1 := by
  rw [Pt.coe_chr, Pt.fin, Pt.map_apply, Pt.germ_of]; simp

theorem fin_tors (x : Pt O Γ R) {U : OpenSubgroup Δ} (h : CommGroup.torsion Δ ≤ U.toSubgroup) : tors O _ ≤ RingHom.ker (x.fin U).snd :=
  (Pt.augIdeal_le_ker _).2 fun t m => Units.ext (by simp [fin_chr, (QuotientGroup.eq_one_iff t).2 (h m), MonoidAlgebra.one_def])

theorem fin_pull (x : Pt O Γ R) (U : OpenSubgroup Δ) (τ : S'.Tor (n + 1) →ₜ* Γ) (φ : T'.LevelClassGroup →ₜ* Δ) :
    ((x.pull τ).fin U).pull (.prodMap (.id _) φ) = (x.fin U).pull (τ.prodMap φ) := by
  rw [Pt.fin, Pt.map_pull, Pt.germ_pull, Pt.pull_pull]; rfl

theorem exists_bar {U} (h : TestBy T f U) : ∃ k : T.LevelClassGroup ⧸ U.toSubgroup → ℤ, ∀ g : F.G, f g = k (T.toCl g) :=
  ⟨fun a => f (T.out a.out), fun g => by
    simpa using (h.eq g (g⁻¹ * T.out (T.toCl g : T.LevelClassGroup ⧸ U.toSubgroup).out) (by
      rw [map_mul, map_inv, toCl_out]; exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm)).symm⟩

theorem testBy {U : OpenSubgroup Δ} (φ : T.LevelClassGroup →ₜ* Δ) (t : CommGroup.torsion Δ ≤ U.toSubgroup) (k : Δ ⧸ U.toSubgroup → ℤ)
    (e : ∀ g : F.G, f g = k (φ (T.toCl g))) : TestBy T f (U.comap φ.toMonoidHom φ.continuous) :=
  ⟨fun _ m => t (φ.toMonoidHom.isOfFinOrder m), fun g h m => by
    rw [← Subgroup.coe_mul, e, e, map_mul, map_mul]; exact congrArg k (QuotientGroup.mk_mul_of_mem _ m)⟩

theorem axisBy (h : AxisBy T γ c) (h' : Axis T' γ) (φ : T'.LevelClassGroup →ₜ* T.LevelClassGroup) (e : ∀ g, ∃ a, φ (T'.toCl g) = T.toCl a ∧ γ g = γ a) :
    AxisBy T' γ (c.comp φ) := by
  obtain ⟨c', h'⟩ := h'
  convert h'
  refine ContinuousMonoidHom.ext ((toCl_surjective F'.G T'.set).forall.2 fun g => ?_)
  obtain ⟨a, e, k⟩ := e g
  exact (congrArg c e).trans (Multiplicative.toAdd.injective ((h.eq a).trans ((h'.eq g).trans k).symm))

variable [IsLocalRing R]

section
variable [IsArtinianRing R]

theorem over_map {x : Pt O (S.Tor (n + 1)) B} [IsLocalRing B] (h : S.Over 𝔰 x) (g : B →+* R) [IsLocalHom g] : S.Over 𝔰 (x.map g) := by
  refine ⟨complete_of_le (J := maximalIdeal R) inferInstance (IsNoetherian.noetherian _) (.trans ?_ Ideal.le_radical), fun a m => (h.isUnit a m).map g⟩
  rw [Pt.map, ← Ideal.map_map]
  exact (Ideal.map_mono (h.complete.le_jacobson_bot.trans (jacobson_eq_maximalIdeal _ bot_ne_top).le)).trans (map_maximalIdeal_le g)

theorem eis_max (h : S.Over 𝔰 x) : (S.eis O _).map x ≤ maximalIdeal R := h.complete.le_jacobson_bot.trans (jacobson_eq_maximalIdeal _ bot_ne_top).le

theorem isLocalRing_and_isArtinianRing_monoidAlgebra_quotient (h : S.Over 𝔰 x) (U : OpenSubgroup Δ) : IsLocalRing (MonoidAlgebra R (Δ ⧸ U.toSubgroup)) ∧ IsArtinianRing (MonoidAlgebra R (Δ ⧸ U.toSubgroup)) :=
  have : PComplete p R := ⟨complete_of_le h.complete (IsNoetherian.noetherian _)
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.le_radical (ArtinAllFields.Sheet.LevelChange₄.p_mem_map x)))⟩
  ⟨.of_surjective' (Iwasawa.proj (A := R) U).toRingHom (Iwasawa.proj_surjective U), .of_finite R _⟩

variable (hθ : Reduces θ) (le : S.DeepLE T) (hc : AxisBy T γ c)
include hθ le hc

theorem cut (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R) (o : S.Over 𝔰 y.fst) : Cut c y (fun _ _ _ v => θ.val T v) (θ.weier c y) := by
  obtain ⟨W, m, a, b⟩ := weier_reduce O n le hc.axis
  refine ⟨((isWeier_iff hθ le hc.axis o).2 rfl).monic, ⟨W, W.natDegree, m, ?_, Polynomial.ext fun i => ?_⟩, fun g z e => ?_⟩
  · have : (W - (.X - 1) ^ W.natDegree).map (residue _) = 0 :=
      Polynomial.ext fun i => (Polynomial.coeff_map ..).trans ((residue_eq_zero_iff _).2 (a i))
    simpa [sub_eq_zero] using this
  · rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact Ideal.Quotient.eq.2 (eis_max o (b hθ y o i))
  · rw [← Polynomial.eval_map, ← weier_map hθ le hc.axis o g (over_map o g), ← e]
    exact weier_associated hθ le hc.axis (by rw [e]; exact over_map o g)

theorem mass_lin (o : S.Over 𝔰 x) {U : OpenSubgroup Δ} (φ : T.LevelClassGroup →ₜ* Δ) (t : CommGroup.torsion Δ ≤ U.toSubgroup) (k : Δ ⧸ U.toSubgroup → ℤ)
    (e : ∀ g : F.G, f g = k (φ (T.toCl g))) :
    mass T γ j f θ x = lin R (fun a => (k a : R)) (psum j (θ.weier c ((x.fin U).pull (.prodMap (.id _) φ)))) := by
  obtain ⟨V, hV, m⟩ : ∃ V, TestBy T f V ∧ ∀ a ∈ V, φ a ∈ U := ⟨_, testBy φ t k e, fun _ => id⟩
  obtain ⟨_, _⟩ := isLocalRing_and_isArtinianRing_monoidAlgebra_quotient o U
  obtain ⟨_, _⟩ := isLocalRing_and_isArtinianRing_monoidAlgebra_quotient o V
  have o' : S.Over 𝔰 (x.fin V).fst := fin_fst x V ▸ over_map o _
  have : (x.fin U).pull (.prodMap (.id _) φ) = (x.fin V).map (levelMap R φ V U m).toRingHom := by
    rw [Pt.fin, Pt.map_pull, ← Pt.germ_push]; exact RingHom.ext fun _ => proj_push φ V U m _
  rw [mass_eq hθ le o hc hV, this, weier_map hθ le hc.axis o' _ (over_map o' _), psum_map _ (cut hθ le hc _ o').monic]
  generalize psum j (θ.weier c (x.fin V)) = μ
  refine .trans (b := lin R (fun a : T.LevelClassGroup ⧸ V.toSubgroup => (f (T.out a.out) : R)) μ) (Finsupp.sum_congr fun _ _ => zsmul_eq_mul' _ _) ?_
  induction μ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp only [map_add, a, b]
  | single a r =>
    conv_rhs => rw [← QuotientGroup.out_eq' a, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, levelMap_single]
    rw [lin_single, lin_single, e, toCl_out]

theorem mass_self (o : S.Over 𝔰 x) {U : OpenSubgroup T.LevelClassGroup} (t : CommGroup.torsion _ ≤ U.toSubgroup) (k : T.LevelClassGroup ⧸ U.toSubgroup → ℤ)
    (e : ∀ g : F.G, f g = k (T.toCl g)) : mass T γ j f θ x = lin R (fun a => (k a : R)) (psum j (θ.weier c (x.fin U))) := by
  rw [← (x.fin U).pull_id]; exact mass_lin hθ le hc o (.id _) t k e
end

variable (Th x) in
structure Like [IsLocalRing B] (y : Pt O (S.Tor (n + 1)) B) : Prop where
  on : Th.IsPointOfSheet y
  centre : y.centre = x.centre
  ker : RingHom.ker x ≤ RingHom.ker y

theorem Like.over_of_like [IsLocalRing B] {y : Pt O (S.Tor (n + 1)) B} (h : Like Th x y) (le : x.centre ≤ 𝔰) : S.Over 𝔰 y := h.on.near.over (h.centre.trans_le le)

theorem Like.pull [IsLocalRing B] {y : Pt O (S.Tor (n + 1)) B} (h : Like Th x y) (τ : S'.Tor (n + 1) →ₜ* S.Tor (n + 1)) :
    (y.pull τ).centre = (x.pull τ).centre := by rw [Pt.centre_pull, Pt.centre_pull, h.centre]

variable (P : Th.ComplexesTheorems) (hS : S.Large)
include P hS

theorem Like.map [IsLocalRing B] {y : Pt O (S.Tor (n + 1)) B} (h : Like Th x y) {D : Type} [CommRing D] [IsLocalRing D] [IsArtinianRing D]
    (g : B →+* D) [IsLocalHom g] : Like Th x (y.map g) :=
  have : CA.IsCNL D := {}
  ⟨EisensteinContinuation₃.CollisionDescent.on_local P hS h.on g, (y.centre_map g).trans h.centre, fun _ m => (congrArg g (h.ker m)).trans g.map_zero⟩

theorem eq_of_forall_artinian_point_eq (on : Th.IsPointOfSheet x) (Φ Ψ : ∀ (B : Type) [CommRing B], Pt O (S.Tor (n + 1)) B → B)
    (nat : ∀ {B D : Type} [CommRing B] [IsLocalRing B] [CommRing D] [IsLocalRing D] y (g : B →+* D), Like Th x y → Like Th x (y.map g) →
      Φ D (y.map g) = g (Φ B y) ∧ Ψ D (y.map g) = g (Ψ B y))
    (H : ∀ {B : Type} [CommRing B] [IsLocalRing B] [IsArtinianRing B] y, Like Th x y → Φ B y = Ψ B y) : Φ R x = Ψ R x := by
  obtain ⟨B, _, _, _, u : Pt O (S.Tor (n + 1)) B, g, _, inj, cp, rfl : x = u.map g⟩ := AdicCompletionLimits.exists_noeth on.near.complete
  have nr : S.Near u := ⟨cp, u.centre_map g ▸ on.near.seed⟩
  have l : Like Th (u.map g) u := ⟨⟨nr, (Ideal.map_eq_bot_iff_of_injective inj).1 (((P.atLevel hS _).sheet_map u g nr on.near).symm.trans on.eq_bot)⟩,
    (u.centre_map g).symm, fun _ => (map_eq_zero_iff g inj).1⟩
  obtain ⟨a, b⟩ := nat u g l ⟨on, rfl, le_rfl⟩
  rw [a, b]
  refine congrArg g (AdicCompletionLimits.eq_of_artinian_localHom fun D _ _ _ q _ => ?_)
  obtain ⟨a, b⟩ := nat u q l (l.map P hS q)
  rw [← a, ← b, H _ (l.map P hS q)]

variable (on : Th.IsPointOfSheet x) (hθ : Reduces θ) (hθ' : Reduces θ') (le : S.DeepLE T) (le' : S'.DeepLE T') (hγ : Axis T γ) (hγ' : Axis T' γ) (hf : IsTestFn T f)
  (τ : S'.Tor (n + 1) →ₜ* S.Tor (n + 1)) (φ : T'.LevelClassGroup →ₜ* T.LevelClassGroup) (r : F'.G → F.G) (hr : ∀ g, φ (T'.toCl g) = T.toCl (r g) ∧ γ g = γ (r g))
  (ef : ∀ g : F'.G, f' g = f (r g)) (hs : x.centre ≤ 𝔰) (hs' : (x.pull τ).centre ≤ 𝔰')
  (on' : ∀ {B : Type} [CommRing B] [IsLocalRing B] {y : Pt O (S.Tor (n + 1)) B}, Like Th x y → Th.IsPointOfSheet (y.pull τ))
include on hθ hθ' le le' hγ hγ' hf hr ef hs hs' on'

theorem mass_pull (H : ∀ {B : Type} [CommRing B] [IsLocalRing B] [IsArtinianRing B] (v : Pt O (S.Tor (n + 1) × T.LevelClassGroup) B), Like Th x v.fst →
      tors O _ ≤ RingHom.ker v.snd → Associated (θ'.val T' (v.pull (τ.prodMap φ))) (θ.val T v)) :
    mass T' γ j f' θ' (x.pull τ) = mass T γ j f θ x := by
  obtain ⟨U, hU⟩ := id hf
  obtain ⟨k, e⟩ := exists_bar hU
  obtain ⟨c, hc⟩ := id hγ
  have hc' := axisBy hc hγ' φ fun g => ⟨_, hr g⟩
  have e' (g : F'.G) : f' g = k (φ (T'.toCl g)) := by rw [ef, e, (hr g).1]
  have o' {B : Type} [CommRing B] [IsLocalRing B] {y : Pt O _ B} (l : Like Th x y) := (on' l).near.over ((l.pull τ).trans_le hs')
  refine eq_of_forall_artinian_point_eq P hS on (fun _ _ y => mass T' γ j f' θ' (y.pull τ)) (fun _ _ => mass T γ j f θ) (fun y g a b =>
    ⟨mass_map hθ' le' (o' a) hγ' ⟨_, testBy φ hU.tors k e'⟩ g (o' b), mass_map hθ le (a.over_of_like hs) hγ hf g (b.over_of_like hs)⟩) fun y l => ?_
  obtain ⟨_, _⟩ := isLocalRing_and_isArtinianRing_monoidAlgebra_quotient (l.over_of_like hs) U
  beta_reduce
  rw [mass_lin hθ' le' hc' (o' l) φ hU.tors k e', mass_self hθ le hc (l.over_of_like hs) hU.tors k e, fin_pull,
    (cut hθ' le' hc' ((y.fin U).pull (τ.prodMap φ)) (by rw [fst_pull, fin_fst, Pt.map_pull]; exact over_map (o' l) _)).pull.eq
      (cut hθ le hc _ (fin_fst y U ▸ over_map (l.over_of_like hs) _)) (fin_tors y hU.tors)
      fun B _ _ _ g v e => H v (by rw [e, fin_fst, Pt.map_map]; exact l.map P hS _)]

open BaseChange₃.CharacterTwistNorm in
theorem mass_norm {U : OpenSubgroup T.LevelClassGroup} (hU : TestBy T f U) (χ : T.LevelClassGroup ⧸ U.toSubgroup →* Multiplicative (ZMod p))
    {f₀ : 𝔾 p → ℤ} (e₀ : ∀ g : F.G, f₀ g = if χ (T.toCl g) = 1 then f g else 0)
    (H : ∀ {B : Type} [CommRing B] [IsLocalRing B] [IsArtinianRing B] (v : Pt O (S.Tor (n + 1) × T.LevelClassGroup) B), Like Th x v.fst →
      tors O _ ≤ RingHom.ker v.snd → ∀ (z : B) (η : T.LevelClassGroup →* Bˣ), ∑ i ∈ .range p, z ^ i = 0 → (∀ a, (η a : B) = z ^ (χ a).toAdd.val) →
      Associated (θ'.val T' (v.pull (τ.prodMap φ))) (∏ i ∈ .range p, θ.val T (v.twist ((η ^ i).comp (.snd _ _))))) :
    mass T' γ j f' θ' (x.pull τ) = p * mass T γ j f₀ θ x := by
  obtain ⟨k, e⟩ := exists_bar hU
  obtain ⟨c, hc⟩ := id hγ
  have hc' := axisBy hc hγ' φ fun g => ⟨_, hr g⟩
  have e' (g : F'.G) : f' g = k (φ (T'.toCl g)) := by rw [ef, e, (hr g).1]
  simp only [e] at e₀
  have o' {B : Type} [CommRing B] [IsLocalRing B] {y : Pt O _ B} (l : Like Th x y) := (on' l).near.over ((l.pull τ).trans_le hs')
  refine eq_of_forall_artinian_point_eq P hS on (fun _ _ y => mass T' γ j f' θ' (y.pull τ)) (fun _ _ y => p * mass T γ j f₀ θ y) (fun y g a b =>
    ⟨mass_map hθ' le' (o' a) hγ' ⟨_, testBy φ hU.tors k e'⟩ g (o' b), by
      simp [mass_map hθ le (a.over_of_like hs) hγ ⟨_, testBy (.id _) hU.tors (fun a => if χ a = 1 then k a else 0) e₀⟩ g (b.over_of_like hs)]⟩) fun {A} _ _ _ y l => ?_
  obtain ⟨_, _⟩ := isLocalRing_and_isArtinianRing_monoidAlgebra_quotient (l.over_of_like hs) U
  beta_reduce
  rw [mass_lin hθ' le' hc' (o' l) φ hU.tors k e', mass_self hθ le hc (l.over_of_like hs) hU.tors (fun a => if χ a = 1 then k a else 0) e₀, fin_pull]
  suffices psum j (θ'.weier (c.comp φ) ((y.fin U).pull (τ.prodMap φ))) =
      lin A (fun a => MonoidAlgebra.of A _ a * if χ a = 1 then (p : MonoidAlgebra A _) else 0) (psum j (θ.weier c (y.fin U))) by
    rw [this]
    induction psum j (θ.weier c (y.fin U)) using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp only [map_add, a, b, mul_add]
    | single a r => by_cases h : χ a = 1 <;> simp [h, MonoidAlgebra.natCast_def]; ring
  refine eq_of_roots (p := p) fun B _ _ _ g z hz => ?_
  have lU : Like Th x (y.fin U).fst := fin_fst y U ▸ l.map P hS _
  have o := lU.over_of_like hs
  have o₂ := (fst_pull (y.fin U) τ φ).symm ▸ o' lU
  have hp := eis_max (over_map o g) (ArtinAllFields.Sheet.LevelChange₄.p_mem_map _)
  have ch := coe_chrOf (c := χ) (BaseChange₃.CharacterTwistNorm.pow_eq_one hz)
  have z1 : residue B z = 1 := by
    have : CharP (ResidueField B) p := ArtinAllFields.Sheet.IsCoord.charP_residue hp
    exact frobenius_inj _ p (by rw [frobenius_def, ← map_pow, BaseChange₃.CharacterTwistNorm.pow_eq_one hz, map_one, map_one])
  let η := (chrOf z χ).comp (QuotientGroup.mk' U.toSubgroup)
  have sm (i : ℕ) (a) : ((η ^ i).comp (.snd (S.Tor (n + 1)) _) a : B) - 1 ∈ maximalIdeal B := (residue_eq_zero_iff _).1 (by simp only [η]; simp [ch, z1])
  have ex (i : ℕ) : ∃ σ : MonoidAlgebra A (T.LevelClassGroup ⧸ U.toSubgroup) →+* B, ∀ a r, σ (.single a r) = g (.single a r) * (z ^ (χ a).toAdd.val) ^ i :=
    ⟨MonoidAlgebra.liftNCRingHom (g.comp (algebraMap A _)) (g.toMonoidHom.comp (MonoidAlgebra.of A _) * (Units.coeHom B).comp (chrOf z χ) ^ i)
      fun _ _ => .all _ _, fun a r => by simp [ch, ← mul_assoc, ← g.map_mul, -map_mul]⟩
  choose σ hσ using ex
  have tw (i) : (y.fin U).map (σ i) = ((y.fin U).map g).twist ((η ^ i).comp (.snd _ _)) := by
    have : (residue B).comp (σ i) = (residue B).comp g := MonoidAlgebra.ringHom_ext (by simp [hσ]) (by simp [hσ, z1])
    refine Pt.ext_of_sub_mem (maximalIdeal B) hp (fun μ => Ideal.Quotient.eq.1 ((RingHom.congr_fun this _).trans
      (Ideal.Quotient.eq.2 (((y.fin U).map g).twist_sub_mem (sm i) μ)).symm)) (MonoidHom.ext fun a => Units.ext ?_)
    rw [Pt.chr_twist _ ⟨_, inferInstance, hp, sm i⟩]
    simp [fin_chr, hσ, η, ch]
  have ct (i) := (cut hθ le hc (((y.fin U).map g).twist ((η ^ i).comp (.snd _ _))) (by rw [fst_twist]; exact over_map o g)).twist hp (sm i)
  rw [← psum_map g (cut hθ' le' hc' _ o₂).monic, ← weier_map hθ' le' hc'.axis o₂ g (over_map o₂ g), ← Pt.map_pull,
    (cut hθ' le' hc' (((y.fin U).map g).pull (τ.prodMap φ)) (over_map o₂ g)).pull.eq (.prod ct (.range p))
      (fun _ m => (congrArg g (fin_tors y hU.tors m)).trans g.map_zero), psum_prod fun i => (ct i).monic]
  · simp only [← tw, fun i => weier_map hθ le hc.axis o (σ i) (over_map o _), psum_map _ (cut hθ le hc _ o).monic]
    induction psum j (θ.weier c (y.fin U)) using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp only [map_add, Finset.sum_add_distrib, a, b]
    | single a r =>
      rw [lin_single, ← smul_mul_assoc, MonoidAlgebra.smul_of, map_mul]
      simp [hσ, ← Finset.mul_sum, sum_root hz, apply_ite g]
  · intro D _ _ _ q v e t
    convert H v (by rw [e]; exact (lU.map P hS g).map P hS q) t (q z) ((Units.map q.toMonoidHom).comp η) (by simpa using congrArg q hz)
      (by simp [η, ch]) using 4
    ext; simp

end ArtinAllFields.EisensteinLadder.WeierstrassPowerSums
