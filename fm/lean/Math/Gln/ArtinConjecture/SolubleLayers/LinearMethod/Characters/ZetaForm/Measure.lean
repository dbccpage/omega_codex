import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.CriticalPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Measure
noncomputable section
namespace ArtinSoluble.L.CharacterCase.CharacterZetaForm
open ArtinSoluble.C ArtinSoluble.C.Mix ArtinSoluble.C.Zeta ArtinSoluble.C.Zeta.Flip Filter Topology Ultra Iwasawa
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}

open Cheb in
theorem exists_frob (fx : IsFixedField K.toSubgroup) (hT : IsLevel K T) (g : K.toSubgroup) (n : ℕ → ℕ) :
    ∃ (v : ℕ → QPlace) (s : ℕ → GQ) (h : ofSeq p s ∈ K.toSubgroup), (∀ m, n m < (v m).char) ∧ (∀ᶠ m in NatHyperfilter, Z.IsFrob (fixedGrp K) (v m) (s m)) ∧
      toAbsoluteGalois p (ofSeq p s) = toAbsoluteGalois p g ∧ toCl _ T ⟨_, h⟩ = toCl _ T g := by
  obtain ⟨v, s, hb, hs, H⟩ := chebotarev_seq g.1 ((Cheb.countable_unramOutside hT.toIsPrimeSet).union (Set.countable_range fun z : Qb =>
    fixed p _ (stabilizer_isOpen_of_isIntegral z))) n
  replace H := fun K hK => show (Place.ofSeq p v).I ≤ OpenSubgroup.toSubgroup K ∧ g.1⁻¹ * ofSeq p s ∈ K by
    obtain ⟨M, hM, hI, h⟩ := H K hK
    exact ⟨hI.trans hM, hM (by simpa using inv_mem h)⟩
  obtain ⟨hI, hK⟩ := H K (.inl fun _ _ => inf_le_right)
  have m := (mem_iff_of_near hK).1 g.2
  have hD : (Place.ofSeq p v).Split ⊤ K := Place.IsFrob.D_le (K := ⊤) (Place.isFrob_top.2 (Place.isFrobQ_ofSeq hs)) K.isClosed (inf_le_left.trans hI) m
  have r : (Place.ofSeq p v).resDeg K = 1 := Subgroup.relIndex_eq_one.2 fun x h => Subgroup.mem_sup_left ⟨h, hD ⟨h, trivial⟩⟩
  refine ⟨v, s, m, hb, ?_, ?_, ?_⟩
  · filter_upwards [(Join.fieldSeq fx s).1 m, (Join.fieldSeq fx).resDeg v] with m a b using ⟨a, s m, hs m, by simp [b, r]⟩
  all_goals rw [eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul]
  · exact AlgEquiv.ext fun z => (H _ (.inr ⟨z, rfl⟩)).2
  rw [← cl_coe]
  exact cl_eq_one_of_mem_ramKer ((ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨_, isClosed_ramKer K.toSubgroup T⟩).ge
    (Subgroup.mem_sInf.2 fun U hU => (H ⟨U, hU.1⟩ (.inl fun w hw => (I_le_ramKer _ hw).trans hU.2)).2))

theorem omega_loc (hω : IsBranch ω) (v s) : ω (P.loc v s) = 1 :=
  hω.triv ((P.g v)⁻¹ • B.toZ.place 1) ((Place.char_smul _ _).trans (B.toZ.place_mem 1)) _
    (Place.mem_D.2 (by simp [B.dec_apply, B.dec₀_eq, mul_smul, Place.mem_D.1 (B.toZ.dec_mem_D 1 s)]))

theorem ev_loc (fx : IsFixedField K.toSubgroup) {ψ : Z.Twist K} {k S ψ'} (h : IsAlgSeq B.toZ T ψ k S ψ') (v) :
    ∀ᶠ m in NatHyperfilter, ∀ s, ψ' m (toAbsoluteGalois p (P.loc v s)) = ((ψ (P.loc v s) : Qp p) : ℂ_[p]) := (Join.ev_loc h (toAbsoluteGalois p (P.g v))).mono fun m k s => by
  have e : toAbsoluteGalois p (P.loc v s) = B.toZ.loc (toAbsoluteGalois p (P.g v)) s := by simpa [B.dec_apply, B.dec₀_eq] using (B.toZ.loc_mul_left 1 (toAbsoluteGalois p (P.g v)) s).symm
  have hs : B.toZ.loc (toAbsoluteGalois p (P.g v)) s ∈ fixedGrp K := e ▸ (Join.mem_fixed fx _).2 (P.loc v s).2
  let a : K.toSubgroup := ⟨(ofAbsGaloisRat p (toAbsoluteGalois p (P.g v)))⁻¹ * P.g v, fx _ (by simp)⟩
  rw [e, k ⟨s, hs⟩, show ψ (P.loc v s) = ψ (a * P.loc v s * a⁻¹) by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]]
  refine congrArg (fun x => ((ψ x : Qp p) : ℂ_[p])) (Subtype.ext ?_)
  simpa [a, B.dec_apply, B.dec₀_eq, mul_assoc] using B.toZ.dec_mul_left 1 (toAbsoluteGalois p (P.g v)) s

theorem continuous_unit : Continuous fun x : ℤ_[p]ˣ => algebraMap ℚ_[p] ℂ_[p] (x : ℤ_[p]) :=
  Continuous.comp (Y := ℤ_[p]) ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val) Units.continuous_val

open Cheb (padicCyclotomicCharacter₂) in
theorem hasLim_eps {s : ℕ → GQ} {g : 𝔾 p} (h : toAbsoluteGalois p (ofSeq p s) = toAbsoluteGalois p g) :
    HasLim (fun m => algebraMap ℚ_[p] ℂ_[p] (eps p (ofAbsGaloisRat p (s m)) : ℤ_[p])) (Z.ofZp p (eps p g)) := by
  have l : Tendsto s NatHyperfilter (𝓝 (toAbsoluteGalois p g)) := by rw [← h, toAbsGaloisRat_ofSeq]; exact ((hyperfilter ℕ).map s).le_nhds_lim
  have c : Continuous fun x => algebraMap ℚ_[p] ℂ_[p] (padicCyclotomicCharacter₂ p x : ℤ_[p]) :=
    continuous_unit.comp (map_continuous (padicCyclotomicCharacter₂ p))
  simp only [show ∀ x, eps p x = padicCyclotomicCharacter₂ p (toAbsoluteGalois p x) from fun _ => rfl, toAbsGaloisRat_ofAbsGaloisRat]
  exact hasLim_const_iff.2 ((c.tendsto _).comp l)

variable (W T) in
def den (a b : K.toSubgroup) : Iwasawa W (Cl K.toSubgroup T) := (of W (toCl _ T a) - 1) * (of W (toCl _ T b) - algebraMap W _ (algebraMap ℤ_[p] W (eps p b)))

variable {L : P.Legs t} {E : PField p} [IsFiniteZpModule p (Cl K.toSubgroup T)]

set_option maxHeartbeats 600000 in
theorem exists_mu (h : L.HasVectors z u E) (fx : IsFixedField K.toSubgroup) (hW : Big E W) (hω : IsBranch ω) (hT : IsLevel K T) (un : Z.UnrOut T ω) {v₀} (a b : P.G v₀) :
    ∃ μ : (∀ v, Rec.Pole p (Fin (P.a v))) → Iwasawa W (Cl K.toSubgroup T), ∀ {χ ψ : Z.Twist K} {k S ψ'}, IsPt T χ → (∀ g, (ψ g : Qp p) = (ω g : ℤ_[p]) • (χ g : Qp p)) →
      (halfSystemType B t).Crit k → IsAlgSeq B.toZ T ψ k S ψ' → ∃ e : ℕ → ℂ_[p],
      HasLim e (Mix.ev T W χ (den T W (P.loc v₀ a) (P.loc v₀ b)) / Z.ofZp p (eps p (P.loc v₀ b))) ∧
      ∀ (φ : ∀ v, Rec.Char p (L.𝒢 v)) (l : ∀ v, Rec.Emb p (P.F v) → ℤ), (∀ v s, φ v ((L.A v).gal s) = χ (P.loc v s)) → (∀ v, (L.leg v).Crit (φ v) (l v)) → ∀ j : P.V → ℤ,
      HasLim (fun m => e m * ((u.u k : ℤ) * (halfSystemType B t).val (fixedGrp K) (S m) ∅ (ψ' m))) (Flip.pair (Mix.ev T W χ ∘ μ) fun v => (L.leg v).vec z (φ v) (l v) (j v)) := by
  have hG := Join.fieldSeq fx
  obtain ⟨S₀, hS⟩ := hG.exists_setSeq hT.toIsPrimeSet
  obtain ⟨n₀, h⟩ := h
  obtain ⟨q, f, mf, lt, fr, f1, f2⟩ := exists_frob fx hT (P.loc v₀ a) fun m => n₀ + sSup (QPlace.char '' S₀ m)
  obtain ⟨q', f', mf', lt', fr', f1', f2'⟩ := exists_frob fx hT (P.loc v₀ b) fun m => (q m).char
  obtain ⟨μ₀, hμ₀⟩ := (((Join.ev_isLev fx hT hS).and (fr.and fr')).mono fun m k => h (S₀ m) k.1 (q m) (q' m) (f m) (f' m) (by have := lt m; omega) (lt' m)
    (fun w hw => by have := le_csSup k.1.finite.bddAbove ⟨w, hw, rfl⟩; have := lt m; have := lt' m; omega) k.2.1 k.2.2).choice
  have pm : ∀ g, (ω g : ℤ_[p]) = 1 ∨ (ω g : ℤ_[p]) = -1 := fun g => sq_eq_one_iff.1 (congrArg Units.val (hω.sq g))
  have l : Z.IsLimFn T fun g => Z.ofZp p (ω g) := ⟨⟨fun g a b => by simp only [map_mul ω, mul_comm], fun w hw g i hi => by rw [map_mul ω, un w hw i hi, mul_one]⟩,
    (continuous_algebraMap ℂ_[p] (𝕌 p)).comp (continuous_unit.comp (map_continuous ω))⟩
  obtain ⟨w, w1, w2, w3⟩ := l.exists_seq' hG hS (fun g _ => algebraMap ℚ_[p] ℂ_[p] (ω g : ℤ_[p])) fun g => .const _
  replace w3 : ∀ m x, w m x = 1 ∨ w m x = -1 := fun m x => by obtain ⟨g, e⟩ := w3 m x; rcases pm g with h | h <;> simp [e, h]
  choose μ hμ using fun a => Join.exists_limit (W := W) (μ := fun m => μ₀ m a ∘ₗ LinearMap.mulLeft ℂ_[p] (w m)) hG hT hS hW (by
    filter_upwards [hμ₀, w2] with m k c f hf
    obtain ⟨k1, k2⟩ := k.1 a (w m * f) (Join.isFn₂ c hf continuous_mul)
    refine ⟨fun r h => k1 r fun x hx => ?_, fun h => k2 fun x hx => ?_⟩ <;> rcases w3 m x with e | e <;> simpa [e] using h x hx)
  refine ⟨μ, fun {χ ψ k S ψ'} hχ e cr sq => ⟨fun m => (1 - ψ' m (f m)) * (1 - ψ' m (f' m) / algebraMap ℚ_[p] ℂ_[p] (eps p (ofAbsGaloisRat p (f' m)) : ℤ_[p])), ?_, fun φ l hφ hl j => ?_⟩⟩
  · have k : ∀ {f a} (m : ofSeq p f ∈ K.toSubgroup), toAbsoluteGalois p (ofSeq p f) = toAbsoluteGalois p (P.loc v₀ a) → toCl _ T ⟨_, m⟩ = toCl _ T (P.loc v₀ a) →
        HasLim (fun m => ψ' m (f m)) (Mix.ev T W χ (of W (toCl _ T (P.loc v₀ a)))) := fun {f a} m e1 e2 => by
      have o := hω.fixed (⟨_, m⟩ / P.loc v₀ a) ((map_div _ _ _).trans (div_eq_one.2 e1))
      rw [map_div, omega_loc hω, div_one] at o
      have := sq.lim f m
      simp only [e, o, Units.val_one, one_smul] at this
      rwa [← e2, hχ.ev_of hT]
    have n := ((eps p (P.loc v₀ b)).isUnit.map (Z.ofZp p)).ne_zero
    simp only [div_eq_mul_inv]
    refine (congrArg (HasLim _) ?_).mpr ((HasLim.one.sub (k mf f1 f2)).mul (HasLim.one.sub ((k mf' f1' f2').mul ((hasLim_eps f1').inv n))))
    rw [den, map_mul, map_sub, map_sub, map_one, AlgHom.commutes, Mix.Coef.zp]
    field_simp; ring
  have eS := sq.level.unique hS
  have fn : ∀ᶠ m in NatHyperfilter, Z.IsFn (fixedGrp K) (S₀ m) (ψ' m) := by filter_upwards [eS, sq.alg] with m a b using a ▸ Join.isFn_char b.1
  have back : ∀ g, Mix.emb (χ g : Qp p) = Z.ofZp p (ω g) * Mix.emb (ψ g : Qp p) := fun g => by rcases pm g with h | h <;> simp [e, h]
  have le : ∀ g, ‖Mix.emb (ψ g : Qp p)‖ < 2 := fun g => by
    rw [PointsOnArcs.norm_emb]; rcases pm g with h | h <;> simpa [e, h] using (PointsOnArcs.le_one (hχ.pro g)).trans_lt one_lt_two
  have pro : ∀ g, ‖Mix.emb (ψ g : Qp p) ^ 2 - 1‖ < 1 := fun g => by
    rw [← map_pow, PointsOnArcs.emb_sub, e, Algebra.smul_def, mul_pow, ← map_pow, sq_eq_one_iff.2 (pm g), map_one, one_mul, pow_two]
    exact PointsOnArcs.near_mul le_rfl (hχ.pro g) (hχ.pro g)
  refine (Join.hasLim_pair _ (μ := fun m a => μ₀ m a (ψ' m)) ?_ fun a => (hμ a χ (fun m => w m * ψ' m) hχ (fun s h => by simp only [back]; exact (w1 s h).mul (sq.lim s h))
    ((w2.and fn).mono fun _ h => Join.isFn₂ h.1 h.2 continuous_mul)).congr (.of_forall fun m => congrArg (μ₀ m a) (funext fun x => ?_))).congr ?_
  · filter_upwards [hμ₀, fn, Join.ev_le hG sq.lim le] with m a b c x using (a.1 x _ b).1 _ c
  · rcases w3 m x with e | e <;> simp [e]
  filter_upwards [hμ₀, eS, sq.alg, eventually_all.2 (ev_loc (P := P) fx sq), Z.los_eventually_forall (Q := fun _ x => x ∈ fixedGrp K) (P := fun m x => ‖ψ' m x ^ 2 - 1‖ < 1)
    fun s hs => (((sq.lim s ((hG s).2 hs)).pow 2).sub .one).eventually_lt (pro _)] with m a b c d x
  rw [b] at c ⊢
  refine a.2 _ k φ l j c.1 x c.2 cr (fun v s => ?_) hl
  rw [d, e, omega_loc hω, Units.val_one, one_smul, ← hφ]; rfl

theorem exists_critical_weights (hK : Ground B K) {χ : Z.Twist K} {k} (h : CharacterCase.Crit B T t χ k) {v} {φ : Rec.Char p (L.𝒢 v)} (e : ∀ s, φ ((L.A v).gal s) = χ (P.loc v s)) :
    ∃ l, (L.leg v).Crit φ l ∧ (∀ i, l (Rec.emb _ (P.s v t i)) = k (P.emb t ⟨v, i⟩)) ∧ ∀ τ, ∃ g, l τ = k g := by
  obtain ⟨ψ, l, h1, h2, h3⟩ := h.exists_local hK v (L.A v)
  obtain rfl : φ = ψ := DFunLike.ext _ _ ((L.A v).gal_surj.forall.2 fun s => (e s).trans (h1 s).symm)
  have on : Function.Surjective fun x : Bool × _ => Rec.emb (P.F v) (P.s v x.1 x.2) := (Rec.emb_surjective _).forall.2 fun s =>
    ((P.list v).bij.2 (s.toAlgHom.comp (P.F v).val)).imp fun _ => congrArg (IsScalarTower.toAlgHom ℚ_[p] (Qp p) ℂ_[p]).comp
  refine ⟨l, ⟨h2, on.forall.2 fun x => ?_⟩, fun i => (h3 t i).1, on.forall.2 fun x => ⟨_, (h3 _ _).1⟩⟩
  rw [(h3 _ _).1, (h3 _ _).2]
  exact ⟨fun e => ⟨x.2, by rw [e]; rfl⟩, fun ⟨j, e⟩ => congrArg Prod.fst ((P.list v).bij.1 (a₁ := x) (a₂ := (t, j))
    (AlgHom.ext fun y => (algebraMap (Qp p) ℂ_[p]).injective (DFunLike.congr_fun e y).symm))⟩

theorem crit_eta (hK : Ground B K) {χ : Z.Twist K} (h : CharacterCase.Crit B T t χ ((half B t).indicator 1)) {v} {φ : Rec.Char p (L.𝒢 v)}
    (e : ∀ s, φ ((L.A v).gal s) = χ (P.loc v s)) : (L.leg v).Crit φ ((Set.range (Rec.emb (L.leg v).K ∘ (L.leg v).s)).indicator 1) := by
  classical
  obtain ⟨l, c, -, k⟩ := exists_critical_weights hK h e
  refine (congrArg _ (funext fun τ => ?_)).mp c
  obtain ⟨g, e⟩ := k τ
  rw [Set.indicator_apply, if_congr (c.2 τ).symm rfl rfl, e]
  by_cases h : g ∈ half B t <;> simp [h]

theorem exists_omega (ω : K.toSubgroup →ₜ* ℤ_[p]ˣ) (χ : Z.Twist K) : ∃ ψ : Z.Twist K, ∀ g, (ψ g : Qp p) = (ω g : ℤ_[p]) • (χ g : Qp p) :=
  ⟨ContinuousMonoidHom.comp ⟨Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom, Continuous.units_map _ ((continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val)⟩ ω * χ,
    fun g => (Algebra.smul_def (ω g : ℤ_[p]) (χ g : Qp p)).symm⟩

set_option maxHeartbeats 400000 in
theorem exists_theta (h : L.HasVectors z u E) (hK : Ground B K) (hW : Big E W) (le : ∀ v, Rec.CompletedUnramifiedIntegers p (P.F v) ≤ Rec.CompletedUnramifiedIntegers p E) (hω : IsBranch ω) (hT : IsLevel K T)
    (un : Z.UnrOut T ω) {v₀} (a b : P.G v₀) {inc : ∀ v, L.𝒢 v →ₜ* Cl K.toSubgroup T} (hi : ∀ v s, inc v ((L.A v).gal s) = toCl _ T (P.loc v s))
    (ret : ∀ v, Cl K.toSubgroup T →ₜ* L.𝒢 v) (r1 : ∀ v a, ret v (inc v a) = a) (r0 : ∀ v w, v ≠ w → ∀ a, ret v (inc w a) = 1)
    {n : P.V → ℕ} {α : ∀ v, Fin (n v) → Rec.Char p (L.𝒢 v) → Rec.M p (Fin (P.a v))} (fam : ∀ v l, Rec.IsFam (Rec.CompletedUnramifiedIntegers p (P.F v)) (α v l)) :
    ∃ θ : (∀ v, Fin (n v)) → Iwasawa W (Cl K.toSubgroup T), ∀ {χ ψ : Z.Twist K} {k S ψ'} {φ : Rec.Char p (Cl K.toSubgroup T)}, IsPt T χ →
      (∀ g, (ψ g : Qp p) = (ω g : ℤ_[p]) • (χ g : Qp p)) → (halfSystemType B t).Crit k → IsAlgSeq B.toZ T ψ k S ψ' → (∀ x, φ (toCl _ T x) = χ x) →
      Mix.ev T W χ (den T W (P.loc v₀ a) (P.loc v₀ b)) ≠ 0 → ∀ (l : ∀ v, Rec.Emb p (P.F v) → ℤ) (d : ∀ v, Fin (n v) → ℂ_[p]) (f c : P.V → ℂ_[p]),
      (∀ v, (L.leg v).Crit (φ.comp (inc v)) (l v)) → (∀ v, f v • ∑ i, d v i • α v i (φ.comp (inc v)) - c v • (L.leg v).vec z (φ.comp (inc v)) (l v) 0 ∈
        (L.G v).cob (L.U v) (Rec.Char.on (φ.comp (inc v)) (L.A v).art (L.U v).π)) →
      ∃ y, HasLim (fun m => (u.u k : ℤ) * (halfSystemType B t).val (fixedGrp K) (S m) ∅ (ψ' m)) y ∧
        algebraMap ℂ_[p] _ (∏ v, f v) * ∑ i, Mix.ev T W χ (θ i) * algebraMap ℂ_[p] _ (∏ v, d v (i v)) =
          algebraMap ℂ_[p] _ (∏ v, c v) * Mix.ev T W χ (den T W (P.loc v₀ a) (P.loc v₀ b)) * y := by
  obtain ⟨μ, key⟩ := exists_mu h hK.fixed hW hω hT un a b
  obtain ⟨η, hη⟩ := exists_crit t hK hT
  obtain ⟨η', eη⟩ := PointsOnArcs.descend hη.toIsPt
  have loc : ∀ {χ : Z.Twist K} {φ : Rec.Char p (Cl K.toSubgroup T)}, (∀ x, φ (toCl _ T x) = χ x) → ∀ v s, φ.comp (inc v) ((L.A v).gal s) = χ (P.loc v s) :=
    fun {_ φ} e v s => (congrArg φ (hi v s)).trans (e _)
  have M := Flip.exists_measure (W := W) z L.leg (fun v c hc => (hW fun _ => ⟨c, le v hc⟩).imp fun _ h => h.unique (.const c)) inc (fun v => (ret v).toContinuousMap)
    (fun v a x => (map_mul (ret v) _ _).trans (congrArg (· * _) (r1 v a))) (fun v w a x n => (map_mul (ret v) _ _).trans (mul_eq_right.2 (r0 v w n a)))
    (fun _ => 1) (fun _ => .inl rfl) μ η'
  simp only [one_mul] at M
  obtain ⟨ν, h1, h2⟩ := M (fun v => crit_eta hK hη (loc eη v)) fun φ f fin hf => by
    obtain ⟨ξ, hξ, fin, e⟩ := PointsOnArcs.exists_twist (χ := (1 : Z.Twist K)) (T := T) ⟨fun _ _ _ _ => rfl, fun _ => by simp⟩ (.id _) _ fin
    have c := hη.mul hK hT hξ (by simpa using fin)
    have e' : ∀ x, φ (toCl _ T x) = (η * ξ) x := fun x => show _ = η x * ξ x by
      rw [e, ← eη]; exact ((congrArg (_ * ·) (one_mul _)).trans (mul_div_cancel (η' _) (φ _))).symm
    obtain rfl := c.toIsPt.eq_ev hT f fun x => by rw [hf, e']; rfl
    obtain ⟨ψ, eψ⟩ := exists_omega ω (η * ξ)
    obtain ⟨pt, cr, S, ψ', sq⟩ := (crit_iff hK hT hω un eψ).1 c
    obtain ⟨_, -, k⟩ := key pt eψ cr sq
    replace k := k _ _ (loc e') fun v => crit_eta hK c (loc e' v)
    exact ⟨_, fun j => (k 0).unique (k j)⟩
  choose θ hθ using fun l : ∀ v, Fin (n v) => h1 (fun v => α v (l v)) fun v => fam v _
  refine ⟨fun i => algebraMap W _ (algebraMap ℤ_[p] W (eps p (P.loc v₀ b))) * θ i, fun {χ ψ k S ψ' φ} hχ eψ cr sq e d0 l d f c hl h => ?_⟩
  have isEv : Flip.IsEv φ (Mix.ev T W χ) := (toCl_surjective _ _).forall.2 fun x => by rw [hχ.ev_of hT, e]; rfl
  obtain ⟨F, e1, e2, e3⟩ := h2 φ _ isEv
  have eq := Join.multi_congr F e2 h
  rw [F.map_smul_univ, F.map_sum] at eq
  simp only [F.map_smul_univ] at eq
  obtain ⟨s, hs, lim⟩ := key hχ eψ cr sq
  have n := ((eps p (P.loc v₀ b)).isUnit.map (Z.ofZp p)).ne_zero
  refine ⟨_, ((hs.inv (div_ne_zero d0 n)).mul (lim _ l (loc e) hl fun _ => 0)).congr ((hs.tendsto_norm.eventually_ne (norm_ne_zero_iff.2 (div_ne_zero d0 n))).mono
    fun m h => inv_mul_cancel_left₀ (norm_ne_zero_iff.1 h) _), ?_⟩
  rw [inv_div, mul_assoc, ← mul_assoc _ (_ / _), mul_div_cancel₀ _ d0, ← e3 l hl]
  simp only [map_mul, AlgHom.commutes, Mix.Coef.zp, mul_assoc, ← Finset.mul_sum]
  rw [mul_left_comm, mul_left_comm _ (Z.ofZp p _)]
  refine congrArg (_ * ·) (Eq.trans (congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)) eq)
  rw [hθ i φ _ isEv, ← e1, mul_comm]; rfl

end ArtinSoluble.L.CharacterCase.CharacterZetaForm
