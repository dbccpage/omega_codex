import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Sequences
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.FiniteOrderSequences
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FlippedFunctions
noncomputable section
namespace ArtinSoluble.C.Mix.AlgebraicSequences₂
open Z Filter Topology Ultra
open PadicHodge (Qp)
open P (toPadicComplex₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K L : LimitField p} {S T : Set (Place p)} {χ ψ : Twist L}
  {X Y : ℕ → GQ → ℂ_[p]} {k l : GQ → ℤ} {S' T' : ℕ → Set QPlace}

theorem isPadicAvatar_of_isTwist {α β : Z.Form} {χ ψ} (a : α.IsPadicAvatar B.ι ψ) (t : α.IsTwist B.ι χ β) (n : β.N = α.N) : β.IsPadicAvatar B.ι (ψ * χ) := by
  obtain ⟨_, e, -, d, -⟩ := t.alg
  have c := a.char
  rw [e] at d
  refine ⟨n.trans a.rank, ?_, ?_⟩ <;> rw [t.field]
  · exact { cont := c.cont.mul d.cont, one := by simp [c.one, d.one], unr := fun _ n => (n trivial).elim,
            mul := fun a x b y => by simp only [Pi.mul_apply, c.mul a x b y, d.mul a x b y]; ring }
  · exact (a.frob.and t.frob).mono fun v k φ f => by simp [k.1 φ f, k.2 φ f, mul_assoc]

theorem mono (h : IsAlgSeq B S χ k S' X) (t : IsSetSeq T T') (le : S ⊆ T) : IsAlgSeq B T χ k T' X :=
  ⟨t, h.lim, (h.alg.and (h.level.subset t le)).mono fun _ ⟨⟨c, a⟩, s⟩ => ⟨{ c with unr := fun v n => c.unr v (mt (@s v) n) }, a⟩, h.const⟩

theorem mul (h : IsAlgSeq B S χ k S' X) (h' : IsAlgSeq B S ψ l T' Y) : IsAlgSeq B S (χ * ψ) (k + l) S' fun m => X m * Y m := by
  obtain ⟨a, a0, x, hx⟩ := h.const
  obtain ⟨b, b0, y, hy⟩ := h'.const
  refine ⟨h.level, fun s m => (congrArg _ (map_mul emb _ _)).mpr ((h.lim s m).mul (h'.lim s m)), ?_, a * b, mul_pos a0 b0, x ^ b * y ^ a,
    (hx.and hy).mono fun m e g k => by simp only [Pi.mul_apply, Pi.pow_apply, ← e.1 g k, ← e.2 g k]; ring⟩
  filter_upwards [h.alg, (mono h' h.level le_rfl).alg] with m ⟨c, a⟩ ⟨d, b⟩
  exact ⟨{ cont := c.cont.mul d.cont, one := by simp [c.one, d.one], unr := fun v n i x y => by simp [c.unr v n i x y, d.unr v n i x y],
           mul := fun a x b y => by simp only [Pi.mul_apply, c.mul a x b y, d.mul a x b y]; ring }, a.mul b⟩

theorem res (h : IsAlgSeq B S χ k S' X) (le : K ≤ L) (fixed : IsFixedField K.toSubgroup) : IsAlgSeq B S (χ.comp (Z.incl le)) k S' X :=
  have l : fixedGrp K ≤ fixedGrp L := fun _ m => le m
  let ⟨n, n0, x, e⟩ := h.const
  ⟨h.level, fun s m => h.lim s (le m), h.alg.mono fun _ ⟨c, a⟩ =>
    ⟨{ cont := c.cont.mono l, one := c.one, unr := fun v n i x => c.unr v n i (l x), mul := fun a x b y => c.mul a (l x) b (l y) },
      a.res l (MixedFunctionalEquation.isOpen_fixed fixed)⟩, n, n0, x, e.mono fun _ e g m => e g (l m)⟩

theorem tendsto (h : IsAlgSeq B S χ k S' X) (s) (m : ofSeq p s ∈ L.toSubgroup) : Tendsto (fun m => X m (s m)) NatHyperfilter (𝓝 (toPadicComplex₂ (χ ⟨_, m⟩).1)) :=
  tendsto_sub_nhds_zero_iff.1 (hasLim_zero_iff.1 (sub_self (emb (χ ⟨_, m⟩).1) ▸ (h.lim s m).sub (.const (toPadicComplex₂ (χ ⟨_, m⟩).1))))

variable (fixed : IsFixedField L.toSubgroup)
include fixed

theorem pow (h : IsAlgSeq B S χ k S' X) : ∃ n, 0 < n ∧ ∀ᶠ m in NatHyperfilter, ∀ g : L.toSubgroup, X m (toAbsoluteGalois p g) ^ n = toPadicComplex₂ (χ g).1 ^ n := by
  obtain ⟨n, n0, x, e⟩ := h.const
  refine ⟨n, n0, (e.and h.alg).mono fun m ⟨q, _, a⟩ => ?_⟩
  obtain ⟨f, c, hf⟩ := AtZero.exists_hom fixed (AtZero.isChar a)
  refine (Dense.preimage (denseRange_ofSeq p) (f := (Subtype.val : L.toSubgroup → _)) L.isOpen.isOpenMap_subtype_val).induction ?_
    (isClosed_eq ((c.congr hf).pow n) ((MixedFunctionalEquation.continuous_cc χ).pow n))
  rintro ⟨_, i⟩ ⟨s, rfl⟩
  exact tendsto_nhds_unique_of_eventuallyEq ((AtZero.lim_seq fixed (AtZero.isChar a) i).pow n) ((tendsto h s i).pow n)
    ((e.and ((MixedFunctionalEquation.fieldSeq fixed s).1 i)).mono fun _ k => (q _ k.2).trans (k.1 _ k.2).symm)

theorem wt (h : IsAlgSeq B S χ k S' X) (g) : B.wt χ g = k g := by
  obtain ⟨n, n0, e⟩ := pow fixed h
  obtain ⟨m, e, -, a⟩ := (e.and h.alg).exists
  obtain ⟨o, ν, c, w, q⟩ := PadicHeckeCharacter.isAlg_iff.1 a
  rw [B.wt_def]
  refine (P.wtHom_congr ((B.ev_dec_mem L g).mono fun s i => mul_left_cancel₀ (Nat.cast_ne_zero.2 n0.ne') ?_)).trans (w g).wtHom_eq
  have := e ⟨_, i⟩
  rw [B.toAbsoluteGalois_decomposition_eq_local, ← q (B.loc g s) i, ← map_pow, ← map_pow] at this
  change _ * P.padicLogarithm (B.locChar χ g s).1 = _
  rw [B.locChar_eq χ i, ← P.plog_pow (P.Log.norm_char χ _), ← toPadicComplex₂.injective this, P.plog_pow (PadicHeckeCharacter.char_norm (g := B.loc g s) o c i)]

variable (B) in
theorem of_fin (t : IsSetSeq T T') (u : UnrOut T χ) (f : IsOfFinOrder χ) : ∃ X, IsAlgSeq B T χ 0 T' X := by
  obtain ⟨n, n0, e⟩ := PointsOnArcs.fin_iff.1 f
  replace e : ∀ g, MixedFunctionalEquation.cc χ g ^ n = 1 := fun g => by rw [← map_pow, MixedFunctionalEquation.cc_eq_one, map_pow, e]
  obtain ⟨X, c, q⟩ := exists_charSeq (MixedFunctionalEquation.cc χ) ((IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    AtZero.root_eq n0 (.of_forall e) ((MixedFunctionalEquation.continuous_cc χ).tendsto g)) (fun w a g b => MixedFunctionalEquation.cc_eq_one.2 (u w a g b)) (MixedFunctionalEquation.fieldSeq fixed) t
  have pw : ∀ᶠ m in NatHyperfilter, ∀ g ∈ fixedGrp L, X m g ^ n = 1 := los_eventually_forall fun s i => (q s ⟨_, (MixedFunctionalEquation.fieldSeq fixed s).2 i⟩ rfl).mono fun _ k => by rw [k, e]
  exact ⟨X, t, fun s i => (HasLim.const (MixedFunctionalEquation.cc χ ⟨_, i⟩)).congr (EventuallyEq.symm (q s ⟨_, i⟩ rfl)), (c.and pw).mono fun m ⟨c, e⟩ =>
    ⟨c, .of_finite (MixedFunctionalEquation.isOpen_fixed fixed) { c with unr := fun _ n => (n trivial).elim } n0 e⟩, n, n0, 1, pw⟩

theorem of_fixed {α} (a : IsAlg B (fixedGrp L) α k) (t : IsSetSeq T T') (c : ∀ᶠ m in NatHyperfilter, Z.IsChar (fixedGrp L) (T' m) α) :
    ∃ ψ : Twist L, (∀ g, toPadicComplex₂ (ψ g).1 = α (toAbsoluteGalois p g)) ∧ IsAlgSeq B T ψ k T' fun _ => α := by
  obtain ⟨μ, e, -⟩ := a.wt
  obtain ⟨f, cf, ef⟩ := AtZero.exists_hom fixed (AtZero.isChar a)
  replace e : ∀ g : L.toSubgroup, toPadicComplex₂ (μ (toAbsoluteGalois p g)).1 = f g := fun g => (e _ (AtZero.mem_fixed fixed g)).trans (ef g).symm
  obtain ⟨η, k⟩ : ∃ η : Twist L, ∀ g, η g = μ (toAbsoluteGalois p g) :=
    let η : L.toSubgroup →* (Qp p)ˣ := .mk' (fun g => μ (toAbsoluteGalois p g)) fun x y => Units.ext (toPadicComplex₂.injective (by rw [Units.val_mul, toPadicComplex₂.map_mul, e, e, e, map_mul]))
    ⟨⟨η, Continuous.of_coeHom_comp (f := η) (AtZero.iso.comp_continuous_iff.1 (cf.congr fun g => (e g).symm))⟩, fun _ => rfl⟩
  simp only [← k, ef] at e
  refine ⟨η, e, t, fun s i => ?_, c.mono fun _ c => ⟨c, a⟩, 1, one_pos, α, .of_forall (by simp)⟩
  change HasLim _ (algebraMap ℂ_[p] _ (toPadicComplex₂ (η ⟨_, i⟩).1))
  rw [e]
  simpa using (hasLim_zero_iff.2 (tendsto_sub_nhds_zero_iff.2 (AtZero.lim_seq fixed (AtZero.isChar a) i))).add (.const (α (toAbsoluteGalois p (ofSeq p s))))

end ArtinSoluble.C.Mix.AlgebraicSequences₂
