import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.DeepGammaFactors

noncomputable section
namespace ArtinSoluble.L.Fam.FamilyFunctionalEquation
open Filter Topology
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k l : GQ → ℤ}
  {L : LimitField p} [B.Over L.toSubgroup] {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {X : Z.Family B.toZ L A} {S T : Set (Place p)} [lev : Fact (IsLevel L.toSubgroup S)]
  [lev' : Fact (IsLevel L.toSubgroup T)] {ν χ ψ : Ch L} {c : 𝔾 p} {χ' : ℕ → GQ → ℂ_[p]} {o : ℕ → Form}
open Ultra
open C.Mix.MixedFunctionalEquation renaming sq → sets
open C.Mix.MixedFunctionalEquation (sq_spec sq_eq)

variable (χ ψ) in
def Dual (h : ∀ g ∈ L, c * g * c⁻¹ ∈ L) : Prop := ∀ g : L.toSubgroup, C.cyc p (toAbsoluteGalois p g) = (Ch.conj (L₁ := L) χ c h * ψ) g

theorem Dual.lift {h} (d : Dual (c := c) χ ψ h) (li : IsLift B χ χ' k) {c'} (e : c⁻¹ * ofSeq p c' ∈ L) :
    IsLift B ψ (fun m g => (χ' m (c' m * g * (c' m)⁻¹))⁻¹ * C.cyc p g) fun g => -k (g * (toAbsoluteGalois p c)⁻¹) + 1 := by
  have := ((li.conj c h c' e).zpow (-1)).mul ((hasWt_cyc (B := B) B.E.isOpen).isLift le_rfl fun g => ⟨Base.Over.le_E (B := B) g.2, d g⟩)
  rwa [zpow_neg_one, zpow_neg_one, inv_mul_cancel_left, neg_one_smul] at this

theorem crit_dual (h₀ : c ∉ B.E₀) (h : Crit B W t k) : Crit B W t fun g => -k (g * (toAbsoluteGalois p c)⁻¹) + 1 := by
  have e (g) : g * (toAbsoluteGalois p c)⁻¹ ∈ type B t ↔ g ∉ type B t := by
    have : ofAbsGaloisRat p (toAbsoluteGalois p c) ∉ B.E₀ := by rwa [B.mem_E₀, toAbsGaloisRat_ofAbsGaloisRat, ← B.mem_E₀]
    have m {a b} : a * b ∈ B.E₀ ↔ (a ∈ B.E₀ ↔ b ∈ B.E₀) := Subgroup.mul_mem_iff_of_index_two B.index_E₀
    cases t <;> simp [type, Base.side, m, this]
  exact ⟨fun g m => by linarith [h.2 _ fun x => (e g).1 x m], fun g m => by linarith [h.1 _ ((e g).2 m)]⟩

variable (L c) in
theorem exists_near : ∃ c', c⁻¹ * ofSeq p c' ∈ L :=
  DenseRange.exists_mem_open (f := ofSeq p) (denseRange_ofSeq p) (L.isOpen.preimage (continuous_const_mul c⁻¹)) ⟨c, by simp⟩

theorem lift_unr {G U'} {U : Set (Place p)} (li : IsLift B χ χ' k) (f : IsOfFinOrder χ) (hG : IsFieldSeq L.toSubgroup G) (hU : IsSetSeq U U')
    (u : Z.UnrOut U χ) : ∀ᶠ m in NatHyperfilter, ∀ v ∉ U' m, ∀ i ∈ G m, i ∈ v.I → χ' m i = 1 :=
  los_eventually_forall fun v n => los_eventually_forall fun s h => Z.los_eventually_imp fun I => (li.eventually_eq f s ((hG s).2 h)).mono fun _ e =>
    e.trans (congrArg Units.val (u _ ((hU.not_mem v).2 n) ⟨_, _⟩ (Z.ofSeq_mem_I I)))

variable (ho : IsFieldSeq L.toSubgroup fun m => grp (o m).K)
include ho

theorem not_flat (li : IsLift B χ χ' k) {θ : ℕ → Ch L} {θ' : ℕ → ℕ → GQ → ℂ_[p]} (hθ : ∀ n, IsLift B (θ n) (θ' n) 0) (f : ∀ n, IsOfFinOrder (θ n))
    (far : ∀ g : L.toSubgroup, B.ell g ≠ 0 → ∀ M ≠ 0, ∀ᶠ n in atTop, θ n g ^ M ≠ 1) {M} (M0 : M ≠ 0) :
    ∀ᶠ n in atTop, ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = p → ¬ Flat B (o m).K v (θ' n m * χ' m) M := by
  obtain ⟨r, w, w1, w2, -⟩ := (isLevel_pPlaces L.toSubgroup).1.exists_reps
  choose v hv using fun i => Z.exists_ofSeq_mem_prime L (w i)
  suffices ∀ i, ∀ᶠ n in atTop, ¬ ∀ᶠ m in NatHyperfilter, Flat B (o m).K (v i m) (θ' n m * χ' m) M by
    refine (eventually_all.2 this).mono fun n h => los_eventually_forall fun u hu => NatHyperfilter.eventually_not.2 fun k => ?_
    obtain ⟨i, m⟩ := w2 _ (char_iff.2 hu)
    refine h i ?_
    filter_upwards [k, (ho.prime (v i) u).1 ((Place.prime_eq_of_mem (hv i)).ge m)] with m k e
    rwa [Flat, show pl (o m).K (v i m) = pl (o m).K (u m) from (Z.PartialLFunctionIdentity.place_eq_iff_exists_smul₃ (π := o m)).2 e]
  refine fun i => not_frequently.1 fun h => ?_
  obtain ⟨s, I, hs, ne⟩ : ∃ s : ℕ → GQ, (∀ m, s m ∈ (v i m).I) ∧ ofSeq p s ∈ L ∧ B.ell (ofSeq p s) ≠ 0 := by
    obtain ⟨g, a, e⟩ := hv i
    obtain ⟨x, I, h⟩ := B.exists_ell_ne L (e ▸ (isLevel_pPlaces _).stable g a _ (w1 i))
    rw [Place.I_ofSeq] at I
    exact by_contra fun n => limSub_subset (L.isOpen.inter (isOpen_ne.preimage B.continuous_ell)).isClosed_compl (fun s a b => n ⟨s, a, b⟩) I h
  obtain ⟨j, a⟩ := h.exists
  obtain ⟨n, b, ne⟩ := (h.and_eventually (far ⟨_, hs⟩ ne _ (mul_ne_zero M0 (f j).orderOf_pos.ne'))).exists
  refine ne ((eventually_const (f := NatHyperfilter.toFilter)).1 ?_)
  filter_upwards [a, b, li.alg _ ho, (hθ j).alg _ ho, (hθ n).alg _ ho, (ho s).1 hs, (hθ j).eventually_eq (f j) s hs, (hθ n).eventually_eq (f n) s hs]
    with m a b w w1 w2 mem e1 e2
  have := Flat.eq w w1 w2 a b _ mem (I m)
  rw [e1, e2] at this; norm_cast at this
  rw [pow_mul, ← this, pow_right_comm, ← ContinuousMonoidHom.pow_apply, pow_orderOf_eq_one]; exact one_pow _

theorem exists_stable {π S₀ C} (hπ : IsLim B W L π S₀ C) (le : S₀ ⊆ S) (li : IsLift B χ χ' k) (f : IsOfFinOrder χ) (u : Z.UnrOut S χ) :
    ∃ M ≠ 0, ∀ᶠ m in NatHyperfilter, ∀ δ, (∀ v : QPlace, v.char = p → ¬ Flat B (o m).K v δ M) →
      ∀ v ∉ {v ∈ sets S m | v.char ≠ p}, Stable B (o m).K (π m) v δ (χ' m) := by
  obtain ⟨e, tor⟩ := hπ.toral
  have M0 := mul_ne_zero (pow_ne_zero e hp.1.ne_zero) f.orderOf_pos.ne'
  refine ⟨big p L.toSubgroup.index (p ^ e * orderOf χ), mul_ne_zero M0 (Nat.factorial_ne_zero _), ?_⟩
  have ord : ∀ᶠ m in NatHyperfilter, ∀ g ∈ grp (o m).K, χ' m g ^ orderOf χ = 1 := los_eventually_forall fun s h => (li.eventually_eq f s ((ho s).2 h)).mono fun _ e => by
    rw [e, ← Units.val_pow_eq_pow_val, ← ContinuousMonoidHom.pow_apply, pow_orderOf_eq_one]; rfl
  have unr : ∀ᶠ m in NatHyperfilter, ∀ v ∉ sets S m, (π m).Unr v := los_eventually_forall fun v h => hπ.unr v (mt (@le _) (((sq_spec lev.1.1).not_mem v).2 h))
  filter_upwards [tor, ord, unr, lift_unr li f ho (sq_spec lev.1.1) u, Z.IsFieldSeq.relIndex (L := ⊤) (G := fun _ => ⊤) (fun _ => by simp) ho]
    with m tor ord unr u ix δ fl v n
  have ix : (grp (o m).K).index = L.toSubgroup.index := by simpa using ix
  exact ⟨_, M0, (tor v).imp fun V h => ⟨h.1, h.2.1, h.2.2.1, fun w d => by rw [pow_mul, h.2.2.2 w d, one_pow]⟩,
    fun g h => by rw [pow_mul', ord g h, one_pow], ix ▸ fl v, fun h => ⟨unr v (n ⟨·, h⟩), u v (n ⟨·, h⟩)⟩⟩

variable (B S T) in
structure Pair (π : ℕ → Form) (per : ℤ → ℂ_[p]) (h : ∀ g ∈ L, c * g * c⁻¹ ∈ L) (χ : Ch L) (a b : Ultra ℂ_[p]) : Prop where
  unr : ∃ n : ℕ, Z.UnrOut (pPlaces p) ⇑(χ ^ p ^ n)
  bdd : ∃ y, HasL B π per (pPlaces p) χ y
  left : HasL B π per S χ a
  right : ∃ ψ, Dual χ ψ h ∧ HasL B π per T ψ b

end ArtinSoluble.L.Fam.FamilyFunctionalEquation
