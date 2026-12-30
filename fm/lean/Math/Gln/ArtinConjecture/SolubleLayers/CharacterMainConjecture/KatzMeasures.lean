import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.FunctionalEquation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.TrivialCharacter
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.KatzMeasurePole
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Identities
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures

noncomputable section
namespace ArtinSoluble.C
open Z Iwasawa System Filter MatRep

variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {E : ImagQuad p} {K L : LimitField p} {S T : Set (Place p)}
  {π π₁ : ℕ → Form} {W : Type} [CommRing W]

variable (B K π) in
structure Triv : Prop where
  le : ∀ g ∈ K, toAbsoluteGalois p g ∈ B.E
  field : IsFieldSeq K.toSubgroup fun m => (π m).G
  eventuallyIsPadicAvatar : ∀ᶠ m in NatHyperfilter, (π m).IsPadicAvatar B.ι 1

structure IsCoeff (x : W →+* Ultra ℂ_[p]) : Prop where
  inj : Function.Injective x
  lt : ∀ a, ¬ IsUnit a → ‖x a‖ < 1
  consts : ∀ c : ℕ → WittSubring p, ∃ b, Ultra.HasLim (fun m => (c m : ℂ_[p])) (x b)

variable (B) in
def KatzFE : Prop := ∀ (W : Type) [CommRing W] [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W] (x : W →+* Ultra ℂ_[p]), IsCoeff x →
  ∀ star (K : LimitField p) π T, Triv B K π → IsLevel K.toSubgroup T → Good K.toSubgroup T → ∀ θ θ' d,
    B.IsMeas star π T x 1 (toCl K.toSubgroup T) θ → B.IsMeas (!star) π T x 1 (toCl K.toSubgroup T) θ' → IsDagger d → Associated θ (d θ')

theorem Fits.conj (h : Fits B star E) : Fits B (!star) E.star := by
  obtain ⟨v, hv, g, hg, e⟩ := h.place
  refine ⟨h.field, toAbsoluteGalois p (complexConjugation p) • v, ?_, complexConjugation p * g * (ofAbsGaloisRat p (toAbsoluteGalois p (complexConjugation p)))⁻¹, by simp [hg], ?_⟩
  · rw [← B.smul_P (a := toAbsoluteGalois p (complexConjugation p)) (star := star) (star' := !star) (by rw [← h.field]; simpa using E.complex 1)]
    exact Set.smul_mem_smul_set hv
  · rw [← Place.ofAbsGaloisRat_smul_ofQ, ← mul_smul, inv_mul_cancel_right, mul_smul, ← e]; rfl

theorem exists_triv (h : ∀ g ∈ K, toAbsoluteGalois p g ∈ B.E) : ∃ π, Triv B K π := by
  obtain ⟨V, hV, o⟩ := Cheb.exists_seq K
  obtain ⟨π, e⟩ := (o.mono fun m h => show ∃ π : Form, π.G = V m ∧ _ from exists_trivial B.ι ⟨V m, h.1⟩).choice
  exact ⟨π, h, fun s => (hV s).trans (eventually_congr (e.mono fun m h => by simp [h.1])), e.mono fun _ h => h.2⟩

theorem Triv.seq (h : Triv B K π) (z : OneFormMeasureTheorem B) (hS : IsLevel K S) : Seq B K π S := ⟨z, h.le, h.field, hS⟩

theorem Triv.H (h : Triv B K π) : ∀ᶠ m in NatHyperfilter, ∀ v, (π m).H B.ι v = 1 - .X :=
  h.eventuallyIsPadicAvatar.mono fun m a v => by simp [Form.H, (trivial_euler a v).2]

theorem Triv.isBC (h : Triv B K π) (k : Triv B L π₁) (hL : L ≤ K) : ∀ᶠ m in NatHyperfilter, (π m).IsBC (π₁ m) := by
  filter_upwards [h.eventuallyIsPadicAvatar, k.eventuallyIsPadicAvatar, h.field.le k.field hL] with m a b le
  exact ⟨le, .of_forall fun v => ⟨{1}, by simp [(trivial_euler a v).2, (trivial_euler b v).2, ofRoots]⟩⟩

variable {x : W →+* Ultra ℂ_[p]} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}

variable (B star π x ω) in
def theta (S : Set (Place p)) : Iwasawa W (Cl K.toSubgroup S) :=
  Classical.epsilon (B.IsMeas star π S x (fun g => ofZp p (ω g)) (toCl K.toSubgroup S))

theorem Triv.isMeas (h : Triv B K π) (z : OneFormMeasureTheorem B) (c : IsCoeff x) (hS : IsLevel K S) (hω : UnrOut S ω) :
    B.IsMeas star π S x (fun g => ofZp p (ω g)) (toCl K.toSubgroup S) (theta B star π x ω S) := by
  have s := h.seq z hS
  have key : ∀ f : K.toSubgroup → Ultra ℂ_[p], IsLimFn S f → (∀ g, ∃ a, f g = ofZp p a) → ∃ a, x a = B.lim star π S f := fun f hf r => by
    choose a ha using r
    obtain ⟨S', hS'⟩ := s.exists_set
    obtain ⟨F, F1, F2, F3⟩ := exists_closed_subfield_integers_eq p
    obtain ⟨f', f1, f2, f3⟩ := hf.exists_seq' h.field hS' (fun g _ => algebraMap ℚ_[p] ℂ_[p] (a g)) fun g => ha g ▸ .const _
    have mem : ∀ m g, f' m g ∈ WittSubring p := fun m g => (f3 m g).elim fun _ e => e ▸ algebraMap_mem_wittSubring _
    have : ∀ᶠ m in NatHyperfilter, ∃ c : WittSubring p, ↑c = B.katz star (π m) (S' m) (f' m) := by
      filter_upwards [s.ae_le, s.modulus star hS', h.eventuallyIsPadicAvatar, h.H, f2] with m le md av H fn
      refine ⟨⟨_, F3 _ (z.rational _ _ _ _ le md F F1 F2 (fun v _ => ⟨(trivial_euler av v).1, fun i => ?_⟩) _ fn fun g _ => mem m g) ?_⟩, rfl⟩
      · rw [H, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]; split_ifs <;> simp
      · apply (z.isKatz _ _ _ _ le md).1 <;> first | exact fn | exact fun g _ => wittSubring_le_integers (mem m g)
    obtain ⟨u, hu⟩ := this.choice
    exact (c.consts u).imp fun b hb => (hb.congr hu).unique (s.hasLim star hf.cont hS' f1 f2)
  obtain ⟨θ, hθ⟩ := exists_isMeas (P := (· = x)) (star := star) (π := fun _ => π) (fun a h => (map_eq_zero_iff x c.inj).1 (h x rfl))
    (fun _ _ => s) hω.isLimFn_padicInt_char unrOut_toCl fun U d => (key _ (hω.isLimFn_padicInt_char.ite unrOut_toCl U d) fun g => by
      split_ifs; exacts [⟨_, rfl⟩, ⟨0, by simp⟩]).imp fun a e _ k => by rw [k, e]
  exact Classical.epsilon_spec ⟨θ, hθ x rfl⟩

theorem Triv.isMeas_one (h : Triv B K π) (z : OneFormMeasureTheorem B) (c : IsCoeff x) (hS : IsLevel K S) :
    B.IsMeas star π S x 1 (toCl K.toSubgroup S) (theta B star π x 1 S) := by
  convert h.isMeas (ω := 1) z c hS fun _ _ _ _ => rfl using 1
  ext; simp

theorem Triv.ev (h : Triv B K π) (z : OneFormMeasureTheorem B) (c : IsCoeff x) (hS : IsLevel K S) (hω : UnrOut S ω) (ψ : FiniteOrderCharacter p _) :
    ψ.ev x (theta B star π x ω S) = B.lim star π S fun g => ofZp p (ω g) * ψ.u (toCl _ S g) :=
  ((h.seq z hS).isMeas_iff hω.isLimFn_padicInt_char unrOut_toCl).1 (h.isMeas z c hS hω) ψ

theorem IsCoeff.ext (c : IsCoeff x) {a b : Iwasawa W (Cl K.toSubgroup S)} (h : ∀ ψ : FiniteOrderCharacter p _, ψ.ev x a = ψ.ev x b) : a = b :=
  ext_of_ev (P := (· = x)) (fun _ h => (map_eq_zero_iff x c.inj).1 (h x rfl)) fun _ e => e ▸ h

theorem IsCoeff.root (c : IsCoeff x) (hp : p ≠ 2) {u : ℂ_[p]} (h : u ^ 4 = 1) : ∃ a : Wˣ, x a = algebraMap _ _ u := by
  obtain ⟨a, ha⟩ := c.consts fun _ => ⟨u, Subring.le_topologicalClosure _ (Subring.subset_closure ⟨4, fun d =>
    hp (Nat.prime_eq_prime_of_dvd_pow (m := 2) Fact.out Nat.prime_two d), h⟩)⟩
  have e := ha.unique (.const u)
  exact ⟨.ofPowEqOne a 4 (c.inj (by rw [map_pow, e, ← map_pow, h]; simp)) (by simp), e⟩

variable [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W]

theorem sign_cases {u : ℤ_[p]ˣ} (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := (sq_eq_one_iff.1 (congrArg Units.val h : u.1 ^ 2 = 1)).imp (Units.ext ·) (Units.ext ·)

theorem Triv.norm (h : Triv B K π) (z : OneFormMeasureTheorem B) (c : IsCoeff x) (hS : IsLevel K S) (hω : UnrOut S ω) {w : Place p} (hw : w ∉ S)
    {φ : K.toSubgroup} (hφ : w.IsFrob K φ) (sq : ω φ ^ 2 = 1) : lower K.toSubgroup W Set.subset_union_left (theta B star π x ω (S ∪ w.prime K)) =
      (1 - algebraMap W _ (algebraMap ℤ_[p] W (ω φ)) * of W (toCl _ S φ)) * theta B star π x ω S := c.ext fun ψ => by
  obtain ⟨v, hv⟩ := exists_ofSeq_mem_prime K w
  rw [FiniteOrderCharacter.ev_push, h.ev z c (hS.union (w.isPrimeSet_prime _)) (hω.mono Set.subset_union_left), map_mul, h.ev z c hS hω]
  simp only [FiniteOrderCharacter.comp_u, map_toCl, inclusion_self]
  rw [(h.seq z hS).norm_eval (h.eventuallyIsPadicAvatar.mono fun _ a => a.rank) hw hv (H := (1 - .X : Polynomial ℂ_[p]).map (algebraMap _ _))
    (fun i => by rw [Polynomial.coeff_map]; exact .congr (.const _) (h.H.mono fun m e => by rw [e])) hφ hω unrOut_toCl]
  rcases sign_cases sq with e | e <;> simp [e]

theorem IsCh.finCh [Algebra W (Ultra ℂ_[p])] {χ : K.toSubgroup →* (Ultra ℂ_[p])ˣ} (h : IsCh T χ) :
    ∃ ψ : FiniteOrderCharacter p (Cl K.toSubgroup T), (∀ g, ψ.u (toCl _ T g) = χ g) ∧ ∀ a, pt W T χ a = ψ.ev (algebraMap W _) a := by
  obtain ⟨ν, o, hν⟩ := h.exists_lift
  have : ∀ g, ∃ a, algebraMap ℂ_[p] (Ultra ℂ_[p]) a = ν g := (toCl_surjective _ _).forall.2 fun g =>
    minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (.of_pow h.orderOf_pos (by
      rw [hν, ← Units.val_pow_eq_pow_val, apply_pow_orderOf]; exact isIntegral_one))))
  choose f hf using this
  have i := (algebraMap ℂ_[p] (Ultra ℂ_[p])).injective
  obtain ⟨ψ, e⟩ : ∃ ψ : FiniteOrderCharacter p (Cl K.toSubgroup T), ∀ g, ψ.u g = ν g :=
    ⟨⟨MonoidHom.toHomUnits ⟨⟨f, i (by simp [hf])⟩, fun _ _ => i (by simp [hf])⟩, ⟨_, o⟩,
      fun g (hg : ν g = 1) => Units.ext (i (by simp [hf, hg]))⟩, fun g => Units.ext (hf g)⟩
  exact ⟨ψ, by simp [e, hν], fun a => (DFunLike.congr_fun (h.eq_pt ⟨ψ.ev (algebraMap W _), by simp⟩ (by simp [e, hν])) a).symm⟩

theorem zeta_theta [Algebra W (Ultra ℂ_[p])] (hp : p ≠ 2) (z : OneFormMeasureTheorem B) (H : Zeta.HasCochains (.katz B star)) (f : Fits B star E)
    (c : IsCoeff (algebraMap W (Ultra ℂ_[p]))) (hK : K ≤ E.E) {π : LimitField p → ℕ → Form} (h : ∀ L ≤ K, Triv B L (π L)) :
    Zeta E K (Ultra ℂ_[p]) fun L => theta B star (π L) (algebraMap W _) (1 : L.toSubgroup →ₜ* _) where
  odd := hp
  le := hK
  sys L hL T hT w hw φ hφ := .of_eq (by rw [(h L hL).norm z c hT (fun _ _ _ _ => rfl) hw hφ (one_pow 2)]; simp)
  pole L hL T hT := H.pole_katz f c.inj c.lt c.consts ((h L hL).seq z hT) (h L hL).eventuallyIsPadicAvatar ((h L hL).isMeas_one z c hT)
  artin L hL M hM T χ ψ a b e := by
    have t := h L hL
    have t' := h M (le_trans hM hL)
    have s := t.seq z a.level
    have s' := t'.seq z (a.level.mono hM)
    obtain ⟨u, u4, -, hu⟩ := s.extension s' hM star
    obtain ⟨v, hv⟩ := c.root hp u4
    refine ((associated_unit_mul_right _ _ (v⁻¹.isUnit.map (algebraMap W _))).map _).trans (.of_eq (artin_of_values b _ (fun χ a => ?_) a))
    obtain ⟨χ', e1, e2⟩ := a.finCh (W := W)
    choose ψ' e3 _ using fun i : ℕ => (b.pow i).finCh (W := W)
    have up' : ∀ (ψ : FiniteOrderCharacter p (Cl L.toSubgroup T)) g, up ψ.pull g = ψ.u (toCl _ T g) := fun _ _ => rfl
    have := (hu _ _ T 1 _ s s' χ'.isFinChar.isSeqChar).2 (t.eventuallyIsPadicAvatar.mono fun _ a => a.rank) (t.isBC t' hM) (Fin (orderOf ψ))
      (fun i => (ψ' i).pull) (by simpa using b.relIndex e) (fun _ => FiniteOrderCharacter.isFinChar _)
      (fun i g => (algebraMap _ (Ultra ℂ_[p])).injective ((up' _ _).trans (by simp [e3, (e (incl hM g)).1 g.2])))
      fun i j k => Fin.ext (pow_injOn_Iio_orderOf i.2 j.2 (MonoidHom.ext fun g => Units.ext (by
        simp only [← e3, ← up'] at k ⊢; rw [k])))
    simp only [up', e1, e3, pow_one, ← hv] at this
    rw [map_mul, AlgHom.commutes, e2, FiniteOrderCharacter.ev_push, t'.ev z c s'.level fun _ _ _ _ => rfl, map_units_inv,
      inv_mul_eq_iff_eq_mul₀ (v.isUnit.map _).ne_zero, Finset.prod_range]
    refine .trans (congrArg _ (funext fun g => by simp [e1]; rfl)) (this.trans (congrArg _ (Finset.prod_congr rfl fun i _ => ?_)))
    obtain ⟨ν, e1, e2⟩ := (a.mul (b.pow i)).finCh (W := W)
    rw [e2, t.ev z c a.level fun _ _ _ _ => rfl]; simp [e1]

variable (W ω) in
abbrev toW : K.toSubgroup →* Wˣ := (Units.map (algebraMap ℤ_[p] W).toMonoidHom).comp ω.toMonoidHom

theorem sign_lc (sq : ∀ g, ω g ^ 2 = 1) : IsLocallyConstant ω := (IsLocallyConstant.iff_exists_open _).2 fun g =>
  ⟨_, (isOpen_ne (x := -ω g)).preimage ω.continuous, units_ne_neg_self _, fun y (h : ω y ≠ -ω g) => by
    rcases sign_cases (sq g) with a | a <;> rcases sign_cases (sq y) with b | b <;> simp [a, b] at h ⊢⟩

variable (W) in
theorem isRep_sign (sq : ∀ g, ω g ^ 2 = 1) (hS : IsLevel K S) (hω : UnrOut S ω) :
    ((ofChar (universalChar W K.toSubgroup S)).twist ((Units.map (algebraMap W _).toMonoidHom).comp (toW W ω))).IsRep (Iwasawa W (Cl K.toSubgroup S)) S :=
  (isRep_universalChar W hS).twist (.of_isLocallyConstant ((sign_lc sq).comp fun u => algebraMap W _ (algebraMap ℤ_[p] W u)))
        fun g ⟨w, hw, hg⟩ => by simp [hω w hw g hg]

theorem Chain.quadratic (ch : Chain K.toSubgroup S T) (hp : p ≠ 2) (hK : K ≤ E.E) (h : Triv B K π) (z : OneFormMeasureTheorem B) (c : IsCoeff x)
    (sq : ∀ g, ω g ^ 2 = 1) (hω : UnrOut S ω) (a : Associated (theta B star π x ω T) (xiTw W E K T (toW W ω))) :
    Associated (theta B star π x ω S) (xiTw W E K S (toW W ω)) := by
  induction ch with
  | refl => exact a
  | @step S T hS w hw φ hφ l hl _ ih =>
    have hT := hS.union (w.isPrimeSet_prime K)
    have := zpFinite hS
    have := zpFinite hT
    let ρ := fun S => (ofChar (universalChar W K.toSubgroup S)).twist ((Units.map (algebraMap W _).toMonoidHom).comp (toW W ω))
    have rep : ∀ {S}, IsLevel K.toSubgroup S → UnrOut S ω → (ρ S).IsRep (Iwasawa W (Cl K.toSubgroup S)) S := isRep_sign W sq
    have ap : ∀ S g i j, ρ S g i j = algebraMap W _ (algebraMap ℤ_[p] W (ω g)) * of W (toCl _ S g) := fun S g i j => by
      simp only [ρ, twist_apply, Matrix.smul_apply, ofChar_apply]; rfl
    have hω' := hω.mono (Set.subset_union_left (t := w.prime K))
    have := local_push (W := W) (Cl.map (le_refl K.toSubgroup) (Set.subset_union_left (s := S) (t := w.prime K)))
    have e := (rep hT hω').selmerDetIdeal_map (.xi hK hT) (lower K.toSubgroup W (Set.subset_union_left (s := S))).toRingHom
      (lower K.toSubgroup W (Set.subset_union_left (s := S))).toRingHom fun _ => rfl
    rw [show (ρ (S ∪ w.prime K)).map (lower K.toSubgroup W Set.subset_union_left).toRingHom = ρ S from MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [ap],
      ← (rep hT hω').span_selDet (.xi hK hT), Ideal.map_span, Set.image_singleton,
      ← ((rep hS hω).mono Set.subset_union_left).span_selDet (.xi hK hT), Selmer.span_Xi_insert hp hK hS (rep hS hω) hw hφ] at e
    have b := ((ih hω' a).map (lower K.toSubgroup W Set.subset_union_left)).trans (Fitting.associated_of_span_eq e.symm)
    rw [h.norm z c hS hω hw hφ (sq φ), show (1 - ρ S φ).det = 1 - algebraMap W _ (algebraMap ℤ_[p] W (ω φ)) * of W (toCl _ S φ) by simp [ap]] at b
    have pr := isPrimitive_aeval (A := W) (g := toCl _ S φ) (fun h => hl (l.toMonoidHom.isOfFinOrder h).eq_one')
      (P := 1 - .C (algebraMap ℤ_[p] W (ω φ)) * .X) fun e => by simpa using congrArg (Polynomial.eval 0) e
    rw [map_sub, map_one, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at pr
    exact cancel_assoc pr.mem_nonZeroDivisors b

variable (B) in
structure ImportsOrd : Prop where
  odd : p ≠ 2
  z : OneFormMeasureTheorem B
  cochains : ∀ star, Zeta.HasCochains (.katz B star)
  fe : KatzFE B

theorem ImportsOrd.main (I : ImportsOrd B) (f : Fits B star E) (c : IsCoeff x) (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1)
    (h : Triv B K π) (hS : IsLevel K S) : Associated (theta B star π x 1 S) (xi W E K S) := by
  let _ := x.toAlgebra
  have : FaithfulSMul W (Ultra ℂ_[p]) := (faithfulSMul_iff_algebraMap_injective _ _).2 c.inj
  have hK : K ≤ E.E := fun g hg => (f.field g).2 (h.le g hg)
  have : ∀ L ≤ K, ∃ π', Triv B L π' ∧ (L = K → π' = π) := fun L hL => by
    by_cases e : L = K
    exacts [⟨π, e ▸ h, fun _ => rfl⟩, (exists_triv fun g hg => h.le g (hL hg)).imp fun _ t => ⟨t, (absurd · e)⟩]
  have _ : Nonempty (ℕ → Form) := ⟨π⟩
  choose! P t e using this
  obtain rfl := e K le_rfl rfl
  exact (zeta_theta I.odd I.z (I.cochains _) f c hK t).main (zeta_theta I.odd I.z (I.cochains _) f.conj c hK t) mu
    (fun T hT gd d hd => I.fe W x c star K _ T h hT gd _ _ d (h.isMeas_one I.z c hT) (h.isMeas_one I.z c hT) hd) hS

theorem ImportsOrd.c01 (I : ImportsOrd B) : KatzTypeMainConjecture B := by
  intro star E f W _ _ _ _ x x1 x2 x3 K hK mu π π1 π2 S hS ω sq hω
  have c : IsCoeff x := ⟨x1, x2, x3⟩
  have h : Triv B K π := ⟨fun g hg => (f.field g).1 (hK hg), π1, π2⟩
  refine ⟨_, h.isMeas I.z c hS hω, ?_⟩
  by_cases ω1 : ω = 1
  · subst ω1
    refine (I.main f c mu h hS).trans (.of_eq (congrArg (fun ρ : MatRep _ _ _ => ρ.SelmerDeterminant _ E S) ?_))
    exact MonoidHom.ext fun g => by simp
  obtain ⟨U, hU, -, prim⟩ := exists_primitive W I.odd hK
  obtain ⟨T, k, am, -⟩ := exists_ample I.odd hK (hS.union hU.toIsPrimeSet)
  obtain ⟨k, kU⟩ := Set.union_subset_iff.1 k
  refine (am.chain hS k).quadratic I.odd hK h I.z c sq hω ?_
  replace hω := hω.mono k
  obtain ⟨L, hL, e⟩ : ∃ L : LimitField p, L.toSubgroup ≤ K.toSubgroup ∧ ∀ g : K.toSubgroup, ↑g ∈ L ↔ ω g = 1 :=
    ⟨⟨ω.toMonoidHom.ker.map K.toSubgroup.subtype, K.isOpen.isOpenMap_subtype_val _ (sign_lc sq {1})⟩, Subgroup.map_subtype_le _,
      fun _ => Subgroup.mem_map_iff_mem K.toSubgroup.subtype_injective⟩
  have h2 : L.toSubgroup.relIndex K = 2 := by
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 ω1
    rw [Subgroup.relIndex, show L.toSubgroup.subgroupOf K = ω.toMonoidHom.ker from Subgroup.ext e]
    refine Subgroup.index_eq_two_iff.2 ⟨a, fun b => ?_⟩
    rcases sign_cases (sq b) with e | e <;> simp [e, (sign_cases (sq a)).resolve_left ha]
  have hT := am.level
  have hT' := hT.mono hL
  have := zpFinite hT
  have := zpFinite hT'
  obtain ⟨π', h'⟩ := exists_triv (K := L) fun g hg => h.le g (hL hg)
  have hr := isRep_universalChar W hT
  have g1 := Selmer.selIdeal_res_quadratic I.odd (.xi hK hT) hL (fun w hw g hg => (e ⟨g, hg.2⟩).2 (hω w hw _ hg.1)) hr h2
    (ω := (Units.map (algebraMap W _).toMonoidHom).comp (toW W ω)) (fun g hg => by simp [(e g).1 hg])
    fun g hg => Units.ext (by simp [(sign_cases (sq g)).resolve_left (mt (e g).2 hg)])
  rw [(selIdeal_eq (K := L) (le_trans hL hK) hT' (push W (Cl.map hL (subset_refl T))).toRingHom (local_push _) (by simp)).2,
    ← hr.span_selDet (.xi hK hT), ← (isRep_sign W sq hT hω).span_selDet (.xi hK hT), Ideal.span_singleton_mul_span_singleton] at g1
  obtain ⟨u, u4, -, hu⟩ := (h.seq I.z hT).extension (h'.seq I.z hT') hL star
  obtain ⟨v, hv⟩ := c.root I.odd u4
  have z1 : push W (Cl.map hL (subset_refl T)) (theta B star π' x 1 T) = algebraMap W _ v * (theta B star π x 1 T * theta B star π x ω T) := c.ext fun ψ => by
    have := (hu _ _ T 1 _ (h.seq I.z hT) (h'.seq I.z hT') ψ.isFinChar.isSeqChar).2 (π2.mono fun _ a => a.rank) (h.isBC h' hL) Bool
      (fun i => cond i 1 (toPadicComplexChar ω)) h2.symm
      (by rintro (_ | _); exacts [⟨(sign_lc sq).comp fun u => algebraMap ℚ_[p] ℂ_[p] (u : ℤ_[p]), fun w hw g hg => by simp [toPadicComplexChar, hω w hw g hg]⟩, ⟨.const 1, fun _ _ _ _ => rfl⟩])
      (by rintro (_ | _) g <;> simp [toPadicComplexChar, (e (incl hL g)).1 g.2])
      (Bool.injective_iff.2 fun k => ω1 (DFunLike.ext _ _ fun g => Units.ext (PadicInt.ext (show PadicInt.Coe.ringHom (ω g).1 = 1 by simpa [toPadicComplexChar] using DFunLike.congr_fun k g))))
    rw [FiniteOrderCharacter.ev_push, map_mul, map_mul, h'.ev I.z c hT' fun _ _ _ _ => rfl, h.ev I.z c hT hω, h.ev I.z c hT fun _ _ _ _ => rfl, FiniteOrderCharacter.ev_algebraMap, hv]
    have up' : ∀ g, up ψ.pull g = ψ.u (toCl _ T g) := fun _ => rfl
    have up2 : ∀ g, up (toPadicComplexChar ω) g = ofZp p (ω g) := fun _ => rfl
    have i' : ∀ g, incl hL g = Subgroup.inclusion hL g := fun _ => rfl
    simp only [Fintype.prod_bool, cond_true, cond_false, up', up2, i', mul_comm _ (ofZp p _)] at this
    simpa [up] using this
  have a := ((I.main f c (fun g hg => mu g (hL hg)) h' hT').map (push W (Cl.map hL (subset_refl T)))).trans (Fitting.associated_of_span_eq g1)
  rw [z1, associated_isUnit_mul_left_iff (v.isUnit.map _)] at a
  exact cancel_assoc ((am.chain hU kU).isPrimitive (isSys_xi W I.odd hK) prim).mem_nonZeroDivisors (((I.main f c mu h hT).symm.mul_right _).trans a)

end ArtinSoluble.C
