import Gln.GaussianModel.ArthurParameters.BaseChange.ThinCharacters
import Gln.GaussianModel.ArthurParameters.BaseChange.AdelicLevels
import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.DoubleCosets

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Steinberg
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan Arithmetic Cusp
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open GaussianFoundations.Ideles (Place Idele)
open KatoIdentity (step unip orb localRep)
open Norms (component_place_ne)
open scoped AdeleRing Pointwise ENNReal
variable {ι ι' n R E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [Field E] [NumberField E] {C : Cartan ι}
  {C' : Cartan ι'} (G : Chevalley C n) (σ : C'.Embedding C) {v u : Place E} (ℓ : Tame v) (ℓ' : Tame u) (χ η : ι → ℂˣ)

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v

def Joint (φ : ℕ → Lp ℂ 2 (G.measure E)) : Prop := IsSmooth (automorphic G E) φ ∧ IsEigen G ℓ (localRep G v) χ φ ∧ IsEigen G ℓ' (localRep G u) η φ

theorem commute_places (ne : v ≠ u) (x y) : Commute (G.place v x) (G.place u y) := (G.commute_place v (component_place_ne G u ne y) x).symm

variable {G ℓ ℓ' χ η} {Γ Δ J H : Type} [Group Γ] [Group Δ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {I : Subgroup Γ} {L : Subgroup Δ}
  {pl : Γ →* G.points 𝔸[E]} {O : J → Finset (Γ ⧸ I)} {ζ : J → ℂ}

theorem exists_term (cI : IsCompact (I.map pl : Set (G.points 𝔸[E]))) (sub : ∀ j ∈ I, pl j ∈ maximalPoints E G) (w : IsApproxEigenSequence pl O ζ (G.measure E))
    (mass : ∀ Z, IsCompact Z → ∀ᶠ k in atTop, 4⁻¹ ^ 2 ≤ ∫⁻ x in Zᶜ, ‖w.f k x‖ₑ ^ 2 ∂G.measure E) : ∃ (i : ι) (w : IsApproxEigenSequence pl O ζ (horn E G (node C i))),
    (∀ k g, ∀ u ∈ rad 𝔸[E] G (face (node C i)), w.f k ↑(g * u) = w.f k g) ∧ ¬TendstoZeroL2 (horn E G _) (‖w.f · ·‖ₑ) := by
  let D (i r) : Set (Horn E G (node C i)) := {x | Deep G i r x.out}
  have iff {i r g p} (m : p ∈ wide E G (node C i)) : Deep G i r (g * p) ↔ Deep G i r g := ⟨fun h => by simpa using h.mul (inv_mem m), (·.mul m)⟩
  have mem {i r} {g : G.points 𝔸[E]} : ↑g ∈ D i r ↔ Deep G i r g := by
    obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul (rationalParabolic E G (node C i)) g
    exact (congrArg (Deep G i r) e).to_iff.trans (iff (Subgroup.mem_sup_right γ.2))
  clear_value D
  have mD (i r) : MeasurableSet (D i r) := (isClosed_deep G (E := E) (i := i) (r := r)).measurableSet.congr (Set.ext fun _ => mem.symm)
  have anti (i) : Antitone (D i) := fun _ _ le => QuotientGroup.forall_mk.2 fun g h => mem.2 ((mem.1 h).mono le)
  have le (i) : rationalParabolic E G (node C i) ≤ G.rational E := inf_le_left
  have inj (i) : (D i 1).InjOn (Subgroup.quotientMapOfLE (le i)) := QuotientGroup.forall_mk.2 fun g p => QuotientGroup.forall_mk.2 fun g' q e => by
    obtain ⟨γ, m, rfl⟩ := (mem.1 p).mem (g' := g') e (by linarith [(mem.1 q).le (g' := g) zero_le_one e.symm])
    exact (QuotientGroup.mk_mul_of_mem g m).symm
  obtain ⟨δ, pos, lt⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := Fintype.card ι) (b := 4⁻¹ ^ 2) (by simp) (by simp)
  obtain ⟨i, mass⟩ : ∃ i, ∀ r, ∃ᶠ k in atTop, δ ≤ ∫⁻ x in D i r, ‖w.f k (Subgroup.quotientMapOfLE (le i) x)‖ₑ ^ 2 ∂horn E G _ := by
    by_contra! no
    choose r h using no
    obtain ⟨R, one, l⟩ := (Set.finite_range r).bddAbove.exists_ge 1
    obtain ⟨Z, c, core⟩ := exists_core E G R
    obtain ⟨k, h, big⟩ := ((eventually_all.2 h).and (mass Z c)).exists
    have m := (w.measurable k).enorm.pow_const 2
    have down (i) := lintegral_down (le i) (G.measure E) (mD i R) ((inj i).mono (anti i one)) m
    refine lt.not_ge (big.trans (le_trans ?_ ((Finset.univ.sum_le_card_nsmul _ _ fun i _ =>
      (down i).2.ge.trans ((lintegral_mono_set (anti i (l _ ⟨i, rfl⟩))).trans (h i).le)).trans (by simp [mul_comm]))))
    rw [← lintegral_finsetSum _ fun i _ => (down i).1, ← lintegral_indicator c.measurableSet.compl]
    refine lintegral_mono (Set.indicator_le fun ω no => ?_)
    obtain ⟨i, g, e, d⟩ := core ω no
    exact le_trans (Set.indicator_of_mem (by exact ⟨g, mem.2 d, e⟩) fun x => ‖w.f k x‖ₑ ^ 2).ge (Finset.single_le_sum_of_canonicallyOrdered (f := fun i =>
      (Subgroup.quotientMapOfLE (le i) '' D i R).indicator (‖w.f k ·‖ₑ ^ 2) ω) (Finset.mem_univ i))
  obtain ⟨s, ms, eq, inv⟩ := exists_doubleCoset_section cI (isClosed_wide (E := E) G (node C i))
  have right (g) {p} (m : p ∈ wide E G (node C i)) : s (g * p) = s g := by simpa using inv g 1 (one_mem _) p m
  obtain ⟨t, e⟩ : ∃ t : Horn E G (node C i) → Horn E G (node C i), ∀ g : G.points 𝔸[E], t g = s g := ⟨fun x => s x.out, fun g => by
    obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul (rationalParabolic E G (node C i)) g
    simp only [e, right g (Subgroup.mem_sup_right γ.2)]⟩
  refine ⟨i, (w.cut (m := horn E G (node C i)) (s := t) (measurable_down (le i)) (fun _ => QuotientGroup.forall_mk.2 fun _ => rfl) (mD i) (anti i)
    (fun f m => (lintegral_down (le i) _ (mD i 1) (inj i) m).2.trans_le (lintegral_indicator_le _ _ |>.trans (setLIntegral_le_lintegral _ _))) (fun Z c => ?_)
    (QuotientGroup.measurable_from_quotient.2 (by simpa only [Function.comp_def, e] using QuotientGroup.measurable_coe.comp ms))
    (fun j m => QuotientGroup.forall_mk.2 fun g => ?_) (fun r => QuotientGroup.forall_mk.2 fun g => ?_) (fun V hV => ?_) (mod_cast pos) mass).imp
    fun w h => ⟨fun k g u m => h.1 k _ _ (by rw [e, e, right g (Subgroup.mem_sup_left m)]), h.2⟩⟩
  · exact (deep_lipschitz c).imp fun c h z m r => QuotientGroup.forall_mk.2 fun g d => mem.2 (h.2 z m i r g (mem.1 d))
  · rw [MulAction.Quotient.smul_mk, e, e, ← inv g _ ⟨j, m, rfl⟩ 1 (one_mem _), mul_one, smul_eq_mul]
  · obtain ⟨_, ⟨j, m, rfl⟩, p, q, f⟩ := eq g
    have m := sub j m
    rw [e, mem, mem, f, iff q]
    exact ⟨fun h => by simpa using h.deep_mul_of_mem_maximalPoints (inv_mem m), (·.deep_mul_of_mem_maximalPoints m)⟩
  refine (exists_small G i hV).imp fun r h => QuotientGroup.forall_mk.2 fun g d => ?_
  obtain ⟨_, ⟨j, m, rfl⟩, p, q, f⟩ := eq g
  obtain ⟨u, hu, γ, hγ, h⟩ := h g (mem.1 d) p q
  exact ⟨j, m, u, hu, by rw [e, f, mul_assoc, h, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ hγ]; rfl⟩

def IsImage (e : Δ →* Γ) (P : Finset (Δ ⧸ L)) (Q : Finset (Γ ⧸ I)) : Prop :=
  ∀ {M : Type} [AddCommMonoid M] (F : Γ → M), RightInv I F → ∑ y ∈ Q, F y.out = ∑ y ∈ P, F (e y.out)

open Classical in
theorem exists_image (e : Δ →* Γ) (h : ∀ x, e x ∈ I ↔ x ∈ L) (P : Finset (Δ ⧸ L)) : ∃ Q : Finset (Γ ⧸ I), IsImage e P Q := ⟨P.image fun y => ↑(e y.out), fun F r =>
  (Finset.sum_image fun x _ y _ k => by rwa [QuotientGroup.eq, ← map_inv, ← map_mul, h, ← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at k).trans
    (Finset.sum_congr rfl fun y _ => let ⟨k, h⟩ := QuotientGroup.mk_out_eq_mul I (e y.out); (congrArg F h).trans (r _ k k.2))⟩

theorem commute_proj_coset (π : Γ →* H ≃ₗᵢ[ℂ] H) (I g) : Commute (proj π I) (coset π I g) := by ext; simp [coset_apply]

theorem proj_eq_mul {Θ : Type} [Group Θ] {π : Γ →* H ≃ₗᵢ[ℂ] H} {ρ : Δ →* H ≃ₗᵢ[ℂ] H} {τ : Θ →* H ≃ₗᵢ[ℂ] H} {M} (c : ∀ g h, Commute (op ρ g) (op τ h))
    (e : fixed π I = fixed ρ L ⊓ fixed τ M) : proj π I = proj ρ L * proj τ M ∧ ∀ g, Commute (proj π I) (coset ρ L g) := by
  have k (g) := (commute_proj (I := M) fun h _ => (c g h).symm).symm
  have : proj π I = proj ρ L * proj τ M := ContinuousLinearMap.ext fun x => Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (e.ge ⟨proj_mem ρ L _, (commute_proj (I := L) fun g _ => k g).eq ▸ proj_mem τ M _⟩) fun y m => by
      simp [inner_sub_left, inner_proj, proj_eq_self.2 (e.le m).1, proj_eq_self.2 (e.le m).2]
  exact ⟨this, fun g => this ▸ (commute_proj_coset ρ L g).mul_left (commute_coset k L g).symm⟩

theorem IsImage.eigen {π : Γ →* H ≃ₗᵢ[ℂ] H} {ρ e μ φ} {Q : Finset (Γ ⧸ I)} (h : IsImage e (orb (iwahori G ℓ) (step G ℓ μ : _ ⧸ iwahori G ℓ)) Q) (d : Contracts C μ)
    (eq : ∀ x, π (e x) = ρ x) (le : fixed π I ≤ fixed ρ (iwahori G ℓ)) (c : ∀ g, Commute (proj π I) (coset ρ (iwahori G ℓ) g)) (eigen : IsEigen G ℓ ρ χ φ) :
    (∀ x, ∑ y ∈ Q, π y.out (proj π I x) ∈ fixed π I) ∧ Tendsto (fun k => ∑ y ∈ Q, π y.out (proj π I (φ k)) - (scale ℓ μ * char μ χ) • proj π I (φ k)) atTop (𝓝 0) := by
  have this (x) : ∑ y ∈ Q, π y.out (proj π I x) = scale ℓ μ • proj π I (shift G ℓ ρ μ x) := by
    have := sum_orb (π := ρ) (ℓ := ℓ) d (proj π I x)
    rw [show shift G ℓ ρ μ (proj π I x) = proj π I (shift G ℓ ρ μ x) from congr($((show Commute (proj π I) (shift G ℓ ρ μ) from (c _).smul_right _).eq) x).symm, proj_eq_self.2 (le (proj_mem π I _)),
      proj_eq_self.2 (le (proj_mem π I _))] at this
    simpa only [eq, this] using h (π · (proj π I x)) fun g k m => by simp [proj_mem π I x k m]
  simp only [this]
  exact ⟨fun x => Submodule.smul_mem _ _ (proj_mem π I _), (((scale ℓ μ • proj π I).continuous.tendsto' 0 0 (map_zero _)).comp (eigen.2 μ d)).congr
    fun k => by simp [smul_smul, smul_sub]⟩

theorem exists_restriction {X : Type} [MulAction (G.points 𝔸[E]) X] [MeasurableSpace X] {m : Measure X} (w : IsApproxEigenSequence pl O ζ m) (e : _ →* Γ) (eq : ∀ x, pl (e x) = G.place v x)
    (le : ∀ x ∈ iwahori G ℓ, e x ∈ I) (h : ∀ μ, Contracts C μ → ∃ j, IsImage e (orb (iwahori G ℓ) (step G ℓ μ : _ ⧸ iwahori G ℓ)) (O j) ∧ ζ j = scale ℓ μ * char μ χ) :
    ∃ W : Waves G ℓ χ m, W.f = w.f := by
  refine ⟨{ w with level := fun m => eq _ ▸ w.level (le _ m), eigen := fun μ => ?_ }, rfl⟩
  obtain ⟨j, p, q⟩ := h μ μ.2
  refine (w.eigen j).mono fun k x => ?_
  rw [defect, defect, q, p (fun y => w.f k (pl y⁻¹ • x)) fun y j m => by simp only [_root_.mul_inv_rev, map_mul, mul_smul, w.level (inv_mem m)]]
  simp [eq]

theorem Joint.exists_constant {φ} (h : Joint G ℓ ℓ' χ η φ) (null : IsNull φ) (ne : v ≠ u) :
    ∃ (i : ι) (W : Waves G ℓ χ (horn E G (node C i))) (W' : Waves G ℓ' η (horn E G (node C i))), W'.f = W.f ∧
      (∀ k g, ∀ u ∈ rad 𝔸[E] G (face (node C i)), W.f k ↑(g * u) = W.f k g) ∧ ¬TendstoZeroL2 (horn E G _) (‖W.f · ·‖ₑ) := by
  obtain ⟨smooth, p, q⟩ := h
  obtain ⟨pl, eq⟩ : ∃ pl : _ × _ →* G.points 𝔸[E], ∀ x, pl x = G.place v x.1 * G.place u x.2 := ⟨.noncommCoprod _ _ (commute_places G ne), fun _ => rfl⟩
  set I := (iwahori G ℓ).prod (iwahori G ℓ')
  have e : fixed ((automorphic G E).comp pl) I = fixed (localRep G v) (iwahori G ℓ) ⊓ fixed (localRep G u) (iwahori G ℓ') := Submodule.ext fun x =>
    ⟨fun h => ⟨fun k m => by simpa [eq] using h (k, 1) ⟨m, one_mem _⟩, fun k m => by simpa [eq] using h (1, k) ⟨one_mem _, m⟩⟩,
      fun h k m => by simpa [eq] using (congrArg (localRep G v k.1) (h.2 _ m.2)).trans (h.1 _ m.1)⟩
  have c (g h) : Commute (op (localRep G v) g) (op (localRep G u) h) := (commute_places G ne g h).map (op (automorphic G E))
  choose O image using fun μ : Subtype (Contracts C) => exists_image (I := I) (.inl _ _) (by simp [I, Subgroup.mem_prod]) (orb (iwahori G ℓ) (step G ℓ μ : _ ⧸ iwahori G ℓ))
  choose O' image' using fun μ : Subtype (Contracts C) => exists_image (I := I) (.inr _ _) (by simp [I, Subgroup.mem_prod]) (orb (iwahori G ℓ') (step G ℓ' μ : _ ⧸ iwahori G ℓ'))
  have a (μ) := IsImage.eigen (image μ) μ.2 (by simp [eq]) (e.le.trans inf_le_left) (proj_eq_mul c e).2 p
  have b (μ) := IsImage.eigen (image' μ) μ.2 (by simp [eq]) (e.le.trans inf_le_right) (proj_eq_mul (fun g h => (c h g).symm) (e.trans (inf_comm ..))).2 q
  obtain ⟨w, mass⟩ := exists_isApproxEigenSequence pl (O := Sum.elim O O') (z := Sum.elim (fun μ => scale ℓ μ.1 * char μ χ) fun μ => scale ℓ' μ.1 * char μ η) (by
      filter_upwards [((KatoIdentity.isOpen_iwahori G ℓ).preimage (G.continuous_component v)).mem_nhds (x := 1) (by simp),
        ((KatoIdentity.isOpen_iwahori G ℓ').preimage (G.continuous_component u)).mem_nhds (x := 1) (by simp)] with g r s
      refine ⟨(_, _), ⟨(iwahori G ℓ).inv_mem r, (iwahori G ℓ').inv_mem s⟩, fun y => eq y ▸ (G.commute_place v ?_ _).mul_right (G.commute_place u ?_ _)⟩ <;>
        simp [eq, component_place_ne, ne, ne.symm]) rfl smooth p.1 null
    (by simpa [Acts, (proj_eq_mul c e).1] using Acts.mul (φ := φ) (A := proj (localRep G v) (iwahori G ℓ)) (B := proj (localRep G u) (iwahori G ℓ')) (a := 1) (b := 1)
          (by simpa [Acts] using tendsto_proj p) (by simpa [Acts] using tendsto_proj q))
    (Sum.rec (a · |>.1) (b · |>.1)) (Sum.rec (a · |>.2) (b · |>.2))
  obtain ⟨i, w, h⟩ := exists_term (IsCompact.image (f := pl) ((KatoIdentity.isCompact_iwahori G ℓ).prod (KatoIdentity.isCompact_iwahori G ℓ'))
    (((G.continuous_place v).fst'.mul (G.continuous_place u).snd').congr (eq · |>.symm)))
    (fun j m => eq j ▸ mul_mem (place_mem_maximalCompact G (KatoIdentity.iwahori_le_integral G ℓ m.1)) (place_mem_maximalCompact G (KatoIdentity.iwahori_le_integral G ℓ' m.2))) w mass
  obtain ⟨W, f⟩ := exists_restriction (ℓ := ℓ) (χ := χ) w (.inl _ _) (by simp [eq]) (fun _ m => ⟨m, one_mem _⟩) fun μ d => ⟨.inl ⟨μ, d⟩, image ⟨μ, d⟩, rfl⟩
  obtain ⟨W', f'⟩ := exists_restriction (ℓ := ℓ') (χ := η) w (.inr _ _) (by simp [eq]) (fun _ m => ⟨one_mem _, m⟩) fun μ d => ⟨.inr ⟨μ, d⟩, image' ⟨μ, d⟩, rfl⟩
  exact ⟨i, W, W', f'.trans f.symm, f ▸ h⟩

end ArthurParameters.Change.Steinberg
