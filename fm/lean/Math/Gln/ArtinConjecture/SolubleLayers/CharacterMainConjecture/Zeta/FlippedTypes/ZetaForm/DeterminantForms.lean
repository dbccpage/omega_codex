import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Frames
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Points
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Join
open Z Mix Filter Ultra
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {K : LimitField p} {T : Set (Place p)}
variable {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W]
open Iwasawa IsLocalRing Topology

section
variable {G H : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H]

variable (p W) in
def lam (inc : G →ₜ* H) : Iwasawa ℤ_[p] G →+* Iwasawa W H := (push W inc).toRingHom.comp (mapCoeff G (algebraMap _ W))

theorem lam_of (inc : G →ₜ* H) (g) : lam p W inc (of _ g) = of W (inc g) := by simp [lam]

theorem exists_algPt (inc : G →ₜ* H) (E : Iwasawa W H →ₐ[W] 𝕌 p) (χ : G →ₜ* (Qp p)ˣ) (h : ∀ g, ‖(χ g).1 - 1‖ < 1) (e : ∀ g, E (of W (inc g)) = Mix.emb (χ g).1) :
    ∃ f : Iwasawa ℤ_[p] G →ₐ[ℤ_[p]] Qp p, (∀ x, E (lam p W inc x) = Mix.emb (f x)) ∧ ∀ g, f (of _ g) = χ g := by
  let _ := (ofZp p).toAlgebra
  have n : ∀ a : ℤ_[p], ‖ofZp p a‖ = ‖a‖ := fun a => (norm_const _).trans (norm_algebraMap' ℂ_[p] (a : ℚ_[p]))
  have : FaithfulSMul ℤ_[p] (𝕌 p) := (faithfulSMul_iff_algebraMap_injective _ _).2 (AddMonoidHomClass.isometry_of_norm _ n).injective
  have : Coef p ℤ_[p] := ⟨inferInstance, fun a => (n a).trans_le a.2, fun a h => (n a).trans_lt (PadicInt.mem_nonunits.1 h), fun _ => rfl⟩
  have : CA.IsCNL ℤ_[p] := {}
  obtain ⟨F, h1, h2, -, h3⟩ := PointsOnArcs.exists_pt_mem ℤ_[p] χ h
  let i : Qp p →ₐ[ℤ_[p]] 𝕌 p := ⟨Mix.emb, fun _ => rfl⟩
  let j := AlgEquiv.ofInjective i Mix.emb.injective
  obtain ⟨f, k⟩ : ∃ f : _ →ₐ[ℤ_[p]] Qp p, ∀ x, Mix.emb (f x) = F x :=
    ⟨j.symm.toAlgHom.comp (F.codRestrict _ (h2 i.range fun _ => ⟨_, rfl⟩)), fun x => congrArg Subtype.val (j.apply_symm_apply _)⟩
  obtain rfl := h3 ⟨E.toRingHom.comp (lam p W inc), fun a => show E (lam p W inc _) = ofZp p a by rw [← Coef.zp (W := W)]; simp [lam]⟩
    fun g => (congrArg E (lam_of inc g)).trans (e g)
  exact ⟨f, fun x => (k x).symm, fun g => Mix.emb.injective ((k _).trans (h1 g))⟩

instance [IsFiniteZpModule p H] (inc : G →ₜ* H) : IsLocalHom (lam p W inc) := ⟨fun x u => by
  have := IsLocalHom.of_surjective (aug ℤ_[p] G).toRingHom fun a => ⟨_, AlgHom.commutes _ a⟩
  refine isUnit_of_map_unit (aug ℤ_[p] G).toRingHom _ (by_contra fun n => ?_)
  obtain ⟨b, e⟩ := (show IsUnit (algebraMap _ W (aug ℤ_[p] G x)) by simpa [lam] using u.map (aug W H)).exists_right_inv
  refine (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg (algebraMap W (𝕌 p) (algebraMap _ W (aug ℤ_[p] G x)))) ?_ (Coef.le (p := p) b)).ne
    (by rw [← norm_mul, ← map_mul, e, map_one, norm_one])
  rw [Coef.zp]
  exact ((norm_const _).trans (norm_algebraMap' ℂ_[p] (aug ℤ_[p] G x : ℚ_[p]))).trans_lt (PadicInt.mem_nonunits.1 n)⟩
end

theorem continuous_pt {A X : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [TopologicalSpace X] (f : A →+* 𝕌 p) (le : ∀ x, ‖f x‖ ≤ 1)
    (lt : ∀ x, ¬ IsUnit x → ‖f x‖ < 1) {h : X → A} (c : IsCont A h) : Continuous fun x => f (h x) := Metric.continuous_iff'.2 fun x r r0 => by
  obtain ⟨k, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal A) (J := small f le r0)
    (fun a n => (exists_pow_lt_of_lt_one r0 (lt a n)).imp fun n h => show ‖_‖ < r by simpa using h) (IsNoetherian.noetherian _)
  exact (isCont_self_iff.1 c k x).mono fun y h => by rw [dist_eq_norm, ← map_sub]; exact l h

theorem isCont_of_isCocycle {L : Leg p} {h} (c : L.IsCoc h) : IsCont (Iwasawa ℤ_[p] L.𝒢) fun s : L.K.fixingSubgroup => h s :=
  isCont_self_iff.2 fun n s => ((c.cont n).eventually_eq s).mono fun _ e => jacobson_eq_maximalIdeal (⊥ : Ideal (Iwasawa ℤ_[p] L.𝒢)) bot_ne_top ▸ Ideal.Quotient.eq.1 e

variable {fr : Frame t K}

theorem isForm_sum {σ : Type} [Fintype σ] (θ : σ → Iwasawa W (Cl K.toSubgroup T)) {F : σ → fr.Form T W} (h : ∀ l, fr.IsForm (F l)) :
    ∃ X : fr.Form T W, fr.IsForm X ∧ ∀ χ c, Mix.val X χ c = ∑ l, ev T W χ (θ l) * Mix.val (F l) χ c := by
  refine ⟨fun x => ∑ l, θ l * F l x, ⟨fun x hx i => ?_, fun x hx i j n e => by simp only [fun l => (h l).alt x hx i j n e, mul_neg, Finset.sum_neg_distrib]⟩, fun χ c => ?_⟩
  · refine Set.mem_of_eq_of_mem ?_ (Submodule.sum_mem _ (t := .univ) fun l _ => Submodule.smul_mem _ (θ l) ((h l).cocycleInEachVariable x hx i))
    funext g u; simp
  · simp only [Mix.val, Gal.app, Function.comp, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; simp only [mul_left_comm]

theorem app_det {n G A R : Type} [Fintype n] [DecidableEq n] [CommRing A] [CommRing R] (f : A →+* R) (y : n → G → n → A) (c : n → G →₀ R) :
    Gal.app (fun x => f (Matrix.of fun i => y i (x i)).det) c = (Matrix.of fun i j => Gal.val (c i) fun g => f (y i g j)).det := by
  have := (Matrix.detRowAlternating (n := n) (R := R)).toMultilinearMap.map_sum_finset (fun i g => c i g • (f ∘ y i g)) fun i => (c i).support
  simp only [MultilinearMap.map_smul_univ] at this
  simp only [f.map_det]
  exact this.symm.trans (congrArg Matrix.det (funext₂ fun i j => Finset.sum_apply ..))

theorem exists_row {n G A : Type} [Fintype n] [DecidableEq n] [CommRing A] (y : n → G → n → A) (x : n → G) (i) :
    ∃ l : (n → A) →ₗ[A] A, ∀ g, (Matrix.of fun j => y j (Function.update x i g j)).det = l (y i g) :=
  ⟨Matrix.detRowAlternating.toMultilinearMap.toLinearMap (fun j => y j (x j)) i, fun g => congrArg Matrix.det (funext (Function.apply_update y x i g))⟩

theorem toGQ_decAt_eq_loc (i : MixedPrime fr) (s) : toAbsoluteGalois p (decAt B i.base s) = B.loc i.g s := by simpa [decAt, MixedPrime.g] using (B.loc_mul_left 1 i.g s).symm

theorem place_eq (j) : fr.place j = (ix fr j).base⁻¹ • B.place 1 := by rw [Frame.place, show (ix fr j).base = fr.base j from rfl]

def MixedPrime.loc (i : MixedPrime fr) (χ : Twist K) (s : Γ p) : (Qp p)ˣ := χ (Lines.inK _ (decAt B i.base s))

section
variable (fixed : IsFixedField K.toSubgroup) {i : MixedPrime fr} {L : Leg p} (hL : L.IsAt t star (fixedGrp K) i.g)
include fixed hL

theorem decAt_mem {s} : decAt B i.base s ∈ K ↔ s ∈ L.K.fixingSubgroup := by rw [← mem_fixed fixed, toGQ_decAt_eq_loc, hL.field]

theorem H_eq : .closure (decAt B i.base ⁻¹' K) = L.K.fixingSubgroup :=
  (congrArg _ (Set.ext fun _ => decAt_mem fixed hL)).trans (Subgroup.closure_eq _)

theorem toCl_decAt (s : L.K.fixingSubgroup) {x : K.toSubgroup} (h : x = decAt B i.base s) : toCl _ T x = toCl _ T ⟨B.dec i.g s, (hL.field s).1 s.2⟩ := by
  let a : K.toSubgroup := ⟨(ofAbsGaloisRat p i.g)⁻¹ * i.base, fixed _ (by simp [MixedPrime.g])⟩
  refine (show _ = toCl _ T (a * x * a⁻¹) by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]).trans (congrArg _ (Subtype.ext ?_))
  simpa [a, h, decAt, mul_assoc] using (B.dec_mul_left 1 i.g s).symm

theorem toClassGroup_decAt (s : L.K.fixingSubgroup) : toCl K.toSubgroup T (Lines.inK _ (decAt B i.base s)) = toCl _ T ⟨B.dec i.g s, (hL.field s).1 s.2⟩ :=
  toCl_decAt fixed hL s (congrArg Subtype.val (show Lines.inK K.toSubgroup _ = _ from dif_pos ((decAt_mem fixed hL).2 s.2)))

theorem exists_back {w : Place p} (hw : w = i.base⁻¹ • B.place 1) : ∃ e : ↥(w.D ⊓ K.toSubgroup) →ₜ* L.K.fixingSubgroup, ∀ x, x.1 = decAt B i.base (e x) := by
  subst hw
  have : ∀ x : ↥((i.base⁻¹ • B.place 1).D ⊓ K.toSubgroup), ∃ s : L.K.fixingSubgroup, x.1 = decAt B i.base s := fun x => by
    obtain ⟨s, e⟩ := B.exists_dec 1 (x := i.base * x * i.base⁻¹) (Place.mem_D.2 (by simp [mul_smul, Place.mem_D.1 x.2.1]))
    have : x.1 = decAt B i.base s := by simp [decAt, e, mul_assoc]
    exact ⟨⟨s, (decAt_mem fixed hL).1 (this ▸ x.2.2)⟩, this⟩
  choose e he using this
  have k : ∀ x, toAbsoluteGalois p x.1 = B.locHom i.g (e x) := fun x => (congrArg _ (he x)).trans (toGQ_decAt_eq_loc ..)
  exact ⟨⟨.mk' e fun a b => Subtype.ext (B.loc_injective i.g (by simp only [← B.locHom_apply, Subgroup.coe_mul, map_mul, ← k])),
    continuous_induced_rng.2 (((map_continuous (B.locHom i.g)).isClosedEmbedding (B.loc_injective _)).continuous_iff.2
      (((map_continuous (toAbsoluteGalois p)).comp continuous_subtype_val).congr k))⟩, he⟩
end

set_option maxHeartbeats 600000 in
theorem exists_form [IsFiniteZpModule p (Cl K.toSubgroup T)] (fixed : IsFixedField K.toSubgroup) (hT : IsLevel K T) (z : P.Roots p) {L : MixedPrime fr → Leg p}
    (hL : ∀ i, (L i).IsAt t star (fixedGrp K) i.g) {inc : ∀ i, (L i).𝒢 →ₜ* Cl K.toSubgroup T}
    (hi : ∀ i s, inc i ((L i).A.gal s) = toCl _ T ⟨B.dec i.g s, ((hL i).field s).1 s.2⟩)
    {h : ∀ i : MixedPrime fr, i.Fib → Γ p → Iwasawa ℤ_[p] (L i).𝒢} (coc : ∀ i j, (L i).IsCoc (h i j)) :
    ∃ F : fr.Form T W, fr.IsForm F ∧ ∀ χ c (f : ∀ i, Iwasawa ℤ_[p] (L i).𝒢 →ₐ[ℤ_[p]] Qp p), IsPt T χ → fr.IsStar z χ c →
      (∀ i x, ev T W χ (lam p W (inc i) x) = Mix.emb (f i x)) →
      Mix.val F χ c = algebraMap ℂ_[p] _ (∏ i : MixedPrime fr, (Matrix.of fun a b : i.Fib => expStar z (i.loc χ) (fr.s a) (f i ∘ h i b)).det) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : MixedPrime fr → 𝔾 p → Γ p, ∀ i s, σ i (decAt B i.base s) = s := ⟨fun i x => Function.invFun (B.loc i.g) (toAbsoluteGalois p x), fun i s =>
    (congrArg _ (toGQ_decAt_eq_loc i s)).trans (Function.leftInverse_invFun (B.loc_injective _) s)⟩
  obtain ⟨R, hR⟩ : ∃ R : MixedPrime fr → Γ p → Fin fr.n → Iwasawa W (Cl K.toSubgroup T), ∀ i s j,
    R i s j = if e : ix fr j = i then lam p W (inc i) (h i ⟨j, e⟩ s) else 0 := ⟨_, fun _ _ _ => rfl⟩
  let y := fun j x => R (ix fr j) (σ (ix fr j) x)
  have ct := fun i j => (isCont_of_isCocycle (coc i j)).localHom (lam p W (inc i))
  refine ⟨fun x => (Matrix.of fun j => y j (x j)).det, ⟨fun x _ j => ?_, fun x _ a b n e => ?_⟩, fun χ c f hχ hc hf => ?_⟩
  · obtain ⟨l, hl⟩ := exists_row y x j
    obtain ⟨e, he⟩ : ∃ e : ↥((fr.place j).D ⊓ K.toSubgroup) →ₜ* (L (ix fr j)).K.fixingSubgroup, ∀ x, x.1 = decAt B (ix fr j).base (e x) :=
      exists_back fixed (hL (ix fr j)) (place_eq j)
    have k : ∀ x, y j x.1 = R (ix fr j) (e x) := fun x => congrArg (R _) ((congrArg _ (he x)).trans (hσ ..))
    simp only [hl, k]
    refine ⟨fun a b => funext fun u => ?_, .pi fun _ => .map (.pi fun a => ?_) l, fun _ h => h.elim⟩
    · have : R (ix fr j) (e (a * b)) = R (ix fr j) (e a) + of W (toCl K.toSubgroup T ⟨a, a.2.2⟩) • R (ix fr j) (e b) := funext fun k => by
        rw [toCl_decAt fixed (hL _) _ (he a), ← hi, map_mul]
        simp only [Pi.add_apply, Pi.smul_apply, hR]
        split_ifs <;> simp [(coc _ _).mul, lam_of]
      have m : ∀ {G A : Type} [Group G] [CommRing A] (χ : G →* Aˣ) g v, (MatRep.ofChar χ).lin g (fun _ => v) u = (χ g : A) • v := fun χ g v => by
        change (((χ g : _) • (1 : Matrix Unit Unit _)).mulVec fun _ => v) u = _
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
      rw [this, l.map_add, l.map_smul]
      exact congrArg _ (m (universalChar W K.toSubgroup T) ⟨a, a.2.2⟩ _).symm
    · simp only [hR]; split_ifs
      exacts [(ct _ _).comp (map_continuous e), .const _]
  · refine Eq.trans (congrArg Matrix.det (funext fun j => ?_)) (Matrix.detRowAlternating.map_swap (fun j => y j (x j)) n)
    exact congrArg (fun i => R i (σ i (x (Equiv.swap a b j)))) (Equiv.apply_swap_eq_self (v := ix fr) (Subtype.ext e) j).symm
  refine (app_det (ev T W χ).toRingHom y c).trans ?_
  rw [Matrix.BlockTriangular.det_fintype (b := ix fr) fun a b n => by simp [y, hR, n.ne, Finsupp.linearCombination_apply], map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext ?_)
  rintro ⟨a, rfl⟩ b
  have e : (f _ ∘ h _ b ∘ σ (ix fr a)) ∘ decAt B (fr.base a) = f _ ∘ h _ b := funext fun s => congrArg (f _ ∘ h _ b) (hσ (ix fr a) s)
  have k := hc.val a (f _ ∘ h _ b ∘ σ (ix fr a))
  rw [e, show fr.H a = _ from H_eq (i := ix fr a) fixed (hL (ix fr a))] at k
  refine Eq.trans (congrArg (Gal.val (c a)) (funext fun g => (congrArg (ev T W χ) ((hR ..).trans (dif_pos b.2))).trans (hf ..)))
    (k ⟨fun s hs r hr => ?_, fun φ => φ.toContinuousLinearMap₁.continuous.comp_continuousOn (continuousOn_iff_continuous_restrict.2 ?_)⟩)
  · have : f _ (of _ ((L (ix fr a)).A.gal ⟨s, hs⟩)) = fr.loc χ a s := Mix.emb.injective (by rw [← hf, lam_of, hi, ← toClassGroup_decAt fixed (hL _), hχ.ev_of hT]; rfl)
    rw [Function.comp_apply, (coc _ b).mul ⟨s, hs⟩ ⟨r, hr⟩, map_add, map_mul, this]; rfl
  · exact (AddMonoidHomClass.isometry_of_norm Mix.emb PointsOnArcs.norm_emb).comp_continuous_iff.1
      ((continuous_pt (ev T W χ).toRingHom (hχ.norm_le hT) (fun _ => hχ.norm_lt hT) (ct _ b)).congr fun _ => hf ..)

end ArtinSoluble.C.Zeta.Flip.Join
