import Gln.ArtinConjecture.AllFields.Lifts.TwistRings.GoodDefs
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Restriction.Retractions
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Euler
noncomputable section
namespace ArtinAllFields.GaloisLifts.TwistRingValuations.TorusDiamondDecomposition
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function BaseChange₃.UnitsAndCharacters DiscreteCohomology EnlargementTwists.Aux LiftingRing.LiftRestriction
open EnlargementTwists
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : LiftingRing.Base F} {S : F.Lev} {v w : F.Prime} {g : F.G} {φ : b.null → F.G}

theorem lc_mul {h} (a : g ∈ Dec v) (c : h ∈ Dec v) : (chosenPlaceAbove₃ v).lc (g * h) = (chosenPlaceAbove₃ v).lc g * (chosenPlaceAbove₃ v).lc h :=
  (lc_ov_eq_toCl (v := v) (⟨g, a, g.2⟩ * ⟨h, c, h.2⟩)).trans ((map_mul ..).trans (congrArg₂ _ (lc_ov_eq_toCl _).symm (lc_ov_eq_toCl _).symm))

theorem eq_tau (s : ¬ Wild v ∧ ¬ Deep v) {x : v.H} (o : IsOfFinOrder x) : ∃ k : ℕ, (chosenPlaceAbove₃ v).lc (tau v) ^ k = x :=
  (tors_lc (tau_tors s)).mem_powers_iff_mem_zpowers.2 ((torsion_tau (chosenPlaceAbove₃ v) s.1 s.2 (isTau_tau s.1).1).le o)

theorem inertia (s : ¬ Wild v ∧ ¬ Deep v) (i : g.1 ∈ v.place.I) : g ∈ Tors v := ⟨v.place.I_le_D i, tors_inertia s.1 s.2 i⟩

theorem isFrob (h : LiftPatterns.IsFrobeniusFamily b φ) (w : b.null) : φ w ∈ Dec w.1 ∧ w.1.place.IsFrob F.G (φ w) := by
  obtain ⟨-, a, f, i⟩ := isFrob_frob w.1
  exact ⟨(w.1.place.D.mul_mem_cancel_left (w.1.place.D.inv_mem (frob_mem w.1))).1 (w.1.place.I_le_D (h w)),
    (φ w).2, a, f, by simpa [mul_assoc] using mul_mem i (h w)⟩

theorem mem_closed (s : ¬ Wild v ∧ ¬ Deep v) (f : v.place.IsFrob F.G g) (K : Subgroup v.H) (c : IsClosed (K : Set v.H))
    (a : (chosenPlaceAbove₃ v).lc g ∈ K) (t : (chosenPlaceAbove₃ v).lc (tau v) ∈ K) (x) : x ∈ K := by
  let L : Subgroup F.G := (K.comap (toCl v.D Set.univ : v.D →* v.H)).map (Subgroup.inclusion inf_le_right)
  have m {g : F.G} (d : g.1 ∈ v.place.D) : g ∈ L ↔ (chosenPlaceAbove₃ v).lc g ∈ K :=
    (Subgroup.mem_map_iff_mem (Subgroup.inclusion_injective _) (x := (⟨g, d, g.2⟩ : v.D))).trans (iff_of_eq (congrArg (· ∈ K) (lc_ov_eq_toCl _).symm))
  obtain ⟨x, d, rfl⟩ := (chosenPlaceAbove₃ v).lc_surj x
  refine (m d).1 (ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers.D_le f (H := L) ((c.preimage (map_continuous (toCl v.D Set.univ))).isCompact.image (continuous_inclusion (inf_le_right : v.D ≤ F.G))).isClosed
    (fun g i => (m (v.place.I_le_D i)).2 ?_) ((m f.mem_D).2 a) x d)
  obtain ⟨k, e⟩ := eq_tau s (tors_lc (inertia s i))
  exact e ▸ pow_mem t k

variable (H : S.Ample)
include H

theorem exists_tors {c : S.LevelClassGroup} (o : IsOfFinOrder c) : ∃ a, IsOfFinOrder a ∧ S.art a = c :=
  let ⟨s, h⟩ := H.hypU.split; ⟨s c, s.toMonoidHom.isOfFinOrder o, h c⟩

theorem exists_frob (m : w ∈ S.primes) (s : ¬ Wild w ∧ ¬ Deep w) (f : w.place.IsFrob F.G g) : ∃ ξ ∈ Ch S.LevelClassGroup ℤ_[p], PadicInt.toZMod (ξ (S.toCl g)) ≠ 0 ∧
    ∀ v ≠ w, v ∈ S.primes → ¬ Wild v ∧ ¬ Deep v → ∀ g ∈ Dec v, PadicInt.toZMod (ξ (S.toCl g)) = 0 := by
  obtain ⟨χ, c, h1, h0⟩ : ∃ χ ∈ Ch w.H (ZMod p), χ ((chosenPlaceAbove₃ w).lc g) = 1 ∧ ∀ x, IsOfFinOrder x → χ x = 0 := by
    obtain ⟨u, hu, un, e⟩ := exists_unr p f
    obtain ⟨χ, c, h⟩ := (chosenPlaceAbove₃ w).exists_additiveCharacter_comp_lc hu
    refine ⟨χ, c, (h _ f.mem_D).symm.trans e, fun x o => ?_⟩
    obtain ⟨k, rfl⟩ := eq_tau s o
    rw [additiveCharacter_pow c]; exact mul_eq_zero_of_right _ ((h _ (tau_mem s.1)).symm.trans (un _ (isTau_tau s.1).1.1.1))
  let M : Subgroup S.H := ⨅ (v : S.primes) (_ : Wild v.1 ∨ Deep v.1), (CommGroup.torsion _).comap (S.proj v).toMonoidHom
  have inM {v x} (h : ¬ Wild v ∧ ¬ Deep v) : S.incl v x ∈ M := Subgroup.mem_iInf.2 fun u => Subgroup.mem_iInf.2 fun d => by
    change IsOfFinOrder (S.proj u _)
    rw [S.proj_incl_of_ne (by rintro rfl; tauto)]; exact .one
  let Z := (M ⊓ (additiveCharacterHom (comp_mem_additiveCharacters c (S.proj ⟨w, m⟩))).ker).map S.art.toMonoidHom ⊔ (powMonoidHom (p ^ 1)).range
  have out : S.toCl g ∉ Z := fun h => by
    obtain ⟨_, ⟨a, ⟨ma, z : χ _ = 0⟩, rfl⟩, _, ⟨y, rfl⟩, e⟩ := Subgroup.mem_sup.1 h
    obtain ⟨y, rfl⟩ := H.surj y
    rw [toCl_lc m f.mem_D] at e
    obtain ⟨d, x, f⟩ := LiftingRing.LiftRestriction.pure H 1 (u := a / S.incl w ((chosenPlaceAbove₃ w).lc g) * y ^ p ^ 1)
      (show S.art _ = 1 by rw [div_mul_eq_mul_div, map_div, div_eq_one, map_mul, map_pow]; exact e) fun v d => ⟨S.proj v y, by
        rw [map_mul, map_pow, mul_div_cancel_right]; exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (M.div_mem ma (inM s)) v) d⟩
    obtain ⟨ψ, c, h1, z, hr⟩ : ∃ ψ ∈ Ch S.H (ZMod p), ψ (S.incl w ((chosenPlaceAbove₃ w).lc g)) = 1 ∧ ψ a = 0 ∧ ψ (root S) = 0 :=
      ⟨_, comp_mem_additiveCharacters c (S.proj ⟨w, m⟩), (congrArg χ (S.proj_incl ⟨w, m⟩ _)).trans h1, z, h0 _ (isOfFinOrder_rt w)⟩
    simpa [additiveCharacter_mul c, additiveCharacter_div c, additiveCharacter_pow c, h1, z, hr] using congrArg ψ f
  have op : IsOpen ((powMonoidHom (p ^ 1) : S.LevelClassGroup →* _).range : Set S.LevelClassGroup) := IsFiniteZpModule.isOpen_range_pow _ _
  replace out := mt (mem_open_of_chars Z (Subgroup.isOpen_mono le_sup_right op) (n := 1) fun y => Subgroup.mem_sup_right ⟨y, rfl⟩) out
  rw [pow_one] at out
  push Not at out
  obtain ⟨ξ, cξ, kill, un⟩ := out
  have tor (x) (o : IsOfFinOrder x) : ξ x = 0 := by
    obtain ⟨a, o, rfl⟩ := exists_tors H o
    have o (v) := (S.proj v).toMonoidHom.isOfFinOrder ‹IsOfFinOrder a›
    exact kill _ (Subgroup.mem_sup_left ⟨a, ⟨Subgroup.mem_iInf.2 fun u => Subgroup.mem_iInf.2 fun _ => o u, h0 _ (o ⟨w, m⟩)⟩, rfl⟩)
  obtain ⟨n, q, σ, e, k⟩ := IsFiniteZpModule.exists_torus (p := p) S.LevelClassGroup
  choose l hl using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (ξ (σ (.ofAdd (Pi.single i 1))))
  let L (x : Multiplicative (Fin n → ℤ_[p])) := x.toAdd ⬝ᵥ l
  have cL : L ∈ Ch _ ℤ_[p] := fun x y => add_dotProduct x.toAdd y.toAdd l
  have m' : (fun x => PadicInt.toZMod (L x)) ∈ Ch _ (ZMod p) := fun x y => by simp [additiveCharacter_mul cL]
  have key (x) : PadicInt.toZMod (L x) = ξ (σ x) := DFunLike.congr_fun (IsFiniteZpModule.pi_ext (f := ⟨additiveCharacterHom m', IsFiniteZpModule.continuous _⟩)
    (f' := ⟨additiveCharacterHom (comp_mem_additiveCharacters cξ σ), IsFiniteZpModule.continuous _⟩) fun i => (congrArg PadicInt.toZMod (single_one_dotProduct i l)).trans (hl i)) x
  replace key (x) : PadicInt.toZMod (L (q x)) = ξ x := (key _).trans (sub_eq_zero.1 ((additiveCharacter_div cξ _ _).symm.trans (tor _ (by simp [k, e]))))
  exact ⟨_, comp_mem_additiveCharacters cL q, (key _).trans_ne un, fun v ne m' s g d => (key _).trans (kill _ (Subgroup.mem_sup_left
    ⟨_, ⟨inM s, (congrArg χ (S.proj_incl_of_ne (u := ⟨w, m⟩) ne.symm _)).trans (additiveCharacter_one c)⟩, (toCl_lc m' d).symm⟩))⟩

theorem exists_classGroup_hom_diamond {M : Type} [CommMonoid M] (v : Shallow S) {t : M} (h : t ^ LiftingRing.Δ v.1.1 = 1) :
    ∃ c : S.LevelClassGroup →* M, (∀ u : Shallow S, c (S.toCl (tau u.1.1)) = if u = v then t else 1) ∧ ∀ a ∈ classesKilledByTypedTwists S, c a = 1 := by
  obtain ⟨_ | k, e, card, δ⟩ := LiftingRing.LiftRestriction.Δ_spec v.2.2
  · obtain rfl : t = 1 := by simpa [e] using h
    exact ⟨1, by simp⟩
  obtain ⟨η, hη, one, -, z⟩ := exists_retr H v.1.2 v.2 ((δ _).2 le_rfl)
  obtain ⟨ξ, c, rfl⟩ := exists_additiveCharacter_comp_toCl hη
  rw [e] at h card
  have z0 {a} (k : ξ a = 0) : AddChar.zmodChar _ h (ξ a) = 1 := by simp [k]
  refine ⟨(AddChar.zmodChar _ h).toMonoidHom.comp (additiveCharacterHom c), fun u => ?_, ?_⟩
  · split_ifs with e
    · subst e; exact (congrArg (AddChar.zmodChar _ h) one).trans (by simpa using AddChar.zmodChar_apply' h 1)
    · exact z0 (z u.1.1 (fun k => e (Subtype.ext (Subtype.ext k))) _ (tau_mem u.2.1) (.inl ⟨u.1.2, u.2⟩))
  rintro _ ⟨a, ⟨o, q⟩, rfl⟩
  refine z0 ((additiveCharacter_eq_sum_incl_proj (comp_mem_additiveCharacters c S.art) a).trans (Finset.sum_eq_zero fun u _ => ?_))
  replace o : IsOfFinOrder (S.proj u a) := (S.proj u).toMonoidHom.isOfFinOrder o
  change ξ (S.art _) = 0
  obtain rfl | ne := eq_or_ne u v.1
  · obtain ⟨j, hj⟩ := eq_tau v.2 o
    replace q := q _ v.2.1 v.2.2
    rw [torsion_tau (chosenPlaceAbove₃ v.1.1) v.2.1 v.2.2 (isTau_tau v.2.1).1, Nat.card_zpowers] at card
    rw [← hj, ← pow_mul', ← orderOf_dvd_iff_pow_eq_one, card, Nat.mul_dvd_mul_iff_left (one_lt_q F).le] at q
    rw [← hj, map_pow, map_pow, additiveCharacter_pow c, (ZMod.natCast_eq_zero_iff _ _).2 q, zero_mul]
  · obtain ⟨g, d, e⟩ := (chosenPlaceAbove₃ u.1).lc_surj (S.proj u a)
    rw [← e, ← toCl_lc u.2 d]
    exact z u.1 (Subtype.val_injective.ne ne) g d (.inr ⟨d, (tor_iff (chosenPlaceAbove₃ u.1) d).2 (e ▸ o)⟩)

variable (m : ∀ w : b.null, w.1 ∈ S.primes) (hφ : LiftPatterns.IsFrobeniusFamily b φ)
include m hφ

theorem exists_coords : ∃ π : S.LevelClassGroup →ₜ* Multiplicative (b.null → ℤ_[p]), ∀ w, π (S.toCl (φ w)) = .ofAdd (Pi.single w 1) := by
  have s (w : b.null) := b.shallow _ (b.null_le w.2)
  choose ξ c u z using fun w => exists_frob H (m w) (s w) (isFrob hφ w).2
  let A : Matrix b.null b.null ℤ_[p] := .of fun i j => ξ i (S.toCl (φ j))
  have d : (PadicInt.toZMod.mapMatrix A).IsDiag := fun i j ne => z i j.1 (Subtype.val_injective.ne ne.symm) (m j) (s j) _ (isFrob hφ j).1
  have un : IsUnit A.det := by
    rw [← notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, RingHom.map_det, ← d.diagonal_diag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => u i
  refine ⟨⟨.mk' (fun a => .ofAdd (A⁻¹.mulVec (ξ · a))) fun x y => ?_, IsFiniteZpModule.continuous (p := p) _⟩, fun w => funext fun i => ?_⟩
  · rw [← ofAdd_add, ← Matrix.mulVec_add]; congr; exact funext fun i => c i x y
  · exact (congrFun₂ (A.nonsing_inv_mul un) i w).trans (Pi.single_apply w (1 : ℤ_[p]) i).symm

theorem exists_split : ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsFiniteZpModule p G) (_ : IsMulTorsionFree G), Nonempty (TwistRingValuations.Split S φ G) := by
  obtain ⟨π, hπ⟩ := exists_coords H m hφ
  obtain ⟨n, q, s₀, e₀, k⟩ := IsFiniteZpModule.exists_torus (p := p) S.LevelClassGroup
  obtain ⟨s, e, hs⟩ : ∃ s : _ →ₜ* S.LevelClassGroup, (∀ g, q (s g) = g) ∧ ∀ w, s (q (S.toCl (φ w))) = S.toCl (φ w) := by
    have o (a) : IsOfFinOrder (a / s₀ (q a)) := by simp [k, e₀]
    obtain ⟨f, hf⟩ := IsFiniteZpModule.exists_lift (p := p) (G := CommGroup.torsion S.LevelClassGroup) fun w => ⟨_, o (S.toCl (φ w))⟩
    refine ⟨⟨.mk' (fun g => s₀ g * f (π (s₀ g))) fun x y => by simp only [map_mul]; exact mul_mul_mul_comm .., IsFiniteZpModule.continuous (p := p) _⟩,
      fun g => (map_mul q _ _).trans (by rw [e₀, (k _).1 (f _).2, mul_one]), fun w => ?_⟩
    change s₀ _ * (f _).1 = _
    rw [← div_eq_one.1 ((map_div π _ _).symm.trans (π.toMonoidHom.isOfFinOrder (o _)).eq_one'), hπ, hf, mul_div_cancel]
  have τ (v : Shallow S) : IsOfFinOrder (S.toCl (tau v.1.1)) := tors_toCl (tau_tors v.2)
  have du (v : S.primes) {x} (o : IsOfFinOrder x) (h : ¬ Wild v.1 → ¬ Deep v.1 → x ^ F.q = 1) : S.art (S.incl v.1 x) ∈ classesKilledByTypedTwists S := by
    refine ⟨_, ⟨(S.incl v.1).toMonoidHom.isOfFinOrder o, fun u a d => show S.proj u (S.incl v.1 x) ^ _ = _ from ?_⟩, rfl⟩
    obtain rfl | ne := eq_or_ne u v
    · rw [S.proj_incl, h a d]
    · rw [S.proj_incl_of_ne (Subtype.val_injective.ne ne), one_pow]
  refine ⟨_, _, _, inferInstance, inferInstance, ⟨q, s, e, hs, fun c => ?_, fun v => ?_, fun M _ t h => ?_, .of_hom (π.comp s)⁻¹ fun w => ?_⟩⟩
  · obtain ⟨a, o, h⟩ := exists_tors H (c := c / s (q c)) (by simp [k, e])
    rw [← h, ← S.prod_incl_proj a, map_prod]
    refine prod_mem fun v _ => ?_
    replace o : IsOfFinOrder (S.proj v a) := (S.proj v).toMonoidHom.isOfFinOrder o
    by_cases s : ¬ Wild v.1 ∧ ¬ Deep v.1
    swap; · exact Submonoid.subset_closure (.inl (du v o fun a d => (s ⟨a, d⟩).elim))
    obtain ⟨j, hj⟩ := eq_tau s o
    rw [← hj, map_pow, map_pow, ← toCl_lc v.2 (tau_mem s.1)]
    exact Submonoid.powers_le.2 (Submonoid.subset_closure (.inr ⟨⟨v, s⟩, rfl⟩)) ((τ ⟨v, s⟩).inv.mem_powers_iff_mem_zpowers.2 (by simp))
  · obtain ⟨a, h, card, -⟩ := LiftingRing.LiftRestriction.Δ_spec v.2.2
    rw [toCl_lc v.1.2 (tau_mem v.2.1), ← map_pow, ← map_pow]
    refine ⟨du _ (tors_lc (tau_tors v.2)).pow fun _ _ => ?_, a, h⟩
    rw [← pow_mul', ← card, ← orderOf_dvd_iff_pow_eq_one]; exact Subgroup.orderOf_dvd_natCard _ (tors_lc (tau_tors v.2))
  · choose c a d using fun v => exists_classGroup_hom_diamond H v (h v)
    obtain ⟨r, hr⟩ : ∃ r : S.LevelClassGroup →* S.LevelClassGroup, ∀ a, r a = s (q a) / a := ⟨(s.comp q).toMonoidHom / .id _, fun _ => rfl⟩
    refine ⟨(∏ v, c v).comp r, fun v => ?_, fun x hx => ?_, fun g => by simp [hr, e]⟩
    · rw [MonoidHom.comp_apply, hr, (k _).1 (τ v).inv]; simp [a]
    · rw [MonoidHom.comp_apply, hr, (k x).1 (hx.elim fun _ h => h.2 ▸ S.art.toMonoidHom.isOfFinOrder h.1.1), map_one, one_div]
      exact (∏ v, c v).ker.inv_mem (by simp [d _ x hx])
  · change (π (s _))⁻¹ = _
    rw [map_inv, map_inv, map_inv, inv_inv, hs, hπ]

end ArtinAllFields.GaloisLifts.TwistRingValuations.TorusDiamondDecomposition
