import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Tower
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Comparison
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.NormCentre
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaInvolution
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ArtinAtP
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.Tower
open IsLocalRing
open Z (Reached reached_K)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ : Type} [CommRing Λ] [IsLocalRing Λ] (𝒯 : Tower D Λ) {L L₁ : LimitField p}
  (h : Reached D.toR L)

variable [D.B.Over L.toSubgroup] [D.B.Over L₁.toSubgroup]

variable [IsIso D.B] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (maximalIdeal Λ) Λ] {V : Values D.B D.basic} (hV : V.Laws)
  {S : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] (b : Bool)

theorem euler {w : Place p} {φ : L.toSubgroup} (hw : w ∉ pPlaces p) (e : (𝒯.fam L h).EulerAt (w.prime L)) (hφ : w.IsFrob L φ) :
    (𝒯.forms h).Euler (Ch.res (br D b) h.le) w (((𝒯.fam L h).H w).comp (.C (((cond b (D.ω φ) 1 : ℤˣ) : ℤ) : Λ) * .X)) :=
  (𝒯.hasLims h).euler ((isFix_branchCharacter D b).res _) hw e (fun _ m => br_unramifiedOutside D b ∅ w id _ m) hφ fun x _ => by
    rw [map_intCast, ← map_intCast (algebraMap ℂ_[p] (Ultra ℂ_[p]))]
    cases b; exacts [congrArg _ Int.cast_one, rfl]

include hV

theorem hasΘ (hS : D.pR ⊆ S) : V.HasΘ (𝒯.forms h) (Ch.res (br D b) h.le) S :=
  hV.hasΘ _ (𝒯.interpolates L h) ((𝒯.level L h).subset.trans hS) ((isFix_branchCharacter D b).res _) (fun _ => branchCharacter_mem D b _)
    fun w hw _ k => br_unramifiedOutside D b S w hw _ k

theorem hasΘ_of_eulerAt (e : (𝒯.fam L h).EulerAt D.R) : V.HasΘ (𝒯.forms h) (Ch.res (br D b) h.le) S := by
  have lv : IsLevel L.toSubgroup S := Fact.out
  have := Fact.mk (lv.union (D.R_primeSet.mono (L := L.toSubgroup) (h.le.trans D.K_le_F)))
  refine LevelDescent₂.descend (L := L) (P := fun S _ => V.HasΘ (𝒯.forms h) (Ch.res (br D b) h.le) S) (T := S ∪ D.R) Set.subset_union_left
    (𝒯.hasΘ h hV b (Set.union_subset_union_left _ lv.2)) fun U U' _ _ le w m n eq k => ?_
  replace m := m.resolve_left (mt (@le w) n)
  obtain ⟨φ, hφ⟩ := w.exists_isFrob L
  lift φ to L.toSubgroup using hφ.1
  exact k.remove hV n eq hφ (𝒯.euler h b (D.R_good m).1 (fun x hx v ⟨g, hg, q⟩ => e x hx v (q ▸ D.R_primeSet.stable g (D.K_le_F (h.le hg)) w m)) hφ)
    (.inr (LevelDescent₂.good_inf h.le (lv.2.trans le) (D.R_good m) hφ))

theorem artin_ω_of (h₁ : Reached D.toR L₁) {T} [Fact (IsLevel L.toSubgroup T)] [Fact (IsLevel L₁.toSubgroup S)] (lt : L₁ < L) (e : L₁ = L ⊓ D.Kω)
    (hS : D.pR ⊆ S) (sub : S ⊆ T) (prim : ∀ b t, (𝒯.Θ h V b T t).Primitive) :
    Sim _ (fun t => ∏ b, 𝒯.Θ h V b S t) fun t => down D.B lt.le (subset_refl S) (.id Λ) (𝒯.Θ h₁ V b S t) := by
  have := level_up lt.le T
  have one (b) : Ch.res (br D b) h₁.le = 1 := ContinuousMonoidHom.ext fun g => br_eq_one_of_mem D b (e.le g.2).2
  have mem (g) (m : g ∈ L) : g ∈ L₁ ↔ D.ω g = 1 := by simp [e, D.mem_Kω, m, h.le m]
  obtain ⟨a, m, n⟩ := SetLike.exists_of_lt lt
  have ha := (Int.units_eq_one_or _).resolve_left (mt (mem a m).2 n)
  have k₁ {S} [Fact (IsLevel L₁.toSubgroup S)] (hS : D.pR ⊆ S) : V.IsΘ (𝒯.forms h₁) 1 S (𝒯.Θ h₁ V b S) := by rw [← one b]; exact 𝒯.hasΘ h₁ hV b hS
  have k {S} [Fact (IsLevel L.toSubgroup S)] (hS : D.pR ⊆ S) (b) : V.IsΘ (𝒯.forms h) (1 * Ch.res (br D b) h.le) S (𝒯.Θ h V b S) := by
    rw [one_mul]; exact 𝒯.hasΘ h hV b hS
  refine hV.isU.artin (.id Λ) sub lt.le (𝒯.forms_rel_baseChange h h₁ lt.le) (μ := fun b => Ch.res (br D b) h.le) (Bool.injective_iff.2 fun q => ?_)
    (Subgroup.relIndex_eq_two_iff.2 ⟨a, m, fun g hg => ?_⟩).symm (fun b => ⟨one b, fun w hw _ k => br_unramifiedOutside D b S w hw _ k⟩)
    (k hS) (k₁ hS) (k (hS.trans sub)) (k₁ (hS.trans sub)) (.inl prim)
  · have : (1 : ℂ_[p]) = (D.ω a : ℤ) := congrArg (fun χ : Ch L => (χ ⟨a, m⟩ : ℂ_[p])) q
    norm_num [ha] at this
  · rcases Int.units_eq_one_or (D.ω g) with q | q <;> simp [mem g hg, mem (g * a) (mul_mem hg m), q, ha]

theorem flip_of (hc : ∀ g ∈ L.toSubgroup, D.c * g * D.c⁻¹ ∈ L.toSubgroup) (sq : D.c * D.c ∈ L) (h₀ : D.c ∉ D.B.E₀) (cS : ∀ w, D.c • w ∈ S → w ∈ S)
    (hS : D.pR ⊆ S) (deep : ∀ w ∈ S, w ∉ pPlaces p → w.IsDeep L) [Algebra ℤ_[p] Λ] (η : Cl L.toSubgroup S →* Λˣ) (hη)
    (e : ∀ g, η (toCl _ S g) = algebraMap ℤ_[p] Λ (D.sqrtEps ⟨g, h.le g.2⟩)) (deg : ∀ w ∉ D.pR, ((𝒯.fam L h).H w).natDegree ≤ p)
    (H_c : ∀ w ∉ D.pR, ((𝒯.fam L h).H w).reflect p = .C (((𝒯.fam L h).H w).coeff p) * (𝒯.fam L h).H (D.c • w))
    {T} [Fact (IsLevel L.toSubgroup T)] (le : S ⊆ T) (good : ∀ w ∈ T \ S, D.Good w ∧ w.IsDeep L) {t} (pr : (𝒯.Θ h V b T t).Primitive) :
    let F := (edge D.B L S).twist η hη (𝒯.Θ h V b S t)
    ∃ (u : ((edge D.B L S).units.𝔸 Λ)ˣ) (v : (Iwasawa Λ (Cl L.toSubgroup S))ˣ),
      Edge.map (isHom_conj_inv D.B (L := L) (L₁ := L) D.c hc cS) (.id Λ) F = Edge.ofD Λ _ u.1 * algebraMap _ _ v.1 * F := by
  have cj := Z.conj_mem_iff (L := L) hc
  have lv : IsLevel L.toSubgroup S := Fact.out
  have st (w) (m : w ∈ S) : D.c • w ∈ S := cS _ (smul_smul D.c D.c w ▸ lv.stable _ sq w m)
  have has {U} [Fact (IsLevel L.toSubgroup U)] (s : S ⊆ U) := 𝒯.hasΘ h hV b (hS.trans s)
  have key := LevelDescent₂.descend (L := L) (P := fun U _ => ∀ U₁ [Fact (IsLevel L.toSubgroup U₁)] (k : ∀ w, D.c • w ∈ U ↔ w ∈ U₁) (s : S ⊆ U) (s₁ : S ⊆ U₁),
    LevelDescent₂.Mult (LevelDescent₂.centre D.B η hη s (𝒯.Θ h V b U t)) (Edge.map (isHom_conj_inv D.B (L := L) (L₁ := L) D.c hc fun w => (k w).1) (.id Λ)
      (LevelDescent₂.centre D.B η hη s₁ (𝒯.Θ h V b U₁ t)))) le ?top ?step S (fun w => ⟨cS w, st w⟩) subset_rfl subset_rfl
  case top =>
    intro U₁ _ k s s₁
    have S₀ := (𝒯.level _ h).subset.trans hS
    refine Values.IsΘ.flip_two (has s) (has s₁) hV (𝒯.polarised _ h hc sq) h₀ (res_branchCharacter_sq h b) (conj_branchCharacter h b hc)
      (fun w hw g k => br_unramifiedOutside D b ∅ w hw ⟨g, h.le g.2⟩ k) k (S₀.trans s) (S₀.trans s₁)
      (fun w m n => (em _).elim (deep w · n) fun k => (good w ⟨m, k⟩).2) _ _ _ _ (by simp [LevelDescent₂.map_toCl]) (fun x hx g => ?_) pr
    rw [← D.sqrtEps_spec.1 ⟨g, h.le g.2⟩]; simp [LevelDescent₂.map_toCl, e, Z.Family.map_algebraMap_padicInt₂ hx]
  case step =>
    intro U U' _ _ s w m n eq ih U₁ l₁ k _ s₁
    obtain ⟨w, rfl⟩ : ∃ v, D.c • v = w := MulAction.surjective D.c w
    obtain ⟨gd, dp⟩ := good _ ⟨m, mt (@s _) n⟩
    have := Fact.mk (l₁.1.union (Place.isPrimeSet_prime _ w))
    have k' (v) : D.c • v ∈ U' ↔ v ∈ U₁ ∪ w.prime L := eq ▸ (k v).or
      ((MulAut.conj D.c).surjective.exists.trans (exists_congr fun g => (cj g).and (by simp [mul_smul])))
    obtain ⟨φ, hφ⟩ := w.exists_isFrob L
    lift φ to L.toSubgroup using hφ.1
    let ψ : L.toSubgroup := ⟨_, hc φ φ.2⟩
    have hψ : (D.c • w).IsFrob L ψ := hφ.conj cj
    have ep := (hψ.isDeep_iff gd.1).1 dp
    have one (g : L.toSubgroup) (q : eps p g = 1) : η (toCl _ S g) = 1 := Units.ext (by simp [e, D.sqrtEps_eq_one (g := ⟨g, h.le g.2⟩) q])
    have eu {w} {φ : L.toSubgroup} (n : w ∉ S) (hφ : w.IsFrob L φ) := 𝒯.euler h b (mt (@lv.2 w) n)
      (fun x hx v ⟨g, hg, q⟩ => (𝒯.fam _ h).euler x hx v fun m => n ((lv.stable.smul_mem_iff hg).1 (q ▸ hS ((𝒯.level _ h).subset m)))) hφ
    have n₁ := mt (k w).2 n
    have e₁ := eu (mt (@s₁ _) n₁) hφ
    have e₂ := eu (mt (@s _) n) hψ
    rw [show D.ω ψ = D.ω φ by simp only [ψ, map_mul, map_inv, mul_inv_cancel_comm]] at e₂
    have u : U ⊆ U' := eq ▸ Set.subset_union_left
    have u₁ : U₁ ⊆ U₁ ∪ w.prime L := Set.subset_union_left
    have q := (ih _ k' (s.trans u) (s₁.trans u₁)).map (isHom_map D.B le_rfl u)
    rw [LevelDescent₂.down_flip hc (fun w => (k w).1) (fun w => (k' w).1) u u₁, LevelDescent₂.norm_centre _ η hη hV (has (s.trans u)) (has s) n eq hψ e₂ (one _ ep) s u,
      LevelDescent₂.norm_centre _ η hη hV (has (s₁.trans u₁)) (has s₁) n₁ rfl hφ e₁ (one _ (by simpa [ψ] using ep)) s₁ u₁, RingHom.map_mul, NormRelations.map_eul] at q
    have nR : w ∉ D.pR := fun m => n₁ (s₁ (hS m))
    exact LevelDescent₂.Mult.cancel (g := toCl _ U ψ) q (by rcases Int.units_eq_one_or (cond b (D.ω φ) 1) with e | e <;> simp [-Bool.cond_eq_ite, e]) (LevelDescent₂.good_inf h.le (lv.2.trans s) gd hψ)
      e₁.coeff_zero e₂.coeff_zero (deg w nR) (H_c w nR)
  have id : η.comp (Cl.map le_rfl (subset_refl S)).toMonoidHom = η := MonoidHom.ext ((toCl_surjective _ _).forall.2 fun g => congrArg η (LevelDescent₂.map_toCl _ g))
  simp only [LevelDescent₂.centre, id] at key
  refine key.unit _ ((toCl_surjective _ _).forall.2 fun g => ?_)
  refine Eq.trans (b := toCl _ S (⟨_, sq⟩ * g * (⟨_, sq⟩ : L.toSubgroup)⁻¹)) (congrArg (toCl L.toSubgroup S) (Subtype.ext ?_)) (by simp)
  change (D.c * (D.c * g * D.c⁻¹)⁻¹ * D.c⁻¹)⁻¹ = D.c * D.c * g * (D.c * D.c)⁻¹
  simp [mul_assoc]

variable (prim : Prim D V (𝒯.forms (reached_K _)))
include prim

theorem flip [Fact (IsLevel D.K.toSubgroup S)] (hc : ∀ g ∈ D.K.toSubgroup, D.c * g * D.c⁻¹ ∈ D.K.toSubgroup) (cS : ∀ w, D.c • w ∈ S → w ∈ S)
    (hS : D.pR ⊆ S) (deep : ∀ w ∈ S, w ∉ pPlaces p → w.IsDeep D.K) [Algebra ℤ_[p] Λ] (η : Cl D.K.toSubgroup S →* Λˣ) (hη)
    (e : ∀ g, η (toCl _ S g) = algebraMap ℤ_[p] Λ (D.sqrtEps g)) (t : Bool) (h₀ : D.c ∉ D.B.E₀)
    (deg : ∀ w ∉ D.pR, ((𝒯.fam _ (reached_K _)).H w).natDegree ≤ p)
    (H_c : let H := (𝒯.fam _ (reached_K _)).H; ∀ w ∉ D.pR, (H w).reflect p = .C ((H w).coeff p) * H (D.c • w)) :
    let F := (edge D.B D.K S).twist η hη (𝒯.Θ (reached_K _) V b S t)
    ∃ (u : ((edge D.B D.K S).units.𝔸 Λ)ˣ) (v : (Iwasawa Λ (Cl D.K.toSubgroup S))ˣ),
      Edge.map (isHom_conj_inv D.B (L := D.K) (L₁ := D.K) D.c hc cS) (.id Λ) F = Edge.ofD Λ _ u.1 * algebraMap _ _ v.1 * F := by
  obtain ⟨T, _, le, -, good, thr⟩ := prim S ∅ Fact.out hS (isPrimeSet_empty _) (by simp)
  exact 𝒯.flip_of _ hV b hc (D.Kω_le_K (proPKer_le D.Kω.isOpen D.c_sq)) h₀ cS hS deep η hη e deg H_c le good (thr b t).primitive

variable [IsDomain Λ] (mu : ∃ ζ : Λ, IsPrimitiveRoot ζ p) (hp : PReached D L)
include mu hp

omit [Fact (IsLevel L.toSubgroup S)] prim in
theorem through [Fact (IsLevel D.K.toSubgroup S)] (hS : D.pR ⊆ S) (u : UnramOutside D.K L S) {Z 𝓛}
    (k : ∀ b t, Through D Z 𝓛 (𝒯.Θ (reached_K _) V b S t)) (t : Bool) :
    have := level_up h.le S
    Through D Z 𝓛 (down D.B h.le (subset_refl S) (.id Λ) (𝒯.Θ h V b S t)) := by
  have key (M) (r : PReached D M) : ∀ (h : Reached D.toR M) [D.B.Over M.toSubgroup] [Fact (IsLevel M.toSubgroup S)], L ≤ M → ∀ b t,
      Through D Z 𝓛 (down D.B h.le (subset_refl S) (.id Λ) (𝒯.Θ h V b S t)) := by
    induction r with intro h₁ _ _ sub b t
    | refl => rw [LevelDescent₂.down_id]; exact k b t
    | @tail M M₁ r s ih =>
      have le : M₁ ≤ M := s.1.1.le
      have h : Reached D.toR M := ⟨Relation.ReflTransGen.mono (fun _ _ => And.left) _ _ r, mt le.trans h₁.2⟩
      have := D.isOver (L := M.toSubgroup) (h.le.trans D.K_le_kF)
      have := level_up h.le S
      specialize ih h (sub.trans le)
      have pr (b t) := Edge.primitive_of_map _ _ (ih b t).primitive
      suffices ∃ P, Sim _ P (fun t => down D.B le (subset_refl S) (.id Λ) (𝒯.Θ h₁ V b S t)) ∧ Through D Z 𝓛 (down D.B h.le (subset_refl S) (.id Λ) (P t)) by
        obtain ⟨P, a, c⟩ := this
        exact c.of_dvd_pow (n := 1) (by rw [pow_one, ← LevelDescent₂.down_down h.le le]; exact map_dvd _ (a.associated t).symm.dvd)
      obtain deg | e := s.2
      · obtain ⟨η, hη, ker⟩ := LevelDescent₂.exists_char (S := S) mu s.1.1 deg fun w n g m => sub (u w n ⟨m.1, h.le m.2⟩)
        have a := 𝒯.hasΘ h hV b hS
        have a₁ := 𝒯.hasΘ h₁ hV b hS
        refine ⟨_, LevelDescent₂.artin_p hV.isU subset_rfl le (𝒯.forms_rel_baseChange h h₁ le) deg η hη ker a a₁ a a₁ (pr b), ?_⟩
        rw [map_prod]
        exact Finset.prod_induction_nonempty _ _ (fun _ _ => Through.mul) (Finset.nonempty_range_iff.2 (NeZero.ne p)) fun i _ =>
          (ih b t).congr (by rw [← map_sub]; exact (Edge.extends_map _ _).mem (Edge.twist_sub_mem _ _ _ _))
      · refine ⟨_, 𝒯.artin_ω_of h hV b h₁ (le.lt_of_not_ge fun l => s.1.2.ne_one (Subgroup.relIndex_eq_one.2 l)) e hS subset_rfl pr, ?_⟩
        rw [Fintype.prod_bool, map_mul]; exact (ih _ t).mul (ih _ t)
  intro _
  exact key L hp h le_rfl b t

variable (S) in
theorem exists_primitive : ∃ (T : Set (Place p)) (_ : Fact (IsLevel D.K.toSubgroup T)) (_ : Fact (IsLevel L.toSubgroup T)),
    S ⊆ T ∧ D.pR ⊆ T ∧ ∀ b t, (𝒯.Θ h V b T t).Primitive := by
  obtain ⟨U, hU, u⟩ := L.exists_level
  have lv : IsLevel L.toSubgroup S := Fact.out
  obtain ⟨S', l, s⟩ : ∃ S', IsLevel D.K.toSubgroup S' ∧ S ∪ U ∪ D.R ⊆ S' :=
    ⟨Place.char ⁻¹' (Place.char '' (S ∪ U ∪ D.R)), ⟨⟨fun g _ w m => by rwa [Set.mem_preimage, Place.char_smul],
    .subset (by simp only [Set.image_union]; exact (lv.finite.union hU.finite).union D.R_primeSet.finite) (Set.image_preimage_subset _ _)⟩,
    fun w m => ⟨w, .inl (.inl (lv.2 m)), rfl⟩⟩, Set.subset_preimage_image Place.char _⟩
  simp only [Set.union_subset_iff] at s
  have R : D.pR ⊆ S' := Set.union_subset l.2 s.2
  obtain ⟨T, f, le, -, -, thr⟩ := prim S' ∅ l R (isPrimeSet_empty _) (by simp)
  have := level_up h.le T
  exact ⟨T, f, this, s.1.1.trans le, R.trans le, fun b t => Edge.primitive_of_map _ _
    (𝒯.through h hV b mu hp (R.trans le) (fun w n => inf_le_left.trans (u w fun m => n (le (s.1.2 m)))) thr t).primitive⟩

variable (h₁ : Reached D.toR L₁)

theorem artin_p [Fact (IsLevel L₁.toSubgroup S)] (le : L₁ ≤ L) (deg : L₁.toSubgroup.relIndex L = p) (η : Cl L.toSubgroup S →* Λˣ)
    (hη : ∀ (i : ℕ) g, ((η ^ i) g : Λ) - 1 ∈ maximalIdeal Λ) (ker : ∀ g, η (toCl _ S g) = 1 ↔ g.1 ∈ L₁)
    (k : V.HasΘ (𝒯.forms h) (Ch.res (br D b) h.le) S) (k₁ : V.HasΘ (𝒯.forms h₁) (Ch.res (br D b) h₁.le) S) :
    Sim _ (fun t => ∏ i ∈ Finset.range p, Edge.twist _ (η ^ i) (hη i) (𝒯.Θ h V b S t))
      fun t => down D.B le (subset_refl S) (.id Λ) (𝒯.Θ h₁ V b S t) := by
  obtain ⟨T, _, _, sub, R, pr⟩ := 𝒯.exists_primitive h hV S prim mu hp
  have := level_up le T
  exact LevelDescent₂.artin_p hV.isU sub le (𝒯.forms_rel_baseChange h h₁ le) deg η hη ker k k₁ (𝒯.hasΘ h hV b R) (𝒯.hasΘ h₁ hV b R) (pr b)

theorem artin_ω [Fact (IsLevel L₁.toSubgroup S)] (lt : L₁ < L) (e : L₁ = L ⊓ D.Kω) (hS : D.pR ⊆ S) :
    Sim _ (fun t => ∏ b, 𝒯.Θ h V b S t) fun t => down D.B lt.le (subset_refl S) (.id Λ) (𝒯.Θ h₁ V false S t) := by
  obtain ⟨T, _, _, sub, -, pr⟩ := 𝒯.exists_primitive h hV S prim mu hp
  exact 𝒯.artin_ω_of h hV false h₁ lt e hS sub pr

theorem conj {S₁ : Set (Place p)} [Fact (IsLevel L₁.toSubgroup S₁)] {a : 𝔾 p} (ha : a ∈ D.K)
    (hL : ∀ g, a * g * a⁻¹ ∈ L.toSubgroup ↔ g ∈ L₁.toSubgroup) (hS : ∀ w, a • w ∈ S ↔ w ∈ S₁)
    (k : V.HasΘ (𝒯.forms h) (Ch.res (br D b) h.le) S) (k₁ : V.HasΘ (𝒯.forms h₁) (Ch.res (br D b) h₁.le) S₁) :
    Sim _ (𝒯.Θ h V b S) fun t => Edge.map (isHom_conj D.B a (fun g => (hL g).2) fun w => (hS w).1) (.id Λ) (𝒯.Θ h₁ V b S₁ t) := by
  obtain ⟨T, lv, _, sub, R, pr⟩ := 𝒯.exists_primitive h hV S prim mu hp
  have := level_up h₁.le T
  obtain ⟨s, hs⟩ := L₁.exists_ofSeq a
  have o := D.isOver (L := D.K.toSubgroup) D.K_le_kF
  have e : Ch.conj (Ch.res (br D b) h.le) a (fun g => (hL g).2) = Ch.res (br D b) h₁.le := ContinuousMonoidHom.ext fun g =>
    show br D b (⟨a, ha⟩ * ⟨g, h₁.le g.2⟩ * ⟨a, ha⟩⁻¹) = br D b ⟨g, h₁.le g.2⟩ by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  refine hV.isU.conj (.id Λ) sub (T₁ := T) (F₁ := 𝒯.Θ h₁ V b T) (o.1 ha) (o.2 ha) hL hS (fun _ => lv.1.stable.smul_mem_iff ha) hs
    (𝒯.rel h h₁ fun f f₂ f₁ => LevelDescent₂.isConj f f₁ f₂ (by simpa using mul_mem ha (h₁.le hs)) fun g => ?_) k (by rw [e]; exact k₁)
    (𝒯.hasΘ h hV b R) (by rw [e]; exact 𝒯.hasΘ h₁ hV b R) (pr b)
  rw [← L₁.toSubgroup.mul_mem_cancel_left hs, ← L₁.toSubgroup.mul_mem_cancel_right (inv_mem hs), ← hL]; simp [mul_assoc]

end ArtinSoluble.L.Fam.Tower
