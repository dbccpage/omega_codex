import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Local.BlochKatoSubspaces
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Places
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.PointsOnArcs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.WeightZeroHomomorphisms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Continuity
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate

noncomputable section
namespace ArtinSoluble.C.Mix.Loc
open Module Function Lines
open PadicHodge (Qp Γ epsL)
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} (fr : Frame t K) (χ : Z.Twist K) (i : Fin fr.n) {s : Γ p}

local instance : CA.IsCNL ℤ_[p] := {}

def dec : Γ p →* 𝔾 p := .mk' (decAt B (fr.base i)) fun a b => by simp [decAt, mul_assoc]

theorem dec_cont : Continuous (dec fr i) := (continuous_const.mul (B.dec 1).continuous).mul continuous_const
theorem dec_inj : Injective (dec fr i) := fun _ _ e => B.dec_injective 1 (mul_left_cancel (mul_right_cancel e))

theorem D_eq : (fr.place i).D = (dec fr i).range := Subgroup.ext fun x => Place.mem_D_smul.trans
  ⟨fun h => (B.exists_dec 1 h).imp fun s e => by simp [dec, decAt, e, mul_assoc],
    fun ⟨s, e⟩ => by simpa [← e, dec, decAt, mul_assoc] using B.dec_mem_D 1 s⟩

theorem H_eq : fr.H i = K.toSubgroup.comap (dec fr i) := Subgroup.closure_eq (K.toSubgroup.comap (dec fr i))
theorem isOpen_H : IsOpen (fr.H i : Set (Γ p)) := H_eq fr i ▸ K.isOpen.preimage (dec_cont fr i)

def toLoc : fr.H i →* Tate.Loc K.toSubgroup (fr.place i) :=
  ((dec fr i).comp (fr.H i).subtype).codRestrict ((fr.place i).D ⊓ K.toSubgroup) fun s => ⟨(D_eq fr i).ge ⟨s, rfl⟩, (H_eq fr i).le s.2⟩

theorem toLoc_cont : Continuous (toLoc fr i) := ((dec_cont fr i).comp continuous_subtype_val).subtype_mk _

theorem toLoc_surj : Surjective (toLoc fr i) := by
  rintro ⟨x, a, b⟩
  obtain ⟨s, rfl⟩ := (D_eq fr i).le a
  exact ⟨⟨s, (H_eq fr i).ge b⟩, rfl⟩

def inv : 𝔾 p → Γ p := invFun (dec fr i)

@[simp] theorem inv_dec : inv fr i (decAt B (fr.base i) s) = s := leftInverse_invFun (dec_inj fr i) s
@[simp] theorem inv_toLoc (s) : inv fr i (toLoc fr i s) = s := inv_dec fr i
theorem inv_comp {X : Type} (h : Γ p → X) : (h ∘ inv fr i) ∘ decAt B (fr.base i) = h := by ext; simp

theorem loc_eq (s : fr.H i) : fr.loc χ i s = χ (Tate.toK (toLoc fr i s)) := congrArg χ (inK_of_mem _)

theorem isChar : P.IsChar (fr.H i) (fr.loc χ i) := by
  have m : ∀ a b : fr.H i, fr.loc χ i (a * b : fr.H i) = fr.loc χ i a * fr.loc χ i b := fun a b => by
    rw [loc_eq, loc_eq, loc_eq, map_mul, map_mul, map_mul]
  refine ⟨fun a h b k => m ⟨a, h⟩ ⟨b, k⟩, continuousOn_iff_continuous_restrict.2 ?_⟩
  change Continuous fun s : fr.H i => (fr.loc χ i s : Qp p)
  simp only [loc_eq]
  exact Units.continuous_val.comp (χ.continuous.comp (continuous_induced_rng.2 (toLoc_cont fr i).subtype_val))

theorem lists (ht : t.Good) (hK : t.Over K) :
    fr.place i ∈ above p t.mixed ∧ Lists (fr.H i) (fr.typ i) fun j : {j // fr.base j = fr.base i} => fr.s j := by
  obtain ⟨e, he⟩ := fr.bij
  have pl : ∀ j s, (B.dec 1 s * fr.base j)⁻¹ • B.place 1 = fr.place j := fun j s => by
    rw [mul_inv_rev, mul_smul, Place.mem_D.1 (inv_mem (B.dec_mem_D 1 s))]; rfl
  have off : ∀ j s (q : 𝔾 p ⧸ K.toSubgroup), q = ↑(B.dec 1 s * fr.base j) →
      (toAbsoluteGalois p q.out ∉ t.Φ ∧ B.inducedPlace (toAbsoluteGalois p q.out) ∈ t.conn ↔ s ∉ fr.typ j ∧ fr.place j ∈ above p t.conn) := by
    rintro j s _ rfl
    obtain ⟨k, h⟩ := QuotientGroup.mk_out_eq_mul K.toSubgroup (B.dec 1 s * fr.base j)
    rw [← base_mem_above, h, map_mul, ht.mul_mem _ _ (hK k k.2), mul_inv_rev, mul_smul, pl,
      (stable_conn ht hK).smul_mem_iff (inv_mem k.2)]; rfl
  have eq : ∀ a b, (↑(B.dec 1 a * fr.base i) : 𝔾 p ⧸ K.toSubgroup) = ↑(B.dec 1 b * fr.base i) ↔ a⁻¹ * b ∈ fr.H i := fun a b => by
    rw [QuotientGroup.eq, H_eq]; simp [dec, decAt, mul_assoc]
  have o := fun j => (off j _ _ (he j)).1 (e j).2
  refine ⟨?_, isOpen_H fr i, ?_, fun s h m => ?_, fun j => ?_, fun j k m => ?_, fun s n => ?_⟩
  · have c := (o i).2
    rw [← pl i (fr.s i), base_mem_above] at c ⊢
    exact ⟨c, (B.placesOf_eq _).ge ⟨_, (o i).1, rfl⟩⟩
  · obtain ⟨g, m, h⟩ := (B.placesOf_eq _).le (base_mem_above.1 (o i).2)
    obtain ⟨s, rfl⟩ := (B.inducedPlace_eq_iff _ _).1 h
    have := B.loc_mul_left 1 (toAbsoluteGalois p (fr.base i)) s
    rw [one_mul] at this
    exact ⟨s, by simpa [Frame.typ, this, mul_assoc] using m⟩
  · have : B.dec 1 (s * h) * fr.base i = B.dec 1 s * fr.base i * dec fr i h := by rw [map_mul]; simp [dec, decAt, mul_assoc]
    change toAbsoluteGalois p (B.dec 1 (s * h) * fr.base i) ∈ t.Φ ↔ _
    rw [this, map_mul]
    exact ht.mul_mem _ _ (hK _ ((H_eq fr i).le m))
  · simpa only [Frame.typ, j.2] using (o j).1
  · exact Subtype.ext (e.injective (Subtype.ext (by rwa [he, he, j.2, k.2, eq])))
  · obtain ⟨j, h⟩ := e.surjective ⟨_, (off i s _ rfl).2 ⟨n, (o i).2⟩⟩
    have h := (he j).symm.trans (congrArg Subtype.val h)
    have b := fr.same i j ⟨_, QuotientGroup.eq.1 h, by
      rw [mul_smul, mul_smul, smul_inv_smul, Place.mem_D.1 (B.dec_mem_D 1 s)]; exact pl j _⟩
    rw [b] at h
    exact ⟨⟨j, b⟩, _, (eq _ _).1 h, (mul_inv_cancel_left _ _).symm⟩

abbrev Z1 := P.Z1 (fr.H i) (P.ofChar (fr.loc χ i))

theorem mem_localCocycles_ofChar_iff {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {θ : K.toSubgroup →* Rˣ} {w : Place p} {x} :
    x ∈ (MatRep.ofChar θ).localOneCocycles A w ↔ (∀ a b, x (a * b) () = x a () + θ (Tate.toK a) * x b ()) ∧ IsCont A (x · ()) := by
  have e : ∀ a v, ((MatRep.ofChar θ).loc w).lin a v = (θ (Tate.toK a) : R) • v := fun a v => by simp [MatRep.lin_apply, MatRep.ofChar, Matrix.smul_mulVec]
  exact ⟨fun h => ⟨fun a b => by rw [h.mul, e]; rfl, h.cont.apply ()⟩,
    fun h => ⟨fun a b => by rw [e]; exact funext fun _ => h.1 a b, .pi fun _ => h.2, fun _ h => h.elim⟩⟩

def res : (Γ p → Qp p) →ₗ[Qp p] Tate.Loc K.toSubgroup (fr.place i) → Unit → Qp p := .pi fun g => .pi fun _ => .proj (inv fr i g)

theorem res_apply (h s u) : res fr i h (toLoc fr i s) u = h s := congrArg h (inv_dec fr i)

theorem res_surj : Surjective (res fr i) := fun x =>
  ⟨fun s => x (inK _ (dec fr i s)) (), funext ((toLoc_surj fr i).forall.2 fun s => funext fun _ =>
    (res_apply ..).trans (congrArg (x · ()) (inK_of_mem (toLoc fr i s).2)))⟩

theorem res_mem {h} : res fr i h ∈ (MatRep.ofChar χ.toMonoidHom).localOneCocycles ℤ_[p] (fr.place i) ↔ h ∈ Z1 fr χ i := by
  have := P.PadicPeriodWeights.compactSpace (isOpen_H fr i)
  have := (toLoc_surj fr i).compactSpace (toLoc_cont fr i)
  have c : Continuous (res fr i h · ()) ↔ ContinuousOn h (fr.H i) := by
    rw [((toLoc_cont fr i).isClosedMap.isQuotientMap (toLoc_cont fr i) (toLoc_surj fr i)).continuous_iff, continuousOn_iff_continuous_restrict]
    simp only [comp_def, res_apply]; rfl
  refine mem_localCocycles_ofChar_iff.trans ((and_congr_right fun m => ⟨fun a φ => ?_, fun a => ?_⟩).trans (and_congr_left' ?_))
  · exact (IsModuleTopology.continuous_of_linearMap φ).comp_continuousOn (c.1 (P.continuous_of_isCont a))
  · exact P.isCont_cocycle (fun a => LinearMap.mulLeft _ (χ (Tate.toK a) : Qp p)) m
      fun φ => (IsModuleTopology.continuous_of_linearMap φ).comp (c.2 (a .id))
  · simp only [(toLoc_surj fr i).forall, ← map_mul, res_apply, show ∀ s, χ.toMonoidHom _ = _ from fun s => (loc_eq fr χ i s).symm]
    exact ⟨fun e a m b n => e ⟨a, m⟩ ⟨b, n⟩, fun e a b => e a a.2 b b.2⟩

variable {fr χ i} (ne : ¬ Set.EqOn (fr.loc χ i) epsL (fr.H i))
include ne

theorem finrank_loc {A κ : Type} [CommRing A] [CA.IsCNL A] [Field κ] [Algebra A κ] (φ : ℤ_[p] →+* A) (f : Qp p →+* κ) (hp : (p : A) ∈ nonunits A)
    (zp : ∀ a, algebraMap A κ (φ a) = f (algebraMap _ _ a)) (θ : K.toSubgroup →* κˣ) (e : ∀ g, θ g = f (χ g)) (c : IsCont A fun g => (θ g : κ)) :
    finrank κ ((MatRep.ofChar θ).localOneCocycles A (fr.place i)) = 1 + (fr.H i).index := by
  have t : Tate.IsTate A ((MatRep.ofChar θ).loc (fr.place i)) _ := ⟨hp, fun a b =>
    (MatRep.Cont.twist (ρ := (1 : MatRep K.toSubgroup Unit κ)) (fun a b => .const ((1 : Matrix Unit Unit κ) a b)) c a b).comp
      (continuous_inclusion (inf_le_right (a := (fr.place i).D) (b := K.toSubgroup))), rfl⟩
  rw [t.finrank_contCocycles.2, (Submodule.eq_bot_iff (Representation.invariants _)).2, H_eq, Subgroup.index_comap, ← D_eq]
  · have : fr.place i ∈ pPlaces p := Place.smul_mem_pPlaces.2 (B.place_mem 1)
    rw [finrank_bot, zero_add, Fintype.card_unit, mul_one]; exact congrArg _ (if_pos this)
  refine fun v h => funext fun _ => by_contra fun n : v () ≠ 0 => ne fun s m => Units.ext (f.injective ?_)
  have h := congrFun (h (toLoc fr i ⟨s, m⟩)) ()
  have a : ArtinSoluble.eps p (toLoc fr i ⟨s, m⟩) = ArtinSoluble.eps p (B.dec 1 s) := by simp [toLoc, dec, decAt]
  rw [MatRep.lin_apply, MatRep.tate_apply, epsChar_eq hp φ, zp, a, B.eps_dec] at h
  rw [loc_eq fr χ i ⟨s, m⟩, ← e]
  refine ((mul_inv_eq_one₀ (Units.ne_zero _)).1 (mul_right_cancel₀ n ?_)).symm
  simpa [MatRep.ofChar, Matrix.mulVec, dotProduct, epsL] using h

theorem finrank_localCocycles_ofChar : finrank (Qp p) ((MatRep.ofChar χ.toMonoidHom).localOneCocycles ℤ_[p] (fr.place i)) = 1 + (fr.H i).index :=
  finrank_loc ne (.id _) (.id _) PadicInt.p_nonunit (fun _ => rfl) _ (fun _ => rfl) (P.isCont_char χ)

theorem euler : Cut (Fin (1 + (fr.H i).index)) (Z1 fr χ i) {h | ∀ g ∈ fr.H i, h g = 0} := by
  have := FiniteDimensional.of_finrank_pos (lt_of_lt_of_eq (by omega) (finrank_localCocycles_ofChar ne).symm)
  refine .of ((res fr i).restrict fun h => (res_mem fr χ i).2) ?_ ((finrank_localCocycles_ofChar ne).trans (Fintype.card_fin _).symm)
    (fun h a => B1_le (isChar fr χ i) (mem_B1 a)) fun h => ?_
  · rintro ⟨x, m⟩
    obtain ⟨h, rfl⟩ := res_surj fr i x
    exact ⟨⟨h, (res_mem fr χ i).1 m⟩, rfl⟩
  · rw [Subtype.ext_iff]
    change _ ↔ res fr i h = 0
    rw [funext_iff, (toLoc_surj fr i).forall]
    simp [funext_iff, res_apply]

omit ne in
theorem span_of_finrank {k U G : Type} [Field k] [Field U] (f : k →+* U) {M : Submodule k (G → Unit → k)} {N Q : Submodule U (G → Unit → U)} {n : ℕ}
    (a : finrank k M = 1 + n) (b : finrank U N = 1 + n) (h : ∀ x ∈ M, (fun g u => f (x g u)) ∈ N ⊓ Q) : N ≤ Q := by
  let _ := f.toAlgebra
  have : FiniteDimensional k M := .of_finrank_pos (by omega)
  have : FiniteDimensional U N := .of_finrank_pos (by omega)
  let v := finBasisOfFinrankEq k M a
  have li : LinearIndependent U fun j => (⟨_, h _ (v j).2⟩ : ↥(N ⊓ Q)) := Fintype.linearIndependent_iff.2 fun c e j =>
    (forall_dual_apply_eq_zero_iff k _).1 fun φ => Fintype.linearIndependent_iff.1 v.linearIndependent (φ ∘ c) (by
      ext g u
      have l : ∀ x y, φ (x * f y) = φ x * y := fun x y => by rw [mul_comm, mul_comm _ y]; exact φ.map_smul y x
      simpa [l] using congrArg (fun x : ↥(N ⊓ Q) => φ (x.1 g u)) e) j
  exact inf_eq_left.1 (Submodule.eq_of_le_of_finrank_le inf_le_left (by simpa [b] using li.fintype_card_le_finrank))

omit ne in
theorem val_congr {G R : Type} [CommRing R] {e : G →₀ R} {a b : G → R} (h : ∀ g ∈ e.support, a g = b g) : Gal.val e a = Gal.val e b :=
  Finset.sum_congr rfl fun g m => congrArg (e g • ·) (h g m)

theorem val_family {A κ : Type} [CommRing A] [CA.IsCNL A] [Field κ] (φ : ℤ_[p] →+* A) (v : A →+* κ) (f : Qp p →+* κ) (hp : (p : A) ∈ nonunits A)
    (zp : ∀ a, v (φ a) = f (algebraMap _ _ a)) {θ : K.toSubgroup →* Aˣ} (e : ∀ g, v (θ g) = f (χ g)) {c : 𝔾 p →₀ κ}
    (m : ∀ g ∈ c.support, g ∈ (fr.place i).D ⊓ K.toSubgroup) (z : ∀ h ∈ Z1 fr χ i, Gal.val c (f ∘ h ∘ inv fr i) = 0) (y : 𝔾 p → A)
    (hy : (fun g _ => y g.1) ∈ (MatRep.ofChar θ).localOneCocycles A (fr.place i)) : Gal.val c (v ∘ y) = 0 := by
  algebraize_only [φ, v, v.comp φ]
  have up : ∀ {T : Type} [TopologicalSpace T] {h : T → Qp p}, IsCont ℤ_[p] h → IsCont A (f ∘ h) := fun a =>
    (a.map (⟨f, fun a => (zp a).symm⟩ : Qp p →ₐ[ℤ_[p]] κ).toLinearMap).extend (by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.ringJacobson_eq_maximalIdeal, PadicInt.maximalIdeal_eq_span_p,
        Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]; exact hp)
  obtain ⟨l, hl⟩ : ∃ l : Module.Dual κ (Tate.Loc K.toSubgroup (fr.place i) → Unit → κ), ∀ h : 𝔾 p → κ, l (fun g _ => h g) = Gal.val c h :=
    ⟨∑ g ∈ c.support, c g • ⟨⟨fun x => x (inK _ g) (), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun h =>
      (LinearMap.sum_apply ..).trans (Finset.sum_congr rfl fun g k => by simp [inK_of_mem (m g k)])⟩
  rw [← hl]
  obtain ⟨y1, y2⟩ := mem_localCocycles_ofChar_iff.1 hy
  refine span_of_finrank f (Q := LinearMap.ker l) (finrank_localCocycles_ofChar ne)
    (finrank_loc ne φ f hp zp ((Units.map f.toMonoidHom).comp χ.toMonoidHom) (fun _ => rfl) (up (P.isCont_char χ))) (fun x k => ⟨?_, ?_⟩)
    (mem_localCocycles_ofChar_iff.2 ⟨fun a b => (congrArg v (y1 a b)).trans (by rw [map_add, map_mul, e]; rfl), y2.map (Algebra.linearMap A κ)⟩)
  · obtain ⟨x1, x2⟩ := mem_localCocycles_ofChar_iff.1 k
    exact mem_localCocycles_ofChar_iff.2 ⟨fun a b => by rw [x1, map_add, map_mul]; rfl, up x2⟩
  · obtain ⟨h, rfl⟩ := res_surj fr i x
    exact (hl _).trans (z h ((res_mem fr χ i).1 k))

omit ne

theorem cut (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) {I c} (h : fr.BK I χ c) (i) :
    Cut {j // fr.base j = fr.base i} (Z1 fr χ i) (fr.sub I χ i) ∧ ↑(P.B1 (fr.H i) (P.ofChar (fr.loc χ i))) ⊆ fr.sub I χ i := by
  classical
  have l := (lists fr i ht hK).2
  unfold Frame.sub
  split_ifs with m
  · exact l.cut_ker hp (isChar fr χ i) (fun s => (h.hyp i s).1 m) ((h.gen i).1 m) rfl
  · exact l.cut_im hp (isChar fr χ i) (fun s => (h.hyp i s).2 m) ((h.gen i).2 m) (euler (h.ne_eps i)) rfl

end ArtinSoluble.C.Mix.Loc
