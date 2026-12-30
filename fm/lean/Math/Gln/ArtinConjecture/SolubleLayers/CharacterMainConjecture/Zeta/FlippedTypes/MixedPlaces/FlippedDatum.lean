import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Cochains
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardTypes
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FlipExists
namespace ArtinSoluble.C.Zeta.Flip.MixedPlaces
open Z NumberField
open Z.K (CMTypeData Induces FlipDat)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {k : IntermediateField ℚ Qb} [NumberField k] {g h : GQ}

theorem emb_eq (B : Base p) : Zeta.emb k g = Zeta.emb k h ↔ ∀ x : k, B.emb g x = B.emb h x :=
  RingHom.ext_iff.trans (forall_congr' fun x => Qb.toC.injective.eq_iff.trans (B.exists_emb.choose.injective.eq_iff (a := g x) (b := h x)).symm)

theorem place_inducedPlace_eq_iff {v} : pl k (B.inducedPlace g) = pl k v ↔ ∃ h, Zeta.emb k g = Zeta.emb k h ∧ B.inducedPlace h = v := by
  simp only [place_eq_iff_exists_smul, emb_eq_iff]
  exact ⟨fun ⟨a, m, e⟩ => ⟨g * a⁻¹, by rwa [inv_mul_cancel_left, inv_mem_iff], by rwa [B.inducedPlace_mul, inv_inv]⟩,
    fun ⟨h, m, e⟩ => ⟨_, inv_mem m, by rwa [← B.inducedPlace_mul, mul_inv_cancel_left]⟩⟩

theorem place_inducedPlace_congr (e : Zeta.emb k g = Zeta.emb k h) : pl k (B.inducedPlace g) = pl k (B.inducedPlace h) := place_inducedPlace_eq_iff.2 ⟨h, e, rfl⟩

theorem same : pl k (B.inducedPlace g) = pl k (B.inducedPlace h) ↔ ∃ s, Zeta.emb k g = Zeta.emb k (h * B.loc h s) := by
  rw [place_inducedPlace_eq_iff]; simp only [B.inducedPlace_eq_iff]
  exact ⟨fun ⟨_, e, s, e'⟩ => ⟨s, e' ▸ e⟩, fun ⟨s, e⟩ => ⟨_, e, s, rfl⟩⟩

theorem conj_emb : ComplexEmbedding.conjugate (Zeta.emb k g) = Zeta.emb k (Qb.conj * g) := Std.conjugate_embOf

theorem induces {w} : Induces B.ι (Zeta.emb k g) w ↔ pl k (B.inducedPlace g) = w := by
  rw [eq_comm, IsDedekindDomain.HeightOneSpectrum.ext_iff, SetLike.ext_iff]
  exact forall_congr' fun x => iff_congr .rfl ((norm_emb_lt_one k g _).trans ((pl k _).valuation_lt_one_iff_mem x))

theorem place_conj_eq_of_place_eq [IsCMField k] (e : pl k (B.inducedPlace g) = pl k (B.inducedPlace h)) : pl k (B.inducedPlace (Qb.conj * g)) = pl k (B.inducedPlace (Qb.conj * h)) := by
  have c (g) (x : k) : B.emb (Qb.conj * g) x = B.emb g (IsCMField.complexConj k x) := UniformSpace.Completion.coe_injective _ (by
    rw [B.coe_emb, B.coe_emb]
    exact congrArg B.ι ((IsCMField.complexEmbedding_complexConj k (Zeta.emb k g) x).trans (RingHom.congr_fun conj_emb x)).symm)
  exact same.2 ((same.1 e).imp fun s e => (emb_eq B).2 fun x => by rw [c, (emb_eq B).1 e, B.emb_mul, B.emb_loc, B.emb_mul, B.emb_loc, c])

theorem mem_P : B.inducedPlace g ∈ B.P star ↔ g ∈ B.type star := by
  rw [Base.P, B.placesOf_eq]
  refine ⟨fun ⟨h, m, e⟩ => ?_, fun m => ⟨g, m, rfl⟩⟩
  obtain ⟨s, rfl⟩ := (B.inducedPlace_eq_iff _ _).1 e
  exact (B.E.toSubgroup.mul_mem_cancel_right (B.split _ (B.char_inducedPlace g) ((B.mem_D_inducedPlace g).2 ⟨s, rfl⟩))).symm.trans m

theorem conj_type : Qb.conj * g ∈ B.type star ↔ g ∉ B.type star := by cases star <;> simp [Base.type, conj_mem_E]

variable (B) in
structure Rep (X : CMTypeData k p) (Φ : Set GQ) : Prop where
  ι : X.ι = B.ι
  mem : ∀ g, Zeta.emb k g ∈ X.Φ ↔ g ∈ Φ

variable {X : CMTypeData k p} {Φ : Set GQ}

theorem mem_flip {σ τ b} : σ ∈ (X.flip τ b).Φ ↔ (σ ∈ X.Φ ↔ σ ≠ τ ∧ σ ≠ ComplexEmbedding.conjugate τ) := by
  simp only [CMTypeData.flip, Finset.mem_filter, Finset.mem_univ, true_and, Ne, (ComplexEmbedding.involutive_conjugate k).eq_iff]

theorem Rep.ex (r : Rep B X Φ) (Q : Prop → Prop) (w) :
    (∃ σ, Q (σ ∈ X.Φ) ∧ Induces X.ι σ w) ↔ ∃ g, Q (g ∈ Φ) ∧ pl k (B.inducedPlace g) = w := by
  rw [(emb_onto k).exists]; simp only [r.ι, r.mem, induces]

theorem Rep.places (r : Rep B X Φ) (Q : Prop → Prop) (v) :
    (∃ σ, Q (σ ∈ X.Φ) ∧ Induces X.ι σ (pl k v)) ↔ v ∈ placesOf B.ι {g | Q (g ∈ Φ)} := by
  rw [r.ex, B.placesOf_eq]
  exact ⟨fun ⟨g, m, e⟩ => (place_inducedPlace_eq_iff.1 e).imp fun h => .imp_left fun e => by rwa [← r.mem, e, r.mem] at m, .imp fun g => .imp_right (congrArg _)⟩

theorem Rep.conn (r : Rep B X Φ) (v) : pl k v ∈ X.conn ↔ v ∈ placesOf B.ι Φ := r.places id v
theorem Rep.mixed (r : Rep B X t.Φ) (v) : pl k v ∈ X.mixed ↔ v ∈ t.mixed := (r.conn v).and (r.places Not v)

variable (t star) in
structure Dat {D : P.Boundary p ℂ_[p]} {f : ℕ} (T : FlipDat X D f) : Prop where
  two : 2 ≤ f
  c : T.c = .id _
  rep : Rep B X (B.type star)
  rep' : ∀ cs, Rep B (T.cm cs 0) t.Φ
  Ω : ∀ cs g m, (T.cm cs 0).Ω ⟨Zeta.emb k g, m⟩ = t.Ω g
  mixed : ∀ g, B.inducedPlace g ∈ t.mixed ↔ ∃ u r, Zeta.emb k g = T.τ u r
  ord : ∀ g, B.inducedPlace g ∉ t.mixed → (g ∈ t.Φ ↔ g ∈ B.type star)
  po : ∃ g ∈ B.type star, B.inducedPlace g ∉ t.mixed
  et : ∃ g ∉ B.type star, B.inducedPlace g ∉ t.mixed

theorem good (h : IsFlip t star) : t.Good ∧ t.IsStd := by
  obtain ⟨hB, F, τ, s, i, rfl⟩ := h
  have g := Typ.good_flip F i
  cases star; exacts [⟨g, s τ⟩, ⟨g.bar, (Typ.isStd_flip s τ).bar hB g⟩]

theorem exists_τ [IsCMField k] (h : IsFlip t star) (hk : grp k = t.k) : ∃ τ ∈ B.type star,
    (∀ g, g ∈ t.Φ ↔ (g ∈ B.type star ↔ Zeta.emb k g ≠ Zeta.emb k τ ∧ Zeta.emb k g ≠ Zeta.emb k (Qb.conj * τ))) ∧
    (∃ g, pl k (B.inducedPlace g) = pl k (B.inducedPlace τ) ∧ Zeta.emb k g ≠ Zeta.emb k τ) ∧ ∃ g ∈ B.type star, pl k (B.inducedPlace g) ≠ pl k (B.inducedPlace τ) := by
  obtain ⟨-, F, τ, -, i, rfl⟩ := h
  replace hk : grp k = F.k := by cases star <;> exact hk
  have v0 : F.v = B.inducedPlace F.τ₀ := by simpa [B.placesOf_eq] using F.v_mem
  have v1 : pl k F.v = pl k (B.inducedPlace τ) := by rw [place_eq_iff_exists_smul, hk]; simpa [Z.Flip.Induces, B.placesOf_eq] using i
  have em (a g) : g ∈ F.embeddingsOver₂ a ↔ Zeta.emb k g = Zeta.emb k a := by rw [eq_comm, emb_eq_iff, hk]; rfl
  have E {a g} (e : Zeta.emb k g = Zeta.emb k a) : g ∈ B.E ↔ a ∈ B.E := by
    simpa using mul_mem_cancel_right (y := a) (F.le_E ((em a g).2 e))
  have m : τ ∈ B.E := by
    obtain ⟨h, e, e'⟩ := place_inducedPlace_eq_iff.1 v1.symm
    exact (E e).2 (((mem_P (star := false)).1 (by rw [e', v0, mem_P]; simpa [Base.type] using F.τ₀_mem)).2 rfl)
  obtain ⟨a, a1, a2⟩ : ∃ g, pl k (B.inducedPlace g) = pl k (B.inducedPlace τ) ∧ Zeta.emb k g ≠ Zeta.emb k τ := by
    by_contra! e
    refine F.deg fun d hd => ?_
    have := (e (F.τ₀ * d⁻¹) (by rw [B.inducedPlace_mul, inv_inv, ← v0, QPlace.mem_D.1 hd, v1])).trans (e F.τ₀ (v0 ▸ v1)).symm
    rw [emb_eq_iff, hk] at this; simpa using this
  obtain ⟨w, hw, ne⟩ := F.second
  obtain ⟨b, b1, rfl⟩ := (B.placesOf_eq _).le hw
  have b2 : pl k (B.inducedPlace b) ≠ pl k (B.inducedPlace τ) := fun e => let ⟨g, m, e⟩ := (place_eq_iff_exists_smul k).1 (v1.trans e.symm); ne g (hk.le m) e
  have ty (g) : g ∈ F.type τ ↔ (g ∈ B.E ↔ Zeta.emb k g ≠ Zeta.emb k τ ∧ Zeta.emb k g ≠ Zeta.emb k (Qb.conj * τ)) := by
    have h1 := @E τ g; have h2 := @E (Qb.conj * τ) g
    rw [conj_mem_E] at h2
    simp only [Z.Flip.type, Set.mem_union, Set.mem_diff, em, Base.type, Set.mem_setOf_eq, iff_true]; clear * - h1 h2 m; tauto
  cases star
  · exact ⟨τ, by simpa [Base.type], fun g => (ty g).trans (by simp [Base.type]), ⟨a, a1, a2⟩, b, b1, b2⟩
  · exact ⟨Qb.conj * τ, by simpa [Base.type, conj_mem_E], fun g => (ty g).not.trans (by rw [not_iff, conj_conj]; simp [Base.type, and_comm]),
      ⟨_, place_conj_eq_of_place_eq a1, by rw [← conj_emb, ← conj_emb]; exact star_injective.ne a2⟩, Qb.conj * b, by simpa [Base.type, conj_mem_E] using b1,
      fun e => b2 (by simpa only [conj_conj] using place_conj_eq_of_place_eq e)⟩

theorem exists_dat (h : IsFlip t star) (hk : grp k = t.k) (D : P.Boundary p ℂ_[p]) : ∃ (X : CMTypeData k p) (f : ℕ) (T : FlipDat X D f), Dat t star T := by
  obtain ⟨gd, std⟩ := good h
  have it : Std.IsType p (grp k) (B.type star) := hk ▸
    ⟨gd.cm, gd.unr, fun g s m => iff_congr (mul_mem_cancel_right (gd.le_E m)) .rfl, fun _ => conj_type⟩
  obtain ⟨X, r⟩ : ∃ X : CMTypeData k p, Rep B X (B.type star) := by
    have e : B.ι.fieldRange = (algebraMap (PadicAlgCl p) ℂ_[p]).fieldRange := SetLike.coe_injective h.1.range
    exact ⟨it.toCM (k := k) B.odd ((B.ι.rangeRestrictFieldEquiv.trans (.subfieldCongr e)).trans (RingHom.rangeRestrictFieldEquiv _).symm),
      RingHom.ext fun x => RingHom.rangeRestrictFieldEquiv_apply_symm_apply (algebraMap (PadicAlgCl p) ℂ_[p]) _, fun _ => it.mem_typeOf (k := k)⟩
  have := X.isCM
  have sg {g h} (e : pl k (B.inducedPlace g) = pl k (B.inducedPlace h)) : g ∈ B.type star ↔ h ∈ B.type star := by simp only [← mem_P, Base.P, ← r.conn, e]
  obtain ⟨τ, m, ty, ⟨a, a1, a2⟩, b, b1, b2⟩ := exists_τ h hk
  have m' : Qb.conj * τ ∉ B.type star := fun h => conj_type.1 h m
  obtain ⟨f, T, pos, c, t0, ind⟩ := K.Make.flipDat X D h.2.choose.seven_le (Set.eq_empty_of_forall_notMem fun w h =>
    let ⟨_, m, e⟩ := (r.ex id w).1 h.1; let ⟨_, m', e'⟩ := (r.ex Not w).1 h.2; m' ((sg (e.trans e'.symm)).1 m)) (.id _) (fun _ => rfl) (fun _ => rfl) ((r.mem τ).2 m)
  have r' (b) : Rep B (X.flip (T.τ true 0) b) t.Φ := ⟨r.ι, fun g => by
    rw [ty, ← r.mem, ← conj_emb, ← t0]; exact mem_flip⟩
  have orb {u τ} (e : T.τ u 0 = Zeta.emb k τ) (g) : (∃ r, Zeta.emb k g = T.τ u r) ↔ pl k (B.inducedPlace g) = pl k (B.inducedPlace τ) := by
    rw [← ind u (pl k (B.inducedPlace τ)) (by rw [e, r.ι, induces]), r.ι, induces]
  have od {g} (h : ¬ (pl k (B.inducedPlace g) = pl k (B.inducedPlace (Qb.conj * τ)) ∨ pl k (B.inducedPlace g) = pl k (B.inducedPlace τ))) : g ∈ t.Φ ↔ g ∈ B.type star :=
    (ty g).trans (iff_true_right ⟨fun e => h (.inr (place_inducedPlace_congr e)), fun e => h (.inl (place_inducedPlace_congr e))⟩)
  have mx (g) : B.inducedPlace g ∈ t.mixed ↔ pl k (B.inducedPlace g) = pl k (B.inducedPlace (Qb.conj * τ)) ∨ pl k (B.inducedPlace g) = pl k (B.inducedPlace τ) := by
    have ha : a ∈ t.Φ := (ty a).2 (iff_of_true ((sg a1).2 m) ⟨a2, fun e => m' ((sg (a1.symm.trans (place_inducedPlace_congr e))).1 m)⟩)
    have hτ : τ ∉ t.Φ := fun h => (((ty τ).1 h).1 m).1 rfl
    refine ((r' 1).mixed _).symm.trans ((((r' 1).ex id _).and ((r' 1).ex Not _)).trans ⟨?_, ?_⟩)
    · rintro ⟨⟨x, x1, x2⟩, y, y1, y2⟩; by_contra h
      exact y1 ((od (by rwa [y2])).2 ((sg (x2.trans y2.symm)).1 ((od (by rwa [x2])).1 x1)))
    · rintro (e | e) <;> rw [e]
      exacts [⟨⟨_, (gd.conj_mem _).2 hτ, rfl⟩, _, fun h => (gd.conj_mem _).1 h ha, place_conj_eq_of_place_eq a1⟩, ⟨⟨a, ha, a1⟩, τ, hτ, rfl⟩]
  have b3 : Qb.conj * b ∉ B.type star := fun h => conj_type.1 h b1
  refine ⟨X, f, T, ?_, c, r, fun _ => r' _, fun cs g m => ?_, fun g => ?_, fun g h => od (mt (mx g).2 h),
    ⟨b, b1, fun h => ((mx b).1 h).elim (fun e => m' ((sg e).1 b1)) b2⟩, _, b3,
    fun h => ((mx _).1 h).elim (fun e => b2 (by simpa only [conj_conj] using place_conj_eq_of_place_eq e)) fun e => b3 ((sg e).2 m)⟩
  · by_contra l
    obtain rfl : f = 1 := by omega
    obtain ⟨n, e⟩ := (orb t0 a).2 a1
    exact a2 (e.trans (((T.eq_iff _ _).2 Nat.modEq_one).trans t0))
  · have key (G) (e : IntermediateField.fixedField G = k) (Ψ : Finset (k →+* ℂ)) (h : ∀ g, Zeta.emb k g ∈ Ψ ↔ g ∈ t.Φ) (m) :
        K.period B.ι Ψ ⟨Zeta.emb k g, m⟩ = periodOf B.ι G t.Φ g := by
      obtain rfl : Ψ = K.typeOf k t.Φ := Finset.ext ((emb_onto k).forall.2 fun g => (h g).trans
        (Std.IsType.mem_typeOf (k := k) (show Std.IsType p (grp k) t.Φ from hk ▸ ⟨gd.cm, gd.unr, gd.mul_mem, gd.conj_mem⟩)).symm)
      subst e; rw [periodOf, dif_pos ‹_›]; symm; exact dif_pos m
    rw [std g (((r' _).mem g).1 m), ← key _ (hk ▸ InfiniteGalois.fixedField_fixingSubgroup k) _ (r' (cs.b 0)).mem m, ← r.ι]; rfl
  · rw [mx, Bool.exists_bool, orb t0, orb (τ := Qb.conj * τ) (by rw [T.conj, t0, conj_emb])]

end ArtinSoluble.C.Zeta.Flip.MixedPlaces
