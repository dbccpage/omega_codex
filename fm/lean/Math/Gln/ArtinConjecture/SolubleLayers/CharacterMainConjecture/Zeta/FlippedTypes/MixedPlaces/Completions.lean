import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.MixedPlaces.FlippedDatum
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.MixedPlaces.TestFactorisation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.ClassExistence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Local
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Dense
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Exponentials
namespace ArtinSoluble.C.Zeta.Flip.MixedPlaces
open Z PadicHodge NumberField Rec ThetaClass
open Z.K (CMTypeData Induces FlipDat)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {k F : IntermediateField ℚ Qb} [NumberField k] [NumberField F]

variable (B F) in
structure Loc (g : GQ) where
  K : IntermediateField ℚ_[p] (PadicAlgCl p)
  [fin : FiniteDimensional ℚ_[p] K]
  j : F →+* K
  cx : Emb p K → F →+* ℂ
  field : ∀ s, s ∈ K.fixingSubgroup ↔ B.loc g s ∈ grp F
  coe : ∀ x, (j x : PadicAlgCl p) = B.emb g x
  compl : TateFactorsClassNumber.Lat.IsCompl p (pl F (B.inducedPlace g)) j
  hcx : ∀ τ x, B.ι (cx τ x) = τ (j x)
  emb : ∀ s, cx (Rec.emb K s) = Zeta.emb F (g * B.loc g s)

attribute [instance] Loc.fin

theorem nonempty_loc (g : GQ) : Nonempty (Loc B F g) := by
  have o : IsOpen (TateFactorsClassNumber.locGrp B F g : Set (Γ p)) := F.fixingSubgroup_isOpen.preimage (B.locHom g).continuous
  let K := IntermediateField.fixedField (TateFactorsClassNumber.locGrp B F g)
  have : FiniteDimensional ℚ_[p] K := TateFactorsClassNumber.finite_fixed o
  obtain ⟨j, h1, h2⟩ := TateFactorsClassNumber.Lat.isCompl (H := TateFactorsClassNumber.locGrp B F g) (i := K.val)
    (fun x => ⟨fun ⟨a, e⟩ s h => e ▸ a.2 ⟨s, h⟩, fun h => ⟨⟨x, fun s => h _ s.2⟩, rfl⟩⟩) B F g rfl
  have e (s : Γ p) (x : F) : B.ι (Zeta.emb F (g * B.loc g s) x) = Rec.emb K s (j x) :=
    by
    refine (B.coe_emb (g * B.loc g s) x).symm.trans ?_
    rw [B.emb_mul, B.emb_loc, ← h1]; rfl
  choose s hs using emb_surjective (K := K)
  exact ⟨K, j, fun τ => Zeta.emb F (g * B.loc g (s τ)),
    SetLike.ext_iff.1 (InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ o⟩), h1, h2,
    fun τ x => by rw [e, hs], fun _ => RingHom.ext fun x => B.ι.injective (by rw [e, e, hs])⟩

variable {ι : Type} [Fintype ι] {g : ι → GQ} (C : ∀ i, Loc B F (g i))

variable (t star) in
structure EmbeddingPlaces₂ extends Places B.ι (fun i => (C i).j) (fun i => (C i).cx) (Zeta.pl F '' B.P star) (Zeta.pl F '' t.mixed) where
  placeEmbedding : ∀ a, pl (Zeta.emb F a) = Zeta.pl F (B.inducedPlace a)
  v_eq : ∀ i, v i = Zeta.pl F (B.inducedPlace (g i))
  memP : ∀ v, Zeta.pl F v ∈ Zeta.pl F '' B.P star ↔ v ∈ B.P star
  memM : ∀ v, Zeta.pl F v ∈ Zeta.pl F '' t.mixed ↔ v ∈ t.mixed

theorem image_diff {V W : Set QPlace} (h : ∀ v, pl F v ∈ pl F '' W ↔ v ∈ W) : pl F '' (V \ W) = pl F '' V \ pl F '' W := by
  rw [← Set.image_diff_preimage]; congr 2; exact (Set.ext h).symm

variable {C} in
theorem EmbeddingPlaces₂.above (S : EmbeddingPlaces₂ t star C) : Zeta.pl F '' {v | v.char = p} = .range S.pl := by
  rw [← (emb_onto F).range_comp, show S.pl ∘ Zeta.emb F = Zeta.pl F ∘ B.inducedPlace from funext S.placeEmbedding, Set.range_comp]
  congr 1; exact Set.ext fun v => ⟨B.exists_inducedPlace, fun ⟨g, e⟩ => e ▸ B.char_inducedPlace g⟩

theorem P_not : B.P (!star) = {v | v.char = p} \ B.P star := by
  ext v; by_cases h : v.char = p
  · obtain ⟨g, rfl⟩ := B.exists_inducedPlace h; cases star <;> simp [mem_P, Base.type]
  · exact iff_of_false (fun m => let ⟨g, _, e⟩ := (B.placesOf_eq _).le m; h (e ▸ B.char_inducedPlace g)) (h ·.1)

variable {C} in
theorem EmbeddingPlaces₂.N_mem (S : EmbeddingPlaces₂ t star C) (y : F) : ∃ a : ℚ_[p], algebraMap _ _ a = S.N y := by
  classical
  choose a ha using emb_onto F
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p])
      (∏ τ, if S.pl τ ∈ Zeta.pl F '' B.P star \ Zeta.pl F '' t.mixed then B.emb (a τ) y else 1)).2 fun s => by
    let m (τ) := Zeta.emb F (a τ * B.loc (a τ) s)
    have e (τ) (x : F) : B.emb (a (m τ)) x = s (B.emb (a τ) x) := by rw [(emb_eq B).1 (ha (m τ)), B.emb_mul, B.emb_loc]
    rw [map_prod]
    refine Fintype.prod_bijective m (Finite.injective_iff_bijective.1 fun σ τ h => ?_) _ _ fun τ => ?_
    · rw [← ha σ, ← ha τ, emb_eq B]; exact fun x => s.injective (by rw [← e, h, e])
    · have : S.pl (m τ) = S.pl τ := by rw [S.placeEmbedding, (B.inducedPlace_eq_iff _ _).2 ⟨s, rfl⟩, ← S.placeEmbedding, ha]
      simp only [this, e, apply_ite s, map_one]
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p), hc, map_prod, Places.N, @Finset.prod_filter]
  congr! 1 with τ; split_ifs
  exacts [(B.coe_emb _ _).trans (congrArg B.ι (RingHom.congr_fun (ha τ) y)), map_one _]

variable {X : CMTypeData k p} {D : P.Boundary p ℂ_[p]} {f : ℕ} {T : FlipDat X D f} (d : Dat t star T)

include d in
theorem Dat.conn : t.conn = B.P star ∪ t.mixed := by
  ext v; by_cases m : v ∈ t.mixed; · exact iff_of_true m.1 (.inr m)
  rw [Set.mem_union, or_iff_left m, Typ.conn, Base.P, B.placesOf_eq, B.placesOf_eq]
  exact exists_congr fun g => and_congr_left fun e => d.ord g (e ▸ m)

variable [Algebra k F] [IsScalarTower k F Qb]

theorem res_emb (a : GQ) : ThetaClass.res k (Zeta.emb F a) = Zeta.emb k a :=
  RingHom.ext fun x => congrArg (fun x => Qb.toC (a x)) (IsScalarTower.algebraMap_apply k F Qb x).symm

theorem mem_placesOver_iff {V : Set (Pl k)} {v} : pl F v ∈ ov F V ↔ pl k v ∈ V := by
  rw [ov, Set.mem_preimage]; congr! 1; ext x
  exact iff_of_eq (congrArg (· ∈ v.ideal) (RingOfIntegers.ext (IsScalarTower.algebraMap_apply k F Qb x).symm))

theorem placesOver_eq_image {V : Set (Pl k)} {W : Set QPlace} (h : ∀ v, pl k v ∈ V ↔ v ∈ W) : ov F V = pl F '' W ∧ ∀ v, pl F v ∈ pl F '' W ↔ v ∈ W := by
  obtain rfl : pl F ⁻¹' ov F V = W := Set.ext fun v => (mem_placesOver_iff (V := V)).trans (h v)
  rw [(place_surjective_of_field F).image_preimage]; exact ⟨rfl, fun _ => .rfl⟩

variable (cs : K.FlipCst k p ℂ_[p] f)
include d cs

theorem Dat.nonempty_pls_of_mixed (mem : ∀ i, B.inducedPlace (g i) ∈ t.mixed) (bij : ∀ v ∈ t.mixed, ∃! i, pl F v = pl F (B.inducedPlace (g i))) : Nonempty (EmbeddingPlaces₂ t star C) := by
  choose a ha using emb_onto F
  have hP := (placesOver_eq_image (F := F) d.rep.conn).2; have hM := (placesOver_eq_image (F := F) (d.rep' cs).mixed).2
  have pe (b) : pl F (B.inducedPlace (a (Zeta.emb F b))) = pl F (B.inducedPlace b) := place_inducedPlace_congr (ha _)
  have inj : Function.Injective fun i => pl F (B.inducedPlace (g i)) := fun i _ e => (bij _ (mem i)).unique rfl e
  have onto (i : ι) (τ) : pl F (B.inducedPlace (a τ)) = pl F (B.inducedPlace (g i)) ↔ ∃ s, (C i).cx s = τ := by
    rw [same, (emb_surjective (K := (C i).K)).exists]; simp only [ha, (C i).emb, eq_comm]
  refine ⟨⟨fun τ => pl F (B.inducedPlace (a τ)), _, fun τ x y => ?_, fun i => (C i).compl, inj, ?_, fun i => (C i).hcx, ?_, onto, ?_, ?_, ?_⟩, pe, fun _ => rfl, hP, hM⟩
  · rw [← norm_emb_le_iff, ha]; rfl
  · exact (Set.range_subset_iff.2 fun i => Set.mem_image_of_mem _ (mem i)).antisymm (Set.image_subset_iff.2 fun v h => (bij v h).exists.imp fun _ => .symm)
  · rintro ⟨i, σ⟩ ⟨i', τ⟩ (e : (C i).cx σ = (C i').cx τ)
    obtain rfl := inj (((onto i _).2 ⟨σ, e⟩).symm.trans ((onto i' _).2 ⟨τ, rfl⟩))
    exact congrArg _ (DFunLike.ext' ((C i).compl.dense.equalizer (g := σ) (h := τ) σ.toLinearMap.continuous_of_finiteDimensional
      τ.toLinearMap.continuous_of_finiteDimensional (funext fun x => by simp only [Function.comp_apply, ← (C i).hcx, e])))
  · rintro _ ⟨v, h, rfl⟩; obtain ⟨b, -, rfl⟩ := (B.placesOf_eq _).le h; exact ⟨_, pe b⟩
  · obtain ⟨b, h, m⟩ := d.et
    exact ⟨Zeta.emb F b, by rw [pe]; exact (·.elim (fun e => h (mem_P.1 ((hP _).1 e))) fun e => m ((hM _).1 e))⟩
  · obtain ⟨b, h, m⟩ := d.po
    exact ⟨Zeta.emb F b, by rw [pe]; exact ⟨(hP _).2 (mem_P.2 h), mt (hM _).1 m⟩⟩

variable {C} (S : EmbeddingPlaces₂ t star C)

omit cs in
theorem Dat.sg : ∀ τ, ThetaClass.res k τ ∈ X.Φ ↔ S.pl τ ∈ pl F '' B.P star :=
  (emb_onto F).forall.2 fun a => by rw [res_emb, d.rep.mem, S.placeEmbedding, S.memP, mem_P]

omit cs in
theorem Dat.mx : ∀ τ, (∃ u r, ThetaClass.res k τ = T.τ u r) ↔ S.pl τ ∈ pl F '' t.mixed :=
  (emb_onto F).forall.2 fun a => by rw [res_emb, S.placeEmbedding, S.memM, d.mixed]

include S in
open Classical in
theorem Dat.setup (gd : t.Good) (le : grp F ≤ t.k) {n : ℕ} {σ : Fin n → GQ} (hσ : t.IsEnum (grp F) σ) : ∃ w₁ w₂,
    ov F {w₁} ⊆ pl F '' ({v | v.char = p} \ t.conn) ∧
    Setup T cs (fun i => (C i).K) (fun i => (C i).j) (fun i => B.inducedPlace (g i) ∈ B.P star) (fun i => (C i).cx) (Zeta.emb F ∘ σ) w₁ w₂ := by
  obtain ⟨a, a1, a2⟩ := d.et; obtain ⟨b, b1, b2⟩ := d.po
  have r := d.rep' cs
  have hP : _ = pl F '' B.P star := (placesOver_eq_image d.rep.conn).1; have hM := (placesOver_eq_image (F := F) r.mixed).1
  have h₁ : pl k (B.inducedPlace a) ∉ (T.cm cs 0).conn := fun h => (d.conn.le ((r.conn _).1 h)).elim (mt mem_P.1 a1) a2
  have sd (i) : S.v i ∈ ov F X.conn ↔ decide (B.inducedPlace (g i) ∈ B.P star) := by rw [hP, S.v_eq, S.memP, decide_eq_true_iff]
  have side {i τ u r} (e : ThetaClass.res k ((C i).cx τ) = T.τ u r) : decide (B.inducedPlace (g i) ∈ B.P star) = u := by
    rw [Bool.eq_iff_iff, ← sd, hP, ← (S.conto i _).2 ⟨τ, rfl⟩, ← d.sg, e]
    cases u <;> simp only [T.conj, X.type, T.mem] <;> simp
  refine ⟨pl k (B.inducedPlace a), pl k (B.inducedPlace b), (place_surjective_of_field F).forall.2 fun v h => ?_,
    { c_id := RingHom.congr_fun d.c, hcx := fun i => d.rep.ι ▸ (C i).hcx, inj := S.uncurryInjective, onto := fun τ u => ⟨?_, ?_⟩, mixed := ?_
      place := fun i => ⟨_, hM.ge (S.range.le ⟨i, rfl⟩), sd i, (S.compl i).le⟩
      leg := fun v h => by obtain ⟨i, rfl⟩ := S.range.ge (hM.le h); exact ⟨i, sd i, (S.compl i).le⟩
      mem := fun s => by rw [Function.comp_apply, res_emb, r.mem]; exact hσ.mem s
      bij := gd.bijective F le hσ, finite := hP ▸ (Set.finite_range _).subset S.sub, h₁
      conn := Set.ext ((place_surjective_of_field k).forall.2 fun v => by rw [Set.mem_union, r.conn, d.rep.conn, r.mixed]; exact Set.ext_iff.1 d.conn v)
      h₂ := ⟨(d.rep.conn _).2 (mem_P.2 b1), mt (r.mixed _).1 b2⟩ }⟩
  · have e : pl k v = pl k (B.inducedPlace a) := (mem_placesOver_iff (V := {pl k (B.inducedPlace a)})).1 h
    refine ⟨v, ⟨?_, fun h => h₁ (e ▸ (r.conn v).2 h)⟩, rfl⟩
    obtain ⟨_, -, rfl⟩ := place_inducedPlace_eq_iff.1 e.symm; exact B.char_inducedPlace _
  · rintro ⟨n, e⟩
    obtain ⟨i, hi⟩ := S.range.ge ((d.mx S τ).1 ⟨u, n, e⟩); obtain ⟨τ, rfl⟩ := (S.conto i _).1 hi.symm
    exact ⟨i, τ, side e, rfl⟩
  · rintro ⟨i, τ, rfl, rfl⟩
    obtain ⟨u, n, e⟩ := (d.mx S _).2 (S.range.le ⟨i, ((S.conto i _).2 ⟨τ, rfl⟩).symm⟩)
    exact ⟨n, by rwa [side e]⟩
  · exact (emb_onto k).forall.2 fun a => by simp only [d.rep.ι, induces, exists_eq_right', r.mixed, d.mixed]

end ArtinSoluble.C.Zeta.Flip.MixedPlaces
