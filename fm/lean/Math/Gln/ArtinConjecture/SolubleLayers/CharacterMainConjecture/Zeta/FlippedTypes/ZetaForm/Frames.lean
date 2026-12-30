import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Limit
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Join
open Z Mix Filter Ultra
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {K : LimitField p} {T : Set (Place p)}

theorem mul_loc (g s) : g * B.loc g s = B.loc 1 s * g := by
  have := B.loc_mul_left 1 g s
  rw [one_mul] at this; rw [this]; group

theorem inducedPlace_loc (g s) : B.inducedPlace (g * B.loc g s) = B.inducedPlace g := (B.inducedPlace_eq_iff _ _).2 ⟨s, rfl⟩

theorem isMod {G : Subgroup GQ} (le : G ≤ B.E) (star) : B.IsModulus star G {v | v.char = p} (B.P star) :=
  B.isModulus star le ⟨fun _ _ _ h => (QPlace.char_smul ..).trans h, (Set.finite_singleton p).subset (Set.image_subset_iff.2 fun _ => id)⟩ fun _ => id

theorem mem_P {g} : B.inducedPlace g ∈ B.P star ↔ (g ∈ B.E ↔ star = false) := by
  have k : ∀ {star}, (g ∈ B.E ↔ star = false) → B.inducedPlace g ∈ B.P star := fun h => (B.placesOf_eq _).ge ⟨g, h, rfl⟩
  exact ⟨fun h => by_contra fun n => ((isMod le_rfl star).ConjugatePlaces_subset (k (by cases star <;> simpa using n))).2 h, k⟩

theorem good (h : IsFlip t star) : t.Good := by
  obtain ⟨-, F, τ, -, i, rfl⟩ := h
  split_ifs; exacts [(Typ.good_flip F i).bar, Typ.good_flip F i]

theorem exists_unflipped (F : Z.Flip B) {τ} (h : F.Induces τ) (g) : ∃ x, B.inducedPlace x = B.inducedPlace g ∧ (x ∈ F.type τ ↔ g ∈ B.E) := by
  obtain ⟨a, ha, e⟩ := h
  rw [B.placesOf_eq, Set.image_singleton, Set.mem_singleton_iff, ← eq_inv_smul_iff, ← B.inducedPlace_mul] at e
  obtain ⟨y, hy, n⟩ := SetLike.not_le_iff_exists.1 F.deg
  obtain ⟨s, rfl⟩ := (B.mem_D_inducedPlace _).1 (e ▸ hy)
  rw [B.loc_mul_left, Subgroup.mul_mem_cancel_right _ ha, Subgroup.mul_mem_cancel_left _ (inv_mem ha), eq_inv_mul_of_mul_eq (mul_loc τ s)] at n
  have k : ∀ τ, τ⁻¹ * (B.loc 1 s * τ) ∉ F.k → ∃ x, B.inducedPlace x = B.inducedPlace g ∧ x ∉ F.embeddingsOver₂ τ := fun τ n => by
    by_cases h : τ⁻¹ * g ∈ F.k
    exacts [⟨_, inducedPlace_loc g s, fun (k : _ ∈ F.k) => n (by simpa [mul_loc, mul_assoc] using mul_mem k (inv_mem h))⟩, ⟨g, rfl, h⟩]
  have E : ∀ {x}, B.inducedPlace x = B.inducedPlace g → (x ∈ B.type false ↔ g ∈ B.E) := fun e => mem_P.symm.trans (by simp [e, mem_P])
  by_cases hg : g ∈ B.E
  · exact (k τ n).imp fun x h => ⟨h.1, iff_of_true (.inl ⟨(E h.1).2 hg, h.2⟩) hg⟩
  · refine (k (Qb.conj * τ) fun h => n ?_).imp fun x h => ⟨h.1, iff_of_false (not_or.2 ⟨fun a => hg ((E h.1).1 a.1), h.2⟩) hg⟩
    simpa [mul_assoc] using mul_mem h (mul_mem (inv_mem (F.cm τ⁻¹)) (F.cm (B.loc 1 s * τ)⁻¹))

theorem conn_eq (h : IsFlip t star) : B.P star ∪ t.mixed = t.conn := by
  have k : ∀ {Φ v}, v ∈ placesOf B.ι Φ → ∃ x, B.inducedPlace x = v ∧ (x ∈ t.Φ ↔ v ∈ B.P star) := fun hv => by
    obtain ⟨g, -, rfl⟩ := (B.placesOf_eq _).le hv
    obtain ⟨-, F, τ, -, i, rfl⟩ := h
    exact (exists_unflipped F i g).imp fun x h => ⟨h.1, by cases star <;> simp [mem_P, Typ.bar, Typ.flip, h.2]⟩
  refine (Set.union_subset (fun v h => ?_) Set.inter_subset_left).antisymm fun v h => or_iff_not_imp_left.2 fun n => ⟨h, ?_⟩ <;> obtain ⟨x, e, i⟩ := k h
  exacts [(B.placesOf_eq _).ge ⟨x, i.2 h, e⟩, (B.placesOf_eq _).ge ⟨x, mt i.1 n, e⟩]

theorem emb_eq {L : Leg p} {G g} (hL : L.IsAt t star G g) {a b} : Rec.emb L.K a = Rec.emb L.K b ↔ (g * B.loc g a)⁻¹ * (g * B.loc g b) ∈ G := by
  rw [show (g * B.loc g a)⁻¹ * (g * B.loc g b) = B.locHom g (a⁻¹ * b) by rw [map_mul, map_inv]; simp [mul_assoc], B.locHom_apply, ← hL.field, AlgHom.ext_iff]
  exact forall_congr' fun x => (algebraMap (Qp p) ℂ_[p]).injective.eq_iff.trans (eq_comm.trans a.symm_apply_eq.symm)

theorem near {G : Subgroup GQ} {g s x} (h : (g * B.loc g s)⁻¹ * x ∈ G) : B.inducedPlace x ∈ primeOf G (B.inducedPlace g) :=
  ⟨_, inv_mem h, by rw [← inducedPlace_loc g s, ← B.inducedPlace_mul, mul_inv_cancel_left]⟩

variable (fr : Frame t K)

def MixedPrime : Type := Set.range fr.base
instance : Fintype (MixedPrime fr) := Fintype.ofFinite (Set.range fr.base)
instance : LinearOrder (MixedPrime fr) := .lift' _ (Fintype.equivFin _).injective
def ix (j : Fin fr.n) : MixedPrime fr := ⟨_, j, rfl⟩
theorem frameIndex_surjective : Function.Surjective (ix fr) := Set.rangeFactorization_surjective
variable {fr}
def MixedPrime.base (i : MixedPrime fr) : 𝔾 p := i.1
def MixedPrime.g (i : MixedPrime fr) : GQ := toAbsoluteGalois p i.base
abbrev MixedPrime.Fib (i : MixedPrime fr) : Type := {j // ix fr j = i}

theorem toAbsoluteGalois_dec_mul_base (j s) : toAbsoluteGalois p (B.dec 1 s * fr.base j) = (ix fr j).g * B.loc (ix fr j).g s := by rw [mul_loc, map_mul, B.toAbsoluteGalois_decomposition_eq_local]; rfl

variable (fixed : IsFixedField K.toSubgroup)
include fixed

theorem MixedPrime.inj (i j : MixedPrime fr) (h : B.inducedPlace j.g ∈ primeOf (fixedGrp K) (B.inducedPlace i.g)) : i = j := by
  obtain ⟨i, rfl⟩ := frameIndex_surjective fr i
  obtain ⟨j, rfl⟩ := frameIndex_surjective fr j
  obtain ⟨a, ha, e⟩ := h
  rw [← eq_inv_smul_iff, ← B.inducedPlace_mul] at e
  obtain ⟨s, e⟩ := (B.inducedPlace_eq_iff _ _).1 e.symm
  refine Subtype.ext (fr.same i j ⟨(fr.base j)⁻¹ * (B.dec 1 s * fr.base i), (mem_fixed fixed _).1 ?_, ?_⟩).symm
  · rw [map_mul, map_inv, toAbsoluteGalois_dec_mul_base, ← e]; exact (congrArg (· ∈ fixedGrp K) (inv_mul_cancel_left _ a)).mpr ha
  · simp [mul_smul, Place.mem_D.1 (B.dec_mem_D 1 s)]

variable (ht : t.Good) (le : fixedGrp K ≤ t.k)
include ht le

theorem frame_spec : (∀ i : MixedPrime fr, B.inducedPlace i.g ∈ t.mixed) ∧ (⋃ i : MixedPrime fr, primeOf (fixedGrp K) (B.inducedPlace i.g)) = t.mixed ∧
    ∀ (i : MixedPrime fr) (L : Leg p), L.IsAt t star (fixedGrp K) i.g → Function.Injective (Rec.emb L.K ∘ fun j : i.Fib => fr.s j) ∧
      ∀ σ, Rec.emb L.K σ ∈ Set.range (Rec.emb L.K ∘ fun j : i.Fib => fr.s j) ↔ i.g * B.loc i.g σ ∉ t.Φ := by
  have mv : ∀ {x y}, x⁻¹ * y ∈ fixedGrp K → x ∉ t.Φ ∧ B.inducedPlace x ∈ t.conn → y ∉ t.Φ ∧ B.inducedPlace y ∈ t.conn := fun {x y} h ⟨a, b⟩ => by
    obtain ⟨y, rfl⟩ := mul_left_surjective x y
    rw [inv_mul_cancel_left] at h
    obtain ⟨z, hz, e⟩ := (B.placesOf_eq _).le b
    exact ⟨mt (ht.mul_mem _ _ (le h)).1 a, (B.placesOf_eq _).ge ⟨_, (ht.mul_mem _ _ (le h)).2 hz, by simp only [B.inducedPlace_mul, e]⟩⟩
  have mx : ∀ {x}, x ∉ t.Φ ∧ B.inducedPlace x ∈ t.conn → B.inducedPlace x ∈ t.mixed := fun h => ⟨h.2, (B.placesOf_eq _).ge ⟨_, h.1, rfl⟩⟩
  have q : ∀ {x y : 𝔾 p}, (x : 𝔾 p ⧸ K.toSubgroup) = y ↔ (toAbsoluteGalois p x)⁻¹ * toAbsoluteGalois p y ∈ fixedGrp K := by
    intro x y; rw [← map_inv, ← map_mul, mem_fixed fixed]; exact QuotientGroup.eq
  obtain ⟨e, he⟩ := fr.bij
  have f1 := fun j => mv (q.1 ((QuotientGroup.out_eq' _).trans (he j))) (e j).2
  have f3 : ∀ x, x ∉ t.Φ ∧ B.inducedPlace x ∈ t.conn → ∃ j, (toAbsoluteGalois p (B.dec 1 (fr.s j) * fr.base j))⁻¹ * x ∈ fixedGrp K := (toAbsGaloisRat_surjective (p := p)).forall.2 fun x h =>
    (e.surjective ⟨x, mv (q.1 (QuotientGroup.out_eq' _).symm) h⟩).imp fun j k => q.1 ((he j).symm.trans (congrArg Subtype.val k))
  simp only [toAbsoluteGalois_dec_mul_base] at f1 f3
  have mem : ∀ i : MixedPrime fr, B.inducedPlace i.g ∈ t.mixed := (frameIndex_surjective fr).forall.2 fun j => by simpa only [inducedPlace_loc] using mx (f1 j)
  refine ⟨mem, (Set.iUnion_subset ((frameIndex_surjective fr).forall.2 ?_)).antisymm fun v h => ?_, fun i L hL => ⟨fun a b h => ?_, fun σ => ⟨?_, fun h => ?_⟩⟩⟩
  · rintro j _ ⟨a, ha, rfl⟩
    rw [← inducedPlace_loc _ (fr.s j), ← inv_inv a, ← B.inducedPlace_mul]
    exact mx (mv (by rw [inv_mul_cancel_left]; exact inv_mem ha) (f1 j))
  · obtain ⟨x, n, rfl⟩ := (B.placesOf_eq _).le h.2
    exact Set.mem_iUnion.2 ⟨_, near (f3 x ⟨n, h.1⟩).choose_spec⟩
  · refine Subtype.ext (e.injective (Subtype.ext ?_))
    rw [he, he, q, toAbsoluteGalois_dec_mul_base, toAbsoluteGalois_dec_mul_base, a.2, b.2]; exact (emb_eq hL).1 h
  · rintro ⟨⟨j, rfl⟩, h⟩; exact (mv ((emb_eq hL).1 h) (f1 j)).1
  · obtain ⟨j, k⟩ := f3 _ ⟨h, by rw [inducedPlace_loc]; exact (mem i).1⟩
    obtain rfl := MixedPrime.inj fixed (ix fr j) i (by simpa only [inducedPlace_loc] using near k)
    exact ⟨⟨j, rfl⟩, (emb_eq hL).2 k⟩

end ArtinSoluble.C.Zeta.Flip.Join
