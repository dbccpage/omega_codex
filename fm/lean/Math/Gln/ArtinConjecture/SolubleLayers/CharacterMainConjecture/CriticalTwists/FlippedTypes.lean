import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.WeightCount
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Coefficients
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.SpreadingIdentities
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Cochains

noncomputable section
namespace ArtinSoluble.C.Crit
open Mix Filter Topology Lines
open Z (Twist Coords)
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {fr : Frame t K} {z : P.Roots p} {k : GQ → ℤ} {χ : Twist K} {σ : Type} [Fintype σ]
  {F : Z.Flip B} {τ : GQ}

open Zeta.Flip.Join (mem_P mul_loc)

theorem inducedPlace_iff {g h} : B.inducedPlace h = B.inducedPlace g ↔ ∃ s, h = B.loc 1 s * g := by simp only [B.inducedPlace_eq_iff, mul_loc]

variable (F) in
theorem cm_mem (g : GQ) : (g * Qb.conj)⁻¹ * (Qb.conj * g) ∈ F.k := by simpa [mul_assoc] using F.cm g⁻¹

theorem induces_iff : F.Induces τ ↔ ∃ a : GQ, a ∈ F.k ∧ B.inducedPlace (τ * a) = F.v := by
  simp only [Z.Flip.Induces, B.placesOf_eq, Set.image_singleton, Set.mem_singleton_iff, B.inducedPlace_mul]
  exact exists_congr fun a => and_congr_right' (eq_comm.trans inv_smul_eq_iff.symm)

theorem bar_iff (ind : F.Induces τ) {v} : v ∈ Z.placesOf B.ι (F.embeddingsOver₂ (Qb.conj * τ)) ↔ ∃ a : GQ, a ∈ F.k ∧ (a * Qb.conj)⁻¹ • F.v = v := by
  obtain ⟨b, hb, e⟩ := induces_iff.1 ind
  have key : ∀ a : GQ, τ * b * (a * Qb.conj) ∈ F.embeddingsOver₂ (Qb.conj * τ) ↔ a ∈ F.k := fun a => by
    change _ ∈ F.k ↔ _
    rw [← mul_mem_cancel_right (cm_mem F (τ * b * a)), ← mul_mem_cancel_left hb (y := a)]; simp [mul_assoc]
  rw [B.placesOf_eq, Set.mem_image, ((mul_left_surjective (τ * b)).comp (mul_right_surjective Qb.conj)).exists]
  simp only [Function.comp, key, B.inducedPlace_mul (τ * b), e]

theorem conn_flip (ind : F.Induces τ) : (Typ.flip F τ).conn = B.P false ∪ Z.placesOf B.ι (F.embeddingsOver₂ (Qb.conj * τ)) :=
  subset_antisymm (fun _ ⟨g, h, e⟩ => h.imp (⟨g, ·.1, e⟩) (⟨g, ·, e⟩)) (Set.union_subset (P_subset ind) fun _ ⟨g, h, e⟩ => ⟨g, .inr h, e⟩)

theorem strict_eq (ind : F.Induces τ) : strict F S = etale (.flip F τ) S := by
  have i0 : F.Induces F.τ₀ := ⟨1, one_mem _, by simpa using F.v_mem⟩
  have : (Typ.flip F τ).conn = B.P false ∪ F.mixed := Set.ext fun v => by
    rw [conn_flip ind, Set.mem_union, bar_iff ind, ← bar_iff i0]
    exact ⟨.imp_right fun ⟨g, h, e⟩ => ⟨g, .inr h, e⟩, fun h => h.elim .inl fun ⟨g, h, e⟩ => h.imp (fun h => ⟨g, iff_of_true (mem_E_of_mem_embeddings i0 h) rfl, e⟩) (⟨g, ·, e⟩)⟩
  refine congrArg (S \ ·) (Set.ext fun w => ?_)
  simp only [this, above, Z.Flip.mix, Set.mem_union, Set.mem_setOf_eq, or_and_right, exists_or]

theorem etale_nonempty (ind : F.Induces τ) (hT : IsLevel K T) : (etale (.flip F τ) T).Nonempty := by
  obtain ⟨w, hw, ne⟩ := F.second
  obtain ⟨g, hg, rfl⟩ := (B.placesOf_eq _).le hw
  refine ⟨(ofAbsGaloisRat p (g * Qb.conj))⁻¹ • B.place 1, hT.pPlaces_subset ((isLevel_pPlaces ⊤).stable _ trivial _ (B.place_mem 1)), ?_⟩
  rw [base_mem_above, toAbsGaloisRat_ofAbsGaloisRat, conn_flip ind, Set.mem_union, bar_iff ind, mem_P, B.inducedPlace_mul]
  rintro (h | ⟨a, ha, e⟩)
  exacts [B.imaginary ((mul_mem_cancel_left (hg.2 rfl)).1 (h.2 rfl)), ne a⁻¹ (inv_mem ha) (by simpa [mul_smul] using e)]

theorem exists_deg (k : OpenSubgroup GQ) (g) (unr : (B.inducedPlace g).I ≤ k.toSubgroup) : ∃ f ≠ 0, ∀ s, B.loc g s ∈ k ↔ P.Over f s 0 := by
  have hv := B.char_inducedPlace g
  have := k.toSubgroup.quotient_finite_of_isOpen k.isOpen
  have p1 := (Fact.out : p.Prime).one_lt
  obtain ⟨φ, hφ⟩ := (B.inducedPlace g).exists_isFrob
  obtain ⟨f, f0, hf⟩ : ∃ f ≠ 0, ∀ j : ℕ, φ⁻¹ ^ j ∈ k.toSubgroup ↔ f ∣ j :=
    ⟨Function.minimalPeriod (φ • ·) ((1 : GQ) : GQ ⧸ k.toSubgroup), (Function.minimalPeriod_pos_of_mem_periodicPts ((MulAction.injective φ).mem_periodicPts _)).ne', fun j => by
      rw [← MulAction.pow_smul_eq_iff_minimalPeriod_dvd]; simp [QuotientGroup.eq]⟩
  refine ⟨f, f0, fun s => ?_⟩
  have : NeZero (p ^ f - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow f0 p1)⟩
  have pr := Qb.zeta_prim (p ^ f - 1)
  generalize Qb.zeta _ = ζ at pr
  have cop : (p ^ f - 1).Coprime (B.inducedPlace g).char :=
    ((Nat.coprime_self_sub_left (NeZero.pos (p ^ f))).2 (by simp)).of_dvd_right (hv.dvd.trans (dvd_pow_self p f0))
  trans B.loc g s ∈ MulAction.stabilizer GQ ζ
  swap
  · change B.loc g s ζ = ζ ↔ _
    rw [← (B.emb g).injective.eq_iff, B.emb_loc, P.Over]
    replace pr := pr.map_of_injective (B.emb g).injective
    simp only [ZMod.val_zero, pow_zero, pow_one, ← pow_sub_one_mul (M := Qp p) (NeZero.ne (p ^ f)), mul_left_eq_self₀]
    refine ⟨?_, fun h => h _ (.inl pr.pow_eq_one)⟩
    rintro h x (hx | rfl)
    · obtain ⟨i, -, rfl⟩ := pr.eq_pow_of_pow_eq_one hx; rw [map_pow, h]
    · simp
  have hd := (B.mem_D_inducedPlace g).2 ⟨s, rfl⟩
  generalize B.loc g s = d at hd ⊢
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (k.isOpen.inter ((GQ.isLocallyConstant_apply ζ).isOpen_fiber ζ)) ⟨k.one_mem, rfl⟩
  obtain ⟨j, i, hi, e⟩ := hφ.generates (U := W.toSubgroup) W.isOpen (inv_mem hd)
  have hw := hW ((QuotientGroup.eq (b := φ ^ j * i)).1 e)
  have red : ∀ V : Subgroup GQ, i ∈ V → d⁻¹⁻¹ * (φ ^ j * i) ∈ V → (d ∈ V ↔ φ⁻¹ ^ j ∈ V) := fun V a b => by
    rw [← mul_assoc, mul_mem_cancel_right a] at b
    rw [← mul_mem_cancel_left (y := φ⁻¹ ^ j) b]; simp
  have h1 : ∀ j : ℕ, (φ⁻¹ ^ j) ζ = ζ ^ p ^ j := Nat.rec (by simp) fun j ih => by
    rw [pow_succ, AlgEquiv.mul_apply, hφ.inv_apply_root cop pr.pow_eq_one, map_pow, ih, hv, pow_succ, pow_mul]
  rw [← OpenSubgroup.mem_toSubgroup, red _ (unr hi) hw.1, red (MulAction.stabilizer GQ ζ) (QPlace.apply_root_of_mem_I hi cop pr.pow_eq_one) hw.2, hf]
  change _ ↔ (φ⁻¹ ^ j) ζ = ζ
  rw [h1, ← pow_sub_one_mul (NeZero.ne (p ^ j)), mul_eq_right₀ (pr.ne_zero (NeZero.ne _)), pr.pow_eq_one_iff_dvd, ← Nat.gcd_eq_left_iff_dvd,
    ← Nat.gcd_eq_left_iff_dvd, Nat.pow_sub_one_gcd_pow_sub_one, tsub_left_inj NeZero.one_le NeZero.one_le, Nat.pow_right_inj p1]

theorem mixed_deg (ind : F.Induces τ) : ∃ f ≠ 0, ∀ g, B.inducedPlace g ∈ (Typ.flip F τ).mixed → ∀ s, B.loc g s ∈ F.k ↔ P.Over f s 0 := by
  obtain ⟨f, f0, H⟩ := exists_deg (B := B) F.k τ (F.unr _ (B.char_inducedPlace τ))
  have : NeZero f := ⟨f0⟩
  obtain ⟨d, -, hd⟩ := P.exists_overHom p f
  have em : ∀ {τ g}, g ∈ F.embeddingsOver₂ τ → ∀ s, B.loc g s ∈ F.k ↔ B.loc τ s ∈ F.k := fun {τ g} (h : _ ∈ F.k) s => by
    rw [← mul_inv_cancel_left τ g, B.loc_mul_left, mul_mem_cancel_right h, mul_mem_cancel_left (inv_mem h)]
  refine ⟨f, f0, fun g hg s => ?_⟩
  obtain ⟨x, e, hx⟩ : ∃ x, B.inducedPlace x = B.inducedPlace g ∧ ∀ s, B.loc x s ∈ F.k ↔ B.loc τ s ∈ F.k := by
    obtain ⟨x, hx | hx, ex⟩ := (B.placesOf_eq _).le hg.1
    · obtain ⟨y, hy, ey⟩ := (B.placesOf_eq _).le hg.2
      exact ⟨y, ey, em (by_contra fun n => hy (.inl ⟨mem_P.1 (by rw [ey, ← ex]; exact mem_P.2 hx.1), n⟩))⟩
    refine ⟨x, ex, fun s => ?_⟩
    rw [em hx, ← mul_mem_cancel_right (mul_mem (inv_mem (cm_mem F τ)) (cm_mem F (B.loc 1 s * τ))),
      eq_inv_mul_of_mul_eq (mul_loc τ s), eq_inv_mul_of_mul_eq (mul_loc (Qb.conj * τ) s)]
    simp [mul_assoc]
  obtain ⟨r, rfl⟩ := (B.inducedPlace_eq_iff _ _).1 e.symm
  rw [B.loc_mul_left, show (B.loc x r)⁻¹ * B.loc x s * B.loc x r = B.locHom x (r⁻¹ * s * r) by rw [map_mul, map_mul, map_inv]; rfl, B.locHom_apply, hx, H]
  simp [hd]

theorem data (P92 : P.P9_2 p) (P101 : P.PadicPeriodTheoremForCharacter p) (𝒞 : Z.Coeffs B) (hB : B.IsStd) (hF : F.IsStd) (ind : F.Induces τ) (hK : (Typ.flip F τ).Over K)
    (fixed : IsFixedField K.toSubgroup) (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) (fr : Frame (.flip F τ) K) (z) : Data fr z := by
  intro S χ g _ _ g1 g2
  have g3 : χ (g * g) ≠ 1 := fun e => g2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rwa [sq, ← map_mul]⟩)
  replace g2 : χ g ≠ 1 := fun e => g2 (e ▸ .one)
  have ht := Typ.good_flip F ind
  have hP := isLevel_pPlaces K.toSubgroup
  let 𝒜 : Set (𝔾 p) := Subtype.val '' {x : K.toSubgroup | χ x ≠ 1}
  have op : IsOpen 𝒜 := K.isOpen.isOpenMap_subtype_val _ (isOpen_ne_fun χ.continuous continuous_const)
  have rich : Aux.Rich K 𝒜 := .of_mul fun x hx => by
    lift x to K.toSubgroup using hx.1
    have m : g.1 ∈ K.toSubgroup ⊓ epsKer p := ⟨g.2, g1⟩
    by_cases c : χ (x * g) = 1
    exacts [⟨g * g, mul_mem m m, ⟨_, g3, rfl⟩, x * (g * g), show χ _ ≠ 1 by rwa [← mul_assoc, map_mul, c, one_mul], rfl⟩, ⟨g, m, ⟨g, g2, rfl⟩, _, c, rfl⟩]
  have avoid : ∀ {Q}, Aux.IsAux K (pPlaces p) 𝒜 Q → ∀ w ∈ Q, ¬ TrivOn (up χ) w.D := fun h w hw tr => by
    obtain ⟨q, -, ⟨a, ha, rfl⟩, ov, -, -, m⟩ := h.frob w hw
    obtain ⟨x, ne, e⟩ := m op
    have := tr (⟨a, ha⟩ * x * ⟨a, ha⟩⁻¹) (Place.mem_D_smul.2 (by simpa [mul_assoc, e] using ov.isFrob.mem_D))
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at this
    exact ne (Units.ext (emb.injective ((congrArg Units.val this).trans (map_one emb).symm)))
  obtain ⟨E, _, u, _, ⟨Q, hQ, rfl⟩, zeta⟩ := fr.exists_zeta rich (star := false) ⟨hB, F, τ, hF, ind, rfl⟩ hK fixed mu z
  obtain ⟨fr'⟩ := exists_frame (K := K) ht.bar hK
  obtain ⟨E', _, u', T₀', -, zeta'⟩ := fr'.exists_zeta rich (star := true) ⟨hB, F, τ, hF, ind, rfl⟩ hK fixed mu z
  obtain ⟨Q', hQ', deep, onto⟩ := Aux.exists_onto_rat B.odd (defect_off ht hK hP (etale_nonempty ind hP).some_mem).complex hP op ⟨g, ⟨g, g2, rfl⟩, g.2, g1⟩
  obtain ⟨W, _, _, _, _, _, _, _, hW, surj⟩ := exists_coef_wi' (E ⊔ E')
  replace zeta := zeta W fun c => hW fun m => ⟨c m, Zeta.Flip.Join.completedUnramifiedIntegers_mono le_sup_left (c m).2⟩
  replace zeta' := zeta' W fun c => hW fun m => ⟨c m, Zeta.Flip.Join.completedUnramifiedIntegers_mono le_sup_right (c m).2⟩
  obtain ⟨f, f0, deg⟩ := mixed_deg ind
  have : NeZero f := ⟨f0⟩
  have std := Typ.isStd_flip hF τ
  have mk : ∀ {t : Typ B} {fr : Frame t K} {u T₀}, t.Good → t.IsStd → t.Over K → (∀ g, B.inducedPlace g ∈ t.mixed → ∀ s, B.loc g s ∈ t.k ↔ P.Over f s 0) →
      fr.HasZeta z W u T₀ → Imports W fr z u T₀ := fun ht std hK deg zeta =>
    ⟨B.odd, ht, hK, fixed, mu, Zeta.hasCochains hB ht std, (Zeta.hasCochains hB ht std).valUniform (Zeta.heckeUniform hB ht std) ht, zeta,
      CanSpread.spreads _ ⟨P101, P92, F.seven_le, ht, hK, mu, deg⟩ (inside _ 𝒞 surj)⟩
  exact ⟨W, _, ‹_›, _, _, ‹_›, ‹_›, ‹_›, fr', u, u', _, T₀', mk ht std hK deg ⟨zeta.unit, zeta.level.union hQ'.primeSet,
      fun w h => h.1.elim (fun a => zeta.deep w ⟨a, h.2⟩) (deep w), fun a b l => (zeta.ex a b l).imp fun _ h => ⟨h.1, fun T a k => h.2 T a (Set.subset_union_left.trans k)⟩⟩,
    mk ht.bar (std.bar hB ht) hK (fun g h => deg g ⟨by simpa [Typ.bar, Typ.conn] using h.2, h.1⟩) zeta', ⟨Q', Set.subset_union_right, onto⟩,
    fun w h => h.1.elim (fun a => avoid hQ w (a.resolve_left h.2)) (avoid hQ' w)⟩

end ArtinSoluble.C.Crit
