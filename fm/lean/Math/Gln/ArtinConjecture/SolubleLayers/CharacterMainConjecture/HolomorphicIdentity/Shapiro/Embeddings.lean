import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.DegreesDigitsReciprocityWeil
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {F : Z.Flip B} {τ g κ : GQ} {b : Bool}

open L.Blk in
theorem exists_frob : ∃ φ : Γ p, ∀ W : Subgroup (Γ p), IsOpen (W : Set (Γ p)) → (∀ s, L.HasDeg s 0 → s ∈ W) → ∀ s, ∃ n : ℤ, (φ ^ n)⁻¹ * s ∈ W := by
  obtain ⟨φ, h⟩ := WeilDegreesDigits.exists_deg (⊥ : L.PField p)
  refine ⟨gal φ.1, fun W o i s => ?_⟩
  obtain ⟨x, ⟨_, a⟩, m⟩ := (L.ClassFieldTheory₃.dense (⊥ : L.PField p)).exists_mem_open
    (o.preimage (continuous_subtype_val.inv.mul (continuous_const (y := s)))) ⟨⟨s, by simp⟩, by simp⟩
  obtain ⟨w, rfl⟩ := WeilDegreesDigits.exists_weil a
  exact ⟨deg w.1, by simpa [mul_assoc] using W.mul_mem (i _ ((WeilDegreesDigits.hasDeg_iff _ 0).2 ((WeilDegreesDigits.weil_iff _ 0).1
    ⟨(φ.1 ^ deg w.1)⁻¹ * w.1, rfl, by simp [h]⟩))) (show (gal w.1)⁻¹ * s ∈ W from m)⟩

theorem mem_unr {U : Subgroup (Γ p)} (o : IsOpen (U : Set (Γ p))) (i : ∀ s, PadicHodge.Deg s 0 0 → s ∈ U) : 0 < U.index ∧ ∀ s, s ∈ U ↔ P.Over U.index s 0 := by
  have := U.quotient_finite_of_isOpen o
  have n : NeZero U.index := ⟨U.index_ne_zero_of_finite⟩
  have i : ∀ s, L.HasDeg s 0 → s ∈ U := fun s h => i s (by simpa [PadicHodge.Deg, L.HasDeg] using h)
  obtain ⟨φ, gen⟩ := exists_frob (p := p)
  obtain ⟨d, sur, hd⟩ := P.exists_overHom (p := p) (f := U.index)
  have per := (Nat.card_congr (MulAction.orbitZPowersEquiv φ ((1 : Γ p) : Γ p ⧸ U))).trans (Nat.card_zmod _)
  replace per : U.index = Function.minimalPeriod (φ • ·) ((1 : Γ p) : Γ p ⧸ U) := by
    refine Eq.trans ?_ per
    refine (Nat.card_congr (Equiv.subtypeUnivEquiv ?_)).symm
    rintro ⟨s⟩
    obtain ⟨n, h⟩ := gen U o i s
    exact ⟨⟨φ ^ n, n, rfl⟩, (QuotientGroup.eq (a := φ ^ n * 1) (b := s)).2 (by rwa [mul_one])⟩
  have le : U ≤ d.ker := fun s m => (hd s 0).1 fun x e => by
    obtain ⟨k, a, b⟩ := gen (U ⊓ MulAction.stabilizer _ x) (o.inter (stabilizer_isOpen_of_isIntegral x))
      (fun s h => ⟨i s h, by simpa using (L.Blk.WeilDegreesDigits.hasDeg_iff s 0).1 h x ⟨_, n.pos, e⟩⟩) s
    obtain ⟨j, hj⟩ : (U.index : ℤ) ∣ k := by
      rw [per, ← MulAction.zpow_smul_eq_iff_minimalPeriod_dvd]; simpa [QuotientGroup.eq] using (U.mul_mem_cancel_right m).1 a
    exact ((φ ^ k).symm_apply_eq.1 b).trans ((hd _ 0).2 (Multiplicative.toAdd.injective (by simp [hj])) x e)
  have := Subgroup.relIndex_mul_index le
  rw [Subgroup.index_ker, d.range_eq_top.2 sur] at this
  exact ⟨n.pos, fun s => (SetLike.ext_iff.1 (le.antisymm (by simpa [n.1] using this)) s).trans (hd s 0).symm⟩

variable (F τ) in
abbrev em (b : Bool) : Set GQ := F.embeddingsOver₂ (bif b then τ else Qb.conj * τ)

theorem mul_mem_embeddings_iff_mem_k (h : g ∈ F.embeddingsOver₂ τ) : g * κ ∈ F.embeddingsOver₂ τ ↔ κ ∈ F.k := F.k.toSubgroup.mul_mem_cancel_left (y := κ) h
theorem mul_mem_embeddings_iff_of_mem_k (h : κ ∈ F.k) : g * κ ∈ F.embeddingsOver₂ τ ↔ g ∈ F.embeddingsOver₂ τ := F.k.toSubgroup.mul_mem_cancel_right (y := τ⁻¹ * g) h

theorem mem_embeddings_conj_mul_iff : g ∈ F.embeddingsOver₂ (Qb.conj * τ) ↔ g * Qb.conj ∈ F.embeddingsOver₂ τ := by
  rw [← mul_mem_embeddings_iff_of_mem_k (g := g * Qb.conj) (F.cm g⁻¹)]
  simp [Z.Flip.embeddingsOver₂, mul_assoc, inv_mul_eq_iff_eq_mul.2 (Zeta.conj_conj g).symm]

theorem mul_loc (s) : g * B.loc g s = B.loc 1 s * g := by
  have := B.loc_mul_left (g := 1) (h := g) (s := s); rw [one_mul] at this; simp [this, mul_assoc]

theorem mem_places {X : Set GQ} : B.inducedPlace g ∈ Z.placesOf B.ι X ↔ ∃ s, B.loc 1 s * g ∈ X := by
  simp [B.placesOf_eq, B.inducedPlace_eq_iff, mul_loc]

theorem loc_E (s) : B.loc 1 s * g ∈ B.E ↔ g ∈ B.E :=
  B.E.toSubgroup.mul_mem_cancel_left (B.split _ (B.char_inducedPlace 1) ((B.mem_D_inducedPlace 1).2 ⟨s, rfl⟩))

theorem mem_P : B.inducedPlace g ∈ B.P false ↔ g ∈ B.E := by simp [Z.Base.P, mem_places, Z.Base.type, loc_E]

variable (F) in
theorem induces₀ : F.Induces F.τ₀ := ⟨1, one_mem _, by simpa using F.v_mem⟩

variable (ind : F.Induces τ)
include ind

theorem exists_v : ∃ g, B.inducedPlace g = F.v ∧ F.embeddingsOver₂ τ = F.embeddingsOver₂ g := by
  obtain ⟨κ, m, h⟩ := ind
  rw [B.placesOf_eq, Set.image_singleton, Set.mem_singleton_iff] at h
  exact ⟨τ * κ, by simp [B.inducedPlace_mul, ← h], Set.ext fun g => (F.k.toSubgroup.mul_mem_cancel_left (y := τ⁻¹ * g) (F.k.inv_mem m)).symm⟩

theorem near_iff : (∃ s, B.loc 1 s * g ∈ F.embeddingsOver₂ τ) ↔ ∃ κ ∈ F.k, κ⁻¹ • F.v = B.inducedPlace g := by
  obtain ⟨x, a, e⟩ := exists_v ind
  rw [← mem_places, e, B.placesOf_eq, Set.mem_image, (mul_left_surjective x).exists]; simp [Z.Flip.embeddingsOver₂, B.inducedPlace_mul, a]

theorem em_E (h : g ∈ em F τ b) : g ∈ B.E ↔ b := by
  have : ∀ g ∈ F.embeddingsOver₂ τ, g ∈ B.E := fun g h => by
    obtain ⟨s, m⟩ := (near_iff (induces₀ F)).2 ((near_iff ind).1 (mem_places.1 ((B.placesOf_eq _).ge ⟨g, h, rfl⟩)))
    simpa [loc_E] using mul_mem F.τ₀_mem (F.le_E m)
  cases b
  · exact iff_of_false (fun m => B.imaginary ((mul_mem_cancel_left m).1 (this _ (mem_embeddings_conj_mul_iff.1 h)))) nofun
  · simp [this g h]

theorem em_over : 0 < Z.resDeg F.k F.v ∧ (∃ s : Γ p, ¬ P.Over (Z.resDeg F.k F.v) s 0) ∧
    ∀ {b g}, g ∈ em F τ b → ∀ s, B.loc 1 s * g ∈ em F τ b ↔ P.Over (Z.resDeg F.k F.v) s 0 := by
  obtain ⟨x, a, e⟩ := exists_v ind
  have u := F.unr _ (B.char_inducedPlace x)
  have h := mem_unr (U := F.k.toSubgroup.comap (B.locHom x).toMonoidHom) (F.k.isOpen.preimage (B.locHom x).continuous)
    fun s h => u ((B.loc_mem_I (g := x) (s := s)).2 h)
  rw [show (F.k.toSubgroup.comap (B.locHom x).toMonoidHom).index = Z.resDeg F.k F.v by
    rw [Subgroup.index_comap, ← a, Z.resDeg, sup_of_le_left (le_inf (QPlace.I_le_D _) u), Subgroup.inf_relIndex_left]
    exact congrArg _ (Subgroup.ext fun _ => (B.mem_D_inducedPlace x).symm)] at h
  refine ⟨h.1, not_forall.1 fun n => F.deg fun y m => ((B.mem_D_inducedPlace x).1 (show y ∈ _ by rwa [a])).elim fun s e => e ▸ (h.2 s).2 (n s), ?_⟩
  have : ∀ g ∈ F.embeddingsOver₂ τ, ∀ s, B.loc 1 s * g ∈ F.embeddingsOver₂ τ ↔ P.Over (Z.resDeg F.k F.v) s 0 := e ▸ fun g m s => by
    rw [← mul_inv_cancel_left x g, ← mul_assoc, mul_mem_embeddings_iff_of_mem_k m, ← mul_loc, mul_mem_embeddings_iff_mem_k (by simp [Z.Flip.embeddingsOver₂])]; exact h.2 s
  rintro (_ | _) g m s
  exacts [mem_embeddings_conj_mul_iff.trans (this _ (mem_embeddings_conj_mul_iff.1 m) s), this g m s]

theorem loc_mem (h : g ∈ em F τ b) (s) : B.loc g s ∈ F.k ↔ P.Over (Z.resDeg F.k F.v) s 0 := by
  rw [← (em_over ind).2.2 h, ← mul_loc, mul_mem_embeddings_iff_mem_k h]

theorem mem_type (h : g ∈ B.E ↔ b) : g ∈ F.type τ ↔ (g ∈ em F τ b ↔ b = false) := by
  have := em_E (g := g) (b := false) ind
  cases b <;> simp_all [Z.Flip.type, Z.Base.type, em]

theorem mem_conn : B.inducedPlace g ∈ (Typ.flip F τ).conn ↔ g ∈ B.E ∨ ∃ s, B.loc 1 s * g ∈ em F τ false := by
  by_cases h : g ∈ B.E
  · refine iff_of_true ?_ (.inl h)
    by_cases m : g ∈ em F τ true
    · obtain ⟨-, ⟨s, n⟩, k⟩ := em_over ind
      exact mem_places.2 ⟨s, (mem_type (b := true) ind (by simp [loc_E, h])).2 (by simp [k m, n])⟩
    · exact (B.placesOf_eq _).ge ⟨g, (mem_type (b := true) ind (by simp [h])).2 (by simp [m]), rfl⟩
  · rw [or_iff_right h]
    exact mem_places.trans (exists_congr fun s => (mem_type (b := false) ind (by simp [loc_E, h])).trans (by simp))

theorem conn_eq : (Typ.flip F τ).conn = B.P false ∪ F.mixed := by
  ext v
  obtain ⟨g, rfl⟩ | n := _root_.em (∃ g, B.inducedPlace g = v); swap
  · simp [Typ.conn, Z.Base.P, Z.Flip.mixed, B.placesOf_eq, not_exists.1 n]
  have : (∃ s, B.loc 1 s * g ∈ F.embeddingsOver₂ F.τ₀) → g ∈ B.E := fun ⟨s, h⟩ => (loc_E s).1 ((em_E (b := true) (induces₀ F) h).2 rfl)
  simp only [mem_conn ind, Set.mem_union, mem_P, Z.Flip.mixed, mem_places, exists_or, em, cond_false, mem_embeddings_conj_mul_iff, mul_assoc]
  rw [← or_assoc, or_iff_left_of_imp this, near_iff ind, near_iff (induces₀ F)]

end ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂
