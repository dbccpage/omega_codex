import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields.GrunwaldWang₂
open ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def dvdSub {t : 𝔾 p → ℤ_[p]} (h : ∀ g x, t (g * x) = t g + eps p g * t x) (c : ℤ_[p]) : Subgroup (𝔾 p) :=
  have one : t 1 = 0 := by simpa using h 1 1
  { carrier := {g | c ∣ t g}
    mul_mem' := fun {a b} ha hb => show c ∣ _ from h a b ▸ dvd_add ha (Dvd.dvd.mul_left hb _)
    one_mem' := show c ∣ _ from one ▸ dvd_zero c
    inv_mem' := fun {a} ha => (dvd_add_left (Dvd.dvd.mul_left ha (eps p a⁻¹).val)).1 (by rw [← h, inv_mul_cancel, one]; exact dvd_zero c) }

theorem isOpen_dvd {c : ℤ_[p]} (h : c ≠ 0) : IsOpen {a | c ∣ a} := by
  rw [PadicInt.unitCoeff_spec h]; simpa only [Units.mul_left_dvd] using Cheb.isOpen_dvd _

theorem cyclic {G : Type} [Group G] {A H : Subgroup G} {t ε : G → ℤ_[p]} (mul : ∀ g x, t (g * x) = t g + ε g * t x) {τ} (hτ : τ ∈ A) (ne : t τ ≠ 0)
    (dv : ∀ g : A, t τ ∣ t g) (mu : ∀ g ∈ A, (p : ℤ_[p]) ∣ ε g - 1) (hH : ∀ g, g ∈ H ↔ t τ * p ∣ t g) :
    (∀ g ∈ A, ∀ x ∈ A ⊓ H, g * x * g⁻¹ ∈ A ⊓ H) ∧ (A ⊓ H).relIndex A = p ∧ τ ∉ A ⊓ H := by
  choose u hu using dv
  obtain ⟨r, hr⟩ : ∃ r : ℤ_[p] →+* ZMod p, ∀ a, r a = 0 ↔ ↑p ∣ a :=
    ⟨PadicInt.toZMod, fun a => by rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]⟩
  obtain ⟨f, hf⟩ : ∃ f : A →* Multiplicative (ZMod p), ∀ g, f g = .ofAdd (r (u g)) := by
    refine ⟨.mk' (fun g => .ofAdd (r (u g))) fun a b => ?_, fun _ => rfl⟩
    obtain ⟨c, e⟩ := mu a a.2
    have : u (a * b) = u a + ε a * u b := mul_left_cancel₀ ne (by rw [← hu, Subgroup.coe_mul, mul, hu a, hu b]; ring)
    simp [this, eq_add_of_sub_eq e]
  have ker (g : A) : g.1 ∈ A ⊓ H ↔ f g = 1 := by
    rw [Subgroup.mem_inf, and_iff_right g.2, hH, hu g, mul_dvd_mul_iff_left ne, hf, ofAdd_eq_one, hr]
  lift τ to A using hτ
  have one : f τ = .ofAdd 1 := by rw [hf, (mul_eq_left₀ ne).1 (hu τ).symm, map_one]
  refine ⟨fun g hg x hx => (ker (⟨g, hg⟩ * ⟨x, hx.1⟩ * ⟨g, hg⟩⁻¹)).2 (f.normal_ker.conj_mem _ ((ker ⟨x, hx.1⟩).1 hx) _), ?_, by rw [ker, one]; simp⟩
  rw [Subgroup.relIndex, show (A ⊓ H).subgroupOf A = f.ker from Subgroup.ext ker, Subgroup.index_ker,
    f.range_eq_top_of_surjective fun a => ⟨τ ^ a.toAdd.val, by rw [map_pow, one, ← ofAdd_nsmul]; simp⟩]
  simp

theorem exists_fixed {w : Place p} (fw : w.IsFixed) {H : Subgroup (𝔾 p)} (o : IsOpen (H : Set (𝔾 p))) :
    ∃ B : LimitField p, IsFixedField B.toSubgroup ∧ w.D ⊓ B.toSubgroup ≤ H := by
  obtain ⟨v, -, -, bij, -⟩ := fw.exists_qPlace
  have c : IsCompact (toAbsoluteGalois p '' ((w.D : Set (𝔾 p)) \ H)) := (w.isClosed_D.sdiff o).isCompact.image (map_continuous _)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one c.isClosed.isOpen_compl
    (by rintro ⟨x, h, e⟩; apply h.2; rw [bij.injOn h.1 w.D.one_mem (e.trans (map_one (toAbsoluteGalois p)).symm)]; exact H.one_mem)
  refine ⟨Cheb.fixed p N.toSubgroup N.isOpen, fun g h => by rw [OpenSubgroup.mem_toSubgroup, Cheb.mem_fixed, h]; exact one_mem _, fun x h => by_contra fun n => ?_⟩
  exact hN (Cheb.mem_fixed.1 h.2) ⟨x, ⟨h.1, n⟩, rfl⟩

theorem exists_local (F : LimitField p) {w : Place p} (fw : w.IsFixed) (hw : w ∉ pPlaces p)
    (mu : ∀ g ∈ w.D ⊓ F.toSubgroup, (p : ℤ_[p]) ∣ eps p g - 1) :
    ∃ Y : Subgroup (𝔾 p), IsGaloisExt (w.D ⊓ F.toSubgroup) Y ∧ Y.relIndex (w.D ⊓ F.toSubgroup) = p ∧
      (∃ B : LimitField p, IsFixedField B.toSubgroup ∧ w.D ⊓ B.toSubgroup ≤ Y) ∧ ¬ w.I ⊓ F.toSubgroup ≤ Y := by
  obtain ⟨τ, hτ⟩ := Cheb.exists_isTau F w
  obtain ⟨φ, hφ⟩ := w.exists_isFrob F
  have q : (eps p φ : ℤ_[p]) - 1 ≠ 0 := fun e => ((hφ.isDeep_iff hw).2 (Units.ext (sub_eq_zero.1 e))).1 fw
  obtain ⟨t, ct, mul, tφ, tI⟩ : ∃ t : 𝔾 p → ℤ_[p], Continuous t ∧ (∀ g x, t (g * x) = t g + eps p g * t x) ∧ t φ = 0 ∧
      ∀ g ∈ w.I, t g = (eps p φ - 1) * w.tame g :=
    ⟨fun g => (eps p φ - 1) * w.tame g - w.tame φ * (eps p g - 1),
      (continuous_const.mul w.continuous_tame).sub (continuous_const.mul ((Units.continuous_val.comp (eps p).continuous).sub continuous_const)),
      fun g x => by simp only [w.tame_mul, map_mul, Units.val_mul]; ring, by ring, fun g h => by simp [Cheb.eps_I hw h]⟩
  have ne : t τ ≠ 0 := tI τ hτ.1.1 ▸ mul_ne_zero q (hτ.tame_ne_zero hw)
  have op {c} (h : c ≠ 0) : IsOpen (dvdSub mul c : Set (𝔾 p)) := (isOpen_dvd h).preimage ct
  have dv (g : ↥(w.D ⊓ F.toSubgroup)) : t τ ∣ t g := hφ.D_le (Subgroup.isClosed_of_isOpen _ (op ne))
    (fun x h => show t τ ∣ t x by rw [tI τ hτ.1.1, tI x h.1]; exact mul_dvd_mul_left _ (hτ.2 x h)) (show t τ ∣ t φ by simp [tφ]) g.2
  obtain ⟨a, b, c⟩ := cyclic (H := dvdSub mul (t τ * p)) mul (A := w.D ⊓ F.toSubgroup) ⟨w.I_le_D hτ.1.1, hτ.1.2⟩ ne dv mu fun _ => .rfl
  obtain ⟨B, fB, le⟩ := exists_fixed fw (H := F.toSubgroup ⊓ dvdSub mul (t τ * p)) (F.isOpen.inter (op (mul_ne_zero ne (NeZero.ne (p : ℤ_[p])))))
  exact ⟨_, ⟨inf_le_left, a⟩, b, ⟨B, fB, fun x h => ⟨⟨h.1, (le h).1⟩, (le h).2⟩⟩, fun h => c (h hτ.1)⟩

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields.GrunwaldWang₂
