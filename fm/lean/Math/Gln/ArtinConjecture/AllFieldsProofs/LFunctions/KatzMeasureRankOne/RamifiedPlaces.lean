import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TwistParameter
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.KatzNormRamifiedPlaces
open ArtinSoluble ArtinSoluble.Z Polynomial Filter Pointwise

variable {p : ℕ} [Fact p.Prime]

theorem rank_twist {ι : ℂ →+* ℂ_[p]} {π π' : Form} {ψ : GQ → ℂ_[p]} (h : π.N = 1)
    (t : π.IsTwist ι ψ π') : π'.N = 1 := by
  obtain ⟨α, g, a⟩ := t.alg
  have eK : ∀ {K L : IntermediateField ℚ Qb}, K.fixingSubgroup = L.fixingSubgroup → K = L := fun {K L} e => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, e, InfiniteGalois.fixedField_fixingSubgroup]
  have ef := eK t.field
  have eg := eK g
  obtain ⟨η, k, hk⟩ := α.exists_isHecke a.rank
  have av := hk.isPadicAvatar_iff.1 a
  obtain ⟨P, hP⟩ := π.exists_isCusp
  obtain ⟨Q, hQ⟩ := π'.exists_isCusp
  obtain ⟨K', f', x', o', s', w', i'⟩ := π'
  obtain ⟨K₁, f₁, x₁, o₁, s₁, w₁, i₁⟩ := α
  dsimp only at ef eg η av
  subst ef eg
  exact (Form.IsTwist.cusp hP av t hQ).1.symm.trans h

theorem norm_char {π : Form} {S : Set QPlace} {χ : GQ → ℂ_[p]} (h : IsChar π.G S χ) {g : GQ} (hg : g ∈ π.G) :
    ‖χ g‖ = 1 := by
  have o : IsOpen (π.G : Set GQ) := π.isOpen
  have c : IsCompact (π.G : Set GQ) := (π.G.isClosed_of_isOpen o).isCompact
  obtain ⟨C, hC⟩ := c.exists_bound_of_continuousOn h.cont
  have le : ∀ {x}, x ∈ π.G → ‖χ x‖ ≤ 1 := fun {x} hx => by
    by_contra l
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (not_le.1 l)
    have := hC _ (pow_mem hx n)
    rw [PartialLFunctionIdentity.char_pow h hx n, norm_pow] at this
    linarith
  refine le_antisymm (le hg) ?_
  have e : ‖χ g‖ * ‖χ g⁻¹‖ = 1 := by
    rw [← norm_mul, ← h.mul g hg g⁻¹ (inv_mem hg), mul_inv_cancel, h.one, norm_one]
  calc 1 = ‖χ g‖ * ‖χ g⁻¹‖ := e.symm
    _ ≤ ‖χ g‖ * 1 := mul_le_mul_of_nonneg_left (le (inv_mem hg)) (norm_nonneg _)
    _ = ‖χ g‖ := mul_one _

def Ram (G : Subgroup GQ) (χ : GQ → ℂ_[p]) : Set QPlace := {w | ∃ i ∈ G, i ∈ w.I ∧ χ i ≠ 1}

theorem isFinPl_ram {ι : ℂ →+* ℂ_[p]} {π : Form} {χ : GQ → ℂ_[p]} (h : π.IsPadicAvatar ι χ) :
    IsFinitePlaceSet π.G (Ram π.G χ) := by
  refine ⟨fun g hg v ⟨i, hi, iv, ne⟩ => ⟨g * i * g⁻¹, mul_mem (mul_mem hg hi) (inv_mem hg), ?_, ?_⟩, ?_⟩
  · rw [QPlace.mem_I_smul]; simpa [mul_assoc] using iv
  · have e : χ g * χ g⁻¹ = 1 := by rw [← h.char.mul g hg g⁻¹ (inv_mem hg), mul_inv_cancel, h.char.one]
    rwa [h.char.mul _ (mul_mem hg hi) _ (inv_mem hg), h.char.mul _ hg _ hi, mul_right_comm, e, one_mul]
  · obtain ⟨n, hn⟩ := PartialLFunctionIdentity.ae_iff.1 (PartialLFunctionIdentity.ae_unr h)
    refine (Set.finite_Iio n).subset ?_
    rintro _ ⟨v, ⟨i, hi, iv, ne⟩, rfl⟩
    exact not_le.1 fun le => ne (hn v le i hi iv)

theorem isFinPl_union {G : Subgroup GQ} {S T : Set QPlace} (a : IsFinitePlaceSet G S) (b : IsFinitePlaceSet G T) : IsFinitePlaceSet G (S ∪ T) :=
  ⟨fun g hg v hv => hv.imp (a.stable g hg v) (b.stable g hg v), by rw [Set.image_union]; exact a.finite.union b.finite⟩

theorem isFinPl_primeOf (G : Subgroup GQ) (v : QPlace) : IsFinitePlaceSet G (primeOf G v) :=
  ⟨fun g hg w ⟨a, ha, e⟩ => ⟨g * a, mul_mem hg ha, by rw [mul_smul, e]⟩,
    (Set.finite_singleton v.char).subset (by rintro _ ⟨w, ⟨a, -, rfl⟩, rfl⟩; simp)⟩

theorem isModulus_union {B : Base p} {G : Subgroup GQ} {S U : Set QPlace} (m : B.IsModulus false G S (B.P false))
    (f : IsFinitePlaceSet G U) : B.IsModulus false G (S ∪ U) (B.P false) :=
  ⟨isFinPl_union m.finS f, m.finT, m.P_sub, m.sub.trans Set.subset_union_left,
    m.ConjugatePlaces_subset.trans (Set.sdiff_subset_sdiff_left Set.subset_union_left)⟩

theorem char_ne_p {B : Base p} {G : Subgroup GQ} {S : Set QPlace} (m : B.IsModulus false G S (B.P false)) {v : QPlace}
    (hv : v ∉ S) : v.char ≠ p := fun e => by
  obtain ⟨g, rfl⟩ := B.exists_inducedPlace e
  by_cases h : g ∈ B.E
  · exact hv (m.sub (by rw [Base.P, Base.placesOf_eq]; exact ⟨g, by simpa [Base.type] using h, rfl⟩))
  · exact hv (m.ConjugatePlaces_subset (by rw [Base.P, Base.placesOf_eq]; exact ⟨g, by simpa [Base.type] using h, rfl⟩)).1

theorem isFn_mono {G : Subgroup GQ} {S T : Set QPlace} {f : GQ → ℂ_[p]} (h : IsFn G S f) (le : S ⊆ T) : IsFn G T f :=
  ⟨h.cont, h.comm, fun v hv => h.unr v fun m => hv (le m)⟩

theorem isFn_shift {G : Subgroup GQ} {S : Set QPlace} {f : GQ → ℂ_[p]} (h : IsFn G S f) {a : GQ} (ha : a ∈ G) :
    IsFn G S fun g => f (a * g) :=
  ⟨h.cont.comp (continuous_const.mul continuous_id).continuousOn fun g hg => mul_mem ha hg,
    fun g hg x hx y hy => by
      show f (a * (g * (x * y))) = f (a * (g * (y * x)))
      rw [← mul_assoc a g, ← mul_assoc a g]; exact h.comm _ (mul_mem ha hg) x hx y hy,
    fun v hv g hg i hi iv => by
      show f (a * (g * i)) = f (a * g)
      rw [← mul_assoc]; exact h.unr v hv _ (mul_mem ha hg) i hi iv⟩

theorem isFn_mul {G : Subgroup GQ} {S : Set QPlace} {χ f : GQ → ℂ_[p]} (c : IsChar G Set.univ χ) (h : IsFn G S f) :
    IsFn G (S ∪ Ram G χ) (χ * f) := by
  refine ⟨c.cont.mul h.cont, fun g hg a ha b hb => ?_, fun v hv g hg i hi iv => ?_⟩
  · simp only [Pi.mul_apply, h.comm g hg a ha b hb, c.mul g hg _ (mul_mem ha hb), c.mul g hg _ (mul_mem hb ha),
      c.mul a ha b hb, c.mul b hb a ha, mul_comm (χ a)]
  · have e : χ i = 1 := by_contra fun ne => hv (Or.inr ⟨i, hi, iv, ne⟩)
    simp only [Pi.mul_apply, h.unr v (fun m => hv (Or.inl m)) g hg i hi iv, c.mul g hg i hi, e, mul_one]

theorem isFn_smul {G : Subgroup GQ} {S : Set QPlace} {f : GQ → ℂ_[p]} (h : IsFn G S f) (c : ℂ_[p]) : IsFn G S (c • f) :=
  ⟨h.cont.const_smul c, fun g hg a ha b hb => by simp only [Pi.smul_apply, h.comm g hg a ha b hb],
    fun v hv g hg i hi iv => by simp only [Pi.smul_apply, h.unr v hv g hg i hi iv]⟩

theorem katz_congr {B : Base p} {π : Form} {S : Set QPlace} {θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    (k : B.IsKatz false π S (B.P false) θ) {f f' : GQ → ℂ_[p]} (hf : IsFn π.G S f) (hf' : IsFn π.G S f')
    (e : ∀ g ∈ π.G, f g = f' g) : θ f = θ f' := by
  have hd : IsFn π.G S (f - f') :=
    ⟨hf.cont.sub hf'.cont, fun g hg a ha b hb => by simp only [Pi.sub_apply, hf.comm g hg a ha b hb, hf'.comm g hg a ha b hb],
      fun v hv g hg i hi iv => by simp only [Pi.sub_apply, hf.unr v hv g hg i hi iv, hf'.unr v hv g hg i hi iv]⟩
  have := k.bound _ hd 0 fun g hg => by simp [e g hg]
  rw [norm_le_zero_iff, map_sub] at this
  exact sub_eq_zero.1 this

theorem isBracket_iff {π : Form} {S S' T : Set QPlace} (le : S ⊆ S')
    (h : ∀ v ∈ S', v ∉ S → π.euler (π.pl v) = 1) (F : ℂ → ℂ) : π.IsBracket S' T F ↔ π.IsBracket S T F := by
  let u (s : ℂ) (w : RamanujanSelberg.Pl π.K) : ℂ := ((π.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)))⁻¹
  have key : ∀ (s L : ℂ), HasProd (fun w : {w // w ∉ π.pl '' S'} => u s w.1) L ↔
      HasProd (fun w : {w // w ∉ π.pl '' S} => u s w.1) L := fun s L => by
    refine (hasProd_subtype_iff_mulIndicator (s := {w | w ∉ π.pl '' S'}) (f := u s) (a := L)).trans (Iff.trans ?_
      (hasProd_subtype_iff_mulIndicator (s := {w | w ∉ π.pl '' S}) (f := u s) (a := L)).symm)
    suffices e : Set.mulIndicator {w | w ∉ π.pl '' S'} (u s) = Set.mulIndicator {w | w ∉ π.pl '' S} (u s) from
      iff_of_eq (congrArg (HasProd · L) e)
    funext w
    by_cases a : w ∈ π.pl '' S'
    · by_cases b : w ∈ π.pl '' S
      · rw [Set.mulIndicator_of_notMem (by simpa using a), Set.mulIndicator_of_notMem (by simpa using b)]
      · obtain ⟨v, hv, rfl⟩ := a
        have e := h v hv fun m => b ⟨v, m, rfl⟩
        rw [Set.mulIndicator_of_notMem (by simpa using ⟨v, hv, rfl⟩), Set.mulIndicator_of_mem (by simpa using b)]
        simp [u, e]
    · have b : w ∉ π.pl '' S := fun m => a (Set.image_mono le m)
      rw [Set.mulIndicator_of_mem (by simpa using a), Set.mulIndicator_of_mem (by simpa using b)]
  exact and_congr_right fun _ => exists_congr fun c => forall_congr' fun s => imp_congr_right fun _ =>
    exists_congr fun L => and_congr_left' (key s L)

end ArtinAllFieldsLemmas.KatzNormRamifiedPlaces
