import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.TypesAndFrames
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.Period
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardTypes
namespace ArtinSoluble.L.CharacterCase
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔈 : Loc.Curve p} {k : Type} [Field k] [NumberField k] {Q : Op.Quad p k 𝔈} {t : Bool} {Ω : ℂ_[p]}

theorem exists_incl (hk : ∃ x : k, x ^ 2 = -(B.d₀ : k)) {F : IntermediateField ℚ Qb} (m : B.root ∈ F) :
    ∃ i : k →+* F, ∀ g, g ∈ half B t ↔ (Z.K.embOf F g).comp i = Q.emb t := by
  have sq : Qb.toC B.root ^ 2 = -B.d₀ := by rw [← map_pow, B.root_sq]; simp
  have r0 : Qb.toC B.root ≠ 0 := fun e => B.im_root.ne' (by rw [e]; rfl)
  obtain ⟨x, e⟩ : ∃ x, Q.σ x = Qb.toC B.root := by
    obtain ⟨x, e⟩ := hk
    obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.1 (show Q.σ x ^ 2 = Qb.toC B.root ^ 2 by rw [sq, ← map_pow, e]; simp)
    exacts [⟨x, e⟩, ⟨-x, by simp [e]⟩]
  have odd : starRingEnd ℂ (Qb.toC B.root) = -Qb.toC B.root :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, sq]; simp)).resolve_left (mt Complex.conj_eq_iff_im.1 B.im_root.ne')
  let a : F →+* ℂ := Qb.toC.comp (algebraMap F Qb)
  have mem (y : k) : Q.σ y ∈ a.fieldRange := by
    rw [show Q.σ y = (Algebra.trace ℚ k y + Algebra.trace ℚ k (y * x) / Qb.toC B.root) / 2 by
      simp only [← Op.EllipticFunctions.EllipticPeriod.emb_trace Q true, Op.Quad.emb, map_mul, e, odd]; field_simp; ring]
    exact div_mem (add_mem (SubfieldClass.ratCast_mem _ _) (div_mem (SubfieldClass.ratCast_mem _ _) ⟨⟨_, m⟩, rfl⟩)) (ofNat_mem _ _)
  obtain ⟨i, hi⟩ : ∃ i : k →+* F, (i x).1 = B.root := ⟨a.rangeRestrictFieldEquiv.symm.toRingHom.comp (Q.σ.codRestrict _ mem),
    Qb.toC.injective ((a.rangeRestrictFieldEquiv_apply_symm_apply _).trans e)⟩
  refine ⟨i, fun g => ?_⟩
  obtain ⟨s, hs⟩ := (Op.EllipticFunctions.EllipticPeriod.emb_bijective Q).2 ((Z.K.embOf F g).comp i)
  rw [← hs, (Op.EllipticFunctions.EllipticPeriod.emb_bijective Q).1.eq_iff, half, Set.mem_setOf_eq, ← Qb.toC.injective.eq_iff,
    show Qb.toC (g B.root) = Q.emb s x by rw [hs, ← hi]; rfl]
  generalize Qb.toC B.root = r at *
  cases s <;> simp [Op.Quad.emb, e, odd, CharZero.neg_eq_self_iff, r0]

theorem period_eq_neg (hj : Q.ι = B.ι) (hk : ∃ x : k, x ^ 2 = -(B.d₀ : k)) (h : Op.EllipticFunctions.IsParam Q t Ω) {g} (hg : g ∈ half B t) :
    (halfSystemType B t).Ω g = -Ω := by
  have T : Z.Std.IsType p (biquadraticSubgroup B) (half B t) := have h := good B t; ⟨h.cm, h.unr, h.mul_mem, h.conj_mem⟩
  have m : B.root ∈ IntermediateField.fixedField (biquadraticSubgroup B).toSubgroup := fun g => g.2.2 ⟨_, IntermediateField.mem_adjoin_simple_self _ _⟩
  have e : (IntermediateField.fixedField (biquadraticSubgroup B).toSubgroup).fixingSubgroup = biquadraticSubgroup B :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨(biquadraticSubgroup B).toSubgroup, (biquadraticSubgroup B).isClosed⟩
  show Z.periodOf B.ι (biquadraticSubgroup B) (half B t) g = _
  unfold Z.periodOf
  generalize IntermediateField.fixedField (biquadraticSubgroup B).toSubgroup = F at *
  have := (InfiniteGalois.isOpen_iff_finite F).1 (e ▸ (biquadraticSubgroup B).isOpen)
  have nf : NumberField F := {}
  rw [← e] at T
  obtain ⟨i, hi⟩ := exists_incl (Q := Q) (t := t) hk m
  rw [dif_pos nf, dif_pos (T.mem_typeOf.2 hg), ← hj]
  exact Op.EllipticFunctions.EllipticPeriod.period_induced (T.toCM B.odd Q.j) i rfl (Z.Std.embOf_surjective.forall.2 fun g => T.mem_typeOf.trans (hi g)) h _

theorem period_of_isParam (hj : Q.ι = B.ι) (hk : ∃ x : k, x ^ 2 = -(B.d₀ : k)) (h : Op.EllipticFunctions.IsParam Q t Ω) :
    ∃ c : ℤˣ, ∀ g ∈ half B t, (halfSystemType B t).Ω g = (c : ℤ) * Ω := ⟨-1, fun g hg => by simp [period_eq_neg hj hk h hg]⟩

end ArtinSoluble.L.CharacterCase
