import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NormOneUnits.Units
noncomputable section
namespace ArtinAllFields.EF.Companions₂.TameTwists
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter MC
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K} {X S T : F.Lev}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ}

theorem exists_inf (np : ∃ σ τ, m σ ≠ m τ) (γ : Path 𝒯 t C m) : ∃ g, 𝒯.d g = 1 ∧ ¬ IsOfFinOrder (γ.χ g) := by
  obtain ⟨z, one, nm, inf⟩ := ArtinAllFieldsProofs.NormOneUnitCMType.exists_unit np
  refine ⟨𝒯.S.π z, ?_, fun h => inf ?_⟩
  · rw [𝒯.π_eq, onUnits_apply, 𝒯.d_π, show fixingCyclotomicCharacter (art u.K z) = 1 from Units.ext (Subtype.ext ((cyclotomicCharacter_artinMap z).trans (by simp [nm]))), map_one]
  · exact (Function.Injective.isOfFinOrder_iff (f := (algebraMap (PadicAlgCl p) C).toMonoidHom) (algebraMap (PadicAlgCl p) C).injective).1
      ((congrArg IsOfFinOrder (γ.centre z one)).mp ((Units.coeHom C).isOfFinOrder h))

theorem inf_order (np : ∃ σ τ, m σ ≠ m τ) {e : ℤ} (γ : Path 𝒯 t C (m · - e)) (U : Set 𝒯.G) (op : IsOpen U) (ne : (U ∩ {g | 𝒯.an.d g = 1}).Nonempty) :
    ((fun g => (γ.χ g : C) - 1) '' (U ∩ {g | 𝒯.an.d g = 1})).Infinite := by
  obtain ⟨g, d, inf⟩ := exists_inf (by simpa using np) γ
  obtain ⟨a, mem, (da : 𝒯.d a = 1)⟩ := ne
  have := (mapClusterPt_one_atTop_pow g).frequently (((continuous_const_mul a).tendsto' 1 a (mul_one a)).eventually_mem (op.mem_nhds mem))
  refine Set.infinite_of_injOn_mapsTo (f := fun n : ℕ => (γ.χ (a * g ^ n) : C) - 1) (fun i _ k _ h => injective_pow_iff_not_isOfFinOrder.2 inf (Units.ext (by simpa using h)))
    (fun n h => ⟨_, ⟨h, by simp [d, da]⟩, rfl⟩) (Nat.frequently_atTop_iff_infinite.1 this)

theorem mem_tameKer (r : CyclotomicRetraction 𝒯 X S T) (np : ∃ σ τ, m σ ≠ m τ) (γ : Path 𝒯 t C m) {c : T.LevelClassGroup} (h : ∀ r : CyclotomicRetraction 𝒯 X S T, r.1.φ c = 1) : c ∈ tameKer X.set ∅ T := by
  obtain ⟨g, d, inf⟩ := exists_inf np γ
  obtain ⟨f, rfl⟩ := IsFiniteZpModule.exists_zpow (p := p) g
  have lin (l : 𝒯.G →* Multiplicative ℤ_[p]) (z) : (l (f z)).toAdd = z.toAdd * (l (f (.ofAdd 1))).toAdd :=
    congrFun (PadicInt.denseRange_natCast.equalizer (g := fun z => (l (f (.ofAdd z))).toAdd) ((IsFiniteZpModule.continuous (p := p) l).comp f.continuous) (continuous_mul_const _)
      (funext fun n => by simp only [Function.comp_apply]; rw [← nsmul_eq_mul, ← nsmul_one, ofAdd_nsmul, map_pow, map_pow, toAdd_pow])) z.toAdd
  obtain ⟨l, ne⟩ : ∃ l : 𝒯.G →* Multiplicative ℤ_[p], (l (f (.ofAdd 1))).toAdd ≠ 0 := by
    obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) 𝒯.G
    by_contra! z
    rw [(map_eq_one_iff e e.injective).1 (funext fun i => z ((Pi.evalAddMonoidHom (fun _ => ℤ_[p]) i).toMultiplicative.comp e.toMonoidHom) : e (f (.ofAdd 1)) = 1), map_one] at inf
    exact inf .one
  refine Subgroup.mem_iInf.2 fun k => Subgroup.mem_iInf.2 fun tm => ?_
  obtain ⟨φ, e⟩ : ∃ φ : T.LevelClassGroup →ₜ* 𝒯.G, ∀ c, φ c = r.1.φ c * f (k c) := ⟨r.1.φ * f.comp k, fun _ => rfl⟩
  have : φ c = 1 := by
    refine h ⟨⟨φ, fun s => ?_, fun w a s b => ?_, nofun⟩, fun s => ?_⟩
    · rw [e, r.1.here, tm.triv _ (X.isLevel.pPlaces_subset (B.place_mem u.emb)) (B.loc F.K u.emb s) (B.mem_D.2 ⟨s.1, rfl⟩), map_one, mul_one]
    · rw [e, r.1.away.triv w a s b, tm.triv w a.1 s b, map_one, mul_one]
    · simp only [e, map_mul, r.2, mul_eq_left]
      exact toAdd_eq_zero.1 (by rw [lin, d]; exact mul_zero _)
  rw [e, h, one_mul] at this
  exact toAdd_eq_zero.1 ((mul_eq_zero_iff_right ne).1 ((lin l (k c)).symm.trans (by rw [this, map_one]; rfl)))

end ArtinAllFields.EF.Companions₂.TameTwists
