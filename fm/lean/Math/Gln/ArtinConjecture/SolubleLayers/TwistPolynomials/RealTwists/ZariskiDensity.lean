import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Lemmas
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.GaussGenericCharacters
noncomputable section
namespace ArtinSoluble.G.Real
open Char Iwasawa IsLocalRing
variable {p : ℕ} [hp : Fact p.Prime] {D : R.Setting p} {C : Ctx D} {A T : Type} [CommRing A] [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T]
  (μ : T →ₜ* Multiplicative ℤ_[p])

def Exact (η : T →* C.Oˣ) : Prop := ∃ k, (∀ g, η g ^ p ^ (k + 1) = 1) ∧ ∀ g, μ g = .ofAdd 1 → η g ^ p ^ k ≠ 1

theorem fourier {Δ : Type} [CommGroup Δ] [Finite Δ] {x : MonoidAlgebra C.O Δ}
    (h : ∀ η : Δ →* C.Oˣ, MonoidAlgebra.lift C.O C.O Δ ((Units.coeHom _).comp η) x = 0) : x.coeff = 0 := by
  have := (linearIndependent_monoidHom (Δ →* C.Oˣ) C.O).comp (fun g : Δ => (Units.coeHom _).comp (MonoidHom.eval g))
    fun a b e => by_contra fun n => by
      obtain ⟨η, hη⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Δ C.O (div_ne_one.2 n)
      exact hη (by rw [map_div, div_eq_one]; exact Units.ext (DFunLike.congr_fun e η))
  exact linearIndependent_iff.1 this _ (funext fun η => by
    simpa [MonoidAlgebra.lift_apply, Finsupp.linearCombination_apply, Finsupp.sum] using h η)

theorem eq_zero_of_level [IsNoetherianRing A] {j : A →+* C.O} (hj : Function.Injective j) {m : Iwasawa A T}
    (h : ∀ η, Exact μ η → ∀ U hU, evalLevel j η U hU (proj U m) = 0) : m = 0 := by
  classical
  let I := (Ideal.span {a | ∃ U g, (proj U m).coeff g = a}).map j
  have mem : ∀ U g, j ((proj U m).coeff g) ∈ I := fun U g => Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨U, g, rfl⟩)
  suffices I = ⊥ from ext_coeff fun U g => hj ((Ideal.mem_bot.1 (this ▸ mem U g)).trans (by simp))
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal C.O) I (Ideal.FG.map (IsNoetherian.noetherian _) j)
    (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)) (maximalIdeal_le_jacobson _)
  rintro _ ⟨U, g₀, rfl⟩
  have := (inferInstance : IsFiniteZpModule p T).compactSpace
  obtain ⟨k, hk⟩ := IsFiniteZpModule.exists_pow_mem (p := p) U
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C.O (p ^ (k + 1))
  lift ζ to C.Oˣ using hζ.isUnit (NeZero.ne _)
  obtain ⟨z, sm, hz⟩ := exists_pow (Char.oneUnit_of_pow hζ.pow_eq_one)
  rw [IsPrimitiveRoot.coe_units_iff] at hζ
  have zp : ∀ t, z t ^ p ^ (k + 1) = 1 := fun t => by
    have := HasSmallOneUnitValues.pow_ext (ψ := 1) .one sm (p ^ (k + 1) : ℕ) (by rw [zpow_natCast, hz, hζ.pow_eq_one]; rfl) t.toAdd
    exact this.symm
  let V : OpenSubgroup T := ⟨_, IsFiniteZpModule.isOpen_range_pow (p := p) (G := T) (k + 1)⟩
  have le : V ≤ U := by rintro _ ⟨g, rfl⟩; rw [powMonoidHom_apply, pow_succ', pow_mul]; exact hk _
  have zV : ∀ g ∈ V, z (μ g) = 1 := by rintro _ ⟨g, rfl⟩; simp [zp]
  have qU : ∀ g ∈ U, (g : T ⧸ U.toSubgroup) = 1 := fun g => (QuotientGroup.eq_one_iff g).2
  let F : Level A V →+* MonoidAlgebra C.O (T ⧸ U.toSubgroup) := evalLevel ((algebraMap _ _).comp j)
    (MonoidHom.toHomUnits ⟨⟨fun g : T => .single g (z (μ g)), by simp [MonoidAlgebra.one_def]⟩, by simp⟩) V
    fun g hg => Units.ext (by simp [zV g hg, qU g (le hg), MonoidAlgebra.one_def])
  have hF : ∀ (g : T) a, F (.single g a) = .single g (j a * z (μ g)) := fun g a => by simp [F]
  have F0 : (F (proj V m)).coeff = 0 := fourier fun η => by
    have ηp : ∀ g : T, η g ^ p ^ k = 1 := fun g => by rw [← map_pow, ← QuotientGroup.mk_pow, qU _ (hk g), map_one]
    rw [← h (z.comp μ.toMonoidHom * η.comp (QuotientGroup.mk' _)) ⟨k, fun g => ?_, fun g e => ?_⟩ V
      fun g hg => by simp [zV g hg, qU g (le hg)]]
    · induction proj V m using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y a b => simp only [map_add, a, b]
      | single g a => obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g; simp [hF, mul_assoc]
    · show (z _ * η g) ^ _ = 1
      rw [mul_pow, zp, pow_succ, pow_mul, ηp]; simp
    · simpa [mul_pow, ηp, e, hz] using hζ.pow_ne_one_of_pos_of_lt (NeZero.ne (p ^ k)) (Nat.pow_lt_pow_succ hp.out.one_lt)
  suffices j ((proj U m).coeff g₀) - (F (proj V m)).coeff g₀ ∈ maximalIdeal C.O • I by simpa [F0] using this
  rw [← transition_proj le m, ← MonoidAlgebra.sum_coeff_single (proj V m)]
  simp only [Finsupp.sum, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, ← Finset.sum_sub_distrib]
  refine sum_mem (QuotientGroup.mk_surjective.forall.2 fun g _ => ?_)
  have := Submodule.smul_mem_smul (I := maximalIdeal C.O) (r := 1 - z (μ g))
    (fun u => (u.map C.red).ne_zero (by simp [PlaceDescent.red_root (zp _)])) (mem V g)
  by_cases e : g = g₀
  · simpa [hF, e, sub_mul, mul_comm _ (z (μ g) : C.O)] using this
  · simp [hF, e]

theorem eq_zero_of_exact {R} (hR : C.Small R) {m : Iwasawa R T}
    (h : ∀ η : T →* C.Oˣ, Exact μ η → ∀ j, CharacterDominance.IsSmallEvaluation R η j → j m = 0) : m = 0 := by
  have := C.cnl hR
  refine eq_zero_of_level μ (j := R.val.toRingHom) Subtype.val_injective fun η hη U hU => h η hη
    ((evalLevel R.val.toRingHom η U hU).comp (proj U).toRingHom) ⟨fun a => ?_, fun g => ?_, ?_⟩
  · show evalLevel _ η U hU (proj U (algebraMap R _ a)) = _
    rw [proj_algebraMap, evalLevel_single]; simp
  · show evalLevel _ η U hU (proj U (of R g)) = _
    rw [proj_of, evalLevel_single]; simp
  obtain ⟨R₁, s, h⟩ := HasSmallOneUnitValues.of_pow hη.choose_spec.1
  obtain ⟨R₂, s, l, l'⟩ := C.directed hR s
  refine ⟨R₂, s, fun a => (?_ : ∀ b, evalLevel R.val.toRingHom η U hU b ∈ R₂) _⟩
  intro b
  induction b using MonoidAlgebra.induction_linear with
  | zero => rw [RingHom.map_zero]; exact zero_mem _
  | add x y a b => rw [RingHom.map_add]; exact add_mem a b
  | single g a =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨r, -, e⟩ := h g
    rw [evalLevel_single, e]; exact mul_mem (l a.2) (add_mem (one_mem _) (l' r.2))

end ArtinSoluble.G.Real
