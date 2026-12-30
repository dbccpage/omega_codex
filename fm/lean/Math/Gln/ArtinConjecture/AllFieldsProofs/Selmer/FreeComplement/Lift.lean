import Gln.ArtinConjecture.AllFieldsProofs.Selmer.FreeComplement.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Character
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FreeLiftOfSaturation
open ArtinAllFields ArtinAllFields.EF ArtinSoluble Gal Filter ArtinSoluble.CA IsLocalRing ArtinAllFields.EF.MC.FlagPathCongruence

variable {p : ℕ} [Fact p.Prime]

theorem line_lift {B B' : Type} [CommRing B] [IsCNL B] [CommRing B'] [IsCNL B'] [Algebra ℤ_[p] B]
    (hp : (p : B) ∈ maximalIdeal B) (π : B →+* B') (su : Function.Surjective π)
    (χ : Multiplicative ℤ_[p] →* B') (mχ : ∀ z, χ z - 1 ∈ maximalIdeal B') :
    ∃ a : Multiplicative ℤ_[p] →* B, (∀ z, a z - 1 ∈ maximalIdeal B) ∧ ∀ z, π (a z) = χ z := by
  have := su.isLocalHom
  have hp' : (p : B') ∈ maximalIdeal B' := map_natCast π p ▸ map_nonunit π _ hp
  have m {u} : π u - 1 ∈ maximalIdeal B' ↔ u - 1 ∈ maximalIdeal B := by
    rw [← π.map_one, ← map_sub]; exact (isUnit_map_iff π _).not
  obtain ⟨u, hu⟩ := su (χ (.ofAdd 1))
  have mu := m.1 (hu ▸ mχ _)
  obtain ⟨a, a1, ma⟩ : ∃ a : Multiplicative ℤ_[p] →* B, a (.ofAdd 1) = u ∧ ∀ z, a z - 1 ∈ maximalIdeal B := by
    obtain ⟨e, he⟩ : ∃ e : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] B, e .X = u - 1 := (exists_eval (σ := Unit) _ _ fun _ => mu).imp fun _ h => h ()
    refine ⟨⟨⟨fun z => e (PowerSeries.binomialSeries _ z.toAdd), by simp⟩, by simp⟩, ?_, fun z => Ideal.mem_of_dvd _ ?_ mu⟩
    · simpa [he] using congrArg e (PowerSeries.binomialSeries_nat (R := ℤ_[p]) 1)
    · change _ ∣ e _ - 1
      rw [← he, ← map_one e, ← map_sub e]
      exact map_dvd e ((PowerSeries.X_dvd_iff (φ := PowerSeries.binomialSeries _ z.toAdd - 1)).2 (by simp))
  refine ⟨a, ma, fun z => sub_eq_zero.1 (eq_zero_of_mem_pow (maximalIdeal B') fun k => ?_)⟩
  obtain ⟨i, y, rfl⟩ : ∃ (i : ℕ) (y : Multiplicative ℤ_[p]), z = .ofAdd 1 ^ i * y ^ p ^ k := by
    obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 (z.toAdd.appr_spec k)
    exact ⟨z.toAdd.appr k, .ofAdd y, Multiplicative.toAdd.injective (by simp [← e])⟩
  simp only [map_mul, map_pow, a1, hu, ← mul_sub]
  exact Ideal.mul_mem_left _ _ (by simpa using sub_mem (pow_near hp' (m.2 (ma y)) k) (pow_near hp' (mχ y) k))

theorem one_of_res {B : Type} [CommRing B] [IsLocalRing B] {G : Type} [Monoid G] (ψ : G → B)
    (mul : ∀ g h, ψ (g * h) = ψ g * ψ h) (res : ψ 1 - 1 ∈ maximalIdeal B) : ψ 1 = 1 := by
  have hu : IsUnit (ψ 1) := by
    by_contra hn
    have h := sub_mem ((IsLocalRing.mem_maximalIdeal _).2 hn) res
    rw [sub_sub_cancel] at h
    exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).2 h)
  exact hu.mul_left_cancel (by rw [← mul, mul_one, mul_one])

theorem lift_of_sat {E : ImagQuad p} {F : Fld E} {S : F.Lev} {B B' : Type} [CommRing B] [IsCNL B] [CommRing B'] [IsCNL B']
    (hp : (p : B) ∈ maximalIdeal B) (hF : F.F1) (hS : S.L1) (hd : S.IsDeep) (hsat : Sat S)
    (π : B →+* B') (su : Function.Surjective π) (ψ : F.G → B') (mul : ∀ g h, ψ (g * h) = ψ g * ψ h)
    (res : ∀ g, ψ g - 1 ∈ maximalIdeal B') (cont : IsCont B' ψ) (unr : ∀ g ∈ inertiaOff F.G S.set, ψ g = 1)
    (wild : ∀ v : F.Prime, Wild v → ∀ g ∈ Dec v, ψ g = 1) :
    ∃ a : F.G →* B, IsCont B a ∧ (∀ g ∈ inertiaOff F.G S.set, a g = 1) ∧
      (∀ v : F.Prime, Wild v → ∀ g ∈ Dec v, a g = 1) ∧ ∀ g, π (a g) = ψ g := by
  let _ : Algebra ℤ_[p] B := (ArtinSoluble.padicHom_nonempty hp).some.toAlgebra
  have := su.isLocalHom
  have hp' : (p : B') ∈ maximalIdeal B' := map_natCast π p ▸ map_nonunit π _ hp
  have one : ψ 1 = 1 := one_of_res ψ mul (res 1)
  obtain ⟨χ, hχ⟩ : ∃ χ : S.LevelClassGroup →* B', ∀ g, χ (S.toCl g) = ψ g := by
    let χ : F.G →* B' := ⟨⟨ψ, one⟩, mul⟩
    exact ⟨(Units.coeHom _).comp (S.desc χ.toHomUnits), fun g => congrArg Units.val (S.desc_toCl (χ := χ.toHomUnits)
      (S.has_of_adic _ hp' (fun g => res g) (isCont_char_iff (χ := χ.toHomUnits).1 cont)
        fun w a g b => Units.ext (unr g ⟨w, a, b⟩)) g)⟩
  have mχ : ∀ c, χ c - 1 ∈ maximalIdeal B' := (toCl_surjective _ _).forall.2 fun g => hχ g ▸ res g
  have hW : wildCl S ≤ χ.ker := (Subgroup.closure_le _).2 (Set.iUnion₂_subset fun v w => by
    rintro _ ⟨g, hg, rfl⟩; exact MonoidHom.mem_ker.2 ((hχ g).trans (wild v w g hg)))
  have hT : ∀ {c : S.LevelClassGroup}, IsOfFinOrder c → χ c = 1 := fun o => MonoidHom.mem_ker.1
    (torsion_le (U := χ.ker) hF hS hd (fun v w g t => MonoidHom.mem_ker.2 ((hχ g).trans (wild v w g t.1))) o)
  obtain ⟨r, q, s, qs, qW, qker⟩ := hsat
  have factor : ∀ c, χ c = χ (s (q c)) := fun c => by
    obtain ⟨t, ht, u, hu, e⟩ := qker (c * (s (q c))⁻¹) (by simp [qs])
    have h1 : χ (c * (s (q c))⁻¹) = 1 := by rw [e, map_mul, MonoidHom.mem_ker.1 (hW ht), hT hu, one_mul]
    calc χ c = χ (c * (s (q c))⁻¹ * s (q c)) := by rw [inv_mul_cancel_right]
      _ = χ (s (q c)) := by rw [map_mul, h1, one_mul]
  choose a ma ha using fun i : Fin r =>
    line_lift hp π su (χ.comp (s.comp (AddMonoidHom.single (fun _ : Fin r => ℤ_[p]) i).toMultiplicative)) (fun _ => mχ _)
  let A : S.LevelClassGroup →* B := ⟨⟨fun c => ∏ i, a i (.ofAdd ((q c).toAdd i)), by simp⟩, by simp [Finset.prod_mul_distrib]⟩
  have hπA : ∀ c, π (A c) = χ c := fun c => by
    rw [factor c]
    simp only [A, MonoidHom.coe_mk, OneHom.coe_mk, map_prod, ha]
    change ∏ i, χ (s (.ofAdd (Pi.single i ((q c).toAdd i)))) = _
    rw [← map_prod, ← map_prod, ← ofAdd_sum, Finset.univ_sum_single]; rfl
  have mA : ∀ c, A c - 1 ∈ maximalIdeal B := fun c => by
    change (∏ i, a i (.ofAdd ((q c).toAdd i))) - 1 ∈ maximalIdeal B
    exact Finset.prod_induction (fun i => a i (.ofAdd ((q c).toAdd i))) (fun x : B => x - 1 ∈ maximalIdeal B)
      (fun x y hx hy => by
        have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
        rw [e]; exact add_mem (Ideal.mul_mem_right _ _ hx) hy)
      (by simp) (fun i _ => ma i _)
  have AW : ∀ c ∈ wildCl S, A c = 1 := fun c hc => by simp [A, qW c hc]
  refine ⟨A.comp S.toCl.toMonoidHom, (isCont_char_iff (χ := (A.comp S.toCl.toMonoidHom).toHomUnits)).2 fun k => ?_,
    fun g ⟨w, x, y⟩ => ?_, fun v w g hg => AW _ (Subgroup.subset_closure (Set.mem_iUnion₂.2 ⟨v, w, g, hg, rfl⟩)),
    fun g => (hπA _).trans (hχ g)⟩
  · filter_upwards [((IsFiniteZpModule.isOpen_range_pow (p := p) S.LevelClassGroup k).preimage S.toCl.continuous).mem_nhds (x := 1) ⟨1, by simp⟩]
      with g ⟨c, (e : c ^ _ = S.toCl g)⟩
    change A (S.toCl g) - 1 ∈ _
    rw [← e, map_pow]
    exact pow_near hp (mA c) k
  · exact (congrArg A (show S.toCl g = 1 from (QuotientGroup.eq_one_iff g).2
      (Subgroup.mem_sInf.2 fun U h => h.2.2.2 w x y))).trans A.map_one

end ArtinAllFieldsProofs.FreeLiftOfSaturation
